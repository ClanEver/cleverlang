//! bench/tasks/tasks.clvr on tokio: the same algorithms, bounded mpsc channels of the same
//! capacities, an actor as a task with a mailbox and a oneshot reply per message (as
//! Clever's actor call, the sender waits until the message is handled). Arithmetic wraps
//! exactly where Clever's `*%` / `+%` do, so the results are equal.
//! Usage: tasks_tokio PROG A B C REPS -> "PROG A B C RESULT SECONDS"; TOKIO_WORKERS=N.
use std::time::Instant;
use tokio::sync::{mpsc, oneshot};

fn work(seed: u64, cost: u64) -> u64 {
    let mut x = seed;
    let mut s = 0u64;
    for _ in 0..cost {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        s = s.wrapping_add(x >> 33);
    }
    s
}

enum Msg {
    Visit(u64, oneshot::Sender<()>),
    Get(oneshot::Sender<u64>),
}

fn start_seen() -> mpsc::UnboundedSender<Msg> {
    let (tx, mut rx) = mpsc::unbounded_channel::<Msg>();
    tokio::spawn(async move {
        let (mut count, mut sum) = (0u64, 0u64);
        while let Some(m) = rx.recv().await {
            match m {
                Msg::Visit(p, r) => {
                    count += 1;
                    sum = sum.wrapping_add(p);
                    let _ = r.send(());
                }
                Msg::Get(r) => {
                    let _ = r.send(count.wrapping_mul(1000003).wrapping_add(sum));
                }
            }
        }
    });
    tx
}

async fn crawl(pages: u64, workers: u64, cost: u64) -> u64 {
    let (todo_tx, todo_rx) = async_channel(256);
    let (done_tx, mut done_rx) = mpsc::channel::<u64>(256);
    let seen = start_seen();
    let feeder = tokio::spawn({
        let tx = todo_tx.clone();
        async move {
            for i in 0..pages {
                tx.send(i).await.unwrap();
            }
            for _ in 0..workers {
                tx.send(u64::MAX).await.unwrap();
            }
        }
    });
    let mut ws = Vec::new();
    for _ in 0..workers {
        let rx = todo_rx.clone();
        let done = done_tx.clone();
        let seen = seen.clone();
        ws.push(tokio::spawn(async move {
            loop {
                let p = rx.recv().await;
                if p == u64::MAX {
                    break;
                }
                let r = work(p, cost);
                let (a, b) = oneshot::channel();
                seen.send(Msg::Visit(p, a)).unwrap();
                b.await.unwrap();
                done.send(r % 1000).await.unwrap();
            }
        }));
    }
    let collector = tokio::spawn(async move {
        let mut s = 0u64;
        for _ in 0..pages {
            s = s.wrapping_add(done_rx.recv().await.unwrap());
        }
        s
    });
    let total = collector.await.unwrap();
    feeder.await.unwrap();
    for w in ws {
        w.await.unwrap();
    }
    let (a, b) = oneshot::channel();
    seen.send(Msg::Get(a)).unwrap();
    total.wrapping_mul(31).wrapping_add(b.await.unwrap())
}

/// A bounded multi-consumer channel over tokio's mpsc: the receiver behind an async mutex
/// (tokio has no MPMC channel; the workers share one queue as in the Clever program).
#[derive(Clone)]
struct McRx(std::sync::Arc<tokio::sync::Mutex<mpsc::Receiver<u64>>>);
impl McRx {
    async fn recv(&self) -> u64 {
        self.0.lock().await.recv().await.unwrap()
    }
}
fn async_channel(cap: usize) -> (mpsc::Sender<u64>, McRx) {
    let (tx, rx) = mpsc::channel(cap);
    (tx, McRx(std::sync::Arc::new(tokio::sync::Mutex::new(rx))))
}

async fn pipeline(n: u64, cost: u64) -> u64 {
    let (a_tx, mut a_rx) = mpsc::channel::<u64>(64);
    let (b_tx, mut b_rx) = mpsc::channel::<u64>(64);
    let (c_tx, mut c_rx) = mpsc::channel::<u64>(64);
    let s1 = tokio::spawn(async move {
        for i in 0..n {
            a_tx.send(work(i, cost)).await.unwrap();
        }
    });
    let s2 = tokio::spawn(async move {
        for _ in 0..n {
            let v = a_rx.recv().await.unwrap();
            b_tx.send(work(v, cost)).await.unwrap();
        }
    });
    let s3 = tokio::spawn(async move {
        for _ in 0..n {
            let v = b_rx.recv().await.unwrap();
            c_tx.send(work(v, cost)).await.unwrap();
        }
    });
    let sink = tokio::spawn(async move {
        let mut s = 0u64;
        for _ in 0..n {
            let v = c_rx.recv().await.unwrap();
            s = s.wrapping_mul(31).wrapping_add(work(v, cost));
        }
        s
    });
    let r = sink.await.unwrap();
    s1.await.unwrap();
    s2.await.unwrap();
    s3.await.unwrap();
    r
}

async fn fanout(n: u64, cost: u64) -> u64 {
    let (tx, mut rx) = mpsc::channel::<u64>(n as usize + 1);
    let mut hs = Vec::new();
    for i in 0..n {
        let tx = tx.clone();
        hs.push(tokio::spawn(async move { tx.send(work(i, cost)).await.unwrap() }));
    }
    for h in hs {
        h.await.unwrap();
    }
    let mut s = 0u64;
    for _ in 0..n {
        s = s.wrapping_add(rx.recv().await.unwrap());
    }
    s
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 6 {
        eprintln!("usage: tasks_tokio PROG A B C REPS");
        std::process::exit(2);
    }
    let (x, y, z): (u64, u64, u64) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
    let reps: usize = a[5].parse().unwrap();
    let workers: usize = std::env::var("TOKIO_WORKERS").ok().and_then(|v| v.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1));
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(workers).build().unwrap();
    let mut best = f64::MAX;
    let mut r = 0u64;
    for _ in 0..reps {
        let t0 = Instant::now();
        r = rt.block_on(async {
            match a[1].as_str() {
                "crawl" => crawl(x, y, z).await,
                "pipeline" => pipeline(x, y).await,
                "fanout" => fanout(x, y).await,
                p => panic!("unknown program {p}"),
            }
        });
        best = best.min(t0.elapsed().as_secs_f64());
    }
    println!("{} {} {} {} {} {:.6}", a[1], x, y, z, r, best);
}
