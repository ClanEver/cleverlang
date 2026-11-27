#!/usr/bin/env python3
"""One-shot native UTF-8 validation comparison with pinned simdutf, on ARM macOS."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SIMDUTF_REV = "63e59983e8f7c3eda3e90d0d9b8125f203496cc4"

def run(args, **kwargs):
    return subprocess.check_output([str(x) for x in args], text=True, **kwargs).strip()

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def cpu_name():
    try:
        return run(["sysctl", "-n", "machdep.cpu.brand_string"], stderr=subprocess.DEVNULL)
    except subprocess.CalledProcessError:
        return platform.machine()+" (model unavailable in sandbox)"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", type=Path, required=True)
    p.add_argument("--simdutf", type=Path, required=True)
    p.add_argument("--out", type=Path, default=ROOT/"out/utf8-one-shot")
    p.add_argument("--rounds", type=int, default=15)
    p.add_argument("--target-ms", type=float, default=20)
    p.add_argument("--sizes", default="64,1024,16384,1048576")
    p.add_argument("--corpora", default="ascii,latin,cjk,emoji,mixed,sparse,invalid-end")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--lock", type=Path)
    o=p.parse_args()
    if o.rounds < 1 or o.target_ms <= 0: p.error("positive rounds and target-ms required")
    o.out.mkdir(parents=True,exist_ok=True)
    rev=run(["git","-C",o.simdutf,"rev-parse","HEAD"])
    if rev != SIMDUTF_REV: raise SystemExit(f"Expected simdutf {SIMDUTF_REV}; found {rev}")
    flags=["-O3","-mcpu=native"]
    if o.sanitize: flags=["-O1","-g","-fsanitize=address,undefined","-fno-omit-frame-pointer"]
    started=time.monotonic()
    run([o.compiler,"c",HERE/"validate.clvr","-o",o.out/"validate.c"])
    generation_seconds=time.monotonic()-started
    run(["clang",*flags,"-c",o.out/"validate.c","-o",o.out/"validate.o"])
    run(["clang++",*flags,"-std=c++17","-I"+str(o.simdutf/"include"),
         "-I"+str(o.simdutf/"src"),"-c",o.simdutf/"src/simdutf.cpp","-o",o.out/"simdutf.o"])
    exe=o.out/"bench"
    run(["clang++",*flags,"-std=c++17","-I"+str(o.simdutf/"include"),HERE/"bench.cpp",
         o.out/"validate.o",o.out/"simdutf.o","-o",exe])
    validation=run([exe,"check"])
    print(validation,flush=True)
    (o.out/"validation.txt").write_text(validation+"\n")
    if o.sanitize: return
    report={"simdutf_commit":rev,"simdutf_backend":run([exe,"info"]),
            "platform":platform.platform(),"machine":cpu_name(),
            "compiler":run(["clang","--version"]),"flags":flags,
            "clever_binary_sha256":digest(o.compiler),"source_sha256":digest(HERE/"validate.clvr"),
            "generated_c_sha256":digest(o.out/"validate.c"),"harness_sha256":digest(HERE/"bench.cpp"),
            "clever_generation_seconds":generation_seconds,"validation":validation,
            "rounds":o.rounds,"target_ms":o.target_ms,"lock":str(o.lock) if o.lock else None,
            "rows":[]}
    # Fail rather than remove or steal another benchmark's lock.
    if o.lock:
        o.lock.mkdir()
        (o.lock/"key").write_text(f"utf8 one shot pid {os.getpid()} {time.ctime()}\n")
    try:
        report["load_start"]=os.getloadavg()
        for kind in o.corpora.split(","):
            for n in map(int,o.sizes.split(",")):
                if n < 0: raise ValueError("negative input size")
                def sample(impl,iters):
                    ns,checksum,valid=run([exe,impl,kind,n,iters]).split()
                    return float(ns),(checksum,valid)
                probe=max(10,1_000_000//(n+1))
                estimate=min(sample(impl,probe)[0] for impl in ["clever","simdutf"])
                iters=max(10,min(50_000_000,int(o.target_ms*1e6/estimate)))
                data={"clever":[],"simdutf":[]}; expected=None
                load=os.getloadavg()
                for r in range(-1,o.rounds):
                    order=["clever","simdutf"] if r%2==0 else ["simdutf","clever"]
                    for impl in order:
                        ns,result=sample(impl,iters)
                        if expected is not None and expected!=result:
                            raise RuntimeError("Input/result mismatch across samples")
                        expected=result
                        if r>=0:data[impl].append(ns)
                paired=[a/b for a,b in zip(data["clever"],data["simdutf"])]
                med={k:statistics.median(v) for k,v in data.items()}
                ratio=statistics.median(paired)
                row={"corpus":kind,"bytes":n,"iterations":iters,"samples_ns":data,
                     "median_ns":med,"paired_ratios":paired,"paired_ratio":ratio,
                     "clever_rounds_faster":sum(x<1 for x in paired),
                     "input_checksum":expected[0],"valid":expected[1]=="1",
                     "load_start":load,"load_end":os.getloadavg()}
                report["rows"].append(row)
                (o.out/"results.json").write_text(json.dumps(report,indent=2)+"\n")
                print(f"{kind:12} {n:8} B: Clever {med['clever']:10.2f} ns, "
                      f"simdutf {med['simdutf']:10.2f} ns, ratio {ratio:.3f}, "
                      f"faster {row['clever_rounds_faster']}/{o.rounds}",flush=True)
    finally:
        if o.lock:
            (o.lock/"key").unlink(); o.lock.rmdir()
    report["load_end"]=os.getloadavg()
    (o.out/"results.json").write_text(json.dumps(report,indent=2)+"\n")

if __name__=="__main__":main()
