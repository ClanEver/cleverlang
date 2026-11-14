#![cfg_attr(feature = "minimal-runtime", no_std)]

// This feature measures an allocation-free kernel with abort-only panics, matching
// Clever's trap semantics. The exported permutation functions allocate no heap memory.
#[cfg(feature = "minimal-runtime")]
mod kernel_runtime {
    use core::alloc::{GlobalAlloc, Layout};
    struct NoHeap;
    unsafe impl GlobalAlloc for NoHeap {
        unsafe fn alloc(&self, _: Layout) -> *mut u8 { core::ptr::null_mut() }
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }
    #[global_allocator]
    static ALLOCATOR: NoHeap = NoHeap;
    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        #[cfg(target_arch = "wasm32")]
        { core::arch::wasm32::unreachable() }
        #[cfg(not(target_arch = "wasm32"))]
        { #[link(name = "c")] extern "C" { fn abort() -> !; } unsafe { abort() } }
    }
}

use qp_poseidon_core::{Goldilocks, Poseidon2};
#[no_mangle]
pub extern "C" fn perm_chain_xor_fast(n: u32) -> u64 {
    let p = Poseidon2::new();
    let mut st: [Goldilocks; 12] = core::array::from_fn(|i| Goldilocks::from_u64(i as u64));
    for _ in 0..n { p.permute_mut(&mut st); }
    st.iter().fold(0, |acc, x| acc ^ x.as_canonical_u64())
}
#[no_mangle]
pub extern "C" fn perm_chain_out_fast(n: u32, i: u32) -> u64 {
    let p = Poseidon2::new();
    let mut st: [Goldilocks; 12] = core::array::from_fn(|i| Goldilocks::from_u64(i as u64));
    for _ in 0..n { p.permute_mut(&mut st); }
    st[i as usize].as_canonical_u64()
}
