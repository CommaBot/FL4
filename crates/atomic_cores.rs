//! The backend and simulator atomic core sets share the same two-word layout.
use core::sync::atomic::{AtomicU64, Ordering};
use fl4_core::machine::CoreMask;

/// A core set (`CoreMask`) as two words: cores 0-63, then 64-127.
pub(crate) struct Cores([AtomicU64; 2]);

impl Cores {
    pub(crate) const fn new(lo: u64) -> Cores {
        Cores([AtomicU64::new(lo), AtomicU64::new(0)])
    }
    pub(crate) fn load(&self, o: Ordering) -> CoreMask {
        (self.0[1].load(o) as u128) << 64 | self.0[0].load(o) as u128
    }
    pub(crate) fn store(&self, m: CoreMask, o: Ordering) {
        self.0[1].store((m >> 64) as u64, o);
        self.0[0].store(m as u64, o);
    }
    /// Add (`set`) or remove core `c`.
    pub(crate) fn set(&self, c: usize, set: bool, o: Ordering) {
        let w = &self.0[(c >> 6) & 1];
        let bit = 1u64 << (c & 63);
        if set {
            w.fetch_or(bit, o);
        } else {
            w.fetch_and(!bit, o);
        }
    }
    pub(crate) fn has(&self, c: usize, o: Ordering) -> bool {
        self.0[(c >> 6) & 1].load(o) & 1 << (c & 63) != 0
    }
}
