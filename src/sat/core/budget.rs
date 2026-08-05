use std::sync::atomic;


// Resource contraints:
pub struct Budget {
    conflict_budget: i64,    
    propagation_budget: i64,
    asynch_interrupt: atomic::AtomicBool,
}

impl Budget {
    pub fn new() -> Budget {
        Budget {
            conflict_budget: -1,
            propagation_budget: -1,
            asynch_interrupt: atomic::AtomicBool::new(false),
        }
    }

    pub fn inside(&self, conf: u64, wl_unit_prop: u64) -> bool {
        !self.asynch_interrupt.load(atomic::Ordering::Relaxed)
            && (self.conflict_budget < 0 || conf < self.conflict_budget as u64)
            && (self.propagation_budget < 0 || wl_unit_prop < self.propagation_budget as u64)
    }

    pub fn canceled(&self) -> bool {
        self.asynch_interrupt.load(atomic::Ordering::Relaxed)
    }

    pub fn off(&mut self) {
        self.conflict_budget = -1;
        self.propagation_budget = -1;
    }
}
