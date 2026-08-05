pub struct Rnd {
    seed: f64,
}

impl Rnd {
    pub fn new(seed: f64) -> Rnd {
        Rnd { seed }
    }

    pub fn frnd(&mut self) -> f64 {
        self.seed *= 1389796.0;
        let q = (self.seed / 2147483647.0) as i32;
        self.seed -= (q as f64) * 2147483647.0;
        self.seed / 2147483647.0
    }

    pub fn int_rnd(&mut self, size: usize) -> usize {
        (self.frnd() * (size as f64)) as usize
    }

    pub fn probability(&mut self, p: f64) -> bool {
        self.frnd() < p
    }
}


pub fn luby(y: f64, mut x: u32) -> f64 {
    let mut size = 1;
    let mut seq = 0;

    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }

    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x = x % size;
    }

    y.powi(seq)
}
