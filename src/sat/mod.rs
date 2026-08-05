use sat::Types::{Lit, Var};

pub mod parser;
pub mod Types;
pub mod core;


#[derive(Default, Debug)]
pub struct Statistics {
    pub slv: u64,
    pub restarts: u64,
    pub decs: u64,
    pub rnd_decisions: u64,
    pub conf: u64,
    pub wl_unit_prop: u64,
    pub tot_literals: u64,
    pub del_literals: u64,
}


pub enum SolveRes<Solver> {
    UNSAT(Statistics),
    SAT(Vec<Lit>, Statistics),
    BROKEN(f64, Solver),
}


pub trait Solver: Sized {
    fn core_num_var(&self) -> usize;
    fn core_num_clauses(&self) -> usize;
    fn make_var(&mut self, upol: Option<bool>, dvar: bool) -> Var;
    fn simp_add_cl(&mut self, clause: &[Lit]) -> bool;
    fn se_procedure(&mut self, &core::budget::Budget) -> bool;
    fn simp_solve_lim(self, &core::budget::Budget, &[Lit]) -> SolveRes<Self>;
    fn statistics(&self) -> Statistics;
}
