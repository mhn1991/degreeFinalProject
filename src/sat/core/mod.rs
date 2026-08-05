use sat::{SolveRes, Solver, Statistics};
use sat::Types::{Lit, Var};
use sat::Types::model::*;
use self::search::clause_db::ClauseListPlan;
pub use self::search::conflict::ConflictCMM;
use self::search::decision_heuristic::DecisionSetting;
pub use self::search::decision_heuristic::PhaseSaving;
use self::search::*;
use self::search::simplify::elim_clauses::*;
use self::search::simplify::*;
use self::budget::Budget;

pub mod budget;
mod search;


#[derive(Default)]
pub struct SolverPlan {
    pub se_decision_heur: DecisionSetting,
    pub search_engine_clause_list: ClauseListPlan,
    pub ConflictCMM: ConflictCMM,
    pub search: SearchSettings,
    pub core: SearchingPlan,
}


pub struct Core {
    ok: bool, 
    ss: SearchSettings,
    search: SearchEngine,
}

impl Solver for Core {
    fn core_num_var(&self) -> usize {
        self.search.get_var_num()
    }

    fn core_num_clauses(&self) -> usize {
        self.search.get_num_clauses()
    }

    fn make_var(&mut self, upol: Option<bool>, dvar: bool) -> Var {
        self.search.make_var(upol, dvar)
    }

    fn simp_add_cl(&mut self, clause: &[Lit]) -> bool {
        if self.ok {
            if let ClauseRestartEnum::UNSAT = self.search.simp_add_cl(clause) {
                self.ok = false;
            }
        }
        self.ok
    }

    fn se_procedure(&mut self, _: &Budget) -> bool {
        if self.ok {
            self.ok = self.search.se_procedure();
        }
        self.ok
    }

    fn simp_solve_lim(self, budget: &Budget, assump_list: &[Lit]) -> SolveRes<Self> {
        if self.ok {
            match self.search.search(&self.ss, budget, assump_list) {
                RestartSearchEnum::UNSAT(statistics) => SolveRes::UNSAT(statistics),
                RestartSearchEnum::SAT(model, statistics) => SolveRes::SAT(get_model(&model), statistics),
                RestartSearchEnum::BROKEN(c, s) => SolveRes::BROKEN(
                    c,
                    Core {
                        ok: true,
                        ss: self.ss,
                        search: s,
                    },
                ),
            }
        } else {
            SolveRes::UNSAT(self.search.statistics())
        }
    }

    fn statistics(&self) -> Statistics {
        self.search.statistics()
    }
}

impl Core {
    pub fn new(settings: SolverPlan) -> Self {
        Core {
            ok: true,
            ss: settings.search,
            search: SearchEngine::new(
                settings.core,
                settings.search_engine_clause_list,
                settings.se_decision_heur,
                settings.ConflictCMM,
            ),
        }
    }
}


pub struct SimpPlan {
    pub core: SolverPlan,
    pub se_simp_limit: SimpSetting,
    pub cl_elim_model: bool, 
}

impl Default for SimpPlan {
    fn default() -> Self {
        SimpPlan {
            core: Default::default(),
            se_simp_limit: Default::default(),
            cl_elim_model: true,
        }
    }
}


pub struct SimpSolver {
    core: Core,
    elimclauses: ClauseElimination,
    se_simp_limit: Option<Simp>,
}

impl Solver for SimpSolver {
    fn core_num_var(&self) -> usize {
        self.core.core_num_var()
    }

    fn core_num_clauses(&self) -> usize {
        self.core.core_num_clauses()
    }

    fn make_var(&mut self, upol: Option<bool>, dvar: bool) -> Var {
        let v = self.core.make_var(upol, dvar);
        if let Some(ref mut se_simp_limit) = self.se_simp_limit {
            se_simp_limit.simp_ini_var(v);
        }
        v
    }

    fn simp_add_cl(&mut self, ps: &[Lit]) -> bool {
        match self.se_simp_limit {
            None => self.core.simp_add_cl(ps),
            Some(ref mut se_simp_limit) => {
                let res = se_simp_limit.simp_add_cl(&mut self.core.search, ps);
                if !res {
                    self.core.ok = false;
                }
                res
            }
        }
    }

    fn se_procedure(&mut self, budget: &Budget) -> bool {
        if !self.core.se_procedure(budget) {
            return false;
        }

        let turn_off_elim = true;
        let result = if let Some(ref mut se_simp_limit) = self.se_simp_limit {
            let result = se_simp_limit.elim_function(&mut self.core.search, budget, &mut self.elimclauses);
            if !result {
                self.core.ok = false;
            }
            result
        } else {
            return true;
        };

        if turn_off_elim {
            self.simp_off();
        }

        self.elimclauses.log_size();
        result
    }

    fn simp_solve_lim(mut self, budget: &Budget, assump_list: &[Lit]) -> SolveRes<Self> {
        match self.se_simp_limit {
            Some(mut se_simp_limit) => {
                match se_simp_limit.simp_solve_lim(
                    self.core.search,
                    &self.core.ss,
                    budget,
                    &mut self.elimclauses,
                    assump_list,
                ) {
                    RestartSearchEnum::UNSAT(statistics) => SolveRes::UNSAT(statistics),

                    RestartSearchEnum::SAT(mut model, statistics) => {
                        self.elimclauses.clause_elimination_expand(&mut model);
                        SolveRes::SAT(get_model(&model), statistics)
                    }

                    RestartSearchEnum::BROKEN(c, s) => {
                        
                        SolveRes::BROKEN(
                            c,
                            SimpSolver {
                                core: Core {
                                    ok: true,
                                    ss: self.core.ss,
                                    search: s,
                                },
                                elimclauses: self.elimclauses,
                                se_simp_limit: Some(se_simp_limit),
                            },
                        )
                    }
                }
            }

            _ => match self.core.search.search(&self.core.ss, budget, assump_list) {
                RestartSearchEnum::UNSAT(statistics) => SolveRes::UNSAT(statistics),

                RestartSearchEnum::SAT(mut model, statistics) => {
                    self.elimclauses.clause_elimination_expand(&mut model);
                    SolveRes::SAT(get_model(&model), statistics)
                }

                RestartSearchEnum::BROKEN(c, s) => SolveRes::BROKEN(
                    c,
                    SimpSolver {
                        core: Core {
                            ok: true,
                            ss: self.core.ss,
                            search: s,
                        },
                        elimclauses: self.elimclauses,
                        se_simp_limit: None,
                    },
                ),
            },
        }
    }

    fn statistics(&self) -> Statistics {
        self.core.search.statistics()
    }
}

impl SimpSolver {
    pub fn new(settings: SimpPlan) -> Self {
        let mut core = Core::new(settings.core);
        Simp::on(&mut core.search);
        SimpSolver {
            core,
            elimclauses: ClauseElimination::new(settings.cl_elim_model),
            se_simp_limit: Some(Simp::new(settings.se_simp_limit)),
        }
    }

    fn simp_off(&mut self) {
        if let Some(_) = self.se_simp_limit {
            Simp::off(&mut self.core.search);
            self.se_simp_limit = None;
        }
    }
}
