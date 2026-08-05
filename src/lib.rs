extern crate flate2;
#[macro_use]
extern crate log;
extern crate time;
extern crate vec_map;

use std::{fs, io, path};
use sat::*;
use sat::core::budget::Budget;

pub mod sat;


pub enum SolverOptions {
    Core(core::SolverPlan),
    Simp(core::SimpPlan),
}

pub struct MainOptions {
    pub strict: bool,
    pub pre: bool,
    pub solve: bool,
    pub in_path: path::PathBuf,
    pub out_path: Option<path::PathBuf>,
    pub dimacs_path: Option<path::PathBuf>,
}


pub fn solve(main_opts: MainOptions, solver_opts: SolverOptions) -> io::Result<()> {
    match solver_opts {
        SolverOptions::Core(opts) => {
            let solver = core::Core::new(opts);
            solve_with(solver, main_opts)
        }

        SolverOptions::Simp(opts) => {
            let mut solver = core::SimpSolver::new(opts);
            if !main_opts.pre {
                solver.se_procedure(&Budget::new());
            }
            solve_with(solver, main_opts)
        }
    }
}


pub fn solve_with<S: Solver>(mut solver: S, options: MainOptions) -> io::Result<()> {
    let initial_time = time::precise_time_s();

    let sucbst_bck = parser::parse_dimacs(&options.in_path, &mut solver, options.strict)?;


    let parsed_time = time::precise_time_s();

    let mut budget = Budget::new();
    budget.off();

    let elim_res = solver.se_procedure(&budget);
    {
        let simplified_time = time::precise_time_s();
    }

    let result = if !elim_res {
        SolveRes::UNSAT(Statistics::default())
    } else {
        let result =
            if options.solve {
                solver.simp_solve_lim(&budget, &[])
            } else {
                SolveRes::BROKEN(0.0, solver)
            };

        result
    };

    let cpu_time = time::precise_time_s() - initial_time;
    match result {
        SolveRes::UNSAT(ref statistics) => {
            println!("UNSATISFIABLE");
        }

        SolveRes::BROKEN(_, ref s) => {
            println!("INDETERMINATE");
        }

        SolveRes::SAT(ref model, ref statistics) => {
            println!("SATISFIABLE");
        }
    }

    if let Some(path) = options.out_path {
        parser::show_ouput(fs::File::create(path)?, result, &sucbst_bck)?;
    }

    Ok(())
}

