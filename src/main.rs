#[macro_use]
extern crate clap;
extern crate env_logger;
extern crate log;
extern crate glucose;

use std::path;
use glucose::sat::core::{self, ConflictCMM, PhaseSaving};


fn main() {
    let tmp = ["0", "1", "2"];
    let options =
        clap::App::new("core-rust")
        .version(&crate_version!()[..])
        .about("Glucose in Rust")
.arg(clap::Arg::with_name("input").required(true))
        .arg(clap::Arg::with_name("core").long("core").help("core solver"))
        .arg(clap::Arg::with_name("phase-saving").long("phase-saving").takes_value(true).possible_values(&tmp).help("lvl of phase saving (didn't test it yet) (0=none, 1=limited, 2=full)"))
        .arg(clap::Arg::with_name("rnd-init").long("rnd-init").help("initialize literal randomly"))
        .arg(clap::Arg::with_name("asymm").long("asymm").conflicts_with("core").help("asymmetric branching rule"))

        .get_matches();

    {
        let mut constructor = env_logger::LogBuilder::new();
        constructor.format(|record: &log::LogRecord| format!("{}", record.args()));
        constructor.filter(
            None,
            options
                .value_of("verb")
                .map(|v| match v {
                    "1" => log::LogLevelFilter::Info,
                    "2" => log::LogLevelFilter::Trace,
                    _ => log::LogLevelFilter::Off,
                })
                .unwrap_or(log::LogLevelFilter::Info),
        );
        constructor.init().unwrap();
    }

    let main = glucose::MainOptions {
        strict: options.is_present("strict"),
        pre: !options.is_present("no-pre"),
        solve: !options.is_present("no-solve"),
        in_path: path::PathBuf::from(options.value_of("input").unwrap()),
        out_path: options.value_of("output").map(|x| path::PathBuf::from(x)),
        dimacs_path: options.value_of("parser").map(|x| path::PathBuf::from(x)),
    };

    let solver = {
        let core_options = {
            let mut s = core::SolverPlan::default();
            for &x in options.value_of("phase_saving").iter() {
                match x {
                    "0" => {
                        s.se_decision_heur.phase_saving = PhaseSaving::None;
                    }
                    "1" => {
                        s.se_decision_heur.phase_saving = PhaseSaving::Limited;
                    }
                    "2" => {
                        s.se_decision_heur.phase_saving = PhaseSaving::Full;
                    }
                    _ => {}
                }
            }

            if options.is_present("rnd-init") {
                s.se_decision_heur.rnd_init_act = true;
            }

            s
        };

        if options.is_present("core") {
            glucose::SolverOptions::Core(core_options)
        } else {
            let simp_options = {
                let mut s = core::SimpPlan::default();
                s.core = core_options;

                if options.is_present("asymm") {
                    s.se_simp_limit.is_asymm = true;
                }
                s
            };

            glucose::SolverOptions::Simp(simp_options)
        }
    };

    glucose::solve(main, solver).expect("IO Error");
}
