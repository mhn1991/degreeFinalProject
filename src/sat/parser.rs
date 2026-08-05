use std::{fs, io, path, str};
use std::io::{Seek, SeekFrom};
use std::collections::{HashMap, HashSet};
use flate2::read::GzDecoder;
use sat::Types::{Lit, Var, VarMap};
use sat::{SolveRes, Solver};

pub fn parse_dimacs<P: AsRef<path::Path>, S: Solver>(
    path: P,
    solver: &mut S,
    validate: bool,
) -> io::Result<VarMap<i32>> {
    let mut reader = io::BufReader::new(fs::File::open(path)?);
    {
        let gz = GzDecoder::new(&mut reader);

        if gz.header().is_some() {
            return parse(gz, solver, validate);
        }
    }

    reader.seek(SeekFrom::Start(0))?;
    parse(reader, solver, validate)
}


pub fn parse<R: io::Read, S: Solver>(
    reader: R,
    solver: &mut S,
    validate: bool,
) -> io::Result<VarMap<i32>> {
    let mut subst = Substring::new(solver);
    Reader::parse(reader, validate, |cl| subst.simp_add_cl(cl))?;
    Ok(subst.sucbst_bck)
}


pub fn show_ouput<W: io::Write, S>(
    mut writer: W,
    result: SolveRes<S>,
    sucbst_bck: &VarMap<i32>,
) -> io::Result<()> {
    match result {
        SolveRes::UNSAT(_) => {
            writeln!(writer, "UNSAT")?;
        }

        SolveRes::BROKEN(_, _) => {
            writeln!(writer, "INDET")?;
        }

        SolveRes::SAT(model, _) => {
            writeln!(writer, "SAT")?;
            for var_lit in model.iter() {
                let var_id = sucbst_bck[&var_lit.var_map()];
                write!(writer, "{} ", if var_lit.sign() { -var_id } else { var_id })?;
            }
            writeln!(writer, "0")?;
        }
    }
    Ok(())
}


pub fn chk_file_output<P: AsRef<path::Path>>(
    path: P,
    sucbst_bck: &VarMap<i32>,
    model: &Vec<Lit>,
) -> io::Result<bool> {
    let mut reader = io::BufReader::new(fs::File::open(path)?);
    {
        let gz = GzDecoder::new(&mut reader);
        if gz.header().is_some() {
            return chk_output(gz, sucbst_bck, model);
        }
    }

    reader.seek(SeekFrom::Start(0))?;
    chk_output(reader, sucbst_bck, model)
}

pub fn chk_output<R: io::Read>(
    reader: R,
    sucbst_bck: &VarMap<i32>,
    model: &Vec<Lit>,
) -> io::Result<bool> {
    let mut cl_get_dt_list = HashSet::new();
    for var_lit in model.iter() {
        let lit_id = {
            let var_id = sucbst_bck[&var_lit.var_map()];
            if var_lit.sign() {
                -var_id
            } else {
                var_id
            }
        };

        cl_get_dt_list.insert(lit_id);
        if cl_get_dt_list.contains(&(-lit_id)) {
            return Ok((false));
        }
    }

    let mut ok = true;
    Reader::parse(reader, false, |cl| {
        let mut found = false;
        for var_lit in cl {
            if cl_get_dt_list.contains(&var_lit) {
                found = true;
                break;
            }
        }

        if !found {
            ok = false;
        }
    })?;

    Ok(ok)
}


struct Substring<'s, S: 's> {
    solver: &'s mut S,
    subst_fr: HashMap<i32, Var>,
    sucbst_bck: VarMap<i32>,
}

impl<'s, S: Solver> Substring<'s, S> {
    pub fn new(solver: &'s mut S) -> Self {
        Substring {
            solver,
            subst_fr: HashMap::new(),
            sucbst_bck: VarMap::new(),
        }
    }

    pub fn simp_add_cl(&mut self, raw: Vec<i32>) {
        let cl_get_dt_list: Vec<Lit> = raw.iter().map(|&lit_id| self.get_lit_id(lit_id)).collect();
        self.solver.simp_add_cl(&cl_get_dt_list[..]);
    }

    fn get_lit_id(&mut self, lit_id: i32) -> Lit {
        if !self.subst_fr.contains_key(&lit_id.abs()) {
            // TODO: finish it
            while (lit_id.abs() as usize) > self.solver.core_num_var() {
                let method_ind = (self.solver.core_num_var() + 1) as i32;
                self.make_var(method_ind);
            }
        }

        self.subst_fr[&lit_id.abs()].var_lit(lit_id < 0)
    }

    fn make_var(&mut self, var_id: i32) {
        let v = self.solver.make_var(None, true);
        self.subst_fr.insert(var_id, v);
        self.sucbst_bck.insert(&v, var_id);
    }
}


struct Reader<'p> {
    reader: str::Chars<'p>,
    cur: Option<char>,
    vars: HashSet<i32>,
    clauses_list: usize,
}

impl<'p> Reader<'p> {
    pub fn parse<R: io::Read + 'p, F: FnMut(Vec<i32>) -> ()>(
        mut reader: R,
        validate: bool,
        clause: F,
    ) -> io::Result<()> {
        let mut buf = String::new();
        reader.read_to_string(&mut buf)?;

        let mut p = Reader {
            reader: buf.chars(),
            cur: None,
            vars: HashSet::new(),
            clauses_list: 0,
        };
        p.next()?;
        p.parse_remain(validate, clause)
    }

    fn parse_remain<F: FnMut(Vec<i32>) -> ()>(
        &mut self,
        validate: bool,
        mut clause: F,
    ) -> io::Result<()> {
        enum State {
            W,
            P(usize, usize),
        }

        let mut state = State::W;
        loop {
            self.ignore_space()?;
            match state {
                State::W => match self.get_cur() {
                    Some('c') => {
                        self.ignore_line()?;
                    }

                    _ => {
                        self.consume("p cnf")?; // find p to parse the rest
                        let vars = self.next_uint()?;
                        let clauses_list = self.next_uint()?;
                        state = State::P(vars, clauses_list);
                    }
                },

                State::P(vars, clauses_list) => match self.get_cur() {
                    Some('c') => {
                        self.ignore_line()?;
                    }

                    None => {
                        if validate {
                            if clauses_list != self.clauses_list {
                                return Err(io::Error::new(io::ErrorKind::Other,
                                        format!("this file is not DIMCAS")));
                            }

                            if vars < self.vars.len() {
                                return Err(io::Error::new(io::ErrorKind::Other,
                                        format!("there is problem in DIMACS header")));
                            }
                        }
                        return Ok(());
                    }

                    _ => {
                        let c = self.tokenize_clause()?;
                        clause(c);
                    }
                },
            }
        }
    }

    fn tokenize_clause(&mut self) -> io::Result<Vec<i32>> {
        let mut cl_get_dt_list = Vec::new();
        loop {
            let var_lit = self.next_literal()?;
            if var_lit == 0 {
                self.clauses_list += 1;
                return Ok(cl_get_dt_list);
            } else {
                self.vars.insert(var_lit.abs());
                cl_get_dt_list.push(var_lit);
            }
        }
    }


    #[inline]
    pub fn next(&mut self) -> io::Result<()> {
        self.cur = self.reader.next();
        Ok(())
    }

    #[inline]
    pub fn get_cur(&self) -> Option<char> {
        self.cur
    }

    pub fn ignore_space(&mut self) -> io::Result<()> {
        loop {
            match self.cur {
                None => break,
                Some(c) if !c.is_whitespace() => break,
                _ => self.next()?,
            }
        }
        Ok(())
    }

    pub fn ignore_line(&mut self) -> io::Result<()> {
        loop {
            match self.cur {
                None => break,
                Some('\n') => {
                    self.next()?;
                    break;
                }
                _ => self.next()?,
            }
        }
        Ok(())
    }

    pub fn consume(&mut self, target: &str) -> io::Result<()> {
        for tc in target.chars() {
            match self.cur {
                Some(c) if c == tc => self.next()?,
                _ => {
                    return Err(io::Error::new(
                        io::ErrorKind::Other,
                        format!("error happened in consume method in parser reader"),
                    ));
                }
            }
        }
        Ok(())
    }

    fn parse_dimacs_body(&mut self) -> io::Result<usize> {
        let mut len: usize = 0;
        let mut value = 0;
        loop {
            match self.cur.and_then(|c| c.to_digit(10)) {
                Some(d) => {
                    value = value * 10 + (d as usize);
                    len += 1;
                    self.next()?
                }

                _ if len > 0 => return Ok(value),

                _ => {
                    return Err(io::Error::new(io::ErrorKind::Other, "int expected"));
                }
            }
        }
    }

    pub fn next_literal(&mut self) -> io::Result<i32> {
        self.ignore_space()?;
        let sign = match self.cur {
            Some('+') => {
                self.next()?;
                1
            }
            Some('-') => {
                self.next()?;
                -1
            }
            _ => 1,
        };

        let val = self.parse_dimacs_body()?;
        Ok(sign * (val as i32))
    }

    pub fn next_uint(&mut self) -> io::Result<usize> {
        self.ignore_space()?;
        match self.cur {
            Some('+') => self.next()?,
            _ => {}
        }
        self.parse_dimacs_body()
    }
}
