use std::{marker, ops, slice};
use vec_map;
use super::{Lit, Var};


pub type VarMap<V> = ClassIndMap<Var, V>;
pub type LitMap<V> = ClassIndMap<Lit, V>;
pub type VarVec<V> = ClassIndVec<Var, V>;
pub type LitVec<V> = ClassIndVec<Lit, V>;
pub type VarHeap = ClassIndHeap<Var>;


pub trait ClassIndex {
    fn method_ind(&self) -> usize;
    fn method_unind(usize) -> Self;
}

impl ClassIndex for Var {
    #[inline]
    fn method_ind(&self) -> usize {
        self.0
    }

    #[inline]
    fn method_unind(method_ind: usize) -> Var {
        Var(method_ind)
    }
}

impl ClassIndex for Lit {
    #[inline]
    fn method_ind(&self) -> usize {
        self.0
    }

    #[inline]
    fn method_unind(method_ind: usize) -> Lit {
        Lit(method_ind)
    }
}


pub struct ClassIndMap<K: ClassIndex, V> {
    map: vec_map::VecMap<V>,
    ph: marker::PhantomData<K>,
}

impl<K: ClassIndex, V> ClassIndMap<K, V> {
    pub fn new() -> Self {
        ClassIndMap {
            map: vec_map::VecMap::new(),
            ph: marker::PhantomData,
        }
    }

    #[inline]
    pub fn insert(&mut self, k: &K, v: V) -> Option<V> {
        self.map.insert(k.method_ind(), v)
    }

    #[inline]
    pub fn remove(&mut self, k: &K) -> Option<V> {
        self.map.remove(k.method_ind())
    }

    #[inline]
    pub fn get(&self, k: &K) -> Option<&V> {
        self.map.get(k.method_ind())
    }

    #[inline]
    pub fn iter(&self) -> Iter<K, V> {
        Iter {
            it: self.map.iter(),
            ph: marker::PhantomData,
        }
    }

    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<K, V> {
        IterMut {
            it: self.map.iter_mut(),
            ph: marker::PhantomData,
        }
    }
}

impl<'r, K: ClassIndex, V> ops::Index<&'r K> for ClassIndMap<K, V> {
    type Output = V;

    #[inline]
    fn index(&self, k: &'r K) -> &V {
        self.map.index(&k.method_ind())
    }
}

impl<'r, K: ClassIndex, V> ops::IndexMut<&'r K> for ClassIndMap<K, V> {
    #[inline]
    fn index_mut(&mut self, k: &'r K) -> &mut V {
        self.map.index_mut(&k.method_ind())
    }
}


pub struct Iter<'a, K: ClassIndex, V: 'a> {
    it: vec_map::Iter<'a, V>,
    ph: marker::PhantomData<K>,
}

impl<'a, K: ClassIndex, V: 'a> Iterator for Iter<'a, K, V> {
    type Item = (K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<(K, &'a V)> {
        self.it.next().map(|(method_ind, v)| (ClassIndex::method_unind(method_ind), v))
    }
}


pub struct IterMut<'a, K: ClassIndex, V: 'a> {
    it: vec_map::IterMut<'a, V>,
    ph: marker::PhantomData<K>,
}

impl<'a, K: ClassIndex, V: 'a> Iterator for IterMut<'a, K, V> {
    type Item = (K, &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<(K, &'a mut V)> {
        self.it.next().map(|(method_ind, v)| (ClassIndex::method_unind(method_ind), v))
    }
}


pub struct ClassIndVec<K: ClassIndex, V> {
    vec: Vec<V>,
    ph: marker::PhantomData<K>,
}

impl<K: ClassIndex, V: Default> ClassIndVec<K, V> {
    pub fn new() -> Self {
        ClassIndVec {
            vec: Vec::new(),
            ph: marker::PhantomData,
        }
    }

    #[inline]
    pub fn init(&mut self, k: K) {
        while self.vec.len() <= k.method_ind() {
            self.vec.push(V::default());
        }
    }

    #[inline]
    pub fn iter(&self) -> slice::Iter<V> {
        self.vec.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> slice::IterMut<V> {
        self.vec.iter_mut()
    }
}

impl<K: ClassIndex, V> ops::Index<K> for ClassIndVec<K, V> {
    type Output = V;

    #[inline]
    fn index(&self, k: K) -> &V {
        &self.vec[k.method_ind()]
    }
}

impl<K: ClassIndex, V> ops::IndexMut<K> for ClassIndVec<K, V> {
    #[inline]
    fn index_mut(&mut self, k: K) -> &mut V {
        &mut self.vec[k.method_ind()]
    }
}


pub struct ClassIndHeap<K: ClassIndex> {
    heap: Vec<K>,
    index: vec_map::VecMap<usize>,
}

impl<K: ClassIndex> ClassIndHeap<K> {
    pub fn new() -> Self {
        ClassIndHeap {
            heap: Vec::new(),
            index: vec_map::VecMap::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.heap.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.heap.is_empty()
    }

    #[inline]
    pub fn contains(&self, key: &K) -> bool {
        self.index.contains_key(key.method_ind())
    }

    #[inline]
    pub fn clear(&mut self) {
        self.heap.clear();
        self.index.clear();
    }

    #[inline]
    pub fn insert<F: Fn(&K, &K) -> bool>(&mut self, key: K, before: F) -> bool {
        if !self.index.contains_key(key.method_ind()) {
            let place = self.heap.len();
            self.heap.push(key);
            self.heap_up(place, before);
            true
        } else {
            false
        }
    }

    #[inline]
    pub fn pop<F: Fn(&K, &K) -> bool>(&mut self, before: F) -> Option<K> {
        if self.heap.is_empty() {
            None
        } else {
            let res = self.heap.swap_remove(0);
            self.index.remove(res.method_ind());
            if !self.heap.is_empty() {
                self.heap_down(0, &before);
            }
            Some(res)
        }
    }

    #[inline]
    pub fn update<F: Fn(&K, &K) -> bool>(&mut self, key: &K, before: F) -> bool {
        let place = match self.index.get(key.method_ind()) {
            None => {
                return false;
            }
            Some(i) => *i,
        };

        self.heap_down(place, &before);
        self.heap_up(place, before);
        true
    }

    pub fn make_heap_from<F: Fn(&K, &K) -> bool>(&mut self, from: Vec<K>, before: F) {
        self.index.clear();
        self.heap = from;

        for i in (0..self.heap.len()).rev() {
            self.heap_down(i, &before);
        }
    }

    #[inline]
    fn heap_up<F: Fn(&K, &K) -> bool>(&mut self, mut i: usize, before: F) {
        while i > 0 {
            let p = (i - 1) >> 1;
            if before(&self.heap[i], &self.heap[p]) {
                self.index.insert(self.heap[p].method_ind(), i);
                self.heap.swap(i, p);
                i = p;
            } else {
                break;
            }
        }

        self.index.insert(self.heap[i].method_ind(), i);
    }

    #[inline]
    fn heap_down<F: Fn(&K, &K) -> bool>(&mut self, mut i: usize, before: &F) {
        loop {
            let c = {
                let l = 2 * i + 1;
                if l >= self.heap.len() {
                    break;
                }
                let r = l + 1;
                if r < self.heap.len() && before(&self.heap[r], &self.heap[l]) {
                    r
                } else {
                    l
                }
            };

            if before(&self.heap[c], &self.heap[i]) {
                self.index.insert(self.heap[c].method_ind(), i);
                self.heap.swap(c, i);
                i = c;
            } else {
                break;
            }
        }

        self.index.insert(self.heap[i].method_ind(), i);
    }
}

impl<K: ClassIndex> ops::Index<usize> for ClassIndHeap<K> {
    type Output = K;

    #[inline]
    fn index(&self, i: usize) -> &K {
        self.heap.index(i)
    }
}
