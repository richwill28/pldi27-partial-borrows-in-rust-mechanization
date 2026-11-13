(*! Aeneas tests/src/hashmap.rs, commit 88e5db37: HashMap::insert_no_resize,
    HashMap::remove, HashMap::try_resize, HashMap::len and HashMap::insert.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L25-L32

    pub type Key = usize; // TODO: make this generic
    pub type Hash = usize;

    /// Associative list
    pub enum AList<T> {
        Cons(Key, T, Box<AList<T>>),
        Nil,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L44-L63

    #[derive(Clone, Copy)]
    struct Fraction {
        dividend: usize,
        divisor: usize,
    }

    /// A hash map from [u64] to values
    pub struct HashMap<T> {
        /// The current number of entries in the table
        num_entries: usize,
        /// The max load factor, expressed as a fraction
        max_load_factor: Fraction,
        /// The max load factor applied to the current table length:
        /// gives the threshold at which to resize the table.
        max_load: usize,
        /// [true] if we can't increase the size anymore.
        saturated: bool,
        /// The table itself
        slots: Vec<AList<T>>,
    }

    Types, Rust -> LLBC:
    - [T] -> [TUnit]; arguments of type [T] are dropped;
    - [usize], [Key], [Hash] -> [tbool];
    - [AList<T>] -> [tbool]: [false] is [Nil], [true] is a [Cons];
    - [Vec<AList<T>>] -> [tbool], the one slot [slots[hash_mod]]: an index
      [&mut self.slots[i]] is a borrow of the field [slots], after a read of
      [i]; [self.slots.len()] is a call to the stub [vec_len] on [&self.slots];
    - [Fraction] -> [tbool]: [max_load_factor.dividend] is the field
      [max_load_factor] itself; field [divisor] is dropped;
    - [HashMap<T>] -> [thm = TPair tbool (TPair tbool (TPair tbool (TPair
      tbool tbool)))]: field [num_entries] is projection 0, [max_load_factor]
      projection 0 of projection 1, [max_load] projection 0 of projection 1
      of projection 1, [saturated] projection 0 of projection 1 of
      projection 1 of projection 1, [slots] projection 1 of projection 1 of
      projection 1 of projection 1;
    - [Option<T>] -> [tbool = TSum TUnit TUnit]: [None] is [Left], [Some] is
      [Right];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right].
    A copy of a [usize] read again later is a read, then a write of a
    constant; one used for the last time is a move.  An arithmetic operation
    or a comparison reads its operands; the result of an arithmetic
    operation is a write of [true]; an [if] on a comparison is a match on
    one of its operands that is symbolic.
*)

Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.examples.vanilla.kit.ExitSolver.
Require Import Mechanization.examples.vanilla.kit.Signatures.
Require Import Mechanization.examples.vanilla.kit.BodyKit.
Require Import Mechanization.examples.vanilla.Prelude.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

Definition tshr_b : ty := TRef TShr tbool.
Definition thm : ty := TPair tbool (TPair tbool (TPair tbool (TPair tbool tbool))).
Definition tref_hm : ty := TRef TMut thm.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L37

   pub fn hash_key(k: &Key) -> Hash { *)
Definition hash_key : fndecl := stub "hash_key" tshr_b tbool.

(* Rust standard library, [Vec::len] at [T = AList<T>]:

     pub fn len(&self) -> usize *)
Definition vec_len : fndecl := stub "vec_len" tshr_b tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L118

       fn insert_in_list(key: Key, value: T, mut ls: &mut AList<T>) -> bool {

   [key] and [value] are dropped. *)
Definition insert_in_list : fndecl := stub "insert_in_list" tref_b tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L275

       fn remove_from_list(key: &Key, mut ls: &mut AList<T>) -> Option<T> {

   [key] is projection 0, [ls] projection 1 of the one argument. *)
Definition remove_from_list : fndecl := stub "remove_from_list" (TPair tshr_b tref_b) tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L77

       fn new_with_capacity(capacity: usize, max_load_factor: Fraction) -> Self {

   [capacity] is projection 0, [max_load_factor] projection 1 of the one
   argument. *)
Definition new_with_capacity : fndecl := stub "new_with_capacity" (TPair tbool tbool) thm.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L184

       fn move_elements<'a>(ntable: &'a mut HashMap<T>, slots: &'a mut Vec<AList<T>>) {

   [ntable] is projection 0, [slots] projection 1 of the one argument. *)
Definition move_elements : fndecl := stub "move_elements" (TPair tref_hm tref_b) TUnit.

Lemma hash_key_checks (pr : program) : borrow_checks pr hash_key.
Proof. stub_intro. Qed.

Lemma vec_len_checks (pr : program) : borrow_checks pr vec_len.
Proof. stub_intro. Qed.

Lemma insert_in_list_checks (pr : program) : borrow_checks pr insert_in_list.
Proof. stub_intro. Qed.

Lemma remove_from_list_checks (pr : program) : borrow_checks pr remove_from_list.
Proof. stub_intro. Qed.

Lemma new_with_capacity_checks (pr : program) : borrow_checks pr new_with_capacity.
Proof. stub_intro. Qed.

Lemma move_elements_checks (pr : program) : borrow_checks pr move_elements.
Proof. stub_intro. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L138-L146

       fn insert_no_resize(&mut self, key: Key, value: T) {
           let hash = hash_key(&key);
           let hash_mod = hash % self.slots.len();
           // We may want to use slots[...] instead of get_mut...
           let inserted = HashMap::insert_in_list(key, value, &mut self.slots[hash_mod]);
           if inserted {
               self.num_entries += 1;
           }
       }

   Variables, Rust -> LLBC: [self] is projection 0 of [InVar], [key]
   projection 1 of [InVar]; [value] is dropped.  The temporaries [&key] and
   [&self.slots] are projection 0 of [LocVar]; [hash] is projection 0 of
   projection 1, the result of [self.slots.len()] projection 0 of
   projection 1 of projection 1, [hash_mod] projection 0 of projection 1 of
   projection 1 of projection 1, the temporary [&mut self.slots[hash_mod]]
   projection 0 of projection 1 of projection 1 of projection 1 of
   projection 1, [inserted] projection 1 of projection 1 of projection 1 of
   projection 1 of projection 1 of [LocVar]; the result [()] is [RetVar].
   [+= 1] is a read, then a write of [true]. *)
Definition insert_no_resize : fndecl := {|
  name := "insert_no_resize";
  arg := TPair tref_hm tbool;
  local := TPair tshr_b (TPair tbool (TPair tbool (TPair tbool (TPair tref_b tbool))));
  ret := TUnit;
  body := block [
    (* let hash = hash_key(&key); *)
    $( locv . 0 ) ::= RvRefShr $( inv . 1 );
    SCall $( locv . 1 . 0 ) "hash_key" (OpMove $( locv . 0 ));
    (* let hash_mod = hash % self.slots.len(); *)
    $( locv . 0 ) ::= RvRefShr $( [*[inv . 0]] . 1 . 1 . 1 . 1 );
    SCall $( locv . 1 . 1 . 0 ) "vec_len" (OpMove $( locv . 0 ));
    read $( locv . 1 . 0 );
    read $( locv . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    (* let inserted = HashMap::insert_in_list(key, value, &mut self.slots[hash_mod]); *)
    read $( locv . 1 . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 1 . 0 ) ::= RvRefMut $( [*[inv . 0]] . 1 . 1 . 1 . 1 );
    SCall $( locv . 1 . 1 . 1 . 1 . 1 ) "insert_in_list" (OpMove $( locv . 1 . 1 . 1 . 1 . 0 ));
    (* if inserted { *)
    IF $( locv . 1 . 1 . 1 . 1 . 1 )
    THEN (block [
      (* self.num_entries += 1; *)
      read $( [*[inv . 0]] . 0 );
      $( [*[inv . 0]] . 0 ) ::= RvOp op_true])
    ELSE SNil;
    (* } *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma insert_no_resize_checks (pr : program)
  (Hh : In ("hash_key", hash_key) pr)
  (Hl : In ("vec_len", vec_len) pr)
  (Hi : In ("insert_in_list", insert_in_list) pr) :
  borrow_checks pr insert_no_resize.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L304-L316

       pub fn remove(&mut self, key: &Key) -> Option<T> {
           let hash = hash_key(key);
           let hash_mod = hash % self.slots.len();

           let x = HashMap::remove_from_list(key, &mut self.slots[hash_mod]);
           match x {
               Option::None => Option::None,
               Option::Some(x) => {
                   self.num_entries -= 1;
                   Option::Some(x)
               }
           }
       }

   Variables, Rust -> LLBC: [self] is projection 0 of [InVar], [key]
   projection 1 of [InVar].  The temporaries [&*key] (each use of the
   shared reference [key] is a reborrow) and [&self.slots] are projection 0
   of [LocVar]; [hash] is projection 0 of projection 1, the result of
   [self.slots.len()] projection 0 of projection 1 of projection 1,
   [hash_mod] projection 0 of projection 1 of projection 1 of projection 1,
   the argument pair [(key, &mut self.slots[hash_mod])] of
   [remove_from_list] projection 0 of projection 1 of projection 1 of
   projection 1 of projection 1, the first [x] projection 1 of projection 1
   of projection 1 of projection 1 of projection 1 of [LocVar]; the second
   [x] is its [Some] payload; the result is [RetVar].  [-= 1] is a read,
   then a write of [false]. *)
Definition remove : fndecl := {|
  name := "remove";
  arg := TPair tref_hm tshr_b;
  local := TPair tshr_b (TPair tbool (TPair tbool (TPair tbool (TPair (TPair tshr_b tref_b) tbool))));
  ret := tbool;
  body := block [
    (* let hash = hash_key(key); *)
    $( locv . 0 ) ::= RvRefShr $( *[inv . 1] );
    SCall $( locv . 1 . 0 ) "hash_key" (OpMove $( locv . 0 ));
    (* let hash_mod = hash % self.slots.len(); *)
    $( locv . 0 ) ::= RvRefShr $( [*[inv . 0]] . 1 . 1 . 1 . 1 );
    SCall $( locv . 1 . 1 . 0 ) "vec_len" (OpMove $( locv . 0 ));
    read $( locv . 1 . 0 );
    read $( locv . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    (* let x = HashMap::remove_from_list(key, &mut self.slots[hash_mod]); *)
    $( locv . 1 . 1 . 1 . 1 . 0 . 0 ) ::= RvRefShr $( *[inv . 1] );
    read $( locv . 1 . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 1 . 0 . 1 ) ::= RvRefMut $( [*[inv . 0]] . 1 . 1 . 1 . 1 );
    SCall $( locv . 1 . 1 . 1 . 1 . 1 ) "remove_from_list" (OpMove $( locv . 1 . 1 . 1 . 1 . 0 ));
    (* match x { *)
    SMatch $( locv . 1 . 1 . 1 . 1 . 1 )
      (* Option::None => Option::None, *)
      (block [
        $( retv ) ::= RvOp (OpLeft OpUnit TUnit);
        SRet])
      (* Option::Some(x) => { *)
      (block [
        (* self.num_entries -= 1; *)
        read $( [*[inv . 0]] . 0 );
        $( [*[inv . 0]] . 0 ) ::= RvOp op_false;
        (* Option::Some(x) *)
        $( retv ) ::= RvOp (OpRight TUnit (OpMove $( locv . 1 . 1 . 1 . 1 . 1 . 1 )));
        SRet])]
|}.

Lemma remove_checks (pr : program)
  (Hh : In ("hash_key", hash_key) pr)
  (Hl : In ("vec_len", vec_len) pr)
  (Hr : In ("remove_from_list", remove_from_list) pr) :
  borrow_checks pr remove.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L161-L180

       fn try_resize(&mut self) {
           let max_usize = usize::MAX;
           let capacity = self.slots.len();
           // Checking that there won't be overflows by using the fact that, if m > 0:
           // n * m <= p <==> n <= p / m
           let n1 = max_usize / 2;
           if capacity <= n1 / self.max_load_factor.dividend {
               // Create a new table with a higher capacity
               let mut ntable = HashMap::new_with_capacity(capacity * 2, self.max_load_factor);

               // Move the elements to the new table
               HashMap::move_elements(&mut ntable, &mut self.slots);

               // Replace the current table with the new table
               self.slots = ntable.slots;
               self.max_load = ntable.max_load;
           } else {
               self.saturated = true;
           }
       }

   Variables, Rust -> LLBC: [self] is [InVar].  The temporary
   [&self.slots] is projection 0 of [LocVar]; [max_usize] is projection 0
   of projection 1, [capacity] projection 0 of projection 1 of projection
   1, [n1] projection 0 of projection 1 of projection 1 of projection 1,
   [ntable] projection 0 of projection 1 of projection 1 of projection 1 of
   projection 1, the argument pair [(&mut ntable, &mut self.slots)] of
   [move_elements] projection 1 of projection 1 of projection 1 of
   projection 1 of projection 1 of [LocVar]; the unit results of
   [move_elements] and of the function are [RetVar].  [usize::MAX] is
   [true].  [capacity <= n1 / self.max_load_factor.dividend] reads [n1]
   and [self.max_load_factor], then matches on [capacity].  The arguments
   [capacity * 2] and [self.max_load_factor] of [new_with_capacity] are
   reads, then the constant [true].  [ntable.max_load] is moved. *)
Definition try_resize : fndecl := {|
  name := "try_resize";
  arg := tref_hm;
  local := TPair tshr_b (TPair tbool (TPair tbool (TPair tbool (TPair thm (TPair tref_hm tref_b)))));
  ret := TUnit;
  body := block [
    (* let max_usize = usize::MAX; *)
    $( locv . 1 . 0 ) ::= RvOp op_true;
    (* let capacity = self.slots.len(); *)
    $( locv . 0 ) ::= RvRefShr $( [*inv] . 1 . 1 . 1 . 1 );
    SCall $( locv . 1 . 1 . 0 ) "vec_len" (OpMove $( locv . 0 ));
    (* let n1 = max_usize / 2; *)
    read $( locv . 1 . 0 );
    $( locv . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    (* if capacity <= n1 / self.max_load_factor.dividend { *)
    read $( locv . 1 . 1 . 1 . 0 );
    read $( [*inv] . 1 . 0 );
    IF $( locv . 1 . 1 . 0 )
    THEN (block [
      (* let mut ntable = HashMap::new_with_capacity(capacity * 2, self.max_load_factor); *)
      read $( locv . 1 . 1 . 0 );
      read $( [*inv] . 1 . 0 );
      SCall $( locv . 1 . 1 . 1 . 1 . 0 ) "new_with_capacity" (OpPair op_true op_true);
      (* HashMap::move_elements(&mut ntable, &mut self.slots); *)
      $( locv . 1 . 1 . 1 . 1 . 1 . 0 ) ::= RvRefMut $( locv . 1 . 1 . 1 . 1 . 0 );
      $( locv . 1 . 1 . 1 . 1 . 1 . 1 ) ::= RvRefMut $( [*inv] . 1 . 1 . 1 . 1 );
      SCall $( retv ) "move_elements" (OpMove $( locv . 1 . 1 . 1 . 1 . 1 ));
      (* self.slots = ntable.slots; *)
      $( [*inv] . 1 . 1 . 1 . 1 ) ::= RvOp (OpMove $( locv . 1 . 1 . 1 . 1 . 0 . 1 . 1 . 1 . 1 ));
      (* self.max_load = ntable.max_load; *)
      $( [*inv] . 1 . 1 . 0 ) ::= RvOp (OpMove $( locv . 1 . 1 . 1 . 1 . 0 . 1 . 1 . 0 ))])
    (* } else { *)
    ELSE (
      (* self.saturated = true; *)
      $( [*inv] . 1 . 1 . 1 . 0 ) ::= RvOp op_true);
    (* } *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma try_resize_checks (pr : program)
  (Hl : In ("vec_len", vec_len) pr)
  (Hn : In ("new_with_capacity", new_with_capacity) pr)
  (Hm : In ("move_elements", move_elements) pr) :
  borrow_checks pr try_resize.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L111-L113

       pub fn len(&self) -> usize {
           self.num_entries
       }

   Variables, Rust -> LLBC: [self] is [InVar]; the result is [RetVar].  The
   copy of [self.num_entries] is a read, then a write of [true]. *)
Definition len : fndecl := {|
  name := "len";
  arg := TRef TShr thm; local := TUnit; ret := tbool;
  body := block [
    (* self.num_entries *)
    read $( [*inv] . 0 );
    $( retv ) ::= RvOp op_true;
    SRet]
|}.

Lemma len_checks (pr : program) : borrow_checks pr len.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L150-L157

       pub fn insert(&mut self, key: Key, value: T) {
           // Insert
           self.insert_no_resize(key, value);
           // Resize if necessary and if we're not saturated
           if self.len() > self.max_load && !self.saturated {
               self.try_resize()
           }
       }

   Variables, Rust -> LLBC: [self] is projection 0 of [InVar], [key]
   projection 1 of [InVar]; [value] is dropped.  The temporaries [&mut
   *self] passed to [insert_no_resize] and to [try_resize] are projection 0
   of [LocVar]; the temporary [&*self] passed to [len] is projection 0 of
   projection 1 of [LocVar], the result of [self.len()] projection 1 of
   projection 1 of [LocVar]; the unit results are [RetVar].  [self.len() >
   self.max_load] reads [self.max_load], then matches on the result of
   [self.len()]; [!self.saturated] is a match on [self.saturated] with the
   branches swapped. *)
Definition insert : fndecl := {|
  name := "insert";
  arg := TPair tref_hm tbool;
  local := TPair tref_hm (TPair (TRef TShr thm) tbool);
  ret := TUnit;
  body := block [
    (* self.insert_no_resize(key, value); *)
    $( locv . 0 ) ::= RvRefMut $( *[inv . 0] );
    SCall $( retv ) "insert_no_resize" (OpPair (OpMove $( locv . 0 )) (OpMove $( inv . 1 )));
    (* if self.len() > self.max_load && !self.saturated { *)
    $( locv . 1 . 0 ) ::= RvRefShr $( *[inv . 0] );
    SCall $( locv . 1 . 1 ) "len" (OpMove $( locv . 1 . 0 ));
    read $( [*[inv . 0]] . 1 . 1 . 0 );
    IF $( locv . 1 . 1 )
    THEN (IF $( [*[inv . 0]] . 1 . 1 . 1 . 0 )
          THEN SNil
          ELSE (block [
            (* self.try_resize() *)
            $( locv . 0 ) ::= RvRefMut $( *[inv . 0] );
            SCall $( retv ) "try_resize" (OpMove $( locv . 0 ))]))
    ELSE SNil;
    (* } *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma insert_checks (pr : program)
  (Hi : In ("insert_no_resize", insert_no_resize) pr)
  (Hl : In ("len", len) pr)
  (Ht : In ("try_resize", try_resize) pr) :
  borrow_checks pr insert.
Proof.
  borrow_check.
Qed.
