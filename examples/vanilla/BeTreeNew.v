(*! Aeneas tests/src/betree/src/betree.rs, commit 88e5db37: BeTree::new,
    NodeIdCounter::new and NodeIdCounter::fresh_id.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L10-L20

    pub type NodeId = u64;
    pub type Key = u64;
    pub type Value = u64;

    type Map<K, V> = List<(K, V)>;

    ...

    pub(crate) enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L136

    pub(crate) type LeafContent = Map<Key, Value>;

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L156-L184

    struct Internal {
        id: NodeId,
        pivot: Key,
        left: Box<Node>,
        right: Box<Node>,
    }

    struct Leaf {
        id: NodeId,
        /// The number of bindings in the node
        size: u64,
    }

    enum Node {
        /// An internal node (with children).
        Internal(Internal),
        /// A leaf node.
        Leaf(Leaf),
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L187-L203

    struct Params {
        min_flush_size: u64,
        split_size: u64,
    }

    struct NodeIdCounter {
        next_node_id: NodeId,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L218-L225

    pub struct BeTree {
        params: Params,
        node_id_cnt: NodeIdCounter,
        root: Node,
    }

    (doc comments of the fields of [Params] and [BeTree] elided.)

    Types, Rust -> LLBC:
    - [u64], [NodeId] -> [tbool];
    - [Leaf] -> [tpair_b = TPair tbool tbool]: field [id] is projection 0,
      field [size] projection 1;
    - [Internal] -> [tbool]; its fields are dropped;
    - [Node] -> [tnode = TSum tbool tpair_b]: [Internal] is [Left], [Leaf]
      is [Right];
    - [Params] -> [tpair_b]: field [min_flush_size] is projection 0, field
      [split_size] projection 1;
    - [NodeIdCounter] -> [tbool], its field [next_node_id];
    - [BeTree] -> [ttree = TPair tnode (TPair tpair_b tbool)]: field [root]
      is projection 0, field [params] projection 0 of projection 1, field
      [node_id_cnt] projection 1 of projection 1 (not the declaration
      order);
    - [LeafContent = Map<Key, Value>] -> [tbool]: [false] is [Nil], [true]
      a [Cons].
    A copy of a [u64] read again later is a read, then a write of [true];
    one used for the last time is a move.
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

Definition tnode : ty := TSum tbool tpair_b.
Definition ttree : ty := TPair tnode (TPair tpair_b tbool).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L51

   fn store_leaf_node(id: NodeId, content: LeafContent) {

   [id] is projection 0, [content] projection 1 of the one argument. *)
Definition store_leaf_node : fndecl := stub "store_leaf_node" tpair_b TUnit.

Lemma store_leaf_node_checks (pr : program) : borrow_checks pr store_leaf_node.
Proof. stub_intro. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L205-L207

       fn new() -> Self {
           NodeIdCounter { next_node_id: 0 }
       }

   The result is [RetVar].  [0] is [false]. *)
Definition node_id_counter_new : fndecl := {|
  name := "NodeIdCounter::new";
  arg := TUnit; local := TUnit; ret := tbool;
  body := block [
    (* NodeIdCounter { next_node_id: 0 } *)
    $( retv ) ::= RvOp op_false;
    SRet]
|}.

Lemma node_id_counter_new_checks (pr : program) : borrow_checks pr node_id_counter_new.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L209-L213

       fn fresh_id(&mut self) -> NodeId {
           let id = self.next_node_id;
           self.next_node_id += 1;
           id
       }

   Variables, Rust -> LLBC: [self] is [InVar]; [id], and the result, is
   [RetVar].  [+= 1] is a read, then a write of [true]. *)
Definition fresh_id : fndecl := {|
  name := "fresh_id";
  arg := tref_b; local := TUnit; ret := tbool;
  body := block [
    (* let id = self.next_node_id; *)
    read $( *inv );
    $( retv ) ::= RvOp op_true;
    (* self.next_node_id += 1; *)
    read $( *inv );
    $( *inv ) ::= RvOp op_true;
    (* id *)
    SRet]
|}.

Lemma fresh_id_checks (pr : program) : borrow_checks pr fresh_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L848-L862

       pub fn new(min_flush_size: u64, split_size: u64) -> Self {
           let mut node_id_cnt = NodeIdCounter::new();
           let id = node_id_cnt.fresh_id();
           let root = Node::Leaf(Leaf { id, size: 0 });
           store_leaf_node(id, List::Nil);
           let params = Params {
               min_flush_size,
               split_size,
           };
           BeTree {
               params,
               node_id_cnt,
               root,
           }
       }

   Variables, Rust -> LLBC: [min_flush_size] is projection 0, [split_size]
   projection 1 of [InVar].  [node_id_cnt] is projection 0 of [LocVar],
   the temporary [&mut node_id_cnt] projection 0 of projection 1, [id]
   projection 0 of projection 1 of projection 1, [root] projection 0 of
   projection 1 of projection 1 of projection 1, [params] projection 0 of
   projection 1 of projection 1 of projection 1 of projection 1, the unit
   result of [store_leaf_node] projection 1 of projection 1 of projection
   1 of projection 1 of projection 1 of [LocVar]; the result is [RetVar].
   [0] is [false].  The copy of [id] into [root] is a read, then the
   constant [true]; its copy into [store_leaf_node]'s argument is a move. *)
Definition new : fndecl := {|
  name := "new";
  arg := tpair_b;
  local := TPair tbool (TPair tref_b (TPair tbool (TPair tnode (TPair tpair_b TUnit))));
  ret := ttree;
  body := block [
    (* let mut node_id_cnt = NodeIdCounter::new(); *)
    SCall $( locv . 0 ) "NodeIdCounter::new" OpUnit;
    (* let id = node_id_cnt.fresh_id(); *)
    $( locv . 1 . 0 ) ::= RvRefMut $( locv . 0 );
    SCall $( locv . 1 . 1 . 0 ) "fresh_id" (OpMove $( locv . 1 . 0 ));
    (* let root = Node::Leaf(Leaf { id, size: 0 }); *)
    read $( locv . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 0 ) ::= RvOp (OpRight tbool (OpPair op_true op_false));
    (* store_leaf_node(id, List::Nil); *)
    SCall $( locv . 1 . 1 . 1 . 1 . 1 ) "store_leaf_node"
          (OpPair (OpMove $( locv . 1 . 1 . 0 )) op_false);
    (* let params = Params { min_flush_size, split_size, }; *)
    $( locv . 1 . 1 . 1 . 1 . 0 ) ::=
      RvOp (OpPair (OpMove $( inv . 0 )) (OpMove $( inv . 1 )));
    (* BeTree { params, node_id_cnt, root, } *)
    $( retv ) ::= RvOp (OpPair (OpMove $( locv . 1 . 1 . 1 . 0 ))
                               (OpPair (OpMove $( locv . 1 . 1 . 1 . 1 . 0 ))
                                       (OpMove $( locv . 0 ))));
    SRet]
|}.

Lemma new_checks (pr : program)
  (Hn : In ("NodeIdCounter::new", node_id_counter_new) pr)
  (Hf : In ("fresh_id", fresh_id) pr)
  (Hs : In ("store_leaf_node", store_leaf_node) pr) :
  borrow_checks pr new.
Proof.
  borrow_check.
Qed.
