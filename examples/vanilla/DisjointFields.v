(*! Aeneas tests/src/betree/src/betree.rs, commit 88e5db37: fragments of
    BeTree::apply, Internal::flush, Node::apply_messages and Node::lookup.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L14

    type Map<K, V> = List<(K, V)>;

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L17-L20

    pub(crate) enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L130

    pub(crate) type InternalContent = Map<Key, Message>;

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L156-L161

    struct Internal {
        id: NodeId,
        pivot: Key,
        left: Box<Node>,
        right: Box<Node>,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L167-L171

    struct Leaf {
        id: NodeId,
        /// The number of bindings in the node
        size: u64,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L179-L184

    enum Node {
        /// An internal node (with children).
        Internal(Internal),
        /// A leaf node.
        Leaf(Leaf),
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L187-L199

    struct Params {
        /// The minimum number of messages we flush to the children.
        /// We wait to reach 2 * min_flush_size before flushing to children.
        /// If one of the children doesn't receive a number of
        /// messages >= min_flush_size, we keep those messages in the parent
        /// node. Of course, at least one of the two children will receive
        /// flushed messages: this gives us that an internal node has at most
        /// 2 * min_flush_size pending messages - 1.
        min_flush_size: u64,
        /// The maximum number of bindings we can store in a leaf node (if we
        /// reach this number, we split).
        split_size: u64,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L201-L203

    struct NodeIdCounter {
        next_node_id: NodeId,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L218-L225

    pub struct BeTree {
        /// The parameters of the BeTree
        params: Params,
        /// Every node has a unique id: we keep a counter to generate fresh ids
        node_id_cnt: NodeIdCounter,
        /// The root of the tree
        root: Node,
    }

    Types, Rust -> LLBC:
    - [BeTree] -> [ttree = TPair tbool tpair_b]: field [root] is projection
      0, field [params] is projection 0 of projection 1, field [node_id_cnt]
      is projection 1 of projection 1 (not the declaration order);
    - [Node] -> [tbool] in BeTree::apply, Node::apply and Internal::flush;
      [Node] -> [tnode = TSum tbool tbool] in Node::apply_messages and
      Node::lookup: [Internal] is [Left], [Leaf] is [Right];
    - [Internal] -> [tpair_b = TPair tbool tbool] as [self] of
      Internal::flush: field [left] is projection 0, field [right] is
      projection 1, each [Box<Node>] a [tbool]; [Internal] -> [tbool]
      everywhere else; fields [id] and [pivot] are dropped;
    - [Leaf] -> [tbool], the bool of field [size]; field [id] is dropped;
    - [Params] -> [tbool], the result of the comparison with its field in
      the encoded [if] ([min_flush_size] in Internal::flush, [split_size] in
      Node::apply_messages);
    - [NodeIdCounter] -> [tbool]; field [next_node_id] is dropped;
    - [InternalContent = Map<Key, Message>] -> [tbool] in Node::lookup:
      [false] is [Nil], [true] is a [Cons] whose message for [key] is an
      [Upsert]; dropped everywhere else;
    - [Option<Value>] and [Value] -> [tbool]; [Key], [Message] and
      [List<(Key, Message)>] arguments are dropped.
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

From Stdlib Require Import List String Permutation.
Import ListNotations.
Open Scope string_scope.

Definition tshr_b : ty := TRef TShr tbool.
Definition ttree : ty := TPair tbool tpair_b.
Definition targs : ty := TPair tref_b (TPair tshr_b tref_b).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L589-L595

       fn apply<'a>(
           &'a mut self,
           params: &Params,
           node_id_cnt: &'a mut NodeIdCounter,
           key: Key,
           new_msg: Message,
       ) {

   Arguments, Rust -> LLBC: [self] is projection 0, [params] projection 0 of
   projection 1, [node_id_cnt] projection 1 of projection 1 of the one
   argument; [key] and [new_msg] are dropped. *)
Definition node_apply : fndecl := stub "node_apply" targs TUnit.

Lemma targs_stub_checks (pr : program)(n : string) : borrow_checks pr (stub n targs TUnit).
Proof. stub_intro. Qed.

Lemma node_apply_checks (pr : program) : borrow_checks pr node_apply.
Proof. apply targs_stub_checks. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L867-L870

       fn apply(&mut self, key: Key, msg: Message) {
           self.root
               .apply(&self.params, &mut self.node_id_cnt, key, msg)
       }

   Variables, Rust -> LLBC: [self] is [InVar]; [key] and [msg] are dropped;
   the call's argument tuple is [LocVar] ([&mut self.root] projection 0,
   [&self.params] projection 0 of projection 1, [&mut self.node_id_cnt]
   projection 1 of projection 1); the call's unit result is [RetVar]. *)
Definition apply : fndecl := {|
  name := "apply";
  arg := TRef TMut ttree; local := targs; ret := TUnit;
  body := block [
    (* self.root.apply(&self.params, &mut self.node_id_cnt, key, msg) *)
    $( locv . 0 ) ::= RvRefMut $( [*inv] . 0 );
    $( locv . 1 . 0 ) ::= RvRefShr $( [*inv] . 1 . 0 );
    $( locv . 1 . 1 ) ::= RvRefMut $( [*inv] . 1 . 1 );
    SCall $( retv ) "node_apply" (OpMove $( locv ));
    SRet]
|}.

Lemma apply_checks (pr : program)(Hf : In ("node_apply", node_apply) pr) :
  borrow_checks pr apply.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L601-L606

       fn apply_messages<'a>(
           &'a mut self,
           params: &Params,
           node_id_cnt: &'a mut NodeIdCounter,
           msgs: List<(Key, Message)>,
       ) {

   Arguments, Rust -> LLBC: as Node::apply's; [msgs] is dropped. *)
Definition apply_messages_sig : fndecl := stub "apply_messages" targs TUnit.

Lemma apply_messages_sig_checks (pr : program) : borrow_checks pr apply_messages_sig.
Proof. apply targs_stub_checks. Qed.

Definition tflush : ty := TPair (TRef TMut tpair_b) (TPair tshr_b tref_b).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L429-L434, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L439-L441,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L445, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L452-L454

       fn flush<'a>(
           &'a mut self,
           params: &Params,
           node_id_cnt: &'a mut NodeIdCounter,
           content: Map<Key, Message>,
       ) -> Map<Key, Message> {
           ...
           if len_left >= params.min_flush_size {
               // Flush to the left
               self.left.apply_messages(params, node_id_cnt, msgs_left);
               ...
                   self.right.apply_messages(params, node_id_cnt, msgs_right);
               ...
           } else {
               // Don't flush to the left: we necessarily flush to the right
               self.right.apply_messages(params, node_id_cnt, msgs_right);
               ...
           }
       }

   Variables, Rust -> LLBC: [self] is projection 0 of [InVar], [params]
   projection 0 of projection 1 of [InVar], [node_id_cnt] projection 1 of
   projection 1 of [InVar]; [content], [msgs_left], [msgs_right] and the
   returned list are dropped; the argument tuple of each apply_messages
   call is [LocVar], its unit result [RetVar].  [len_left >=
   params.min_flush_size] is a match on [*params].  The test of line 444 is
   dropped and its then-branch, line 445, taken. *)
Definition flush : fndecl := {|
  name := "flush";
  arg := tflush; local := targs; ret := TUnit;
  body := block [
    (* if len_left >= params.min_flush_size *)
    IF $( *[inv . 1 . 0] )
    THEN (block [
         (* self.left.apply_messages(params, node_id_cnt, msgs_left); *)
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 0 );
         $( locv . 1 . 0 ) ::= RvRefShr $( *[inv . 1 . 0] );
         $( locv . 1 . 1 ) ::= RvRefMut $( *[inv . 1 . 1] );
         SCall $( retv ) "apply_messages" (OpMove $( locv ));
         (* self.right.apply_messages(params, node_id_cnt, msgs_right); *)
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 1 );
         $( locv . 1 . 0 ) ::= RvRefShr $( *[inv . 1 . 0] );
         $( locv . 1 . 1 ) ::= RvRefMut $( *[inv . 1 . 1] );
         SCall $( retv ) "apply_messages" (OpMove $( locv ))])
    (* else *)
    ELSE (block [
         (* self.right.apply_messages(params, node_id_cnt, msgs_right); *)
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 1 );
         $( locv . 1 . 0 ) ::= RvRefShr $( *[inv . 1 . 0] );
         $( locv . 1 . 1 ) ::= RvRefMut $( *[inv . 1 . 1] );
         SCall $( retv ) "apply_messages" (OpMove $( locv ))]);
    (* } *)
    SRet]
|}.

Lemma flush_checks (pr : program)(Hf : In ("apply_messages", apply_messages_sig) pr) :
  borrow_checks pr flush.
Proof.
  borrow_check.
Qed.

Definition tnode : ty := TSum tbool tbool.
Definition targs_shr : ty := TPair tshr_b (TPair tshr_b tref_b).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L429-L434

       fn flush<'a>(
           &'a mut self,
           params: &Params,
           node_id_cnt: &'a mut NodeIdCounter,
           content: Map<Key, Message>,
       ) -> Map<Key, Message> {

   Arguments, Rust -> LLBC: as Node::apply's, with [self : &mut Internal];
   [content] and the result are dropped. *)
Definition flush_sig : fndecl := stub "flush" targs TUnit.

Lemma flush_sig_checks (pr : program) : borrow_checks pr flush_sig.
Proof. apply targs_stub_checks. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L378-L383

       fn split(
           &self,
           content: Map<Key, Value>,
           params: &Params,
           node_id_cnt: &mut NodeIdCounter,
       ) -> Internal {

   Arguments, Rust -> LLBC: [self] is projection 0, [params] projection 0 of
   projection 1, [node_id_cnt] projection 1 of projection 1 of the one
   argument; [content] is dropped. *)
Definition split : fndecl := stub "split" targs_shr tbool.

Lemma split_checks (pr : program) : borrow_checks pr split.
Proof. stub_intro. Qed.

Definition tapply : ty := TPair (TRef TMut tnode) (TPair tshr_b tref_b).
Definition tapply_local : ty := TPair tref_b (TPair targs_shr (TPair targs tbool)).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L601-L608, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L616-L618,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L622-L625, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L630,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L639

       fn apply_messages<'a>(
           &'a mut self,
           params: &Params,
           node_id_cnt: &'a mut NodeIdCounter,
           msgs: List<(Key, Message)>,
       ) {
           match self {
               Node::Leaf(node) => {
                   ...
                   if len >= 2 * params.split_size {
                       // Split
                       let new_node = node.split(content, params, node_id_cnt);
                       ...
                       *self = Node::Internal(new_node);
                   } else {
                       // Update the size if necessary
                       node.size = len;
                       ...
                   }
               }
               Node::Internal(node) => {
                   ...
                       content = node.flush(params, node_id_cnt, content);
                   ...
               }
           }
       }

   Variables, Rust -> LLBC: [self] is projection 0 of [InVar], [params]
   projection 0 of projection 1 of [InVar], [node_id_cnt] projection 1 of
   projection 1 of [InVar]; [msgs], [content], [len], [num_msgs] and the
   disk calls are dropped.  The Leaf arm's [node] is projection 0 of
   [LocVar]; split's argument tuple is projection 0 of projection 1 of
   [LocVar]; flush's argument tuple is projection 0 of projection 1 of
   projection 1 of [LocVar]; [new_node] is projection 1 of projection 1 of
   projection 1 of [LocVar]; the unit results are [RetVar].  [len >= 2 *
   params.split_size] is a match on [*params]; [node.size = len] is a write
   of [true].  The test of line 638 is dropped and its then-branch, line
   639, taken. *)
Definition apply_messages : fndecl := {|
  name := "apply_messages";
  arg := tapply; local := tapply_local; ret := TUnit;
  body := block [
    (* match self *)
    SMatch $( *[inv . 0] )
      (* Node::Internal(node) => node.flush(params, node_id_cnt, content) *)
      (block [
         $( locv . 1 . 1 . 0 . 0 ) ::=
                 RvRefMut $( [*[inv . 0]] . 0 );
         $( locv . 1 . 1 . 0 . 1 . 0 ) ::=
                 RvRefShr $( *[inv . 1 . 0] );
         $( locv . 1 . 1 . 0 . 1 . 1 ) ::=
                 RvRefMut $( *[inv . 1 . 1] );
         SCall $( retv ) "flush" (OpMove $( locv . 1 . 1 . 0 ))])
      (block [
         (* Node::Leaf(node) => *)
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 1 );
         (* if len >= 2 * params.split_size *)
         IF $( *[inv . 1 . 0] )
         THEN (block [
              (* let new_node = node.split(content, params, node_id_cnt); *)
              $( locv . 1 . 0 . 0 ) ::= RvRefShr $( *[locv . 0] );
              $( locv . 1 . 0 . 1 . 0 ) ::=
                      RvRefShr $( *[inv . 1 . 0] );
              $( locv . 1 . 0 . 1 . 1 ) ::=
                      RvRefMut $( *[inv . 1 . 1] );
              SCall $( locv . 1 . 1 . 1 ) "split" (OpMove $( locv . 1 . 0 ));
              (* *self = Node::Internal(new_node); *)
              $( *[inv . 0] ) ::=
                      RvOp (OpLeft (OpMove $( locv . 1 . 1 . 1 )) tbool)])
         (* else *)
         ELSE (
           (* node.size = len; *)
           $( *[locv . 0] ) ::= RvOp op_true)]);
    (* } *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma apply_messages_checks (pr : program)
  (Hfl : In ("flush", flush_sig) pr)(Hsp : In ("split", split) pr) :
  borrow_checks pr apply_messages.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L36

   fn load_internal_node(id: NodeId) -> InternalContent {

   [id] is dropped. *)
Definition load_internal_node : fndecl := stub "load_internal_node" TUnit tbool.
(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L792-L795

       fn lookup_first_message_for_key<'a>(
           key: Key,
           mut msgs: &'a mut Map<Key, Message>,
       ) -> &'a mut Map<Key, Message> {

   [key] is dropped. *)
Definition lookup_first_message_for_key : fndecl := stub "lookup_first_message_for_key" tref_b tref_b.
(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L414

       fn lookup_in_children(&mut self, key: Key) -> Option<Value> {

   [key] is dropped. *)
Definition lookup_in_children : fndecl := stub "lookup_in_children" tref_b tbool.
(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L820

       fn apply_upserts(msgs: &mut Map<Key, Message>, mut prev: Option<Value>, key: Key) -> Value {

   [msgs] is projection 0, [prev] projection 1 of the one argument; [key] is
   dropped. *)
Definition apply_upserts : fndecl := stub "apply_upserts" (TPair tref_b tbool) tbool.
(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L41

   fn store_internal_node(id: NodeId, content: InternalContent) {

   [id] is dropped. *)
Definition store_internal_node : fndecl := stub "store_internal_node" tbool TUnit.

Lemma load_internal_node_checks (pr : program) : borrow_checks pr load_internal_node.
Proof. stub_intro. Qed.

Lemma lookup_first_message_for_key_checks (pr : program) : borrow_checks pr lookup_first_message_for_key.
Proof. stub_intro. Qed.

Lemma lookup_in_children_checks (pr : program) : borrow_checks pr lookup_in_children.
Proof. stub_intro. Qed.

Lemma apply_upserts_checks (pr : program) : borrow_checks pr apply_upserts.
Proof. stub_intro. Qed.

Lemma store_internal_node_checks (pr : program) : borrow_checks pr store_internal_node.
Proof. stub_intro. Qed.

Definition tlookup_local : ty := TPair tbool (TPair tref_b (TPair tref_b (TPair tbool TUnit))).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L712-L714, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L720,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L722, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L739-L745,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L767, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L773,
   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L775, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L777

       fn lookup<'a>(&'a mut self, key: Key) -> Option<Value> {
           match self {
               Node::Leaf(node) => {
                   ...
               }
               Node::Internal(node) => {
                   ...
                   let mut msgs = load_internal_node(node.id);
                   ...
                   let pending = Node::lookup_first_message_for_key(key, &mut msgs);
                   match pending {
                       List::Nil => {
                           // Nothing: dive into the children
                           node.lookup_in_children(key)
                       }
                       List::Cons((k, msg), _) => {
                           ...
                                       let v = node.lookup_in_children(key);
                                       ...
                                       let v = Node::apply_upserts(pending, v, key);
                                       ...
                                       store_internal_node(node.id, msgs);
                                       ...
                                       Option::Some(v)
                           ...
                   }
               }
           }
       }

   Variables, Rust -> LLBC: [self] is [InVar]; [key] is dropped; [msgs] is
   projection 0 of [LocVar]; [pending], and before it the temporary [&mut
   msgs], is projection 0 of projection 1 of [LocVar]; the temporary [&mut]
   of the Internal arm's node, [self] of lookup_in_children, is projection
   0 of projection 1 of projection 1 of [LocVar]; the first [v] is
   projection 0 of projection 1 of projection 1 of projection 1 of
   [LocVar]; store_internal_node's unit result is projection 1 of
   projection 1 of projection 1 of projection 1 of [LocVar]; the second
   [v], and the result, is [RetVar]; [Some(v)] is [v].  The Leaf arm, lines
   715-718, returns [false].  [match pending] is a match on [ *pending]:
   [Left] is the [Nil] arm, [Right] the [Upsert] arm of lines 767-777; the
   lines 746-766 between them, with the [*k != key], [Insert] and [Delete]
   cases, are dropped. *)
Definition lookup : fndecl := {|
  name := "lookup";
  arg := TRef TMut tnode; local := tlookup_local; ret := tbool;
  body :=
    (* match self *)
    SMatch $( *inv )
      (* Node::Internal(node) => *)
      (block [
         (* let mut msgs = load_internal_node(node.id); *)
         SCall $( locv . 0 ) "load_internal_node" OpUnit;
         (* let pending = Node::lookup_first_message_for_key(key, &mut msgs); *)
         $( locv . 1 . 0 ) ::= RvRefMut $( locv . 0 );
         SCall $( locv . 1 . 0 ) "lookup_first_message_for_key"
               (OpMove $( locv . 1 . 0 ));
         (* match pending *)
         SMatch $( *[locv . 1 . 0] )
           (block [
              (* List::Nil => node.lookup_in_children(key) *)
              $( locv . 1 . 1 . 0 ) ::= RvRefMut $( [*inv] . 0 );
              SCall $( retv ) "lookup_in_children" (OpMove $( locv . 1 . 1 . 0 ));
              SRet])
           (block [
              (* let v = node.lookup_in_children(key); *)
              $( locv . 1 . 1 . 0 ) ::= RvRefMut $( [*inv] . 0 );
              SCall $( locv . 1 . 1 . 1 . 0 ) "lookup_in_children"
                    (OpMove $( locv . 1 . 1 . 0 ));
              (* let v = Node::apply_upserts(pending, v, key); *)
              SCall $( retv ) "apply_upserts"
                    (OpPair (OpMove $( locv . 1 . 0 ))
                            (OpMove $( locv . 1 . 1 . 1 . 0 )));
              (* store_internal_node(node.id, msgs) *)
              SCall $( locv . 1 . 1 . 1 . 1 ) "store_internal_node"
                    (OpMove $( locv . 0 ));
              (* Option::Some(v) *)
              SRet])])
      (* Node::Leaf(node) => ... *)
      (block [
         $( retv ) ::= RvOp op_false;
         SRet])
|}.

Lemma lookup_checks (pr : program)
  (Hld : In ("load_internal_node", load_internal_node) pr)
  (Hfm : In ("lookup_first_message_for_key", lookup_first_message_for_key) pr)
  (Hlc : In ("lookup_in_children", lookup_in_children) pr)
  (Hau : In ("apply_upserts", apply_upserts) pr)
  (Hst : In ("store_internal_node", store_internal_node) pr) :
  borrow_checks pr lookup.
Proof.
  borrow_check.
Qed.
