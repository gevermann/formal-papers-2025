module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fort, David Nowak, Vlad Rusu,
   "Pleasant Imperative Program Proofs with GallinaC", arXiv:2509.13019,
   https://arxiv.org/abs/2509.13019, DOI: https://doi.org/10.4204/EPTCS.427.2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13019.SeparationLogic

/-!
# In-Place Linked-List Reversal in Shallow GallinaC

Formalization of Section 2 (`sec:running`, `fig:programs`, `main.tex:149-211`) and the prototype
correctness claim (`main.tex:142-144, 632-634`) of Frédéric Fort, David Nowak, and Vlad Rusu,
*Pleasant Imperative Program Proofs with GallinaC* (`arXiv:2509.13019`,
DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `linkedList ptr xs`: separation-logic representation of a singly-linked list of 2-word nodes
  (`val` at `p + 0`, `next` pointer at `p + 1`, terminated by `Ptr.null`, `main.tex:184-185`).
- `derefNext`, `reverseCond`, `reverse`: shallow GallinaC list reversal matching the prose
  specification (`main.tex:181-206`, updating the current node's `next` field at `curr + 1`).
- `reverseLiteral`: exact literal translation of `fig:programs` (`main.tex:154-174`), which writes
  to `ptr + 1` instead of `curr + 1` on `main.tex:170`.

## Main results

- `reverse_hoare`: separation-logic partial-correctness specification
  `{{ linkedList ptr xs }} reverse ptr {{ fun res ↦ linkedList res xs.reverse }}` for lists of
  arbitrary unknown length.
- `reverse_hoare_frame`: framed specification for any disjoint frame predicate `R`.
- `reverse_terminates`: total correctness (crash-free termination with exact reversal and
  preserved outer store) for every linked list `xs`.
- `reverseLiteral_fails_on_two_node_list`: compiling counterexample demonstrating that the literal
  `write_ptr (ptr + 1) prev` line in `fig:programs` (`main.tex:170`) fails to reverse a concrete
  2-node linked list `[Val.uint 10, Val.uint 20]` (creating a self-cycle at `p1 + 1` and leaving
  `p2 + 1 = NULL`).
-/

public section

namespace Papers.arxiv_2509_13019

/-- Dynamic pointer extraction helper in the `Program State` monad. -/
@[expose]
public def expectPtr (v : Val) : Program State Ptr :=
  match v with
  | .ptr p => ret p
  | _ => fail

/-- Extracting a pointer from `Val.ptr p` returns `p`. -/
@[simp] theorem expectPtr_ptr (p : Ptr) : expectPtr (.ptr p) = ret p := rfl
/-- Extracting a pointer from `Val.unit` fails. -/
@[simp] theorem expectPtr_unit : expectPtr .unit = fail := rfl
/-- Extracting a pointer from `Val.bool b` fails. -/
@[simp] theorem expectPtr_bool (b : Bool) : expectPtr (.bool b) = fail := rfl
/-- Extracting a pointer from `Val.uint n` fails. -/
@[simp] theorem expectPtr_uint (n : BitVec 64) : expectPtr (.uint n) = fail := rfl

/-- Dynamic boolean extraction helper in the `Program State` monad. -/
@[expose]
public def expectBool (v : Val) : Program State Bool :=
  match v with
  | .bool b => ret b
  | _ => fail

/-- Extracting a boolean from `Val.bool b` returns `b`. -/
@[simp] theorem expectBool_bool (b : Bool) : expectBool (.bool b) = ret b := rfl
/-- Extracting a boolean from `Val.unit` fails. -/
@[simp] theorem expectBool_unit : expectBool .unit = fail := rfl
/-- Extracting a boolean from `Val.uint n` fails. -/
@[simp] theorem expectBool_uint (n : BitVec 64) : expectBool (.uint n) = fail := rfl
/-- Extracting a boolean from `Val.ptr p` fails. -/
@[simp] theorem expectBool_ptr (p : Ptr) : expectBool (.ptr p) = fail := rfl

/-- Dynamic unit extraction helper in the `Program State` monad. -/
@[expose]
public def expectUnit (v : Val) : Program State Unit :=
  match v with
  | .unit => ret ()
  | _ => fail

/-- Extracting unit from `Val.unit` returns `()`. -/
@[simp] theorem expectUnit_unit : expectUnit .unit = ret () := rfl
/-- Extracting unit from `Val.bool b` fails. -/
@[simp] theorem expectUnit_bool (b : Bool) : expectUnit (.bool b) = fail := rfl
/-- Extracting unit from `Val.uint n` fails. -/
@[simp] theorem expectUnit_uint (n : BitVec 64) : expectUnit (.uint n) = fail := rfl
/-- Extracting unit from `Val.ptr p` fails. -/
@[simp] theorem expectUnit_ptr (p : Ptr) : expectUnit (.ptr p) = fail := rfl

/-- Read mutable store variable `v` and extract its pointer value. -/
@[expose]
public def readVarPtr (v : String) : Program State Ptr :=
  bind (readVar v) expectPtr

/-- Characterization of `readVarPtr`. -/
theorem readVarPtr_eq (v : String) : readVarPtr v = bind (readVar v) expectPtr := rfl

/-- Shift a pointer forward by `k` words inside `Program State`, failing on `Ptr.null`. -/
@[expose]
public def ptrShiftFwProg (p : Ptr) (k : ℕ) : Program State Ptr :=
  match ptrShiftFw p k with
  | none => fail
  | some p' => ret p'

/-- Shifting `Ptr.null` forward in `Program State` fails. -/
@[simp] theorem ptrShiftFwProg_null (k : ℕ) : ptrShiftFwProg Ptr.null k = fail := rfl

/-- Shifting `Ptr.addr b off` forward by `k` in `Program State` returns `Ptr.addr b (off + k)`. -/
@[simp] theorem ptrShiftFwProg_addr (b off k : ℕ) :
    ptrShiftFwProg (Ptr.addr b off) k = ret (Ptr.addr b (off + k)) := rfl

/-- Characterization of `ptrShiftFwProg`. -/
theorem ptrShiftFwProg_eq (p : Ptr) (k : ℕ) :
    ptrShiftFwProg p k =
      match ptrShiftFw p k with
      | none => fail
      | some p' => ret p' := rfl

/-- Separation-logic representation of a singly-linked list starting at pointer `p` with payload
values `xs` (`main.tex:182-185`). Each node occupies two consecutive words `(b, off)` (value) and
`(b, off + 1)` (pointer to the next node), ending at `Ptr.null`. -/
public def linkedList : Ptr → List Val → Pred
  | p, [] => fun s ↦ p = Ptr.null ∧ s.heap = Heap.empty
  | p, v :: vs => fun s ↦ ∃ (b : BlockId) (off : ℕ) (next : Ptr),
      p = Ptr.addr b off ∧
      star (pointsTo (Ptr.addr b off) v)
        (star (pointsTo (Ptr.addr b (off + 1)) (Val.ptr next)) (linkedList next vs)) s

/-- `linkedList` for an empty list forces `p = Ptr.null` and an empty heap. -/
theorem linkedList_nil_iff (p : Ptr) (s : State) :
    linkedList p [] s ↔ p = Ptr.null ∧ s.heap = Heap.empty := Iff.rfl

/-- Characterization of `linkedList` on a nonempty list `v :: vs`. -/
theorem linkedList_cons_iff (p : Ptr) (v : Val) (vs : List Val) (s : State) :
    linkedList p (v :: vs) s ↔
      ∃ (b : BlockId) (off : ℕ) (next : Ptr),
        p = Ptr.addr b off ∧
        star (pointsTo (Ptr.addr b off) v)
          (star (pointsTo (Ptr.addr b (off + 1)) (Val.ptr next)) (linkedList next vs)) s :=
  Iff.rfl

/-- `linkedList` for a nonempty list forces `p` to be a non-null provenance address. -/
theorem linkedList_cons_ne_null {p : Ptr} {v : Val} {vs : List Val} {s : State}
    (h : linkedList p (v :: vs) s) : p ≠ Ptr.null := by
  rcases h with ⟨b, off, next, rfl, _⟩
  exact Ptr.noConfusion

/-- A null pointer in `linkedList` must represent the empty list `[]`. -/
theorem linkedList_null_eq_nil {xs : List Val} {s : State}
    (h : linkedList Ptr.null xs s) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons v vs => exact False.elim (linkedList_cons_ne_null h rfl)

/-- A non-null pointer in `linkedList` must represent a nonempty list. -/
theorem linkedList_ne_null_exists_cons {p : Ptr} {xs : List Val} {s : State}
    (hp : p ≠ Ptr.null) (h : linkedList p xs s) :
    ∃ v vs, xs = v :: vs := by
  cases xs with
  | nil => exact False.elim (hp h.1)
  | cons v vs => exact ⟨v, vs, rfl⟩

/-- `linkedList` depends only on the heap, not on the variable store. -/
theorem linkedList_store_independent (p : Ptr) (xs : List Val) (σ₁ σ₂ : Store) (h : Heap)
    (hl : linkedList p xs ⟨σ₁, h⟩) :
    linkedList p xs ⟨σ₂, h⟩ := by
  induction xs generalizing p σ₁ h with
  | nil => exact hl
  | cons v vs ih =>
    rcases hl with ⟨b, off, next, rfl, hstar⟩
    rw [star_iff] at hstar
    rcases hstar with ⟨s₁, s₂, _, _, hp₁, hpt₀, hstar₂⟩
    rw [star_iff] at hstar₂
    rcases hstar₂ with ⟨s₃, s₄, _, _, hp₂, hpt₁, htail⟩
    rw [pointsTo_iff] at hpt₀ hpt₁
    rcases hpt₀ with ⟨b₀, off₀, hEq₀, hh₀⟩
    rcases hpt₁ with ⟨b₁, off₁, hEq₁, hh₁⟩
    refine ⟨b, off, next, rfl, star_iff.mpr ⟨⟨σ₂, s₁.heap⟩, ⟨σ₂, s₂.heap⟩, rfl, rfl, hp₁,
      pointsTo_iff.mpr ⟨b₀, off₀, hEq₀, hh₀⟩,
      star_iff.mpr ⟨⟨σ₂, s₃.heap⟩, ⟨σ₂, s₄.heap⟩, rfl, rfl, hp₂,
        pointsTo_iff.mpr ⟨b₁, off₁, hEq₁, hh₁⟩, ih next s₄.store s₄.heap htail⟩⟩⟩

/-- Helper `deref_next` (`fig:programs`, `main.tex:157-160`): reads pointer `node` and loads the
next pointer stored at `node + 1`. -/
@[expose]
public def derefNext : Program State Ptr :=
  bind (readVarPtr "node") fun p ↦
    bind (ptrShiftFwProg p 1) fun p1 ↦
      bind (readPtr p1) expectPtr

/-- Expanding `derefNext` into monadic primitives. -/
theorem derefNext_eq :
    derefNext =
      bind (readVarPtr "node") fun p ↦
        bind (ptrShiftFwProg p 1) fun p1 ↦
          bind (readPtr p1) expectPtr := rfl

/-- Loop condition `cond` (`fig:programs`, `main.tex:162-164`): checks `node ≠ NULL`. -/
@[expose]
public def reverseCond : Program State Bool :=
  bind (readVarPtr "node") fun curr ↦
    ret (decide (curr ≠ Ptr.null))

/-- Expanding `reverseCond` into monadic primitives. -/
theorem reverseCond_eq :
    reverseCond =
      bind (readVarPtr "node") fun curr ↦ ret (decide (curr ≠ Ptr.null)) := rfl

/-- Loop body of `reverse` following the prose specification (`main.tex:201-205`): updates the
current node's `next` field at `curr + 1` to `prev`, then advances `node` and `new_next`. -/
@[expose]
public def reverseBody : Program State Unit :=
  bind (readVarPtr "node") fun curr ↦
    bind derefNext fun next ↦
      bind (readVarPtr "new_next") fun prev ↦
        bind (ptrShiftFwProg curr 1) fun currNext ↦
          seq (writePtr currNext (Val.ptr prev))
            (seq (writeVar "node" (Val.ptr next))
              (writeVar "new_next" (Val.ptr curr)))

/-- Expanding `reverseBody` into monadic primitives. -/
theorem reverseBody_eq :
    reverseBody =
      bind (readVarPtr "node") fun curr ↦
        bind derefNext fun next ↦
          bind (readVarPtr "new_next") fun prev ↦
            bind (ptrShiftFwProg curr 1) fun currNext ↦
              seq (writePtr currNext (Val.ptr prev))
                (seq (writeVar "node" (Val.ptr next))
                  (writeVar "new_next" (Val.ptr curr))) := rfl

/-- In-place singly-linked list reversal in shallow GallinaC (`fig:programs`, `main.tex:154-206`,
with `curr + 1` on the write step per `main.tex:201-202`). -/
@[expose]
public noncomputable def reverse (ptr : Ptr) : Program State Ptr :=
  varBind "node" (ret (Val.ptr ptr))
    (varBind "new_next" (ret (Val.ptr Ptr.null))
      (seq (whileProg reverseCond reverseBody)
        (readVarPtr "new_next")))

/-- Expanding `reverse ptr` into monadic primitives. -/
theorem reverse_eq (ptr : Ptr) :
    reverse ptr =
      varBind "node" (ret (Val.ptr ptr))
        (varBind "new_next" (ret (Val.ptr Ptr.null))
          (seq (whileProg reverseCond reverseBody)
            (readVarPtr "new_next"))) := rfl

/-- Exact literal loop body of `fig:programs` (`main.tex:166-173`), which writes to `ptr + 1`
(the initial entry pointer) rather than `curr + 1` at `main.tex:170`. -/
@[expose]
public def reverseLiteralBody (ptr : Ptr) : Program State Unit :=
  bind (readVarPtr "node") fun curr ↦
    bind derefNext fun next ↦
      bind (readVarPtr "new_next") fun prev ↦
        bind (ptrShiftFwProg ptr 1) fun ptrNext ↦
          seq (writePtr ptrNext (Val.ptr prev))
            (seq (writeVar "node" (Val.ptr next))
              (writeVar "new_next" (Val.ptr curr)))

/-- Exact literal translation of `reverse` from `fig:programs` (`main.tex:154-174`). -/
@[expose]
public noncomputable def reverseLiteral (ptr : Ptr) : Program State Ptr :=
  varBind "node" (ret (Val.ptr ptr))
    (varBind "new_next" (ret (Val.ptr Ptr.null))
      (seq (whileProg reverseCond (reverseLiteralBody ptr))
        (readVarPtr "new_next")))

private theorem heapLocal_expectPtr (v : Val) : HeapLocal (expectPtr v) := by
  cases v <;> simp [expectPtr, heapLocal_ret, heapLocal_fail]

private theorem heapLocal_ptrShiftFwProg (p : Ptr) (k : ℕ) : HeapLocal (ptrShiftFwProg p k) := by
  cases p <;> simp [heapLocal_ret, heapLocal_fail]

private theorem heapLocal_readVarPtr (v : String) : HeapLocal (readVarPtr v) :=
  heapLocal_bind (heapLocal_readVar v) heapLocal_expectPtr

private theorem modifiesVars_expectPtr (vars : Set String) (v : Val) :
    ModifiesVars vars (expectPtr v) := by
  cases v with
  | ptr p => exact modifiesVars_ret vars p
  | unit | bool _ | uint _ =>
    rw [modifiesVars_iff]
    intro _ _ _ hmem
    simp [expectPtr, fail_eval] at hmem

private theorem modifiesVars_ptrShiftFwProg (vars : Set String) (p : Ptr) (k : ℕ) :
    ModifiesVars vars (ptrShiftFwProg p k) := by
  cases p with
  | null =>
    rw [modifiesVars_iff]
    intro _ _ _ hmem
    simp [fail_eval] at hmem
  | addr b off =>
    exact modifiesVars_ret vars (Ptr.addr b (off + k))

private theorem modifiesVars_readVarPtr (vars : Set String) (v : String) :
    ModifiesVars vars (readVarPtr v) :=
  modifiesVars_bind (modifiesVars_readVar vars v) (modifiesVars_expectPtr vars)

/-- `reverse ptr` is heap-local (satisfies safety monotonicity and the frame property). -/
theorem reverse_heapLocal (ptr : Ptr) : HeapLocal (reverse ptr) := by
  refine heapLocal_varBind "node" (heapLocal_ret _)
    (heapLocal_varBind "new_next" (heapLocal_ret _)
      (heapLocal_seq (heapLocal_whileProg ?_ ?_) (heapLocal_readVarPtr "new_next")))
  · exact heapLocal_bind (heapLocal_readVarPtr "node") (fun _ ↦ heapLocal_ret _)
  · refine heapLocal_bind (heapLocal_readVarPtr "node") fun curr ↦
      heapLocal_bind (heapLocal_bind (heapLocal_readVarPtr "node") fun p ↦
        heapLocal_bind (heapLocal_ptrShiftFwProg p 1) fun p1 ↦
          heapLocal_bind (heapLocal_readPtr p1) heapLocal_expectPtr) fun next ↦
        heapLocal_bind (heapLocal_readVarPtr "new_next") fun prev ↦
          heapLocal_bind (heapLocal_ptrShiftFwProg curr 1) fun currNext ↦
            heapLocal_seq (heapLocal_writePtr currNext _)
              (heapLocal_seq (heapLocal_writeVar "node" _) (heapLocal_writeVar "new_next" _))

/-- `reverse ptr` modifies no externally visible store variables because `"node"` and `"new_next"`
are lexically scoped via `varBind`. -/
theorem reverse_modifiesVars_empty (ptr : Ptr) : ModifiesVars ∅ (reverse ptr) := by
  refine modifiesVars_varBind "node" (modifiesVars_ret _ _)
    (modifiesVars_varBind "new_next" (modifiesVars_ret _ _)
      (modifiesVars_seq (modifiesVars_whileProg ?_ ?_) (modifiesVars_readVarPtr _ "new_next")))
  · exact modifiesVars_bind (modifiesVars_readVarPtr _ "node") (fun _ ↦ modifiesVars_ret _ _)
  · refine modifiesVars_bind (modifiesVars_readVarPtr _ "node") fun curr ↦
      modifiesVars_bind (modifiesVars_bind (modifiesVars_readVarPtr _ "node") fun p ↦
        modifiesVars_bind (modifiesVars_ptrShiftFwProg _ p 1) fun p1 ↦
          modifiesVars_bind (modifiesVars_readPtr _ p1) (modifiesVars_expectPtr _)) fun next ↦
        modifiesVars_bind (modifiesVars_readVarPtr _ "new_next") fun prev ↦
          modifiesVars_bind (modifiesVars_ptrShiftFwProg _ curr 1) fun currNext ↦
            modifiesVars_seq (modifiesVars_writePtr _ currNext _)
              (modifiesVars_seq
                (modifiesVars_writeVar (by simp : "node" ∈ insert "new_next" (insert "node" ∅)) _)
                (modifiesVars_writeVar
                  (by simp : "new_next" ∈ insert "new_next" (insert "node" ∅)) _))

/-- Separation-logic loop invariant for `reverse`: the remaining list at `node` and the reversed
prefix at `new_next` occupy disjoint heaps and concatenate to the original list `xs`. -/
private def revInv (xs : List Val) : Pred :=
  fun s ↦ ∃ (curr prev : Ptr) (rem acc : List Val),
    xs = acc.reverse ++ rem ∧
    s.store "node" = some (Val.ptr curr) ∧
    s.store "new_next" = some (Val.ptr prev) ∧
    star (linkedList curr rem) (linkedList prev acc) s

/-- Condition postcondition recording the boolean result `curr ≠ NULL`. -/
private def revCondPost (xs : List Val) (b : Bool) : Pred :=
  fun s ↦ ∃ (curr prev : Ptr) (rem acc : List Val),
    xs = acc.reverse ++ rem ∧
    s.store "node" = some (Val.ptr curr) ∧
    s.store "new_next" = some (Val.ptr prev) ∧
    b = decide (curr ≠ Ptr.null) ∧
    star (linkedList curr rem) (linkedList prev acc) s

/-- One-step operational lemma for `reverseBody`: given `curr = Ptr.addr b off` at the head of
`v :: rem'`, `reverseBody` succeeds deterministically, moving node `curr` onto `acc`. -/
private theorem reverseBody_step
    {b : BlockId} {off : ℕ} {v : Val} {rem' acc : List Val} {prev : Ptr} {s : State}
    (hnode : s.store "node" = some (Val.ptr (Ptr.addr b off)))
    (hnew : s.store "new_next" = some (Val.ptr prev))
    (hstar : star (linkedList (Ptr.addr b off) (v :: rem')) (linkedList prev acc) s) :
    ∃ (next : Ptr) (s' : State),
      reverseBody s = Part.some (Option.some ((), s')) ∧
      s'.store = (s.store.set "node" (Val.ptr next)).set "new_next" (Val.ptr (Ptr.addr b off)) ∧
      star (linkedList next rem') (linkedList (Ptr.addr b off) (v :: acc)) s' := by
  rw [star_iff] at hstar
  rcases hstar with ⟨s₁, s₂, hst₁, hst₂, hp₁, ⟨b', off', next, hEq, hstar₂⟩, hacc⟩
  cases hEq
  rw [star_iff] at hstar₂
  rcases hstar₂ with ⟨s_v, s_rest, _, _, hp₂, hpt₀, hstar₃⟩
  rw [star_iff] at hstar₃
  rcases hstar₃ with ⟨s_n, s_rem, _, _, hp₃, hpt₁, hrem⟩
  rw [pointsTo_iff] at hpt₀ hpt₁
  rcases hpt₀ with ⟨b₀, off₀, hEq₀, hhv⟩
  cases hEq₀
  rcases hpt₁ with ⟨b₁, off₁, hEq₁, hhn⟩
  cases hEq₁
  have hcell_rest : s_rest.heap.cells (b, off + 1) = some (Val.ptr next) :=
    hp₃.cells_left_some (by rw [hhn]; simp)
  have hcell_s1 : s₁.heap.cells (b, off + 1) = some (Val.ptr next) :=
    hp₂.comm.cells_left_some hcell_rest
  have hcell_s : s.heap.cells (b, off + 1) = some (Val.ptr next) :=
    hp₁.cells_left_some hcell_s1
  let h' : Heap := s.heap.writeCell (b, off + 1) (Val.ptr prev)
  let σ₁ : Store := s.store.set "node" (Val.ptr next)
  let σ₂ : Store := σ₁.set "new_next" (Val.ptr (Ptr.addr b off))
  let s' : State := ⟨σ₂, h'⟩
  have heval : reverseBody s = Part.some (Option.some ((), s')) := by
    simp [reverseBody, readVarPtr, derefNext, readVar_eval, expectPtr, ptrShiftFwProg,
      readPtr_eval, writePtr_eval, writeVar_eval, bind_eval, seq_eq_bind, ret_eval,
      hnode, hnew, hcell_s, h', σ₁, σ₂, s']
  have hsn_write : s_n.heap.writeCell (b, off + 1) (Val.ptr prev) =
      Heap.singletonCell (b, off + 1) (Val.ptr prev) := by
    apply Heap.ext
    · funext ℓ
      by_cases hℓ : ℓ = (b, off + 1)
      · subst hℓ; simp
      · simp [hℓ, hhn]
    · funext blk
      simp [hhn]
  have hp₃' : Heap.Partition (s_rest.heap.writeCell (b, off + 1) (Val.ptr prev))
      (Heap.singletonCell (b, off + 1) (Val.ptr prev)) s_rem.heap := by
    rw [← hsn_write]
    exact Heap.writeCell_partition hp₃ (v₀ := Val.ptr next) (by rw [hhn]; simp) (Val.ptr prev)
  have hp₂' : Heap.Partition (s₁.heap.writeCell (b, off + 1) (Val.ptr prev))
      s_v.heap (s_rest.heap.writeCell (b, off + 1) (Val.ptr prev)) :=
    (Heap.writeCell_partition hp₂.comm hcell_rest (Val.ptr prev)).comm
  have hp₁' : Heap.Partition h' (s₁.heap.writeCell (b, off + 1) (Val.ptr prev)) s₂.heap :=
    Heap.writeCell_partition hp₁ hcell_s1 (Val.ptr prev)
  obtain ⟨h_n_rem_2, hpA, hpB⟩ := Heap.Partition.assoc_left hp₁' hp₂'
  obtain ⟨h_rem_2, hpC, hpD⟩ := Heap.Partition.assoc_left hpB hp₃'
  obtain ⟨h_n_2, hpE, hpF⟩ := Heap.Partition.assoc_right hpC hpD.comm
  obtain ⟨h_v_n_2, hpG, hpH⟩ := Heap.Partition.assoc_right hpA hpE
  refine ⟨next, s', heval, rfl, ?_⟩
  exact star_iff.mpr ⟨⟨σ₂, s_rem.heap⟩, ⟨σ₂, h_v_n_2⟩, rfl, rfl, hpG.comm,
    linkedList_store_independent next rem' s_rem.store σ₂ s_rem.heap hrem,
    ⟨b, off, prev, rfl, star_iff.mpr ⟨⟨σ₂, s_v.heap⟩, ⟨σ₂, h_n_2⟩, rfl, rfl, hpH,
      pointsTo_iff.mpr ⟨b, off, rfl, hhv⟩,
      star_iff.mpr ⟨⟨σ₂, Heap.singletonCell (b, off + 1) (Val.ptr prev)⟩, ⟨σ₂, s₂.heap⟩,
        rfl, rfl, hpF, pointsTo_iff.mpr ⟨b, off + 1, rfl, rfl⟩,
        linkedList_store_independent prev acc s₂.store σ₂ s₂.heap hacc⟩⟩⟩⟩

private theorem reverseLoop_hoare (xs : List Val) :
    Hoare (revInv xs) (whileProg reverseCond reverseBody) (fun _ ↦ revCondPost xs false) := by
  refine hoare_while (I := revInv xs) (C := revCondPost xs) ?_ ?_
  · rw [hoare_iff]
    rintro s ⟨curr, prev, rem, acc, hxs, hnode, hnew, hstar⟩ r hr
    simp only [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, hnode,
      Part.bind_some, Part.mem_some_iff] at hr
    exact ⟨decide (curr ≠ Ptr.null), s, hr, curr, prev, rem, acc, hxs, hnode, hnew, rfl, hstar⟩
  · rw [hoare_iff]
    rintro s ⟨curr, prev, rem, acc, hxs, hnode, hnew, hbt, hstar⟩ r hr
    have hne : curr ≠ Ptr.null := of_decide_eq_true hbt.symm
    have hstar_copy := hstar
    rw [star_iff] at hstar
    rcases hstar with ⟨s₁, s₂, _, _, _, hrem, _⟩
    obtain ⟨v, rem', rfl⟩ := linkedList_ne_null_exists_cons hne hrem
    rcases hrem with ⟨b, off, _, rfl, _⟩
    obtain ⟨next, s', heval, hst', hstar_next⟩ := reverseBody_step hnode hnew hstar_copy
    rw [heval] at hr
    simp only [Part.mem_some_iff] at hr
    refine ⟨(), s', hr, next, Ptr.addr b off, rem', v :: acc, ?_, ?_, ?_, hstar_next⟩
    · simpa [List.reverse_cons, List.append_assoc] using hxs
    · simp [hst']
    · simp [hst']

/-- Separation-logic partial correctness of `reverse` (`sec:running`, `main.tex:142-144, 632-634`):
for any linked list of arbitrary unknown length `xs`, `reverse ptr` never crashes and returns a
pointer to the reversed list `xs.reverse`. -/
theorem reverse_hoare (ptr : Ptr) (xs : List Val) :
    Hoare (linkedList ptr xs) (reverse ptr) (fun res ↦ linkedList res xs.reverse) := by
  refine hoare_varBind "node"
    (hoare_ret _ (Val.ptr ptr) (fun a s ↦ a = Val.ptr ptr ∧ linkedList ptr xs s)
      (fun _ h ↦ ⟨rfl, h⟩)) ?_
  intro initVal₁ old₁
  refine hoare_consequence
    (P := fun s ↦ s.store "node" = some (Val.ptr ptr) ∧ linkedList ptr xs s)
    (entails_iff.mpr fun s ⟨hnode, hEq, hll⟩ ↦ by
      subst hEq
      exact ⟨hnode, linkedList_store_independent ptr xs _ s.store s.heap hll⟩) ?_
    (fun res ↦ entails_iff.mpr fun s hres ↦
      linkedList_store_independent res xs.reverse s.store _ s.heap hres)
  refine hoare_varBind "new_next"
    (hoare_ret _ (Val.ptr Ptr.null)
      (fun a s ↦ a = Val.ptr Ptr.null ∧ s.store "node" = some (Val.ptr ptr) ∧
        linkedList ptr xs s)
      (fun _ h ↦ ⟨rfl, h⟩)) ?_
  intro initVal₂ old₂
  refine hoare_consequence
    (P := revInv xs)
    (entails_iff.mpr fun s ⟨hnew, hEq, hnode', hll⟩ ↦ by
      subst hEq
      have hnode : s.store "node" = some (Val.ptr ptr) := by
        simpa using hnode'
      have hll' : linkedList ptr xs s :=
        linkedList_store_independent ptr xs _ s.store s.heap hll
      refine ⟨ptr, Ptr.null, xs, [], rfl, hnode, hnew, ?_⟩
      exact star_iff.mpr ⟨s, ⟨s.store, Heap.empty⟩, rfl, rfl, Heap.Partition.empty_right s.heap,
        hll', ⟨rfl, rfl⟩⟩) ?_
    (fun res ↦ entails_iff.mpr fun s hres ↦
      linkedList_store_independent res xs.reverse s.store _ s.heap hres)
  refine hoare_seq (M := revCondPost xs false) (reverseLoop_hoare xs) ?_
  rw [hoare_iff]
  rintro s ⟨curr, prev, rem, acc, hxs, _, hnew, hbf, hstar⟩ r hr
  have hnull : curr = Ptr.null := not_not.mp (of_decide_eq_false hbf.symm)
  subst hnull
  rw [star_iff] at hstar
  rcases hstar with ⟨s₁, s₂, _, hst₂, hp, hrem, hacc⟩
  obtain rfl : rem = [] := linkedList_null_eq_nil hrem
  have hacc_eq : acc = xs.reverse := by
    have h1 : xs = acc.reverse := by simpa using hxs
    simp [h1]
  subst hacc_eq
  have hheap_eq : s.heap = s₂.heap := by
    rw [hp.eq_union, hrem.2, Heap.union_empty_left]
  have hs_eq : s = s₂ := State.ext hst₂ hheap_eq
  simp only [readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, hnew,
    Part.bind_some, Part.mem_some_iff] at hr
  exact ⟨prev, s, hr, hs_eq ▸ hacc⟩

/-- Framed separation-logic correctness of `reverse`: works for ANY disjoint frame predicate `R`
without variable-clash side conditions because `"node"` and `"new_next"` are lexically scoped. -/
theorem reverse_hoare_frame (ptr : Ptr) (xs : List Val) (R : Pred) :
    Hoare (star (linkedList ptr xs) R) (reverse ptr)
      (fun res ↦ star (linkedList res xs.reverse) R) :=
  hoare_frame_modVars (vars := ∅) (reverse_heapLocal ptr) (reverse_modifiesVars_empty ptr)
    (storeIndependent_empty R) (reverse_hoare ptr xs)

/-- Total correctness (termination + exact reversal + store preservation) of `reverse` for linked
lists of arbitrary unknown length (`main.tex:142-144, 632-634`). -/
theorem reverse_terminates (ptr : Ptr) (xs : List Val) (s : State)
    (h : linkedList ptr xs s) :
    ∃ (res : Ptr) (s' : State),
      Option.some (res, s') ∈ reverse ptr s ∧
      linkedList res xs.reverse s' ∧
      s'.store = s.store := by
  let s₀ : State :=
    { s with store := (s.store.set "node" (Val.ptr ptr)).set "new_next" (Val.ptr Ptr.null) }
  have hstar₀ : star (linkedList ptr xs) (linkedList Ptr.null []) s₀ :=
    star_iff.mpr ⟨s₀, ⟨s₀.store, Heap.empty⟩, rfl, rfl, Heap.Partition.empty_right s.heap,
      linkedList_store_independent ptr xs s.store s₀.store s.heap h, ⟨rfl, rfl⟩⟩
  have hinv₀ : revInv xs s₀ :=
    ⟨ptr, Ptr.null, xs, [], rfl, by simp [s₀], by simp [s₀], hstar₀⟩
  have hterm :
      ∃ s_end, Option.some ((), s_end) ∈ whileProg reverseCond reverseBody s₀ := by
    suffices ∀ (rem acc : List Val) (curr prev : Ptr) (st : State),
        xs = acc.reverse ++ rem →
        st.store "node" = some (Val.ptr curr) →
        st.store "new_next" = some (Val.ptr prev) →
        star (linkedList curr rem) (linkedList prev acc) st →
        ∃ st', Option.some ((), st') ∈ whileProg reverseCond reverseBody st from
      this xs [] ptr Ptr.null s₀ rfl (by simp [s₀]) (by simp [s₀]) hstar₀
    intro rem
    induction rem with
    | nil =>
      intro acc curr prev st hxs hnode hnew hstar
      rw [star_iff] at hstar
      rcases hstar with ⟨_, _, _, _, _, hrem, _⟩
      have hnull : curr = Ptr.null := hrem.1
      subst hnull
      refine ⟨st, ?_⟩
      rw [whileProg_eq_unfold, ifProg_eq_bind, mem_bind_iff]
      refine Or.inr ⟨false, st, ?_, Part.mem_some _⟩
      simp [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, hnode]
    | cons v rem' ih =>
      intro acc curr prev st hxs hnode hnew hstar
      have hstar_copy := hstar
      rw [star_iff] at hstar
      rcases hstar with ⟨_, _, _, _, _, hrem, _⟩
      rcases hrem with ⟨b, off, _, rfl, _⟩
      obtain ⟨next, st₁, hbody, hst₁_store, hstar₁⟩ := reverseBody_step hnode hnew hstar_copy
      have hxs' : xs = (v :: acc).reverse ++ rem' := by
        simpa [List.reverse_cons, List.append_assoc] using hxs
      obtain ⟨st', hwhile⟩ :=
        ih (v :: acc) next (Ptr.addr b off) st₁ hxs' (by simp [hst₁_store]) (by simp [hst₁_store])
          hstar₁
      refine ⟨st', ?_⟩
      rw [whileProg_eq_unfold, ifProg_eq_bind, mem_bind_iff]
      refine Or.inr ⟨true, st, ?_, ?_⟩
      · simp [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, hnode]
      · simp only [ite_true, seq_eq_bind, mem_bind_iff]
        exact Or.inr ⟨(), st₁, by rw [hbody]; exact Part.mem_some _, hwhile⟩
  obtain ⟨s_end, hwhile⟩ := hterm
  obtain ⟨_, _, hEq, _, prev, _, _, _, _, hnew_end, _, _⟩ :=
    (hoare_iff.mp (reverseLoop_hoare xs)) s₀ hinv₀ _ hwhile
  cases hEq
  let s_final : State :=
    { s_end with
      store := (s_end.store.update "new_next"
        ((s.store.set "node" (Val.ptr ptr)) "new_next")).update "node" (s.store "node") }
  have hmem_rev : Option.some (prev, s_final) ∈ reverse ptr s := by
    rw [reverse, varBind_eval, bind_ret_left]
    simp only [Part.mem_bind_iff]
    refine ⟨Option.some (prev,
        { s_end with
          store := s_end.store.update "new_next"
            ((s.store.set "node" (Val.ptr ptr)) "new_next") }), ?_, Part.mem_some _⟩
    rw [varBind_eval, bind_ret_left]
    simp only [Part.mem_bind_iff]
    refine ⟨Option.some (prev, s_end), ?_, Part.mem_some _⟩
    rw [seq_eq_bind, mem_bind_iff]
    refine Or.inr ⟨(), s_end, hwhile, ?_⟩
    simp [readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, hnew_end]
  obtain ⟨_, _, hEq₂, hll_final⟩ := (hoare_iff.mp (reverse_hoare ptr xs)) s h _ hmem_rev
  cases hEq₂
  have hstore_eq : s_final.store = s.store := by
    funext x
    exact (modifiesVars_iff.mp (reverse_modifiesVars_empty ptr) s prev s_final hmem_rev x
      (by simp)).symm
  exact ⟨prev, s_final, hmem_rev, hll_final, hstore_eq⟩

/-- Concrete non-degenerate two-node linked list `[Val.uint 10, Val.uint 20]` at blocks `1` and `2`,
witnessing joint non-vacuity of `linkedList`, `reverse_hoare`, and `reverse_terminates`. -/
public def twoNodeListState : State :=
  let h1 := (Heap.singletonCell (1, 0) (Val.uint 10)).union
    (Heap.singletonCell (1, 1) (Val.ptr (Ptr.addr 2 0)))
  let h2 := (Heap.singletonCell (2, 0) (Val.uint 20)).union
    (Heap.singletonCell (2, 1) (Val.ptr Ptr.null))
  ⟨Store.empty, h1.union h2⟩

/-- `twoNodeListState` satisfies `linkedList (Ptr.addr 1 0) [Val.uint 10, Val.uint 20]`. -/
theorem twoNodeListState_spec :
    linkedList (Ptr.addr 1 0) [Val.uint 10, Val.uint 20] twoNodeListState := by
  let c10 := Heap.singletonCell (1, 0) (Val.uint 10)
  let c11 := Heap.singletonCell (1, 1) (Val.ptr (Ptr.addr 2 0))
  let c20 := Heap.singletonCell (2, 0) (Val.uint 20)
  let c21 := Heap.singletonCell (2, 1) (Val.ptr Ptr.null)
  have hd2 : c20.disjoint c21 := by
    rw [Heap.disjoint_iff]
    refine ⟨fun ℓ ↦ ?_, fun b ↦ Or.inl (Heap.singletonCell_blocks _ _ b)⟩
    by_cases h : ℓ = (2, 0)
    · subst h; exact Or.inr (by simp [c21])
    · exact Or.inl (by simp [c20, h])
  have hd1 : c11.disjoint (c20.union c21) := by
    rw [Heap.disjoint_iff]
    refine ⟨fun ℓ ↦ ?_, fun b ↦ Or.inl (Heap.singletonCell_blocks _ _ b)⟩
    by_cases h : ℓ = (1, 1)
    · subst h; exact Or.inr (by simp [c20, c21])
    · exact Or.inl (by simp [c11, h])
  have hd0 : c10.disjoint (c11.union (c20.union c21)) := by
    rw [Heap.disjoint_iff]
    refine ⟨fun ℓ ↦ ?_, fun b ↦ Or.inl (Heap.singletonCell_blocks _ _ b)⟩
    by_cases h : ℓ = (1, 0)
    · subst h; exact Or.inr (by simp [c11, c20, c21])
    · exact Or.inl (by simp [c10, h])
  have hunion : twoNodeListState.heap = c10.union (c11.union (c20.union c21)) := by
    simpa [twoNodeListState, c10, c11, c20, c21] using Heap.union_assoc c10 c11 (c20.union c21)
  have hp0 : Heap.Partition twoNodeListState.heap c10 (c11.union (c20.union c21)) := by
    rw [hunion]
    exact Heap.Partition.of_disjoint hd0
  exact ⟨1, 0, Ptr.addr 2 0, rfl,
    star_iff.mpr ⟨⟨Store.empty, c10⟩, ⟨Store.empty, c11.union (c20.union c21)⟩,
      rfl, rfl, hp0, pointsTo_iff.mpr ⟨1, 0, rfl, rfl⟩,
      star_iff.mpr ⟨⟨Store.empty, c11⟩, ⟨Store.empty, c20.union c21⟩, rfl, rfl,
        Heap.Partition.of_disjoint hd1, pointsTo_iff.mpr ⟨1, 1, rfl, rfl⟩,
        ⟨2, 0, Ptr.null, rfl,
          star_iff.mpr ⟨⟨Store.empty, c20⟩, ⟨Store.empty, c21⟩, rfl, rfl,
            Heap.Partition.of_disjoint hd2, pointsTo_iff.mpr ⟨2, 0, rfl, rfl⟩,
            star_iff.mpr ⟨⟨Store.empty, c21⟩, ⟨Store.empty, Heap.empty⟩, rfl, rfl,
              Heap.Partition.empty_right c21, pointsTo_iff.mpr ⟨2, 1, rfl, rfl⟩,
              ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩

/-- Counterexample for the literal listing in `fig:programs` (`main.tex:170`, `arXiv:2509.13019`),
which writes `write_ptr (ptr + 1) prev` instead of `write_ptr (curr + 1) prev`. On the concrete
2-node list `[Val.uint 10, Val.uint 20]` in `twoNodeListState`, `reverseLiteral (Ptr.addr 1 0)`
terminates returning `Ptr.addr 2 0`, but leaves `(2, 1) ↦ NULL` and sets `(1, 1) ↦ Ptr.addr 1 0`
(a self-cycle), violating the reversal Hoare specification. -/
theorem reverseLiteral_fails_on_two_node_list :
    ¬ Hoare (linkedList (Ptr.addr 1 0) [Val.uint 10, Val.uint 20])
        (reverseLiteral (Ptr.addr 1 0))
        (fun res ↦ linkedList res [Val.uint 20, Val.uint 10]) := by
  intro hHoare
  let p1 := Ptr.addr 1 0
  let p2 := Ptr.addr 2 0
  let s₀ := twoNodeListState
  let σ₀ := (s₀.store.set "node" (Val.ptr p1)).set "new_next" (Val.ptr Ptr.null)
  let st₀ : State := ⟨σ₀, s₀.heap⟩
  let h₁ : Heap := s₀.heap.writeCell (1, 1) (Val.ptr Ptr.null)
  let σ₁ : Store := (σ₀.set "node" (Val.ptr p2)).set "new_next" (Val.ptr p1)
  let st₁ : State := ⟨σ₁, h₁⟩
  let h₂ : Heap := h₁.writeCell (1, 1) (Val.ptr p1)
  let σ₂ : Store := (σ₁.set "node" (Val.ptr Ptr.null)).set "new_next" (Val.ptr p2)
  let st₂ : State := ⟨σ₂, h₂⟩
  have hcell11 : s₀.heap.cells (1, 1) = some (Val.ptr p2) := by
    simp [s₀, twoNodeListState, p2]
  have hcell21_h1 : h₁.cells (2, 1) = some (Val.ptr Ptr.null) := by
    simp [h₁, s₀, twoNodeListState]
  have hcell11_h1 : h₁.cells (1, 1) = some (Val.ptr Ptr.null) := by
    simp [h₁]
  have hstep1 : reverseLiteralBody p1 st₀ = Part.some (Option.some ((), st₁)) := by
    simp [reverseLiteralBody, derefNext, readVarPtr, readVar_eval, expectPtr, ptrShiftFwProg,
      readPtr_eval, writePtr_eval, writeVar_eval, bind_eval, seq_eq_bind, ret_eval,
      st₀, σ₀, st₁, σ₁, h₁, p1, p2, hcell11]
  have hstep2 : reverseLiteralBody p1 st₁ = Part.some (Option.some ((), st₂)) := by
    simp [reverseLiteralBody, derefNext, readVarPtr, readVar_eval, expectPtr, ptrShiftFwProg,
      readPtr_eval, writePtr_eval, writeVar_eval, bind_eval, seq_eq_bind, ret_eval,
      st₁, σ₁, st₂, σ₂, h₂, p1, p2, hcell21_h1, hcell11_h1]
  have hwhile : Option.some ((), st₂) ∈ whileProg reverseCond (reverseLiteralBody p1) st₀ := by
    rw [whileProg_eq_unfold, ifProg_eq_bind, mem_bind_iff]
    refine Or.inr ⟨true, st₀, ?_, ?_⟩
    · simp [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, st₀, σ₀, p1]
    · simp only [ite_true, seq_eq_bind, mem_bind_iff]
      refine Or.inr ⟨(), st₁, by rw [hstep1]; exact Part.mem_some _, ?_⟩
      rw [whileProg_eq_unfold, ifProg_eq_bind, mem_bind_iff]
      refine Or.inr ⟨true, st₁, ?_, ?_⟩
      · simp [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, st₁, σ₁, p2]
      · simp only [ite_true, seq_eq_bind, mem_bind_iff]
        refine Or.inr ⟨(), st₂, by rw [hstep2]; exact Part.mem_some _, ?_⟩
        rw [whileProg_eq_unfold, ifProg_eq_bind, mem_bind_iff]
        refine Or.inr ⟨false, st₂, ?_, Part.mem_some _⟩
        simp [reverseCond, readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, st₂, σ₂]
  let stFinal : State :=
    ⟨(σ₂.update "new_next" ((s₀.store.set "node" (Val.ptr p1)) "new_next")).update
        "node" (s₀.store "node"), h₂⟩
  have hrun : Option.some (p2, stFinal) ∈ reverseLiteral p1 s₀ := by
    rw [reverseLiteral, varBind_eval, bind_ret_left]
    simp only [Part.mem_bind_iff]
    refine ⟨Option.some (p2,
      ⟨σ₂.update "new_next" ((s₀.store.set "node" (Val.ptr p1)) "new_next"), h₂⟩),
      ?_, Part.mem_some _⟩
    rw [varBind_eval, bind_ret_left]
    simp only [Part.mem_bind_iff]
    refine ⟨Option.some (p2, st₂), ?_, Part.mem_some _⟩
    rw [seq_eq_bind, mem_bind_iff]
    refine Or.inr ⟨(), st₂, hwhile, ?_⟩
    simp [readVarPtr, readVar_eval, expectPtr, bind_eval, ret_eval, st₂, σ₂, p2]
  obtain ⟨_, _, hEq, hpost⟩ := (hoare_iff.mp hHoare) s₀ twoNodeListState_spec _ hrun
  cases hEq
  rcases hpost with ⟨b, off, next, hEqp, hstar₁⟩
  change Ptr.addr 2 0 = Ptr.addr b off at hEqp
  cases hEqp
  rw [star_iff] at hstar₁
  rcases hstar₁ with ⟨_, _, _, _, hp₁, _, hstar₂⟩
  rw [star_iff] at hstar₂
  rcases hstar₂ with ⟨_, _, _, _, hp₂, hpt₁, htail⟩
  rw [pointsTo_iff] at hpt₁
  rcases hpt₁ with ⟨b', off', hEq₁, hh₁⟩
  cases hEq₁
  have hcell_post : stFinal.heap.cells (2, 1) = some (Val.ptr next) :=
    hp₁.comm.cells_left_some (hp₂.cells_left_some (by rw [hh₁]; simp))
  have hcell_actual : stFinal.heap.cells (2, 1) = some (Val.ptr Ptr.null) := by
    simp [stFinal, h₂, h₁, s₀, twoNodeListState]
  have hnext_null : next = Ptr.null := by
    have hEqv := hcell_post.symm.trans hcell_actual
    injection hEqv with hval
    injection hval
  exact linkedList_cons_ne_null htail hnext_null

end Papers.arxiv_2509_13019
