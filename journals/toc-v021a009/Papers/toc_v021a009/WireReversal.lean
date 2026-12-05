module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Regular DAG Circuit Evaluation and Wire Reversal (Observation 2.1)

This module proves path-counting evaluation of regular `SemigroupDAGCircuit`s over commutative
semigroups (`SemigroupDAGCircuit.IsRegularFor.computesMatrix`) and **Observation 2.1**
(`SemigroupDAGCircuit.reverse_regular_of_trimmed`, `SemigroupDAGCircuit.observation_2_1`):
reversing all wires of a regular circuit computing `A` over a commutative semigroup produces a
regular circuit computing `Aᵀ` without increasing wire count.
-/

public section

namespace Papers.toc_v021a009

namespace SemigroupDAGCircuit

private theorem sum_finRange_eq : ∀ {k : ℕ} (f : Fin k → ℕ),
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i
  | 0, _ => by simp
  | k + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (sum_finRange_eq (f ∘ Fin.succ))

private theorem sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem listProd_congr {S : Type*} [Semigroup S] {l₁ l₂ : List S} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : listProd l₁ h₁ = listProd l₂ h₂ := by
  subst h; rfl

private theorem listProd_map_cons_cons {α S : Type*} [Semigroup S] (f : α → S)
    (a b : α) (t : List α) :
    listProd ((a :: b :: t).map f) (List.cons_ne_nil _ _) =
      f a * listProd ((b :: t).map f) (List.cons_ne_nil _ _) :=
  listProd_cons_cons (f a) (f b) (t.map f)

/-! ### Path-counting evaluation over commutative semigroups -/

private theorem evalInternal_comm_pow {S : Type*} [CommSemigroup S] {n m : ℕ}
    (C : SemigroupDAGCircuit n m) (x : Fin n → S) :
    ∀ (k : ℕ) (hk : k < C.numInternal),
      ∃ l : List (Fin n), ∃ hl : l ≠ [],
        C.evalInternal x k hk = listProd (l.map x) (by simpa using hl) ∧
        ∀ j : Fin n, l.count j = C.internalPathCount j k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let g : Fin C.numInternal := ⟨k, hk⟩
    have hwire : ∀ w : Fin n ⊕ Fin k,
        ∃ l : List (Fin n), ∃ hl : l ≠ [],
          (match w with
           | .inl j => x j
           | .inr p => C.evalInternal x p.val (lt_trans p.isLt hk)) =
            listProd (l.map x) (by simpa using hl) ∧
          ∀ j : Fin n, l.count j =
            match w with
            | .inl j' => if j' = j then 1 else 0
            | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk) := by
      intro w
      cases w with
      | inl j' =>
        refine ⟨[j'], List.cons_ne_nil j' [], (listProd_singleton (x j')).symm, fun j ↦ ?_⟩
        by_cases h : j' = j <;> simp [h]
      | inr p =>
        exact ih p.val p.isLt (lt_trans p.isLt hk)
    have hlist : ∀ (ws : List (Fin n ⊕ Fin k)) (hws : ws ≠ []),
        ∃ l : List (Fin n), ∃ hl : l ≠ [],
          listProd (ws.map fun w ↦
            match w with
            | .inl j => x j
            | .inr p => C.evalInternal x p.val (lt_trans p.isLt hk)) (by simpa using hws) =
            listProd (l.map x) (by simpa using hl) ∧
          ∀ j : Fin n, l.count j =
            (ws.map fun w ↦
              match w with
              | .inl j' => if j' = j then 1 else 0
              | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk)).sum := by
      intro ws
      induction ws with
      | nil => intro h; exact absurd rfl h
      | cons w t iht =>
        intro _
        obtain ⟨lw, hlw, hevalw, hcntw⟩ := hwire w
        cases t with
        | nil =>
          refine ⟨lw, hlw, ?_, fun j ↦ by simp [hcntw j]⟩
          simpa [listProd_singleton] using hevalw
        | cons w' t' =>
          obtain ⟨lt, hlt, hevalt, hcntt⟩ := iht (List.cons_ne_nil w' t')
          refine ⟨lw ++ lt, List.append_ne_nil_of_left_ne_nil hlw lt, ?_, fun j ↦ ?_⟩
          · let fv : Fin n ⊕ Fin k → S := fun w ↦
              match w with
              | .inl j => x j
              | .inr p => C.evalInternal x p.val (lt_trans p.isLt hk)
            have h1 : listProd ((w :: w' :: t').map fv) (by simp) =
                fv w * listProd ((w' :: t').map fv) (by simp) :=
              listProd_map_cons_cons fv w w' t'
            have h2 : listProd ((lw ++ lt).map x) (by simp [hlw]) =
                listProd (lw.map x ++ lt.map x) (by simp [hlw]) :=
              listProd_congr (List.map_append (f := x) (l₁ := lw) (l₂ := lt)) _ _
            calc
              listProd ((w :: w' :: t').map fv) (by simp)
                  = fv w * listProd ((w' :: t').map fv) (by simp) := h1
              _ = listProd (lw.map x) (by simp [hlw]) *
                    listProd (lt.map x) (by simp [hlt]) := by
                    have hw' : fv w = listProd (lw.map x) (by simp [hlw]) := hevalw
                    have ht' : listProd ((w' :: t').map fv) (by simp) =
                        listProd (lt.map x) (by simp [hlt]) := hevalt
                    rw [hw', ht']
              _ = listProd (lw.map x ++ lt.map x) (by simp [hlw]) :=
                    (listProd_append _ _ _ _).symm
              _ = listProd ((lw ++ lt).map x) (by simp [hlw]) := h2.symm
          · simp only [List.count_append, hcntw j, hcntt j, List.map_cons, List.sum_cons]
    obtain ⟨l, hl, heval, hcnt⟩ := hlist (C.gateInputs ⟨k, hk⟩) (C.gateInputs_ne_nil ⟨k, hk⟩)
    refine ⟨l, hl, ?_, fun j ↦ ?_⟩
    · rw [evalInternal_eq]
      exact (listProd_congr (List.map_congr_left fun w _ ↦ by cases w <;> rfl) _ _).trans heval
    · rw [internalPathCount_eq]
      exact (hcnt j).trans (congrArg List.sum (List.map_congr_left fun w _ ↦ by cases w <;> rfl))

/-- Any regular DAG circuit for `A` automatically computes `A x` over every commutative
semigroup `(S, *)`. -/
theorem IsRegularFor.computesMatrix {S : Type*} [CommSemigroup S] {m n : ℕ}
    {C : SemigroupDAGCircuit n m} {A : Matrix (Fin m) (Fin n) Bool}
    (hreg : C.IsRegularFor A) (hA : HasNonemptyRows A) :
    C.ComputesMatrix (S := S) A hA := by
  intro x
  funext i
  have hwire : ∀ w : Fin n ⊕ Fin C.numInternal,
      ∃ l : List (Fin n), ∃ hl : l ≠ [],
        C.evalWire x w = listProd (l.map x) (by simpa using hl) ∧
        ∀ j : Fin n, l.count j = C.wirePathCount j w := by
    intro w
    cases w with
    | inl j' =>
      refine ⟨[j'], List.cons_ne_nil j' [], by simp [listProd_singleton], fun j ↦ ?_⟩
      by_cases h : j' = j <;> simp [h]
    | inr g =>
      simpa using evalInternal_comm_pow C x g.val g.isLt
  have hlist : ∀ (ws : List (Fin n ⊕ Fin C.numInternal)) (hws : ws ≠ []),
      ∃ l : List (Fin n), ∃ hl : l ≠ [],
        listProd (ws.map (C.evalWire x)) (by simpa using hws) =
          listProd (l.map x) (by simpa using hl) ∧
        ∀ j : Fin n, l.count j = (ws.map (C.wirePathCount j)).sum := by
    intro ws
    induction ws with
    | nil => intro h; exact absurd rfl h
    | cons w t iht =>
      intro _
      obtain ⟨lw, hlw, hevalw, hcntw⟩ := hwire w
      cases t with
      | nil =>
        refine ⟨lw, hlw, ?_, fun j ↦ by simp [hcntw j]⟩
        simpa [listProd_singleton] using hevalw
      | cons w' t' =>
        obtain ⟨lt, hlt, hevalt, hcntt⟩ := iht (List.cons_ne_nil w' t')
        refine ⟨lw ++ lt, List.append_ne_nil_of_left_ne_nil hlw lt, ?_, fun j ↦ ?_⟩
        · have h1 := listProd_map_cons_cons (C.evalWire x) w w' t'
          have h2 : listProd ((lw ++ lt).map x) (by simp [hlw]) =
              listProd (lw.map x ++ lt.map x) (by simp [hlw]) :=
            listProd_congr (List.map_append (f := x) (l₁ := lw) (l₂ := lt)) _ _
          calc
            listProd ((w :: w' :: t').map (C.evalWire x)) (by simp)
                = C.evalWire x w * listProd ((w' :: t').map (C.evalWire x)) (by simp) := h1
            _ = listProd (lw.map x) (by simp [hlw]) *
                  listProd (lt.map x) (by simp [hlt]) := by rw [hevalw, hevalt]
            _ = listProd (lw.map x ++ lt.map x) (by simp [hlw]) :=
                  (listProd_append _ _ _ _).symm
            _ = listProd ((lw ++ lt).map x) (by simp [hlw]) := h2.symm
        · simp only [List.count_append, hcntw j, hcntt j, List.map_cons, List.sum_cons]
  obtain ⟨l, hl, heval, hcnt⟩ := hlist (C.outInputs i) (C.outInputs_ne_nil i)
  rw [eval_eq, heval, linearOp_apply, rowWord_eq, lift_freeSemigroupOfList]
  have hperm : l.Perm (rowTrueList A i) := by
    rw [List.perm_iff_count]
    intro j
    rw [hcnt j, ← outPathCount_eq, hreg i j, List.Nodup.count (rowTrueList_nodup A i)]
    by_cases hij : A i j = true
    · simp [hij, mem_rowTrueList]
    · have hij' : A i j = false := Bool.eq_false_iff.mpr hij
      simp [hij', mem_rowTrueList]
  exact listProd_perm_comm (hperm.map x) _ _

/-! ### Observation 2.1: Reversing all wires of a regular circuit computes `Aᵀ` -/

/-- Outgoing wires from internal gate `g` in `C`, reversed into incoming wires in `C.reverse`.
In the reversed circuit, inputs are `Fin m` (old outputs) and internal gates are indexed in
reverse topological order `k' = numInternal - 1 - k`. -/
def reversedGateInputs {n m : ℕ} (C : SemigroupDAGCircuit n m) (g' : Fin C.numInternal) :
    List (Fin m ⊕ Fin g'.val) :=
  let gIdx := C.numInternal - 1 - g'.val
  let fromOuts : List (Fin m ⊕ Fin g'.val) :=
    (List.finRange m).flatMap fun i ↦
      List.replicate ((C.outInputs i).count (.inr ⟨gIdx, by omega⟩)) (.inl i)
  let fromGates : List (Fin m ⊕ Fin g'.val) :=
    (List.finRange g'.val).flatMap fun p' ↦
      let pIdx := C.numInternal - 1 - p'.val
      have hgp : gIdx < pIdx := by omega
      List.replicate
        ((C.gateInputs ⟨pIdx, by omega⟩).count (.inr ⟨gIdx, hgp⟩)) (.inr p')
  fromOuts ++ fromGates

/-- Outgoing wires from input `j` in `C`, reversed into incoming wires of output `j` in `Cᵀ`. -/
def reversedOutInputs {n m : ℕ} (C : SemigroupDAGCircuit n m) (j : Fin n) :
    List (Fin m ⊕ Fin C.numInternal) :=
  let fromOuts : List (Fin m ⊕ Fin C.numInternal) :=
    (List.finRange m).flatMap fun i ↦
      List.replicate ((C.outInputs i).count (.inl j)) (.inl i)
  let fromGates : List (Fin m ⊕ Fin C.numInternal) :=
    (List.finRange C.numInternal).flatMap fun p' ↦
      let pIdx := C.numInternal - 1 - p'.val
      List.replicate ((C.gateInputs ⟨pIdx, by omega⟩).count (.inl j)) (.inr p')
  fromOuts ++ fromGates

/-- A DAG circuit is *trimmed* if every internal gate and every input gate has at least one
outgoing wire. -/
@[expose] def IsTrimmed {n m : ℕ} (C : SemigroupDAGCircuit n m) : Prop :=
  (∀ g' : Fin C.numInternal, C.reversedGateInputs g' ≠ []) ∧
    (∀ j : Fin n, C.reversedOutInputs j ≠ [])

/-- Reversed DAG circuit of a trimmed DAG circuit `C`: reverses every wire and swaps inputs
and outputs (Observation 2.1). -/
def reverse {n m : ℕ} (C : SemigroupDAGCircuit n m) (htrim : C.IsTrimmed) :
    SemigroupDAGCircuit m n where
  numInternal := C.numInternal
  gateInputs := C.reversedGateInputs
  gateInputs_ne_nil := htrim.1
  outInputs := C.reversedOutInputs
  outInputs_ne_nil := htrim.2

private theorem sum_count_eq_length {α : Type*} [BEq α] [LawfulBEq α] [Fintype α] (l : List α) :
    ∑ a : α, l.count a = l.length := by
  classical
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : (∑ a : α, if x == a then 1 else 0) = 1 := by
      simp [beq_iff_eq]
    omega

private def revPairEquiv (N : ℕ) :
    (Σ p : Fin N, Fin p.val) ≃ (Σ g' : Fin N, Fin g'.val) where
  toFun x := ⟨⟨N - 1 - x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
    ⟨N - 1 - x.1.val, by dsimp only; have := x.1.isLt; have := x.2.isLt; omega⟩⟩
  invFun y := ⟨⟨N - 1 - y.2.val, by have := y.1.isLt; have := y.2.isLt; omega⟩,
    ⟨N - 1 - y.1.val, by dsimp only; have := y.1.isLt; have := y.2.isLt; omega⟩⟩
  left_inv := fun ⟨p, q⟩ ↦ by
    have hp := p.isLt; have hq := q.isLt
    cases p; cases q
    refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr (by dsimp only; omega)
  right_inv := fun ⟨g', p'⟩ ↦ by
    have hg := g'.isLt; have hp := p'.isLt
    cases g'; cases p'
    refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr (by dsimp only; omega)

/-- Reversing a trimmed DAG circuit preserves its wire size exactly. -/
theorem wireSize_reverse {n m : ℕ} (C : SemigroupDAGCircuit n m) (htrim : C.IsTrimmed) :
    (C.reverse htrim).wireSize = C.wireSize := by
  have hgate_len : ∀ g' : Fin C.numInternal,
      (C.reversedGateInputs g').length =
        (∑ i : Fin m, (C.outInputs i).count (.inr ⟨C.numInternal - 1 - g'.val, by omega⟩)) +
        ∑ p' : Fin g'.val,
          (C.gateInputs ⟨C.numInternal - 1 - p'.val,
            by have := g'.isLt; have := p'.isLt; omega⟩).count
            (.inr ⟨C.numInternal - 1 - g'.val,
              by dsimp only; have := p'.isLt; have := g'.isLt; omega⟩) := by
    intro g'
    simp only [reversedGateInputs, List.length_append, List.length_flatMap, List.length_replicate]
    rw [sum_finRange_eq, sum_finRange_eq]
  have hout_len : ∀ j : Fin n,
      (C.reversedOutInputs j).length =
        (∑ i : Fin m, (C.outInputs i).count (.inl j)) +
        ∑ p' : Fin C.numInternal,
          (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j) := by
    intro j
    simp only [reversedOutInputs, List.length_append, List.length_flatMap, List.length_replicate]
    rw [sum_finRange_eq, sum_finRange_eq]
  have hrev_bij : ∀ (f : Fin C.numInternal → ℕ),
      (∑ g' : Fin C.numInternal, f ⟨C.numInternal - 1 - g'.val, by omega⟩) =
        ∑ g : Fin C.numInternal, f g := by
    intro f
    refine Fintype.sum_equiv Fin.revPerm _ _ fun g ↦ ?_
    congr 1
    apply Fin.ext
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsum_out :
      (∑ i : Fin m, (C.outInputs i).length) =
        (∑ j : Fin n, ∑ i : Fin m, (C.outInputs i).count (.inl j)) +
        (∑ g' : Fin C.numInternal,
          ∑ i : Fin m, (C.outInputs i).count (.inr ⟨C.numInternal - 1 - g'.val, by omega⟩)) := by
    have h1 : (∑ i : Fin m, (C.outInputs i).length) =
        (∑ i : Fin m, ∑ j : Fin n, (C.outInputs i).count (.inl j)) +
        (∑ i : Fin m, ∑ g : Fin C.numInternal, (C.outInputs i).count (.inr g)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sum_count_eq_length (C.outInputs i), Fintype.sum_sum_type]
    rw [h1]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      exact (hrev_bij (fun g ↦ ∑ i : Fin m, (C.outInputs i).count (.inr g))).symm
  have hsum_gates :
      (∑ p : Fin C.numInternal, (C.gateInputs p).length) =
        (∑ j : Fin n, ∑ p' : Fin C.numInternal,
          (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j)) +
        (∑ g' : Fin C.numInternal, ∑ p' : Fin g'.val,
          (C.gateInputs ⟨C.numInternal - 1 - p'.val,
            by have := g'.isLt; have := p'.isLt; omega⟩).count
            (.inr ⟨C.numInternal - 1 - g'.val,
              by dsimp only; have := p'.isLt; have := g'.isLt; omega⟩)) := by
    have hsplit :
        (∑ p : Fin C.numInternal, (C.gateInputs p).length) =
          (∑ p : Fin C.numInternal, ∑ j : Fin n, (C.gateInputs p).count (.inl j)) +
          (∑ p : Fin C.numInternal, ∑ q : Fin p.val, (C.gateInputs p).count (.inr q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← sum_count_eq_length (C.gateInputs p), Fintype.sum_sum_type]
    rw [hsplit]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (hrev_bij (fun p ↦ (C.gateInputs p).count (.inl j))).symm
    · let fG : (Σ p : Fin C.numInternal, Fin p.val) → ℕ :=
        fun x ↦ (C.gateInputs x.1).count (.inr x.2)
      let fR : (Σ g' : Fin C.numInternal, Fin g'.val) → ℕ := fun y ↦
        (C.gateInputs ⟨C.numInternal - 1 - y.2.val,
          by have := y.1.isLt; have := y.2.isLt; omega⟩).count
          (.inr ⟨C.numInternal - 1 - y.1.val,
            by dsimp only; have := y.1.isLt; have := y.2.isLt; omega⟩)
      have hsigma :
          (∑ p : Fin C.numInternal, ∑ q : Fin p.val, (C.gateInputs p).count (.inr q)) =
            ∑ x : Σ p : Fin C.numInternal, Fin p.val, fG x :=
        (Fintype.sum_sigma (f := fG)).symm
      have hsigma' :
          (∑ g' : Fin C.numInternal, ∑ p' : Fin g'.val,
            (C.gateInputs ⟨C.numInternal - 1 - p'.val,
              by have := g'.isLt; have := p'.isLt; omega⟩).count
              (.inr ⟨C.numInternal - 1 - g'.val,
                by dsimp only; have := p'.isLt; have := g'.isLt; omega⟩)) =
            ∑ y : Σ g' : Fin C.numInternal, Fin g'.val, fR y :=
        (Fintype.sum_sigma (f := fR)).symm
      rw [hsigma, hsigma']
      refine Fintype.sum_equiv (revPairEquiv C.numInternal) fG fR fun ⟨p, q⟩ ↦ ?_
      have hp := p.isLt; have hq := q.isLt
      have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < a),
          a = p.val → b = q.val →
          (C.gateInputs p).count (.inr q) =
            (C.gateInputs ⟨a, ha⟩).count (.inr ⟨b, hb⟩) := by
        cases p; cases q
        rintro _ _ _ _ rfl rfl; rfl
      exact hfn _ _ _ _ (by simp only [revPairEquiv, Equiv.coe_fn_mk]; omega)
        (by simp only [revPairEquiv, Equiv.coe_fn_mk]; omega)
  have hrev_ws :
      (C.reverse htrim).wireSize =
        (∑ g' : Fin C.numInternal, (C.reversedGateInputs g').length) +
        (∑ j : Fin n, (C.reversedOutInputs j).length) := wireSize_eq (C.reverse htrim)
  rw [hrev_ws, wireSize_eq, hsum_out, hsum_gates]
  have hG : (∑ g' : Fin C.numInternal, (C.reversedGateInputs g').length) =
      (∑ g' : Fin C.numInternal,
        ∑ i : Fin m, (C.outInputs i).count (.inr ⟨C.numInternal - 1 - g'.val, by omega⟩)) +
      (∑ g' : Fin C.numInternal, ∑ p' : Fin g'.val,
        (C.gateInputs ⟨C.numInternal - 1 - p'.val,
          by have := g'.isLt; have := p'.isLt; omega⟩).count
          (.inr ⟨C.numInternal - 1 - g'.val,
            by dsimp only; have := p'.isLt; have := g'.isLt; omega⟩)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g' _ ↦ hgate_len g'
  have hO : (∑ j : Fin n, (C.reversedOutInputs j).length) =
      (∑ j : Fin n, ∑ i : Fin m, (C.outInputs i).count (.inl j)) +
      (∑ j : Fin n, ∑ p' : Fin C.numInternal,
        (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hout_len j
  rw [hG, hO]
  omega

/-- Number of directed paths in `C` from internal gate `g` to output `i`. -/
def pathCountFromInternal {n m : ℕ} (C : SemigroupDAGCircuit n m) (i : Fin m) :
    (k' : ℕ) → k' < C.numInternal → ℕ
  | k', hk' =>
    let gIdx := C.numInternal - 1 - k'
    (C.outInputs i).count (.inr ⟨gIdx, by omega⟩) +
      ∑ p' : Fin k',
        (C.gateInputs ⟨C.numInternal - 1 - p'.val, by have := p'.isLt; omega⟩).count
          (.inr ⟨gIdx, by dsimp only; have := p'.isLt; omega⟩) *
        pathCountFromInternal C i p'.val (lt_trans p'.isLt hk')

private theorem pathCountFromInternal_eq {n m : ℕ} (C : SemigroupDAGCircuit n m) (i : Fin m)
    (k' : ℕ) (hk' : k' < C.numInternal) :
    C.pathCountFromInternal i k' hk' =
      (C.outInputs i).count (.inr ⟨C.numInternal - 1 - k', by omega⟩) +
        ∑ p' : Fin k',
          (C.gateInputs ⟨C.numInternal - 1 - p'.val, by have := p'.isLt; omega⟩).count
            (.inr ⟨C.numInternal - 1 - k', by dsimp only; have := p'.isLt; omega⟩) *
          C.pathCountFromInternal i p'.val (lt_trans p'.isLt hk') := by
  rw [pathCountFromInternal]

private theorem internalPathCount_reverse {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (htrim : C.IsTrimmed) (i : Fin m) :
    ∀ (k' : ℕ) (hk' : k' < C.numInternal),
      (C.reverse htrim).internalPathCount i k' hk' = C.pathCountFromInternal i k' hk' := by
  intro k'
  induction k' using Nat.strong_induction_on with
  | ind k' ih =>
    intro hk'
    have hk'' : k' < (C.reverse htrim).numInternal := hk'
    rw [internalPathCount_eq (C.reverse htrim) i k' hk'', pathCountFromInternal_eq]
    change (((C.reversedGateInputs ⟨k', hk'⟩).map _).sum) = _
    dsimp only [reversedGateInputs]
    simp only [List.map_append, List.sum_append, List.map_flatMap, sum_flatMap,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    congr 1
    · rw [sum_finRange_eq]
      have h1 : ∀ i' : Fin m,
          (C.outInputs i').count (.inr ⟨C.numInternal - 1 - k', by omega⟩) *
            (if i' = i then 1 else 0) =
          if i' = i then
            (C.outInputs i).count (.inr ⟨C.numInternal - 1 - k', by omega⟩)
          else 0 := by
        intro i'
        split_ifs with h
        · subst h; simp
        · simp
      simp [h1]
    · rw [sum_finRange_eq]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [ih p'.val p'.isLt (lt_trans p'.isLt hk')]

private theorem sum_map_eq_sum_count_mul {α : Type*} [BEq α] [LawfulBEq α] [Fintype α]
    (l : List α) (h : α → ℕ) :
    (l.map h).sum = ∑ a : α, l.count a * h a := by
  classical
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ a : α, (if x == a then 1 else 0) * h a) = h x := by
      simp [beq_iff_eq]
    omega

private theorem outPathCount_eq_sum_fromInternal {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (i : Fin m) (j : Fin n) :
    C.outPathCount i j =
      (C.outInputs i).count (.inl j) +
      ∑ p' : Fin C.numInternal,
        (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j) *
          C.pathCountFromInternal i p'.val p'.isLt := by
  let N := C.numInternal
  let f : Fin N → ℕ := fun p ↦ C.internalPathCount j p.val p.isLt
  let g : Fin N → ℕ := fun p ↦ C.pathCountFromInternal i (N - 1 - p.val) (by omega)
  let inC : Fin N → ℕ := fun p ↦ (C.gateInputs p).count (.inl j)
  let outC : Fin N → ℕ := fun p ↦ (C.outInputs i).count (.inr p)
  let edgeM : Fin N → Fin N → ℕ := fun p q ↦
    if h : q.val < p.val then (C.gateInputs p).count (.inr ⟨q.val, h⟩) else 0
  have hf_rec : ∀ p : Fin N, f p = inC p + ∑ q : Fin N, edgeM p q * f q := by
    intro p
    have h1 : f p = ∑ w : Fin n ⊕ Fin p.val, (C.gateInputs p).count w *
        (match w with
         | .inl j' => if j' = j then 1 else 0
         | .inr q => C.internalPathCount j q.val (lt_trans q.isLt p.isLt)) := by
      dsimp only [f]
      rw [internalPathCount_eq, sum_map_eq_sum_count_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      cases w <;> rfl
    rw [h1, Fintype.sum_sum_type]
    congr 1
    · have : ∀ j' : Fin n, (C.gateInputs p).count (.inl j') * (if j' = j then 1 else 0) =
          if j' = j then inC p else 0 := by
        intro j'; split_ifs with h <;> simp [inC, h]
      simp [this]
    · have hfilt :
          (∑ q : Fin N, edgeM p q * f q) =
            ∑ q ∈ (Finset.univ : Finset (Fin N)).filter (fun q ↦ q.val < p.val),
              edgeM p q * f q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hqp : q.val < p.val
        · simp [hqp]
        · simp only [edgeM, hqp, ↓reduceDIte, zero_mul, ↓reduceIte]
      rw [hfilt]
      refine Finset.sum_bij (M := ℕ) (s := (Finset.univ : Finset (Fin p.val)))
        (t := (Finset.univ : Finset (Fin N)).filter (fun q ↦ q.val < p.val))
        (fun q _ ↦ (⟨q.val, lt_trans q.isLt p.isLt⟩ : Fin N))
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun q hq ↦ ⟨⟨q.val, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
      intro q _
      dsimp only [edgeM, f]
      simp only [q.isLt, ↓reduceDIte]
  have hg_rec : ∀ q : Fin N, g q = outC q + ∑ p : Fin N, edgeM p q * g p := by
    intro q
    have hq_idx : N - 1 - (N - 1 - q.val) = q.val := by omega
    have h1 : g q = outC q +
        ∑ p' : Fin (N - 1 - q.val),
          (C.gateInputs ⟨N - 1 - p'.val, by have := p'.isLt; have := q.isLt; omega⟩).count
            (.inr ⟨q.val, by dsimp only; have := p'.isLt; have := q.isLt; omega⟩) *
            C.pathCountFromInternal i p'.val (by have := p'.isLt; have := q.isLt; omega) := by
      dsimp only [g, outC]
      rw [pathCountFromInternal_eq]
      congr 1
      · congr 2; exact Fin.ext hq_idx
      · refine Finset.sum_congr rfl fun p' _ ↦ ?_
        congr 3; exact Fin.ext hq_idx
    rw [h1]
    congr 1
    have hfilt :
        (∑ p : Fin N, edgeM p q * g p) =
          ∑ p ∈ (Finset.univ : Finset (Fin N)).filter (fun p ↦ q.val < p.val),
            edgeM p q * g p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hqp : q.val < p.val
      · simp [hqp]
      · simp only [edgeM, hqp, ↓reduceDIte, zero_mul, ↓reduceIte]
    rw [hfilt]
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin (N - 1 - q.val))))
      (t := (Finset.univ : Finset (Fin N)).filter (fun p ↦ q.val < p.val))
      (fun p' _ ↦ (⟨N - 1 - p'.val, by have := p'.isLt; have := q.isLt; omega⟩ : Fin N))
      (fun p' _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only; have := p'.isLt; have := q.isLt; omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by
        have ha := a.isLt; have hb := b.isLt; have hq := q.isLt
        have := congrArg Fin.val hab; dsimp at this; omega))
      (fun p hp ↦ ⟨⟨N - 1 - p.val, by
          have hp_lt := p.isLt; have hq_lt := q.isLt
          have := (Finset.mem_filter.mp hp).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by
          have hp_lt := p.isLt; have hq_lt := q.isLt
          have := (Finset.mem_filter.mp hp).2; dsimp only; omega)⟩)
      (fun p' _ ↦ by
        have hlt : q.val < N - 1 - p'.val := by have := p'.isLt; have := q.isLt; omega
        have heq : N - 1 - (N - 1 - p'.val) = p'.val := by have := p'.isLt; have := q.isLt; omega
        dsimp only [edgeM, g]
        simp only [hlt, ↓reduceDIte, heq])
  have hbilin1 :
      (∑ p : Fin N, f p * g p) =
        (∑ p : Fin N, inC p * g p) +
        ∑ p : Fin N, ∑ q : Fin N, edgeM p q * f q * g p := by
    calc
      ∑ p : Fin N, f p * g p
          = ∑ p : Fin N, (inC p + ∑ q : Fin N, edgeM p q * f q) * g p :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hf_rec p]
      _ = ∑ p : Fin N, (inC p * g p + ∑ q : Fin N, edgeM p q * f q * g p) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [add_mul, Finset.sum_mul]
      _ = (∑ p : Fin N, inC p * g p) + ∑ p : Fin N, ∑ q : Fin N, edgeM p q * f q * g p :=
        Finset.sum_add_distrib
  have hbilin2 :
      (∑ q : Fin N, f q * g q) =
        (∑ q : Fin N, outC q * f q) +
        ∑ p : Fin N, ∑ q : Fin N, edgeM p q * f q * g p := by
    calc
      ∑ q : Fin N, f q * g q
          = ∑ q : Fin N, f q * (outC q + ∑ p : Fin N, edgeM p q * g p) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [hg_rec q]
      _ = ∑ q : Fin N, (outC q * f q + ∑ p : Fin N, edgeM p q * f q * g p) :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [mul_add, mul_comm (f q) (outC q), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = (∑ q : Fin N, outC q * f q) + ∑ q : Fin N, ∑ p : Fin N, edgeM p q * f q * g p :=
        Finset.sum_add_distrib
      _ = (∑ q : Fin N, outC q * f q) + ∑ p : Fin N, ∑ q : Fin N, edgeM p q * f q * g p := by
        rw [Finset.sum_comm]
  have hcore : ∑ q : Fin N, outC q * f q = ∑ p : Fin N, inC p * g p := by
    omega
  have hout : C.outPathCount i j = (C.outInputs i).count (.inl j) + ∑ q : Fin N, outC q * f q := by
    rw [outPathCount_eq, sum_map_eq_sum_count_mul, Fintype.sum_sum_type]
    simp only [wirePathCount_inl, wirePathCount_inr]
    congr 1
    have hsum_in : (∑ j' : Fin n, (C.outInputs i).count (.inl j') * (if j' = j then 1 else 0)) =
        (C.outInputs i).count (.inl j) := by
      have : ∀ j' : Fin n, (C.outInputs i).count (.inl j') * (if j' = j then 1 else 0) =
          if j' = j then (C.outInputs i).count (.inl j) else 0 := by
        intro j'; split_ifs with h <;> simp [h]
      simp [this]
    exact hsum_in
  rw [hout, hcore]
  congr 1
  symm
  refine Fintype.sum_equiv Fin.revPerm _ _ fun p' ↦ ?_
  have h1 : N - 1 - (N - 1 - p'.val) = p'.val := by omega
  have hrev_val : (Fin.revPerm p').val = N - 1 - p'.val := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hrev_eq : Fin.revPerm p' = ⟨N - 1 - p'.val, by omega⟩ := Fin.ext hrev_val
  dsimp only [inC, g]
  rw [hrev_eq]
  simp only [h1]
  rfl

/-- Path counts in `C.reverse` from `i` to `j` equal path counts in `C` from `j` to `i`. -/
theorem outPathCount_reverse {n m : ℕ} (C : SemigroupDAGCircuit n m) (htrim : C.IsTrimmed)
    (j : Fin n) (i : Fin m) :
    (C.reverse htrim).outPathCount j i = C.outPathCount i j := by
  rw [outPathCount_eq (C.reverse htrim) j i]
  let wpc : Fin m ⊕ Fin C.numInternal → ℕ := (C.reverse htrim).wirePathCount i
  have hwpc_inl : ∀ i' : Fin m, wpc (.inl i') = if i' = i then 1 else 0 :=
    fun i' ↦ wirePathCount_inl (C.reverse htrim) i i'
  have hwpc_inr : ∀ p' : Fin C.numInternal,
      wpc (.inr p') = (C.reverse htrim).internalPathCount i p'.val p'.isLt :=
    fun p' ↦ wirePathCount_inr (C.reverse htrim) i p'
  have hmap : ((C.reverse htrim).outInputs j).map ((C.reverse htrim).wirePathCount i) =
      (C.reversedOutInputs j).map wpc := rfl
  rw [hmap, reversedOutInputs]
  dsimp only
  simp only [List.map_append, List.sum_append, List.map_flatMap, sum_flatMap,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [outPathCount_eq_sum_fromInternal]
  congr 1
  · rw [sum_finRange_eq]
    have h1 : ∀ i' : Fin m,
        (C.outInputs i').count (.inl j) * wpc (.inl i') =
          if i' = i then (C.outInputs i).count (.inl j) else 0 := by
      intro i'
      rw [hwpc_inl]
      split_ifs with h
      · subst h; simp
      · simp
    simp [h1]
  · rw [sum_finRange_eq]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [hwpc_inr, internalPathCount_reverse]

/-- **Observation 2.1** (trimmed form): reversing all wires of a trimmed regular circuit
computing `A` yields a regular circuit of the exact same wire size computing `Aᵀ`. -/
theorem reverse_regular_of_trimmed {m n : ℕ} {C : SemigroupDAGCircuit n m}
    {A : Matrix (Fin m) (Fin n) Bool} (hreg : C.IsRegularFor A) (htrim : C.IsTrimmed) :
    (C.reverse htrim).IsRegularFor A.transpose ∧ (C.reverse htrim).wireSize = C.wireSize := by
  refine ⟨fun j i ↦ ?_, wireSize_reverse C htrim⟩
  rw [outPathCount_reverse, hreg i j, Matrix.transpose_apply]

/-- Remove one dead internal gate (zero outgoing wires) from a DAG circuit without changing
`outPathCount` and strictly decreasing `numInternal` without increasing `wireSize`. -/
private theorem exists_drop_dead_internal {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (g₀ : Fin C.numInternal)
    (hdead : C.reversedGateInputs ⟨C.numInternal - 1 - g₀.val, by omega⟩ = []) :
    ∃ C' : SemigroupDAGCircuit n m,
      C'.numInternal < C.numInternal ∧
      C'.wireSize ≤ C.wireSize ∧
      ∀ i j, C'.outPathCount i j = C.outPathCount i j := by
  classical
  have hg₀_lt : g₀.val < C.numInternal := g₀.isLt
  have hrev_empty :
      (∀ i : Fin m, (C.outInputs i).count (.inr g₀) = 0) ∧
      (∀ (p : Fin C.numInternal) (hgp : g₀.val < p.val),
        (C.gateInputs p).count (.inr ⟨g₀.val, hgp⟩) = 0) := by
    have hlen : (C.reversedGateInputs ⟨C.numInternal - 1 - g₀.val, by omega⟩).length = 0 := by
      rw [hdead]; rfl
    simp only [reversedGateInputs, List.length_append, List.length_flatMap,
      List.length_replicate] at hlen
    have h1 : (List.map (fun i ↦ (C.outInputs i).count (.inr ⟨C.numInternal - 1 -
        (C.numInternal - 1 - g₀.val), by omega⟩)) (List.finRange m)).sum = 0 := by omega
    have h2 : (List.map (fun p' : Fin (C.numInternal - 1 - g₀.val) ↦
        (C.gateInputs ⟨C.numInternal - 1 - p'.val, by have := p'.isLt; omega⟩).count
          (.inr ⟨C.numInternal - 1 - (C.numInternal - 1 - g₀.val),
            by dsimp only; have := p'.isLt; omega⟩))
        (List.finRange (C.numInternal - 1 - g₀.val))).sum = 0 := by omega
    rw [sum_finRange_eq] at h1 h2
    refine ⟨fun i ↦ ?_, fun p hgp ↦ ?_⟩
    · have hi := Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_univ i)
      have heq : (⟨C.numInternal - 1 - (C.numInternal - 1 - g₀.val), by omega⟩ :
          Fin C.numInternal) = g₀ := Fin.ext (by dsimp only; omega)
      rwa [heq] at hi
    · let p' : Fin (C.numInternal - 1 - g₀.val) :=
        ⟨C.numInternal - 1 - p.val, by have := p.isLt; omega⟩
      have hp := Finset.sum_eq_zero_iff.mp h2 p' (Finset.mem_univ p')
      have hfin : (C.gateInputs p).count (.inr ⟨g₀.val, hgp⟩) =
          (C.gateInputs ⟨C.numInternal - 1 - p'.val, by have := p'.isLt; omega⟩).count
            (.inr ⟨C.numInternal - 1 - (C.numInternal - 1 - g₀.val),
              by dsimp only; have := p'.isLt; omega⟩) := by
        have hv : C.numInternal - 1 - p'.val = p.val := by dsimp [p']; have := p.isLt; omega
        have hgv : C.numInternal - 1 - (C.numInternal - 1 - g₀.val) = g₀.val := by omega
        cases p with
        | mk pv hpv =>
          dsimp only at hv hgp
          have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < a)
              (ha' : pv < C.numInternal) (hb' : g₀.val < pv),
              a = pv → b = g₀.val →
              (C.gateInputs ⟨pv, ha'⟩).count (.inr ⟨g₀.val, hb'⟩) =
                (C.gateInputs ⟨a, ha⟩).count (.inr ⟨b, hb⟩) := by
            rintro _ _ _ _ _ _ rfl rfl; rfl
          exact hfn _ _ _ _ hpv hgp hv hgv
      rw [hfin]
      exact hp
  let N' := C.numInternal - 1
  have hN : N' + 1 = C.numInternal := by omega
  let liftIdx : Fin N' → Fin C.numInternal := fun g ↦
    if g.val < g₀.val then ⟨g.val, by omega⟩ else ⟨g.val + 1, by omega⟩
  have hlift_val : ∀ g : Fin N',
      (liftIdx g).val = if g.val < g₀.val then g.val else g.val + 1 := by
    intro g
    dsimp only [liftIdx]
    split_ifs <;> rfl
  let shrinkWireOpt {k : ℕ} (hk : k < N') :
      Fin n ⊕ Fin (liftIdx ⟨k, hk⟩).val → Option (Fin n ⊕ Fin k) :=
    fun w ↦
      match w with
      | .inl j => some (.inl j)
      | .inr q =>
        if hq : q.val < g₀.val then
          some (.inr ⟨q.val, by
            have hl := hlift_val ⟨k, hk⟩
            dsimp only at hl
            have hqlt := q.isLt
            split_ifs at hl <;> omega⟩)
        else if hq2 : g₀.val < q.val then
          some (.inr ⟨q.val - 1, by
            have hl := hlift_val ⟨k, hk⟩
            dsimp only at hl
            have hqlt := q.isLt
            split_ifs at hl <;> omega⟩)
        else none
  let shrinkOutWireOpt : Fin n ⊕ Fin C.numInternal → Option (Fin n ⊕ Fin N') :=
    fun w ↦
      match w with
      | .inl j => some (.inl j)
      | .inr q =>
        if hq : q.val < g₀.val then
          some (.inr ⟨q.val, by have := q.isLt; dsimp only [N']; omega⟩)
        else if hq2 : g₀.val < q.val then
          some (.inr ⟨q.val - 1, by have := q.isLt; dsimp only [N']; omega⟩)
        else none
  have hgate_some : ∀ (g : Fin N') (w : Fin n ⊕ Fin (liftIdx g).val),
      w ∈ C.gateInputs (liftIdx g) → (shrinkWireOpt g.isLt w).isSome := by
    intro g w hw
    cases w with
    | inl j => rfl
    | inr q =>
      have hqne : q.val ≠ g₀.val := by
        intro hqeq
        have hgp : g₀.val < (liftIdx g).val := hqeq ▸ q.isLt
        have hzero := hrev_empty.2 (liftIdx g) hgp
        have hcnt_pos : 0 < (C.gateInputs (liftIdx g)).count (.inr ⟨g₀.val, hgp⟩) := by
          rw [List.count_pos_iff]
          convert hw using 2
          exact Fin.ext hqeq.symm
        omega
      dsimp only [shrinkWireOpt]
      by_cases hq : q.val < g₀.val
      · simp [hq]
      · have hq2 : g₀.val < q.val := by omega
        simp [hq, hq2]
  have hout_some : ∀ (i : Fin m) (w : Fin n ⊕ Fin C.numInternal),
      w ∈ C.outInputs i → (shrinkOutWireOpt w).isSome := by
    intro i w hw
    cases w with
    | inl j => rfl
    | inr q =>
      have hqne : q ≠ g₀ := by
        intro hqeq
        subst hqeq
        have hzero := hrev_empty.1 i
        have hpos : 0 < (C.outInputs i).count (.inr q) := List.count_pos_iff.mpr hw
        omega
      have hqne_val : q.val ≠ g₀.val := fun h ↦ hqne (Fin.ext h)
      dsimp only [shrinkOutWireOpt]
      by_cases hq : q.val < g₀.val
      · simp [hq]
      · have hq2 : g₀.val < q.val := by omega
        simp [hq, hq2]
  have filterMap_length_of_isSome : ∀ {α β : Type} (f : α → Option β) (l : List α),
      (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length := by
    intro α β f l h
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha := h a List.mem_cons_self
      cases hfa : f a with
      | none => simp [hfa] at ha
      | some b =>
        simp [hfa, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
  have filterMap_map_sum_eq : ∀ {α β : Type} (f : α → Option β) (g₁ : β → ℕ) (g₂ : α → ℕ)
      (l : List α), (∀ x ∈ l, ∃ b, f x = some b ∧ g₁ b = g₂ x) →
      ((l.filterMap f).map g₁).sum = (l.map g₂).sum := by
    intro α β f g₁ g₂ l h
    induction l with
    | nil => rfl
    | cons a t ih =>
      obtain ⟨b, hfa, hgb⟩ := h a List.mem_cons_self
      simp only [List.filterMap_cons, hfa, List.map_cons, List.sum_cons, hgb]
      rw [ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
  let C' : SemigroupDAGCircuit n m :=
    { numInternal := N'
      gateInputs := fun g ↦ (C.gateInputs (liftIdx g)).filterMap (shrinkWireOpt g.isLt)
      gateInputs_ne_nil := fun g h ↦ by
        have hlen := filterMap_length_of_isSome (shrinkWireOpt g.isLt)
          (C.gateInputs (liftIdx g)) (hgate_some g)
        rw [h, List.length_nil] at hlen
        exact C.gateInputs_ne_nil (liftIdx g) (List.eq_nil_of_length_eq_zero hlen.symm)
      outInputs := fun i ↦ (C.outInputs i).filterMap shrinkOutWireOpt
      outInputs_ne_nil := fun i h ↦ by
        have hlen := filterMap_length_of_isSome shrinkOutWireOpt (C.outInputs i) (hout_some i)
        rw [h, List.length_nil] at hlen
        exact C.outInputs_ne_nil i (List.eq_nil_of_length_eq_zero hlen.symm) }
  have hpath_eq : ∀ (k : ℕ) (hk : k < N') (j : Fin n),
      C'.internalPathCount j k hk =
        C.internalPathCount j (liftIdx ⟨k, hk⟩).val (liftIdx ⟨k, hk⟩).isLt := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk j
      have hgi : C'.gateInputs ⟨k, hk⟩ =
          (C.gateInputs (liftIdx ⟨k, hk⟩)).filterMap (shrinkWireOpt hk) := rfl
      rw [internalPathCount_eq C' j k hk, internalPathCount_eq C j _ _, hgi]
      refine filterMap_map_sum_eq (shrinkWireOpt hk) _ _ _ fun w hw ↦ ?_
      cases w with
      | inl j' => exact ⟨.inl j', rfl, rfl⟩
      | inr q =>
        have hqne : q.val ≠ g₀.val := by
          intro hqeq
          have hgp : g₀.val < (liftIdx ⟨k, hk⟩).val := hqeq ▸ q.isLt
          have hzero := hrev_empty.2 (liftIdx ⟨k, hk⟩) hgp
          have hcnt_pos : 0 < (C.gateInputs (liftIdx ⟨k, hk⟩)).count (.inr ⟨g₀.val, hgp⟩) := by
            rw [List.count_pos_iff]
            convert hw using 2
            exact Fin.ext hqeq.symm
          omega
        by_cases hq : q.val < g₀.val
        · have hlt : q.val < k := by
            have hl := hlift_val ⟨k, hk⟩; dsimp only at hl; have := q.isLt
            split_ifs at hl <;> omega
          refine ⟨.inr ⟨q.val, hlt⟩, by simp only [shrinkWireOpt, hq, ↓reduceDIte], ?_⟩
          dsimp only
          rw [ih q.val hlt (lt_trans hlt hk) j]
          have hlv : (liftIdx ⟨q.val, lt_trans hlt hk⟩).val = q.val := by
            rw [hlift_val]; dsimp only; simp only [hq, ↓reduceIte]
          have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < C.numInternal),
              a = b → C.internalPathCount j a ha = C.internalPathCount j b hb := by
            rintro _ _ _ _ rfl; rfl
          exact hfn _ _ _ _ hlv
        · have hq2 : g₀.val < q.val := by omega
          have hlt : q.val - 1 < k := by
            have hl := hlift_val ⟨k, hk⟩; dsimp only at hl; have := q.isLt
            split_ifs at hl <;> omega
          refine ⟨.inr ⟨q.val - 1, hlt⟩, by simp only [shrinkWireOpt, hq, hq2, ↓reduceDIte], ?_⟩
          dsimp only
          rw [ih (q.val - 1) hlt (lt_trans hlt hk) j]
          have hlv : (liftIdx ⟨q.val - 1, lt_trans hlt hk⟩).val = q.val := by
            rw [hlift_val]; dsimp only
            have hnotlt : ¬ (q.val - 1 < g₀.val) := by omega
            simp only [hnotlt, ↓reduceIte]; omega
          have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < C.numInternal),
              a = b → C.internalPathCount j a ha = C.internalPathCount j b hb := by
            rintro _ _ _ _ rfl; rfl
          exact hfn _ _ _ _ hlv
  refine ⟨C', by dsimp [C']; omega, ?_, fun i j ↦ ?_⟩
  · rw [wireSize_eq, wireSize_eq]
    have hgate_len' : ∀ g : Fin N', (C'.gateInputs g).length = (C.gateInputs (liftIdx g)).length :=
      fun g ↦ filterMap_length_of_isSome (shrinkWireOpt g.isLt) (C.gateInputs (liftIdx g))
        (hgate_some g)
    have hout_len' : ∀ i : Fin m, (C'.outInputs i).length = (C.outInputs i).length :=
      fun i ↦ filterMap_length_of_isSome shrinkOutWireOpt (C.outInputs i) (hout_some i)
    change (∑ g : Fin N', (C'.gateInputs g).length) + (∑ i : Fin m, (C'.outInputs i).length) ≤ _
    simp only [hgate_len', hout_len']
    have hinj : Function.Injective liftIdx := by
      intro a b hab
      have hv := congrArg Fin.val hab
      rw [hlift_val a, hlift_val b] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    have hsum_le :
        (∑ g : Fin N', (C.gateInputs (liftIdx g)).length) ≤
          ∑ p : Fin C.numInternal, (C.gateInputs p).length := by
      calc
        ∑ g : Fin N', (C.gateInputs (liftIdx g)).length
            = ∑ p ∈ (Finset.univ : Finset (Fin N')).image liftIdx, (C.gateInputs p).length :=
          (Finset.sum_image (f := fun p ↦ (C.gateInputs p).length)
            fun a _ b _ h ↦ hinj h).symm
        _ ≤ ∑ p : Fin C.numInternal, (C.gateInputs p).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  · have hoi : C'.outInputs i = (C.outInputs i).filterMap shrinkOutWireOpt := rfl
    rw [outPathCount_eq C' i j, outPathCount_eq C i j, hoi]
    refine filterMap_map_sum_eq shrinkOutWireOpt _ _ _ fun w hw ↦ ?_
    cases w with
    | inl j' =>
      exact ⟨.inl j', rfl, by rw [wirePathCount_inl, wirePathCount_inl]⟩
    | inr q =>
      have hqne : q ≠ g₀ := by
        intro hqeq
        subst hqeq
        have hzero := hrev_empty.1 i
        have hpos : 0 < (C.outInputs i).count (.inr q) := List.count_pos_iff.mpr hw
        omega
      have hqne_val : q.val ≠ g₀.val := fun h ↦ hqne (Fin.ext h)
      by_cases hq : q.val < g₀.val
      · have hlt : q.val < N' := by have := q.isLt; dsimp only [N']; omega
        refine ⟨.inr ⟨q.val, hlt⟩, by simp only [shrinkOutWireOpt, hq, ↓reduceDIte], ?_⟩
        rw [wirePathCount_inr, wirePathCount_inr, hpath_eq q.val hlt j]
        have hlv : (liftIdx ⟨q.val, hlt⟩).val = q.val := by
          rw [hlift_val]; dsimp only; simp only [hq, ↓reduceIte]
        have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < C.numInternal),
            a = b → C.internalPathCount j a ha = C.internalPathCount j b hb := by
          rintro _ _ _ _ rfl; rfl
        exact hfn _ _ _ _ hlv
      · have hq2 : g₀.val < q.val := by omega
        have hlt : q.val - 1 < N' := by have := q.isLt; dsimp only [N']; omega
        refine ⟨.inr ⟨q.val - 1, hlt⟩, by simp only [shrinkOutWireOpt, hq, hq2, ↓reduceDIte], ?_⟩
        rw [wirePathCount_inr, wirePathCount_inr, hpath_eq (q.val - 1) hlt j]
        have hlv : (liftIdx ⟨q.val - 1, hlt⟩).val = q.val := by
          rw [hlift_val]; dsimp only
          have hnotlt : ¬ (q.val - 1 < g₀.val) := by omega
          simp only [hnotlt, ↓reduceIte]; omega
        have hfn : ∀ (a b : ℕ) (ha : a < C.numInternal) (hb : b < C.numInternal),
            a = b → C.internalPathCount j a ha = C.internalPathCount j b hb := by
          rintro _ _ _ _ rfl; rfl
        exact hfn _ _ _ _ hlv

/-- **Observation 2.1**: Let `C` be any regular circuit computing a `0/1`-matrix `A` whose
transpose `Aᵀ` has nonempty rows (no all-zero columns in `A`). Then reversing all wires of `C`
(after pruning any dead internal gates) yields a regular circuit `Cᵀ` computing `Aᵀ` over every
commutative semigroup with `Cᵀ.wireSize ≤ C.wireSize`. -/
theorem observation_2_1 {m n : ℕ} {C : SemigroupDAGCircuit n m}
    {A : Matrix (Fin m) (Fin n) Bool} (hreg : C.IsRegularFor A)
    (hAT : HasNonemptyRows A.transpose) :
    ∃ C' : SemigroupDAGCircuit m n,
      C'.IsRegularFor A.transpose ∧ C'.wireSize ≤ C.wireSize := by
  classical
  have hprune : ∀ (k : ℕ) (C : SemigroupDAGCircuit n m),
      C.numInternal = k → C.IsRegularFor A →
      ∃ C₁ : SemigroupDAGCircuit n m,
        C₁.IsTrimmed ∧ C₁.IsRegularFor A ∧ C₁.wireSize ≤ C.wireSize := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C hk hregC
      by_cases hdead : ∃ g' : Fin C.numInternal, C.reversedGateInputs g' = []
      · obtain ⟨g', hg'⟩ := hdead
        let g₀ : Fin C.numInternal := ⟨C.numInternal - 1 - g'.val, by omega⟩
        have hdead' : C.reversedGateInputs ⟨C.numInternal - 1 - g₀.val, by omega⟩ = [] := by
          have hg'_eq : (⟨C.numInternal - 1 - g₀.val, by omega⟩ : Fin C.numInternal) = g' :=
            Fin.ext (by dsimp only [g₀]; have := g'.isLt; omega)
          rw [hg'_eq]
          exact hg'
        obtain ⟨C₁, hlt, hsz, hpc⟩ := exists_drop_dead_internal C g₀ hdead'
        have hreg₁ : C₁.IsRegularFor A := fun i j ↦ (hpc i j).trans (hregC i j)
        obtain ⟨C₂, htrim₂, hreg₂, hsz₂⟩ := ih C₁.numInternal (hk ▸ hlt) C₁ rfl hreg₁
        exact ⟨C₂, htrim₂, hreg₂, hsz₂.trans hsz⟩
      · push Not at hdead
        have hout_ne : ∀ j : Fin n, C.reversedOutInputs j ≠ [] := by
          intro j hempty
          obtain ⟨i, hi⟩ := hAT j
          have h1 : C.outPathCount i j = 1 := by
            rw [hregC i j]
            simpa [Matrix.transpose_apply] using hi
          have hlen : (C.reversedOutInputs j).length = 0 := by rw [hempty]; rfl
          simp only [reversedOutInputs, List.length_append, List.length_flatMap,
            List.length_replicate] at hlen
          have ha : (List.map (fun i' ↦ (C.outInputs i').count (.inl j))
              (List.finRange m)).sum = 0 := by omega
          have hb : (List.map (fun p' : Fin C.numInternal ↦
              (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j))
              (List.finRange C.numInternal)).sum = 0 := by omega
          rw [sum_finRange_eq] at ha hb
          have ha_i := Finset.sum_eq_zero_iff.mp ha i (Finset.mem_univ i)
          have hzero_sum :
              ∑ p' : Fin C.numInternal,
                (C.gateInputs ⟨C.numInternal - 1 - p'.val, by omega⟩).count (.inl j) *
                  C.pathCountFromInternal i p'.val p'.isLt = 0 := by
            refine Finset.sum_eq_zero fun p' _ ↦ ?_
            have hp' := Finset.sum_eq_zero_iff.mp hb p' (Finset.mem_univ p')
            simp [hp']
          rw [outPathCount_eq_sum_fromInternal, ha_i, hzero_sum] at h1
          omega
        exact ⟨C, ⟨hdead, hout_ne⟩, hregC, le_refl _⟩
  obtain ⟨C₁, htrim₁, hreg₁, hsz₁⟩ := hprune C.numInternal C rfl hreg
  obtain ⟨hregT, hszT⟩ := reverse_regular_of_trimmed hreg₁ htrim₁
  exact ⟨C₁.reverse htrim₁, hregT, hszT ▸ hsz₁⟩

end SemigroupDAGCircuit

end Papers.toc_v021a009
