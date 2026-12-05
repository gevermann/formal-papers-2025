module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.CarryTree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2.3 (`lem_add`): 1D Logarithmic-Depth Quantum Carry-Lookahead Adder

This module proves **Lemma 2.3** (`lem_add`, `arXiv:2504.20832`, Section 2.4 & Appendix A.4) by
assembling Draper's in-place quantum carry-lookahead adder (`Draper06qcla`) on a 1D line of `5n`
qubits with nearest-neighbor connectivity and mid-circuit measurements in depth `O(log n)`.
The reusable block-parallel helper layers (`sumCarryCnotCircuit`, `blockNotLayer`) are also shared
by the `4n`-qubit classical-constant adders in `ClassicalAdder`.

## Main definitions

* `invPerm`: permutation constructor from an involutive function.
* `sumCarryCnotPerm`, `sumCarryCnotCircuit`, `blockNotPerm`, `blockNotLayer`: reusable parallel
  block-local circuits for sum-carry CNOTs and masked Pauli-`X` layers.
* `qclaLayoutEquiv`, `addAncSet`, `qclaTargetUnitary`, `qclaDynamicCircuit`: `5n`-qubit 1D
  dynamic quantum carry-lookahead adder implementing `ADD` (`eq_ADD_def`).

## Main results

* `qclaDynamicCircuit_depth_le`, `qclaDynamicCircuit_implementsUnitary`,
  `qclaTargetUnitary_preservesAncZero`.
* `lemma_add`: **Lemma 2.3** (`lem_add`, `arXiv:2504.20832`, L532–534).
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Involutive Permutations and Reusable Parallel Block-Local Circuits -/

/-- Build an `Equiv.Perm` from an involutive function. -/
@[expose] def invPerm {α : Type*} (f : α → α) (hf : ∀ x, f (f x) = x) : Equiv.Perm α :=
  ⟨f, f, hf, hf⟩

theorem invPerm_apply {α : Type*} (f : α → α) (hf : ∀ x, f (f x) = x) (x : α) :
    invPerm f hf x = f x := by
  rfl

private theorem foldr_matrix_eq_mul {W : ℕ} (Cs : List (LineCircuit W))
    (A : unitaryGroup (Fin W → Bool) ℂ) :
    Cs.foldr (fun C acc => acc * C.matrix) A = A * Cs.foldr (fun C acc => acc * C.matrix) 1 := by
  induction Cs with
  | nil => simp
  | cons C rest ih => simp only [List.foldr_cons, ih, mul_assoc]

/-- Exact permutation applying `Toffoli(5k, 5k+1 → 5k+2)` for `k < m` (`m ≤ n`). -/
@[expose] def blockToffoliPerm (n m : ℕ) : Equiv.Perm (Fin (5 * n) → Bool) :=
  invPerm
    (fun x q =>
      if h : q.val / 5 < m ∧ q.val % 5 = 2 then
        x q ^^ (x ⟨5 * (q.val / 5), by omega⟩ && x ⟨5 * (q.val / 5) + 1, by omega⟩)
      else x q)
    (fun x => by
      funext q
      by_cases h : q.val / 5 < m ∧ q.val % 5 = 2
      · have h0 : ¬((5 * (q.val / 5)) / 5 < m ∧ (5 * (q.val / 5)) % 5 = 2) := fun hc => by omega
        have h1 : ¬((5 * (q.val / 5) + 1) / 5 < m ∧ (5 * (q.val / 5) + 1) % 5 = 2) :=
          fun hc => by omega
        rw [dite_eq_left h]; dsimp only
        rw [dite_eq_left h, dite_eq_right h0, dite_eq_right h1,
          Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h]; dsimp only; rw [dite_eq_right h])

/-- Parallel depth-`≤ 7` circuit applying `Toffoli(5k, 5k+1 → 5k+2)` for all `k < m` (`m ≤ n`). -/
noncomputable def blockToffoliCircuit (n m : ℕ) (hm : m ≤ n) : LineCircuit (5 * n) :=
  LineCircuit.mergeList
    ((List.finRange m).map fun k => toffoli3LineCircuit.shift (5 * k.val) (by omega))
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hlt => ?_) (List.pairwise_lt_finRange m)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [LineCircuit.mem_support_iff] at hq1 hq2
      obtain ⟨L₁, hL1, hq1⟩ := hq1
      obtain ⟨L₂, hL2, hq2⟩ := hq2
      obtain ⟨j₁, hj1, rfl⟩ := List.mem_iff_getElem.mp hL1
      obtain ⟨j₂, hj2, rfl⟩ := List.mem_iff_getElem.mp hL2
      rw [LineCircuit.getElem_shift, LineLayer.support_shift, Finset.mem_map] at hq1 hq2
      obtain ⟨a₁, _, ha1⟩ := hq1
      obtain ⟨a₂, _, ha2⟩ := hq2
      have h1 := congrArg Fin.val ha1
      have h2 := congrArg Fin.val ha2
      simp only [Cslib.Quantum.blockEmb_apply_val] at h1 h2
      have := a₁.isLt; have := a₂.isLt; have : k₁.val < k₂.val := hlt; omega)

private theorem depth_blockToffoliCircuit_le (n m : ℕ) (hm : m ≤ n) :
    (blockToffoliCircuit n m hm).depth ≤ 7 := by
  refine LineCircuit.depth_mergeList_le _ _ 7 fun C hC => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  rw [LineCircuit.depth_shift, depth_toffoli3LineCircuit]

private theorem matrix_toffoli3_shift_eq_perm {n : ℕ} (k : Fin n) :
    (toffoli3LineCircuit.shift (5 * k.val) (by omega : 5 * k.val + 3 ≤ 5 * n)).matrix =
      permUnitary
        (invPerm (α := Fin (5 * n) → Bool)
          (fun x q =>
            if q = ⟨5 * k.val + 2, by omega⟩ then
              x q ^^ (x ⟨5 * k.val, by omega⟩ && x ⟨5 * k.val + 1, by omega⟩)
            else x q)
          (fun x => by
            funext q
            by_cases hq : q = ⟨5 * k.val + 2, by omega⟩
            · subst hq
              have h0 : (⟨5 * k.val, by omega⟩ : Fin (5 * n)) ≠ ⟨5 * k.val + 2, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              have h1 : (⟨5 * k.val + 1, by omega⟩ : Fin (5 * n)) ≠ ⟨5 * k.val + 2, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [h0, h1]
            · simp [hq])) := by
  apply Subtype.ext; ext y x
  rw [LineCircuit.matrix_shift_apply, matrix_toffoli3LineCircuit, toffoliUnitary_apply,
    permUnitary_apply, invPerm_apply]
  let e : Fin 3 ↪ Fin (5 * n) :=
    Cslib.Quantum.blockEmb (5 * k.val) (by omega : 5 * k.val + 3 ≤ 5 * n)
  have he0 : e 0 = ⟨5 * k.val, by omega⟩ := Fin.ext (by simp [e])
  have he1 : e 1 = ⟨5 * k.val + 1, by omega⟩ := Fin.ext (by simp [e]; omega)
  have he2 : e 2 = ⟨5 * k.val + 2, by omega⟩ := Fin.ext (by simp [e]; omega)
  have hiff :
      (Cslib.Quantum.AgreeOff e y x ∧
        y ∘ e = Function.update (x ∘ e) 2 ((x ∘ e) 2 ^^ ((x ∘ e) 0 && (x ∘ e) 1))) ↔
      y = fun q =>
        if q = ⟨5 * k.val + 2, by omega⟩ then
          x q ^^ (x ⟨5 * k.val, by omega⟩ && x ⟨5 * k.val + 1, by omega⟩)
        else x q := by
    constructor
    · rintro ⟨hoff, hin⟩
      funext q
      by_cases h2 : q = ⟨5 * k.val + 2, by omega⟩
      · subst h2; rw [ite_eq_left rfl]
        have := congrFun hin 2
        simpa only [Function.comp_apply, Function.update_self, he0, he1, he2] using this
      · rw [ite_eq_right h2]
        by_cases h0 : q = ⟨5 * k.val, by omega⟩
        · subst h0
          have := congrFun hin 0
          simpa only [Function.comp_apply, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            he0] using this
        · by_cases h1 : q = ⟨5 * k.val + 1, by omega⟩
          · subst h1
            have := congrFun hin 1
            simpa only [Function.comp_apply, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              he1] using this
          · exact hoff q fun i hi => by
              fin_cases i <;> dsimp only at hi
              · exact h0 (he0.symm.trans hi).symm
              · exact h1 (he1.symm.trans hi).symm
              · exact h2 (he2.symm.trans hi).symm
    · intro hy; subst hy
      refine ⟨fun q hnq => ite_eq_right fun h2 => hnq 2 (he2.trans h2.symm), funext fun i => ?_⟩
      fin_cases i
      · have hne : (⟨5 * k.val, by omega⟩ : Fin (5 * n)) ≠ ⟨5 * k.val + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        change (if e 0 = _ then _ else _) = Function.update (x ∘ e) 2 _ 0
        rw [he0, ite_eq_right hne, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        simp [he0]
      · have hne : (⟨5 * k.val + 1, by omega⟩ : Fin (5 * n)) ≠ ⟨5 * k.val + 2, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        change (if e 1 = _ then _ else _) = Function.update (x ∘ e) 2 _ 1
        rw [he1, ite_eq_right hne, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        simp [he1]
      · change (if e 2 = _ then _ else _) = Function.update (x ∘ e) 2 _ 2
        rw [he2, ite_eq_left rfl, Function.update_self]
        simp [he0, he1, he2]
  change (if Cslib.Quantum.AgreeOff e y x then
      if y ∘ e = Function.update (x ∘ e) 2 ((x ∘ e) 2 ^^ ((x ∘ e) 0 && (x ∘ e) 1)) then 1 else 0
    else 0) = _
  by_cases hc : y = fun q =>
      if q = ⟨5 * k.val + 2, by omega⟩ then
        x q ^^ (x ⟨5 * k.val, by omega⟩ && x ⟨5 * k.val + 1, by omega⟩)
      else x q
  · obtain ⟨hoff, hin⟩ := hiff.mpr hc
    rw [ite_eq_left hoff, ite_eq_left hin]
    exact (ite_eq_left hc).symm
  · rw [ite_eq_right hc]
    by_cases hoff : Cslib.Quantum.AgreeOff e y x
    · rw [ite_eq_left hoff, ite_eq_right fun hin => hc (hiff.mp ⟨hoff, hin⟩)]
    · rw [ite_eq_right hoff]

private theorem foldr_finRange_succ_matrix {W : ℕ} (m : ℕ)
    (f : (k : ℕ) → k < m + 1 → LineCircuit W) :
    ((List.finRange (m + 1)).map fun k => f k.val k.isLt).foldr
      (fun C acc => acc * C.matrix) 1 =
    (f m (Nat.lt_succ_self m)).matrix *
      ((List.finRange m).map fun k => f k.val (Nat.lt_succ_of_lt k.isLt)).foldr
        (fun C acc => acc * C.matrix) 1 := by
  have hsplit : List.finRange (m + 1) =
      (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
    rw [List.finRange_succ_last]; rfl
  rw [hsplit, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
    List.foldr_nil, one_mul, List.map_map, foldr_matrix_eq_mul]
  rfl

private theorem matrix_blockToffoliCircuit (n m : ℕ) (hm : m ≤ n) :
    (blockToffoliCircuit n m hm).matrix = permUnitary (blockToffoliPerm n m) := by
  rw [blockToffoliCircuit, LineCircuit.matrix_mergeList]
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
    rw [← permUnitary_refl]; congr 1
  | succ m ih =>
    rw [foldr_finRange_succ_matrix m (fun k hk =>
      toffoli3LineCircuit.shift (5 * k) (by omega : 5 * k + 3 ≤ 5 * n)), ih (by omega),
      matrix_toffoli3_shift_eq_perm (n := n) ⟨m, by omega⟩, permUnitary_mul_permUnitary]
    congr 1; apply Equiv.ext; intro x; funext q
    simp only [Equiv.trans_apply, blockToffoliPerm, invPerm_apply]
    by_cases hq : q = ⟨5 * m + 2, by omega⟩
    · subst hq
      have hm1 : ¬((5 * m + 2) / 5 < m ∧ (5 * m + 2) % 5 = 2) := by omega
      have hm2 : (5 * m + 2) / 5 < m + 1 ∧ (5 * m + 2) % 5 = 2 := by omega
      have h0 : ¬((5 * m) / 5 < m ∧ (5 * m) % 5 = 2) := by omega
      have h1 : ¬((5 * m + 1) / 5 < m ∧ (5 * m + 1) % 5 = 2) := by omega
      have hdiv : (5 * m + 2) / 5 = m := by omega
      rw [ite_eq_left rfl, dite_eq_right hm1, dite_eq_left hm2, dite_eq_right h0, dite_eq_right h1]
      simp only [hdiv]
    · rw [ite_eq_right hq]
      by_cases hlt : q.val / 5 < m ∧ q.val % 5 = 2
      · have hlt' : q.val / 5 < m + 1 ∧ q.val % 5 = 2 := ⟨by omega, hlt.2⟩
        rw [dite_eq_left hlt, dite_eq_left hlt']
      · have hlt' : ¬(q.val / 5 < m + 1 ∧ q.val % 5 = 2) := by
          rintro ⟨h1, h2⟩
          by_cases he : q.val / 5 = m
          · exact hq (Fin.ext (by dsimp only; omega))
          · exact hlt ⟨by omega, h2⟩
        rw [dite_eq_right hlt, dite_eq_right hlt']

/-- Exact permutation applying `CNOT(5k+1 → 5k)` for `k < m` (`m ≤ n`). -/
@[expose] def blockCnotCtoBPerm (n m : ℕ) : Equiv.Perm (Fin (5 * n) → Bool) :=
  invPerm
    (fun x q =>
      if h : q.val / 5 < m ∧ q.val % 5 = 0 then x q ^^ x ⟨5 * (q.val / 5) + 1, by omega⟩
      else x q)
    (fun x => by
      funext q
      by_cases h : q.val / 5 < m ∧ q.val % 5 = 0
      · have h1 : ¬((5 * (q.val / 5) + 1) / 5 < m ∧ (5 * (q.val / 5) + 1) % 5 = 0) :=
          fun hc => by omega
        rw [dite_eq_left h]; dsimp only
        rw [dite_eq_left h, dite_eq_right h1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h]; dsimp only; rw [dite_eq_right h])

/-- Depth-`≤ 1` circuit applying `CNOT(5k+1 → 5k)` via `cnotRevGate` for all `k < m` (`m ≤ n`). -/
noncomputable def blockCnotCtoBCircuit (n m : ℕ) (hm : m ≤ n) : LineCircuit (5 * n) :=
  LineCircuit.mergeList
    ((List.finRange m).map fun k =>
      [LineLayer.singleton (.adj ⟨5 * k.val, by omega⟩ (by dsimp only; omega) cnotRevGate)])
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hlt => ?_) (List.pairwise_lt_finRange m)
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      have : k₁.val < k₂.val := hlt
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have := congrArg Fin.val h; dsimp only at this; omega))

private theorem depth_blockCnotCtoBCircuit_le (n m : ℕ) (hm : m ≤ n) :
    (blockCnotCtoBCircuit n m hm).depth ≤ 1 := by
  refine LineCircuit.depth_mergeList_le _ _ 1 fun C hC => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  simp [LineCircuit.depth_cons, LineCircuit.depth_nil]

private theorem matrix_adj_cnotRevGate {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    (LineGate.adj q hq cnotRevGate).toPlacedGate.matrix =
      cnotUnitary ⟨q.val + 1, hq⟩ q (fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega) := by
  apply Subtype.ext; ext y x
  change (place (LineGate.adjEmb q hq) cnotRevGate : Matrix _ _ ℂ) y x = _
  rw [place_apply, cnotRevGate_apply, cnotUnitary_apply]
  simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
  have hiff :
      ((∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j) ∧
        (y q = (x q ^^ x ⟨q.val + 1, hq⟩) ∧ y ⟨q.val + 1, hq⟩ = x ⟨q.val + 1, hq⟩)) ↔
      y = Function.update x q (x q ^^ x ⟨q.val + 1, hq⟩) := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext j
      by_cases hj0 : j = q
      · subst hj0; simpa using h0
      · rw [Function.update_of_ne hj0]
        by_cases hj1 : j = ⟨q.val + 1, hq⟩
        · subst hj1; exact h1
        · exact hoff j fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hj0 (by simpa [LineGate.adjEmb_zero] using hi.symm)
            · exact hj1 (by simpa [LineGate.adjEmb_one] using hi.symm)
    · intro hy; subst hy
      refine ⟨fun j hnj => ?_, by simp, ?_⟩
      · have hne : j ≠ q := fun h => hnj ⟨0, by rw [LineGate.adjEmb_zero, h]⟩
        simp [Function.update_of_ne hne]
      · have hne : (⟨q.val + 1, hq⟩ : Fin W) ≠ q := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [Function.update_of_ne hne]
  by_cases hc : y = Function.update x q (x q ^^ x ⟨q.val + 1, hq⟩)
  · obtain ⟨hoff, hin⟩ := hiff.mpr hc
    rw [ite_eq_left hoff, ite_eq_left hin]
    exact (ite_eq_left hc).symm
  · rw [ite_eq_right hc]
    by_cases hoff : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j
    · rw [ite_eq_left hoff, ite_eq_right fun hin => hc (hiff.mp ⟨hoff, hin⟩)]
    · rw [ite_eq_right hoff]

private theorem matrix_blockCnotCtoBCircuit (n m : ℕ) (hm : m ≤ n) :
    (blockCnotCtoBCircuit n m hm).matrix = permUnitary (blockCnotCtoBPerm n m) := by
  rw [blockCnotCtoBCircuit, LineCircuit.matrix_mergeList]
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
    rw [← permUnitary_refl]; congr 1
  | succ m ih =>
    rw [foldr_finRange_succ_matrix m (fun k hk =>
      [LineLayer.singleton (W := 5 * n)
        (.adj ⟨5 * k, by omega⟩ (by dsimp only; omega) cnotRevGate)]),
      ih (by omega), LineCircuit.matrix_cons, LineCircuit.matrix_nil,
      one_mul, LineLayer.matrix_singleton, matrix_adj_cnotRevGate]
    have hcnot : cnotUnitary (W := 5 * n) ⟨5 * m + 1, by omega⟩ ⟨5 * m, by omega⟩ (by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega) =
      permUnitary (invPerm (α := Fin (5 * n) → Bool)
        (fun x => Function.update x ⟨5 * m, by omega⟩
          (x ⟨5 * m, by omega⟩ ^^ x ⟨5 * m + 1, by omega⟩))
        (fun x => by
          funext q
          by_cases hq : q = ⟨5 * m, by omega⟩
          · subst hq
            have hne : (⟨5 * m + 1, by omega⟩ : Fin (5 * n)) ≠ ⟨5 * m, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [Function.update, hne]
          · simp [Function.update, hq])) := by
      apply Subtype.ext; ext y x; rw [cnotUnitary_apply, permUnitary_apply]; rfl
    rw [hcnot, permUnitary_mul_permUnitary]
    congr 1; apply Equiv.ext; intro x; funext q
    simp only [Equiv.trans_apply, blockCnotCtoBPerm, invPerm_apply]
    by_cases hq : q = ⟨5 * m, by omega⟩
    · subst hq
      have hm1 : ¬((5 * m) / 5 < m ∧ (5 * m) % 5 = 0) := by omega
      have hm2 : (5 * m) / 5 < m + 1 ∧ (5 * m) % 5 = 0 := by omega
      have h1 : ¬((5 * m + 1) / 5 < m ∧ (5 * m + 1) % 5 = 0) := by omega
      have hdiv : (5 * m) / 5 = m := by omega
      rw [Function.update_self, dite_eq_right hm1, dite_eq_left hm2, dite_eq_right h1]
      simp only [hdiv]
    · rw [Function.update_of_ne hq]
      by_cases hlt : q.val / 5 < m ∧ q.val % 5 = 0
      · have hlt' : q.val / 5 < m + 1 ∧ q.val % 5 = 0 := ⟨by omega, hlt.2⟩
        rw [dite_eq_left hlt, dite_eq_left hlt']
      · have hlt' : ¬(q.val / 5 < m + 1 ∧ q.val % 5 = 0) := by
          rintro ⟨h1, h2⟩
          by_cases he : q.val / 5 = m
          · exact hq (Fin.ext (by dsimp only; omega))
          · exact hlt ⟨by omega, h2⟩
        rw [dite_eq_right hlt, dite_eq_right hlt']

/-- Exact permutation applying `CNOT(s*(k-1)+rG → s*k)` for `1 ≤ k < m + 1` (`m + 1 ≤ n`). -/
@[expose] def sumCarryCnotPerm {n s : ℕ} (m : ℕ) (rG : ℕ) (hG : rG + 1 < s) (hG0 : 0 < rG) :
    Equiv.Perm (Fin (s * n) → Bool) :=
  invPerm
    (fun x q =>
      if h : 0 < q.val / s ∧ q.val / s - 1 < m ∧ q.val % s = 0 then
        x q ^^ x ⟨s * (q.val / s - 1) + rG, by
          have hqdiv : q.val / s < n := Nat.div_lt_of_lt_mul q.isLt
          have h1 : s * (q.val / s - 1) + rG < s * (q.val / s - 1 + 1) := by
            rw [mul_add, mul_one]; omega
          have h2 : s * (q.val / s - 1 + 1) ≤ s * n := Nat.mul_le_mul_left s (by omega)
          omega⟩
      else x q)
    (fun x => by
      funext q
      by_cases h : 0 < q.val / s ∧ q.val / s - 1 < m ∧ q.val % s = 0
      · have hsrc : ¬(0 < (s * (q.val / s - 1) + rG) / s ∧
            (s * (q.val / s - 1) + rG) / s - 1 < m ∧
            (s * (q.val / s - 1) + rG) % s = 0) := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        rw [dite_eq_left h]; dsimp only
        rw [dite_eq_left h, dite_eq_right hsrc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h]; dsimp only; rw [dite_eq_right h])

theorem sumCarryCnotPerm_apply {n s : ℕ} (m rG : ℕ) (hG : rG + 1 < s) (hG0 : 0 < rG)
    (x : Fin (s * n) → Bool) (q : Fin (s * n)) :
    sumCarryCnotPerm (n := n) (s := s) m rG hG hG0 x q =
      if h : 0 < q.val / s ∧ q.val / s - 1 < m ∧ q.val % s = 0 then
        x q ^^ x ⟨s * (q.val / s - 1) + rG, by
          have hqdiv : q.val / s < n := Nat.div_lt_of_lt_mul q.isLt
          have h1 : s * (q.val / s - 1) + rG < s * (q.val / s - 1 + 1) := by
            rw [mul_add, mul_one]; omega
          have h2 : s * (q.val / s - 1 + 1) ≤ s * n := Nat.mul_le_mul_left s (by omega)
          omega⟩
      else x q := by rfl

/-- Parallel depth-`≤ 4 * (s - rG)` circuit applying `CNOT(s*k + rG → s*(k+1))` for all `k < m`
(`m ≤ n - 1`). -/
noncomputable def sumCarryCnotCircuit {n s : ℕ} (m : ℕ) (hm : m ≤ n - 1) (rG : ℕ)
    (hG : rG + 1 < s) (hG0 : 0 < rG) : LineCircuit (s * n) :=
  LineCircuit.mergeList
    ((List.finRange m).map fun k =>
      gateSpanCircuit (W := s * n) (s * k.val + rG) (s * (k.val + 1))
        (by rw [mul_add, mul_one]; omega)
        (by
          have hk1 : k.val + 1 < n := by omega
          calc s * (k.val + 1) < s * (k.val + 1) + s := by omega
            _ = s * (k.val + 2) := by ring
            _ ≤ s * n := Nat.mul_le_mul_left s (by omega))
        Gate.cnot)
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hlt => ?_) (List.pairwise_lt_finRange m)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hb1 := support_gateSpanCircuit _ _ _ _ Gate.cnot q hq1
      have hb2 := support_gateSpanCircuit _ _ _ _ Gate.cnot q hq2
      have hle : s * (k₁.val + 1) ≤ s * k₂.val :=
        Nat.mul_le_mul_left s (Nat.succ_le_of_lt hlt)
      omega)

theorem depth_sumCarryCnotCircuit_le {n s : ℕ} (m : ℕ) (hm : m ≤ n - 1) (rG : ℕ)
    (hG : rG + 1 < s) (hG0 : 0 < rG) :
    (sumCarryCnotCircuit (n := n) (s := s) m hm rG hG hG0).depth ≤ 4 * (s - rG) := by
  refine LineCircuit.depth_mergeList_le _ _ (4 * (s - rG)) fun C hC => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  have hd := depth_gateSpanCircuit_le (W := s * n) (s * k.val + rG) (s * (k.val + 1))
    (by rw [mul_add, mul_one]; omega)
    (by
      have : k.val + 1 < n := by omega
      calc s * (k.val + 1) < s * (k.val + 1) + s := by omega
        _ = s * (k.val + 2) := by ring
        _ ≤ s * n := Nat.mul_le_mul_left s (by omega))
    Gate.cnot
  have hsub : s * (k.val + 1) - (s * k.val + rG) = s - rG := by
    rw [mul_add, mul_one]; omega
  omega

theorem matrix_sumCarryCnotCircuit {n s : ℕ} (m : ℕ) (hm : m ≤ n - 1) (rG : ℕ)
    (hG : rG + 1 < s) (hG0 : 0 < rG) :
    (sumCarryCnotCircuit (n := n) (s := s) m hm rG hG hG0).matrix =
      permUnitary (sumCarryCnotPerm (n := n) (s := s) m rG hG hG0) := by
  rw [sumCarryCnotCircuit, LineCircuit.matrix_mergeList]
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
    rw [← permUnitary_refl]; congr 1
    apply Equiv.ext; intro x; funext q; simp [sumCarryCnotPerm, invPerm_apply]
  | succ m ih =>
    rw [foldr_finRange_succ_matrix m (fun k hk =>
      gateSpanCircuit (W := s * n) (s * k + rG) (s * (k + 1))
        (by rw [mul_add, mul_one]; omega)
        (by
          have hk1 : k + 1 < n := by omega
          calc s * (k + 1) < s * (k + 1) + s := by omega
            _ = s * (k + 2) := by ring
            _ ≤ s * n := Nat.mul_le_mul_left s (by omega))
        Gate.cnot),
      ih (by omega), matrix_gateSpanCircuit_cnot]
    have hlt_dst : s * (m + 1) < s * n := by
      have : m + 1 < n := by omega
      calc s * (m + 1) < s * (m + 1) + s := by omega
        _ = s * (m + 2) := by ring
        _ ≤ s * n := Nat.mul_le_mul_left s (by omega)
    have hlt_src : s * m + rG < s * n := by
      have : s * m + rG < s * (m + 1) := by rw [mul_add, mul_one]; omega
      omega
    have hne : (⟨s * m + rG, hlt_src⟩ : Fin (s * n)) ≠ ⟨s * (m + 1), hlt_dst⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; rw [mul_add, mul_one] at this; omega
    have hcnot : cnotUnitary (⟨s * m + rG, hlt_src⟩ : Fin (s * n)) ⟨s * (m + 1), hlt_dst⟩ hne =
      permUnitary (invPerm
        (fun x => Function.update x ⟨s * (m + 1), hlt_dst⟩
          (x ⟨s * (m + 1), hlt_dst⟩ ^^ x ⟨s * m + rG, hlt_src⟩))
        (fun x => by
          funext q
          by_cases hq : q = ⟨s * (m + 1), hlt_dst⟩
          · subst hq; simp [Function.update, hne]
          · simp [Function.update, hq])) := by
      apply Subtype.ext; ext y x; rw [cnotUnitary_apply, permUnitary_apply]; rfl
    rw [hcnot, permUnitary_mul_permUnitary]
    congr 1; apply Equiv.ext; intro x; funext q
    simp only [Equiv.trans_apply, sumCarryCnotPerm, invPerm_apply]
    by_cases hq : q = ⟨s * (m + 1), hlt_dst⟩
    · subst hq
      have hdiv : s * (m + 1) / s = m + 1 := Nat.mul_div_right (m + 1) (by omega)
      have hmod : s * (m + 1) % s = 0 := Nat.mul_mod_right s (m + 1)
      have hsrc_mod : (s * m + rG) % s = rG := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hm1 : ¬(0 < s * (m + 1) / s ∧ s * (m + 1) / s - 1 < m ∧ s * (m + 1) % s = 0) := by
        omega
      have hm2 : 0 < s * (m + 1) / s ∧ s * (m + 1) / s - 1 < m + 1 ∧ s * (m + 1) % s = 0 := by
        omega
      have hsrc1 : ¬(0 < (s * m + rG) / s ∧ (s * m + rG) / s - 1 < m ∧ (s * m + rG) % s = 0) := by
        omega
      rw [Function.update_self, dite_eq_right hm1, dite_eq_left hm2, dite_eq_right hsrc1]
      have hfin : (⟨s * (s * (m + 1) / s - 1) + rG, by
            rw [hdiv, Nat.add_sub_cancel]; exact hlt_src⟩ : Fin (s * n)) =
          ⟨s * m + rG, hlt_src⟩ := by
        apply Fin.ext; dsimp only; rw [hdiv, Nat.add_sub_cancel]
      rw [hfin]
    · rw [Function.update_of_ne hq]
      by_cases hlt : 0 < q.val / s ∧ q.val / s - 1 < m ∧ q.val % s = 0
      · have hlt' : 0 < q.val / s ∧ q.val / s - 1 < m + 1 ∧ q.val % s = 0 :=
          ⟨hlt.1, by omega, hlt.2.2⟩
        rw [dite_eq_left hlt, dite_eq_left hlt']
      · have hlt' : ¬(0 < q.val / s ∧ q.val / s - 1 < m + 1 ∧ q.val % s = 0) := by
          rintro ⟨h1, h2, h3⟩
          by_cases he : q.val / s - 1 = m
          · have hqval : q.val = s * (m + 1) := by
              have hd := Nat.div_add_mod q.val s
              have : q.val / s = m + 1 := by omega
              rw [this, h3, add_zero] at hd; exact hd.symm
            exact hq (Fin.ext hqval)
          · exact hlt ⟨h1, by omega, h3⟩
        rw [dite_eq_right hlt, dite_eq_right hlt']

/-- Exact permutation applying `X(s * k)` whenever `k < m` and `mask k = true`. -/
@[expose] def blockNotPerm {n s : ℕ} (m : ℕ) (mask : ℕ → Bool) :
    Equiv.Perm (Fin (s * n) → Bool) :=
  invPerm
    (fun x q => if q.val / s < m ∧ q.val % s = 0 ∧ mask (q.val / s) = true then !x q else x q)
    (fun x => by
      funext q
      by_cases h : q.val / s < m ∧ q.val % s = 0 ∧ mask (q.val / s) = true
      · simp [h]
      · simp [h])

theorem blockNotPerm_apply {n s : ℕ} (m : ℕ) (mask : ℕ → Bool)
    (x : Fin (s * n) → Bool) (q : Fin (s * n)) :
    blockNotPerm (n := n) (s := s) m mask x q =
      if q.val / s < m ∧ q.val % s = 0 ∧ mask (q.val / s) = true then !x q else x q := by rfl

/-- Depth-1 layer applying `if mask k then X else I` on wires `s * k` for `k < m` (`m ≤ n`). -/
noncomputable def blockNotLayer {n s : ℕ} (hs : 1 ≤ s) (m : ℕ) (hm : m ≤ n) (mask : ℕ → Bool) :
    LineLayer (s * n) :=
  singleQubitLayer
    ((List.finRange m).map fun k => ⟨s * k.val, by
      calc s * k.val < s * k.val + s := by omega
        _ = s * (k.val + 1) := by ring
        _ ≤ s * n := Nat.mul_le_mul_left s (by omega)⟩)
    (List.Nodup.map
      (fun k₁ k₂ h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact Nat.eq_of_mul_eq_mul_left (by omega) hv))
      (List.nodup_finRange m))
    (fun q => if mask (q.val / s) then Gate.not else 1)

theorem matrix_blockNotLayer {n s : ℕ} (hs : 1 ≤ s) (m : ℕ) (hm : m ≤ n)
    (mask : ℕ → Bool) :
    (blockNotLayer (n := n) (s := s) hs m hm mask).matrix =
      permUnitary (blockNotPerm (n := n) (s := s) m mask) := by
  apply Subtype.ext; ext y x
  rw [blockNotLayer, matrix_singleQubitLayer_apply, permUnitary_apply]
  set qs : List (Fin (s * n)) :=
    (List.finRange m).map fun k => ⟨s * k.val, by
      calc s * k.val < s * k.val + s := by omega
        _ = s * (k.val + 1) := by ring
        _ ≤ s * n := Nat.mul_le_mul_left s (by omega)⟩
  have hmem_iff : ∀ q : Fin (s * n), q ∈ qs ↔ q.val / s < m ∧ q.val % s = 0 := by
    intro q; simp only [qs, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨by rw [Nat.mul_div_right _ (by omega)]; exact k.isLt, Nat.mul_mod_right s k.val⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q.val / s, h1⟩, Fin.ext ?_⟩
      have hd := Nat.div_add_mod q.val s
      rw [h2, add_zero] at hd; exact hd
  have hgate : ∀ q : Fin (s * n),
      ((if mask (q.val / s) = true then Gate.not else (1 : Gate 1)).val)
        (fun _ => y q) (fun _ => x q) =
      if y q = (if mask (q.val / s) = true then !x q else x q) then 1 else 0 := by
    intro q
    cases hm' : mask (q.val / s)
    · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_apply]
      have hiff : ((fun _ : Fin 1 => y q) = fun _ => x q) ↔ y q = x q :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      exact if_congr hiff rfl rfl
    · simp only [↓reduceIte, Gate.not_apply]
      have hiff : ((fun _ : Fin 1 => y q) = fun _ => !x q) ↔ y q = !x q :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      exact if_congr hiff rfl rfl
  have hprod_eq : ∀ l : List (Fin (s * n)),
      (l.map fun q =>
        if y q = (if mask (q.val / s) = true then !x q else x q) then (1 : ℂ) else 0).prod =
      if ∀ q ∈ l, y q = (if mask (q.val / s) = true then !x q else x q) then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
      by_cases ha : y a = (if mask (a.val / s) = true then !x a else x a)
      · simp [ha]
      · simp [ha]
  have hmap_eq : (qs.map fun q =>
        ((if mask (q.val / s) = true then Gate.not else (1 : Gate 1)).val)
          (fun _ => y q) (fun _ => x q)) =
      (qs.map fun q =>
        if y q = (if mask (q.val / s) = true then !x q else x q) then (1 : ℂ) else 0) :=
    List.map_congr_left fun q _ => hgate q
  change (if ∀ q, q ∉ qs → y q = x q then
      (qs.map fun q => ((if mask (q.val / s) = true then Gate.not else (1 : Gate 1)).val)
        (fun _ => y q) (fun _ => x q)).prod
    else 0) = _
  rw [hmap_eq, hprod_eq]
  have hiff :
      ((∀ q, q ∉ qs → y q = x q) ∧
        (∀ q ∈ qs, y q = (if mask (q.val / s) = true then !x q else x q))) ↔
      y = blockNotPerm (n := n) (s := s) m mask x := by
    constructor
    · rintro ⟨hout, hin⟩
      funext q
      simp only [blockNotPerm, invPerm_apply]
      by_cases hq : q ∈ qs
      · have h1 := hin q hq
        obtain ⟨hdiv, hmod⟩ := (hmem_iff q).mp hq
        cases hm' : mask (q.val / s)
        · simp only [hm', Bool.false_eq_true, ↓reduceIte] at h1
          rw [ite_eq_right (by simp)]; exact h1
        · simp only [hm', ↓reduceIte] at h1
          rw [ite_eq_left ⟨hdiv, hmod, rfl⟩]; exact h1
      · have h1 := hout q hq
        have hnot : ¬(q.val / s < m ∧ q.val % s = 0 ∧ mask (q.val / s) = true) :=
          fun hc => hq ((hmem_iff q).mpr ⟨hc.1, hc.2.1⟩)
        rw [ite_eq_right hnot]; exact h1
    · intro hy; subst hy
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · simp only [blockNotPerm, invPerm_apply]
        have hnot : ¬(q.val / s < m ∧ q.val % s = 0 ∧ mask (q.val / s) = true) :=
          fun hc => hq ((hmem_iff q).mpr ⟨hc.1, hc.2.1⟩)
        rw [ite_eq_right hnot]
      · obtain ⟨hdiv, hmod⟩ := (hmem_iff q).mp hq
        simp only [blockNotPerm, invPerm_apply]
        cases hm' : mask (q.val / s) <;> simp [hdiv, hmod]
  by_cases hc : y = blockNotPerm (n := n) (s := s) m mask x
  · obtain ⟨hout, hin⟩ := hiff.mpr hc
    rw [ite_eq_left hout, ite_eq_left hin, ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases hout : ∀ q, q ∉ qs → y q = x q
    · rw [ite_eq_left hout, ite_eq_right fun hin => hc (hiff.mp ⟨hout, hin⟩)]
    · rw [ite_eq_right hout]

/-! ### Lemma 2.3 (`lem_add`): `5n`-Qubit 1D Dynamic Quantum Carry-Lookahead Adder -/

/-- `5n`-qubit register layout equivalence for the 1D quantum carry-lookahead adder:
each 5-qubit block `k` holds `(b_k, c_k, Z_k, X_k, w_k)` on wires `(5k, 5k+1, 5k+2, 5k+3, 5k+4)`. -/
@[expose] def qclaLayoutEquiv (n : ℕ) :
    (Fin (5 * n) → Bool) ≃
      ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool × Bool × Bool) where
  toFun x :=
    ((fun k => x ⟨5 * k.val, by omega⟩, fun k => x ⟨5 * k.val + 1, by omega⟩),
     fun k => (x ⟨5 * k.val + 2, by omega⟩, x ⟨5 * k.val + 3, by omega⟩,
               x ⟨5 * k.val + 4, by omega⟩))
  invFun p q :=
    let k : Fin n := ⟨q.val / 5, by omega⟩
    match q.val % 5 with
    | 0 => p.1.1 k
    | 1 => p.1.2 k
    | 2 => (p.2 k).1
    | 3 => (p.2 k).2.1
    | _ => (p.2 k).2.2
  left_inv x := by
    funext q
    have hq5 : q.val % 5 < 5 := Nat.mod_lt _ (by decide)
    have hd : 5 * (q.val / 5) + q.val % 5 = q.val := Nat.div_add_mod q.val 5
    dsimp only
    rcases (show q.val % 5 = 0 ∨ q.val % 5 = 1 ∨ q.val % 5 = 2 ∨ q.val % 5 = 3 ∨
        q.val % 5 = 4 by omega) with h | h | h | h | h <;> rw [h] <;>
      exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨⟨b, c⟩, a⟩
    apply Prod.ext
    · apply Prod.ext <;> funext k
      · dsimp only
        have h1 : (5 * k.val) % 5 = 0 := Nat.mul_mod_right 5 k.val
        have h2 : (5 * k.val) / 5 = k.val := Nat.mul_div_right k.val (by decide)
        rw [h1]; exact congrArg b (Fin.ext h2)
      · dsimp only
        have h1 : (5 * k.val + 1) % 5 = 1 := by omega
        have h2 : (5 * k.val + 1) / 5 = k.val := by omega
        rw [h1]; exact congrArg c (Fin.ext h2)
    · funext k; dsimp only
      have h2m : (5 * k.val + 2) % 5 = 2 := by omega
      have h2d : (5 * k.val + 2) / 5 = k.val := by omega
      have h3m : (5 * k.val + 3) % 5 = 3 := by omega
      have h3d : (5 * k.val + 3) / 5 = k.val := by omega
      have h4m : (5 * k.val + 4) % 5 = 4 := by omega
      have h4d : (5 * k.val + 4) / 5 = k.val := by omega
      rw [h2m, h3m, h4m]
      refine Prod.ext (congrArg (fun j => (a j).1) (Fin.ext h2d))
        (Prod.ext (congrArg (fun j => (a j).2.1) (Fin.ext h3d))
          (congrArg (fun j => (a j).2.2) (Fin.ext h4d)))

/-- Ancilla qubit set `addAncSet n` (`{5k+2, 5k+3, 5k+4}`) for `qclaDynamicCircuit`. -/
def addAncSet (n : ℕ) : Finset (Fin (5 * n)) :=
  Finset.univ.filter fun q => 2 ≤ q.val % 5

theorem mem_addAncSet_iff (n : ℕ) (q : Fin (5 * n)) :
    q ∈ addAncSet n ↔ 2 ≤ q.val % 5 := by
  simp [addAncSet]

/-- Exact `5n`-qubit target unitary `ADD ⊗ I_{3n}` in the `qclaLayoutEquiv` layout. -/
noncomputable def qclaTargetUnitary (n : ℕ) : unitaryGroup (Fin (5 * n) → Bool) ℂ :=
  reindexUnitary (qclaLayoutEquiv n) (onFirst (addPair n))

theorem qclaTargetUnitary_apply (n : ℕ) (y x : Fin (5 * n) → Bool) :
    (qclaTargetUnitary n : Matrix _ _ ℂ) y x =
      if y = fun q =>
          if h : q.val % 5 = 0 then
            (bitsEquivZMod n).symm
              (bitsEquivZMod n (fun k => x ⟨5 * k.val, by omega⟩) +
               bitsEquivZMod n (fun k => x ⟨5 * k.val + 1, by omega⟩)) ⟨q.val / 5, by omega⟩
          else x q then 1 else 0 := by
  rw [qclaTargetUnitary, reindexUnitary_apply, Cslib.Quantum.coe_onFirst,
    Matrix.kroneckerMap_apply, addPair_apply, Matrix.one_apply]
  set s : Fin n → Bool :=
    (bitsEquivZMod n).symm
      (bitsEquivZMod n (fun k => x ⟨5 * k.val, by omega⟩) +
       bitsEquivZMod n (fun k => x ⟨5 * k.val + 1, by omega⟩))
  have hiff :
      (((qclaLayoutEquiv n y).1.1 = s ∧ (qclaLayoutEquiv n y).1.2 = (qclaLayoutEquiv n x).1.2) ∧
        (qclaLayoutEquiv n y).2 = (qclaLayoutEquiv n x).2) ↔
      y = fun q => if h : q.val % 5 = 0 then s ⟨q.val / 5, by omega⟩ else x q := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      funext q
      have hq5 : q.val % 5 < 5 := Nat.mod_lt _ (by decide)
      have hd : 5 * (q.val / 5) + q.val % 5 = q.val := Nat.div_add_mod q.val 5
      by_cases h0 : q.val % 5 = 0
      · rw [dite_eq_left h0]
        have hfin : (⟨5 * (q.val / 5), by omega⟩ : Fin (5 * n)) = q :=
          Fin.ext (by dsimp only; omega)
        have h1k : y ⟨5 * (q.val / 5), by omega⟩ = s ⟨q.val / 5, by omega⟩ :=
          congrFun h1 ⟨q.val / 5, by omega⟩
        rwa [hfin] at h1k
      · rw [dite_eq_right h0]
        have h3k := congrFun h3 ⟨q.val / 5, by omega⟩
        rcases (show q.val % 5 = 1 ∨ q.val % 5 = 2 ∨ q.val % 5 = 3 ∨ q.val % 5 = 4 by omega) with
          h | h | h | h
        · have hfin : (⟨5 * (q.val / 5) + 1, by omega⟩ : Fin (5 * n)) = q :=
            Fin.ext (by dsimp only; omega)
          have h2k : y ⟨5 * (q.val / 5) + 1, by omega⟩ = x ⟨5 * (q.val / 5) + 1, by omega⟩ :=
            congrFun h2 ⟨q.val / 5, by omega⟩
          rwa [hfin] at h2k
        · have hfin : (⟨5 * (q.val / 5) + 2, by omega⟩ : Fin (5 * n)) = q :=
            Fin.ext (by dsimp only; omega)
          have h3k' : y ⟨5 * (q.val / 5) + 2, by omega⟩ = x ⟨5 * (q.val / 5) + 2, by omega⟩ :=
            congrArg Prod.fst h3k
          rwa [hfin] at h3k'
        · have hfin : (⟨5 * (q.val / 5) + 3, by omega⟩ : Fin (5 * n)) = q :=
            Fin.ext (by dsimp only; omega)
          have h3k' : y ⟨5 * (q.val / 5) + 3, by omega⟩ = x ⟨5 * (q.val / 5) + 3, by omega⟩ :=
            congrArg (fun t => t.2.1) h3k
          rwa [hfin] at h3k'
        · have hfin : (⟨5 * (q.val / 5) + 4, by omega⟩ : Fin (5 * n)) = q :=
            Fin.ext (by dsimp only; omega)
          have h3k' : y ⟨5 * (q.val / 5) + 4, by omega⟩ = x ⟨5 * (q.val / 5) + 4, by omega⟩ :=
            congrArg (fun t => t.2.2) h3k
          rwa [hfin] at h3k'
    · intro hy; subst hy
      refine ⟨⟨funext fun k => ?_, funext fun k => ?_⟩, funext fun k => ?_⟩
      · change (if h : (5 * k.val) % 5 = 0 then s ⟨(5 * k.val) / 5, by omega⟩ else _) = s k
        have h0 : (5 * k.val) % 5 = 0 := Nat.mul_mod_right 5 k.val
        have hd : (5 * k.val) / 5 = k.val := Nat.mul_div_right k.val (by decide)
        rw [dite_eq_left h0]; exact congrArg s (Fin.ext hd)
      · change (if h : (5 * k.val + 1) % 5 = 0 then _ else _) = _
        exact dite_eq_right (by omega)
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change (if h : (5 * k.val + 2) % 5 = 0 then _ else _) = _; exact dite_eq_right (by omega)
        · change (if h : (5 * k.val + 3) % 5 = 0 then _ else _) = _; exact dite_eq_right (by omega)
        · change (if h : (5 * k.val + 4) % 5 = 0 then _ else _) = _; exact dite_eq_right (by omega)
  change ((if (qclaLayoutEquiv n y).1.1 = s ∧ (qclaLayoutEquiv n y).1.2 = (qclaLayoutEquiv n x).1.2
        then (1 : ℂ) else 0) *
      if (qclaLayoutEquiv n y).2 = (qclaLayoutEquiv n x).2 then 1 else 0) =
    if y = fun q => if h : q.val % 5 = 0 then s ⟨q.val / 5, by omega⟩ else x q then 1 else 0
  by_cases hc : y = fun q => if h : q.val % 5 = 0 then s ⟨q.val / 5, by omega⟩ else x q
  · obtain ⟨h1, h2⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases h1 : (qclaLayoutEquiv n y).1.1 = s ∧
        (qclaLayoutEquiv n y).1.2 = (qclaLayoutEquiv n x).1.2
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem qclaTargetUnitary_preservesAncZero (n : ℕ) :
    DynamicLineCircuit.PreservesAncZero (addAncSet n) (qclaTargetUnitary n) := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [qclaTargetUnitary_apply, ite_eq_right]
  intro hy
  have hmod : 2 ≤ a.val % 5 := (mem_addAncSet_iff n a).mp ha
  have hya' : y a = x a := by
    have := congrFun hy a; rw [dite_eq_right (by omega)] at this; exact this
  rw [hya', hx a ha] at hya
  exact Bool.false_ne_true hya

/-- Logarithmic-depth 1D dynamic quantum carry-lookahead adder (`Draper06qcla` compiled to a 1D
nearest-neighbor dynamic circuit on `5n` qubits). -/
noncomputable def qclaDynamicCircuit (n : ℕ) : DynamicLineCircuit (5 * n) :=
  let m := n - 1
  let hm : m ≤ n := Nat.sub_le n 1
  let cToff := DynamicLineCircuit.ofLineCircuit (blockToffoliCircuit n m hm)
  let cCnotAll := DynamicLineCircuit.ofLineCircuit (blockCnotCtoBCircuit n n le_rfl)
  let cCnotM := DynamicLineCircuit.ofLineCircuit (blockCnotCtoBCircuit n m hm)
  let cTree := carryTreeCoreDynamic (n := n) (s := 5) (by decide) m hm 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cTreeInv := carryTreeCoreInvDynamic (n := n) (s := 5) (by decide) m hm 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cSum := DynamicLineCircuit.ofLineCircuit
    (sumCarryCnotCircuit (n := n) (s := 5) m le_rfl 2 (by decide) (by decide))
  let cNot := DynamicLineCircuit.ofLineCircuit
    [blockNotLayer (n := n) (s := 5) (by decide) m hm (fun _ => true)]
  DynamicLineCircuit.seqList
    [cToff, cCnotAll, cTree, cSum, cNot, cCnotM, cTreeInv, cCnotM, cToff, cNot]

theorem qclaDynamicCircuit_depth_le (n : ℕ) :
    (qclaDynamicCircuit n).depth ≤ 3736 * Nat.log 2 n + 31 := by
  unfold qclaDynamicCircuit
  dsimp only
  simp only [DynamicLineCircuit.seqList_cons, DynamicLineCircuit.seqList_nil,
    DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_ofLineCircuit,
    LineCircuit.depth_cons, LineCircuit.depth_nil]
  have hToff := depth_blockToffoliCircuit_le n (n - 1) (Nat.sub_le n 1)
  have hCnotAll := depth_blockCnotCtoBCircuit_le n n le_rfl
  have hCnotM := depth_blockCnotCtoBCircuit_le n (n - 1) (Nat.sub_le n 1)
  have hSum := depth_sumCarryCnotCircuit_le (n := n) (s := 5) (n - 1) le_rfl 2
    (by decide) (by decide)
  have hTree := carryTreeCoreDynamic_depth_le (n := n) (s := 5) (by decide) (n - 1)
    (Nat.sub_le n 1) 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTreeInv := carryTreeCoreInvDynamic_depth_le (n := n) (s := 5) (by decide) (n - 1)
    (Nat.sub_le n 1) 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.sub_le n 1)
  omega

theorem qclaDynamicCircuit_implementsUnitary (n : ℕ) :
    (qclaDynamicCircuit n).ImplementsUnitary (addAncSet n) (qclaTargetUnitary n) := by
  set m := n - 1
  have hm : m ≤ n := Nat.sub_le n 1
  let σ1 := blockToffoliPerm n m
  let σ2 := blockCnotCtoBPerm n n
  let σ6 := blockCnotCtoBPerm n m
  let σT := layersPerm (carryTreeLayers (n := n) (s := 5) m hm 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let σ4 := sumCarryCnotPerm (n := n) (s := 5) m 2 (by decide) (by decide)
  let σ5 := blockNotPerm (n := n) (s := 5) m (fun _ => true)
  let bus := busAncSet 5 n (by decide)
  have hbus_sub : bus ⊆ addAncSet n := by
    intro q hq
    rw [mem_busAncSet_iff] at hq
    obtain ⟨k, rfl⟩ := hq
    rw [mem_addAncSet_iff]; dsimp only; omega
  have hpres_of_mod : ∀ (σ : Equiv.Perm (Fin (5 * n) → Bool)),
      (∀ x q, q.val % 5 = 4 → σ x q = x q) →
      DynamicLineCircuit.PreservesAncZero bus (permUnitary σ) := by
    intro σ hfix
    refine preservesAncZero_permUnitary bus σ fun x hx a ha => ?_
    have h4 : a.val % 5 = 4 := by
      rw [mem_busAncSet_iff] at ha; obtain ⟨k, rfl⟩ := ha; dsimp only; omega
    rw [hfix x a h4, hx a ha]
  have hseq := DynamicLineCircuit.implementsUnitary_seqList bus
    [ (DynamicLineCircuit.ofLineCircuit (blockToffoliCircuit n m hm), permUnitary σ1),
      (DynamicLineCircuit.ofLineCircuit (blockCnotCtoBCircuit n n le_rfl), permUnitary σ2),
      (carryTreeCoreDynamic (n := n) (s := 5) (by decide) m hm 2 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), permUnitary σT),
      (DynamicLineCircuit.ofLineCircuit
        (sumCarryCnotCircuit (n := n) (s := 5) m le_rfl 2 (by decide) (by decide)), permUnitary σ4),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 5) (by decide) m hm (fun _ => true)], permUnitary σ5),
      (DynamicLineCircuit.ofLineCircuit (blockCnotCtoBCircuit n m hm), permUnitary σ6),
      (carryTreeCoreInvDynamic (n := n) (s := 5) (by decide) m hm 2 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        permUnitary σT.symm),
      (DynamicLineCircuit.ofLineCircuit (blockCnotCtoBCircuit n m hm), permUnitary σ6),
      (DynamicLineCircuit.ofLineCircuit (blockToffoliCircuit n m hm), permUnitary σ1),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 5) (by decide) m hm (fun _ => true)], permUnitary σ5) ]
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← matrix_blockToffoliCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · rw [← matrix_blockCnotCtoBCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · exact carryTreeCoreDynamic_implementsUnitary (by decide) m hm 2 0 3 _ _ _ _ _ _
      · rw [← matrix_sumCarryCnotCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · rw [← matrix_blockNotLayer, ← one_mul (blockNotLayer _ _ _ _).matrix,
          ← LineCircuit.matrix_nil, ← LineCircuit.matrix_cons]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · rw [← matrix_blockCnotCtoBCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · exact carryTreeCoreInvDynamic_implementsUnitary (by decide) m hm 2 0 3 _ _ _ _ _ _
      · rw [← matrix_blockCnotCtoBCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · rw [← matrix_blockToffoliCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · rw [← matrix_blockNotLayer, ← one_mul (blockNotLayer _ _ _ _).matrix,
          ← LineCircuit.matrix_nil, ← LineCircuit.matrix_cons]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _)
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpres_of_mod σ1 fun x q hq => by
          simp only [σ1, blockToffoliPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hpres_of_mod σ2 fun x q hq => by
          simp only [σ2, blockCnotCtoBPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact preservesAncZero_permUnitary bus σT fun x hx a ha => by
          rw [layersPerm_preserves_busAnc (by decide) _ x a ha, hx a ha]
      · exact hpres_of_mod σ4 fun x q hq => by
          simp only [σ4, sumCarryCnotPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hpres_of_mod σ5 fun x q hq => by
          simp only [σ5, blockNotPerm, invPerm_apply]; exact ite_eq_right (by omega)
      · exact hpres_of_mod σ6 fun x q hq => by
          simp only [σ6, blockCnotCtoBPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact preservesAncZero_permUnitary bus σT.symm fun x hx a ha => by
          rw [← layersPerm_reverse, layersPerm_preserves_busAnc (by decide) _ x a ha, hx a ha]
      · exact hpres_of_mod σ6 fun x q hq => by
          simp only [σ6, blockCnotCtoBPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hpres_of_mod σ1 fun x q hq => by
          simp only [σ1, blockToffoliPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hpres_of_mod σ5 fun x q hq => by
          simp only [σ5, blockNotPerm, invPerm_apply]; exact ite_eq_right (by omega))
  have hseq_anc := hseq.mono_anc hbus_sub
  refine hseq_anc.congr_on_ancZero fun y x hx => ?_
  simp only [List.foldr_cons, List.foldr_nil, one_mul, permUnitary_mul_permUnitary,
    permUnitary_apply, qclaTargetUnitary_apply]
  have htotal :
      σ5 (σ1 (σ6 (σT.symm (σ6 (σ5 (σ4 (σT (σ2 (σ1 x))))))))) =
        fun q =>
          if h : q.val % 5 = 0 then
            (bitsEquivZMod n).symm
              (bitsEquivZMod n (fun k => x ⟨5 * k.val, by omega⟩) +
               bitsEquivZMod n (fun k => x ⟨5 * k.val + 1, by omega⟩)) ⟨q.val / 5, by omega⟩
          else x q := by
    let b : Fin n → Bool := fun k => x ⟨5 * k.val, by omega⟩
    let c : Fin n → Bool := fun k => x ⟨5 * k.val + 1, by omega⟩
    let bExt := extBits b
    let cExt := extBits c
    let s : Fin n → Bool := fun k => b k ^^ c k ^^ rippleCarry bExt cExt k.val
    have hs_eq : s = (bitsEquivZMod n).symm (bitsEquivZMod n b + bitsEquivZMod n c) :=
      (Equiv.eq_symm_apply (bitsEquivZMod n)).mpr (bitsEquivZMod_add_eq b c)
    have hx_anc : ∀ q : Fin (5 * n), 2 ≤ q.val % 5 → x q = false :=
      fun q hq => hx q ((mem_addAncSet_iff n q).mpr hq)
    set x1 := σ1 x
    set x2 := σ2 x1
    have hx2_spec : ∀ q : Fin (5 * n),
        x2 q =
          if h0 : q.val % 5 = 0 then b ⟨q.val / 5, by omega⟩ ^^ c ⟨q.val / 5, by omega⟩
          else if h1 : q.val % 5 = 1 then c ⟨q.val / 5, by omega⟩
          else if h2 : q.val / 5 < m ∧ q.val % 5 = 2 then
            b ⟨q.val / 5, by omega⟩ && c ⟨q.val / 5, by omega⟩
          else false := by
      intro q
      have hq5 : q.val % 5 < 5 := Nat.mod_lt _ (by decide)
      have hd : 5 * (q.val / 5) + q.val % 5 = q.val := Nat.div_add_mod q.val 5
      simp only [x2, x1, σ2, σ1, blockCnotCtoBPerm, blockToffoliPerm, invPerm_apply]
      by_cases h0 : q.val % 5 = 0
      · have hq0 : (⟨5 * (q.val / 5), by omega⟩ : Fin (5 * n)) = q := Fin.ext (by dsimp only; omega)
        have hlt : q.val / 5 < n ∧ q.val % 5 = 0 := ⟨by omega, h0⟩
        rw [dite_eq_left hlt, dite_eq_left h0, dite_eq_right (by omega), dite_eq_right (by omega)]
        simp only [b, c, hq0]
      · rw [dite_eq_right h0, dite_eq_right (by omega)]
        by_cases h1 : q.val % 5 = 1
        · have hq1 : (⟨5 * (q.val / 5) + 1, by omega⟩ : Fin (5 * n)) = q :=
            Fin.ext (by dsimp only; omega)
          rw [dite_eq_left h1, dite_eq_right (by omega)]
          simp only [c, hq1]
        · rw [dite_eq_right h1]
          by_cases h2 : q.val / 5 < m ∧ q.val % 5 = 2
          · rw [dite_eq_left h2, dite_eq_left h2, hx_anc q (by omega), Bool.false_xor]
          · rw [dite_eq_right h2, dite_eq_right h2, hx_anc q (by omega)]
    have hx3_eq : σT x2 =
        fun q => if h : q.val / 5 < m ∧ q.val % 5 = 2 then
          rippleCarry bExt cExt (q.val / 5 + 1) else x2 q := by
      have hspec := carryTreeLayers_perm_spec (n := n) (s := 5) m hm 2 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => bExt i && cExt i) (fun i => bExt i ^^ cExt i)
        (fun i => by cases bExt i <;> cases cExt i <;> decide)
        x2
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val, bExt, cExt, extBits_apply]
          have hdiv : (5 * k + 2) / 5 = k := by omega
          have hmod : (5 * k + 2) % 5 = 2 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val, bExt, cExt, extBits_apply]
          have hdiv : (5 * k) / 5 = k := by omega
          have hmod : (5 * k) % 5 = 0 := by omega
          simp [hdiv, hmod, lt_of_lt_of_le hk hm])
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val]
          have hmod : (5 * k + 3) % 5 = 3 := by omega
          simp [hmod])
      funext q
      change layersPerm _ x2 q = _
      rw [hspec]; dsimp only
      split_ifs with h
      · exact intGen_zero_eq_rippleCarry bExt cExt (q.val / 5 + 1)
      · rfl
    set x3 := σT x2
    set x4 := σ4 x3
    set x5 := σ5 x4
    set x6 := σ6 x5
    have hx4_spec : ∀ q : Fin (5 * n),
        x4 q =
          if h0 : q.val % 5 = 0 then s ⟨q.val / 5, by omega⟩
          else if h1 : q.val % 5 = 1 then c ⟨q.val / 5, by omega⟩
          else if h2 : q.val / 5 < m ∧ q.val % 5 = 2 then rippleCarry bExt cExt (q.val / 5 + 1)
          else false := by
      intro q
      simp only [x4, σ4, sumCarryCnotPerm, invPerm_apply]
      by_cases h0 : q.val % 5 = 0
      · rw [dite_eq_left h0]
        by_cases hpos : 0 < q.val / 5
        · have hcond : 0 < q.val / 5 ∧ q.val / 5 - 1 < m ∧ q.val % 5 = 0 := ⟨hpos, by omega, h0⟩
          rw [dite_eq_left hcond]
          rw [hx3_eq]; dsimp only
          have hsrc : (5 * (q.val / 5 - 1) + 2) / 5 < m ∧ (5 * (q.val / 5 - 1) + 2) % 5 = 2 := by
            omega
          have hdiv : (5 * (q.val / 5 - 1) + 2) / 5 + 1 = q.val / 5 := by omega
          rw [dite_eq_right (by omega), dite_eq_left hsrc, hdiv, hx2_spec]
          simp only [h0, ↓reduceDIte, s]
        · have hqz : q.val / 5 = 0 := by omega
          rw [dite_eq_right (by omega)]
          rw [hx3_eq]; dsimp only
          rw [dite_eq_right (by omega), hx2_spec]
          simp only [h0, ↓reduceDIte, s, hqz, rippleCarry_zero, Bool.xor_false]
      · rw [dite_eq_right (by omega)]
        rw [hx3_eq]; dsimp only
        by_cases h1 : q.val % 5 = 1
        · rw [dite_eq_right (by omega), hx2_spec]; simp [h1]
        · by_cases h2 : q.val / 5 < m ∧ q.val % 5 = 2
          · rw [dite_eq_left h2]; simp [h2]
          · rw [dite_eq_right h2, hx2_spec]; simp [h0, h1, h2]
    let xPre7 : Fin (5 * n) → Bool := fun q =>
      if h0 : q.val % 5 = 0 then
        if q.val / 5 < m then !s ⟨q.val / 5, by omega⟩ ^^ c ⟨q.val / 5, by omega⟩
        else s ⟨q.val / 5, by omega⟩
      else if h1 : q.val % 5 = 1 then c ⟨q.val / 5, by omega⟩
      else if h2 : q.val / 5 < m ∧ q.val % 5 = 2 then
        !s ⟨q.val / 5, by omega⟩ && c ⟨q.val / 5, by omega⟩
      else false
    have hx6_eq : x6 = σT xPre7 := by
      have hspec := carryTreeLayers_perm_spec (n := n) (s := 5) m hm 2 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => !(bExt i ^^ cExt i ^^ rippleCarry bExt cExt i) && cExt i)
        (fun i => !(bExt i ^^ cExt i ^^ rippleCarry bExt cExt i) ^^ cExt i)
        (fun i => by
          cases bExt i <;> cases cExt i <;> cases rippleCarry bExt cExt i <;> decide)
        xPre7
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val, s, bExt, cExt, extBits_apply]
          have hdiv : (5 * k + 2) / 5 = k := by omega
          have hmod : (5 * k + 2) % 5 = 2 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val, s, bExt, cExt, extBits_apply]
          have hdiv : (5 * k) / 5 = k := by omega
          have hmod : (5 * k) % 5 = 0 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val]
          have hmod : (5 * k + 3) % 5 = 3 := by omega
          simp [hmod])
      funext q
      change x6 q = layersPerm _ xPre7 q
      rw [hspec]; dsimp only
      simp only [x6, x5, σ6, σ5, blockCnotCtoBPerm, blockNotPerm, invPerm_apply, and_true]
      by_cases h0 : q.val % 5 = 0
      · rw [dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 2) by omega)]
        dsimp only [xPre7]; rw [dite_eq_left h0]
        by_cases hlt : q.val / 5 < m
        · have h1m : ¬((5 * (q.val / 5) + 1) / 5 < m ∧ (5 * (q.val / 5) + 1) % 5 = 0) := by omega
          have h1d : (5 * (q.val / 5) + 1) / 5 = q.val / 5 := by omega
          have h1r : (5 * (q.val / 5) + 1) % 5 = 1 := by omega
          rw [dite_eq_left (show q.val / 5 < m ∧ q.val % 5 = 0 from ⟨hlt, h0⟩),
            ite_eq_left (show q.val / 5 < m ∧ q.val % 5 = 0 from ⟨hlt, h0⟩),
            ite_eq_right h1m, ite_eq_left hlt, hx4_spec, hx4_spec]
          simp [h0, h1r, h1d]
        · rw [dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) from fun h => hlt h.1),
            ite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) from fun h => hlt h.1),
            ite_eq_right hlt, hx4_spec, dite_eq_left h0]
      · by_cases h1 : q.val % 5 = 1
        · rw [dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
            dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 2) by omega),
            ite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
            hx4_spec]
          simp [xPre7, h1]
        · by_cases h2 : q.val / 5 < m ∧ q.val % 5 = 2
          · rw [dite_eq_left h2,
              dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
              ite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
              hx4_spec, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
            rw [intGen_zero_eq_rippleCarry, rippleCarry_not_sum_eq]
          · rw [dite_eq_right h2,
              dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
              ite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) by omega),
              hx4_spec]
            simp [xPre7, h0, h1, h2]
    have hx7 : σT.symm x6 = xPre7 := by rw [hx6_eq, Equiv.symm_apply_apply]
    change σ5 (σ1 (σ6 (σT.symm x6))) =
      fun q => if h : q.val % 5 = 0 then
        (bitsEquivZMod n).symm (bitsEquivZMod n b + bitsEquivZMod n c) ⟨q.val / 5, by omega⟩
      else x q
    rw [hx7, ← hs_eq]
    funext q
    simp only [σ5, σ1, σ6, blockNotPerm, blockToffoliPerm, blockCnotCtoBPerm, invPerm_apply,
      and_true]
    have hq5 : q.val % 5 < 5 := Nat.mod_lt _ (by decide)
    have hd : 5 * (q.val / 5) + q.val % 5 = q.val := Nat.div_add_mod q.val 5
    by_cases h0 : q.val % 5 = 0
    · rw [dite_eq_left h0]
      by_cases hlt : q.val / 5 < m
      · have h1r : (5 * (q.val / 5) + 1) % 5 = 1 := by omega
        have h1d : (5 * (q.val / 5) + 1) / 5 = q.val / 5 := by omega
        rw [ite_eq_left (show q.val / 5 < m ∧ q.val % 5 = 0 from ⟨hlt, h0⟩),
          dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 2) by omega),
          dite_eq_left (show q.val / 5 < m ∧ q.val % 5 = 0 from ⟨hlt, h0⟩)]
        dsimp only [xPre7]
        simp [h0, hlt, h1r, h1d]
      · rw [ite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) from fun h => hlt h.1),
          dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 2) by omega),
          dite_eq_right (show ¬(q.val / 5 < m ∧ q.val % 5 = 0) from fun h => hlt h.1)]
        simp [xPre7, h0, hlt]
    · rw [dite_eq_right h0, ite_eq_right (by omega)]
      by_cases h1 : q.val % 5 = 1
      · have hq1 : (⟨5 * (q.val / 5) + 1, by omega⟩ : Fin (5 * n)) = q :=
          Fin.ext (by dsimp only; omega)
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp [xPre7, h1, c, hq1]
      · by_cases h2 : q.val / 5 < m ∧ q.val % 5 = 2
        · rw [dite_eq_left h2, dite_eq_right (by omega)]
          have h0m : (5 * (q.val / 5)) / 5 < m ∧ (5 * (q.val / 5)) % 5 = 0 := by omega
          have h0d : (5 * (q.val / 5)) / 5 = q.val / 5 := by omega
          have h0r : (5 * (q.val / 5)) % 5 = 0 := by omega
          have h1m : ¬((5 * (q.val / 5) + 1) / 5 < m ∧ (5 * (q.val / 5) + 1) % 5 = 0) := by omega
          have h1d : (5 * (q.val / 5) + 1) / 5 = q.val / 5 := by omega
          have h1r : (5 * (q.val / 5) + 1) % 5 = 1 := by omega
          rw [dite_eq_left h0m, dite_eq_right h1m, hx_anc q (by omega)]
          dsimp only [xPre7]
          simp only [h0r, h0d, h1r, h1d, h2.1, h2.2, show (1 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, and_self,
            ↓reduceDIte, ↓reduceIte]
          cases s ⟨q.val / 5, by omega⟩ <;> cases c ⟨q.val / 5, by omega⟩ <;> decide
        · rw [dite_eq_right h2, dite_eq_right (by omega)]
          simp [xPre7, h0, h1, h2, hx_anc q (by omega)]
  change (if y = σ5 (σ1 (σ6 (σT.symm (σ6 (σ5 (σ4 (σT (σ2 (σ1 x))))))))) then 1 else 0) = _
  rw [htotal]

/-- **Lemma 2.3 (`lem_add`, `arXiv:2504.20832`, L532–534)**: the modular quantum adder `ADD`
(`eq_ADD_def`) can be implemented on a 1D line of `5n` qubits with nearest-neighbor connectivity
and mid-circuit measurements in depth `O(log n)`. -/
theorem lemma_add :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ C : DynamicLineCircuit (5 * n),
          C.ImplementsUnitary (addAncSet n) (qclaTargetUnitary n) ∧
          (C.depth : ℝ) ≤ C₁ * Real.log (n : ℝ) + C₂ := by
  refine ⟨3736 / Real.log 2, 31, div_pos (by norm_num) (Real.log_pos (by norm_num)),
    by norm_num, fun n hn => ⟨qclaDynamicCircuit n, qclaDynamicCircuit_implementsUnitary n, ?_⟩⟩
  have hd : ((qclaDynamicCircuit n).depth : ℝ) ≤ 3736 * (Nat.log 2 n : ℝ) + 31 := by
    exact_mod_cast qclaDynamicCircuit_depth_le n
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat_log : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  calc ((qclaDynamicCircuit n).depth : ℝ)
      ≤ 3736 * (Nat.log 2 n : ℝ) + 31 := hd
    _ ≤ 3736 * (Real.log (n : ℝ) / Real.log 2) + 31 := by linarith
    _ = (3736 / Real.log 2) * Real.log (n : ℝ) + 31 := by ring

end Papers.arxiv_2504_20832
