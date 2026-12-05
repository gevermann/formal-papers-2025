module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.QAPTheorem

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Theorem 4.1 Bound (`δ > M`) and Joint Non-Vacuity Witnesses

This module proves:
1. **Public disproof (`thm_qap_reduction_literal_bound_disproof`)**: on a concrete `5 × 5`
   symmetric, nonnegative, zero-diagonal QAP instance `qapCounterexampleInstance` (`m = 4`),
   `qapWireWeightBound _ qapCounterexampleInstance = 80`, yet at `δ = 81 > 80`, an explicit
   single-defect broken independent set `S'` (with one defect at the `(1,1)`-restriction crossing
   tile `(13, 20)`) strictly outweighs every valid independent set and every independent set
   decoding to a valid reduced QAP matrix. Consequently, at `δ = 81`, no MWIS of
   `(qapCompiled _ qapCounterexampleInstance).graph` corresponds to a valid circuit assignment or
   to a valid/optimal QAP permutation, refuting the literal bound `δ > M` at `main.tex:752-755`.
2. **Joint non-vacuity witnesses**: concrete non-degenerate witnesses on `2 × 2` (`m = 1`),
   `3 × 3` (`m = 2`, symmetric nonnegative zero-diagonal), and the `5 × 5` instance
   `qapCounterexampleInstance` at `δ = 161 > 160 = 2 * M`, verifying all hypotheses and
   conclusions of the repaired Theorem 4.1 (`qap_reduction_perm_correspondence`) jointly.

## Main definitions

- `qapCounterexampleInstance`: symmetric, nonnegative, zero-diagonal `5 × 5` QAP instance with
  `M = 80`.
- `witness2x2Instance`, `witness3x3Instance`: concrete `2 × 2` and `3 × 3` non-vacuity QAP
  instances.

## Main results

- `qapCounterexampleInstance_props`: symmetry, nonnegativity, and zero-diagonal verification.
- `qapWireWeightBound_counterexample`: `qapWireWeightBound _ qapCounterexampleInstance = 80`.
- `reducedQAPWeight_counterexample_le`: `reducedQAPWeight qapCounterexampleInstance (restrictPerm π)
  ≤ -192` for every `π : Equiv.Perm (Fin 5)`.
- `thm_qap_reduction_literal_bound_disproof`: public disproof of Theorem 4.1 under `δ > M`.
- `qap_reduction_witness_2x2`, `qap_reduction_witness_3x3`, `qap_counterexample_repaired_witness`:
  unconditional joint non-vacuity witnesses for repaired Theorem 4.1.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Concrete `5 × 5` Counterexample Instance (`M = 80`, `δ = 81`) -/

/-- Integer flow matrix for `qapCounterexampleInstance`. -/
@[expose]
def qapCounterexampleFlowZ : Fin 5 → Fin 5 → ℤ
  | 0, 1 | 1, 0 => 8 | 0, 2 | 2, 0 => 5 | 0, 3 | 3, 0 => 7 | 0, 4 | 4, 0 => 3
  | 1, 2 | 2, 1 => 4 | 1, 3 | 3, 1 => 6 | 1, 4 | 4, 1 => 4
  | 2, 3 | 3, 2 => 7 | 2, 4 | 4, 2 => 5
  | 3, 4 | 4, 3 => 3
  | _, _ => 0

/-- Integer distance matrix for `qapCounterexampleInstance`. -/
@[expose]
def qapCounterexampleDistZ : Fin 5 → Fin 5 → ℤ
  | 0, 1 | 1, 0 => 9 | 0, 2 | 2, 0 => 9 | 0, 3 | 3, 0 => 9 | 0, 4 | 4, 0 => 4
  | 1, 2 | 2, 1 => 9 | 1, 3 | 3, 1 => 9 | 1, 4 | 4, 1 => 4
  | 2, 3 | 3, 2 => 10 | 2, 4 | 4, 2 => 5
  | 3, 4 | 4, 3 => 5
  | _, _ => 0

/-- Concrete `5 × 5` symmetric, nonnegative, zero-diagonal QAP instance (`m = 4`) refuting
Theorem 4.1's literal threshold `δ > M` (`main.tex:754`) at `δ = 81 > 80 = M`. -/
@[expose]
def qapCounterexampleInstance : QAPInstance 5 where
  flow x y := (qapCounterexampleFlowZ x y : ℝ)
  dist i j := (qapCounterexampleDistZ i j : ℝ)

theorem qapCounterexampleInstance_props :
    (∀ x y : Fin 5, qapCounterexampleInstance.flow x y = qapCounterexampleInstance.flow y x) ∧
    (∀ i j : Fin 5, qapCounterexampleInstance.dist i j = qapCounterexampleInstance.dist j i) ∧
    (∀ x y : Fin 5, 0 ≤ qapCounterexampleInstance.flow x y) ∧
    (∀ i j : Fin 5, 0 ≤ qapCounterexampleInstance.dist i j) ∧
    (∀ x : Fin 5, qapCounterexampleInstance.flow x x = 0) ∧
    (∀ i : Fin 5, qapCounterexampleInstance.dist i i = 0) := by
  have h1 : ∀ x y : Fin 5, qapCounterexampleFlowZ x y = qapCounterexampleFlowZ y x := by decide
  have h2 : ∀ i j : Fin 5, qapCounterexampleDistZ i j = qapCounterexampleDistZ j i := by decide
  have h3 : ∀ x y : Fin 5, 0 ≤ qapCounterexampleFlowZ x y := by decide
  have h4 : ∀ i j : Fin 5, 0 ≤ qapCounterexampleDistZ i j := by decide
  have h5 : ∀ x : Fin 5, qapCounterexampleFlowZ x x = 0 := by decide
  have h6 : ∀ i : Fin 5, qapCounterexampleDistZ i i = 0 := by decide
  refine ⟨fun x y ↦ by dsimp [qapCounterexampleInstance]; rw [h1 x y],
    fun i j ↦ by dsimp [qapCounterexampleInstance]; rw [h2 i j],
    fun x y ↦ by dsimp [qapCounterexampleInstance]; exact_mod_cast h3 x y,
    fun i j ↦ by dsimp [qapCounterexampleInstance]; exact_mod_cast h4 i j,
    fun x ↦ by dsimp [qapCounterexampleInstance]; exact_mod_cast h5 x,
    fun i ↦ by dsimp [qapCounterexampleInstance]; exact_mod_cast h6 i⟩

private def ceRfZ (x y : Fin 5) : ℤ :=
  qapCounterexampleFlowZ x y - qapCounterexampleFlowZ x (Fin.last 4) -
    qapCounterexampleFlowZ (Fin.last 4) y + qapCounterexampleFlowZ (Fin.last 4) (Fin.last 4)

private def ceRdZ (i j : Fin 5) : ℤ :=
  qapCounterexampleDistZ i j - qapCounterexampleDistZ i (Fin.last 4) -
    qapCounterexampleDistZ (Fin.last 4) j + qapCounterexampleDistZ (Fin.last 4) (Fin.last 4)

private def ceW1Z (x i : Fin 4) : ℤ :=
  -ceRfZ x.castSucc x.castSucc * ceRdZ i.castSucc i.castSucc +
  ∑ k : Fin 5,
    (ceRfZ x.castSucc k * ceRdZ i.castSucc k -
      (qapCounterexampleFlowZ x.castSucc k - qapCounterexampleFlowZ (Fin.last 4) k) *
        (qapCounterexampleDistZ i.castSucc k - qapCounterexampleDistZ (Fin.last 4) k) +
     ceRfZ k x.castSucc * ceRdZ k i.castSucc -
      (qapCounterexampleFlowZ k x.castSucc - qapCounterexampleFlowZ k (Fin.last 4)) *
        (qapCounterexampleDistZ k i.castSucc - qapCounterexampleDistZ k (Fin.last 4)))

private def ceW1Tab : Fin 4 → Fin 4 → ℤ
  | 0, 0 | 0, 1 => -70 | 0, 2 | 0, 3 => -80
  | 1, 0 | 1, 1 => -64 | 1, 2 | 1, 3 => -70
  | 2, 0 | 2, 1 => -58 | 2, 2 | 2, 3 => -60
  | 3, 0 | 3, 1 => -70 | 3, 2 | 3, 3 => -80

private theorem ceW1Z_eq_tab : ∀ x i : Fin 4, ceW1Z x i = ceW1Tab x i := by decide

private def ceW2Z (x i y j : Fin 4) : ℤ :=
  -(ceRfZ x.castSucc y.castSucc * ceRdZ i.castSucc j.castSucc +
    ceRfZ y.castSucc x.castSucc * ceRdZ j.castSucc i.castSucc)

private theorem ceRf_eq (x y : Fin 5) :
    reducedFlow qapCounterexampleInstance x y = (ceRfZ x y : ℝ) := by
  rw [reducedFlow_eq_sub]; unfold ceRfZ qapCounterexampleInstance; push_cast; rfl

private theorem ceRd_eq (i j : Fin 5) :
    reducedDist qapCounterexampleInstance i j = (ceRdZ i j : ℝ) := by
  rw [reducedDist_eq_sub]; unfold ceRdZ qapCounterexampleInstance; push_cast; rfl

private theorem ceW1_eq (x i : Fin 4) :
    reducedLinearWeight qapCounterexampleInstance x i = (ceW1Tab x i : ℝ) := by
  rw [← ceW1Z_eq_tab x i, reducedLinearWeight_eq_sum]
  unfold ceW1Z
  simp only [ceRf_eq, ceRd_eq]
  dsimp only [qapCounterexampleInstance]
  push_cast; rfl

private theorem ceW2_eq (x i y j : Fin 4) :
    reducedQuadWeight qapCounterexampleInstance x i y j = (ceW2Z x i y j : ℝ) := by
  rw [reducedQuadWeight_eq_neg]
  unfold ceW2Z
  simp only [ceRf_eq, ceRd_eq]
  push_cast; rfl

private def ceWireWeightZ (x i : Fin 4) : ℤ :=
  |ceW1Tab x i| +
    ∑ y ∈ Finset.univ.filter (fun y : Fin 4 ↦ y ≠ x),
      ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j ≠ i),
        |ceW2Z x i y j|

private theorem ceWireWeight_eq (x i : Fin 4) :
    qapWireWeight qapCounterexampleInstance x i = (ceWireWeightZ x i : ℝ) := by
  rw [qapWireWeight_eq_abs_add_sum]
  unfold ceWireWeightZ
  simp only [ceW1_eq, ceW2_eq]
  push_cast; rfl

theorem qapWireWeightBound_counterexample :
    qapWireWeightBound (by decide : 1 ≤ 4) qapCounterexampleInstance = 80 := by
  have hleZ : ∀ x i : Fin 4, ceWireWeightZ x i ≤ 80 := by decide
  have heq0 : ceWireWeightZ 0 0 = 80 := by decide
  apply le_antisymm
  · rw [qapWireWeightBound_eq_sup']
    refine Finset.sup'_le _ _ fun xi _ ↦ ?_
    change qapWireWeight qapCounterexampleInstance xi.1 xi.2 ≤ 80
    rw [ceWireWeight_eq]
    exact_mod_cast hleZ xi.1 xi.2
  · have h := qapWireWeight_le_bound (by decide : 1 ≤ 4) qapCounterexampleInstance 0 0
    rw [ceWireWeight_eq, heq0] at h
    simpa using h

private def ceW1At (x : Fin 4) (v : Fin 5) : ℤ :=
  if h : v.1 < 4 then ceW1Tab x ⟨v.1, h⟩ else 0

private def ceW2At (x y : Fin 4) (vx vy : Fin 5) : ℤ :=
  if hx : vx.1 < 4 then
    if hy : vy.1 < 4 then
      if vx ≠ vy then ceW2Z x ⟨vx.1, hx⟩ y ⟨vy.1, hy⟩ else 0
    else 0
  else 0

private def ceQuadWeightZ (a b c d : Fin 5) : ℤ :=
  ceW1At 0 a + ceW1At 1 b + ceW1At 2 c + ceW1At 3 d +
  ceW2At 0 1 a b + ceW2At 0 2 a c + ceW2At 0 3 a d +
  ceW2At 1 2 b c + ceW2At 1 3 b d + ceW2At 2 3 c d

private theorem ceQuadWeightZ_le_bool :
    (List.range 5).all (fun a ↦ (List.range 5).all (fun b ↦
      (List.range 5).all (fun c ↦ (List.range 5).all (fun d ↦
        if h : a < 5 ∧ b < 5 ∧ c < 5 ∧ d < 5 then
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
            decide (ceQuadWeightZ ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2⟩ ≤ -192)
          else true
        else true)))) = true := by decide

private theorem ceQuadWeightZ_le :
    ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ceQuadWeightZ a b c d ≤ -192 := by
  intro a b c d hab hac had hbc hbd hcd
  have h1 := List.all_eq_true.mp ceQuadWeightZ_le_bool a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
  have h3 := List.all_eq_true.mp h2 c.1 (List.mem_range.mpr c.2)
  have h4 := List.all_eq_true.mp h3 d.1 (List.mem_range.mpr d.2)
  have hlt : a.1 < 5 ∧ b.1 < 5 ∧ c.1 < 5 ∧ d.1 < 5 := ⟨a.2, b.2, c.2, d.2⟩
  have hne : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ c.1 ≠ d.1 :=
    ⟨Fin.val_ne_of_ne hab, Fin.val_ne_of_ne hac, Fin.val_ne_of_ne had,
      Fin.val_ne_of_ne hbc, Fin.val_ne_of_ne hbd, Fin.val_ne_of_ne hcd⟩
  rw [dite_eq_left hlt, ite_eq_left hne, decide_eq_true_eq] at h4
  exact h4

theorem reducedQAPWeight_counterexample_le (π : Equiv.Perm (Fin 5)) :
    reducedQAPWeight qapCounterexampleInstance (restrictPerm π) ≤ -192 := by
  have hlin_row : ∀ x : Fin 4,
      (∑ i : Fin 4, reducedLinearWeight qapCounterexampleInstance x i *
          boolToReal (restrictPerm π (x, i))) = (ceW1At x (π x.castSucc) : ℝ) := by
    intro x
    unfold ceW1At
    split_ifs with hlt
    · let i0 : Fin 4 := ⟨(π x.castSucc).1, hlt⟩
      have hi0 : i0.castSucc = π x.castSucc := Fin.ext rfl
      rw [Finset.sum_eq_single i0]
      · rw [ceW1_eq]; simp [restrictPerm_apply, hi0, i0]
      · intro i _ hne
        have hne' : π x.castSucc ≠ i.castSucc := fun heq ↦ hne (Fin.ext (by
          have := congrArg Fin.val heq; simpa [i0] using this.symm))
        simp [restrictPerm_apply, hne']
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push_cast
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : π x.castSucc ≠ i.castSucc := fun heq ↦ hlt (by
        have := congrArg Fin.val heq; simp only [Fin.val_castSucc] at this; omega)
      simp [restrictPerm_apply, hne]
  have hquad_pair : ∀ x y : Fin 4, x < y →
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j ≠ i),
          reducedQuadWeight qapCounterexampleInstance x i y j *
            boolToReal (restrictPerm π (x, i)) * boolToReal (restrictPerm π (y, j))) =
        (ceW2At x y (π x.castSucc) (π y.castSucc) : ℝ) := by
    intro x y hxy
    have hne_xy : π x.castSucc ≠ π y.castSucc := π.injective.ne (by
      intro h; exact (ne_of_lt hxy) (Fin.ext (by simpa using congrArg Fin.val h)))
    unfold ceW2At
    split_ifs with hx hy
    · let i0 : Fin 4 := ⟨(π x.castSucc).1, hx⟩
      let j0 : Fin 4 := ⟨(π y.castSucc).1, hy⟩
      have hi0 : i0.castSucc = π x.castSucc := Fin.ext rfl
      have hj0 : j0.castSucc = π y.castSucc := Fin.ext rfl
      have hji0 : j0 ≠ i0 := fun heq ↦ hne_xy (by rw [← hi0, ← hj0, heq])
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · rw [ceW2_eq]; simp [restrictPerm_apply, hi0, hj0, i0, j0]
        · intro j _ hne
          have hne' : π y.castSucc ≠ j.castSucc := fun heq ↦ hne (Fin.ext (by
            have := congrArg Fin.val heq; simpa [j0] using this.symm))
          simp [restrictPerm_apply, hne']
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hji0⟩) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne' : π x.castSucc ≠ i.castSucc := fun heq ↦ hne (Fin.ext (by
          have := congrArg Fin.val heq; simpa [i0] using this.symm))
        simp [restrictPerm_apply, hne']
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push_cast
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : π y.castSucc ≠ j.castSucc := fun heq ↦ hy (by
        have := congrArg Fin.val heq; simp only [Fin.val_castSucc] at this; omega)
      simp [restrictPerm_apply, hne]
    · push_cast
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : π x.castSucc ≠ i.castSucc := fun heq ↦ hx (by
        have := congrArg Fin.val heq; simp only [Fin.val_castSucc] at this; omega)
      simp [restrictPerm_apply, hne]
  have hrew : reducedQAPWeight qapCounterexampleInstance (restrictPerm π) =
      (ceQuadWeightZ (π 0) (π 1) (π 2) (π 3) : ℝ) := by
    rw [reducedQAPWeight_eq_sum]; unfold ceQuadWeightZ
    have hlin : (∑ x : Fin 4, ∑ i : Fin 4,
        reducedLinearWeight qapCounterexampleInstance x i * boolToReal (restrictPerm π (x, i))) =
        (ceW1At 0 (π 0) : ℝ) + (ceW1At 1 (π 1) : ℝ) + (ceW1At 2 (π 2) : ℝ) +
          (ceW1At 3 (π 3) : ℝ) := by
      rw [Finset.sum_congr rfl fun x _ ↦ hlin_row x, Fin.sum_univ_four]; rfl
    have hquad :
        (∑ x : Fin 4, ∑ y ∈ Finset.univ.filter (fun y : Fin 4 ↦ x < y),
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j ≠ i),
            reducedQuadWeight qapCounterexampleInstance x i y j *
              boolToReal (restrictPerm π (x, i)) * boolToReal (restrictPerm π (y, j))) =
          (ceW2At 0 1 (π 0) (π 1) : ℝ) + (ceW2At 0 2 (π 0) (π 2) : ℝ) +
          (ceW2At 0 3 (π 0) (π 3) : ℝ) + (ceW2At 1 2 (π 1) (π 2) : ℝ) +
          (ceW2At 1 3 (π 1) (π 3) : ℝ) + (ceW2At 2 3 (π 2) (π 3) : ℝ) := by
      have hf0 : Finset.univ.filter (fun y : Fin 4 ↦ (0 : Fin 4) < y) = {1, 2, 3} := by decide
      have hf1 : Finset.univ.filter (fun y : Fin 4 ↦ (1 : Fin 4) < y) = {2, 3} := by decide
      have hf2 : Finset.univ.filter (fun y : Fin 4 ↦ (2 : Fin 4) < y) = {3} := by decide
      have hf3 : Finset.univ.filter (fun y : Fin 4 ↦ (3 : Fin 4) < y) = ∅ := by decide
      rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3]
      simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton, Finset.sum_empty, add_zero]
      rw [hquad_pair 0 1 (by decide), hquad_pair 0 2 (by decide), hquad_pair 0 3 (by decide),
        hquad_pair 1 2 (by decide), hquad_pair 1 3 (by decide), hquad_pair 2 3 (by decide)]
      change (ceW2At 0 1 (π 0) (π 1) : ℝ) + ((ceW2At 0 2 (π 0) (π 2) : ℝ) +
        (ceW2At 0 3 (π 0) (π 3) : ℝ)) + ((ceW2At 1 2 (π 1) (π 2) : ℝ) +
        (ceW2At 1 3 (π 1) (π 3) : ℝ)) + (ceW2At 2 3 (π 2) (π 3) : ℝ) = _
      ring
    rw [hlin, hquad]; push_cast; ring
  rw [hrew]
  have hle := ceQuadWeightZ_le (π 0) (π 1) (π 2) (π 3)
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
  exact_mod_cast hle

/-! ### General Two-Piece Circuit Stitching for Edge-Consistent Assignments -/

private theorem stitch_split_indepSet {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) (δ : ℝ)
    {x : WireId C → Bool}
    (hagree : ∀ (p : ℤ × ℤ) (hp : p ∈ C.cells) (e : Edge) (he : e ∈ (C.tile p).wires)
      (hq : Edge.neighbor p e ∈ C.cells),
      x ⟨(p, e), hp, he⟩ = x ⟨(Edge.neighbor p e, e.opp), hq, (C.wire_match p hp e hq).mp he⟩)
    {S₁ S₂ : Finset (ℤ × ℤ)}
    (hS₁sub : S₁ ⊆ (G.restrict C₁.cells h.subset_left).vertexSet)
    (hS₁ind : kingGraph.IsIndepSet (S₁ : Set (ℤ × ℤ)))
    (hS₁x : (G.restrict C₁.cells h.subset_left).wireAssignment S₁ =
      fun w ↦ x ⟨w.1, h.subset_left w.2.1, w.2.2⟩)
    (hS₂sub : S₂ ⊆ (G.restrict C₂.cells h.subset_right).vertexSet)
    (hS₂ind : kingGraph.IsIndepSet (S₂ : Set (ℤ × ℤ)))
    (hS₂x : (G.restrict C₂.cells h.subset_right).wireAssignment S₂ =
      fun w ↦ x ⟨w.1, h.subset_right w.2.1, w.2.2⟩) :
    let S := S₁ ∪ S₂
    S ⊆ G.vertexSet ∧
    kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
    G.wireAssignment S = x ∧
    G.circuitWeight δ S =
      (G.restrict C₁.cells h.subset_left).circuitWeight δ S₁ +
      (G.restrict C₂.cells h.subset_right).circuitWeight δ S₂ -
      δ * ((boundaryLeft G h).card : ℝ) := by
  classical
  let G₁ := G.restrict C₁.cells h.subset_left
  let G₂ := G.restrict C₂.cells h.subset_right
  let S := S₁ ∪ S₂
  obtain ⟨partner, hpart_mem, hpart_inj, hpart_img, hpart_form⟩ := boundary_matching G h
  have hSsub : S ⊆ G.vertexSet := by
    rw [← vertexSet_union_of_split G h]
    exact Finset.union_subset_union hS₁sub hS₂sub
  have hS_inter₁ : S ∩ G₁.vertexSet = S₁ := by
    ext v; simp only [S, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hv, hvG₁⟩ ↦ hv.elim id fun hv₂ ↦
        absurd (hS₂sub hv₂) (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) hvG₁),
      fun hv₁ ↦ ⟨Or.inl hv₁, hS₁sub hv₁⟩⟩
  have hS_inter₂ : S ∩ G₂.vertexSet = S₂ := by
    ext v; simp only [S, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hv, hvG₂⟩ ↦ hv.elim
        (fun hv₁ ↦ absurd hvG₂
          (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) (hS₁sub hv₁))) id,
      fun hv₂ ↦ ⟨Or.inr hv₂, hS₂sub hv₂⟩⟩
  have hconL : ∀ p e (he : e ∈ (C.tile p).wires), G₁.conCoord p e he = G.conCoord p e he :=
    fun p e he ↦ (CompiledCircuit.conCoord_eq G₁ p e he).trans
      (CompiledCircuit.conCoord_eq G p e he).symm
  have hconR : ∀ p e (he : e ∈ (C.tile p).wires), G₂.conCoord p e he = G.conCoord p e he :=
    fun p e he ↦ (CompiledCircuit.conCoord_eq G₂ p e he).trans
      (CompiledCircuit.conCoord_eq G p e he).symm
  have hpair_xor : ∀ v ∈ boundaryLeft G h, (v ∈ S₁) ↔ (partner v ∉ S₂) := by
    intro v hv
    obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv
    have hpeq := hpart_form p hp e he hq
    have he' : e.opp ∈ (C.tile (Edge.neighbor p e)).wires :=
      (C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he
    have hag := hagree p (h.subset_left hp) e he (h.subset_right hq)
    have hv1 : G₁.wireAssignment S₁ ⟨(p, e), hp, he⟩ = x ⟨(p, e), h.subset_left hp, he⟩ :=
      congrFun hS₁x ⟨(p, e), hp, he⟩
    have hv2 : G₂.wireAssignment S₂ ⟨(Edge.neighbor p e, e.opp), hq, he'⟩ =
        x ⟨(Edge.neighbor p e, e.opp), h.subset_right hq, he'⟩ :=
      congrFun hS₂x ⟨(Edge.neighbor p e, e.opp), hq, he'⟩
    have hval_eq : e.wireVal (decide (G.conCoord p e he ∈ S₁)) =
        e.opp.wireVal (decide (G.conCoord (Edge.neighbor p e) e.opp he' ∈ S₂)) := by
      have hraw := (hv1.trans hag).trans hv2.symm
      rw [CompiledCircuit.wireAssignment_apply G₁ S₁ p hp e he,
        CompiledCircuit.wireAssignment_apply G₂ S₂ (Edge.neighbor p e) hq e.opp he',
        hconL p e he, hconR (Edge.neighbor p e) e.opp he'] at hraw
      exact hraw
    rw [hpeq]
    rw [Edge.wireVal_eq_opp_iff] at hval_eq
    by_cases h1 : G.conCoord p e he ∈ S₁ <;>
      by_cases h2 : G.conCoord (Edge.neighbor p e) e.opp he' ∈ S₂ <;>
      simp [h1, h2] at hval_eq ⊢
  have hcross_disj : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ kingGraph.Adj u v := by
    intro u hu₁ v hv₂ hadj
    have huB : u ∈ boundaryLeft G h :=
      (mem_boundaryLeft_iff_exists_adj G h).mpr ⟨hS₁sub hu₁, v, hS₂sub hv₂, hadj⟩
    obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp huB
    obtain ⟨q, hq', w, hw, rfl⟩ := G₂.mem_vertexSet_iff.mp (hS₂sub hv₂)
    have hpq : p ≠ q := fun heq ↦ Finset.disjoint_left.mp h.disjoint hp (heq ▸ hq')
    have hval_q : isInterior w ∨ ∃ e', onEdge e' w := by
      rcases (G.compile q).verts_valid w hw with hi | ⟨e', he', rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨e', (G.compile q).conVertex_onEdge e' he'⟩
    rw [CompiledCircuit.conCoord_eq,
      kingGraph_globalCoord_adj_of_ne hpq
        (Or.inr ⟨e, (G.compile p).conVertex_onEdge e he⟩) hval_q] at hadj
    obtain ⟨e', rfl, he'p, he'q⟩ := hadj
    have hee' : e = e' := onEdge_disjoint ((G.compile p).conVertex_onEdge e he) he'p
    subst hee'
    rcases (G.compile (Edge.neighbor p e)).verts_valid w hw with hi | ⟨e₂, he₂, rfl⟩
    · exact absurd hi (not_isInterior_of_onEdge he'q)
    · have he₂e : e.opp = e₂ :=
        onEdge_disjoint he'q ((G.compile (Edge.neighbor p e)).conVertex_onEdge e₂ he₂)
      subst he₂e
      have hpart_eq : partner (G.conCoord p e he) =
          globalCoord (Edge.neighbor p e)
            ((G.compile (Edge.neighbor p e)).conVertex e.opp he₂) := by
        rw [← CompiledCircuit.conCoord_eq G (Edge.neighbor p e) e.opp he₂]
        exact hpart_form p hp e he hq'
      exact ((hpair_xor _ huB).mp hu₁) (hpart_eq ▸ hv₂)
  have hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, S, Finset.mem_union] at hu hv
    rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
    · exact hS₁ind hu₁ hv₁ huv hadj
    · exact hcross_disj u hu₁ v hv₂ hadj
    · exact hcross_disj v hv₁ u hu₂ hadj.symm
    · exact hS₂ind hu₂ hv₂ huv hadj
  have hSx : G.wireAssignment S = x := by
    ext ⟨⟨p, e⟩, hp, he⟩
    have hp' := hp
    rw [← h.union_eq, Finset.mem_union] at hp'
    rcases hp' with hp₁ | hp₂
    · have hmem : G.conCoord p e he ∈ G₁.vertexSet :=
        G₁.mem_vertexSet_iff.mpr ⟨p, hp₁, (G.compile p).conVertex e he,
          (G.compile p).conVertex_mem e he, (CompiledCircuit.conCoord_eq G p e he).symm⟩
      have hiff : G.conCoord p e he ∈ S ↔ G.conCoord p e he ∈ S₁ := by
        rw [← hS_inter₁]; simp [Finset.mem_inter, hmem]
      have h1 := congrFun hS₁x ⟨(p, e), hp₁, he⟩
      rw [CompiledCircuit.wireAssignment_apply G₁ S₁ p hp₁ e he, hconL p e he] at h1
      rw [CompiledCircuit.wireAssignment_apply G S p hp e he]
      simpa [hiff] using h1
    · have hmem : G.conCoord p e he ∈ G₂.vertexSet :=
        G₂.mem_vertexSet_iff.mpr ⟨p, hp₂, (G.compile p).conVertex e he,
          (G.compile p).conVertex_mem e he, (CompiledCircuit.conCoord_eq G p e he).symm⟩
      have hiff : G.conCoord p e he ∈ S ↔ G.conCoord p e he ∈ S₂ := by
        rw [← hS_inter₂]; simp [Finset.mem_inter, hmem]
      have h2 := congrFun hS₂x ⟨(p, e), hp₂, he⟩
      rw [CompiledCircuit.wireAssignment_apply G₂ S₂ p hp₂ e he, hconR p e he] at h2
      rw [CompiledCircuit.wireAssignment_apply G S p hp e he]
      simpa [hiff] using h2
  have hB_exact : (sharedBoundary G h \ S).card = (boundaryLeft G h).card := by
    have hL : ∑ v ∈ boundaryLeft G h, (if v ∉ S then (1 : ℕ) else 0) =
        (boundaryLeft G h \ S).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext v; simp
    have hR : ∑ v ∈ boundaryLeft G h, (if partner v ∉ S then (1 : ℕ) else 0) =
        (boundaryRight G h \ S).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← hpart_img]
      have hfilt : (boundaryLeft G h).image partner \ S =
          ((boundaryLeft G h).filter (fun v ↦ partner v ∉ S)).image partner := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨v, hv, hvw⟩, hns⟩ ↦ ⟨v, ⟨hv, hvw ▸ hns⟩, hvw⟩,
          fun ⟨v, ⟨hv, hns⟩, hvw⟩ ↦ ⟨⟨v, hv, hvw⟩, hvw ▸ hns⟩⟩
      rw [hfilt, Finset.card_image_of_injOn (hpart_inj.mono (Finset.filter_subset _ _))]
    have hdisjS : Disjoint (boundaryLeft G h \ S) (boundaryRight G h \ S) :=
      (boundary_disjoint G h).mono Finset.sdiff_subset Finset.sdiff_subset
    have hsb_card : (sharedBoundary G h \ S).card =
        ∑ v ∈ boundaryLeft G h,
          ((if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0)) := by
      rw [sharedBoundary_eq_union, Finset.union_sdiff_distrib,
        Finset.card_union_of_disjoint hdisjS, ← hL, ← hR, Finset.sum_add_distrib]
    rw [hsb_card]
    have hsum_pair : ∀ v ∈ boundaryLeft G h,
        (if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0) = 1 := by
      intro v hv
      have hv_in : (v ∈ S) ↔ (v ∈ S₁) := by
        simp only [S, Finset.mem_union]
        exact ⟨fun h' ↦ h'.elim id fun h2 ↦
          absurd (hS₂sub h2) (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h)
            (boundaryLeft_subset_vertexSet G h hv)), Or.inl⟩
      have hp_in : (partner v ∈ S) ↔ (partner v ∈ S₂) := by
        simp only [S, Finset.mem_union]
        exact ⟨fun h' ↦ h'.elim (fun h1 ↦
          absurd (boundaryRight_subset_vertexSet G h (hpart_mem v hv).1)
            (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) (hS₁sub h1))) id, Or.inr⟩
      have hxor := hpair_xor v hv
      by_cases h1 : v ∈ S₁
      · have h2 : partner v ∉ S₂ := hxor.mp h1
        simp [hv_in, hp_in, h1, h2]
      · have h2 : partner v ∈ S₂ := not_not.mp fun hnot ↦ h1 (hxor.mpr hnot)
        simp [hv_in, hp_in, h1, h2]
    simpa using Finset.sum_congr rfl hsum_pair
  refine ⟨hSsub, hSind, hSx, ?_⟩
  have hw := circuitWeight_split G h δ hSsub
  dsimp only at hw
  rw [hw, hS_inter₁, hS_inter₂, hB_exact]

/-! ### Explicit Single-Defect Broken Independent Set on `qapCounterexampleInstance` -/

private def ceHoriz (c r : ℤ) : Bool :=
  (r == 0 && decide (c ≤ 2)) ||
  (r == 6) || (r == 11) || (r == 16) ||
  (r == 9) || (r == 15) ||
  (r == 20 && decide (c < 13))

private def ceVert (c r : ℤ) : Bool :=
  (decide (0 ≤ c) && decide (c ≤ 2)) ||
  (c == 4 && ((decide (6 ≤ r) && decide (r ≤ 8)) ||
              (decide (11 ≤ r) && decide (r ≤ 14)) ||
              (decide (16 ≤ r) && decide (r ≤ 19)))) ||
  (c == 10) || (c == 13)

private def ceEdgeVal (p : ℤ × ℤ) : Edge → Bool
  | .right => ceHoriz p.1 p.2
  | .top => ceVert p.1 p.2
  | .left => ceHoriz (p.1 - 1) p.2
  | .bottom => ceVert p.1 (p.2 - 1)

private theorem ceEdgeVal_neighbor_opp (p : ℤ × ℤ) (e : Edge) :
    ceEdgeVal (Edge.neighbor p e) e.opp = ceEdgeVal p e := by
  rcases p with ⟨c, r⟩
  cases e <;> simp [ceEdgeVal, sub_eq_add_neg]

private def ceTagValidBool {m : ℕ} (t : QAPTileTag m) (a : Edge → Bool) : Bool :=
  match t with
  | .varBias _ _ | .varCap3 => true
  | .wireH => a .right == a .left
  | .wireV => a .top == a .bottom
  | .turn12 => a .right == a .top
  | .turn14 => a .right == a .bottom
  | .turn23 => a .top == a .left
  | .xingBias _ _ _ _ _ _ => (a .right == a .left) && (a .top == a .bottom)
  | .xing11Restr _ _ _ _ =>
      (a .right == a .left) && (a .top == a .bottom) && !(a .right && a .top)
  | .or11 => !(a .right && a .top) && (a .bottom == (a .right || a .top))
  | .and00 => (a .top || a .left) && (a .right == (a .top && a .left))

private theorem ceTagValidBool_imp {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m)
    (a : Edge → Bool) (h : ceTagValidBool t a = true) :
    (qapTileOfTag I t).valid a := by
  cases t with
  | varBias _ _ | varCap3 => trivial
  | wireH => simpa [ceTagValidBool] using h
  | wireV => simpa [ceTagValidBool] using h
  | turn12 => simpa [ceTagValidBool] using h
  | turn14 => simpa [ceTagValidBool] using h
  | turn23 => simpa [ceTagValidBool] using h
  | xingBias _ _ _ _ _ _ => simpa [ceTagValidBool] using h
  | xing11Restr _ _ _ _ =>
      simp only [ceTagValidBool, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      change a .right = a .left ∧ a .top = a .bottom ∧ ¬ (a .right = true ∧ a .top = true)
      refine ⟨h.1.1, h.1.2, fun ⟨h1, h2⟩ ↦ ?_⟩
      simp [h1, h2] at h
  | or11 =>
      simp only [ceTagValidBool, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      change ¬ (a .right = true ∧ a .top = true) ∧ a .bottom = (a .right || a .top)
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, h.2⟩
      simp [h1, h2] at h
  | and00 => simpa [ceTagValidBool] using h

private theorem ce_grid_valid :
    (List.range 21).all (fun c ↦
      (List.range 22).all (fun r ↦
        ((c : ℤ) == 13 && (r : ℤ) == 20) ||
        match qapClassify (by decide : 1 ≤ 4) ((c : ℤ), (r : ℤ)) with
        | some t => ceTagValidBool t (ceEdgeVal ((c : ℤ), (r : ℤ)))
        | none => true)) = true := by decide

private def ceWireAssign :
    WireId (qapCircuit (by decide : 1 ≤ 4) qapCounterexampleInstance) → Bool :=
  fun w ↦ ceEdgeVal w.1.1 w.1.2

private theorem ceWireAssign_weight :
    (qapCircuit (by decide : 1 ≤ 4) qapCounterexampleInstance).assignmentWeight ceWireAssign =
      -110 := by
  classical
  have hm4 : 1 ≤ (4 : ℕ) := by decide
  let I₀ := qapCounterexampleInstance
  rw [WeightedCircuit.assignmentWeight_eq_sum]
  let f : ℤ × ℤ → ℝ := fun p ↦
    if hp : p ∈ (qapCircuit hm4 I₀).cells then
      ((qapCircuit hm4 I₀).tile p).weight ((qapCircuit hm4 I₀).tileEval ceWireAssign p hp)
    else 0
  have hsum_f :
      (∑ p ∈ (qapCircuit hm4 I₀).cells.attach,
          ((qapCircuit hm4 I₀).tile p.1).weight
            ((qapCircuit hm4 I₀).tileEval ceWireAssign p.1 p.2)) =
        ∑ p ∈ qapCells hm4, f p := by
    have h1 : (∑ p ∈ (qapCircuit hm4 I₀).cells.attach,
        ((qapCircuit hm4 I₀).tile p.1).weight
          ((qapCircuit hm4 I₀).tileEval ceWireAssign p.1 p.2)) =
        ∑ p ∈ (qapCircuit hm4 I₀).cells.attach, f p.1 :=
      Finset.sum_congr rfl fun p _ ↦ by simp only [f, p.2, ↓reduceDIte]
    rw [h1, Finset.sum_attach (qapCircuit hm4 I₀).cells f, qapCircuit_cells_eq]
  rw [hsum_f]
  let varCells : Finset (ℤ × ℤ) :=
    (Finset.univ : Finset (Fin 4 × Fin 4)).image fun xi ↦ (qapCol 4 xi.1 xi.2, qapTopRow 4)
  let quadIdx : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 ≠ p.1.2
  let xingCells : Finset (ℤ × ℤ) :=
    quadIdx.image fun p ↦ (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2)
  have hvar_sub : varCells ⊆ qapCells hm4 := fun p hp ↦ by
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_qapCells_iff, qapClassify_varBias hm4 x i]; rfl
  have hxing_sub : xingCells ⊆ qapCells hm4 := fun p hp ↦ by
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hidx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hidx).2
    rw [mem_qapCells_iff, qapClassify_xingBias hm4 hxy hji.symm]; rfl
  have hdisj : Disjoint varCells xingCells := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨⟨_, _⟩, ⟨y, j⟩⟩, _, heq⟩ := Finset.mem_image.mp hp2
    have hr := congrArg Prod.snd heq; have hrb := qapRow_bounds y j
    dsimp only at hr; rw [qapTopRow_eq] at hr; omega
  have hzero_out : ∀ p ∈ qapCells hm4, p ∉ varCells ∪ xingCells → f p = 0 := by
    intro p hp hnot
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((mem_qapCells_iff hm4).mp hp)
    simp only [f, qapCircuit_cells_eq, hp, ↓reduceDIte, qapCircuit_tile_of_some hm4 I₀ ht]
    cases t with
    | varBias x i =>
      exfalso; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(x, i), Finset.mem_univ _, (eq_of_qapClassify_varBias hm4 ht).symm⟩)
    | xingBias x i y j hxy hij =>
      exfalso; apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x, i), (y, j)), ?_,
        (eq_of_qapClassify_xingBias hm4 ht).symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hij.symm⟩
    | varCap3 | wireH | wireV | turn12 | turn14 | turn23 | xing11Restr _ _ _ _ | or11 | and00 =>
      simp
  rw [← Finset.sum_subset (Finset.union_subset hvar_sub hxing_sub) hzero_out,
    Finset.sum_union hdisj]
  have hvar_inj : Set.InjOn (fun xi : Fin 4 × Fin 4 ↦ (qapCol 4 xi.1 xi.2, qapTopRow 4))
      ((Finset.univ : Finset (Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4)) := fun a _ b _ heq ↦ by
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq); exact Prod.ext hx hi
  have hxing_inj : Set.InjOn
      (fun p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) ↦ (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2))
      (quadIdx : Set ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) := fun a _ b _ heq ↦ by
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    obtain ⟨hy, hj⟩ := qapRow_inj (congrArg Prod.snd heq)
    exact Prod.ext (Prod.ext hx hi) (Prod.ext hy hj)
  rw [Finset.sum_image hvar_inj, Finset.sum_image hxing_inj]
  have hvar_eq :
      (∑ xi : Fin 4 × Fin 4, f (qapCol 4 xi.1 xi.2, qapTopRow 4)) = -122 := by
    have hterm : ∀ xi : Fin 4 × Fin 4,
        f (qapCol 4 xi.1 xi.2, qapTopRow 4) =
          if ceVert (qapCol 4 xi.1 xi.2) 20 then (ceW1Tab xi.1 xi.2 : ℝ) else 0 := by
      intro xi
      have hp : (qapCol 4 xi.1 xi.2, qapTopRow 4) ∈ (qapCircuit hm4 I₀).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_varBias]; rfl
      have hb : Edge.bottom ∈ ((qapCircuit hm4 I₀).tile
          (qapCol 4 xi.1 xi.2, qapTopRow 4)).wires := by
        rw [qapCircuit_tile_of_some hm4 I₀ (qapClassify_varBias hm4 xi.1 xi.2)]; simp
      have hte := WeightedCircuit.tileEval_of_mem (qapCircuit hm4 I₀) ceWireAssign hp hb
      simp only [f, hp, ↓reduceDIte]
      have hwt : ((qapCircuit hm4 I₀).tile (qapCol 4 xi.1 xi.2, qapTopRow 4)).weight
          ((qapCircuit hm4 I₀).tileEval ceWireAssign (qapCol 4 xi.1 xi.2, qapTopRow 4) hp) =
          if (qapCircuit hm4 I₀).tileEval ceWireAssign (qapCol 4 xi.1 xi.2, qapTopRow 4) hp .bottom
          then reducedLinearWeight I₀ xi.1 xi.2 else 0 := by
        rw [qapCircuit_tile_of_some hm4 I₀ (qapClassify_varBias hm4 xi.1 xi.2)]; rfl
      rw [hwt, hte, ceW1_eq]; rfl
    rw [Finset.sum_congr rfl fun xi _ ↦ hterm xi]
    have hZ : (∑ x : Fin 4, ∑ i : Fin 4,
        if ceVert (qapCol 4 x i) 20 then ceW1Tab x i else 0) = -122 := by decide
    have hR : (∑ xi : Fin 4 × Fin 4,
        if ceVert (qapCol 4 xi.1 xi.2) 20 then (ceW1Tab xi.1 xi.2 : ℝ) else 0) =
        ((∑ x : Fin 4, ∑ i : Fin 4,
          if ceVert (qapCol 4 x i) 20 then ceW1Tab x i else 0 : ℤ) : ℝ) := by
      rw [Fintype.sum_prod_type]; push_cast
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hR, hZ]; norm_num
  have hxing_eq :
      (∑ p ∈ quadIdx, f (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2)) = 12 := by
    have hterm : ∀ p ∈ quadIdx,
        f (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2) =
          if ceHoriz (qapCol 4 p.1.1 p.1.2) (qapRow 4 p.2.1 p.2.2) &&
             ceVert (qapCol 4 p.1.1 p.1.2) (qapRow 4 p.2.1 p.2.2)
          then (ceW2Z p.1.1 p.1.2 p.2.1 p.2.2 : ℝ) else 0 := by
      intro p hpq
      obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hpq).2
      have hcl := qapClassify_xingBias hm4 hxy hji.symm
      have hp : (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2) ∈ (qapCircuit hm4 I₀).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have hr : Edge.right ∈ ((qapCircuit hm4 I₀).tile
          (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2)).wires := by
        rw [qapCircuit_tile_of_some hm4 I₀ hcl]; simp
      have ht : Edge.top ∈ ((qapCircuit hm4 I₀).tile
          (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2)).wires := by
        rw [qapCircuit_tile_of_some hm4 I₀ hcl]; simp
      have hte_r := WeightedCircuit.tileEval_of_mem (qapCircuit hm4 I₀) ceWireAssign hp hr
      have hte_t := WeightedCircuit.tileEval_of_mem (qapCircuit hm4 I₀) ceWireAssign hp ht
      simp only [f, hp, ↓reduceDIte]
      have hwt : ((qapCircuit hm4 I₀).tile (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2)).weight
          ((qapCircuit hm4 I₀).tileEval ceWireAssign
            (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2) hp) =
          if ((qapCircuit hm4 I₀).tileEval ceWireAssign
              (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2) hp .right &&
              (qapCircuit hm4 I₀).tileEval ceWireAssign
              (qapCol 4 p.1.1 p.1.2, qapRow 4 p.2.1 p.2.2) hp .top)
          then reducedQuadWeight I₀ p.1.1 p.1.2 p.2.1 p.2.2 else 0 := by
        rw [qapCircuit_tile_of_some hm4 I₀ hcl]; rfl
      rw [hwt, hte_r, hte_t, ceW2_eq]; rfl
    rw [Finset.sum_congr rfl hterm]
    let p1 : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) := ((1, 1), (2, 0))
    let p2 : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) := ((1, 1), (3, 0))
    have hp1_mem : p1 ∈ quadIdx := by decide
    have hp2_mem : p2 ∈ quadIdx := by decide
    have hne12 : p1 ≠ p2 := by decide
    have hout : ∀ p ∈ quadIdx, p ∉ ({p1, p2} : Finset _) →
        (if ceHoriz (qapCol 4 p.1.1 p.1.2) (qapRow 4 p.2.1 p.2.2) &&
            ceVert (qapCol 4 p.1.1 p.1.2) (qapRow 4 p.2.1 p.2.2)
         then (ceW2Z p.1.1 p.1.2 p.2.1 p.2.2 : ℝ) else 0) = 0 := by
      have hcond : ∀ x i y j : Fin 4, x < y → j ≠ i →
          ((x, i), (y, j)) ≠ p1 → ((x, i), (y, j)) ≠ p2 →
          (ceHoriz (qapCol 4 x i) (qapRow 4 y j) &&
            ceVert (qapCol 4 x i) (qapRow 4 y j)) = false := by decide
      rintro ⟨⟨x, i⟩, ⟨y, j⟩⟩ hpq hnot
      obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hpq).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hcond x i y j hxy hji hnot.1 hnot.2]; rfl
    have hsub : ({p1, p2} : Finset _) ⊆ quadIdx := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub hout, Finset.sum_pair hne12]
    have h1 : (ceHoriz (qapCol 4 1 1) (qapRow 4 2 0) &&
        ceVert (qapCol 4 1 1) (qapRow 4 2 0)) = true := by decide
    have h2 : (ceHoriz (qapCol 4 1 1) (qapRow 4 3 0) &&
        ceVert (qapCol 4 1 1) (qapRow 4 3 0)) = true := by decide
    have hw1 : ceW2Z 1 1 2 0 = 10 := by decide
    have hw2 : ceW2Z 1 1 3 0 = 2 := by decide
    dsimp only [p1, p2]
    rw [h1, h2, hw1, hw2]; norm_num
  rw [hvar_eq, hxing_eq]; norm_num

/-- Existence of a single-defect broken independent set on `qapCounterexampleInstance`
with circuit weight `(qapCompiledK - 1) * δ - 110` for every `δ > 0`. -/
theorem exists_broken_indepSet_counterexample {δ : ℝ} (hδ : 0 < δ) :
    let hm4 : 1 ≤ (4 : ℕ) := by decide
    let G := qapCompiled hm4 qapCounterexampleInstance
    ∃ S' : Finset (ℤ × ℤ),
      S' ⊆ G.vertexSet ∧
      kingGraph.IsIndepSet (S' : Set (ℤ × ℤ)) ∧
      ¬ (qapCircuit hm4 qapCounterexampleInstance).IsValidAssignment (G.wireAssignment S') ∧
      G.circuitWeight δ S' = ((qapCompiledK hm4 qapCounterexampleInstance : ℝ) - 1) * δ - 110 := by
  classical
  have hm4 : 1 ≤ (4 : ℕ) := by decide
  let I₀ := qapCounterexampleInstance
  let C := qapCircuit hm4 I₀
  let G := qapCompiled hm4 I₀
  let pStar : ℤ × ℤ := (13, 20)
  have hpStar_tag : qapClassify hm4 pStar =
      some (.xing11Restr 2 3 (by decide) 0) := by
    have h := qapClassify_xing11Restr hm4 (x := (2 : Fin 4)) (y := (3 : Fin 4)) (by decide) 0
    simpa [pStar, qapCol_eq, qapRow_eq] using h
  have hpStar_mem : pStar ∈ C.cells := by
    rw [qapCircuit_cells_eq, mem_qapCells_iff, hpStar_tag]; rfl
  let Srem : Finset (ℤ × ℤ) := C.cells.erase pStar
  have hSrem_sub : Srem ⊆ C.cells := Finset.erase_subset pStar C.cells
  let C₁ := C.restrict Srem hSrem_sub
  let C₂ := C.tileSubcircuit pStar hpStar_mem
  have hsplit : SplitsInto C C₁ C₂ :=
    { union_eq := by
        simp [C₁, C₂, Srem, Finset.insert_erase hpStar_mem]
      disjoint := by
        simp [C₁, C₂, Srem]
      tile_left := rfl
      tile_right := rfl }
  -- 1. Build valid `S₁` on `C₁` via `isCorrectCompilationWith_subcircuit`.
  obtain ⟨k₁, hk₁_inv, hk₁_corr⟩ :=
    isCorrectCompilationWith_subcircuit G _ _ (qapCompiled_tile_correct hm4 I₀) Srem hSrem_sub
  let x₁ : WireId C₁ → Bool := fun w ↦ ceWireAssign ⟨w.1, hsplit.subset_left w.2.1, w.2.2⟩
  have hx₁_valid : C₁.IsValidAssignment x₁ := by
    rw [WeightedCircuit.isValidAssignment_iff]
    refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ (ceEdgeVal_neighbor_opp p e).symm⟩
    have hpC : p ∈ C.cells := hsplit.subset_left hp
    have hp_ne : p ≠ pStar := (Finset.mem_erase.mp hp).1
    have hpCells : p ∈ qapCells hm4 := by rwa [qapCircuit_cells_eq] at hpC
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((mem_qapCells_iff hm4).mp hpCells)
    have hbounds : 0 ≤ p.1 ∧ p.1 ≤ 20 ∧ 0 ≤ p.2 ∧ p.2 ≤ 21 := by
      have hb := qapCells_bounds hm4 hpCells
      rw [qapTopRow_eq] at hb; omega
    have hgrid := List.all_eq_true.mp ce_grid_valid p.1.toNat
      (List.mem_range.mpr (by omega))
    have hgrid2 := List.all_eq_true.mp hgrid p.2.toNat
      (List.mem_range.mpr (by omega))
    have hp_eq : ((p.1.toNat : ℤ), (p.2.toNat : ℤ)) = p := by
      ext <;> dsimp <;> omega
    rw [hp_eq] at hgrid2
    have hnotP : (((p.1.toNat : ℤ) == 13) && ((p.2.toNat : ℤ) == 20)) = false := by
      rw [Bool.and_eq_false_iff]
      by_contra hboth
      push Not at hboth
      have h1 : p.1 = 13 := by
        have := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hboth.1); omega
      have h2 : p.2 = 20 := by
        have := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hboth.2); omega
      exact hp_ne (Prod.ext h1 h2)
    rw [hnotP, Bool.false_or, ht] at hgrid2
    have hval_tag : (qapTileOfTag I₀ t).valid (ceEdgeVal p) := ceTagValidBool_imp I₀ t _ hgrid2
    have htile_eq : C₁.tile p = qapTileOfTag I₀ t := by
      change C.tile p = qapTileOfTag I₀ t
      rw [qapCircuit_tile_of_some hm4 I₀ ht]
    rw [htile_eq]
    refine ((qapTileOfTag I₀ t).valid_congr _ _ fun e he ↦ ?_).mpr hval_tag
    rw [WeightedCircuit.tileEval_of_mem C₁ x₁ hp (by rwa [htile_eq])]
    rfl
  obtain ⟨S₁, hS₁sub, hS₁ind, hS₁x, hS₁w⟩ :=
    ((isCorrectCompilationWith_iff.mp hk₁_corr).2.2 δ hδ).1 x₁ hx₁_valid
  -- 2. Build 1-defect `S₂` on `C₂ = tileSubcircuit pStar` via `xing11Restr_oneDefect_witness`.
  let G₂ := G.restrict C₂.cells hsplit.subset_right
  let S₂_loc : Finset (Fin 4 × Fin 4) := {pt 2 0, pt 2 2}
  obtain ⟨hS₂l_sub, hS₂l_ind, hS₂r, hS₂t, hS₂l, hS₂b, hS₂w⟩ := xing11Restr_oneDefect_witness δ
  let S₂ : Finset (ℤ × ℤ) := S₂_loc.image (globalCoord pStar)
  have hS₂_bridge :
      S₂_loc ⊆ (G.compile pStar).verts ∧
      localCircuitWeight (G.compile pStar) δ S₂_loc =
        localCircuitWeight xing11RestrCompiled δ S₂_loc ∧
      ∀ e : Edge, localWireAssign (G.compile pStar) S₂_loc e =
        localWireAssign xing11RestrCompiled S₂_loc e := by
    have hcomp := qapCompiled_compile_of_some hm4 I₀ hpStar_tag
    have hcast : ∀ {T₁ T₂ : CircuitTile} (hT : T₁ = T₂) (ct : CompiledTile T₁),
        (S₂_loc ⊆ (cast (congrArg CompiledTile hT) ct).verts ↔ S₂_loc ⊆ ct.verts) ∧
        localCircuitWeight (cast (congrArg CompiledTile hT) ct) δ S₂_loc =
          localCircuitWeight ct δ S₂_loc ∧
        ∀ e, localWireAssign (cast (congrArg CompiledTile hT) ct) S₂_loc e =
          localWireAssign ct S₂_loc e := by
      intro T₁ T₂ hT ct; subst hT; exact ⟨Iff.rfl, rfl, fun _ ↦ rfl⟩
    change S₂_loc ⊆ ((qapCompiled hm4 I₀).compile pStar).verts ∧
      localCircuitWeight ((qapCompiled hm4 I₀).compile pStar) δ S₂_loc = _ ∧
      ∀ e, localWireAssign ((qapCompiled hm4 I₀).compile pStar) S₂_loc e = _
    rw [hcomp]
    have hT : qapTileOfTag I₀ (QAPTileTag.xing11Restr 2 3 (by decide) 0) =
        (qapCircuit hm4 I₀).tile pStar := (qapCircuit_tile_of_some hm4 I₀ hpStar_tag).symm
    have hb := hcast hT (qapCompiledOfTag I₀ (QAPTileTag.xing11Restr 2 3 (by decide) 0))
    exact ⟨hb.1.mpr hS₂l_sub, hb.2.1, hb.2.2⟩
  have hS₂_verts : S₂_loc ⊆ (G.compile pStar).verts := hS₂_bridge.1
  have hS₂sub : S₂ ⊆ G₂.vertexSet := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact G₂.globalCoord_mem_vertexSet_iff.mpr
      ⟨Finset.mem_singleton_self pStar, hS₂_verts hu⟩
  have hS₂ind : kingGraph.IsIndepSet (S₂ : Set (ℤ × ℤ)) :=
    (isLocalIndep_iff_global pStar S₂_loc).mp hS₂l_ind
  have hslice₂ : localTileSlice G pStar S₂ = S₂_loc := by
    ext u
    simp only [mem_localTileSlice_iff, S₂, Finset.mem_image]
    exact ⟨fun ⟨_, w, hw, heq⟩ ↦ globalCoord_inj_right pStar heq ▸ hw,
      fun hu ↦ ⟨hS₂_verts hu, u, hu, rfl⟩⟩
  have hS₂x : G₂.wireAssignment S₂ =
      fun w ↦ ceWireAssign ⟨w.1, hsplit.subset_right w.2.1, w.2.2⟩ := by
    ext ⟨⟨q, e⟩, hq, he⟩
    rcases Finset.mem_singleton.mp hq with rfl
    have h1 : G₂.wireAssignment S₂ ⟨(pStar, e), hq, he⟩ =
        G.wireAssignment S₂ ⟨(pStar, e), hpStar_mem, he⟩ := by
      rw [CompiledCircuit.wireAssignment_apply G₂ S₂ pStar hq e he,
        CompiledCircuit.wireAssignment_apply G S₂ pStar hpStar_mem e he,
        CompiledCircuit.conCoord_eq G₂ pStar e he,
        CompiledCircuit.conCoord_eq G pStar e he]
      rfl
    rw [h1, wireAssignment_eq_localWireAssign G hpStar_mem he S₂, hslice₂, hS₂_bridge.2.2 e]
    cases e
    · rw [hS₂r]; dsimp only [ceWireAssign, ceEdgeVal, pStar]; decide
    · rw [hS₂t]; dsimp only [ceWireAssign, ceEdgeVal, pStar]; decide
    · rw [hS₂l]; dsimp only [ceWireAssign, ceEdgeVal, pStar]; decide
    · rw [hS₂b]; dsimp only [ceWireAssign, ceEdgeVal, pStar]; decide
  have hS₂cw : G₂.circuitWeight δ S₂ = 9 * δ := by
    have hS₂sub' : S₂ ⊆ (G.tileSubcircuit pStar hpStar_mem).vertexSet := hS₂sub
    have hG₂_eq : G₂.circuitWeight δ S₂ =
        (G.tileSubcircuit pStar hpStar_mem).circuitWeight δ
          (S₂ ∩ (G.tileSubcircuit pStar hpStar_mem).vertexSet) := by
      rw [Finset.inter_eq_left.mpr hS₂sub']; rfl
    rw [hG₂_eq, tileSubcircuit_circuitWeight_eq_local G hpStar_mem δ S₂, hslice₂,
      hS₂_bridge.2.1, hS₂w]
  -- 3. Stitch `S₁ ∪ S₂` and compute exact weight `((qapCompiledK - 1) * δ - 110)`.
  obtain ⟨hSsub, hSind, hSx, hSw⟩ := stitch_split_indepSet G hsplit δ
    (fun p _ e _ _ ↦ (ceEdgeVal_neighbor_opp p e).symm)
    hS₁sub hS₁ind hS₁x hS₂sub hS₂ind hS₂x
  -- Verify `k₁ + 10 - (boundaryLeft G hsplit).card = qapCompiledK hm4 I₀`.
  have hk_rel : k₁ + 10 - ((boundaryLeft G hsplit).card : ℤ) = qapCompiledK hm4 I₀ := by
    let kF : ℤ × ℤ → ℤ := fun p ↦ Option.elim' (2 : ℤ) qapTagK (qapClassify hm4 p)
    have hk₁_inv' :
        2 * k₁ - ((G.restrict Srem hSrem_sub).connectingVertices.card : ℤ) =
          ∑ p ∈ Srem.attach,
            (2 * kF p.1 - ((G.tileSubcircuit p.1 (hSrem_sub p.2)).connectingVertices.card : ℤ))
              := by
      rw [hk₁_inv]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [kF]; cases qapClassify hm4 p.1 <;> rfl
    have hcon_part := connectingVertices_partition_of_split G hsplit
    have hG_empty : G.connectingVertices = ∅ :=
      G.isClosed_iff_connectingVertices_empty.mp (qapCircuit_isClosed hm4 I₀)
    have hcard_con :
        2 * (boundaryLeft G hsplit).card =
          (G.restrict Srem hSrem_sub).connectingVertices.card +
            (G.tileSubcircuit pStar hpStar_mem).connectingVertices.card := by
      rw [← card_sharedBoundary_eq_two_mul G hsplit]
      have h1 := hcon_part.1
      rw [hG_empty, Finset.empty_union] at h1
      rw [h1, Finset.card_union_of_disjoint hcon_part.2.2]
      rfl
    have hsum_all :
        ∑ p ∈ C.cells.attach,
            (2 * kF p.1 - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℤ)) =
          2 * qapCompiledK hm4 I₀ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcon := sum_tile_connectingVertices_eq_two_mul_shared G (qapCircuit_isClosed hm4 I₀)
      have hconZ :
          (∑ p ∈ C.cells.attach, ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℤ)) =
            2 * (C.sharedWireEdges.card : ℤ) := by exact_mod_cast hcon
      have hkSum :
          (∑ p ∈ C.cells.attach, kF p.1) =
            ∑ p ∈ (qapCells hm4).attach,
              match qapClassify hm4 p.1 with | some t => qapTagK t | none => 2 := by
        calc ∑ p ∈ C.cells.attach, kF p.1
            = ∑ p ∈ C.cells, kF p := Finset.sum_attach C.cells kF
          _ = ∑ p ∈ qapCells hm4, kF p := by rw [qapCircuit_cells_eq]
          _ = ∑ p ∈ (qapCells hm4).attach, kF p.1 := (Finset.sum_attach (qapCells hm4) kF).symm
          _ = _ := Finset.sum_congr rfl fun p _ ↦ by
                dsimp only [kF]; cases qapClassify hm4 p.1 <;> rfl
      have hK_eq : qapCompiledK hm4 I₀ =
          (∑ p ∈ (qapCells hm4).attach,
              match qapClassify hm4 p.1 with | some t => qapTagK t | none => 2) -
            (C.sharedWireEdges.card : ℤ) := by
        rw [qapCompiledK_eq]; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by cases qapClassify hm4 p.1 <;> rfl
      rw [hconZ, hkSum, hK_eq]
      ring
    have hsum_split :
        (∑ p ∈ C.cells.attach,
            (2 * kF p.1 - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℤ))) =
          (2 * kF pStar - ((G.tileSubcircuit pStar hpStar_mem).connectingVertices.card : ℤ)) +
          ∑ p ∈ Srem.attach,
            (2 * kF p.1 -
              ((G.tileSubcircuit p.1 (hSrem_sub p.2)).connectingVertices.card : ℤ)) := by
      let g : ℤ × ℤ → ℤ := fun p ↦
        if hp : p ∈ C.cells then 2 * kF p - ((G.tileSubcircuit p hp).connectingVertices.card : ℤ)
        else 0
      have hL : (∑ p ∈ C.cells.attach,
          (2 * kF p.1 - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℤ))) =
          ∑ p ∈ C.cells, g p := by
        rw [← Finset.sum_attach C.cells g]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]
      have hR : (∑ p ∈ Srem.attach,
          (2 * kF p.1 - ((G.tileSubcircuit p.1 (hSrem_sub p.2)).connectingVertices.card : ℤ))) =
          ∑ p ∈ Srem, g p := by
        rw [← Finset.sum_attach Srem g]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [g, hSrem_sub p.2]
      rw [hL, hR]
      have hsp : ∑ p ∈ C.cells, g p = g pStar + ∑ p ∈ Srem, g p := by
        simpa [Srem] using (Finset.add_sum_erase C.cells g hpStar_mem).symm
      rw [hsp]
      simp only [g, hpStar_mem, ↓reduceDIte]
    have hkP : kF pStar = 10 := by dsimp only [kF]; rw [hpStar_tag]; rfl
    have hcard_conZ :
        2 * ((boundaryLeft G hsplit).card : ℤ) =
          ((G.restrict Srem hSrem_sub).connectingVertices.card : ℤ) +
            ((G.tileSubcircuit pStar hpStar_mem).connectingVertices.card : ℤ) := by
      exact_mod_cast hcard_con
    omega
  -- Verify `C₁.assignmentWeight x₁ = C.assignmentWeight ceWireAssign = -110`.
  have hw₁_eq : C₁.assignmentWeight x₁ = -110 := by
    have hwt_eq : C₁.assignmentWeight x₁ = C.assignmentWeight ceWireAssign := by
      rw [WeightedCircuit.assignmentWeight_eq_sum, WeightedCircuit.assignmentWeight_eq_sum]
      let g : ℤ × ℤ → ℝ := fun p ↦
        if hp : p ∈ C.cells then (C.tile p).weight (C.tileEval ceWireAssign p hp) else 0
      have hC : (∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval ceWireAssign p.1 p.2)) =
          ∑ p ∈ C.cells, g p := by
        rw [← Finset.sum_attach C.cells g]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]
      have hC₁ : (∑ p ∈ C₁.cells.attach, (C₁.tile p.1).weight (C₁.tileEval x₁ p.1 p.2)) =
          ∑ p ∈ Srem, g p := by
        change (∑ p ∈ Srem.attach, (C₁.tile p.1).weight (C₁.tileEval x₁ p.1 p.2)) = ∑ p ∈ Srem, g p
        rw [← Finset.sum_attach Srem g]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [g, hsplit.subset_left p.2, ↓reduceDIte]
        have hcon : ∀ e ∈ (C.tile p.1).wires,
            C₁.tileEval x₁ p.1 p.2 e = C.tileEval ceWireAssign p.1 (hsplit.subset_left p.2) e := by
          intro e he
          rw [WeightedCircuit.tileEval_of_mem C₁ x₁ p.2 he,
            WeightedCircuit.tileEval_of_mem C ceWireAssign (hsplit.subset_left p.2) he]
        exact (C.tile p.1).weight_congr _ _ hcon
      have hgpStar : g pStar = 0 := by
        simp only [g, hpStar_mem, ↓reduceDIte]
        have htileP : C.tile pStar = xing11RestrTile := by
          rw [qapCircuit_tile_of_some hm4 I₀ hpStar_tag]; rfl
        rw [htileP]; rfl
      rw [hC, hC₁, ← Finset.insert_erase hpStar_mem,
        Finset.sum_insert (Finset.notMem_erase _ _), hgpStar, zero_add]
    rw [hwt_eq, ceWireAssign_weight]
  -- Verify `ceWireAssign` is invalid at `pStar`.
  have hinv : ¬ C.IsValidAssignment (G.wireAssignment (S₁ ∪ S₂)) := by
    rw [hSx, WeightedCircuit.isValidAssignment_iff]
    intro ⟨hvalid, _⟩
    have hv := hvalid pStar hpStar_mem
    have hr : Edge.right ∈ (C.tile pStar).wires := by
      rw [qapCircuit_tile_of_some hm4 I₀ hpStar_tag]; simp
    have hl : Edge.left ∈ (C.tile pStar).wires := by
      rw [qapCircuit_tile_of_some hm4 I₀ hpStar_tag]; simp
    have htileP : C.tile pStar = xing11RestrTile := by
      rw [qapCircuit_tile_of_some hm4 I₀ hpStar_tag]; rfl
    have hrel : C.tileEval ceWireAssign pStar hpStar_mem .right =
        C.tileEval ceWireAssign pStar hpStar_mem .left := by
      rw [htileP] at hv; exact hv.1
    rw [WeightedCircuit.tileEval_of_mem C ceWireAssign hpStar_mem hr,
      WeightedCircuit.tileEval_of_mem C ceWireAssign hpStar_mem hl] at hrel
    dsimp only [ceWireAssign, ceEdgeVal, pStar] at hrel
    exact absurd hrel (by decide)
  refine ⟨S₁ ∪ S₂, hSsub, hSind, hinv, ?_⟩
  have hSw' : G.circuitWeight δ (S₁ ∪ S₂) =
      (G.restrict Srem hSrem_sub).circuitWeight δ S₁ + G₂.circuitWeight δ S₂ -
        δ * ((boundaryLeft G hsplit).card : ℝ) := hSw
  rw [hSw', hS₁w, hS₂cw, hw₁_eq]
  have hkR : (k₁ : ℝ) + 10 - ((boundaryLeft G hsplit).card : ℝ) = (qapCompiledK hm4 I₀ : ℝ) := by
    exact_mod_cast hk_rel
  rw [← hkR]
  ring

/-- **Public disproof of Theorem 4.1's literal bound `δ > M` (`main.tex:752-755`)**:
On the concrete `5 × 5` symmetric, nonnegative, zero-diagonal QAP instance
`I₀ = qapCounterexampleInstance`, we have `M = qapWireWeightBound _ I₀ = 80`, yet for `δ = 81 > M`:
1. every MWIS `S` of `(qapCompiled _ I₀).graph` induces an **invalid** circuit assignment;
2. every MWIS `S` fails to decode to a valid reduced QAP matrix or a valid/optimal QAP permutation;
3. `qapGraphAssignment _ I₀` neither maps the set of MWIS into the set of optimal canonical QAP
   solutions (`¬ Set.MapsTo ...`) nor maps it surjectively onto them (`¬ Set.SurjOn ...`). -/
theorem thm_qap_reduction_literal_bound_disproof :
    let hm4 : 1 ≤ (4 : ℕ) := by decide
    let I₀ := qapCounterexampleInstance
    let G := qapCompiled hm4 I₀
    qapWireWeightBound hm4 I₀ < (81 : ℝ) ∧
    (∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight 81) S →
      ¬ (qapCircuit hm4 I₀).IsValidAssignment (G.graphWireAssignment S)) ∧
    (∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight 81) S →
      ¬ IsOptimalCBOP (canonicalQAPCBOP I₀) (qapGraphAssignment hm4 I₀ S)) ∧
    ¬ Set.MapsTo (qapGraphAssignment hm4 I₀)
        {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight 81) S}
        {a : Fin 5 × Fin 5 → Bool | IsOptimalCBOP (canonicalQAPCBOP I₀) a} ∧
    ¬ Set.SurjOn (qapGraphAssignment hm4 I₀)
        {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight 81) S}
        {a : Fin 5 × Fin 5 → Bool | IsOptimalCBOP (canonicalQAPCBOP I₀) a} := by
  classical
  have hm4 : 1 ≤ (4 : ℕ) := by decide
  let I₀ := qapCounterexampleInstance
  let G := qapCompiled hm4 I₀
  have hM80 : qapWireWeightBound hm4 I₀ = 80 := qapWireWeightBound_counterexample
  have hMlt : qapWireWeightBound hm4 I₀ < (81 : ℝ) := by linarith
  -- Lift the broken witness `S'` into `Finset G.vertexSet`.
  obtain ⟨S'0, hS'0sub, hS'0ind, _, hS'0w⟩ :=
    exists_broken_indepSet_counterexample (δ := 81) (by norm_num)
  let S' : Finset G.vertexSet := Finset.univ.filter fun v : G.vertexSet ↦ v.1 ∈ S'0
  have hS'map : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S'0 := by
    ext v
    simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hv ↦ ⟨⟨v, hS'0sub hv⟩, hv, rfl⟩⟩
  have hS'ind : G.graph.IsIndepSet (S' : Set G.vertexSet) := by
    rw [G.isIndepSet_graph_iff, hS'map]; exact hS'0ind
  have hS'w : subsetWeight (G.graphWeight 81) S' =
      ((qapCompiledK hm4 I₀ : ℝ) - 1) * 81 - 110 := by
    rw [G.subsetWeight_graphWeight, hS'map,
      ← G.circuitWeight_eq_subsetWeight_of_closed (qapCircuit_isClosed hm4 I₀) 81 S'0, hS'0w]
  -- Any independent set `S` decoding to a valid reduced QAP matrix has weight `< w(S')`.
  have hvalid_lt : ∀ S : Finset G.vertexSet,
      G.graph.IsIndepSet (S : Set G.vertexSet) →
      IsValidReducedQAP (qapExtract hm4 I₀ (G.graphWireAssignment S)) →
      subsetWeight (G.graphWeight 81) S < subsetWeight (G.graphWeight 81) S' := by
    intro S hSind hbreduced
    let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTsub : T ⊆ G.vertexSet := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    have hTind : kingGraph.IsIndepSet (T : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff S).mp hSind
    let b := qapExtract hm4 I₀ (G.wireAssignment T)
    have hb_eq : b = qapExtract hm4 I₀ (G.graphWireAssignment S) := by
      simp [b, CompiledCircuit.graphWireAssignment_eq, T]
    have hb_valid : IsValidReducedQAP b := hb_eq ▸ hbreduced
    obtain ⟨π, hπ_eq, _⟩ := exists_unique_perm_of_isValidReducedQAP hb_valid
    have hbw_le : reducedQAPWeight I₀ b ≤ -192 := by
      rw [← hπ_eq]; exact reducedQAPWeight_counterexample_le π
    have hdecomp := qapCompiled_circuitWeight_eq_deficit_add_bias hm4 I₀ 81 hTsub hTind
    let Changed := Finset.univ.filter fun xi : Fin 4 × Fin 4 ↦
      1 ≤ qapWireDef hm4 I₀ T xi ∨
      b xi ≠ qapLocalWVal hm4 I₀ T ((4 : ℤ), qapRow 4 xi.1 xi.2) .right
    have hbias : (∑ p ∈ qapCells hm4, qapTileBias hm4 I₀ T p) - reducedQAPWeight I₀ b ≤
        (Changed.card : ℝ) * 80 := by
      have h0 := sum_qapTileBias_sub_reducedQAPWeight_le hm4 I₀ hTind b
      rw [hM80] at h0
      exact h0
    have hChanged_sub : Changed ⊆ Finset.univ.filter fun xi : Fin 4 × Fin 4 ↦
        1 ≤ qapWireDef hm4 I₀ T xi := by
      intro xi hxi
      have hcond := (Finset.mem_filter.mp hxi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ xi, ?_⟩
      by_contra hlt
      have hwd0 : qapWireDef hm4 I₀ T xi = 0 := by omega
      have hne : b xi ≠ qapLocalWVal hm4 I₀ T ((4 : ℤ), qapRow 4 xi.1 xi.2) .right :=
        hcond.resolve_left hlt
      have htop := (qapLocalWVal_eq_colM_of_wireDef_zero hm4 I₀ T xi.1 xi.2 hwd0).1
      have hcl := qapClassify_varBias hm4 xi.1 xi.2
      have hp : (qapCol 4 xi.1 xi.2, qapTopRow 4) ∈ (qapCircuit hm4 I₀).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have hbe : Edge.bottom ∈ ((qapCircuit hm4 I₀).tile
          (qapCol 4 xi.1 xi.2, qapTopRow 4)).wires := by
        rw [qapCircuit_tile_of_some hm4 I₀ hcl]; simp
      have hbeq : b xi = qapLocalWVal hm4 I₀ T (qapCol 4 xi.1 xi.2, qapTopRow 4) .bottom := by
        rcases xi with ⟨x, i⟩
        dsimp only [b]
        rw [qapExtract_apply, qapLocalWVal_eq]
        exact wireAssignment_eq_localWireAssign G hp hbe T
      exact hne (hbeq.trans htop)
    have hChanged_le_def : Changed.card ≤ qapTotalDeficit hm4 I₀ T := by
      have hfive := qapDeficit_five_bucket_le hm4 I₀ hTind
      calc Changed.card
          ≤ (Finset.univ.filter fun xi : Fin 4 × Fin 4 ↦ 1 ≤ qapWireDef hm4 I₀ T xi).card :=
              Finset.card_le_card hChanged_sub
        _ = ∑ _xi ∈ Finset.univ.filter (fun xi : Fin 4 × Fin 4 ↦ 1 ≤ qapWireDef hm4 I₀ T xi),
              1 := by simp
        _ ≤ ∑ xi ∈ Finset.univ.filter (fun xi : Fin 4 × Fin 4 ↦ 1 ≤ qapWireDef hm4 I₀ T xi),
              qapWireDef hm4 I₀ T xi :=
            Finset.sum_le_sum fun xi hxi ↦ (Finset.mem_filter.mp hxi).2
        _ ≤ ∑ xi : Fin 4 × Fin 4, qapWireDef hm4 I₀ T xi :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ qapTotalDeficit hm4 I₀ T := by omega
    have hChR : (Changed.card : ℝ) ≤ (qapTotalDeficit hm4 I₀ T : ℝ) := by
      exact_mod_cast hChanged_le_def
    have hSw_eq : subsetWeight (G.graphWeight 81) S = G.circuitWeight 81 T := by
      rw [G.subsetWeight_graphWeight,
        ← G.circuitWeight_eq_subsetWeight_of_closed (qapCircuit_isClosed hm4 I₀) 81 T]
    rw [hSw_eq, hS'w, hdecomp]
    have hdef0 : (0 : ℝ) ≤ (qapTotalDeficit hm4 I₀ T : ℝ) := Nat.cast_nonneg _
    linarith
  have hno_valid : ∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight 81) S →
      ¬ (qapCircuit hm4 I₀).IsValidAssignment (G.graphWireAssignment S) := by
    intro S hSmwis hval
    have hred := qapExtract_valid hm4 I₀ hval
    have hlt := hvalid_lt S (isMWIS_iff.mp hSmwis).1 hred
    have hge := (isMWIS_iff.mp hSmwis).2 S' hS'ind
    linarith
  have hno_opt : ∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight 81) S →
      ¬ IsOptimalCBOP (canonicalQAPCBOP I₀) (qapGraphAssignment hm4 I₀ S) := by
    intro S hSmwis hopt
    have hmem := (isOptimalCBOP_iff.mp hopt).1
    obtain ⟨π, hπeq, _⟩ := exists_perm_of_mem_canonicalQAPCBOP hmem
    have hred_eq : qapExtract hm4 I₀ (G.graphWireAssignment S) = restrictPerm π := by
      ext ⟨x, i⟩
      have hval := congrFun hπeq (x.castSucc, i.castSucc)
      simpa [qapGraphAssignment_apply, extendReducedBool_castSucc, restrictPerm_apply,
        permToAssignment_apply] using hval.symm
    have hred : IsValidReducedQAP (qapExtract hm4 I₀ (G.graphWireAssignment S)) :=
      hred_eq ▸ restrictPerm_valid π
    have hlt := hvalid_lt S (isMWIS_iff.mp hSmwis).1 hred
    have hge := (isMWIS_iff.mp hSmwis).2 S' hS'ind
    linarith
  have hnot_maps : ¬ Set.MapsTo (qapGraphAssignment hm4 I₀)
      {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight 81) S}
      {a : Fin 5 × Fin 5 → Bool | IsOptimalCBOP (canonicalQAPCBOP I₀) a} := by
    intro hmaps
    obtain ⟨S_mwis, hSmwis⟩ := exists_isMWIS G.graph (G.graphWeight 81)
    exact hno_opt S_mwis hSmwis (hmaps hSmwis)
  have hnot_surj : ¬ Set.SurjOn (qapGraphAssignment hm4 I₀)
      {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight 81) S}
      {a : Fin 5 × Fin 5 → Bool | IsOptimalCBOP (canonicalQAPCBOP I₀) a} := by
    intro hsurj
    obtain ⟨πOpt, hπOpt⟩ := exists_isOptimalQAP I₀
    have haOpt : IsOptimalCBOP (canonicalQAPCBOP I₀) (permToAssignment πOpt) :=
      (isOptimalCBOP_canonicalQAPCBOP_iff I₀ πOpt).mpr hπOpt
    obtain ⟨S_mwis, hSmwis, hSeq⟩ := hsurj haOpt
    exact hno_opt S_mwis hSmwis (hSeq.symm ▸ haOpt)
  exact ⟨hMlt, hno_valid, hno_opt, hnot_maps, hnot_surj⟩

/-! ### Unconditional Joint Non-Vacuity Witnesses for Repaired Theorem 4.1 -/

/-- Non-degenerate `2 × 2` QAP instance (`m = 1`, `M = 6`, unique optimum `Equiv.refl (Fin 2)` with
cost `11 < 17`). -/
@[expose]
def witness2x2Instance : QAPInstance 2 where
  flow x y := if x = 0 ∧ y = 1 then 2 else if x = 1 ∧ y = 0 then 5 else 0
  dist i j := if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then 1 else 0

/-- Joint non-vacuity witness for `qap_reduction_perm_correspondence` on a non-degenerate `2 × 2`
QAP instance (`m = 1`, `M = 6`, `δ = 13 > 2 * 6`). -/
theorem qap_reduction_witness_2x2 :
    let hm1 : 1 ≤ (1 : ℕ) := by decide
    let I := witness2x2Instance
    IsUnitDiskGraph (qapCompiled hm1 I).graph ∧
    qapWireWeightBound hm1 I = 6 ∧
    2 * qapWireWeightBound hm1 I < (13 : ℝ) ∧
    IsOptimalQAP I (Equiv.refl (Fin 2)) ∧
    qapCost I (Equiv.refl (Fin 2)) < qapCost I (Equiv.swap 0 1) ∧
    ∃ S : Finset (qapCompiled hm1 I).vertexSet,
      IsMWIS (qapCompiled hm1 I).graph ((qapCompiled hm1 I).graphWeight 13) S ∧
      qapGraphAssignment hm1 I S = permToAssignment (Equiv.refl (Fin 2)) := by
  have hm1 : 1 ≤ (1 : ℕ) := by decide
  let I := witness2x2Instance
  have hww0 : qapWireWeight I 0 0 = 6 := by
    rw [qapWireWeight_eq_abs_add_sum]
    have hfilt : Finset.univ.filter (fun y : Fin 1 ↦ y ≠ 0) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, add_zero, reducedLinearWeight_eq_sum]
    simp only [reducedFlow_eq_sub, reducedDist_eq_sub]
    unfold I witness2x2Instance
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.last]
    norm_num
  have hM : qapWireWeightBound hm1 I = 6 := by
    apply le_antisymm
    · rw [qapWireWeightBound_eq_sup']
      refine Finset.sup'_le _ _ fun xi _ ↦ ?_
      have hxi : xi = (0, 0) := by ext <;> omega
      rw [hxi]; exact hww0.le
    · rw [← hww0]; exact qapWireWeight_le_bound hm1 I 0 0
  have hcost_id : qapCost I (Equiv.refl (Fin 2)) = 11 := by
    rw [qapCost_eq_sum]
    dsimp [I, witness2x2Instance]
    norm_num [Fin.sum_univ_two]
  have hcost_sw : qapCost I (Equiv.swap 0 1) = 17 := by
    rw [qapCost_eq_sum]
    dsimp [I, witness2x2Instance]
    norm_num [Fin.sum_univ_two]
  have hopt : IsOptimalQAP I (Equiv.refl (Fin 2)) := by
    rw [isOptimalQAP_iff]
    intro σ
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne; omega
      have hσ : σ = Equiv.refl (Fin 2) := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [hσ]
    · have h0' : σ 0 = 1 := by omega
      have h1' : σ 1 = 0 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0'] at hne; omega
      have hσ : σ = Equiv.swap 0 1 := by
        ext x; fin_cases x <;> simp [h0', h1']
      rw [hσ, hcost_id, hcost_sw]; norm_num
  have hδ : 2 * qapWireWeightBound hm1 I < (13 : ℝ) := by linarith
  obtain ⟨hudg, _, hsurj⟩ := qap_reduction_perm_correspondence hm1 I hδ
  obtain ⟨S, hSMWIS, hSeq⟩ := hsurj (Equiv.refl (Fin 2)) hopt
  exact ⟨hudg, hM, hδ, hopt, by linarith, ⟨S, hSMWIS, hSeq⟩⟩

/-- Integer flow matrix for `witness3x3Instance`. -/
@[expose]
def witness3x3FlowZ : Fin 3 → Fin 3 → ℤ
  | 0, 1 | 1, 0 => 1 | 0, 2 | 2, 0 => 3 | 1, 2 | 2, 1 => 2 | _, _ => 0

/-- Integer distance matrix for `witness3x3Instance`. -/
@[expose]
def witness3x3DistZ : Fin 3 → Fin 3 → ℤ
  | 0, 1 | 1, 0 => 4 | 0, 2 | 2, 0 => 1 | 1, 2 | 2, 1 => 2 | _, _ => 0

/-- Symmetric, nonnegative, zero-diagonal `3 × 3` QAP instance (`m = 2`, `M = 12`, unique optimum
`Equiv.refl (Fin 3)` with cost `22`). -/
@[expose]
def witness3x3Instance : QAPInstance 3 where
  flow x y := (witness3x3FlowZ x y : ℝ)
  dist i j := (witness3x3DistZ i j : ℝ)

private def wit3CostZ (a b c : Fin 3) : ℤ :=
  let f : Fin 3 → Fin 3 := fun x ↦ match x with | 0 => a | 1 => b | 2 => c
  ∑ x : Fin 3, ∑ y : Fin 3, witness3x3FlowZ x y * witness3x3DistZ (f x) (f y)

private theorem wit3CostZ_ge :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → 22 ≤ wit3CostZ a b c := by decide

/-- Joint non-vacuity witness for `qap_reduction_perm_correspondence` on a symmetric, nonnegative,
zero-diagonal `3 × 3` QAP instance (`m = 2`, `M = 12`, `δ = 25 > 2 * 12`). -/
theorem qap_reduction_witness_3x3 :
    let hm2 : 1 ≤ (2 : ℕ) := by decide
    let I := witness3x3Instance
    IsUnitDiskGraph (qapCompiled hm2 I).graph ∧
    qapWireWeightBound hm2 I = 12 ∧
    2 * qapWireWeightBound hm2 I < (25 : ℝ) ∧
    IsOptimalQAP I (Equiv.refl (Fin 3)) ∧
    qapCost I (Equiv.refl (Fin 3)) < qapCost I (Equiv.swap 0 1) ∧
    ∃ S : Finset (qapCompiled hm2 I).vertexSet,
      IsMWIS (qapCompiled hm2 I).graph ((qapCompiled hm2 I).graphWeight 25) S ∧
      qapGraphAssignment hm2 I S = permToAssignment (Equiv.refl (Fin 3)) := by
  have hm2 : 1 ≤ (2 : ℕ) := by decide
  let I := witness3x3Instance
  have hM : qapWireWeightBound hm2 I = 12 := by
    let rfZ : Fin 3 → Fin 3 → ℤ := fun x y ↦
      witness3x3FlowZ x y - witness3x3FlowZ x 2 - witness3x3FlowZ 2 y + witness3x3FlowZ 2 2
    let rdZ : Fin 3 → Fin 3 → ℤ := fun i j ↦
      witness3x3DistZ i j - witness3x3DistZ i 2 - witness3x3DistZ 2 j + witness3x3DistZ 2 2
    have hrf : ∀ x y : Fin 3, reducedFlow I x y = (rfZ x y : ℝ) := fun x y ↦ by
      rw [reducedFlow_eq_sub]; unfold I witness3x3Instance; dsimp only [rfZ, Fin.last]; push_cast
      rfl
    have hrd : ∀ i j : Fin 3, reducedDist I i j = (rdZ i j : ℝ) := fun i j ↦ by
      rw [reducedDist_eq_sub]; unfold I witness3x3Instance; dsimp only [rdZ, Fin.last]; push_cast
      rfl
    let w1Z : Fin 2 → Fin 2 → ℤ := fun x i ↦
      -rfZ x.castSucc x.castSucc * rdZ i.castSucc i.castSucc +
      ∑ k : Fin 3,
        (rfZ x.castSucc k * rdZ i.castSucc k -
          (witness3x3FlowZ x.castSucc k - witness3x3FlowZ 2 k) *
            (witness3x3DistZ i.castSucc k - witness3x3DistZ 2 k) +
         rfZ k x.castSucc * rdZ k i.castSucc -
          (witness3x3FlowZ k x.castSucc - witness3x3FlowZ k 2) *
            (witness3x3DistZ k i.castSucc - witness3x3DistZ k 2))
    let w2Z : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ := fun x i y j ↦
      -(rfZ x.castSucc y.castSucc * rdZ i.castSucc j.castSucc +
        rfZ y.castSucc x.castSucc * rdZ j.castSucc i.castSucc)
    let wwZ : Fin 2 → Fin 2 → ℤ := fun x i ↦
      |w1Z x i| +
        ∑ y ∈ Finset.univ.filter (fun y : Fin 2 ↦ y ≠ x),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≠ i), |w2Z x i y j|
    have hww_eq : ∀ x i : Fin 2, qapWireWeight I x i = (wwZ x i : ℝ) := fun x i ↦ by
      rw [qapWireWeight_eq_abs_add_sum, reducedLinearWeight_eq_sum]
      simp only [reducedQuadWeight_eq_neg, hrf, hrd]
      dsimp only [wwZ, w1Z, w2Z, I, witness3x3Instance, Fin.last]
      push_cast; rfl
    have hleZ : ∀ x i : Fin 2, wwZ x i ≤ 12 := by decide
    have hhit : wwZ 0 0 = 12 := by decide
    apply le_antisymm
    · rw [qapWireWeightBound_eq_sup']
      refine Finset.sup'_le _ _ fun xi _ ↦ ?_
      change qapWireWeight I xi.1 xi.2 ≤ 12
      rw [hww_eq]; exact_mod_cast hleZ xi.1 xi.2
    · have h := qapWireWeight_le_bound hm2 I 0 0
      rw [hww_eq, hhit] at h; simpa using h
  have hcost_eq : ∀ π : Equiv.Perm (Fin 3),
      qapCost I π = (wit3CostZ (π 0) (π 1) (π 2) : ℝ) := by
    intro π
    have hf : ∀ x : Fin 3, (match x with | 0 => π 0 | 1 => π 1 | 2 => π 2) = π x := by
      intro x; fin_cases x <;> rfl
    rw [qapCost_eq_sum]
    dsimp only [wit3CostZ, I, witness3x3Instance]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hf x, hf y]
  have hcost_id : qapCost I (Equiv.refl (Fin 3)) = 22 := by
    rw [hcost_eq]; exact_mod_cast (by decide : wit3CostZ 0 1 2 = 22)
  have hcost_sw : qapCost I (Equiv.swap 0 1) = 24 := by
    rw [hcost_eq]; exact_mod_cast (by decide : wit3CostZ 1 0 2 = 24)
  have hopt : IsOptimalQAP I (Equiv.refl (Fin 3)) := by
    rw [isOptimalQAP_iff]; intro σ
    rw [hcost_id, hcost_eq]
    have hge := wit3CostZ_ge (σ 0) (σ 1) (σ 2)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    exact_mod_cast hge
  have hδ : 2 * qapWireWeightBound hm2 I < (25 : ℝ) := by linarith
  obtain ⟨hudg, _, hsurj⟩ := qap_reduction_perm_correspondence hm2 I hδ
  obtain ⟨S, hSMWIS, hSeq⟩ := hsurj (Equiv.refl (Fin 3)) hopt
  exact ⟨hudg, hM, hδ, hopt, by linarith, ⟨S, hSMWIS, hSeq⟩⟩

/-- Contrasting witness on the same `5 × 5` instance `qapCounterexampleInstance`: while `δ = 81 > M`
fails (`thm_qap_reduction_literal_bound_disproof`), the repaired bound `δ = 161 > 2 * M = 160`
succeeds and yields a full MWIS–QAP correspondence. -/
theorem qap_counterexample_repaired_witness :
    let hm4 : 1 ≤ (4 : ℕ) := by decide
    let I₀ := qapCounterexampleInstance
    2 * qapWireWeightBound hm4 I₀ < (161 : ℝ) ∧
    (∀ S : Finset (qapCompiled hm4 I₀).vertexSet,
      IsMWIS (qapCompiled hm4 I₀).graph ((qapCompiled hm4 I₀).graphWeight 161) S →
      ∃! π : Equiv.Perm (Fin 5),
        permToAssignment π = qapGraphAssignment hm4 I₀ S ∧ IsOptimalQAP I₀ π) := by
  have hm4 : 1 ≤ (4 : ℕ) := by decide
  have hδ : 2 * qapWireWeightBound hm4 qapCounterexampleInstance < (161 : ℝ) := by
    rw [qapWireWeightBound_counterexample]; norm_num
  exact ⟨hδ, (qap_reduction_perm_correspondence hm4 qapCounterexampleInstance hδ).2.1⟩

end Papers.arxiv_2505_00182

end
