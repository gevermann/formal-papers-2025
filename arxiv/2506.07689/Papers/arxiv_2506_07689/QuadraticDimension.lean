module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Papers.arxiv_2506_07689.CanonicalForms
public import Papers.arxiv_2506_07689.OrbitStructure
public import Papers.arxiv_2506_07689.RankOneRightHandSide

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Homogeneous Quadratic Solution Sets $X^2 + a_0 I = O$ and Branch Classification

This module formalizes the first part of Section 4 of Vitalij A. Chatyrko and Alexandre Karassev,
*"Simple polynomial equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`, 2025-06-09):
the general homogeneous quadratic solution set `quadScalarSolSet`, completing-the-square reduction
to `a₁ = 0`, the planar branch domains `quadBranchDomain` of covering dimension `2`, the explicit
branch parametrizations `quadBranchPlus` and `quadBranchMinus`, and Lemma 4.1 (`lem_3`) giving the
three-way classification `(A)` ($a_0 < 0$), `(B)` ($a_0 = 0$), and `(C)` ($a_0 > 0$),
noncompactness, Lebesgue covering dimension `2`, and pairwise non-homeomorphism across cases
`(A)`, `(B)`, and `(C)`.

## Main declarations

* `quadScalarSolSet`, `isClosed_quadScalarSolSet`, `quadScalarSolSetShiftHomeomorph`: homogeneous
  quadratic solution sets $\{X \in M_2(\mathbb{R}) \mid X^2 + a_1 X + a_0 I = O\}$ and the
  completing-the-square homeomorphism reducing `(a₁, a₀)` to `(0, -a₁ ^ 2 / 4 + a₀)`.
* `quadBranchDomain`, `isClosed_quadBranchDomain`, `coveringDim_quadBranchDomain`: planar branch
  domains $\{(b, c) \in \mathbb{R}^2 \mid b c \le -\alpha\}$ and proof that they have covering
  dimension `2`.
* `quadBranchPlus`, `quadBranchMinus`, `quadBranchPlusSet`, `quadBranchMinusSet`,
  `quadBranchPlusHomeomorph`, `quadBranchMinusHomeomorph`, `coveringDim_quadBranchPlusSet`,
  `coveringDim_quadBranchMinusSet`: trace-zero branch parametrizations, closedness, homeomorphism
  to `quadBranchDomain`, and covering dimension `2`.
* `quadScalarSolSet_zero_eq_of_lt`, `quadScalarSolSet_zero_eq_zero`,
  `quadScalarSolSet_zero_eq_of_pos`, `not_isCompact_quadScalarSolSet_zero`,
  `coveringDim_quadScalarSolSet_zero`: explicit branch decompositions, noncompactness, and
  covering dimension `2` for $X^2 + a_0 I = O$.
* `exists_isOpen_singleton_quadScalarSolSet_zero_of_lt`,
  `not_connectedSpace_quadScalarSolSet_zero_of_lt`, `pathConnectedSpace_quadScalarSolSet_zero_zero`,
  `connectedSpace_quadScalarSolSet_zero_zero`,
  `not_isOpen_singleton_quadScalarSolSet_zero_of_nonneg`,
  `not_connectedSpace_quadScalarSolSet_zero_of_pos`,
  `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_zero`,
  `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_pos`,
  `isEmpty_homeomorph_quadScalarSolSet_zero_of_zero_pos`: isolated-point and connectedness
  invariants showing cases `(A)`, `(B)`, and `(C)` are pairwise non-homeomorphic.

## Source correspondence

* Section 4, equations `(5)`–`(7)` (lines 295–388): `quadScalarSolSet`,
  `quadScalarSolSetShiftHomeomorph`.
* Lemma 4.1 (`\label{lem_3}`, lines 298–364): `quadBranchDomain`, `coveringDim_quadBranchDomain`,
  `quadBranchPlus`, `quadBranchMinus`, `quadBranchPlusSet`, `quadBranchMinusSet`,
  `quadScalarSolSet_zero_eq_of_lt`, `quadScalarSolSet_zero_eq_zero`,
  `quadScalarSolSet_zero_eq_of_pos`, `not_isCompact_quadScalarSolSet_zero`,
  `coveringDim_quadScalarSolSet_zero`, `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_zero`,
  `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_pos`,
  `isEmpty_homeomorph_quadScalarSolSet_zero_of_zero_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

open TopologicalSpace

/-! ### Homogeneous quadratic solution sets and branch domains -/

section QuadraticBranches

/-- The homogeneous quadratic solution set $\{X \in M_2(\mathbb{R}) \mid X^2 + a_1 X + a_0 I = 0\}$.
-/
def quadScalarSolSet (a₁ a₀ : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  quadScalarRhsSolSet a₁ a₀ 0

/-- Unfolding identity for `quadScalarSolSet`. -/
theorem quadScalarSolSet_def (a₁ a₀ : ℝ) :
    quadScalarSolSet a₁ a₀ = {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 + a₁ • X + a₀ • 1 = 0} := rfl

@[simp, grind =]
theorem mem_quadScalarSolSet_iff {a₁ a₀ : ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ} :
    X ∈ quadScalarSolSet a₁ a₀ ↔
      X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := Iff.rfl

/-- `quadScalarSolSet a₁ a₀` equals `scalarPolySolSet (X ^ 2 + C a₁ * X + C a₀)`. -/
theorem quadScalarSolSet_eq_scalarPolySolSet (a₁ a₀ : ℝ) :
    quadScalarSolSet a₁ a₀ =
      scalarPolySolSet (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) :=
  quadScalarRhsSolSet_eq_scalarPolyRhsSolSet a₁ a₀ 0

/-- Every homogeneous quadratic solution set `quadScalarSolSet a₁ a₀` is closed. -/
theorem isClosed_quadScalarSolSet (a₁ a₀ : ℝ) : IsClosed (quadScalarSolSet a₁ a₀) := by
  rw [quadScalarSolSet_eq_scalarPolySolSet]; exact isClosed_scalarPolySolSet _

/-- Completing the square gives a homeomorphism between `quadScalarSolSet a₁ a₀` and
`quadScalarSolSet 0 (-a₁ ^ 2 / 4 + a₀)`. -/
noncomputable def quadScalarSolSetShiftHomeomorph (a₁ a₀ : ℝ) :
    ↥(quadScalarSolSet a₁ a₀) ≃ₜ ↥(quadScalarSolSet 0 (-a₁ ^ 2 / 4 + a₀)) where
  toEquiv := quadScalarRhsSolSetShiftEquiv a₁ a₀ 0
  continuous_toFun :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.sub continuous_const).subtype_mk _

@[simp]
theorem quadScalarSolSetShiftHomeomorph_apply (a₁ a₀ : ℝ) (X : ↥(quadScalarSolSet a₁ a₀)) :
    (quadScalarSolSetShiftHomeomorph a₁ a₀ X).1 =
      X.1 + (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp]
theorem quadScalarSolSetShiftHomeomorph_symm_apply (a₁ a₀ : ℝ)
    (Y : ↥(quadScalarSolSet 0 (-a₁ ^ 2 / 4 + a₀))) :
    ((quadScalarSolSetShiftHomeomorph a₁ a₀).symm Y).1 =
      Y.1 - (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- The planar parameter region $\{(b, c) \in \mathbb{R}^2 \mid b c \le -\alpha\}$. -/
def quadBranchDomain (α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 * p.2 ≤ -α}

/-- Unfolding identity for `quadBranchDomain`. -/
theorem quadBranchDomain_def (α : ℝ) :
    quadBranchDomain α = {p : ℝ × ℝ | p.1 * p.2 ≤ -α} := rfl

@[simp, grind =]
theorem mem_quadBranchDomain_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ quadBranchDomain α ↔ p.1 * p.2 ≤ -α := Iff.rfl

/-- `quadBranchDomain α` is closed in `ℝ × ℝ`. -/
theorem isClosed_quadBranchDomain (α : ℝ) : IsClosed (quadBranchDomain α) :=
  isClosed_le (continuous_fst.mul continuous_snd) continuous_const

/-- The parameter domain `quadBranchDomain α` has Lebesgue covering dimension `2`. -/
theorem coveringDim_quadBranchDomain (α : ℝ) : coveringDim ↥(quadBranchDomain α) = 2 := by
  let eProd : ℝ × ℝ ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
  have hle : coveringDim ↥(quadBranchDomain α) ≤ 2 := by
    refine (isClosed_quadBranchDomain α).coveringDim_le.trans ?_
    rw [eProd.coveringDim_congr, coveringDim_pi_real]
    norm_num
  let box : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 : ℝ) 2 ∧ p.2 ∈ Set.Icc (-|α| - 1) (-|α|)}
  have hbox_closed : IsClosed box :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)
  have hbox_sub : box ⊆ quadBranchDomain α := fun p hp ↦ by
    rw [mem_quadBranchDomain_iff]
    nlinarith [hp.1.1, hp.2.2, abs_nonneg α, le_abs_self α]
  have hbox_mem :
      ∀ t : Set.Icc (0 : Fin 2 → ℝ) 1, (1 + t.1 0, (-|α| - 1) + t.1 1) ∈ box := fun t ↦ by
    have ht0 := t.2.1 0; have ht1 := t.2.1 1
    have hs0 := t.2.2 0; have hs1 := t.2.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at ht0 ht1 hs0 hs1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let eBox : Set.Icc (0 : Fin 2 → ℝ) 1 ≃ₜ box :=
    { toFun := fun t ↦ ⟨(1 + t.1 0, (-|α| - 1) + t.1 1), hbox_mem t⟩
      invFun := fun p ↦
        ⟨![p.1.1 - 1, p.1.2 - (-|α| - 1)],
          fun i ↦ by fin_cases i <;> simp <;> linarith [p.2.1.1, p.2.2.1],
          fun i ↦ by fin_cases i <;> simp <;> linarith [p.2.1.2, p.2.2.2]⟩
      left_inv := fun t ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp
      right_inv := fun p ↦ Subtype.ext <| Prod.ext (by simp) (by simp)
      continuous_toFun :=
        ((continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)).prodMk
          (continuous_const.add ((continuous_apply 1).comp continuous_subtype_val))).subtype_mk
          hbox_mem
      continuous_invFun := (continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_fst.comp continuous_subtype_val).sub continuous_const
        · exact (continuous_snd.comp continuous_subtype_val).sub continuous_const).subtype_mk _ }
  have hnot : ¬ HasCoveringDimLT ↥(quadBranchDomain α) 2 := fun hlt ↦
    not_hasCoveringDimLT_unitCube_pi 2
      ((eBox.hasCoveringDimLT 2).mpr (hbox_closed.hasCoveringDimLT_of_subset hbox_sub hlt))
  exact coveringDim_eq 2 (coveringDim_le_iff.mp hle) hnot

/-- Upper trace-zero branch parametrization
`(b, c) ↦ matTwo (√(-α - bc)) b c (-√(-α - bc))` for `X ^ 2 + α • 1 = 0`. -/
noncomputable def quadBranchPlus (α : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matTwo (Real.sqrt (-α - p.1 * p.2)) p.1 p.2 (-Real.sqrt (-α - p.1 * p.2))

/-- Lower trace-zero branch parametrization
`(b, c) ↦ matTwo (-√(-α - bc)) b c (√(-α - bc))` for `X ^ 2 + α • 1 = 0`. -/
noncomputable def quadBranchMinus (α : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matTwo (-Real.sqrt (-α - p.1 * p.2)) p.1 p.2 (Real.sqrt (-α - p.1 * p.2))

/-- Unfolding identity for `quadBranchPlus`. -/
theorem quadBranchPlus_def (α : ℝ) (p : ℝ × ℝ) :
    quadBranchPlus α p =
      matTwo (Real.sqrt (-α - p.1 * p.2)) p.1 p.2 (-Real.sqrt (-α - p.1 * p.2)) := rfl

/-- Unfolding identity for `quadBranchMinus`. -/
theorem quadBranchMinus_def (α : ℝ) (p : ℝ × ℝ) :
    quadBranchMinus α p =
      matTwo (-Real.sqrt (-α - p.1 * p.2)) p.1 p.2 (Real.sqrt (-α - p.1 * p.2)) := rfl

@[simp]
theorem quadBranchPlus_zero_one (α : ℝ) (p : ℝ × ℝ) : quadBranchPlus α p 0 1 = p.1 := rfl

@[simp]
theorem quadBranchPlus_one_zero (α : ℝ) (p : ℝ × ℝ) : quadBranchPlus α p 1 0 = p.2 := rfl

@[simp]
theorem quadBranchMinus_zero_one (α : ℝ) (p : ℝ × ℝ) : quadBranchMinus α p 0 1 = p.1 := rfl

@[simp]
theorem quadBranchMinus_one_zero (α : ℝ) (p : ℝ × ℝ) : quadBranchMinus α p 1 0 = p.2 := rfl

/-- `quadBranchPlus α` is continuous on `ℝ × ℝ`. -/
theorem continuous_quadBranchPlus (α : ℝ) : Continuous (quadBranchPlus α) := by
  have hsq : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (-α - p.1 * p.2) :=
    (continuous_const.sub (continuous_fst.mul continuous_snd)).sqrt
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    [exact hsq; exact continuous_fst; exact continuous_snd; exact hsq.neg]

/-- `quadBranchMinus α` is continuous on `ℝ × ℝ`. -/
theorem continuous_quadBranchMinus (α : ℝ) : Continuous (quadBranchMinus α) := by
  have hsq : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (-α - p.1 * p.2) :=
    (continuous_const.sub (continuous_fst.mul continuous_snd)).sqrt
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    [exact hsq.neg; exact continuous_fst; exact continuous_snd; exact hsq]

/-- For `(b, c) ∈ quadBranchDomain α`, `quadBranchPlus α (b, c)` solves `X ^ 2 + α • 1 = 0`. -/
theorem quadBranchPlus_mem {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ quadBranchDomain α) :
    quadBranchPlus α p ∈ quadScalarSolSet 0 α := by
  have hnn : 0 ≤ -α - p.1 * p.2 := sub_nonneg.mpr hp
  have hsq : Real.sqrt (-α - p.1 * p.2) ^ 2 = -α - p.1 * p.2 := Real.sq_sqrt hnn
  rw [mem_quadScalarSolSet_iff, zero_smul, add_zero, quadBranchPlus_def, sq_matTwo,
    one_eq_matTwo, smul_matTwo, add_matTwo, matTwo_eq_zero_iff]
  refine ⟨?_, by ring_nf, by ring_nf, ?_⟩ <;> simp only [smul_eq_mul, mul_one] <;> linarith [hsq]

/-- For `(b, c) ∈ quadBranchDomain α`, `quadBranchMinus α (b, c)` solves `X ^ 2 + α • 1 = 0`. -/
theorem quadBranchMinus_mem {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ quadBranchDomain α) :
    quadBranchMinus α p ∈ quadScalarSolSet 0 α := by
  have hnn : 0 ≤ -α - p.1 * p.2 := sub_nonneg.mpr hp
  have hsq : Real.sqrt (-α - p.1 * p.2) ^ 2 = -α - p.1 * p.2 := Real.sq_sqrt hnn
  rw [mem_quadScalarSolSet_iff, zero_smul, add_zero, quadBranchMinus_def, sq_matTwo,
    one_eq_matTwo, smul_matTwo, add_matTwo, matTwo_eq_zero_iff]
  refine ⟨?_, by ring_nf, by ring_nf, ?_⟩ <;> simp only [smul_eq_mul, mul_one] <;> linarith [hsq]

/-- Image of `quadBranchDomain α` under `quadBranchPlus α`. -/
noncomputable def quadBranchPlusSet (α : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  quadBranchPlus α '' quadBranchDomain α

/-- Image of `quadBranchDomain α` under `quadBranchMinus α`. -/
noncomputable def quadBranchMinusSet (α : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  quadBranchMinus α '' quadBranchDomain α

/-- Unfolding identity for `quadBranchPlusSet`. -/
theorem quadBranchPlusSet_def (α : ℝ) :
    quadBranchPlusSet α = quadBranchPlus α '' quadBranchDomain α := rfl

/-- Unfolding identity for `quadBranchMinusSet`. -/
theorem quadBranchMinusSet_def (α : ℝ) :
    quadBranchMinusSet α = quadBranchMinus α '' quadBranchDomain α := rfl

/-- `quadBranchPlusSet α` is closed in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isClosed_quadBranchPlusSet (α : ℝ) : IsClosed (quadBranchPlusSet α) := by
  have heq : quadBranchPlusSet α =
      {X : Matrix (Fin 2) (Fin 2) ℝ |
        X 0 1 * X 1 0 ≤ -α ∧ X = quadBranchPlus α (X 0 1, X 1 0)} := by
    ext X
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, hX⟩; exact ⟨(X 0 1, X 1 0), hp, hX.symm⟩
  rw [heq]
  have hcont : Continuous fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ (X 0 1, X 1 0) :=
    (continuous_id.matrix_elem 0 1).prodMk (continuous_id.matrix_elem 1 0)
  exact (isClosed_le ((continuous_id.matrix_elem 0 1).mul (continuous_id.matrix_elem 1 0))
    continuous_const).inter (isClosed_eq continuous_id ((continuous_quadBranchPlus α).comp hcont))

/-- `quadBranchMinusSet α` is closed in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isClosed_quadBranchMinusSet (α : ℝ) : IsClosed (quadBranchMinusSet α) := by
  have heq : quadBranchMinusSet α =
      {X : Matrix (Fin 2) (Fin 2) ℝ |
        X 0 1 * X 1 0 ≤ -α ∧ X = quadBranchMinus α (X 0 1, X 1 0)} := by
    ext X
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, hX⟩; exact ⟨(X 0 1, X 1 0), hp, hX.symm⟩
  rw [heq]
  have hcont : Continuous fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ (X 0 1, X 1 0) :=
    (continuous_id.matrix_elem 0 1).prodMk (continuous_id.matrix_elem 1 0)
  exact (isClosed_le ((continuous_id.matrix_elem 0 1).mul (continuous_id.matrix_elem 1 0))
    continuous_const).inter (isClosed_eq continuous_id ((continuous_quadBranchMinus α).comp hcont))

/-- Canonical homeomorphism between `quadBranchDomain α` and `quadBranchPlusSet α`. -/
noncomputable def quadBranchPlusHomeomorph (α : ℝ) :
    ↥(quadBranchDomain α) ≃ₜ ↥(quadBranchPlusSet α) where
  toFun p := ⟨quadBranchPlus α p.1, p.1, p.2, rfl⟩
  invFun X := ⟨(X.1 0 1, X.1 1 0), by
    rcases X.2 with ⟨p, hp, hX⟩; simpa [← hX] using hp⟩
  left_inv p := Subtype.ext (Prod.ext rfl rfl)
  right_inv X := Subtype.ext (by rcases X.2 with ⟨p, _, hX⟩; simp [← hX])
  continuous_toFun :=
    ((continuous_quadBranchPlus α).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_subtype_val.matrix_elem 0 1).prodMk
      (continuous_subtype_val.matrix_elem 1 0))).subtype_mk _

/-- Canonical homeomorphism between `quadBranchDomain α` and `quadBranchMinusSet α`. -/
noncomputable def quadBranchMinusHomeomorph (α : ℝ) :
    ↥(quadBranchDomain α) ≃ₜ ↥(quadBranchMinusSet α) where
  toFun p := ⟨quadBranchMinus α p.1, p.1, p.2, rfl⟩
  invFun X := ⟨(X.1 0 1, X.1 1 0), by
    rcases X.2 with ⟨p, hp, hX⟩; simpa [← hX] using hp⟩
  left_inv p := Subtype.ext (Prod.ext rfl rfl)
  right_inv X := Subtype.ext (by rcases X.2 with ⟨p, _, hX⟩; simp [← hX])
  continuous_toFun :=
    ((continuous_quadBranchMinus α).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_subtype_val.matrix_elem 0 1).prodMk
      (continuous_subtype_val.matrix_elem 1 0))).subtype_mk _

/-- The upper quadratic branch `quadBranchPlusSet α` has covering dimension `2`. -/
theorem coveringDim_quadBranchPlusSet (α : ℝ) : coveringDim ↥(quadBranchPlusSet α) = 2 := by
  rw [← (quadBranchPlusHomeomorph α).coveringDim_congr, coveringDim_quadBranchDomain]

/-- The lower quadratic branch `quadBranchMinusSet α` has covering dimension `2`. -/
theorem coveringDim_quadBranchMinusSet (α : ℝ) : coveringDim ↥(quadBranchMinusSet α) = 2 := by
  rw [← (quadBranchMinusHomeomorph α).coveringDim_congr, coveringDim_quadBranchDomain]

end QuadraticBranches

/-! ### Solution sets of $X^2 + a_0 I = O$, noncompactness, and topological classification -/

section HomogeneousZeroLinearCoeff

private theorem quadScalarSolSet_zero_eq_branches (a₀ : ℝ) :
    quadScalarSolSet 0 a₀ =
      (if a₀ < 0 then
          {matTwo (Real.sqrt (-a₀)) 0 0 (Real.sqrt (-a₀)),
            matTwo (-Real.sqrt (-a₀)) 0 0 (-Real.sqrt (-a₀))}
        else ∅) ∪
        quadBranchPlusSet a₀ ∪ quadBranchMinusSet a₀ := by
  ext X
  constructor
  · intro hX
    rw [mem_quadScalarSolSet_iff, zero_smul, add_zero, sq_fin_two, one_eq_matTwo, smul_matTwo,
      add_matTwo, matTwo_eq_zero_iff] at hX
    rcases hX with ⟨h00, h01, h10, h11⟩
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h00 h01 h10 h11
    by_cases htr : X 0 0 + X 1 1 = 0
    · have hd : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right htr
      have hsq : X 0 0 ^ 2 = -a₀ - X 0 1 * X 1 0 := by linarith
      have hnn : 0 ≤ -a₀ - X 0 1 * X 1 0 := hsq ▸ sq_nonneg (X 0 0)
      have hp : (X 0 1, X 1 0) ∈ quadBranchDomain a₀ := by
        rw [mem_quadBranchDomain_iff]; linarith
      rcases eq_or_eq_neg_of_sq_eq_sq (X 0 0) (Real.sqrt (-a₀ - X 0 1 * X 1 0))
          (by rw [hsq, Real.sq_sqrt hnn]) with ha | ha
      · exact .inl (.inr ⟨(X 0 1, X 1 0), hp,
          ext_fin_two ha.symm rfl rfl (by simp [quadBranchPlus_def, hd, ha])⟩)
      · exact .inr ⟨(X 0 1, X 1 0), hp,
          ext_fin_two ha.symm rfl rfl (by simp [quadBranchMinus_def, hd, ha])⟩
    · have hb : X 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right htr
      have hc : X 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
      rw [hb, zero_mul, add_zero] at h00
      rw [hc, mul_zero, zero_add] at h11
      have hneg : a₀ < 0 := by
        rcases lt_or_ge a₀ 0 with hlt | hge
        · exact hlt
        · have ha0 : X 0 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (X 0 0)])
          have hd0 : X 1 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (X 1 1)])
          exact absurd (by simp [ha0, hd0]) htr
      have hsq : X 0 0 ^ 2 = Real.sqrt (-a₀) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      have hsqd : X 1 1 ^ 2 = Real.sqrt (-a₀) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      refine Or.inl (Or.inl ?_)
      simp only [hneg, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with ha | ha <;>
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsqd with hd | hd
      · exact .inl (ext_fin_two ha hb hc hd)
      · exact absurd (by linarith) htr
      · exact absurd (by linarith) htr
      · exact .inr (ext_fin_two ha hb hc hd)
  · rintro ((h0 | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · by_cases hneg : a₀ < 0
      · simp only [hneg, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
        have hsq : Real.sqrt (-a₀) ^ 2 = -a₀ := Real.sq_sqrt (by linarith)
        rcases h0 with rfl | rfl <;>
          (rw [mem_quadScalarSolSet_iff, zero_smul, add_zero, sq_matTwo, one_eq_matTwo,
            smul_matTwo, add_matTwo, matTwo_eq_zero_iff]
           exact ⟨by simp [smul_eq_mul, hsq], by simp, by simp, by simp [smul_eq_mul, hsq]⟩)
      · simp [hneg] at h0
    · exact quadBranchPlus_mem hp
    · exact quadBranchMinus_mem hp

/-- Explicit three-branch decomposition `(A)` for $X^2 + a_0 I = O$ when $a_0 < 0$. -/
theorem quadScalarSolSet_zero_eq_of_lt {a₀ : ℝ} (ha₀ : a₀ < 0) :
    quadScalarSolSet 0 a₀ =
      {matTwo (Real.sqrt |a₀|) 0 0 (Real.sqrt |a₀|),
        matTwo (-Real.sqrt |a₀|) 0 0 (-Real.sqrt |a₀|)} ∪
        ((fun p : ℝ × ℝ ↦
            matTwo (Real.sqrt (|a₀| - p.1 * p.2)) p.1 p.2 (-Real.sqrt (|a₀| - p.1 * p.2))) ''
          {p : ℝ × ℝ | p.1 * p.2 ≤ |a₀|}) ∪
        ((fun p : ℝ × ℝ ↦
            matTwo (-Real.sqrt (|a₀| - p.1 * p.2)) p.1 p.2 (Real.sqrt (|a₀| - p.1 * p.2))) ''
          {p : ℝ × ℝ | p.1 * p.2 ≤ |a₀|}) := by
  have habs : |a₀| = -a₀ := abs_of_neg ha₀
  rw [quadScalarSolSet_zero_eq_branches]
  simp only [ha₀, ↓reduceIte, quadBranchPlusSet_def, quadBranchMinusSet_def,
    funext (quadBranchPlus_def a₀), funext (quadBranchMinus_def a₀), quadBranchDomain_def, habs]

/-- Explicit two-branch decomposition `(B)` for $X^2 = O$ ($a_0 = 0$). -/
theorem quadScalarSolSet_zero_eq_zero :
    quadScalarSolSet 0 0 =
      ((fun p : ℝ × ℝ ↦
          matTwo (Real.sqrt (-p.1 * p.2)) p.1 p.2 (-Real.sqrt (-p.1 * p.2))) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ 0}) ∪
      ((fun p : ℝ × ℝ ↦
          matTwo (-Real.sqrt (-p.1 * p.2)) p.1 p.2 (Real.sqrt (-p.1 * p.2))) ''
        {p : ℝ × ℝ | p.1 * p.2 ≤ 0}) := by
  rw [quadScalarSolSet_zero_eq_branches]
  simp only [lt_irrefl, ↓reduceIte, Set.empty_union, quadBranchPlusSet_def, quadBranchMinusSet_def,
    funext (quadBranchPlus_def 0), funext (quadBranchMinus_def 0), quadBranchDomain_def, neg_zero,
    zero_sub, neg_mul]

/-- Explicit two-branch decomposition `(C)` for $X^2 + a_0 I = O$ when $a_0 > 0$. -/
theorem quadScalarSolSet_zero_eq_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) :
    quadScalarSolSet 0 a₀ = quadBranchPlusSet a₀ ∪ quadBranchMinusSet a₀ := by
  rw [quadScalarSolSet_zero_eq_branches]
  simp only [not_lt.mpr ha₀.le, ↓reduceIte, Set.empty_union]

/-- Every solution set `quadScalarSolSet 0 a₀` is noncompact. -/
theorem not_isCompact_quadScalarSolSet_zero (a₀ : ℝ) : ¬ IsCompact (quadScalarSolSet 0 a₀) := by
  intro hcomp
  have hbdd : Bornology.IsBounded ((fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) ''
      quadScalarSolSet 0 a₀) :=
    (hcomp.image (continuous_id.matrix_elem 0 1)).isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let p : ℝ × ℝ := ((n : ℝ) + 1, -(|a₀| + 1))
  have hp : p ∈ quadBranchDomain a₀ := by
    rw [mem_quadBranchDomain_iff]; dsimp [p]
    nlinarith [abs_nonneg a₀, le_abs_self a₀, Nat.cast_nonneg (α := ℝ) n]
  have hmem := hR ⟨quadBranchPlus a₀ p, quadBranchPlus_mem hp, rfl⟩
  dsimp only [p] at hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, quadBranchPlus_zero_one] at hmem
  rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hmem
  linarith

/-- For every `a₀ : ℝ`, `quadScalarSolSet 0 a₀` has Lebesgue covering dimension `2`. -/
theorem coveringDim_quadScalarSolSet_zero (a₀ : ℝ) :
    coveringDim ↥(quadScalarSolSet 0 a₀) = 2 := by
  have hplus_sub : quadBranchPlusSet a₀ ⊆ quadScalarSolSet 0 a₀ := by
    rintro _ ⟨p, hp, rfl⟩; exact quadBranchPlus_mem hp
  have hminus_sub : quadBranchMinusSet a₀ ⊆ quadScalarSolSet 0 a₀ := by
    rintro _ ⟨p, hp, rfl⟩; exact quadBranchMinus_mem hp
  have hlow : ¬ HasCoveringDimLT ↥(quadScalarSolSet 0 a₀) 2 := fun hlt ↦ by
    have h2 : coveringDim ↥(quadBranchPlusSet a₀) < 2 :=
      coveringDim_lt_iff.mpr ((isClosed_quadBranchPlusSet a₀).hasCoveringDimLT_of_subset
        hplus_sub hlt)
    rw [coveringDim_quadBranchPlusSet] at h2; exact lt_irrefl _ h2
  have hplus_le :
      HasCoveringDimLE (Subtype.val ⁻¹' quadBranchPlusSet a₀ : Set ↥(quadScalarSolSet 0 a₀)) 2 :=
    coveringDim_le_iff.mp <| by
      change coveringDim ↥(Subtype.val ⁻¹' quadBranchPlusSet a₀ :
        Set ↥(quadScalarSolSet 0 a₀)) ≤ 2
      rw [(Set.subtypePreimageHomeomorph hplus_sub).coveringDim_congr,
        coveringDim_quadBranchPlusSet]
  have hminus_le :
      HasCoveringDimLE (Subtype.val ⁻¹' quadBranchMinusSet a₀ : Set ↥(quadScalarSolSet 0 a₀)) 2 :=
    coveringDim_le_iff.mp <| by
      change coveringDim ↥(Subtype.val ⁻¹' quadBranchMinusSet a₀ :
        Set ↥(quadScalarSolSet 0 a₀)) ≤ 2
      rw [(Set.subtypePreimageHomeomorph hminus_sub).coveringDim_congr,
        coveringDim_quadBranchMinusSet]
  have hup : HasCoveringDimLE ↥(quadScalarSolSet 0 a₀) 2 := by
    by_cases ha₀ : a₀ < 0
    · let S0 : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
        {matTwo (Real.sqrt (-a₀)) 0 0 (Real.sqrt (-a₀)),
          matTwo (-Real.sqrt (-a₀)) 0 0 (-Real.sqrt (-a₀))}
      have h0_sub : S0 ⊆ quadScalarSolSet 0 a₀ := fun X hX ↦ by
        rw [quadScalarSolSet_zero_eq_branches]
        simp only [ha₀, ↓reduceIte]
        exact .inl (.inl hX)
      let F : Fin 3 → Set ↥(quadScalarSolSet 0 a₀) :=
        ![Subtype.val ⁻¹' S0, Subtype.val ⁻¹' quadBranchPlusSet a₀,
          Subtype.val ⁻¹' quadBranchMinusSet a₀]
      have hFc : ∀ i, IsClosed (F i) := fun i ↦ by
        fin_cases i
        · exact ((Set.finite_singleton _).insert _).isClosed.preimage continuous_subtype_val
        · exact (isClosed_quadBranchPlusSet a₀).preimage continuous_subtype_val
        · exact (isClosed_quadBranchMinusSet a₀).preimage continuous_subtype_val
      have hFcov : (⋃ i, F i) = Set.univ := by
        apply Set.eq_univ_of_forall; intro ⟨X, hX⟩
        rw [quadScalarSolSet_zero_eq_branches] at hX
        simp only [ha₀, ↓reduceIte] at hX
        rcases hX with (hX0 | hXp) | hXm
        · exact Set.mem_iUnion.mpr ⟨0, hX0⟩
        · exact Set.mem_iUnion.mpr ⟨1, hXp⟩
        · exact Set.mem_iUnion.mpr ⟨2, hXm⟩
      refine hasCoveringDimLE_of_finite_closed_cover hFc hFcov fun i ↦ ?_
      fin_cases i
      · have h0d : coveringDim ↥(F 0) = 0 := by
          change coveringDim ↥(Subtype.val ⁻¹' S0) = 0
          rw [(Set.subtypePreimageHomeomorph h0_sub).coveringDim_congr]
          have : Nonempty ↥S0 := ⟨⟨_, .inl rfl⟩⟩
          have : Finite ↥S0 := (Set.finite_singleton _).insert _
          exact coveringDim_eq_zero_of_finite_of_t1Space _
        exact coveringDim_le_iff.mp (h0d.le.trans (by norm_num))
      · exact hplus_le
      · exact hminus_le
    · let F : Fin 2 → Set ↥(quadScalarSolSet 0 a₀) :=
        ![Subtype.val ⁻¹' quadBranchPlusSet a₀, Subtype.val ⁻¹' quadBranchMinusSet a₀]
      have hFc : ∀ i, IsClosed (F i) := fun i ↦ by
        fin_cases i
        · exact (isClosed_quadBranchPlusSet a₀).preimage continuous_subtype_val
        · exact (isClosed_quadBranchMinusSet a₀).preimage continuous_subtype_val
      have hFcov : (⋃ i, F i) = Set.univ := by
        apply Set.eq_univ_of_forall; intro ⟨X, hX⟩
        rw [quadScalarSolSet_zero_eq_branches] at hX
        simp only [ha₀, ↓reduceIte, Set.empty_union] at hX
        rcases hX with hXp | hXm
        · exact Set.mem_iUnion.mpr ⟨0, hXp⟩
        · exact Set.mem_iUnion.mpr ⟨1, hXm⟩
      refine hasCoveringDimLE_of_finite_closed_cover hFc hFcov fun i ↦ ?_
      fin_cases i
      · exact hplus_le
      · exact hminus_le
  exact coveringDim_eq 2 hup hlow

private theorem trace_quadBranchPlus (α : ℝ) (p : ℝ × ℝ) :
    (quadBranchPlus α p).trace = 0 := by
  rw [quadBranchPlus_def, trace_matTwo]; ring

private theorem trace_quadBranchMinus (α : ℝ) (p : ℝ × ℝ) :
    (quadBranchMinus α p).trace = 0 := by
  rw [quadBranchMinus_def, trace_matTwo]; ring

/-- When `a₀ < 0`, the scalar solution `√|a₀| • 1` is an isolated point in `quadScalarSolSet 0 a₀`.
-/
theorem exists_isOpen_singleton_quadScalarSolSet_zero_of_lt {a₀ : ℝ} (ha₀ : a₀ < 0) :
    ∃ x : ↥(quadScalarSolSet 0 a₀), IsOpen ({x} : Set ↥(quadScalarSolSet 0 a₀)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := matTwo (Real.sqrt (-a₀)) 0 0 (Real.sqrt (-a₀))
  have hM_mem : M ∈ quadScalarSolSet 0 a₀ := by
    rw [quadScalarSolSet_zero_eq_branches]
    simp only [ha₀, ↓reduceIte]
    exact .inl (.inl (.inl rfl))
  refine ⟨⟨M, hM_mem⟩, ?_⟩
  have hpos : 0 < Real.sqrt (-a₀) := Real.sqrt_pos.mpr (by linarith)
  have hsing : ({⟨M, hM_mem⟩} : Set ↥(quadScalarSolSet 0 a₀)) =
      {x | Real.sqrt (-a₀) < x.1.trace} := by
    ext ⟨X, hX⟩
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Subtype.ext_iff]
    constructor
    · rintro rfl; rw [trace_matTwo]; linarith
    · intro htr
      rw [quadScalarSolSet_zero_eq_branches] at hX
      simp only [ha₀, ↓reduceIte] at hX
      rcases hX with (hX0 | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩
      · rcases hX0 with rfl | rfl
        · rfl
        · rw [trace_matTwo] at htr; linarith
      · rw [trace_quadBranchPlus] at htr; linarith
      · rw [trace_quadBranchMinus] at htr; linarith
  rw [hsing]
  exact isOpen_lt continuous_const (Continuous.matrix_trace continuous_subtype_val)

/-- When `a₀ < 0`, `quadScalarSolSet 0 a₀` is not connected. -/
theorem not_connectedSpace_quadScalarSolSet_zero_of_lt {a₀ : ℝ} (ha₀ : a₀ < 0) :
    ¬ ConnectedSpace ↥(quadScalarSolSet 0 a₀) := by
  intro hconn
  obtain ⟨x, hx_open⟩ := exists_isOpen_singleton_quadScalarSolSet_zero_of_lt ha₀
  have hx_clopen : IsClopen ({x} : Set ↥(quadScalarSolSet 0 a₀)) := ⟨isClosed_singleton, hx_open⟩
  have huniv : ({x} : Set ↥(quadScalarSolSet 0 a₀)) = Set.univ :=
    hx_clopen.eq_univ (Set.singleton_nonempty x)
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := matTwo (Real.sqrt (-a₀)) 0 0 (Real.sqrt (-a₀))
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := matTwo (-Real.sqrt (-a₀)) 0 0 (-Real.sqrt (-a₀))
  have hM₁ : M₁ ∈ quadScalarSolSet 0 a₀ := by
    rw [quadScalarSolSet_zero_eq_branches]
    simp only [ha₀, ↓reduceIte]
    exact .inl (.inl (.inl rfl))
  have hM₂ : M₂ ∈ quadScalarSolSet 0 a₀ := by
    rw [quadScalarSolSet_zero_eq_branches]
    simp only [ha₀, ↓reduceIte]
    exact .inl (.inl (.inr rfl))
  have heq₁ : (⟨M₁, hM₁⟩ : ↥(quadScalarSolSet 0 a₀)) = x := by
    rw [← Set.mem_singleton_iff, huniv]; exact Set.mem_univ _
  have heq₂ : (⟨M₂, hM₂⟩ : ↥(quadScalarSolSet 0 a₀)) = x := by
    rw [← Set.mem_singleton_iff, huniv]; exact Set.mem_univ _
  have hM_eq := congr_arg (fun y : ↥(quadScalarSolSet 0 a₀) ↦ y.1 0 0) (heq₁.trans heq₂.symm)
  have hpos : 0 < Real.sqrt (-a₀) := Real.sqrt_pos.mpr (by linarith)
  dsimp [M₁, M₂] at hM_eq
  linarith

/-- For $a_0 = 0$, the nilpotent variety `quadScalarSolSet 0 0` is path-connected. -/
theorem pathConnectedSpace_quadScalarSolSet_zero_zero :
    PathConnectedSpace ↥(quadScalarSolSet 0 0) := by
  have h0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ quadScalarSolSet 0 0 := by
    rw [mem_quadScalarSolSet_iff]; simp
  let base : ↥(quadScalarSolSet 0 0) := ⟨0, h0_mem⟩
  have hjoin : ∀ x : ↥(quadScalarSolSet 0 0), Joined base x := by
    intro ⟨X, hX⟩
    rw [quadScalarSolSet_zero_eq_branches] at hX
    simp only [lt_irrefl, ↓reduceIte, Set.empty_union] at hX
    rcases hX with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine ⟨{
        toFun := fun t ↦ ⟨quadBranchPlus 0 ((t : ℝ) * p.1, (t : ℝ) * p.2),
          quadBranchPlus_mem (by
            rw [mem_quadBranchDomain_iff, neg_zero]
            have hp0 : p.1 * p.2 ≤ 0 := by simpa using hp
            dsimp only
            rw [mul_mul_mul_comm]
            exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hp0)⟩
        continuous_toFun := ((continuous_quadBranchPlus 0).comp
          ((continuous_subtype_val.mul continuous_const).prodMk
            (continuous_subtype_val.mul continuous_const))).subtype_mk _
        source' := Subtype.ext (by simp [quadBranchPlus_def, base, zero_eq_matTwo])
        target' := Subtype.ext (by simp) }⟩
    · refine ⟨{
        toFun := fun t ↦ ⟨quadBranchMinus 0 ((t : ℝ) * p.1, (t : ℝ) * p.2),
          quadBranchMinus_mem (by
            rw [mem_quadBranchDomain_iff, neg_zero]
            have hp0 : p.1 * p.2 ≤ 0 := by simpa using hp
            dsimp only
            rw [mul_mul_mul_comm]
            exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hp0)⟩
        continuous_toFun := ((continuous_quadBranchMinus 0).comp
          ((continuous_subtype_val.mul continuous_const).prodMk
            (continuous_subtype_val.mul continuous_const))).subtype_mk _
        source' := Subtype.ext (by simp [quadBranchMinus_def, base, zero_eq_matTwo])
        target' := Subtype.ext (by simp) }⟩
  exact pathConnectedSpace_iff_univ.mpr
    ⟨base, Set.mem_univ _, fun y _ ↦ joinedIn_univ.mpr (hjoin y)⟩

/-- For $a_0 = 0$, `quadScalarSolSet 0 0` is connected. -/
theorem connectedSpace_quadScalarSolSet_zero_zero :
    ConnectedSpace ↥(quadScalarSolSet 0 0) :=
  let _ := pathConnectedSpace_quadScalarSolSet_zero_zero
  inferInstance

private theorem exists_curve_ne_of_mem_quadBranchDomain {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {p : ℝ × ℝ}
    (hp : p ∈ quadBranchDomain a₀) :
    ∃ q : ℝ → ℝ × ℝ, Continuous q ∧ q 0 = p ∧
      (∀ t : ℝ, 0 ≤ t → q t ∈ quadBranchDomain a₀) ∧
      (∀ t : ℝ, 0 < t → (q t).1 ≠ p.1 ∨ (q t).2 ≠ p.2) := by
  rw [mem_quadBranchDomain_iff] at hp
  by_cases hp2 : p.2 = 0
  · have ha0_eq : a₀ = 0 := by rw [hp2, mul_zero] at hp; linarith
    refine ⟨fun t ↦ (p.1 + t, 0), (continuous_const.add continuous_id).prodMk continuous_const,
      Prod.ext (add_zero _) hp2.symm, fun t _ ↦ ?_, fun t ht ↦ .inl (by linarith)⟩
    rw [mem_quadBranchDomain_iff, mul_zero, ha0_eq, neg_zero]
  · by_cases hp1 : p.1 = 0
    · have ha0_eq : a₀ = 0 := by rw [hp1, zero_mul] at hp; linarith
      refine ⟨fun t ↦ (if 0 ≤ p.2 then -t else t, p.2), ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ .inl ?_⟩
      · by_cases hsign : 0 ≤ p.2
        · simpa [hsign] using continuous_id.neg.prodMk continuous_const
        · simpa [hsign] using continuous_id.prodMk continuous_const
      · exact Prod.ext (by simp [hp1]) rfl
      · rw [mem_quadBranchDomain_iff, ha0_eq, neg_zero]
        split_ifs with hsign
        · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hsign
        · exact mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hsign)
      · rw [hp1]; split_ifs <;> linarith
    · refine ⟨fun t ↦ (p.1, (1 + t) * p.2),
        continuous_const.prodMk ((continuous_const.add continuous_id).mul continuous_const),
        Prod.ext rfl (by simp), fun t ht ↦ ?_, fun t ht ↦ .inr ?_⟩
      · rw [mem_quadBranchDomain_iff]
        have hmul : p.1 * p.2 ≤ 0 := hp.trans (neg_nonpos.mpr ha₀)
        nlinarith
      · intro heq
        have : t * p.2 = 0 := by linarith
        exact (mul_eq_zero.mp this).elim (fun ht0 ↦ ht.ne' ht0) hp2

private theorem not_isOpen_singleton_of_branch {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {x : ↥(quadScalarSolSet 0 a₀)} (hx_open : IsOpen ({x} : Set ↥(quadScalarSolSet 0 a₀)))
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hg_cont : Continuous g)
    (hg_mem : ∀ {p}, p ∈ quadBranchDomain a₀ → g p ∈ quadScalarSolSet 0 a₀)
    (hg01 : ∀ p, (g p) 0 1 = p.1) (hg10 : ∀ p, (g p) 1 0 = p.2)
    {p : ℝ × ℝ} (hp : p ∈ quadBranchDomain a₀) (hx_eq : g p = x.1) : False := by
  obtain ⟨U, hUo, hU_pre⟩ := isOpen_induced_iff.mp hx_open
  have hX_mem : x.1 ∈ U := by
    have : x ∈ ({x} : Set ↥(quadScalarSolSet 0 a₀)) := rfl
    rwa [← hU_pre] at this
  obtain ⟨q, hq_cont, hq0, hq_mem, hq_ne⟩ := exists_curve_ne_of_mem_quadBranchDomain ha₀ hp
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ g (q t)
  have hγ_cont : Continuous γ := hg_cont.comp hq_cont
  have hγ0 : γ 0 = x.1 := by dsimp [γ]; rw [hq0, hx_eq]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage hγ_cont) 0
    (by simpa [Set.mem_preimage, hγ0] using hX_mem)
  have hpt : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
  have hmem_sol : γ (δ / 2) ∈ quadScalarSolSet 0 a₀ :=
    hg_mem (hq_mem (δ / 2) (half_pos hδ_pos).le)
  have hmem_sing : (⟨γ (δ / 2), hmem_sol⟩ : ↥(quadScalarSolSet 0 a₀)) ∈
      ({x} : Set ↥(quadScalarSolSet 0 a₀)) := by
    rw [← hU_pre]; exact hball hpt
  have heq_mat : γ (δ / 2) = x.1 := congr_arg Subtype.val hmem_sing
  rw [← hx_eq] at heq_mat
  rcases hq_ne (δ / 2) (half_pos hδ_pos) with h01 | h10
  · exact h01 (by simpa [γ, hg01] using congr_fun₂ heq_mat 0 1)
  · exact h10 (by simpa [γ, hg10] using congr_fun₂ heq_mat 1 0)

/-- When `0 ≤ a₀`, `quadScalarSolSet 0 a₀` has no isolated points. -/
theorem not_isOpen_singleton_quadScalarSolSet_zero_of_nonneg {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (x : ↥(quadScalarSolSet 0 a₀)) :
    ¬ IsOpen ({x} : Set ↥(quadScalarSolSet 0 a₀)) := by
  intro hx_open
  rcases x with ⟨X, hx_cases⟩
  rw [quadScalarSolSet_zero_eq_branches] at hx_cases
  simp only [not_lt.mpr ha₀, ↓reduceIte, Set.empty_union] at hx_cases
  rcases hx_cases with ⟨p, hp, hx_eq⟩ | ⟨p, hp, hx_eq⟩
  · exact not_isOpen_singleton_of_branch ha₀ hx_open (quadBranchPlus a₀)
      (continuous_quadBranchPlus a₀) quadBranchPlus_mem (quadBranchPlus_zero_one a₀)
      (quadBranchPlus_one_zero a₀) hp hx_eq
  · exact not_isOpen_singleton_of_branch ha₀ hx_open (quadBranchMinus a₀)
      (continuous_quadBranchMinus a₀) quadBranchMinus_mem (quadBranchMinus_zero_one a₀)
      (quadBranchMinus_one_zero a₀) hp hx_eq

/-- When `0 < a₀`, `quadScalarSolSet 0 a₀` is disconnected (split by the sign of entry `(0, 1)`).
-/
theorem not_connectedSpace_quadScalarSolSet_zero_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ¬ ConnectedSpace ↥(quadScalarSolSet 0 a₀) := by
  intro hconn
  let U : Set ↥(quadScalarSolSet 0 a₀) := {x | 0 < x.1 0 1}
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.matrix_elem 0 1)
  have hUc : IsClosed U := by
    have heq : U = {x : ↥(quadScalarSolSet 0 a₀) | 0 ≤ x.1 0 1} := by
      ext ⟨X, hX⟩
      simp only [Set.mem_ofPred_eq, U]
      refine ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (Ne.symm ?_)⟩
      rw [quadScalarSolSet_zero_eq_of_pos ha₀] at hX
      rcases hX with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · intro hp0
        rw [mem_quadBranchDomain_iff] at hp
        simp only [quadBranchPlus_zero_one] at hp0
        rw [hp0, zero_mul] at hp
        linarith
      · intro hp0
        rw [mem_quadBranchDomain_iff] at hp
        simp only [quadBranchMinus_zero_one] at hp0
        rw [hp0, zero_mul] at hp
        linarith
    rw [heq]; exact isClosed_le continuous_const (continuous_subtype_val.matrix_elem 0 1)
  rcases isClopen_iff.mp ⟨hUc, hUo⟩ with h_empty | h_univ
  · have hxU : (⟨quadBranchPlus a₀ (1, -a₀),
        quadBranchPlus_mem (by rw [mem_quadBranchDomain_iff]; linarith)⟩ :
        ↥(quadScalarSolSet 0 a₀)) ∈ U := by
      simp [U]
    rw [h_empty] at hxU; exact hxU
  · have hx_neg : (⟨quadBranchPlus a₀ (-1, a₀),
        quadBranchPlus_mem (by rw [mem_quadBranchDomain_iff]; linarith)⟩ :
        ↥(quadScalarSolSet 0 a₀)) ∈ U := by
      rw [h_univ]; exact Set.mem_univ _
    simp [U] at hx_neg
    linarith

/-- Case `(A)` (`a < 0`) and Case `(B)` (`b = 0`) of $X^2 + a_0 I = O$ are not homeomorphic. -/
theorem isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_zero {a : ℝ} (ha : a < 0) :
    IsEmpty (↥(quadScalarSolSet 0 a) ≃ₜ ↥(quadScalarSolSet 0 0)) :=
  ⟨fun e ↦
    let _ := connectedSpace_quadScalarSolSet_zero_zero
    not_connectedSpace_quadScalarSolSet_zero_of_lt ha (e.connectedSpace_iff.mpr inferInstance)⟩

/-- Case `(A)` (`a < 0`) and Case `(C)` (`0 < b`) of $X^2 + a_0 I = O$ are not homeomorphic. -/
theorem isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    IsEmpty (↥(quadScalarSolSet 0 a) ≃ₜ ↥(quadScalarSolSet 0 b)) :=
  ⟨fun e ↦ by
    obtain ⟨x, hx_open⟩ := exists_isOpen_singleton_quadScalarSolSet_zero_of_lt ha
    have he : IsOpen ({e x} : Set ↥(quadScalarSolSet 0 b)) := by
      have hpre : (e.symm ⁻¹' ({x} : Set ↥(quadScalarSolSet 0 a))) = {e x} := by
        ext y; simp [e.symm_apply_eq]
      exact hpre ▸ hx_open.preimage e.symm.continuous
    exact not_isOpen_singleton_quadScalarSolSet_zero_of_nonneg hb.le (e x) he⟩

/-- Case `(B)` (`a = 0`) and Case `(C)` (`0 < b`) of $X^2 + a_0 I = O$ are not homeomorphic. -/
theorem isEmpty_homeomorph_quadScalarSolSet_zero_of_zero_pos {b : ℝ} (hb : 0 < b) :
    IsEmpty (↥(quadScalarSolSet 0 0) ≃ₜ ↥(quadScalarSolSet 0 b)) :=
  ⟨fun e ↦
    let _ := connectedSpace_quadScalarSolSet_zero_zero
    not_connectedSpace_quadScalarSolSet_zero_of_pos hb (e.connectedSpace_iff.mp inferInstance)⟩

end HomogeneousZeroLinearCoeff

end Papers.arxiv_2506_07689
