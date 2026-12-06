module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04043.IntervalBranchAndBound
public import Papers.arxiv_2504_04043.SequentialFeatureSwapping

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Concrete non-degenerate overdetermined regression witnesses and formal Lean counterexamples for
the source discrepancies identified in Singh and Sun (`arXiv:2504.04043v1`), carried out under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.witnessX`, `Papers.arxiv_2504_04043.witnessY`,
  `Papers.arxiv_2504_04043.witnessBetaHat`, `Papers.arxiv_2504_04043.witnessLb`,
  `Papers.arxiv_2504_04043.witnessUb`, `Papers.arxiv_2504_04043.witnessBetaStar`: concrete
  overdetermined full-rank regression instance (`4 × 3`, `k = 2`) with non-diagonal Gram matrix,
  adaptive box bounds containing `0` strictly in the interior, and distinct OLS and BSS minimizers.
- `Papers.arxiv_2504_04043.witness_joint_intended_domain`: joint verification of full column
  rank, Gram determinant invertibility, positive definiteness of `bssQ`, thin-QR and column-drop
  factorizations, `ibbRun` optimality under BFS and DFS in `≤ 3 ^ 3` steps, `sfsRun`
  termination in `≤ Nat.choose 3 2` steps, `IsBSSSol`/`IsCCQOMin` equivalence, and
  `synthCovMatrix 3` positive definiteness and determinant `13 / 125`.
- `Papers.arxiv_2504_04043.d2_counterexample`: concrete full-rank `p = 4, k = 2` counterexample
  showing `(D2, V)` holds on a feasible box containing the unique global minimizer.
- `Papers.arxiv_2504_04043.d3_counterexample`: concrete full-rank `p = 3, k = 1` counterexample
  showing `(D3, V)` holds on a feasible box where no feasible point attains the uncollapsed lower
  bound `lb f(V)`, while collapsing remaining flag-`1` coordinates to `0` restores attainment.
- `Papers.arxiv_2504_04043.dropCol_dim_note`,
  `Papers.arxiv_2504_04043.qr_transpose_counterexample`: dimension bound `p - 1 < n` on the
  column-drop thin-QR factor and concrete `6 × 2` full-rank standardized counterexample showing
  `Qᵀ * X = R` with orthonormal `Q` and upper-triangular `R` does not imply `X = Q * R` or
  `R⁻¹ *ᵥ (Qᵀ *ᵥ y) = multipleOlsEstimate X y`.
- `Papers.arxiv_2504_04043.thinQR_dropCol_box_counterexample`: concrete `4 × 3` zero-mean,
  unit-$\ell_2$-norm full-rank counterexample showing the Section 5.1 adaptive box need not contain
  the unconstrained reduced OLS estimator after dropping a column, so box-containment (`hbox`) is
  mathematically necessary in `subsetBoxMin_bss_erase_eq_olsObjective_dropCol`.

## Source correspondence

From `main.tex` (Sections 3, 4, and 5):

- Joint intended-domain witness across `IBB+`, `SFS`, thin-QR updates, adaptive initial box, and
  synthetic covariance: `witnessX`, `witnessY`, `witnessBetaHat`, `witnessLb`, `witnessUb`,
  `witnessBetaStar`, `witness_joint_intended_domain`.
- Subsection 3.3 and Algorithm `IBB+` deletion condition `(D2, V)`: `d2_counterexample`.
- Subsection 3.3 and Algorithm `IBB+` deletion condition `(D3, V)`: `d3_counterexample`.
- Subsection 4.2 thin-QR and column-drop update: `dropCol_dim_note`,
  `qr_transpose_counterexample`, `thinQR_dropCol_box_counterexample`.

## Formalization Notes

- Deletion condition `(D2, V)` (`p - k < #{i | V_i = [0, 0]}`): `d2_counterexample` constructs a
  full-rank `p = 4, k = 2` instance satisfying all standing assumptions (`Q.PosDef`, adaptive box
  with `lb i < 0 < ub i`) where `(D2, V)` holds on a branched box `V` that is completely feasible
  and contains the unique global minimizer `![0, 0, 0, 1]`.
- Deletion condition `(D3, V)` (`#{i | 0 ∉ V_i} = k`): `d3_counterexample` constructs a full-rank
  `p = 3, k = 1` instance where `(D3, V)` holds on a feasible box `V` with `lb f(V) = 0`, yet
  every `1`-sparse feasible point in `V` has objective `≥ 1`; collapsing remaining flag-`1`
  coordinates to `0` produces the tight feasible value `1` attained by `![1, 0, 0]`.
- Column-drop QR update dimension and `Qᵀ X = R` sufficiency: `dropCol_dim_note` verifies
  `p - 1 < n` for every full-rank `n × p` design matrix with `1 ≤ p`, so the column-drop factor
  must have size `n × (p - 1)` rather than `(p - 1) × (p - 1)`, and
  `qr_transpose_counterexample` gives a zero-mean unit-norm full-rank `6 × 2` matrix `X`,
  orthonormal-column `Q`, and upper-triangular `R` with `Qᵀ * X = R` yet `X ≠ Q * R` and
  `R⁻¹ *ᵥ (Qᵀ *ᵥ y) ≠ multipleOlsEstimate X y`.
- Column-drop box-constrained lower bound: `thinQR_dropCol_box_counterexample` constructs a
  zero-mean, unit-$\ell_2$-norm, full-rank `4 × 3` matrix `X` and adaptive initial box (`τ = 1`)
  where the reduced unconstrained OLS estimate after dropping column `2` lies outside the box,
  making its unconstrained residual norm squared `9 / 25` strictly smaller than `subsetBoxMin`
  (`≥ 2 / 5`) on the restricted box.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Helper Lemmas for Positive Definiteness and Matrix Witnesses -/

section Helpers

private lemma bssQ_posDef_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) : (bssQ X).PosDef := by
  have hgram : (ProbabilityTheory.gramMatrix X).PosDef :=
    (ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hX
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (bssQ_isSymm X)) fun v hv ↦ ?_
  rw [bssQ_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by norm_num) (hgram.dotProduct_mulVec_pos hv)

end Helpers

/-! ### 1. Concrete Non-Degenerate Intended-Domain Joint Witnesses -/

section IntendedDomainWitnesses

/-- Concrete non-diagonal overdetermined (`4 × 3`) design matrix for the intended-domain
regression witness. -/
def witnessX : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0]]

/-- Definitional unfolding of `witnessX`. -/
lemma witnessX_def :
    witnessX = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0]] := by
  simp [witnessX]

/-- Concrete response vector `![3, 2, 1, 4]` for the intended-domain regression witness. -/
def witnessY : Fin 4 → ℝ := ![3, 2, 1, 4]

/-- Definitional unfolding of `witnessY`. -/
lemma witnessY_def : witnessY = ![3, 2, 1, 4] := by
  simp [witnessY]

/-- Full-model ordinary least-squares estimator for `(witnessX, witnessY)`. -/
noncomputable def witnessBetaHat : Fin 3 → ℝ :=
  ProbabilityTheory.multipleOlsEstimate witnessX witnessY

/-- Definitional unfolding of `witnessBetaHat`. -/
lemma witnessBetaHat_def :
    witnessBetaHat = ProbabilityTheory.multipleOlsEstimate witnessX witnessY := by
  simp [witnessBetaHat]

/-- Adaptive box lower bound (`τ = 1`) around `witnessBetaHat`. -/
noncomputable def witnessLb : Fin 3 → ℝ := adaptiveBoxLb 1 witnessBetaHat

/-- Definitional unfolding of `witnessLb`. -/
lemma witnessLb_def : witnessLb = adaptiveBoxLb 1 witnessBetaHat := by
  simp [witnessLb]

/-- Adaptive box upper bound (`τ = 1`) around `witnessBetaHat`. -/
noncomputable def witnessUb : Fin 3 → ℝ := adaptiveBoxUb 1 witnessBetaHat

/-- Definitional unfolding of `witnessUb`. -/
lemma witnessUb_def : witnessUb = adaptiveBoxUb 1 witnessBetaHat := by
  simp [witnessUb]

/-- Exact `2`-sparse best-subset minimizer `![8 / 3, 5 / 3, 0]` for `(witnessX, witnessY)`. -/
noncomputable def witnessBetaStar : Fin 3 → ℝ := ![8 / 3, 5 / 3, 0]

/-- Definitional unfolding of `witnessBetaStar`. -/
lemma witnessBetaStar_def : witnessBetaStar = ![8 / 3, 5 / 3, 0] := by
  simp [witnessBetaStar]

/-- `witnessX.mulVec` is injective (full column rank). -/
theorem witnessX_mulVec_injective : Function.Injective witnessX.mulVec := by
  intro u v huv
  ext i
  fin_cases i
  · have h0 := congrFun huv 0
    simpa [witnessX_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
  · have h1 := congrFun huv 1
    simpa [witnessX_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
  · have h2 := congrFun huv 2
    simpa [witnessX_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2

/-- The Gram matrix of `witnessX` has invertible determinant. -/
theorem witnessX_isUnit_det_gramMatrix :
    IsUnit (ProbabilityTheory.gramMatrix witnessX).det :=
  (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective witnessX).mpr witnessX_mulVec_injective

/-- The BSS quadratic Hessian `bssQ witnessX` is positive semidefinite. -/
theorem witnessX_bssQ_posSemidef : (bssQ witnessX).PosSemidef :=
  bssQ_posSemidef witnessX

/-- The BSS quadratic Hessian `bssQ witnessX` is positive definite. -/
theorem witnessX_bssQ_posDef : (bssQ witnessX).PosDef :=
  bssQ_posDef_of_injective witnessX_mulVec_injective

/-- Closed-form value of `witnessBetaHat` as `![8 / 3, 5 / 3, 1]`. -/
theorem witnessBetaHat_eq : witnessBetaHat = ![8 / 3, 5 / 3, 1] := by
  symm
  rw [witnessBetaHat_def, ← isOLSSol_iff_eq_multipleOlsEstimate witnessX_mulVec_injective,
    isOLSSol_iff_normalEq]
  ext i
  fin_cases i <;>
    simp [ProbabilityTheory.gramMatrix_apply, witnessX_def, witnessY_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    norm_num

/-- `witnessBetaHat` is nonzero. -/
theorem witnessBetaHat_ne_zero : witnessBetaHat ≠ 0 := by
  intro h0
  have h2 := congrFun h0 2
  rw [witnessBetaHat_eq] at h2
  norm_num at h2

/-- The adaptive box `[witnessLb, witnessUb]` contains `0` strictly in its interior. -/
theorem witnessBox_strict_zero_mem : ∀ i, witnessLb i < 0 ∧ 0 < witnessUb i := by
  intro i
  rw [witnessLb_def, witnessUb_def]
  exact adaptiveBox_strict_zero_mem (by norm_num : (0 : ℝ) < 1) witnessBetaHat_ne_zero i

/-- Non-strict zero containment in `[witnessLb, witnessUb]`. -/
theorem witnessBox_zero_mem : ∀ i, witnessLb i ≤ 0 ∧ 0 ≤ witnessUb i :=
  fun i ↦ ⟨(witnessBox_strict_zero_mem i).1.le, (witnessBox_strict_zero_mem i).2.le⟩

/-- The full-model OLS estimator `witnessBetaHat` lies in the adaptive box. -/
theorem witnessBetaHat_mem_boxSet : witnessBetaHat ∈ boxSet witnessLb witnessUb := by
  rw [witnessLb_def, witnessUb_def]
  exact mem_adaptiveBox_self (by norm_num : (0 : ℝ) ≤ 1) witnessBetaHat

/-- Exact support cardinality `‖witnessBetaStar‖₀ = 2`. -/
theorem witnessBetaStar_l0Norm : l0Norm witnessBetaStar = 2 := by
  classical
  rw [l0Norm_def]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ witnessBetaStar i ≠ 0) = {0, 1} := by
    ext i
    fin_cases i <;> simp [witnessBetaStar_def]
  rw [hfilt]
  decide

/-- The `2`-sparse minimizer `witnessBetaStar` lies inside the adaptive box `[witnessLb,
witnessUb]`. -/
theorem witnessBetaStar_mem_boxSet : witnessBetaStar ∈ boxSet witnessLb witnessUb := by
  rw [mem_boxSet_iff]
  intro i
  have hhat := (mem_boxSet_iff witnessLb witnessUb witnessBetaHat).mp witnessBetaHat_mem_boxSet
  have h0 := witnessBox_zero_mem i
  fin_cases i
  · simpa [witnessBetaStar_def, witnessBetaHat_eq] using hhat 0
  · simpa [witnessBetaStar_def, witnessBetaHat_eq] using hhat 1
  · simpa [witnessBetaStar_def] using h0

private lemma olsObjective_witness_eval (β : Fin 3 → ℝ) :
    ProbabilityTheory.olsObjective witnessX witnessY β =
      (3 - β 0) ^ 2 + (2 - β 1) ^ 2 + (1 - β 2) ^ 2 + (4 - (β 0 + β 1)) ^ 2 := by
  rw [ProbabilityTheory.olsObjective_apply, Fin.sum_univ_four]
  simp [witnessX_def, witnessY_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma olsObjective_witness_eq_zero (β : Fin 3 → ℝ) (h0 : β 0 = 0) :
    ProbabilityTheory.olsObjective witnessX witnessY β =
      11 + 2 * (β 1 - 3) ^ 2 + (1 - β 2) ^ 2 := by
  rw [olsObjective_witness_eval, h0]
  ring

private lemma olsObjective_witness_eq_one (β : Fin 3 → ℝ) (h1 : β 1 = 0) :
    ProbabilityTheory.olsObjective witnessX witnessY β =
      9 / 2 + 2 * (β 0 - 7 / 2) ^ 2 + (1 - β 2) ^ 2 := by
  rw [olsObjective_witness_eval, h1]
  ring

private lemma olsObjective_witness_eq_two (β : Fin 3 → ℝ) (h2 : β 2 = 0) :
    ProbabilityTheory.olsObjective witnessX witnessY β =
      4 / 3 + (β 0 - 8 / 3) ^ 2 + (β 1 - 5 / 3) ^ 2 + ((β 0 - 8 / 3) + (β 1 - 5 / 3)) ^ 2 := by
  rw [olsObjective_witness_eval, h2]
  ring

private lemma exists_zero_coord_of_l0Norm_le_two {β : Fin 3 → ℝ} (hβ : l0Norm β ≤ 2) :
    β 0 = 0 ∨ β 1 = 0 ∨ β 2 = 0 := by
  classical
  by_contra hne
  push Not at hne
  have huniv : (Finset.univ.filter fun i : Fin 3 ↦ β i ≠ 0) = Finset.univ := by
    ext i
    fin_cases i <;> simp [hne.1, hne.2.1, hne.2.2]
  rw [l0Norm_def, huniv, Finset.card_univ, Fintype.card_fin] at hβ
  omega

/-- `witnessBetaStar` is the unique `2`-sparse best subset selection solution for
`(witnessX, witnessY)`. -/
theorem witnessBetaStar_unique_isBSSSol (β : Fin 3 → ℝ) :
    IsBSSSol witnessX witnessY 2 β ↔ β = witnessBetaStar := by
  have hstar_val : ProbabilityTheory.olsObjective witnessX witnessY witnessBetaStar = 4 / 3 := by
    rw [olsObjective_witness_eq_two witnessBetaStar (by simp [witnessBetaStar_def])]
    simp [witnessBetaStar_def]
  have hmin : ∀ γ : Fin 3 → ℝ, l0Norm γ ≤ 2 →
      4 / 3 ≤ ProbabilityTheory.olsObjective witnessX witnessY γ := by
    intro γ hγ
    rcases exists_zero_coord_of_l0Norm_le_two hγ with h0 | h1 | h2
    · rw [olsObjective_witness_eq_zero γ h0]
      nlinarith [sq_nonneg (γ 1 - 3), sq_nonneg (1 - γ 2)]
    · rw [olsObjective_witness_eq_one γ h1]
      nlinarith [sq_nonneg (γ 0 - 7 / 2), sq_nonneg (1 - γ 2)]
    · rw [olsObjective_witness_eq_two γ h2]
      nlinarith [sq_nonneg (γ 0 - 8 / 3), sq_nonneg (γ 1 - 5 / 3),
        sq_nonneg ((γ 0 - 8 / 3) + (γ 1 - 5 / 3))]
  constructor
  · intro hβ
    obtain ⟨hl0, hopt⟩ := (isBSSSol_def _ _ _ _).mp hβ
    rw [mem_bssFeasibleSet_iff] at hl0
    have hle : ProbabilityTheory.olsObjective witnessX witnessY β ≤ 4 / 3 := by
      rw [← hstar_val]
      exact hopt (by rw [mem_bssFeasibleSet_iff, witnessBetaStar_l0Norm])
    rcases exists_zero_coord_of_l0Norm_le_two hl0 with h0 | h1 | h2
    · rw [olsObjective_witness_eq_zero β h0] at hle
      exfalso
      nlinarith [sq_nonneg (β 1 - 3), sq_nonneg (1 - β 2)]
    · rw [olsObjective_witness_eq_one β h1] at hle
      exfalso
      nlinarith [sq_nonneg (β 0 - 7 / 2), sq_nonneg (1 - β 2)]
    · rw [olsObjective_witness_eq_two β h2] at hle
      have hsq0 : (β 0 - 8 / 3) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (β 1 - 5 / 3), sq_nonneg ((β 0 - 8 / 3) + (β 1 - 5 / 3))]
      have hsq1 : (β 1 - 5 / 3) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (β 0 - 8 / 3), sq_nonneg ((β 0 - 8 / 3) + (β 1 - 5 / 3))]
      have hb0 : β 0 = 8 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      have hb1 : β 1 = 5 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _)))
      ext i
      fin_cases i <;> simp [witnessBetaStar_def, hb0, hb1, h2]
  · rintro rfl
    refine (isBSSSol_def _ _ _ _).mpr
      ⟨by rw [mem_bssFeasibleSet_iff, witnessBetaStar_l0Norm], fun γ hγ ↦ ?_⟩
    change ProbabilityTheory.olsObjective witnessX witnessY witnessBetaStar ≤
      ProbabilityTheory.olsObjective witnessX witnessY γ
    rw [hstar_val]
    exact hmin γ ((mem_bssFeasibleSet_iff _ _).mp hγ)

/-- `witnessBetaStar` satisfies `IsBSSSol witnessX witnessY 2`. -/
theorem witnessBetaStar_isBSSSol : IsBSSSol witnessX witnessY 2 witnessBetaStar :=
  (witnessBetaStar_unique_isBSSSol witnessBetaStar).mpr rfl

/-- `witnessBetaStar` satisfies `IsCCQOMin` on `[witnessLb, witnessUb]` with `k = 2`. -/
theorem witnessBetaStar_isCCQOMin :
    IsCCQOMin (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
      witnessLb witnessUb 2 witnessBetaStar :=
  isCCQOMin_of_isBSSSol witnessBetaStar_isBSSSol witnessBetaStar_mem_boxSet

/-- `IsBSSSol` and `IsCCQOMin` agree on every point inside `[witnessLb, witnessUb]` for `k = 2`. -/
theorem witness_isBSSSol_iff_isCCQOMin {β : Fin 3 → ℝ}
    (hbox : β ∈ boxSet witnessLb witnessUb) :
    IsBSSSol witnessX witnessY 2 β ↔
      IsCCQOMin (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
        witnessLb witnessUb 2 β :=
  isBSSSol_iff_isCCQOMin_of_exists_mem_boxSet
    ⟨witnessBetaStar, witnessBetaStar_isBSSSol, witnessBetaStar_mem_boxSet⟩ hbox

/-- Thin-QR factorization of `witnessX` yields `witnessBetaHat = R⁻¹ *ᵥ (Qᵀ *ᵥ witnessY)`. -/
theorem witness_exists_thinQR_olsEstimate :
    ∃ (Q : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧
        witnessX = Q * R ∧ Qᵀ * witnessX = R ∧ witnessBetaHat = R⁻¹ *ᵥ (Qᵀ *ᵥ witnessY) :=
  exists_thinQR_olsEstimate witnessX_mulVec_injective witnessY

/-- Every single-column deletion `dropCol witnessX η` admits a conformable `4 × 2` thin-QR OLS
update. -/
theorem witness_exists_thinQR_dropCol (η : Fin 3) :
    ∃ (Q₁ : Matrix (Fin 4) (Fin 2) ℝ) (R₁ : Matrix (Fin 2) (Fin 2) ℝ),
      Q₁.IsOrthonormalCols ∧ R₁.IsUpperTriangular ∧ (∀ j, 0 < R₁ j j) ∧
        dropCol witnessX η = Q₁ * R₁ ∧ Q₁ᵀ * dropCol witnessX η = R₁ ∧
          ProbabilityTheory.multipleOlsEstimate (dropCol witnessX η) witnessY =
            R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ witnessY) :=
  exists_thinQR_dropCol witnessX_mulVec_injective η witnessY

/-- Both BFS (`ibbPickBFS`) and DFS (`ibbPickDFS`) with maximum-magnitude branching
(`ibbBranchMaxAbs`) solve the `4 × 3` witness CCQO problem to `witnessBetaStar` in at most `3 ^ 3`
iterations. -/
theorem witness_ibbRun_bfs_and_dfs (sampleFeas : (Fin 3 → CoordFlag) → Fin 3 → ℝ)
    (boundPrune : Bool) :
    let Q := bssQ witnessX
    let q := bssq witnessX witnessY
    let c := bssc witnessY
    let st0 := initialState Q q c
    let chooseCoords := fun V ↦ [ibbBranchMaxAbs Q q c witnessLb witnessUb V]
    let bfs := ibbRun Q q c witnessLb witnessUb 2
      (ibbPickBFS Q q c witnessLb witnessUb) chooseCoords sampleFeas boundPrune st0
    let dfs := ibbRun Q q c witnessLb witnessUb 2
      ibbPickDFS chooseCoords sampleFeas boundPrune st0
    IsCCQOMin Q q c witnessLb witnessUb 2 bfs.bestX ∧
      bfs.bestX = witnessBetaStar ∧
      ibbIterCount Q q c witnessLb witnessUb 2
        (ibbPickBFS Q q c witnessLb witnessUb) chooseCoords sampleFeas boundPrune st0 ≤ 3 ^ 3 ∧
      IsCCQOMin Q q c witnessLb witnessUb 2 dfs.bestX ∧
      dfs.bestX = witnessBetaStar ∧
      ibbIterCount Q q c witnessLb witnessUb 2
        ibbPickDFS chooseCoords sampleFeas boundPrune st0 ≤ 3 ^ 3 := by
  intro Q q c st0 chooseCoords bfs dfs
  have hbfs : IsCCQOMin Q q c witnessLb witnessUb 2 bfs.bestX :=
    ibbRun_bfs_isCCQOMin_of_zero_mem Q q c witnessLb witnessUb witnessBox_zero_mem 2 sampleFeas
      boundPrune
  have hdfs : IsCCQOMin Q q c witnessLb witnessUb 2 dfs.bestX :=
    ibbRun_dfs_isCCQOMin_of_zero_mem Q q c witnessLb witnessUb witnessBox_zero_mem 2 sampleFeas
      boundPrune
  have hbfs_eq : bfs.bestX = witnessBetaStar :=
    (witnessBetaStar_unique_isBSSSol bfs.bestX).mp
      ((witness_isBSSSol_iff_isCCQOMin ((isCCQOMin_iff _ _ _ _ _ _ _).mp hbfs).1).mpr hbfs)
  have hdfs_eq : dfs.bestX = witnessBetaStar :=
    (witnessBetaStar_unique_isBSSSol dfs.bestX).mp
      ((witness_isBSSSol_iff_isCCQOMin ((isCCQOMin_iff _ _ _ _ _ _ _).mp hdfs).1).mpr hdfs)
  have hbfs_steps := ibbRun_steps_le_initialState Q q c witnessLb witnessUb 2
    (ibbPickBFS Q q c witnessLb witnessUb) chooseCoords sampleFeas boundPrune
  have hdfs_steps := ibbRun_steps_le_initialState Q q c witnessLb witnessUb 2
    ibbPickDFS chooseCoords sampleFeas boundPrune
  simpa only [Fintype.card_fin] using
    ⟨hbfs, hbfs_eq, hbfs_steps, hdfs, hdfs_eq, hdfs_steps⟩

/-- Sequential Feature Swapping (`sfsRun`) from `{0, 1}` terminates in at most `Nat.choose 3 2`
swaps at a `2`-sparse feasible point admitting no improving single-feature swap. -/
theorem witness_sfsRun_from_pair :
    let Q := bssQ witnessX
    let q := bssq witnessX witnessY
    let c := bssc witnessY
    let I₀ : Finset (Fin 3) := {0, 1}
    let res := sfsRun Q q c witnessLb witnessUb I₀
    res.1.card = 2 ∧
      res.2 ≤ Nat.choose 3 2 ∧
      (∃ x ∈ ccqoFeasibleSet witnessLb witnessUb 2,
        (∀ i, i ∉ res.1 → x i = 0) ∧
          ccqoObj Q q c x = subsetBoxMin Q q c witnessLb witnessUb res.1) ∧
      (∃ (hI' : res.1.Nonempty) (hC' : (Finset.univ \ res.1).Nonempty),
        subsetBoxMin Q q c witnessLb witnessUb res.1 ≤
          subsetBoxMin Q q c witnessLb witnessUb
            (insert (sfsPickIndex Q q c witnessLb witnessUb res.1 hC')
              (res.1.erase (sfsDropIndex Q q c witnessLb witnessUb res.1 hI')))) := by
  intro Q q c I₀ res
  have hcard0 : I₀.card = 2 := by decide
  have h0box : (0 : Fin 3 → ℝ) ∈ boxSet witnessLb witnessUb :=
    (zero_mem_boxSet_iff witnessLb witnessUb).mpr witnessBox_zero_mem
  refine ⟨sfsRun_card Q q c witnessLb witnessUb hcard0,
    by simpa only [Fintype.card_fin] using
      sfsRun_steps_le_choose Q q c witnessLb witnessUb hcard0,
    sfsRun_feasible_point Q q c h0box hcard0.le,
    sfsRun_no_improving_swap Q q c witnessLb witnessUb (by norm_num) (by norm_num) hcard0⟩

/-- The `3 × 3` synthetic equicorrelated covariance matrix `synthCovMatrix 3` is positive definite
with exact positive determinant `13 / 125`. -/
theorem synthCovMatrix_three_posDef_and_det :
    (synthCovMatrix 3).PosDef ∧ (synthCovMatrix 3).det = 13 / 125 ∧
      0 < (synthCovMatrix 3).det := by
  have hpos : (synthCovMatrix 3).PosDef := synthCovMatrix_posDef (by norm_num : 0 < 3)
  have hdet : (synthCovMatrix 3).det = 13 / 125 := by
    rw [synthCovMatrix_det (by norm_num : 0 < 3)]
    norm_num
  exact ⟨hpos, hdet, by linarith⟩

/-- Joint intended-domain witness verifying all standing assumptions, thin-QR updates, `IBB+`
convergence under BFS and DFS, `SFS` termination, `IsBSSSol`/`IsCCQOMin` equivalence, and
`synthCovMatrix 3` on a single non-degenerate `4 × 3` overdetermined instance. -/
theorem witness_joint_intended_domain :
    Function.Injective witnessX.mulVec ∧
      IsUnit (ProbabilityTheory.gramMatrix witnessX).det ∧
      (bssQ witnessX).PosSemidef ∧
      (bssQ witnessX).PosDef ∧
      (∀ i, witnessLb i < 0 ∧ 0 < witnessUb i) ∧
      witnessBetaHat ∈ boxSet witnessLb witnessUb ∧
      IsBSSSol witnessX witnessY 2 witnessBetaStar ∧
      IsCCQOMin (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
        witnessLb witnessUb 2 witnessBetaStar ∧
      (∀ β ∈ boxSet witnessLb witnessUb,
        IsBSSSol witnessX witnessY 2 β ↔
          IsCCQOMin (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb 2 β) ∧
      (∃ (Q : Matrix (Fin 4) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ),
        Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧
          witnessX = Q * R ∧ Qᵀ * witnessX = R ∧ witnessBetaHat = R⁻¹ *ᵥ (Qᵀ *ᵥ witnessY)) ∧
      (∀ η : Fin 3, ∃ (Q₁ : Matrix (Fin 4) (Fin 2) ℝ) (R₁ : Matrix (Fin 2) (Fin 2) ℝ),
        Q₁.IsOrthonormalCols ∧ R₁.IsUpperTriangular ∧ (∀ j, 0 < R₁ j j) ∧
          dropCol witnessX η = Q₁ * R₁ ∧ Q₁ᵀ * dropCol witnessX η = R₁ ∧
            ProbabilityTheory.multipleOlsEstimate (dropCol witnessX η) witnessY =
              R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ witnessY)) ∧
      ((ibbRun (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
          witnessLb witnessUb 2
          (ibbPickBFS (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb)
          (fun V ↦ [ibbBranchMaxAbs (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb V])
          (fun _ ↦ 0) true
          (initialState (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY))).bestX =
        witnessBetaStar ∧
      ibbIterCount (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
          witnessLb witnessUb 2
          (ibbPickBFS (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb)
          (fun V ↦ [ibbBranchMaxAbs (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb V])
          (fun _ ↦ 0) true
          (initialState (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)) ≤ 3 ^ 3) ∧
      ((ibbRun (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
          witnessLb witnessUb 2
          ibbPickDFS
          (fun V ↦ [ibbBranchMaxAbs (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb V])
          (fun _ ↦ 0) true
          (initialState (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY))).bestX =
        witnessBetaStar ∧
      ibbIterCount (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
          witnessLb witnessUb 2
          ibbPickDFS
          (fun V ↦ [ibbBranchMaxAbs (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
            witnessLb witnessUb V])
          (fun _ ↦ 0) true
          (initialState (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)) ≤ 3 ^ 3) ∧
      (sfsRun (bssQ witnessX) (bssq witnessX witnessY) (bssc witnessY)
          witnessLb witnessUb ({0, 1} : Finset (Fin 3))).2 ≤ Nat.choose 3 2 ∧
      (synthCovMatrix 3).PosDef ∧
      (synthCovMatrix 3).det = 13 / 125 := by
  have hibb := witness_ibbRun_bfs_and_dfs (fun _ ↦ 0) true
  have hsfs := witness_sfsRun_from_pair
  have hcov := synthCovMatrix_three_posDef_and_det
  exact ⟨witnessX_mulVec_injective, witnessX_isUnit_det_gramMatrix, witnessX_bssQ_posSemidef,
    witnessX_bssQ_posDef, witnessBox_strict_zero_mem, witnessBetaHat_mem_boxSet,
    witnessBetaStar_isBSSSol, witnessBetaStar_isCCQOMin,
    fun _ hbox ↦ witness_isBSSSol_iff_isCCQOMin hbox,
    witness_exists_thinQR_olsEstimate, witness_exists_thinQR_dropCol,
    ⟨hibb.2.1, hibb.2.2.1⟩, ⟨hibb.2.2.2.2.1, hibb.2.2.2.2.2⟩, hsfs.2.1, hcov.1, hcov.2.1⟩

end IntendedDomainWitnesses

/-! ### 2. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Full-rank `p = 4, k = 2` counterexample showing that deletion condition `(D2, V)` holds on a
branched box `V` inside the adaptive search box `[lb, ub]`, yet every point of `V` is CCQO-feasible
and `V` contains the unique global minimizer `![0, 0, 0, 1]` of both `BSS` and `CCQO`. -/
theorem d2_counterexample :
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let y : Fin 4 → ℝ := ![0, 0, 0, 1]
    let Q : Matrix (Fin 4) (Fin 4) ℝ := bssQ X
    let q : Fin 4 → ℝ := bssq X y
    let c : ℝ := bssc y
    let lb : Fin 4 → ℝ := adaptiveBoxLb 1 y
    let ub : Fin 4 → ℝ := adaptiveBoxUb 1 y
    let V : Fin 4 → Set ℝ := ![{0}, {0}, {0}, Set.Icc (lb 3) (ub 3)]
    let Vflag : Fin 4 → CoordFlag := ![.zero, .zero, .zero, .containsZero]
    let βStar : Fin 4 → ℝ := ![0, 0, 0, 1]
    Function.Injective X.mulVec ∧
      Q.PosDef ∧
      (∀ i, lb i < 0 ∧ 0 < ub i) ∧
      DeletionCond2 2 V ∧
      flagBoxSet lb ub Vflag = Set.pi Set.univ V ∧
      (∀ x ∈ Set.pi Set.univ V, x ∈ ccqoFeasibleSet lb ub 2) ∧
      βStar ∈ Set.pi Set.univ V ∧
      βStar ∈ flagBoxSet lb ub Vflag ∧
      IsBSSSol X y 2 βStar ∧
      IsCCQOMin Q q c lb ub 2 βStar ∧
      (∀ x : Fin 4 → ℝ, x ≠ βStar → ccqoObj Q q c βStar < ccqoObj Q q c x) := by
  intro X y Q q c lb ub V Vflag βStar
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by simpa [X] using huv
  have hQ : Q.PosDef := bssQ_posDef_of_injective hX
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have h3 := congrFun h0 3
    norm_num [y] at h3
  have h0 : ∀ i, lb i < 0 ∧ 0 < ub i :=
    fun i ↦ adaptiveBox_strict_zero_mem (by norm_num : (0 : ℝ) < 1) hy_ne i
  have hD2 : DeletionCond2 2 V := by
    rw [deletionCond2_iff]
    refine ⟨{0, 1, 2}, by decide, fun i hi ↦ ?_⟩
    fin_cases hi <;> simp [V]
  have hflag_eq : flagBoxSet lb ub Vflag = Set.pi Set.univ V := by
    ext x
    simp only [mem_flagBoxSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩ <;>
      · have hi := hx i
        fin_cases i <;> simpa [Vflag, V] using hi
  have hsub : Set.pi Set.univ V ⊆ boxSet lb ub := by
    intro x hx
    rw [← hflag_eq] at hx
    exact flagBoxSet_subset_boxSet (fun i ↦ ⟨(h0 i).1.le, (h0 i).2.le⟩) Vflag hx
  have hfeas : ∀ x ∈ Set.pi Set.univ V, x ∈ ccqoFeasibleSet lb ub 2 :=
    feasible_of_deletionCond2 (by norm_num : 2 ≤ Fintype.card (Fin 4)) hD2 hsub
  have hy_mem : y ∈ boxSet lb ub := mem_adaptiveBox_self (by norm_num : (0 : ℝ) ≤ 1) y
  have hβ_V : βStar ∈ Set.pi Set.univ V := by
    rw [Set.mem_pi]
    intro i _
    fin_cases i
    · simp [V, βStar]
    · simp [V, βStar]
    · simp [V, βStar]
    · exact (mem_boxSet_iff lb ub y).mp hy_mem 3
  have hβ_flag : βStar ∈ flagBoxSet lb ub Vflag := by rwa [hflag_eq]
  have hβ_l0 : l0Norm βStar ≤ 2 := by
    classical
    rw [l0Norm_def]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ βStar i ≠ 0) = {3} := by
      ext i
      fin_cases i <;> simp [βStar]
    rw [hfilt]
    decide
  have hobj_eq : ∀ x : Fin 4 → ℝ, ccqoObj Q q c x = ProbabilityTheory.olsObjective X y x :=
    fun x ↦ ccqoObj_bss_eq_olsObjective X y x
  have hβ_ols : ProbabilityTheory.olsObjective X y βStar = 0 := by
    rw [ProbabilityTheory.olsObjective_apply]
    simp [X, y, βStar]
  have hβ_bss : IsBSSSol X y 2 βStar := by
    refine (isBSSSol_def _ _ _ _).mpr ⟨(mem_bssFeasibleSet_iff _ _).mpr hβ_l0, fun γ _ ↦ ?_⟩
    change ProbabilityTheory.olsObjective X y βStar ≤ ProbabilityTheory.olsObjective X y γ
    rw [hβ_ols]
    exact ProbabilityTheory.olsObjective_nonneg X y γ
  have hβ_ccqo : IsCCQOMin Q q c lb ub 2 βStar :=
    isCCQOMin_of_isBSSSol hβ_bss (hsub hβ_V)
  have hstrict : ∀ x : Fin 4 → ℝ, x ≠ βStar → ccqoObj Q q c βStar < ccqoObj Q q c x := by
    intro x hne
    rw [hobj_eq βStar, hobj_eq x, hβ_ols, ProbabilityTheory.olsObjective_apply]
    have hex : ∃ i : Fin 4, x i ≠ βStar i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsq : 0 < (y i₀ - (X *ᵥ x) i₀) ^ 2 := by
      have hyi : y i₀ = βStar i₀ := rfl
      have hXi : (X *ᵥ x) i₀ = x i₀ := by simp [X]
      rw [hyi, hXi]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi₀))
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hsq⟩
  exact ⟨hX, hQ, h0, hD2, hflag_eq, hfeas, hβ_V, hβ_flag, hβ_bss, hβ_ccqo, hstrict⟩

/-- Full-rank `p = 3, k = 1` counterexample showing that deletion condition `(D3, V)` holds on a
feasible box `V` where `lb f(V) = 0` is attained by `![1, 1, 0]`, yet every `1`-sparse feasible
point in `V` has objective `≥ 1`, while collapsing remaining flag-`1` coordinates to `0` produces
the tight feasible value `1` attained by `![1, 0, 0]`. -/
theorem d3_counterexample :
    let X : Matrix (Fin 3) (Fin 3) ℝ := 1
    let y : Fin 3 → ℝ := ![1, 1, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := bssQ X
    let q : Fin 3 → ℝ := bssq X y
    let c : ℝ := bssc y
    let lb : Fin 3 → ℝ := adaptiveBoxLb 1 y
    let ub : Fin 3 → ℝ := adaptiveBoxUb 1 y
    let V : Fin 3 → Set ℝ :=
      ![Set.Icc (lb 0) (ub 0) \ {0}, Set.Icc (lb 1) (ub 1), Set.Icc (lb 2) (ub 2)]
    let Vflag : Fin 3 → CoordFlag := ![.nonzero, .containsZero, .containsZero]
    let xFeas : Fin 3 → ℝ := ![1, 0, 0]
    let xBoxMin : Fin 3 → ℝ := ![1, 1, 0]
    Function.Injective X.mulVec ∧
      Q.PosDef ∧
      (∀ i, lb i < 0 ∧ 0 < ub i) ∧
      DeletionCond3 1 V ∧
      flagBoxSet lb ub Vflag = Set.pi Set.univ V ∧
      xFeas ∈ flagBoxSet lb ub Vflag ∩ ccqoFeasibleSet lb ub 1 ∧
      xBoxMin ∈ flagBoxSet lb ub Vflag ∧
      ccqoObj Q q c xBoxMin = 0 ∧
      subsetBoxMin Q q c lb ub (activeSet Vflag) = 0 ∧
      (∀ v ∈ flagBoxSet lb ub Vflag, l0Norm v ≤ 1 →
        1 ≤ ccqoObj Q q c v ∧
          ccqoObj Q q c v ≠ subsetBoxMin Q q c lb ub (activeSet Vflag)) ∧
      xFeas ∈ flagBoxSet lb ub (collapseToZero Vflag) ∩ ccqoFeasibleSet lb ub 1 ∧
      subsetBoxMin Q q c lb ub (activeSet (collapseToZero Vflag)) = 1 ∧
      ccqoObj Q q c xFeas = 1 := by
  intro X y Q q c lb ub V Vflag xFeas xBoxMin
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by simpa [X] using huv
  have hQ : Q.PosDef := bssQ_posDef_of_injective hX
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0
    norm_num [y] at h0'
  have h0 : ∀ i, lb i < 0 ∧ 0 < ub i :=
    fun i ↦ adaptiveBox_strict_zero_mem (by norm_num : (0 : ℝ) < 1) hy_ne i
  have h0le : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i := fun i ↦ ⟨(h0 i).1.le, (h0 i).2.le⟩
  have hD3 : DeletionCond3 1 V := by
    rw [deletionCond3_iff]
    refine ⟨{0}, by decide, fun i ↦ ?_⟩
    fin_cases i
    · simp [V]
    · simp [V, h0le 1]
    · simp [V, h0le 2]
  have hflag_eq : flagBoxSet lb ub Vflag = Set.pi Set.univ V := by
    ext x
    simp only [mem_flagBoxSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩ <;>
      · have hi := hx i
        fin_cases i <;> simpa [Vflag, V] using hi
  have hy_mem : y ∈ boxSet lb ub := mem_adaptiveBox_self (by norm_num : (0 : ℝ) ≤ 1) y
  have hy_coords := (mem_boxSet_iff lb ub y).mp hy_mem
  have hxFeas_box : xFeas ∈ boxSet lb ub := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i
    · exact hy_coords 0
    · exact h0le 1
    · exact h0le 2
  have hxFeas_l0 : l0Norm xFeas ≤ 1 := by
    classical
    rw [l0Norm_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ xFeas i ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp [xFeas]
    rw [hfilt]
    decide
  have hy0 : lb 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ ub 0 := by simpa [y] using hy_coords 0
  have hxFeas_V : xFeas ∈ flagBoxSet lb ub Vflag := by
    rw [mem_flagBoxSet_iff]
    intro i
    fin_cases i
    · simpa [Vflag, xFeas] using hy0
    · simpa [Vflag, xFeas] using h0le 1
    · simpa [Vflag, xFeas] using h0le 2
  have hxFeas_feas : xFeas ∈ ccqoFeasibleSet lb ub 1 :=
    (mem_ccqoFeasibleSet_iff _ _ _ _).mpr ⟨hxFeas_box, hxFeas_l0⟩
  have hxBoxMin_V : xBoxMin ∈ flagBoxSet lb ub Vflag := by
    rw [mem_flagBoxSet_iff]
    intro i
    fin_cases i
    · simpa [Vflag, xBoxMin] using hy0
    · simpa [Vflag, xBoxMin, y] using hy_coords 1
    · simpa [Vflag, xBoxMin, y] using hy_coords 2
  have hobj_eval : ∀ x : Fin 3 → ℝ,
      ccqoObj Q q c x = (1 - x 0) ^ 2 + (1 - x 1) ^ 2 + (0 - x 2) ^ 2 := fun x ↦ by
    rw [ccqoObj_bss_eq_olsObjective, ProbabilityTheory.olsObjective_apply, Fin.sum_univ_three]
    simp [X, y]
  have hxBoxMin_obj : ccqoObj Q q c xBoxMin = 0 := by
    rw [hobj_eval]
    norm_num [xBoxMin]
  have hact_eq : activeSet Vflag = Finset.univ := by
    ext i
    fin_cases i <;> simp [Vflag]
  have hmin_V : subsetBoxMin Q q c lb ub (activeSet Vflag) = 0 := by
    have hmem : xBoxMin ∈ subBoxSet lb ub (activeSet Vflag) := by
      rw [hact_eq, subBoxSet_univ]
      exact hy_mem
    have hle : subsetBoxMin Q q c lb ub (activeSet Vflag) ≤ 0 := by
      rw [← hxBoxMin_obj]
      exact subsetBoxMin_le_of_mem Q q c hmem
    have hge : 0 ≤ subsetBoxMin Q q c lb ub (activeSet Vflag) := by
      rw [subsetBoxMin_def]
      refine le_csInf ((nonempty_subBoxSet_of_zero_mem h0le (activeSet Vflag)).image _) ?_
      rintro _ ⟨x, _, rfl⟩
      rw [hobj_eval]
      positivity
    exact le_antisymm hle hge
  have hfeas_ge_one : ∀ v ∈ flagBoxSet lb ub Vflag, l0Norm v ≤ 1 →
      1 ≤ ccqoObj Q q c v ∧ ccqoObj Q q c v ≠ subsetBoxMin Q q c lb ub (activeSet Vflag) := by
    intro v hv hl0
    have hv0 : v 0 ≠ 0 := by
      have hv0' := (mem_flagBoxSet_iff lb ub Vflag v).mp hv 0
      simp only [Vflag, Matrix.cons_val_zero, CoordFlag.toSet_nonzero, Set.mem_sdiff,
        Set.mem_singleton_iff] at hv0'
      exact hv0'.2
    have hv1 : v 1 = 0 := by
      classical
      by_contra hne1
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦ v i ≠ 0 := by
        intro i hi
        fin_cases hi <;> simp [hv0, hne1]
      have hcard : 2 ≤ l0Norm v := by
        rw [l0Norm_def]
        exact (by decide : ({0, 1} : Finset (Fin 3)).card = 2) ▸ Finset.card_le_card hsub
      omega
    have hge1 : 1 ≤ ccqoObj Q q c v := by
      rw [hobj_eval, hv1]
      nlinarith [sq_nonneg (1 - v 0), sq_nonneg (0 - v 2)]
    refine ⟨hge1, ?_⟩
    rw [hmin_V]
    linarith
  have hxFeas_col : xFeas ∈ flagBoxSet lb ub (collapseToZero Vflag) := by
    rw [mem_flagBoxSet_iff]
    intro i
    fin_cases i
    · simpa [Vflag, xFeas] using hy0
    · simp [Vflag, xFeas]
    · simp [Vflag, xFeas]
  have hact_col : activeSet (collapseToZero Vflag) = {0} := by
    ext i
    fin_cases i <;> simp [Vflag]
  have hxFeas_obj : ccqoObj Q q c xFeas = 1 := by
    rw [hobj_eval]
    norm_num [xFeas]
  have hmin_col : subsetBoxMin Q q c lb ub (activeSet (collapseToZero Vflag)) = 1 := by
    have hmem : xFeas ∈ subBoxSet lb ub (activeSet (collapseToZero Vflag)) := by
      rw [mem_subBoxSet_iff]
      refine ⟨hxFeas_box, fun i hi ↦ ?_⟩
      rw [hact_col] at hi
      fin_cases i <;> simp [xFeas] at hi ⊢
    have hle : subsetBoxMin Q q c lb ub (activeSet (collapseToZero Vflag)) ≤ 1 := by
      rw [← hxFeas_obj]
      exact subsetBoxMin_le_of_mem Q q c hmem
    have hge : 1 ≤ subsetBoxMin Q q c lb ub (activeSet (collapseToZero Vflag)) := by
      rw [subsetBoxMin_def]
      refine le_csInf
        ((nonempty_subBoxSet_of_zero_mem h0le (activeSet (collapseToZero Vflag))).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : x 1 = 0 := ((mem_subBoxSet_iff lb ub _ x).mp hx).2 1 (by rw [hact_col]; decide)
      rw [hobj_eval, hx1]
      nlinarith [sq_nonneg (1 - x 0), sq_nonneg (0 - x 2)]
    exact le_antisymm hle hge
  exact ⟨hX, hQ, h0, hD3, hflag_eq, ⟨hxFeas_V, hxFeas_feas⟩, hxBoxMin_V, hxBoxMin_obj, hmin_V,
    hfeas_ge_one, ⟨hxFeas_col, hxFeas_feas⟩, hmin_col, hxFeas_obj⟩

/-- For any `n × p` design matrix `X` of full column rank (`Function.Injective X.mulVec`) with
`1 ≤ p`, the reduced column count satisfies `p - 1 < n`, so a `(p - 1) × (p - 1)` matrix cannot
conformably left-multiply `dropCol X η : Matrix (Fin n) (Fin (p - 1)) ℝ`. -/
theorem dropCol_dim_note {n p : ℕ} (hp : 1 ≤ p) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) : p - 1 < n := by
  have hpn : p ≤ n := card_le_of_mulVec_injective hX
  omega

/-- Overdetermined full-rank `6 × 2` counterexample with zero-mean, unit-$\ell_2$-norm columns
showing that `Q.IsOrthonormalCols`, upper-triangular positive-diagonal `R`, and `Qᵀ * X = R` do not
imply `X = Q * R` or `R⁻¹ *ᵥ (Qᵀ *ᵥ y) = ProbabilityTheory.multipleOlsEstimate X y`. -/
theorem qr_transpose_counterexample :
    let X : Matrix (Fin 6) (Fin 2) ℝ :=
      Matrix.of ![![1 / 2, 0], ![0, 1 / 2], ![1 / 2, 1 / 2],
        ![-1 / 2, -1 / 2], ![-1 / 2, 0], ![0, -1 / 2]]
    let Q : Matrix (Fin 6) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    Function.Injective X.mulVec ∧
      (∀ j : Fin 2, (∑ i : Fin 6, X i j) = 0 ∧ (∑ i : Fin 6, X i j ^ 2) = 1) ∧
      Q.IsOrthonormalCols ∧
      R.IsUpperTriangular ∧
      (∀ j, 0 < R j j) ∧
      IsUnit R.det ∧
      Qᵀ * X = R ∧
      X ≠ Q * R ∧
      R⁻¹ *ᵥ (Qᵀ *ᵥ y) = ![0, 0] ∧
      ProbabilityTheory.multipleOlsEstimate X y = ![1 / 3, 1 / 3] ∧
      R⁻¹ *ᵥ (Qᵀ *ᵥ y) ≠ ProbabilityTheory.multipleOlsEstimate X y := by
  intro X Q R y
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    ext i
    fin_cases i
    · have h0 := congrFun huv 0
      simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h0
      dsimp; linarith
    · have h1 := congrFun huv 1
      simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add] at h1
      dsimp; linarith
  have hstd : ∀ j : Fin 2, (∑ i : Fin 6, X i j) = 0 ∧ (∑ i : Fin 6, X i j ^ 2) = 1 := by
    intro j
    fin_cases j <;> constructor <;>
      · simp [X, Fin.sum_univ_succ]
        norm_num
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_diag : ∀ j, 0 < R j j := fun j ↦ by
    fin_cases j <;> simp [R]
  have hR_unit : IsUnit R.det := by
    have hdet : R.det = 1 / 4 := by
      simp [R]
      norm_num
    rw [hdet, isUnit_iff_ne_zero]
    norm_num
  have hQTX : Qᵀ * X = R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, X, R, Matrix.mul_apply, Fin.sum_univ_succ]
  have hX_ne : X ≠ Q * R := by
    intro heq
    have h20 := congrFun (congrFun heq 2) 0
    simp [X, Q, R, Matrix.mul_apply, Fin.sum_univ_two] at h20
  have hqr_est : R⁻¹ *ᵥ (Qᵀ *ᵥ y) = ![0, 0] := by
    ext i
    fin_cases i <;>
      simp [R, Q, y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hols_est : ProbabilityTheory.multipleOlsEstimate X y = ![1 / 3, 1 / 3] := by
    symm
    rw [← isOLSSol_iff_eq_multipleOlsEstimate hX, isOLSSol_iff_normalEq]
    ext i
    fin_cases i <;>
      · simp [ProbabilityTheory.gramMatrix_apply, X, y, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ]
        norm_num
  have hne_est : R⁻¹ *ᵥ (Qᵀ *ᵥ y) ≠ ProbabilityTheory.multipleOlsEstimate X y := by
    rw [hqr_est, hols_est]
    intro heq
    have h0 := congrFun heq 0
    norm_num at h0
  exact ⟨hX, hstd, hQ, hR_tri, hR_diag, hR_unit, hQTX, hX_ne, hqr_est, hols_est, hne_est⟩

/-- Overdetermined full-rank `4 × 3` counterexample with zero-mean, unit-$\ell_2$-norm columns
showing that even on the Section 5.1 adaptive initial box (`τ = 1`) around
`βHat = multipleOlsEstimate X y`, dropping column `2` can produce an unconstrained thin-QR OLS
estimator `R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) = ![4 / 3, -1 / 15]` outside the restricted box (`4 / 3 > 1 = ub 0`),
making the unconstrained reduced OLS objective `9 / 25` strictly smaller than `subsetBoxMin`
(`≥ 2 / 5`) on the restricted box. -/
theorem thinQR_dropCol_box_counterexample :
    let X : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![41 / 50, 1 / 2, 1 / 2], ![-1 / 50, 1 / 2, -1 / 2],
        ![-17 / 50, -1 / 2, 1 / 2], ![-23 / 50, -1 / 2, -1 / 2]]
    let y : Fin 4 → ℝ := ![1, 0, 0, -1]
    let βHat := ProbabilityTheory.multipleOlsEstimate X y
    let lb := adaptiveBoxLb 1 βHat
    let ub := adaptiveBoxUb 1 βHat
    Function.Injective X.mulVec ∧
      (∀ j : Fin 3, (∑ i : Fin 4, X i j) = 0 ∧ (∑ i : Fin 4, X i j ^ 2) = 1) ∧
      (∀ i, lb i < 0 ∧ 0 < ub i) ∧
      βHat ∈ boxSet lb ub ∧
      ∀ (Q₁ : Matrix (Fin 4) (Fin 2) ℝ) (R₁ : Matrix (Fin 2) (Fin 2) ℝ),
        Q₁.IsOrthonormalCols → IsUnit R₁.det → dropCol X 2 = Q₁ * R₁ →
          R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) ∉
              boxSet (fun j ↦ lb ((2 : Fin 3).succAbove j))
                (fun j ↦ ub ((2 : Fin 3).succAbove j)) ∧
            ProbabilityTheory.olsObjective (dropCol X 2) y (R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)) = 9 / 25 ∧
            (9 / 25 : ℝ) < 2 / 5 ∧
            (2 / 5 : ℝ) ≤ subsetBoxMin (bssQ X) (bssq X y) (bssc y) lb ub
              (Finset.univ.erase (2 : Fin 3)) := by
  intro X y βHat lb ub
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    have h2 := congrFun huv 2
    have h3 := congrFun huv 3
    simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3
    ext i; fin_cases i <;> dsimp <;> linarith
  have hstd : ∀ j : Fin 3, (∑ i : Fin 4, X i j) = 0 ∧ (∑ i : Fin 4, X i j ^ 2) = 1 := by
    intro j; fin_cases j <;> constructor <;>
      · simp [X, Fin.sum_univ_four]
        norm_num
  have hβHat : βHat = ![0, 1, 1] := by
    symm
    rw [show βHat = ProbabilityTheory.multipleOlsEstimate X y from rfl,
      ← isOLSSol_iff_eq_multipleOlsEstimate hX, isOLSSol_iff_normalEq]
    ext i; fin_cases i <;>
      · simp [ProbabilityTheory.gramMatrix_apply, X, y, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_four]
        norm_num
  have hβ_ne : βHat ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    rw [hβHat] at h1
    norm_num at h1
  have h0strict : ∀ i, lb i < 0 ∧ 0 < ub i :=
    fun i ↦ adaptiveBox_strict_zero_mem (by norm_num : (0 : ℝ) < 1) hβ_ne i
  have h0le : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i := fun i ↦ ⟨(h0strict i).1.le, (h0strict i).2.le⟩
  have hβ_mem : βHat ∈ boxSet lb ub := mem_adaptiveBox_self (by norm_num : (0 : ℝ) ≤ 1) βHat
  have hmax : adaptiveBoxMaxAbs βHat = 1 := by
    have hge1 : 1 ≤ adaptiveBoxMaxAbs βHat := by
      simpa [hβHat] using abs_le_adaptiveBoxMaxAbs βHat 1
    have hle1 : adaptiveBoxMaxAbs βHat ≤ 1 := by
      rw [adaptiveBoxMaxAbs_eq_sup']
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> simp [hβHat]
    linarith
  have hlb0 : lb 0 = -1 := by
    dsimp only [lb]
    rw [adaptiveBoxLb_apply, hmax, hβHat]
    norm_num
  have hub0 : ub 0 = 1 := by
    dsimp only [ub]
    rw [adaptiveBoxUb_apply, hmax, hβHat]
    norm_num
  have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hX₁ : Function.Injective (dropCol X 2).mulVec := injective_mulVec_dropCol hX 2
  have hβ₁_est : ProbabilityTheory.multipleOlsEstimate (dropCol X 2) y = ![4 / 3, -1 / 15] := by
    symm
    rw [← isOLSSol_iff_eq_multipleOlsEstimate hX₁, isOLSSol_iff_normalEq]
    ext i; fin_cases i <;>
      · simp [ProbabilityTheory.gramMatrix_apply, dropCol_apply, X, y, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_four, hs0, hs1]
        norm_num
  refine ⟨hX, hstd, h0strict, hβ_mem, fun Q₁ R₁ hQ₁ hR₁ hQR₁ ↦ ?_⟩
  have hest : R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) = ![4 / 3, -1 / 15] := by
    rw [← multipleOlsEstimate_eq_thinQR hX₁ hQ₁ hR₁ hQR₁ y, hβ₁_est]
  have hnotmem : R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y) ∉
      boxSet (fun j ↦ lb ((2 : Fin 3).succAbove j))
        (fun j ↦ ub ((2 : Fin 3).succAbove j)) := by
    intro hm
    have h0b := (mem_boxSet_iff _ _ _).mp hm 0
    rw [hest, hs0, hub0] at h0b
    norm_num at h0b
  have hobj : ProbabilityTheory.olsObjective (dropCol X 2) y (R₁⁻¹ *ᵥ (Q₁ᵀ *ᵥ y)) = 9 / 25 := by
    rw [hest, ProbabilityTheory.olsObjective_apply, Fin.sum_univ_four]
    simp [dropCol_apply, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs0, hs1]
    norm_num
  have hsmin : (2 / 5 : ℝ) ≤ subsetBoxMin (bssQ X) (bssq X y) (bssc y) lb ub
      (Finset.univ.erase (2 : Fin 3)) := by
    rw [subsetBoxMin_def]
    refine le_csInf ((nonempty_subBoxSet_of_zero_mem h0le _).image _) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ2 : γ 2 = 0 :=
      ((mem_subBoxSet_iff lb ub _ γ).mp hγ).2 2 (Finset.notMem_erase 2 _)
    have hγ0_ub : γ 0 ≤ 1 := by
      have hbd := (mem_boxSet_iff lb ub γ).mp ((mem_subBoxSet_iff lb ub _ γ).mp hγ).1 0
      linarith [hbd.2, hub0]
    have heval : ccqoObj (bssQ X) (bssq X y) (bssc y) γ =
        ((4 / 5) * γ 0 + γ 1 - 1) ^ 2 + (9 / 25) * (4 / 3 - γ 0) ^ 2 + 9 / 25 := by
      rw [ccqoObj_bss_eq_olsObjective, ProbabilityTheory.olsObjective_apply, Fin.sum_univ_four]
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hγ2]
      ring
    have hdiff : (1 / 3 : ℝ) ≤ 4 / 3 - γ 0 := by linarith
    have hsq1 : (1 / 9 : ℝ) ≤ (4 / 3 - γ 0) ^ 2 := by nlinarith
    have hsq2 : 0 ≤ ((4 / 5) * γ 0 + γ 1 - 1) ^ 2 := sq_nonneg _
    rw [heval]
    linarith
  exact ⟨hnotmem, hobj, by norm_num, hsmin⟩

end ErrataCounterexamples

end Papers.arxiv_2504_04043
