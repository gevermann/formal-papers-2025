module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Read-Only Opacity and
   Restricted-Access Inference on Quantum Memories via U-QRAM", arXiv:2512.18526,
   https://arxiv.org/abs/2512.18526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2512_18526.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Helstrom Optimality and Orthogonal-Support Characterization

This module formalizes Section 3.2 (Theorem 3.1 / `thm:helstrom`) and the orthogonal-support
perfect-distinguishability equivalence used in Proposition 4.6(1) (`prop:quant`) of Leonardo
Bohac, *"Read-Only Opacity and Restricted-Access Inference on Quantum Memories via U-QRAM"*
(`arXiv:2512.18526`), building on `Cslib.Quantum.helstromPOVM`, `Cslib.Quantum.helstromObservable`,
`Cslib.Quantum.traceDistance`, and `Matrix.traceNorm`.

## Main definitions

* `binarySuccessProb`: binary discrimination success probability
  `π₀ · Tr(E₀ σ₀) + π₁ · Tr(E₁ σ₁)` for a two-outcome POVM `M : POVM Bool ι`.
* `helstromWeightedPOVM`: the projective two-outcome Helstrom POVM associated to
  `Δ = π₀ σ₀ - π₁ σ₁`.
* `ArePerfectlyDistinguishable`, `HaveOrthogonalSupports`: perfect binary distinguishability and
  orthogonality of supports of two operators.

## Main results

* `helstrom_success_le_general`, `helstromWeightedPOVM_success`, `helstrom_optimal_test`:
  Theorem 3.1 (`thm:helstrom`) for arbitrary priors `π₀, π₁` and its equal-prior specialization
  `P_succ⋆ = ½ (1 + ½ ‖σ₀ - σ₁‖₁)`.
* `traceDistance_eq_one_iff_perfectlyDistinguishable`,
  `traceDistance_eq_one_iff_orthogonalSupports`,
  `perfectlyDistinguishable_iff_orthogonalSupports`: three-way characterization of maximal trace
  distance `½ ‖τ₊ - τ₋‖₁ = 1` for density operators.
* `isDensityMatrix_one_sub_posSemidef`: `0 ≤ 1 - σ` for every density matrix `σ`.
-/

public section

namespace Papers.arxiv_2512_18526

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Binary hypothesis testing and Helstrom optimality (Theorem 3.1) -/

/-- Success probability `π₀ · Tr(E₀ σ₀) + π₁ · Tr(E₁ σ₁)` of a two-outcome POVM `M : POVM Bool ι`
for discriminating `σ₀` (decided on `false`) from `σ₁` (decided on `true`) with priors `π₀, π₁`
(`main.tex`, Section 3.2). -/
@[expose] noncomputable def binarySuccessProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π₀ π₁ : ℝ) (σ₀ σ₁ : Matrix ι ι ℂ) (M : POVM Bool ι) : ℝ :=
  π₀ * M.densityProb σ₀ false + π₁ * M.densityProb σ₁ true

/-- Evaluation formula for `binarySuccessProb` in terms of `POVM.densityProb`. -/
lemma binarySuccessProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π₀ π₁ : ℝ) (σ₀ σ₁ : Matrix ι ι ℂ) (M : POVM Bool ι) :
    binarySuccessProb π₀ π₁ σ₀ σ₁ M =
      π₀ * M.densityProb σ₀ false + π₁ * M.densityProb σ₁ true := by
  rfl

/-- The weighted Helstrom difference operator `Δ = π₀ σ₀ - π₁ σ₁` is Hermitian when `σ₀, σ₁` are
Hermitian and `π₀, π₁ : ℝ`. -/
lemma isHermitian_weighted_sub {ι : Type*} {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : σ₀.IsHermitian) (hσ₁ : σ₁.IsHermitian) (π₀ π₁ : ℝ) :
    ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hσ₀.eq, hσ₁.eq]
  simp

/-- The projective two-outcome Helstrom POVM for the weighted difference operator
`Δ = π₀ σ₀ - π₁ σ₁` (`main.tex`, Theorem 3.1 / `thm:helstrom`). -/
@[expose] noncomputable def helstromWeightedPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} {σ₀ σ₁ : Matrix ι ι ℂ}
    (hΔ : ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).IsHermitian) : POVM Bool ι :=
  Cslib.Quantum.helstromPOVM hΔ

/-- The `false` effect of `helstromWeightedPOVM` is the orthogonal projector onto the nonnegative
eigenspace of `Δ = π₀ σ₀ - π₁ σ₁`. -/
theorem helstromWeightedPOVM_effect_false_eq_posProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} {σ₀ σ₁ : Matrix ι ι ℂ}
    (hΔ : ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).IsHermitian) :
    (helstromWeightedPOVM hΔ).effect false =
      Unitary.conjStarAlgAut ℂ _ hΔ.eigenvectorUnitary
        (Matrix.diagonal fun i : ι ↦ if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else 0) := by
  rw [helstromWeightedPOVM, helstromPOVM_effect, Bool.cond_false, helstromObservable]
  rw [← map_one (Unitary.conjStarAlgAut ℂ _ hΔ.eigenvectorUnitary), ← map_add, ← map_smul]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : 0 ≤ hΔ.eigenvalues i <;> simp [hi]
    norm_num
  · simp [h]

/-- The `false` effect of `helstromWeightedPOVM` is idempotent (a projector). -/
theorem helstromWeightedPOVM_effect_false_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} {σ₀ σ₁ : Matrix ι ι ℂ}
    (hΔ : ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).IsHermitian) :
    (helstromWeightedPOVM hΔ).effect false * (helstromWeightedPOVM hΔ).effect false =
      (helstromWeightedPOVM hΔ).effect false := by
  rw [helstromWeightedPOVM_effect_false_eq_posProj, ← map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : 0 ≤ hΔ.eigenvalues i <;> simp [hi]

/-- The `true` effect of `helstromWeightedPOVM` is the complement `1 - P` of the `false`
projector. -/
theorem helstromWeightedPOVM_effect_true_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} {σ₀ σ₁ : Matrix ι ι ℂ}
    (hΔ : ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).IsHermitian) :
    (helstromWeightedPOVM hΔ).effect true = 1 - (helstromWeightedPOVM hΔ).effect false := by
  have hsum := (helstromWeightedPOVM hΔ).sum_effect
  rw [Fintype.sum_bool] at hsum
  exact eq_sub_of_add_eq hsum

/-- Expressing `binarySuccessProb` in terms of the `±1`-bounded observable `M.observable`. -/
private lemma binarySuccessProb_eq_half_add_observable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π₀ π₁ : ℝ) (hπ : π₀ + π₁ = 1) {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) (M : POVM Bool ι) :
    binarySuccessProb π₀ π₁ σ₀ σ₁ M =
      (1 / 2 : ℝ) * (1 + (M.observable * ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁)).trace.re) := by
  have hsum : M.effect false + M.effect true = 1 := by
    have h := M.sum_effect
    rw [Fintype.sum_bool] at h
    simpa [add_comm] using h
  have hE0 : M.effect false = (2⁻¹ : ℂ) • (1 + M.observable) := by
    have hobs : M.observable = M.effect false - M.effect true := rfl
    rw [hobs, ← hsum]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hE1 : M.effect true = (2⁻¹ : ℂ) • (1 - M.observable) := by
    have hobs : M.observable = M.effect false - M.effect true := rfl
    rw [hobs, ← hsum]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have h0 : π₀ * M.densityProb σ₀ false =
      (1 / 2 : ℝ) * (π₀ + (M.observable * ((π₀ : ℂ) • σ₀)).trace.re) := by
    rw [POVM.densityProb, hE0, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, hσ₀.trace_eq_one]
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [Complex.mul_re]
    ring
  have h1 : π₁ * M.densityProb σ₁ true =
      (1 / 2 : ℝ) * (π₁ - (M.observable * ((π₁ : ℂ) • σ₁)).trace.re) := by
    rw [POVM.densityProb, hE1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_sub, hσ₁.trace_eq_one]
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [Complex.mul_re]
    ring
  rw [binarySuccessProb, h0, h1, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- For any two-outcome POVM `M` and Hermitian `Δ`, `Re Tr(M.observable * Δ) ≤ ‖Δ‖₁`. -/
private lemma re_trace_observable_mul_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian) :
    (M.observable * Δ).trace.re ≤ Δ.traceNorm := by
  let U := hΔ.eigenvectorUnitary
  let e := hΔ.eigenvalues
  let Q : Matrix ι ι ℂ := Unitary.conjStarAlgAut ℂ _ (star U) M.observable
  have htr : (M.observable * Δ).trace = (Q * Matrix.diagonal fun i ↦ (e i : ℂ)).trace := by
    rw [← Matrix.trace_conjStarAlgAut (star U) (M.observable * Δ), map_mul]
    have hdiag : Unitary.conjStarAlgAut ℂ _ (star U) Δ = Matrix.diagonal fun i ↦ (e i : ℂ) :=
      hΔ.conjStarAlgAut_star_eigenvectorUnitary
    rw [hdiag]
  rw [htr, hΔ.traceNorm_eq_sum_abs_eigenvalues]
  have hdiag_tr : (Q * Matrix.diagonal fun i ↦ (e i : ℂ)).trace.re = ∑ i : ι, (Q i i).re * e i := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_diagonal]
  rw [hdiag_tr]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbound : |(Q i i).re| ≤ 1 := by
    let Umat : Matrix ι ι ℂ := U
    let A : Matrix ι ι ℂ := Umatᴴ * M.effect false * Umat
    let B : Matrix ι ι ℂ := Umatᴴ * M.effect true * Umat
    have hQ : Q = A - B := by
      simp only [Q, A, B, Umat, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, POVM.observable]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hA_psd : A.PosSemidef := (M.posSemidef false).conjTranspose_mul_mul_same Umat
    have hB_psd : B.PosSemidef := (M.posSemidef true).conjTranspose_mul_mul_same Umat
    have hA_nn : 0 ≤ (A i i).re := by
      have h := POVM.densityProb_nonneg (POVM.basis : POVM ι ι) hA_psd i
      rwa [POVM.densityProb_basis] at h
    have hB_nn : 0 ≤ (B i i).re := by
      have h := POVM.densityProb_nonneg (POVM.basis : POVM ι ι) hB_psd i
      rwa [POVM.densityProb_basis] at h
    have hAB : A + B = 1 := by
      simp only [A, B]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      have hsum : M.effect false + M.effect true = 1 := by
        have h := M.sum_effect
        rw [Fintype.sum_bool] at h
        simpa [add_comm] using h
      rw [hsum, Matrix.mul_one]
      have hu := (Matrix.mem_unitaryGroup_iff').mp U.property
      simpa [Matrix.star_eq_conjTranspose] using hu
    have hAB_re : (A i i).re + (B i i).re = 1 := by
      have h := congr_arg Complex.re (congr_fun (congr_fun hAB i) i)
      simpa using h
    rw [hQ, Matrix.sub_apply, Complex.sub_re, abs_le]
    constructor <;> linarith
  calc (Q i i).re * e i
      ≤ |(Q i i).re * e i| := le_abs_self _
    _ = |(Q i i).re| * |e i| := abs_mul _ _
    _ ≤ 1 * |e i| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ = |e i| := one_mul _

/-- **Theorem 3.1 (`thm:helstrom`, upper bound)**: for any density operators `σ₀, σ₁`, priors
`π₀, π₁` summing to `1`, and any two-outcome POVM `M`, the success probability is at most
`½ (1 + ‖π₀ σ₀ - π₁ σ₁‖₁)`. -/
theorem helstrom_success_le_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} (hπ : π₀ + π₁ = 1) {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) (M : POVM Bool ι) :
    binarySuccessProb π₀ π₁ σ₀ σ₁ M ≤
      (1 / 2 : ℝ) * (1 + ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).traceNorm) := by
  rw [binarySuccessProb_eq_half_add_observable π₀ π₁ hπ hσ₀ hσ₁ M]
  have hΔ := isHermitian_weighted_sub hσ₀.posSemidef.isHermitian hσ₁.posSemidef.isHermitian π₀ π₁
  have hle := re_trace_observable_mul_le_traceNorm M hΔ
  linarith

/-- **Theorem 3.1 (`thm:helstrom`, attainment)**: the projective Helstrom measurement
`helstromWeightedPOVM` achieves success probability `½ (1 + ‖π₀ σ₀ - π₁ σ₁‖₁)`. -/
theorem helstromWeightedPOVM_success {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} (hπ : π₀ + π₁ = 1) {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) :
    let hΔ := isHermitian_weighted_sub hσ₀.posSemidef.isHermitian hσ₁.posSemidef.isHermitian π₀ π₁
    binarySuccessProb π₀ π₁ σ₀ σ₁ (helstromWeightedPOVM hΔ) =
      (1 / 2 : ℝ) * (1 + ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).traceNorm) := by
  intro hΔ
  rw [binarySuccessProb_eq_half_add_observable π₀ π₁ hπ hσ₀ hσ₁ (helstromWeightedPOVM hΔ)]
  have hobs : (helstromWeightedPOVM hΔ).observable = helstromObservable hΔ :=
    POVM.observable_ofObservable _ _ _
  rw [hobs, re_trace_helstromObservable_mul_sub hΔ]

/-- **Theorem 3.1 (`thm:helstrom`, equal-prior specialization)**: for equal priors `π₀ = π₁ = 1/2`,
`½ (1 + ‖½ σ₀ - ½ σ₁‖₁) = ½ (1 + ½ ‖σ₀ - σ₁‖₁) = ½ (1 + traceDistance σ₀ σ₁)`. -/
theorem helstrom_equal_prior_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₀ σ₁ : Matrix ι ι ℂ) :
    (1 / 2 : ℝ) * (1 + (((1 / 2 : ℝ) : ℂ) • σ₀ - ((1 / 2 : ℝ) : ℂ) • σ₁).traceNorm) =
      (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (σ₀ - σ₁).traceNorm) := by
  have hsub : ((1 / 2 : ℝ) : ℂ) • σ₀ - ((1 / 2 : ℝ) : ℂ) • σ₁ =
      ((1 / 2 : ℝ) : ℂ) • (σ₀ - σ₁) := by
    rw [smul_sub]
  rw [hsub, Matrix.traceNorm_smul]
  norm_num

/-- **Theorem 3.1 (`thm:helstrom`, packaged statement)**: Helstrom optimal binary test for
arbitrary priors `π₀, π₁`, establishing optimality of the projective positive-part measurement,
attainment of `P_succ⋆ = ½ (1 + ‖Δ‖₁)`, and the equal-prior formula
`P_succ⋆ = ½ (1 + ½ ‖σ₀ - σ₁‖₁)`. -/
theorem helstrom_optimal_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₀ π₁ : ℝ} (hπ : π₀ + π₁ = 1) {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) :
    let hΔ := isHermitian_weighted_sub hσ₀.posSemidef.isHermitian hσ₁.posSemidef.isHermitian π₀ π₁
    (∀ M : POVM Bool ι,
      binarySuccessProb π₀ π₁ σ₀ σ₁ M ≤
        (1 / 2 : ℝ) * (1 + ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).traceNorm)) ∧
    binarySuccessProb π₀ π₁ σ₀ σ₁ (helstromWeightedPOVM hΔ) =
      (1 / 2 : ℝ) * (1 + ((π₀ : ℂ) • σ₀ - (π₁ : ℂ) • σ₁).traceNorm) ∧
    (helstromWeightedPOVM hΔ).effect false * (helstromWeightedPOVM hΔ).effect false =
      (helstromWeightedPOVM hΔ).effect false ∧
    (helstromWeightedPOVM hΔ).effect true = 1 - (helstromWeightedPOVM hΔ).effect false := by
  intro hΔ
  exact ⟨helstrom_success_le_general hπ hσ₀ hσ₁,
    helstromWeightedPOVM_success hπ hσ₀ hσ₁,
    helstromWeightedPOVM_effect_false_mul_self hΔ,
    helstromWeightedPOVM_effect_true_eq_one_sub hΔ⟩

/-! ### Density-matrix upper bound `σ ≤ 1` -/

/-- Every density matrix `σ` satisfies `σ ≤ 1` in the Loewner order, i.e., `(1 - σ).PosSemidef`. -/
theorem isDensityMatrix_one_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) : (1 - σ).PosSemidef := by
  have hH := hσ.posSemidef.isHermitian
  let U := hH.eigenvectorUnitary
  have htr : ∑ i : ι, hH.eigenvalues i = 1 := by
    have h1 : σ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
      simpa using hH.trace_eq_sum_eigenvalues
    have h2 : (∑ i : ι, (hH.eigenvalues i : ℂ)).re = (1 : ℂ).re := by
      rw [← h1, hσ.trace_eq_one]
    simpa [Complex.re_sum] using h2
  have heig_le : ∀ i : ι, hH.eigenvalues i ≤ 1 := fun i ↦ by
    rw [← htr]
    exact Finset.single_le_sum (fun j _ ↦ hσ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdiag : (Matrix.diagonal fun i : ι ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (heig_le i)
  have hEq : 1 - σ = (U : Matrix ι ι ℂ) *
      (Matrix.diagonal fun i : ι ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    have hspec : σ = (U : Matrix ι ι ℂ) *
        (Matrix.diagonal fun i : ι ↦ (hH.eigenvalues i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
      have hu := (Matrix.mem_unitaryGroup_iff).mp U.property
      simpa [Matrix.star_eq_conjTranspose] using hu
    calc 1 - σ
        = (U : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ -
            (U : Matrix ι ι ℂ) * (Matrix.diagonal fun i : ι ↦ (hH.eigenvalues i : ℂ)) *
              (U : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.mul_one, hUU, ← hspec]
      _ = (U : Matrix ι ι ℂ) *
            ((1 : Matrix ι ι ℂ) - Matrix.diagonal fun i : ι ↦ (hH.eigenvalues i : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [h]
  rw [hEq]
  exact hdiag.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)

/-! ### Perfect distinguishability and orthogonal supports (for Proposition 4.6(1)) -/

/-- Two quantum states `σ₀, σ₁` are perfectly distinguishable if there exists a two-outcome POVM
identifying `σ₀` with probability `1` and `σ₁` with probability `1` (`main.tex`, Prop. 4.6(1)). -/
@[expose] def ArePerfectlyDistinguishable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₀ σ₁ : Matrix ι ι ℂ) : Prop :=
  ∃ M : POVM Bool ι, M.densityProb σ₀ false = 1 ∧ M.densityProb σ₁ true = 1

/-- Two operators `σ₀, σ₁` have orthogonal supports if their ranges are mutually orthogonal in
`EuclideanSpace ℂ ι` (`main.tex`, Prop. 4.6(1)). -/
@[expose] def HaveOrthogonalSupports {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₀ σ₁ : Matrix ι ι ℂ) : Prop :=
  ∀ x y : EuclideanSpace ℂ ι, inner ℂ (σ₀.toEuclideanLin x) (σ₁.toEuclideanLin y) = 0

/-- For Hermitian matrices, orthogonality of supports is equivalent to `σ₀ * σ₁ = 0`. -/
theorem haveOrthogonalSupports_iff_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : σ₀.IsHermitian) :
    HaveOrthogonalSupports σ₀ σ₁ ↔ σ₀ * σ₁ = 0 := by
  classical
  have hinner : ∀ x y : EuclideanSpace ℂ ι,
      inner ℂ (σ₀.toEuclideanLin x) (σ₁.toEuclideanLin y) =
        star x.ofLp ⬝ᵥ ((σ₀ * σ₁) *ᵥ y.ofLp) := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (σ₁ *ᵥ y.ofLp) ⬝ᵥ star (σ₀ *ᵥ x.ofLp) = _
    rw [dotProduct_comm, Matrix.star_mulVec, hσ₀.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  constructor
  · intro h
    ext i j
    have hij := h (ket i) (ket j)
    rw [hinner] at hij
    have hlhs : star (ket i).ofLp ⬝ᵥ ((σ₀ * σ₁) *ᵥ (ket j).ofLp) = (σ₀ * σ₁) i j := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, one_mul]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [ket_apply]
        · intro k _ hk; simp [ket_apply, hk]
        · intro h'; exact (h' (Finset.mem_univ j)).elim
      · intro k _ hk; simp [ket_apply, hk]
      · intro h'; exact (h' (Finset.mem_univ i)).elim
    simpa [hlhs] using hij
  · intro h x y
    rw [hinner, h, Matrix.zero_mulVec, dotProduct_zero]

/-- Density matrices with `σ₀ * σ₁ = 0` have trace distance `1`. -/
theorem traceDistance_eq_one_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁)
    (h0 : σ₀ * σ₁ = 0) : traceDistance σ₀ σ₁ = 1 := by
  have h10 : σ₁ * σ₀ = 0 := by
    have h := congr_arg Matrix.conjTranspose h0
    rwa [Matrix.conjTranspose_mul, hσ₀.posSemidef.isHermitian.eq,
      hσ₁.posSemidef.isHermitian.eq, Matrix.conjTranspose_zero] at h
  have hsq : (σ₀ - σ₁)ᴴ * (σ₀ - σ₁) = (σ₀ + σ₁) ^ 2 := by
    rw [Matrix.conjTranspose_sub, hσ₀.posSemidef.isHermitian.eq,
      hσ₁.posSemidef.isHermitian.eq, sq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h0, h10,
      sub_zero, zero_sub, add_zero, zero_add, sub_neg_eq_add]
  have hnonneg : (0 : Matrix ι ι ℂ) ≤ σ₀ + σ₁ :=
    (hσ₀.posSemidef.add hσ₁.posSemidef).nonneg
  have hsqrt : CFC.sqrt ((σ₀ - σ₁)ᴴ * (σ₀ - σ₁)) = σ₀ + σ₁ := by
    rw [hsq]
    exact CFC.sqrt_sq (σ₀ + σ₁) hnonneg
  rw [traceDistance, Matrix.traceNorm, hsqrt, Matrix.trace_add, hσ₀.trace_eq_one,
    hσ₁.trace_eq_one]
  norm_num

/-- Density matrices at trace distance `1` are perfectly distinguishable (via `helstromPOVM`). -/
theorem arePerfectlyDistinguishable_of_traceDistance_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁)
    (hdist : traceDistance σ₀ σ₁ = 1) : ArePerfectlyDistinguishable σ₀ σ₁ := by
  let hΔ := hσ₀.posSemidef.isHermitian.sub hσ₁.posSemidef.isHermitian
  refine ⟨helstromPOVM hΔ, ?_⟩
  have hsucc := helstromPOVM_success hσ₀ hσ₁
  dsimp only at hsucc
  rw [hdist] at hsucc
  have h0_le : (helstromPOVM hΔ).densityProb σ₀ false ≤ 1 := by
    have hsum := (helstromPOVM hΔ).sum_densityProb σ₀
    rw [Fintype.sum_bool, hσ₀.trace_eq_one, Complex.one_re] at hsum
    have hnn := (helstromPOVM hΔ).densityProb_nonneg hσ₀.posSemidef true
    linarith
  have h1_le : (helstromPOVM hΔ).densityProb σ₁ true ≤ 1 := by
    have hsum := (helstromPOVM hΔ).sum_densityProb σ₁
    rw [Fintype.sum_bool, hσ₁.trace_eq_one, Complex.one_re] at hsum
    have hnn := (helstromPOVM hΔ).densityProb_nonneg hσ₁.posSemidef false
    linarith
  constructor <;> linarith

/-- Perfectly distinguishable density matrices satisfy `σ₀ * σ₁ = 0`. -/
theorem mul_eq_zero_of_arePerfectlyDistinguishable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁)
    (hdist : ArePerfectlyDistinguishable σ₀ σ₁) : σ₀ * σ₁ = 0 := by
  rcases hdist with ⟨M, hM0, hM1⟩
  have hsum0 := M.sum_densityProb σ₀
  rw [Fintype.sum_bool, hσ₀.trace_eq_one, Complex.one_re] at hsum0
  have hzero0 : M.densityProb σ₀ true = 0 := by linarith
  have hsum1 := M.sum_densityProb σ₁
  rw [Fintype.sum_bool, hσ₁.trace_eq_one, Complex.one_re] at hsum1
  have hzero1 : M.densityProb σ₁ false = 0 := by linarith
  have htr_eq_zero : ∀ {A B : Matrix ι ι ℂ}, A.PosSemidef → B.PosSemidef →
      (A * B).trace.re = 0 → A * B = 0 := fun {A B} hA hB hre ↦ by
    have hnn : (0 : ℂ) ≤ (A * B).trace := Matrix.PosSemidef.trace_mul_nonneg hA hB
    have him : (A * B).trace.im = 0 := by
      have := Complex.le_def.mp hnn
      exact this.2.symm
    have hcz : (A * B).trace = 0 := Complex.ext hre him
    exact (Matrix.PosSemidef.trace_mul_eq_zero_iff hA hB).mp hcz
  have hE1_σ0 : M.effect true * σ₀ = 0 :=
    htr_eq_zero (M.posSemidef true) hσ₀.posSemidef hzero0
  have hσ0_E1 : σ₀ * M.effect true = 0 := by
    have h := congr_arg Matrix.conjTranspose hE1_σ0
    rwa [Matrix.conjTranspose_mul, hσ₀.posSemidef.isHermitian.eq,
      (M.posSemidef true).isHermitian.eq, Matrix.conjTranspose_zero] at h
  have hE0_σ1 : M.effect false * σ₁ = 0 :=
    htr_eq_zero (M.posSemidef false) hσ₁.posSemidef hzero1
  have hEsum : M.effect false + M.effect true = 1 := by
    have h := M.sum_effect
    rw [Fintype.sum_bool] at h
    simpa [add_comm] using h
  calc σ₀ * σ₁
      = σ₀ * (M.effect false + M.effect true) * σ₁ := by rw [hEsum, Matrix.mul_one]
    _ = σ₀ * (M.effect false * σ₁) + (σ₀ * M.effect true) * σ₁ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hE0_σ1, hσ0_E1, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Two density matrices have trace distance `1` if and only if they are perfectly
distinguishable. -/
theorem traceDistance_eq_one_iff_perfectlyDistinguishable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) :
    traceDistance σ₀ σ₁ = 1 ↔ ArePerfectlyDistinguishable σ₀ σ₁ :=
  ⟨arePerfectlyDistinguishable_of_traceDistance_eq_one hσ₀ hσ₁,
    fun h ↦ traceDistance_eq_one_of_mul_eq_zero hσ₀ hσ₁
      (mul_eq_zero_of_arePerfectlyDistinguishable hσ₀ hσ₁ h)⟩

/-- Two density matrices have trace distance `1` if and only if their supports are orthogonal. -/
theorem traceDistance_eq_one_iff_orthogonalSupports {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) :
    traceDistance σ₀ σ₁ = 1 ↔ HaveOrthogonalSupports σ₀ σ₁ := by
  rw [traceDistance_eq_one_iff_perfectlyDistinguishable hσ₀ hσ₁,
    haveOrthogonalSupports_iff_mul_eq_zero hσ₀.posSemidef.isHermitian]
  exact ⟨mul_eq_zero_of_arePerfectlyDistinguishable hσ₀ hσ₁,
    fun h ↦ arePerfectlyDistinguishable_of_traceDistance_eq_one hσ₀ hσ₁
      (traceDistance_eq_one_of_mul_eq_zero hσ₀ hσ₁ h)⟩

/-- Two density matrices are perfectly distinguishable if and only if their supports are
orthogonal (`main.tex`, Proposition 4.6(1)). -/
theorem perfectlyDistinguishable_iff_orthogonalSupports {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ₀ σ₁ : Matrix ι ι ℂ} (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁) :
    ArePerfectlyDistinguishable σ₀ σ₁ ↔ HaveOrthogonalSupports σ₀ σ₁ :=
  (traceDistance_eq_one_iff_perfectlyDistinguishable hσ₀ hσ₁).symm.trans
    (traceDistance_eq_one_iff_orthogonalSupports hσ₀ hσ₁)

end Papers.arxiv_2512_18526
