module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_17697.AuxFoundations

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Underdispersion, Non-Equivalence of VI and MAP, and Variational Laplace Disambiguation

Formalization of three structural appendices of Janis Keck, *Frequentist Asymptotics of Variational
Laplace* (`arXiv:2507.17697`):

1. **Diagonal Gaussian underdispersion** (`sec:entropy`, Eq. `underdisp`): KL optimality and
   uniqueness of `N(m₂, optDiagCov S₂)`, Hadamard determinant bound, entropy underdispersion, and
   a strict `2 × 2` correlated witness.
2. **Non-equivalence of VI and MAP** (`appendix:nonequivalence`): Gaussian MGF, closed-form
   Gaussian ELBO and derivatives for `y | θ ~ N(exp θ, 1)`, log-joint derivative, and
   impossibility of simultaneous VI/MAP stationarity or local maximization for all `y ≤ 0`.
3. **Variational Laplace disambiguation** (`sec:disambiguation`, `sec:linearlaplace`): linearized
   quadratic-form expectation, unique optimal covariance `(Jᵀ P_mat J + S_θ⁻¹)⁻¹`, completing-the-
   square Gaussian posterior updates (linearized and linear), and the conjugate Gamma update.

## Main declarations

All in `Papers.arxiv_2507_17697`: `optDiagCov`, `posDef_optDiagCov`,
`klDiv_multivariateGaussian_optDiagCov_le`, `klDiv_multivariateGaussian_optDiagCov_eq_iff`,
`det_optDiagCov_le`, `relDiffEntropy_optDiagCov_le`, `relDiffEntropy_optDiagCov_fisher_le`,
`strict_underdispersion_fin_two`, `integral_exp_mul_gaussianReal`, `expModelLogJoint`,
`expModelElbo`, `expModelElbo_eq`, `hasDerivAt_expModelElbo_mean`, `hasDerivAt_expModelElbo_var`,
`hasDerivAt_expModelLogJoint`, `exp_mean_eq_of_simultaneous_stationarity`,
`no_simultaneous_vi_and_map_stationarity`, `not_isLocalMax_expModelElbo_and_logJoint`,
`integral_linearized_quadForm_eq_add_trace`, `posDef_linearizedPrecision`, `linearizedElboCov_le`,
`linearizedElboCov_eq_iff`, `completing_the_square_linearized`,
`withDensity_exp_linearized_eq_multivariateGaussian`, `completing_the_square_linear`,
`withDensity_exp_linear_eq_multivariateGaussian`, `log_det_smul_posDef`,
`gammaUpdate_logDensity_eq`, `gammaUpdateUnnorm`, `withDensity_gammaUpdate_eq_gammaMeasure`,
`integral_id_gammaUpdate`.

## Source correspondence

* `\label{sec:entropy}`, `\label{proofunderdisp}` (`thesis.tex`, L846,
  L2594–2648): Section 1.
* `\label{appendix:nonequivalence}` (`thesis.tex`, L875, L2649–2701): Section 2.
* `\label{sec:disambiguation}`,
  `\label{sec:linearlaplace}` (`thesis.tex`, L2936–3228): Section 3.

## Formalization Notes

Minor typographical slips appear in intermediate displays of `thesis.tex` (`arXiv:2507.17697`):
subtracting the stationarity equations in `\label{appendix:nonequivalence}` yields
`exp μ = y * (exp (v / 2) - 1) / (exp (2 * v) - 1)` rather than `1/2 - exp(σ²)` at L2694–2696
(the non-existence conclusion holds for all `y ≤ 0`), and in `\label{completesquare2}` /
`\label{sec:linearlaplace}` (L3122–3123, L3147) the posterior mean multiplies by `S*` (not `(S*)⁻¹`)
and uses `m_θ` (not `μ_θ`). All statements below formalize the exact identities.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Underdispersion of Diagonal Gaussian Approximations (`sec:entropy`, L2594–2648) -/

section Underdispersion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Optimal diagonal covariance matrix minimizing `D_KL(N(·, diag σ) ‖ N(m₂, S₂))`: its `j`-th
diagonal entry is `(S₂⁻¹ j j)⁻¹` (`sec:entropy`, L2628). -/
noncomputable def optDiagCov (S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ (S₂⁻¹ j j)⁻¹

/-- Definitional unfolding of `optDiagCov`. -/
theorem optDiagCov_def (S₂ : Matrix ι ι ℝ) :
    optDiagCov S₂ = Matrix.diagonal fun j ↦ (S₂⁻¹ j j)⁻¹ := by rfl

/-- Diagonal entry evaluation of `optDiagCov`. -/
@[simp] theorem optDiagCov_apply_diag (S₂ : Matrix ι ι ℝ) (j : ι) :
    optDiagCov S₂ j j = (S₂⁻¹ j j)⁻¹ := by simp [optDiagCov_def]

/-- Off-diagonal entries of `optDiagCov` vanish. -/
theorem optDiagCov_apply_ne (S₂ : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    optDiagCov S₂ i j = 0 := by simp [optDiagCov_def, h]

/-- If `S₂` is positive definite, then `optDiagCov S₂` is positive definite. -/
theorem posDef_optDiagCov {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) : (optDiagCov S₂).PosDef := by
  rw [optDiagCov_def, Matrix.posDef_diagonal_iff]
  exact fun _ ↦ inv_pos.mpr hS₂.inv.diag_pos

/-- Determinant of `optDiagCov S₂` equals `(∏ j, S₂⁻¹ j j)⁻¹`. -/
theorem det_optDiagCov (S₂ : Matrix ι ι ℝ) : (optDiagCov S₂).det = (∏ j : ι, S₂⁻¹ j j)⁻¹ := by
  rw [optDiagCov_def, Matrix.det_diagonal, Finset.prod_inv_distrib]

private lemma sub_one_sub_log_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma sub_one_sub_log_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    x - 1 - Real.log x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  by_contra hne
  have hlt : x < Real.exp (x - 1) := by
    simpa [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr hne)
  linarith [show Real.log x < x - 1 by simpa [Real.log_exp] using Real.log_lt_log hx hlt]

private lemma inner_toEuclideanLin_posDef_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, A.toEuclideanLin v⟫ := by
  have heq : ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (A.toEuclideanLin v).ofLp i * v.ofLp i = v.ofLp i * A.mulVec v.ofLp i
    rw [mul_comm, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [heq]; exact hA.dotProduct_mulVec_pos fun h ↦ hv (by ext i; exact congrFun h i)

private lemma inner_toEuclideanLin_posDef_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, A.toEuclideanLin v⟫ :=
  if hv : v = 0 then by simp [hv] else (inner_toEuclideanLin_posDef_pos hA hv).le

private lemma inner_toEuclideanLin_posDef_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) : ⟪v, A.toEuclideanLin v⟫ = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by by_contra hv; linarith [inner_toEuclideanLin_posDef_pos hA hv],
    by rintro rfl; simp⟩

/-- Exact Pythagorean-type KL decomposition for diagonal Gaussian approximations
(`sec:entropy`, L2608–2632). -/
theorem toReal_klDiv_multivariateGaussian_diagonal_eq (m₁ m₂ : EuclideanSpace ℝ ι)
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian m₁ (Matrix.diagonal σ)) (multivariateGaussian m₂ S₂)).toReal =
      (klDiv (multivariateGaussian m₂ (optDiagCov S₂)) (multivariateGaussian m₂ S₂)).toReal +
        2⁻¹ * ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) +
        2⁻¹ * ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
  have hS₁ : (Matrix.diagonal σ).PosDef := Matrix.posDef_diagonal_iff.mpr hσ
  have hOpt : (optDiagCov S₂).PosDef := posDef_optDiagCov hS₂
  have hinv_diag : ∀ j : ι, 0 < S₂⁻¹ j j := fun _ ↦ hS₂.inv.diag_pos
  have htr_diag : (S₂⁻¹ * Matrix.diagonal σ).trace = ∑ j : ι, S₂⁻¹ j j * σ j := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have htr_opt : (S₂⁻¹ * optDiagCov S₂).trace = (Fintype.card ι : ℝ) := by
    rw [optDiagCov_def]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, fun j ↦ (hinv_diag j).ne']
  have hlog_diff :
      Real.log (S₂.det / (Matrix.diagonal σ).det) - Real.log (S₂.det / (optDiagCov S₂).det) =
        -∑ j : ι, Real.log (S₂⁻¹ j j * σ j) := by
    rw [Real.log_div hS₂.det_pos.ne' hS₁.det_pos.ne',
      Real.log_div hS₂.det_pos.ne' hOpt.det_pos.ne', det_optDiagCov, Real.log_inv,
      Real.log_prod fun j _ ↦ (hinv_diag j).ne', Matrix.det_diagonal,
      Real.log_prod fun j _ ↦ (hσ j).ne',
      show ∑ j : ι, Real.log (S₂⁻¹ j j * σ j) =
          ∑ j : ι, Real.log (S₂⁻¹ j j) + ∑ j : ι, Real.log (σ j) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Real.log_mul (hinv_diag j).ne' (hσ j).ne']
    ring
  rw [InformationTheory.toReal_klDiv_multivariateGaussian m₁ m₂ hS₁ hS₂,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m₂ hOpt hS₂,
    htr_diag, htr_opt, show ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) =
      (∑ j : ι, S₂⁻¹ j j * σ j) - (Fintype.card ι : ℝ) - ∑ j : ι, Real.log (S₂⁻¹ j j * σ j) by
      simp [Finset.sum_sub_distrib]]
  linarith

/-- **KL optimality of the optimal diagonal Gaussian approximation** (`sec:entropy`, L2608–2632). -/
theorem klDiv_multivariateGaussian_optDiagCov_le (m₁ m₂ : EuclideanSpace ℝ ι)
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian m₂ (optDiagCov S₂)) (multivariateGaussian m₂ S₂) ≤
      klDiv (multivariateGaussian m₁ (Matrix.diagonal σ)) (multivariateGaussian m₂ S₂) := by
  rw [← ENNReal.toReal_le_toReal
      (InformationTheory.klDiv_multivariateGaussian_ne_top (posDef_optDiagCov hS₂) hS₂)
      (InformationTheory.klDiv_multivariateGaussian_ne_top (Matrix.posDef_diagonal_iff.mpr hσ) hS₂),
    toReal_klDiv_multivariateGaussian_diagonal_eq m₁ m₂ hσ hS₂]
  have hsum : 0 ≤ ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) :=
    Finset.sum_nonneg fun j _ ↦ sub_one_sub_log_nonneg (mul_pos hS₂.inv.diag_pos (hσ j))
  linarith [inner_toEuclideanLin_posDef_nonneg hS₂.inv (m₂ - m₁)]

/-- **Uniqueness of the KL-optimal diagonal Gaussian approximation** (`sec:entropy`, L2613–2632). -/
theorem klDiv_multivariateGaussian_optDiagCov_eq_iff (m₁ m₂ : EuclideanSpace ℝ ι)
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) :
    klDiv (multivariateGaussian m₁ (Matrix.diagonal σ)) (multivariateGaussian m₂ S₂) =
        klDiv (multivariateGaussian m₂ (optDiagCov S₂)) (multivariateGaussian m₂ S₂) ↔
      m₁ = m₂ ∧ ∀ j : ι, σ j = (S₂⁻¹ j j)⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff'
      (InformationTheory.klDiv_multivariateGaussian_ne_top (Matrix.posDef_diagonal_iff.mpr hσ) hS₂)
      (InformationTheory.klDiv_multivariateGaussian_ne_top (posDef_optDiagCov hS₂) hS₂),
    toReal_klDiv_multivariateGaussian_diagonal_eq m₁ m₂ hσ hS₂]
  have hterm : ∀ j : ι, 0 ≤ S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j) :=
    fun j ↦ sub_one_sub_log_nonneg (mul_pos hS₂.inv.diag_pos (hσ j))
  have hsum_nn : 0 ≤ ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  have hquad_nn := inner_toEuclideanLin_posDef_nonneg hS₂.inv (m₂ - m₁)
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hσ_eq⟩ ↦ ?_⟩
  · have hsum0 : ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) = 0 := by linarith
    have hquad0 : ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫ = 0 := by linarith
    refine ⟨(sub_eq_zero.mp
        ((inner_toEuclideanLin_posDef_eq_zero_iff hS₂.inv (m₂ - m₁)).mp hquad0)).symm, fun j ↦ ?_⟩
    exact eq_inv_of_mul_eq_one_right ((sub_one_sub_log_eq_zero_iff
      (mul_pos hS₂.inv.diag_pos (hσ j))).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm k).mp hsum0 j (Finset.mem_univ j)))
  · subst hm
    have hsum0 : ∑ j : ι, (S₂⁻¹ j j * σ j - 1 - Real.log (S₂⁻¹ j j * σ j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hσ_eq j, mul_inv_cancel₀ hS₂.inv.diag_pos.ne', Real.log_one]; ring
    simp [hsum0]

/-- **Hadamard determinant inequality for `optDiagCov`** (Eq. `proofunderdisp`, L2636–2639). -/
theorem det_optDiagCov_le {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) : (optDiagCov S₂).det ≤ S₂.det := by
  have hhad : S₂⁻¹.det ≤ ∏ j : ι, S₂⁻¹ j j := hS₂.inv.posSemidef.det_le_prod_diag
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hhad
  rw [det_optDiagCov]; simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hS₂.det_pos) hhad

/-- **Differential entropy underdispersion** (`sec:entropy`, L2644). -/
theorem relDiffEntropy_optDiagCov_le (m₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ}
    (hS₂ : S₂.PosDef) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian m₂ (optDiagCov S₂)) ≤
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) (multivariateGaussian m₂ S₂) := by
  have hOpt : (optDiagCov S₂).PosDef := posDef_optDiagCov hS₂
  rw [relDiffEntropy_multivariateGaussian m₂ hOpt, relDiffEntropy_multivariateGaussian m₂ hS₂,
    EReal.coe_le_coe_iff]
  linarith [Real.log_le_log hOpt.det_pos (det_optDiagCov_le hS₂)]

/-- **Fisher-information specialization of entropy underdispersion** (Eq. `underdisp`, L846). -/
theorem relDiffEntropy_optDiagCov_fisher_le {n : ℕ} (hn : 0 < n) (θ_hat : EuclideanSpace ℝ ι)
    {I₀ : Matrix ι ι ℝ} (hI₀ : I₀.PosDef) :
    let S₂ : Matrix ι ι ℝ := (n : ℝ)⁻¹ • I₀⁻¹
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian θ_hat (optDiagCov S₂)) ≤
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) (multivariateGaussian θ_hat S₂) :=
  relDiffEntropy_optDiagCov_le θ_hat (hI₀.inv.smul (inv_pos.mpr (Nat.cast_pos.mpr hn)))

/-- Non-degenerate strict underdispersion witness on `EuclideanSpace ℝ (Fin 2)` for
`S₂ = [[2, 1], [1, 2]]`, where `(optDiagCov S₂).det = 9/4 < 3 = S₂.det`. -/
theorem strict_underdispersion_fin_two :
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    (S₂.PosDef ∧ (optDiagCov S₂).det = 9 / 4 ∧ S₂.det = 3 ∧
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (multivariateGaussian 0 (optDiagCov S₂)) <
        relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (multivariateGaussian 0 S₂)) := by
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hS₂_eq : S₂ = Matrix.oppenheimSeparationMatrix ℝ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
  have hS₂ : S₂.PosDef := hS₂_eq ▸ Matrix.posDef_oppenheimSeparationMatrix ℝ
  have hdet : S₂.det = 3 := hS₂_eq ▸ Matrix.det_oppenheimSeparationMatrix ℝ
  have hinv_eq : S₂⁻¹ = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else -(1 / 3) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet_opt : (optDiagCov S₂).det = 9 / 4 := by
    rw [det_optDiagCov, hinv_eq, Fin.prod_univ_two]; norm_num
  refine ⟨hS₂, hdet_opt, hdet, ?_⟩
  rw [relDiffEntropy_multivariateGaussian 0 (posDef_optDiagCov hS₂),
    relDiffEntropy_multivariateGaussian 0 hS₂, EReal.coe_lt_coe_iff, hdet_opt, hdet]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 4) (by norm_num : (9 / 4 : ℝ) < 3)]

end Underdispersion

/-! ### 2. Non-Equivalence of VI and MAP (`appendix:nonequivalence`, L2649–2701) -/

section NonEquivalence

/-- **Gaussian exponential moment (MGF)** (`appendix:nonequivalence`, L2664). -/
theorem integral_exp_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    ∫ θ, Real.exp (c * θ) ∂(gaussianReal μ v) = Real.exp (c * μ + c ^ 2 * (v : ℝ) / 2) := by
  have h := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := μ) (v := v)) c
  simpa only [mgf, mul_comm μ c, mul_comm (v : ℝ) (c ^ 2)] using h

/-- Exact log-joint density `ln (p(y | θ) * p(θ))` for `p(y | θ) = N(y; exp θ, 1)` and
`p(θ) = N(θ; m_θ, s_θ²)` (`appendix:nonequivalence`, L2653–2658). -/
noncomputable def expModelLogJoint (y m_θ s_θ θ : ℝ) : ℝ :=
  Real.log (gaussianPDFReal (Real.exp θ) 1 y * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal θ)

/-- Definitional unfolding of `expModelLogJoint`. -/
theorem expModelLogJoint_def (y m_θ s_θ θ : ℝ) :
    expModelLogJoint y m_θ s_θ θ =
      Real.log (gaussianPDFReal (Real.exp θ) 1 y * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal θ) := by
  rfl

/-- Exact algebraic expansion of `expModelLogJoint` for `s_θ > 0`. -/
theorem expModelLogJoint_eq {s_θ : ℝ} (hs : 0 < s_θ) (y m_θ θ : ℝ) :
    expModelLogJoint y m_θ s_θ θ =
      y * Real.exp θ - 2⁻¹ * Real.exp (2 * θ) - 2⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 -
        2⁻¹ * y ^ 2 - Real.log (2 * Real.pi) - Real.log s_θ := by
  have hs2 : 0 < s_θ ^ 2 := sq_pos_of_pos hs
  have h1 := gaussianPDFReal_pos (Real.exp θ) 1 y one_ne_zero
  have h2 := gaussianPDFReal_pos m_θ (s_θ ^ 2).toNNReal θ (Real.toNNReal_pos.mpr hs2).ne'
  rw [expModelLogJoint_def, Real.log_mul h1.ne' h2.ne', gaussianPDFReal, gaussianPDFReal,
    Real.coe_toNNReal _ hs2.le]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_exp, Real.log_exp, Real.log_mul (by positivity) hs2.ne', Real.log_pow, Nat.cast_ofNat]
  rw [show (y - Real.exp θ) ^ 2 = y ^ 2 - 2 * y * Real.exp θ + Real.exp (2 * θ) by
    rw [sub_sq, sq (Real.exp θ), ← Real.exp_add, ← two_mul]]
  field_simp [hs.ne']
  ring

/-- Exact Gaussian ELBO `E_q[ln p(y, θ)] + H(q)` for `q = N(μ, v)` (`appendix:nonequivalence`,
L2660–2670). -/
noncomputable def expModelElbo (y m_θ s_θ μ v : ℝ) : ℝ :=
  ∫ θ, expModelLogJoint y m_θ s_θ θ ∂(gaussianReal μ v.toNNReal) +
    (relDiffEntropy (volume : Measure ℝ) (gaussianReal μ v.toNNReal)).toReal

/-- Definitional unfolding of `expModelElbo`. -/
theorem expModelElbo_def (y m_θ s_θ μ v : ℝ) :
    expModelElbo y m_θ s_θ μ v =
      ∫ θ, expModelLogJoint y m_θ s_θ θ ∂(gaussianReal μ v.toNNReal) +
        (relDiffEntropy (volume : Measure ℝ) (gaussianReal μ v.toNNReal)).toReal := by rfl

/-- **Closed-form Gaussian ELBO** (`appendix:nonequivalence`, Eq. L2669) for `s_θ > 0`, `v > 0`. -/
theorem expModelElbo_eq {s_θ v : ℝ} (hs : 0 < s_θ) (hv : 0 < v) (y m_θ μ : ℝ) :
    expModelElbo y m_θ s_θ μ v =
      y * Real.exp (μ + v / 2) - 2⁻¹ * Real.exp (2 * μ + 2 * v) -
        2⁻¹ * (μ - m_θ) ^ 2 / s_θ ^ 2 - 2⁻¹ * v / s_θ ^ 2 + 2⁻¹ * Real.log v +
        (2⁻¹ - 2⁻¹ * y ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - Real.log s_θ) := by
  set vn : ℝ≥0 := v.toNNReal; have hvn_coe : (vn : ℝ) = v := Real.coe_toNNReal v hv.le
  have hent : (relDiffEntropy (volume : Measure ℝ) (gaussianReal μ vn)).toReal =
      2⁻¹ * Real.log (2 * Real.pi) + 2⁻¹ + 2⁻¹ * Real.log v := by
    have h := InformationTheory.diffEntropy_gaussianReal μ (Real.toNNReal_pos.mpr hv).ne'
    rw [InformationTheory.diffEntropy_def] at h
    rw [h, EReal.toReal_coe, hvn_coe, Real.log_mul (by positivity) hv.ne',
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hfun : (fun θ : ℝ ↦ expModelLogJoint y m_θ s_θ θ) = fun θ ↦
      ((y * Real.exp (1 * θ) - 2⁻¹ * Real.exp (2 * θ)) - (2⁻¹ / s_θ ^ 2) * (θ - m_θ) ^ 2) +
        (-2⁻¹ * y ^ 2 - Real.log (2 * Real.pi) - Real.log s_θ) :=
    funext fun θ ↦ by rw [expModelLogJoint_eq hs, one_mul]; ring
  have h1 := (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := vn) 1).const_mul y
  have h2 := (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := vn) 2).const_mul 2⁻¹
  have h3 : Integrable (fun θ : ℝ ↦ (2⁻¹ / s_θ ^ 2) * (θ - m_θ) ^ 2) (gaussianReal μ vn) := by
    have hm := (memLp_id_gaussianReal (μ := μ) (v := vn) 2).sub (memLp_const m_θ)
    exact (by simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm :
        Integrable (fun θ : ℝ ↦ (θ - m_θ) ^ 2) (gaussianReal μ vn)).const_mul _
  have hsq : ∫ θ, (θ - m_θ) ^ 2 ∂(gaussianReal μ vn) = (vn : ℝ) + (μ - m_θ) ^ 2 := by
    simpa using InformationTheory.integral_sub_sq_eq_variance_add_sq
      (P := gaussianReal μ vn) (memLp_id_gaussianReal 2) m_θ
  rw [expModelElbo_def]
  change ∫ θ, expModelLogJoint y m_θ s_θ θ ∂(gaussianReal μ vn) +
      (relDiffEntropy (volume : Measure ℝ) (gaussianReal μ vn)).toReal = _
  rw [hent, hfun,
    integral_add (f := fun θ ↦ (y * Real.exp (1 * θ) - 2⁻¹ * Real.exp (2 * θ)) -
        (2⁻¹ / s_θ ^ 2) * (θ - m_θ) ^ 2) ((h1.sub h2).sub h3) (integrable_const _),
    integral_sub (f := fun θ ↦ y * Real.exp (1 * θ) - 2⁻¹ * Real.exp (2 * θ)) (h1.sub h2) h3,
    integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_gaussianReal μ vn 1, integral_exp_mul_gaussianReal μ vn 2, hsq,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hvn_coe,
    show 1 ^ 2 * v / 2 = v / 2 by ring, show 2 * μ + 2 ^ 2 * v / 2 = 2 * μ + 2 * v by ring]
  ring

private lemma hasDerivAt_exp_quad (y m_θ s_θ a b C x : ℝ) :
    HasDerivAt (fun t ↦ y * Real.exp (t + a) - 2⁻¹ * Real.exp (2 * t + b) -
        2⁻¹ * (t - m_θ) ^ 2 / s_θ ^ 2 + C)
      (y * Real.exp (x + a) - Real.exp (2 * x + b) - (x - m_θ) / s_θ ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ y * Real.exp (t + a)) (y * Real.exp (x + a)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).add_const a).exp).const_mul y
  have h2 : HasDerivAt (fun t ↦ 2⁻¹ * Real.exp (2 * t + b)) (Real.exp (2 * x + b)) x := by
    have hl : HasDerivAt (fun t ↦ 2 * t + b) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const b
    convert (hl.exp).const_mul (2⁻¹ : ℝ) using 1; ring
  have h3 : HasDerivAt (fun t ↦ 2⁻¹ * (t - m_θ) ^ 2 / s_θ ^ 2) ((x - m_θ) / s_θ ^ 2) x := by
    have hsq : HasDerivAt (fun t ↦ (t - m_θ) ^ 2) (2 * (x - m_θ)) x := by
      simpa [pow_one] using ((hasDerivAt_id x).sub_const m_θ).fun_pow 2
    convert (hsq.const_mul (2⁻¹ : ℝ)).div_const (s_θ ^ 2) using 1; ring
  simpa using ((h1.sub h2).sub h3).add_const C

/-- **Partial derivative of the Gaussian ELBO with respect to `μ`** (`appendix:nonequivalence`,
Eq. L2676). -/
theorem hasDerivAt_expModelElbo_mean {s_θ v : ℝ} (hs : 0 < s_θ) (hv : 0 < v) (y m_θ μ : ℝ) :
    HasDerivAt (fun μ' ↦ expModelElbo y m_θ s_θ μ' v)
      (y * Real.exp (μ + v / 2) - Real.exp (2 * μ + 2 * v) - (μ - m_θ) / s_θ ^ 2) μ := by
  rw [show (fun μ' ↦ expModelElbo y m_θ s_θ μ' v) = fun μ' ↦
      y * Real.exp (μ' + v / 2) - 2⁻¹ * Real.exp (2 * μ' + 2 * v) -
        2⁻¹ * (μ' - m_θ) ^ 2 / s_θ ^ 2 + (-2⁻¹ * v / s_θ ^ 2 + 2⁻¹ * Real.log v +
          (2⁻¹ - 2⁻¹ * y ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - Real.log s_θ))
    from funext fun μ' ↦ by rw [expModelElbo_eq hs hv]; ring]
  exact hasDerivAt_exp_quad y m_θ s_θ (v / 2) (2 * v) _ μ

/-- **Partial derivative of the Gaussian ELBO with respect to `v`** (`appendix:nonequivalence`,
Eq. L2677). -/
theorem hasDerivAt_expModelElbo_var {s_θ v : ℝ} (hs : 0 < s_θ) (hv : 0 < v) (y m_θ μ : ℝ) :
    HasDerivAt (fun v' ↦ expModelElbo y m_θ s_θ μ v')
      (y / 2 * Real.exp (μ + v / 2) - Real.exp (2 * μ + 2 * v) -
        (2 * s_θ ^ 2)⁻¹ + (2 * v)⁻¹) v := by
  have hev : (fun v' ↦ expModelElbo y m_θ s_θ μ v') =ᶠ[𝓝 v] fun v' ↦
      y * Real.exp (μ + v' / 2) - 2⁻¹ * Real.exp (2 * μ + 2 * v') -
        2⁻¹ * (μ - m_θ) ^ 2 / s_θ ^ 2 - 2⁻¹ * v' / s_θ ^ 2 + 2⁻¹ * Real.log v' +
        (2⁻¹ - 2⁻¹ * y ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - Real.log s_θ) := by
    filter_upwards [Ioi_mem_nhds hv] with v' hv' using expModelElbo_eq hs hv' y m_θ μ
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun v' ↦ y * Real.exp (μ + v' / 2)) (y / 2 * Real.exp (μ + v / 2)) v := by
    have hl : HasDerivAt (fun v' ↦ μ + v' / 2) (1 / 2) v :=
      ((hasDerivAt_id v).div_const 2).const_add μ
    convert (hl.exp).const_mul y using 1; ring
  have h2 : HasDerivAt (fun v' ↦ 2⁻¹ * Real.exp (2 * μ + 2 * v'))
      (Real.exp (2 * μ + 2 * v)) v := by
    have hl : HasDerivAt (fun v' ↦ 2 * μ + 2 * v') 2 v := by
      simpa using ((hasDerivAt_id v).const_mul 2).const_add (2 * μ)
    convert (hl.exp).const_mul (2⁻¹ : ℝ) using 1; ring
  have h4 : HasDerivAt (fun v' ↦ 2⁻¹ * v' / s_θ ^ 2) (2 * s_θ ^ 2)⁻¹ v := by
    have h := ((hasDerivAt_id v).const_mul (2⁻¹ : ℝ)).div_const (s_θ ^ 2)
    rwa [show 2⁻¹ * (1 : ℝ) / s_θ ^ 2 = (2 * s_θ ^ 2)⁻¹ by field_simp [hs.ne']] at h
  have h5 : HasDerivAt (fun v' ↦ 2⁻¹ * Real.log v') (2 * v)⁻¹ v := by
    simpa only [show 2⁻¹ * v⁻¹ = (2 * v)⁻¹ by field_simp [hv.ne']]
      using (Real.hasDerivAt_log hv.ne').const_mul (2⁻¹ : ℝ)
  simpa using ((((h1.sub h2).sub_const (2⁻¹ * (μ - m_θ) ^ 2 / s_θ ^ 2)).sub h4).add h5).add_const
    (2⁻¹ - 2⁻¹ * y ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - Real.log s_θ)

/-- **Derivative of the log-joint density for MAP estimation** (`appendix:nonequivalence`,
Eq. L2685). -/
theorem hasDerivAt_expModelLogJoint {s_θ : ℝ} (hs : 0 < s_θ) (y m_θ θ : ℝ) :
    HasDerivAt (expModelLogJoint y m_θ s_θ)
      (y * Real.exp θ - Real.exp (2 * θ) - (θ - m_θ) / s_θ ^ 2) θ := by
  rw [show expModelLogJoint y m_θ s_θ = fun θ' ↦
      y * Real.exp (θ' + 0) - 2⁻¹ * Real.exp (2 * θ' + 0) - 2⁻¹ * (θ' - m_θ) ^ 2 / s_θ ^ 2 +
        (-2⁻¹ * y ^ 2 - Real.log (2 * Real.pi) - Real.log s_θ)
    from funext fun θ' ↦ by rw [expModelLogJoint_eq hs, add_zero, add_zero]; ring]
  simpa only [add_zero] using hasDerivAt_exp_quad y m_θ s_θ 0 0 _ θ

/-- **Exact algebraic consequence of simultaneous VI and MAP stationarity**
(`appendix:nonequivalence`, L2689–2697). -/
theorem exp_mean_eq_of_simultaneous_stationarity {s_θ v : ℝ} (hs : 0 < s_θ) (hv : 0 < v)
    {y m_θ μ : ℝ}
    (hvi : deriv (fun μ' ↦ expModelElbo y m_θ s_θ μ' v) μ = 0)
    (hmap : deriv (expModelLogJoint y m_θ s_θ) μ = 0) :
    Real.exp μ = y * (Real.exp (v / 2) - 1) / (Real.exp (2 * v) - 1) := by
  rw [(hasDerivAt_expModelElbo_mean hs hv y m_θ μ).deriv] at hvi
  rw [(hasDerivAt_expModelLogJoint hs y m_θ μ).deriv] at hmap
  have hdiff : y * (Real.exp (μ + v / 2) - Real.exp μ) =
      Real.exp (2 * μ + 2 * v) - Real.exp (2 * μ) := by linarith
  have hfact : Real.exp μ * (y * (Real.exp (v / 2) - 1)) =
      Real.exp μ * (Real.exp μ * (Real.exp (2 * v) - 1)) := by
    rw [Real.exp_add, Real.exp_add, show 2 * μ = μ + μ by ring, Real.exp_add] at hdiff; linarith
  have hden : 0 < Real.exp (2 * v) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * v)]
  exact (eq_div_iff hden.ne').mpr (mul_left_cancel₀ (Real.exp_pos μ).ne' hfact).symm

/-- **Non-equivalence of Variational Inference and MAP** (`appendix:nonequivalence`, L2700):
for every `y ≤ 0`, `s_θ > 0`, and `v > 0`, no `(μ, v)` simultaneously satisfies
`∂E/∂μ (μ, v) = 0` and `∂/∂θ ln p(y, μ) = 0`. -/
theorem no_simultaneous_vi_and_map_stationarity {y s_θ v : ℝ} (hy : y ≤ 0) (hs : 0 < s_θ)
    (hv : 0 < v) (m_θ μ : ℝ) :
    ¬ (deriv (fun μ' ↦ expModelElbo y m_θ s_θ μ' v) μ = 0 ∧
        deriv (expModelLogJoint y m_θ s_θ) μ = 0) := by
  rintro ⟨hvi, hmap⟩
  have hexp := exp_mean_eq_of_simultaneous_stationarity hs hv hvi hmap
  have hnum : 0 < Real.exp (v / 2) - 1 := by linarith [Real.one_lt_exp_iff.mpr (half_pos hv)]
  have hden : 0 < Real.exp (2 * v) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * v)]
  have hrhs : y * (Real.exp (v / 2) - 1) / (Real.exp (2 * v) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy hnum.le) hden.le
  linarith [Real.exp_pos μ]

/-- No `(μ, v)` with `v > 0` simultaneously locally maximizes the Gaussian ELBO (in `μ`) and the
log-joint density `ln p(y, θ)` whenever `y ≤ 0` (`appendix:nonequivalence`, L2700). -/
theorem not_isLocalMax_expModelElbo_and_logJoint {y s_θ v : ℝ} (hy : y ≤ 0) (hs : 0 < s_θ)
    (hv : 0 < v) (m_θ μ : ℝ) :
    ¬ (IsLocalMax (fun μ' ↦ expModelElbo y m_θ s_θ μ' v) μ ∧
        IsLocalMax (expModelLogJoint y m_θ s_θ) μ) := fun ⟨hvi, hmap⟩ ↦
  no_simultaneous_vi_and_map_stationarity hy hs hv m_θ μ ⟨hvi.deriv_eq_zero, hmap.deriv_eq_zero⟩

end NonEquivalence

/-! ### 3. Disambiguation of Variational Laplace (`sec:disambiguation`, L2936–3228) -/

section DisambiguationPrecision

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma approxElboCov_neg (A M : Matrix ι ι ℝ) :
    approxElboCov (-A) M = -2⁻¹ * (A * M).trace + 2⁻¹ * Real.log M.det := by
  rw [approxElboCov_def, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm M A]; ring

/-- **Positive definiteness of the linearized precision matrix** (`sec:disambiguation`, L3026). -/
theorem posDef_linearizedPrecision {P_mat : Matrix κ κ ℝ} (hP : P_mat.PosSemidef)
    {S_θ : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (J : Matrix κ ι ℝ) :
    (Jᵀ * P_mat * J + S_θ⁻¹).PosDef := by
  have h1 : (Jᵀ * P_mat * J).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP.conjTranspose_mul_mul_same J
  exact Matrix.PosDef.posSemidef_add h1 hS_θ.inv

/-- **Global optimality of `S_θ* = (Jᵀ P_mat J + S_θ⁻¹)⁻¹` in the linearized ELBO**
(`sec:disambiguation`, L3017–3024). -/
theorem linearizedElboCov_le {P_mat : Matrix κ κ ℝ} (hP : P_mat.PosSemidef)
    {S_θ S : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (hS : S.PosDef) (J : Matrix κ ι ℝ) :
    let A : Matrix ι ι ℝ := Jᵀ * P_mat * J + S_θ⁻¹
    (-2⁻¹ * (A * S).trace + 2⁻¹ * Real.log S.det ≤
      -2⁻¹ * (A * A⁻¹).trace + 2⁻¹ * Real.log A⁻¹.det) := by
  intro A; have hA := posDef_linearizedPrecision hP hS_θ J
  simpa only [approxElboCov_neg, neg_neg] using
    approxElboCov_le_neg_inv (H := -A) (S := S) (by simpa) hS

/-- **Uniqueness of the optimal linearized covariance `S_θ* = (Jᵀ P_mat J + S_θ⁻¹)⁻¹`**
(`sec:disambiguation`, L3020–3024). -/
theorem linearizedElboCov_eq_iff {P_mat : Matrix κ κ ℝ} (hP : P_mat.PosSemidef)
    {S_θ S : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (hS : S.PosDef) (J : Matrix κ ι ℝ) :
    let A : Matrix ι ι ℝ := Jᵀ * P_mat * J + S_θ⁻¹
    (-2⁻¹ * (A * S).trace + 2⁻¹ * Real.log S.det =
        -2⁻¹ * (A * A⁻¹).trace + 2⁻¹ * Real.log A⁻¹.det ↔ S = A⁻¹) := by
  intro A; have hA := posDef_linearizedPrecision hP hS_θ J
  simpa only [approxElboCov_neg, neg_neg] using
    approxElboCov_eq_neg_inv_iff (H := -A) (S := S) (by simpa) hS

end DisambiguationPrecision

section DisambiguationUpdates

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma inner_toEuclideanLin_transpose_mul (J : Matrix κ ι ℝ) (P : Matrix κ κ ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪J.toEuclideanLin u, P.toEuclideanLin v⟫ = ⟪u, (Jᵀ * P).toEuclideanLin v⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_quad_pullback (J : Matrix κ ι ℝ) (P : Matrix κ κ ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪J.toEuclideanLin u, P.toEuclideanLin (J.toEuclideanLin u)⟫ =
      ⟪u, (Jᵀ * P * J).toEuclideanLin u⟫ := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin J P u
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma inner_hermitian_sub {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ m) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  have hcross : ⟪v, A.toEuclideanLin u⟫ = ⟪u, A.toEuclideanLin v⟫ :=
    (real_inner_comm _ _).trans (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA u v)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross]; ring

/-- **Linearized transform ELBO expectation identity** (`sec:disambiguation`, L2986–2995). -/
theorem integral_linearized_quadForm_eq_add_trace
    (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q] (hq : MemLp id 2 q)
    {P_mat : Matrix κ κ ℝ} (hP : P_mat.IsSymm) (y f₀ : EuclideanSpace ℝ κ)
    (J : Matrix κ ι ℝ) :
    let μ_θ : EuclideanSpace ℝ ι := ∫ θ, θ ∂q
    (∫ θ, ⟪y - (f₀ + J.toEuclideanLin (θ - μ_θ)),
        P_mat.toEuclideanLin (y - (f₀ + J.toEuclideanLin (θ - μ_θ)))⟫ ∂q =
      ⟪y - f₀, P_mat.toEuclideanLin (y - f₀)⟫ +
        (Jᵀ * P_mat * J * TauCeti.covMatrix q).trace) := by
  intro μ_θ
  have hPherm : P_mat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP.eq
  let r := y - f₀; let L₀ := ⟪r, P_mat.toEuclideanLin r⟫
  let g := (-2 : ℝ) • (Jᵀ * P_mat).toEuclideanLin r; let H := (2 : ℝ) • (Jᵀ * P_mat * J)
  have hpt : ∀ θ : EuclideanSpace ℝ ι,
      ⟪y - (f₀ + J.toEuclideanLin (θ - μ_θ)),
          P_mat.toEuclideanLin (y - (f₀ + J.toEuclideanLin (θ - μ_θ)))⟫ =
        L₀ + ⟪g, θ - μ_θ⟫ + 2⁻¹ * ⟪H.toEuclideanLin (θ - μ_θ), θ - μ_θ⟫ := by
    intro θ; generalize θ - μ_θ = u
    have hsub : y - (f₀ + J.toEuclideanLin u) = r - J.toEuclideanLin u := by dsimp [r]; abel
    have hlin : ⟪g, u⟫ = -(2 * ⟪u, (Jᵀ * P_mat).toEuclideanLin r⟫) := by
      dsimp only [g]; rw [inner_smul_left, real_inner_comm]; simp [neg_mul]
    have hquad : 2⁻¹ * ⟪H.toEuclideanLin u, u⟫ = ⟪u, (Jᵀ * P_mat * J).toEuclideanLin u⟫ := by
      dsimp only [H]; rw [map_smul, LinearMap.smul_apply, inner_smul_left, real_inner_comm]
      simp only [conj_trivial]; ring
    have hcross : ⟪r, P_mat.toEuclideanLin (J.toEuclideanLin u)⟫ =
        ⟪J.toEuclideanLin u, P_mat.toEuclideanLin r⟫ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hPherm r _).symm.trans (real_inner_comm _ _)
    rw [hsub, inner_hermitian_sub hPherm r (J.toEuclideanLin u), hcross,
      inner_toEuclideanLin_transpose_mul J P_mat u r,
      inner_toEuclideanLin_quad_pullback J P_mat u, hlin, hquad]; dsimp only [L₀]; ring
  simp_rw [hpt]; rw [integral_secondOrderTaylor_eq_add_half_trace q hq L₀ g H]
  dsimp only [L₀, H, r]; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

/-- **Completing-the-square identity for the linearized Gaussian update** (`completesquare1`–
`completesquare2`, L3110–3125). -/
theorem completing_the_square_linearized {P_mat : Matrix κ κ ℝ} (hP : P_mat.PosSemidef)
    {S_θ : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (J : Matrix κ ι ℝ)
    (y f₀ : EuclideanSpace ℝ κ) (μ₀ m_θ θ : EuclideanSpace ℝ ι) :
    let b : EuclideanSpace ℝ κ := y - f₀ + J.toEuclideanLin μ₀
    let S_star : Matrix ι ι ℝ := (Jᵀ * P_mat * J + S_θ⁻¹)⁻¹
    let μ_star : EuclideanSpace ℝ ι :=
      S_star.toEuclideanLin ((Jᵀ * P_mat).toEuclideanLin b + S_θ⁻¹.toEuclideanLin m_θ)
    (-2⁻¹ * ⟪y - (f₀ + J.toEuclideanLin (θ - μ₀)),
        P_mat.toEuclideanLin (y - (f₀ + J.toEuclideanLin (θ - μ₀)))⟫ -
        2⁻¹ * ⟪θ - m_θ, S_θ⁻¹.toEuclideanLin (θ - m_θ)⟫ =
      -2⁻¹ * ⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ +
        (2⁻¹ * ⟪μ_star, S_star⁻¹.toEuclideanLin μ_star⟫ -
          2⁻¹ * ⟪b, P_mat.toEuclideanLin b⟫ - 2⁻¹ * ⟪m_θ, S_θ⁻¹.toEuclideanLin m_θ⟫)) := by
  intro b S_star μ_star
  set A : Matrix ι ι ℝ := Jᵀ * P_mat * J + S_θ⁻¹
  have hA : A.PosDef := posDef_linearizedPrecision hP hS_θ J
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hS_inv : S_star⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hA_unit
  have hAμ : A.toEuclideanLin μ_star =
      (Jᵀ * P_mat).toEuclideanLin b + S_θ⁻¹.toEuclideanLin m_θ := by
    change (A.toEuclideanLin.comp S_star.toEuclideanLin) _ = _
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul,
      Matrix.mul_nonsing_inv A hA_unit, Matrix.toLpLin_one, LinearMap.id_apply]
  have hlin_sub : y - (f₀ + J.toEuclideanLin (θ - μ₀)) = b - J.toEuclideanLin θ := by
    dsimp only [b]; rw [map_sub]; abel
  have hcross : ⟪b, P_mat.toEuclideanLin (J.toEuclideanLin θ)⟫ =
      ⟪J.toEuclideanLin θ, P_mat.toEuclideanLin b⟫ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian b _).symm.trans (real_inner_comm _ _)
  have hAθ : ⟪θ, A.toEuclideanLin θ⟫ =
      ⟪θ, (Jᵀ * P_mat * J).toEuclideanLin θ⟫ + ⟪θ, S_θ⁻¹.toEuclideanLin θ⟫ := by
    dsimp only [A]; rw [map_add, LinearMap.add_apply, inner_add_right]
  rw [hS_inv, hlin_sub, inner_hermitian_sub hP.isHermitian b (J.toEuclideanLin θ), hcross,
    inner_toEuclideanLin_transpose_mul J P_mat θ b, inner_toEuclideanLin_quad_pullback J P_mat θ,
    inner_hermitian_sub hS_θ.inv.isHermitian θ m_θ, inner_hermitian_sub hA.isHermitian θ μ_star,
    hAθ, hAμ, inner_add_right]
  ring

private lemma withDensity_normalize_of_ae_eq_const_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} {K : ℝ} (hK : 0 < K) (hfg : f =ᵐ[μ] fun x ↦ K * g x)
    (hg : ∫ x, g x ∂μ = 1) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x / ∫ t, f t ∂μ)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  have hZ : ∫ t, f t ∂μ = K := by rw [integral_congr_ae hfg, integral_const_mul, hg, mul_one]
  exact withDensity_congr_ae (hfg.mono fun x hx ↦ by
    dsimp only; rw [hZ, hx, mul_div_cancel_left₀ _ hK.ne'])

private lemma withDensity_exp_quadratic_eq_multivariateGaussian
    (μ_star : EuclideanSpace ℝ ι) {S_star : Matrix ι ι ℝ} (hS : S_star.PosDef)
    {ψ : EuclideanSpace ℝ ι → ℝ} {C : ℝ}
    (hψ : ∀ θ, ψ θ = -2⁻¹ * ⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ + C) :
    (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (ψ θ) / ∫ x, Real.exp (ψ x) ∂volume)) =
      multivariateGaussian μ_star S_star := by
  let K : ℝ := Real.exp C *
    ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S_star.det ^ ((1 : ℝ) / 2))
  have hdet : 0 < S_star.det := hS.det_pos
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hscale : ∀ θ : EuclideanSpace ℝ ι,
      Real.exp (ψ θ) = K * TauCeti.Probability.multivariateGaussianPDFReal μ_star S_star θ := by
    intro θ; rw [hψ θ, Real.exp_add, TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hpi : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (Fintype.card ι : ℝ) / 2 +
        -(Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hdt : S_star.det ^ ((1 : ℝ) / 2) * S_star.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hdet, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [show -2⁻¹ * ⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ =
      -⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ / 2 by ring]; dsimp only [K]
    linear_combination Real.exp (-⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ / 2) *
      Real.exp C * (-hpi * S_star.det ^ ((1 : ℝ) / 2) * S_star.det ^ (-(1 : ℝ) / 2) - hdt)
  have hpdf_int :
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ_star S_star x ∂volume = 1 := by
    have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ ι) ↦ m Set.univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ_star)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ_star S_star))
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ_star
        S_star).aestronglyMeasurable,
      ← TauCeti.Probability.multivariateGaussianPDF_def, ← h1, ENNReal.toReal_one]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ_star,
    TauCeti.Probability.multivariateGaussianPDF_def]
  exact withDensity_normalize_of_ae_eq_const_mul hK_pos (ae_of_all _ hscale) hpdf_int

/-- **Normalized linearized free-form update is `multivariateGaussian μ* S*`**
(`completesquare2`, L3117–3125). -/
theorem withDensity_exp_linearized_eq_multivariateGaussian {P_mat : Matrix κ κ ℝ}
    (hP : P_mat.PosSemidef) {S_θ : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (J : Matrix κ ι ℝ)
    (y f₀ : EuclideanSpace ℝ κ) (μ₀ m_θ : EuclideanSpace ℝ ι) :
    let ψ : EuclideanSpace ℝ ι → ℝ := fun θ ↦
      -2⁻¹ * ⟪y - (f₀ + J.toEuclideanLin (θ - μ₀)),
          P_mat.toEuclideanLin (y - (f₀ + J.toEuclideanLin (θ - μ₀)))⟫ -
        2⁻¹ * ⟪θ - m_θ, S_θ⁻¹.toEuclideanLin (θ - m_θ)⟫
    let S_star : Matrix ι ι ℝ := (Jᵀ * P_mat * J + S_θ⁻¹)⁻¹
    let μ_star : EuclideanSpace ℝ ι := S_star.toEuclideanLin
      ((Jᵀ * P_mat).toEuclideanLin (y - f₀ + J.toEuclideanLin μ₀) + S_θ⁻¹.toEuclideanLin m_θ)
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (ψ θ) / ∫ x, Real.exp (ψ x) ∂volume)) =
      multivariateGaussian μ_star S_star) :=
  withDensity_exp_quadratic_eq_multivariateGaussian _ (posDef_linearizedPrecision hP hS_θ J).inv
    (fun θ ↦ completing_the_square_linearized hP hS_θ J y f₀ μ₀ m_θ θ)

/-- **Completing-the-square identity for linear models** (`sec:linearlaplace`, L3139–3150). -/
theorem completing_the_square_linear {P_mat : Matrix κ κ ℝ} (hP : P_mat.PosSemidef)
    {S_θ : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (X : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) (m_θ θ : EuclideanSpace ℝ ι) :
    let S_star : Matrix ι ι ℝ := (Xᵀ * P_mat * X + S_θ⁻¹)⁻¹
    let μ_star : EuclideanSpace ℝ ι :=
      S_star.toEuclideanLin ((Xᵀ * P_mat).toEuclideanLin y + S_θ⁻¹.toEuclideanLin m_θ)
    (-2⁻¹ * ⟪y - X.toEuclideanLin θ, P_mat.toEuclideanLin (y - X.toEuclideanLin θ)⟫ -
        2⁻¹ * ⟪θ - m_θ, S_θ⁻¹.toEuclideanLin (θ - m_θ)⟫ =
      -2⁻¹ * ⟪θ - μ_star, S_star⁻¹.toEuclideanLin (θ - μ_star)⟫ +
        (2⁻¹ * ⟪μ_star, S_star⁻¹.toEuclideanLin μ_star⟫ -
          2⁻¹ * ⟪y, P_mat.toEuclideanLin y⟫ - 2⁻¹ * ⟪m_θ, S_θ⁻¹.toEuclideanLin m_θ⟫)) := by
  simpa using completing_the_square_linearized hP hS_θ X y 0 0 m_θ θ

/-- **Normalized linear-model free-form update is `multivariateGaussian μ* S*`**
(`sec:linearlaplace`, L3145–3150). -/
theorem withDensity_exp_linear_eq_multivariateGaussian {P_mat : Matrix κ κ ℝ}
    (hP : P_mat.PosSemidef) {S_θ : Matrix ι ι ℝ} (hS_θ : S_θ.PosDef) (X : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) (m_θ : EuclideanSpace ℝ ι) :
    let ψ : EuclideanSpace ℝ ι → ℝ := fun θ ↦
      -2⁻¹ * ⟪y - X.toEuclideanLin θ, P_mat.toEuclideanLin (y - X.toEuclideanLin θ)⟫ -
        2⁻¹ * ⟪θ - m_θ, S_θ⁻¹.toEuclideanLin (θ - m_θ)⟫
    let S_star : Matrix ι ι ℝ := (Xᵀ * P_mat * X + S_θ⁻¹)⁻¹
    let μ_star : EuclideanSpace ℝ ι :=
      S_star.toEuclideanLin ((Xᵀ * P_mat).toEuclideanLin y + S_θ⁻¹.toEuclideanLin m_θ)
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (ψ θ) / ∫ x, Real.exp (ψ x) ∂volume)) =
      multivariateGaussian μ_star S_star) := by
  simpa using withDensity_exp_linearized_eq_multivariateGaussian hP hS_θ X y 0 0 m_θ

/-- **Log-determinant scaling for precision `Q(λ)⁻¹ = λ • Φ`** (`sec:disambiguation`, L3194). -/
theorem log_det_smul_posDef {Φ : Matrix κ κ ℝ} (hΦ : Φ.PosDef) {x : ℝ} (hx : 0 < x) :
    2⁻¹ * Real.log (x • Φ).det =
      ((Fintype.card κ : ℝ) / 2) * Real.log x + 2⁻¹ * Real.log Φ.det := by
  rw [Matrix.det_smul, Real.log_mul (pow_pos hx _).ne' hΦ.det_pos.ne', Real.log_pow]; ring

end DisambiguationUpdates

section GammaUpdate

/-- **Conjugate Gamma log-density update identity** (`sec:disambiguation`, L3206–3216). -/
theorem gammaUpdate_logDensity_eq (d E_q α β x : ℝ) :
    -(x / 2) * E_q + (d / 2) * Real.log x + (α - 1) * Real.log x - β * x =
      (α + d / 2 - 1) * Real.log x - (β + E_q / 2) * x := by ring

/-- Unnormalized density on `ℝ` for the conjugate Gamma free-form update (`sec:disambiguation`,
L3200–3216), supported on `(0, ∞)`. -/
noncomputable def gammaUpdateUnnorm (d E_q α β x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x / 2) * E_q + (d / 2) * Real.log x) * gammaPDFReal α β x else 0

/-- Definitional unfolding of `gammaUpdateUnnorm`. -/
theorem gammaUpdateUnnorm_def (d E_q α β x : ℝ) :
    gammaUpdateUnnorm d E_q α β x =
      if 0 < x then Real.exp (-(x / 2) * E_q + (d / 2) * Real.log x) * gammaPDFReal α β x
      else 0 := by rfl

/-- Evaluation of `gammaUpdateUnnorm` on the positive half-line `(0, ∞)`. -/
@[simp] theorem gammaUpdateUnnorm_of_pos {x : ℝ} (hx : 0 < x) (d E_q α β : ℝ) :
    gammaUpdateUnnorm d E_q α β x =
      Real.exp (-(x / 2) * E_q + (d / 2) * Real.log x) * gammaPDFReal α β x := by
  rw [gammaUpdateUnnorm_def, ite_eq_left hx]

/-- **Conjugate Gamma free-form update yields `gammaMeasure (α + d / 2) (β + E_q / 2)`**
(`sec:disambiguation`, L3209–3216). -/
theorem withDensity_gammaUpdate_eq_gammaMeasure {d E_q α β : ℝ}
    (hd : 0 ≤ d) (hE : 0 ≤ E_q) (hα : 0 < α) (hβ : 0 < β) :
    (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal
        (gammaUpdateUnnorm d E_q α β x / ∫ t, gammaUpdateUnnorm d E_q α β t ∂volume)) =
      gammaMeasure (α + d / 2) (β + E_q / 2) := by
  set α_star := α + d / 2; set β_star := β + E_q / 2
  have hαs : 0 < α_star := by dsimp only [α_star]; linarith
  have hβs : 0 < β_star := by dsimp only [β_star]; linarith
  set K := (β ^ α / Real.Gamma α) * (Real.Gamma α_star / β_star ^ α_star)
  have hK_pos : 0 < K := by
    have := Real.Gamma_pos_of_pos hα; have := Real.Gamma_pos_of_pos hαs; dsimp only [K]; positivity
  have hscale_ae : gammaUpdateUnnorm d E_q α β =ᵐ[volume]
      fun x ↦ K * gammaPDFReal α_star β_star x := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hx
    · rw [gammaUpdateUnnorm_def, ite_eq_right (not_lt.mpr hlt.le), gammaPDFReal,
        ite_eq_right (not_le.mpr hlt), mul_zero]
    · rw [gammaUpdateUnnorm_of_pos hx, gammaPDFReal, gammaPDFReal, ite_eq_left hx.le,
        ite_eq_left hx.le, Real.exp_add,
        show Real.exp (d / 2 * Real.log x) = x ^ (d / 2) by rw [Real.rpow_def_of_pos hx, mul_comm]]
      have hpow : x ^ (d / 2) * x ^ (α - 1) = x ^ (α_star - 1) := by
        rw [← Real.rpow_add hx]; congr 1; dsimp only [α_star]; ring
      have hexp : Real.exp (-(x / 2) * E_q) * Real.exp (-(β * x)) = Real.exp (-(β_star * x)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [β_star]; ring
      have hG := (Real.Gamma_pos_of_pos hαs).ne'; have hB := (Real.rpow_pos_of_pos hβs α_star).ne'
      calc
        Real.exp (-(x / 2) * E_q) * x ^ (d / 2) *
            (β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x)))
          = (β ^ α / Real.Gamma α) * (x ^ (d / 2) * x ^ (α - 1)) *
              (Real.exp (-(x / 2) * E_q) * Real.exp (-(β * x))) := by ring
        _ = K * (β_star ^ α_star / Real.Gamma α_star * x ^ (α_star - 1) *
              Real.exp (-(β_star * x))) := by rw [hpow, hexp]; dsimp only [K]; field_simp [hG, hB]
  have hpdf_int : ∫ t, gammaPDFReal α_star β_star t ∂volume = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hαs hβs))
      (measurable_gammaPDFReal α_star β_star).aestronglyMeasurable]
    change (∫⁻ t, gammaPDF α_star β_star t ∂volume).toReal = 1
    rw [lintegral_gammaPDF_eq_one hαs hβs, ENNReal.toReal_one]
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  exact withDensity_normalize_of_ae_eq_const_mul hK_pos hscale_ae hpdf_int

/-- **Posterior mean of the conjugate Gamma update** (`sec:disambiguation`, L3227–3230). -/
theorem integral_id_gammaUpdate {d E_q α β : ℝ}
    (hd : 0 ≤ d) (hE : 0 ≤ E_q) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂(gammaMeasure (α + d / 2) (β + E_q / 2)) = (α + d / 2) / (β + E_q / 2) :=
  TauCeti.Probability.integral_id_gammaMeasure (by linarith) (by linarith)

end GammaUpdate

end Papers.arxiv_2507_17697
