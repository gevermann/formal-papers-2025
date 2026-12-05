module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_19925.BenchmarkAZURV1
public import Papers.arxiv_2512_19925.ClosureFiltering
public import Papers.arxiv_2512_19925.WeightWindows

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted L2 Norms, Relative Change Rate, Average Relative Error/Std Dev, and Global FOMs

Formalization of the discrete error metrics and figures of merit from Sections 5.1, 5.3, 5.4, and
5.5 of Shaw and Anistratov (`arXiv:2512.19925v2`), grounded on canonical `EuclideanSpace ℝ (Fin I)`
and `PaperLib.NumericalAnalysis.Approximation.GridError` (`meanGridValue` and
`rootMeanSquareError`):

* **Weighted discrete `L_2`-norm and relative change rate** (Sections 5.1, 5.3, 5.4):
  `weightedL2Norm`, `weightedL2Norm_eq_euclideanNorm`, `relativeWeightedL2Error`, and
  `relChangeRate` (`\alpha^n = ‖\phi^n - \phi^{n-1}‖_{L_2} / ‖\phi^n‖_{L_2}`), together with
  homogeneity, triangle inequality, definiteness, and stability bounds.
* **Average cellwise relative standard deviation and relative error** (Section 5.5):
  `avgRelStdDev` (`\overline{RSD}^n = (1 / I) \sum_i \sigma_i^n / \phi_{i,mc}^n`) and
  `avgRelError`
  (`\overline{RE}^n = (1 / I) \sum_i |\phi_{i,mc}^n - \phi_{i,ref}^n| / \phi_{i,ref}^n`)
  backed by `NumericalAnalysis.meanGridValue`, including unreached-cell lower bounds on
  `avgRelError`.
* **Mean-square relative metrics, global FOMs, uniformity optimality, and normalized FOMs**
  (Section 5.5, Eqs. `\eqref{eqn:FOM_sigma}` and `\eqref{eqn:FOM_error}`): `meanSqRelStdDev` and
  `meanSqRelError` backed by `NumericalAnalysis.rootMeanSquareError`, bias–variance decomposition
  `meanSqRelStdDev_eq_avgRelStdDev_sq_add_centered`, global figures of merit `fomStdDev` and
  `fomError`, sample-count invariance (`fomStdDev_sample_invariant`), spatial uniformity
  optimality (`fomStdDev_le_inv_mul_avgRelStdDev_sq`, `fomStdDev_eq_inv_mul_avgRelStdDev_sq_iff`),
  unreached-cell FOM upper bound (`fomError_le_of_unreached`), and `normalizedFOM`.
* **Joint cross-section 4-cell non-vacuity witness**: `azurv1_joint_nonvacuity_witness`.

## Source correspondence

* Section 5.1 (line 491): relative solution change rate `\alpha^n` (`relChangeRate`).
* Sections 5.3–5.4 (lines 555–568, 760–765): weighted discrete `L_2`-norm (`weightedL2Norm`) and
  relative weighted `L_2` error (`relativeWeightedL2Error`).
* Section 5.5 (lines 997–1006): average cellwise relative standard deviation `\overline{RSD}^n`
  (`avgRelStdDev`) and average cellwise relative error `\overline{RE}^n` (`avgRelError`).
* Section 5.5 (lines 1026–1038, Eqs. `\eqref{eqn:FOM_sigma}`, `\eqref{eqn:FOM_error}`): global
  figures of merit `FOM_\sigma^n` (`fomStdDev`) and `FOM_{Error}^n` (`fomError`), and normalized
  FOMs (`normalizedFOM`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_19925

noncomputable section

open scoped BigOperators

/-! ### Weighted Discrete L2-Norm, Relative L2 Error, and Relative Change Rate -/

section WeightedL2AndChangeRate

/-- Spatially weighted discrete `L_2`-norm `‖f‖_{L_2} = √(∑ i, (f i)^2 * dx i)`. -/
def weightedL2Norm {I : ℕ} (dx f : Fin I → ℝ) : ℝ :=
  Real.sqrt (∑ i, (f i) ^ 2 * dx i)

/-- Definitional expansion of `weightedL2Norm`. -/
theorem weightedL2Norm_def {I : ℕ} (dx f : Fin I → ℝ) :
    weightedL2Norm dx f = Real.sqrt (∑ i, (f i) ^ 2 * dx i) := by rfl

/-- Exact bridge from `weightedL2Norm` to the canonical `EuclideanSpace ℝ (Fin I)` norm when
`0 ≤ dx i`. -/
theorem weightedL2Norm_eq_euclideanNorm {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 ≤ dx i)
    (f : Fin I → ℝ) :
    weightedL2Norm dx f = ‖WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * f i)‖ := by
  rw [weightedL2Norm_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hdx i), mul_comm]

/-- Nonnegativity of `weightedL2Norm`. -/
theorem weightedL2Norm_nonneg {I : ℕ} (dx f : Fin I → ℝ) : 0 ≤ weightedL2Norm dx f :=
  Real.sqrt_nonneg _

/-- Exact squared-norm identity for `weightedL2Norm` when `0 ≤ dx i`. -/
theorem weightedL2Norm_sq {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 ≤ dx i) (f : Fin I → ℝ) :
    weightedL2Norm dx f ^ 2 = ∑ i, (f i) ^ 2 * dx i := by
  rw [weightedL2Norm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hdx i))

@[simp, grind =]
theorem weightedL2Norm_zero {I : ℕ} (dx : Fin I → ℝ) : weightedL2Norm dx 0 = 0 := by
  simp [weightedL2Norm_def]

@[simp, grind =]
theorem weightedL2Norm_neg {I : ℕ} (dx f : Fin I → ℝ) :
    weightedL2Norm dx (-f) = weightedL2Norm dx f := by
  simp [weightedL2Norm_def]

theorem weightedL2Norm_sub_comm {I : ℕ} (dx f g : Fin I → ℝ) :
    weightedL2Norm dx (f - g) = weightedL2Norm dx (g - f) := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

theorem weightedL2Norm_smul {I : ℕ} (dx : Fin I → ℝ) (c : ℝ) (f : Fin I → ℝ) :
    weightedL2Norm dx (c • f) = |c| * weightedL2Norm dx f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  have hsum : ∑ i : Fin I, ((c • f) i) ^ 2 * dx i = c ^ 2 * ∑ i : Fin I, (f i) ^ 2 * dx i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem weightedL2Norm_add_le {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 ≤ dx i)
    (f g : Fin I → ℝ) :
    weightedL2Norm dx (f + g) ≤ weightedL2Norm dx f + weightedL2Norm dx g := by
  rw [weightedL2Norm_eq_euclideanNorm hdx, weightedL2Norm_eq_euclideanNorm hdx,
    weightedL2Norm_eq_euclideanNorm hdx]
  have hadd :
      WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * (f + g) i) =
        WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * f i) +
          WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * g i) := by
    ext i
    simp only [PiLp.add_apply, Pi.add_apply, mul_add]
  rw [hadd]
  exact norm_add_le _ _

theorem abs_weightedL2Norm_sub_le {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 ≤ dx i)
    (f g : Fin I → ℝ) :
    |weightedL2Norm dx f - weightedL2Norm dx g| ≤ weightedL2Norm dx (f - g) := by
  rw [weightedL2Norm_eq_euclideanNorm hdx, weightedL2Norm_eq_euclideanNorm hdx,
    weightedL2Norm_eq_euclideanNorm hdx]
  have hsub :
      WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * (f - g) i) =
        WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * f i) -
          WithLp.toLp 2 (fun i : Fin I ↦ Real.sqrt (dx i) * g i) := by
    ext i
    simp only [PiLp.sub_apply, Pi.sub_apply, mul_sub]
  rw [hsub]
  exact abs_norm_sub_norm_le _ _

theorem weightedL2Norm_eq_zero_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    (f : Fin I → ℝ) :
    weightedL2Norm dx f = 0 ↔ f = 0 := by
  rw [weightedL2Norm_eq_euclideanNorm (fun i ↦ (hdx i).le), norm_eq_zero]
  constructor
  · intro h
    ext i
    have hi : Real.sqrt (dx i) * f i = 0 := by
      have h' := congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v i) h
      simpa using h'
    exact (mul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.mpr (hdx i)).ne'
  · rintro rfl
    ext i
    simp

theorem weightedL2Norm_pos_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    (f : Fin I → ℝ) :
    0 < weightedL2Norm dx f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((weightedL2Norm_eq_zero_iff hdx f).mpr heq).symm,
    fun hne ↦ ⟨weightedL2Norm_nonneg dx f, fun h0 ↦
      hne ((weightedL2Norm_eq_zero_iff hdx f).mp h0.symm)⟩⟩

/-- Relative weighted `L_2`-norm error `‖φApprox - φRef‖_{L_2} / ‖φRef‖_{L_2}`. -/
def relativeWeightedL2Error {I : ℕ} (dx φRef φApprox : Fin I → ℝ) : ℝ :=
  weightedL2Norm dx (φApprox - φRef) / weightedL2Norm dx φRef

/-- Definitional expansion of `relativeWeightedL2Error`. -/
theorem relativeWeightedL2Error_def {I : ℕ} (dx φRef φApprox : Fin I → ℝ) :
    relativeWeightedL2Error dx φRef φApprox =
      weightedL2Norm dx (φApprox - φRef) / weightedL2Norm dx φRef := by rfl

theorem relativeWeightedL2Error_nonneg {I : ℕ} (dx φRef φApprox : Fin I → ℝ) :
    0 ≤ relativeWeightedL2Error dx φRef φApprox :=
  div_nonneg (weightedL2Norm_nonneg _ _) (weightedL2Norm_nonneg _ _)

@[simp, grind =]
theorem relativeWeightedL2Error_self {I : ℕ} (dx φ : Fin I → ℝ) :
    relativeWeightedL2Error dx φ φ = 0 := by
  rw [relativeWeightedL2Error_def, sub_self, weightedL2Norm_zero, zero_div]

theorem relativeWeightedL2Error_smul {I : ℕ} {c : ℝ} (hc : c ≠ 0)
    (dx φRef φApprox : Fin I → ℝ) :
    relativeWeightedL2Error dx (c • φRef) (c • φApprox) =
      relativeWeightedL2Error dx φRef φApprox := by
  rw [relativeWeightedL2Error_def, relativeWeightedL2Error_def, ← smul_sub,
    weightedL2Norm_smul, weightedL2Norm_smul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

theorem relativeWeightedL2Error_eq_zero_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φRef φApprox : Fin I → ℝ} (hRef : φRef ≠ 0) :
    relativeWeightedL2Error dx φRef φApprox = 0 ↔ φApprox = φRef := by
  have hpos : 0 < weightedL2Norm dx φRef := (weightedL2Norm_pos_iff hdx φRef).mpr hRef
  rw [relativeWeightedL2Error_def, div_eq_zero_iff]
  simp only [hpos.ne', or_false, weightedL2Norm_eq_zero_iff hdx, sub_eq_zero]

theorem relativeWeightedL2Error_pos_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φRef φApprox : Fin I → ℝ} (hRef : φRef ≠ 0) :
    0 < relativeWeightedL2Error dx φRef φApprox ↔ φApprox ≠ φRef := by
  have hpos : 0 < weightedL2Norm dx φRef := (weightedL2Norm_pos_iff hdx φRef).mpr hRef
  rw [relativeWeightedL2Error_def, div_pos_iff_of_pos_right hpos, weightedL2Norm_pos_iff hdx,
    sub_ne_zero]

/-- Relative solution change rate `\alpha^n = ‖\phi^n - \phi^{n-1}‖_{L_2} / ‖\phi^n‖_{L_2}`
between consecutive time-step flux profiles `\phi_{\mathrm{prev}}` and `\phi_{\mathrm{curr}}`. -/
def relChangeRate {I : ℕ} (dx φPrev φCurr : Fin I → ℝ) : ℝ :=
  weightedL2Norm dx (φCurr - φPrev) / weightedL2Norm dx φCurr

theorem relChangeRate_def {I : ℕ} (dx φPrev φCurr : Fin I → ℝ) :
    relChangeRate dx φPrev φCurr =
      weightedL2Norm dx (φCurr - φPrev) / weightedL2Norm dx φCurr := by rfl

theorem relChangeRate_eq_relativeWeightedL2Error {I : ℕ} (dx φPrev φCurr : Fin I → ℝ) :
    relChangeRate dx φPrev φCurr = relativeWeightedL2Error dx φCurr φPrev := by
  rw [relChangeRate_def, relativeWeightedL2Error_def, weightedL2Norm_sub_comm]

theorem relChangeRate_nonneg {I : ℕ} (dx φPrev φCurr : Fin I → ℝ) :
    0 ≤ relChangeRate dx φPrev φCurr :=
  div_nonneg (weightedL2Norm_nonneg _ _) (weightedL2Norm_nonneg _ _)

@[simp, grind =]
theorem relChangeRate_self {I : ℕ} (dx φ : Fin I → ℝ) : relChangeRate dx φ φ = 0 := by
  rw [relChangeRate_def, sub_self, weightedL2Norm_zero, zero_div]

theorem relChangeRate_smul {I : ℕ} {c : ℝ} (hc : c ≠ 0) (dx φPrev φCurr : Fin I → ℝ) :
    relChangeRate dx (c • φPrev) (c • φCurr) = relChangeRate dx φPrev φCurr := by
  rw [relChangeRate_eq_relativeWeightedL2Error, relChangeRate_eq_relativeWeightedL2Error]
  exact relativeWeightedL2Error_smul hc dx φCurr φPrev

theorem relChangeRate_const_mul {I : ℕ} {c : ℝ} (hc : c ≠ 0) (dx φPrev φCurr : Fin I → ℝ) :
    relChangeRate dx (fun i ↦ c * φPrev i) (fun i ↦ c * φCurr i) =
      relChangeRate dx φPrev φCurr :=
  relChangeRate_smul hc dx φPrev φCurr

theorem relChangeRate_eq_zero_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φPrev φCurr : Fin I → ℝ} (hCurr : φCurr ≠ 0) :
    relChangeRate dx φPrev φCurr = 0 ↔ φCurr = φPrev := by
  rw [relChangeRate_eq_relativeWeightedL2Error, relativeWeightedL2Error_eq_zero_iff hdx hCurr,
    eq_comm]

theorem relChangeRate_pos_iff {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φPrev φCurr : Fin I → ℝ} (hCurr : φCurr ≠ 0) :
    0 < relChangeRate dx φPrev φCurr ↔ φCurr ≠ φPrev := by
  rw [relChangeRate_eq_relativeWeightedL2Error, relativeWeightedL2Error_pos_iff hdx hCurr, ne_comm]

/-- Stability bounds from bounded relative change rate: if `\alpha^n \le \varepsilon` on a
nonzero current profile (`0 < dx i`), then
`(1 - \varepsilon) ‖\phi^n‖ \le ‖\phi^{n-1}‖ \le (1 + \varepsilon) ‖\phi^n‖`. -/
theorem relChangeRate_stability_bounds {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φPrev φCurr : Fin I → ℝ} (hCurr : φCurr ≠ 0) {ε : ℝ}
    (hα : relChangeRate dx φPrev φCurr ≤ ε) :
    (1 - ε) * weightedL2Norm dx φCurr ≤ weightedL2Norm dx φPrev ∧
      weightedL2Norm dx φPrev ≤ (1 + ε) * weightedL2Norm dx φCurr := by
  have hpos := (weightedL2Norm_pos_iff hdx φCurr).mpr hCurr
  have hdiff : weightedL2Norm dx (φCurr - φPrev) ≤ ε * weightedL2Norm dx φCurr :=
    (div_le_iff₀ hpos).mp hα
  have habs := (abs_weightedL2Norm_sub_le (fun i ↦ (hdx i).le) φCurr φPrev).trans hdiff
  rw [abs_le] at habs
  constructor <;> linarith

/-- When `\alpha^n \le \varepsilon < 1` on a nonzero current profile (`0 < dx i`), the previous
profile also has strictly positive norm. -/
theorem relChangeRate_prev_pos_of_lt_one {I : ℕ} {dx : Fin I → ℝ} (hdx : ∀ i, 0 < dx i)
    {φPrev φCurr : Fin I → ℝ} (hCurr : φCurr ≠ 0) {ε : ℝ}
    (hα : relChangeRate dx φPrev φCurr ≤ ε) (hε : ε < 1) :
    0 < weightedL2Norm dx φPrev := by
  have hpos := (weightedL2Norm_pos_iff hdx φCurr).mpr hCurr
  exact (mul_pos (sub_pos.mpr hε) hpos).trans_le (relChangeRate_stability_bounds hdx hCurr hα).1

end WeightedL2AndChangeRate

/-! ### Average Cellwise Relative Standard Deviation and Relative Error -/

section AverageRelativeMetrics

/-- Average cellwise relative standard deviation
`\overline{RSD}^n = (1 / I) \sum_{i=1}^I \sigma_i^n / \phi_{i,mc}^n`,
backed by `NumericalAnalysis.meanGridValue`. -/
def avgRelStdDev {I : ℕ} (σ φMC : Fin I → ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue (fun i ↦ σ i / φMC i)

/-- Definitional expansion of `avgRelStdDev`. -/
theorem avgRelStdDev_def {I : ℕ} (σ φMC : Fin I → ℝ) :
    avgRelStdDev σ φMC = (1 / (I : ℝ)) * ∑ i : Fin I, σ i / φMC i := by
  rw [avgRelStdDev, NumericalAnalysis.meanGridValue_def, Fintype.card_fin]
  ring

theorem avgRelStdDev_nonneg {I : ℕ} {σ φMC : Fin I → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hφ : ∀ i, 0 ≤ φMC i) :
    0 ≤ avgRelStdDev σ φMC :=
  NumericalAnalysis.meanGridValue_nonneg fun i ↦ div_nonneg (hσ i) (hφ i)

theorem avgRelStdDev_pos {I : ℕ} {σ φMC : Fin I → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hφ : ∀ i, 0 ≤ φMC i) (hpos : ∃ i, 0 < σ i ∧ 0 < φMC i) :
    0 < avgRelStdDev σ φMC := by
  obtain ⟨i₀, hiσ, hiφ⟩ := hpos
  rw [avgRelStdDev_def]
  have hI : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have hle : σ i₀ / φMC i₀ ≤ ∑ i : Fin I, σ i / φMC i :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (hσ i) (hφ i)) (Finset.mem_univ i₀)
  exact mul_pos (one_div_pos.mpr hI) ((div_pos hiσ hiφ).trans_le hle)

theorem avgRelStdDev_const {I : ℕ} [NeZero I] (s φ : ℝ) :
    avgRelStdDev (fun _ : Fin I ↦ s) (fun _ ↦ φ) = s / φ :=
  NumericalAnalysis.meanGridValue_const (s / φ)

theorem avgRelStdDev_scale_sigma {I : ℕ} (c : ℝ) (σ φMC : Fin I → ℝ) :
    avgRelStdDev (c • σ) φMC = c * avgRelStdDev σ φMC := by
  rw [avgRelStdDev, avgRelStdDev, ← NumericalAnalysis.meanGridValue_const_mul c]
  congr 1
  ext i
  simp [mul_div_assoc]

theorem avgRelStdDev_scale_both {I : ℕ} {c : ℝ} (hc : c ≠ 0) (σ φMC : Fin I → ℝ) :
    avgRelStdDev (c • σ) (c • φMC) = avgRelStdDev σ φMC := by
  rw [avgRelStdDev, avgRelStdDev]
  congr 1
  ext i
  simp [mul_div_mul_left _ _ hc]

theorem avgRelStdDev_mono_sigma {I : ℕ} {σ₁ σ₂ φMC : Fin I → ℝ}
    (hφ : ∀ i, 0 ≤ φMC i) (hle : ∀ i, σ₁ i ≤ σ₂ i) :
    avgRelStdDev σ₁ φMC ≤ avgRelStdDev σ₂ φMC :=
  NumericalAnalysis.meanGridValue_mono fun i ↦ div_le_div_of_nonneg_right (hle i) (hφ i)

/-- Average cellwise relative error
`\overline{RE}^n = (1 / I) \sum_{i=1}^I |\phi_{i,mc}^n - \phi_{i,ref}^n| / \phi_{i,ref}^n`,
backed by `NumericalAnalysis.meanGridValue`. -/
def avgRelError {I : ℕ} (φMC φRef : Fin I → ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue (fun i ↦ |φMC i - φRef i| / φRef i)

/-- Definitional expansion of `avgRelError`. -/
theorem avgRelError_def {I : ℕ} (φMC φRef : Fin I → ℝ) :
    avgRelError φMC φRef = (1 / (I : ℝ)) * ∑ i : Fin I, |φMC i - φRef i| / φRef i := by
  rw [avgRelError, NumericalAnalysis.meanGridValue_def, Fintype.card_fin]
  ring

theorem avgRelError_eq_avgRelStdDev {I : ℕ} (φMC φRef : Fin I → ℝ) :
    avgRelError φMC φRef = avgRelStdDev (fun i ↦ |φMC i - φRef i|) φRef := by rfl

theorem avgRelError_nonneg {I : ℕ} {φMC φRef : Fin I → ℝ} (hRef : ∀ i, 0 ≤ φRef i) :
    0 ≤ avgRelError φMC φRef :=
  avgRelStdDev_nonneg (fun _ ↦ abs_nonneg _) hRef

@[simp, grind =]
theorem avgRelError_self {I : ℕ} (φ : Fin I → ℝ) : avgRelError φ φ = 0 := by
  simp [avgRelError_def]

theorem avgRelError_eq_zero_iff {I : ℕ} [NeZero I] {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, 0 < φRef i) :
    avgRelError φMC φRef = 0 ↔ φMC = φRef := by
  have hI : (1 / (I : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne I))
  rw [avgRelError_def, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hI),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hRef i).le]
  constructor
  · intro h
    ext i
    have hi := div_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact sub_eq_zero.mp (abs_eq_zero.mp (hi.resolve_right (hRef i).ne'))
  · rintro rfl i _
    simp

theorem avgRelError_pos_iff {I : ℕ} [NeZero I] {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, 0 < φRef i) :
    0 < avgRelError φMC φRef ↔ φMC ≠ φRef := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ heq ↦ hne ((avgRelError_eq_zero_iff hRef).mpr heq).symm,
    fun hne ↦ ⟨avgRelError_nonneg fun i ↦ (hRef i).le, fun h0 ↦
      hne ((avgRelError_eq_zero_iff hRef).mp h0.symm)⟩⟩

theorem avgRelError_scale_pos {I : ℕ} {c : ℝ} (hc : 0 < c) (φMC φRef : Fin I → ℝ) :
    avgRelError (c • φMC) (c • φRef) = avgRelError φMC φRef := by
  rw [avgRelError, avgRelError]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Unreached-cell lower bound on `avgRelError`: if `φMC` vanishes on a set `S` of cells where
`0 < φRef`, then each cell in `S` contributes `1` to the sum, giving
`(S.card : ℝ) / (I : ℝ) ≤ avgRelError φMC φRef`. -/
theorem avgRelError_unreached_lower_bound {I : ℕ} {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, 0 < φRef i) {S : Finset (Fin I)} (hS : ∀ i ∈ S, φMC i = 0) :
    (S.card : ℝ) / (I : ℝ) ≤ avgRelError φMC φRef := by
  rw [avgRelError_def]
  have hS_sum : (S.card : ℝ) = ∑ i ∈ S, |φMC i - φRef i| / φRef i := by
    calc
      (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, |φMC i - φRef i| / φRef i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hS i hi, zero_sub, abs_neg, abs_of_pos (hRef i), div_self (hRef i).ne']
  have hle : (S.card : ℝ) ≤ ∑ i : Fin I, |φMC i - φRef i| / φRef i := by
    rw [hS_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ div_nonneg (abs_nonneg _) (hRef i).le
  calc
    (S.card : ℝ) / (I : ℝ) = (1 / (I : ℝ)) * (S.card : ℝ) := by ring
    _ ≤ (1 / (I : ℝ)) * ∑ i : Fin I, |φMC i - φRef i| / φRef i :=
      mul_le_mul_of_nonneg_left hle (by positivity)

end AverageRelativeMetrics

/-! ### Mean-Square Relative Metrics, Global FOMs, Uniformity Optimality, and Normalized FOMs -/

section MeanSquareAndGlobalFOM

/-- Mean-square cellwise relative standard deviation
`(1 / I) \sum_{i=1}^I (\sigma_i^n / \phi_{i,mc}^n)^2`,
backed by `NumericalAnalysis.rootMeanSquareError`. -/
def meanSqRelStdDev {I : ℕ} (σ φMC : Fin I → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError (fun i ↦ σ i / φMC i) 0 ^ 2

/-- Definitional expansion of `meanSqRelStdDev`. -/
theorem meanSqRelStdDev_def {I : ℕ} (σ φMC : Fin I → ℝ) :
    meanSqRelStdDev σ φMC = (1 / (I : ℝ)) * ∑ i : Fin I, (σ i / φMC i) ^ 2 := by
  rw [meanSqRelStdDev, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin]
  simp only [Pi.zero_apply, sub_zero]
  ring

theorem meanSqRelStdDev_nonneg {I : ℕ} (σ φMC : Fin I → ℝ) : 0 ≤ meanSqRelStdDev σ φMC :=
  sq_nonneg _

theorem meanSqRelStdDev_pos_iff {I : ℕ} (σ φMC : Fin I → ℝ) :
    0 < meanSqRelStdDev σ φMC ↔ ∃ i, σ i ≠ 0 ∧ φMC i ≠ 0 := by
  rw [meanSqRelStdDev, sq_pos_iff, ne_eq, NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext i
    simp only [Pi.zero_apply, div_eq_zero_iff]
    exact by_cases (fun hσ ↦ Or.inl hσ) (fun hσ ↦ Or.inr (h i hσ))
  · rintro ⟨i, hσ, hφ⟩ heq
    have hi : σ i / φMC i = 0 := congrFun heq i
    exact div_ne_zero hσ hφ hi

/-- Exact bias–variance decomposition of `meanSqRelStdDev` into the squared average relative
standard deviation plus the centered mean-square discrepancy. -/
theorem meanSqRelStdDev_eq_avgRelStdDev_sq_add_centered {I : ℕ} (σ φMC : Fin I → ℝ) :
    meanSqRelStdDev σ φMC =
      avgRelStdDev σ φMC ^ 2 +
        NumericalAnalysis.rootMeanSquareError
          (fun i ↦ σ i / φMC i - avgRelStdDev σ φMC) 0 ^ 2 := by
  have h := NumericalAnalysis.rootMeanSquareError_sq_eq_mean_sq_add_centered
    (fun i ↦ σ i / φMC i) (0 : Fin I → ℝ)
  have hzero : (fun _ : Fin I ↦ (0 : ℝ)) = (0 : Fin I → ℝ) := funext fun _ ↦ rfl
  simpa only [meanSqRelStdDev, avgRelStdDev, NumericalAnalysis.meanGridValue_zero, sub_zero,
    Pi.zero_apply, hzero] using h

/-- Jensen / Cauchy–Schwarz inequality: `avgRelStdDev σ φMC ^ 2 ≤ meanSqRelStdDev σ φMC`. -/
theorem avgRelStdDev_sq_le_meanSqRelStdDev {I : ℕ} (σ φMC : Fin I → ℝ) :
    avgRelStdDev σ φMC ^ 2 ≤ meanSqRelStdDev σ φMC := by
  rw [meanSqRelStdDev_eq_avgRelStdDev_sq_add_centered]
  linarith [sq_nonneg (NumericalAnalysis.rootMeanSquareError
    (fun i ↦ σ i / φMC i - avgRelStdDev σ φMC) 0)]

/-- Equality `avgRelStdDev σ φMC ^ 2 = meanSqRelStdDev σ φMC` holds on a nonempty grid if and
only if the relative standard deviation `σ i / φMC i` is spatially uniform. -/
theorem avgRelStdDev_sq_eq_meanSqRelStdDev_iff {I : ℕ} [NeZero I] (σ φMC : Fin I → ℝ) :
    avgRelStdDev σ φMC ^ 2 = meanSqRelStdDev σ φMC ↔
      ∀ i j, σ i / φMC i = σ j / φMC j := by
  rw [meanSqRelStdDev_eq_avgRelStdDev_sq_add_centered]
  have hsq_zero :
      avgRelStdDev σ φMC ^ 2 =
        avgRelStdDev σ φMC ^ 2 +
          NumericalAnalysis.rootMeanSquareError
            (fun i ↦ σ i / φMC i - avgRelStdDev σ φMC) 0 ^ 2 ↔
        NumericalAnalysis.rootMeanSquareError
          (fun i ↦ σ i / φMC i - avgRelStdDev σ φMC) 0 = 0 := by
    constructor
    · intro h
      have hsq :
          NumericalAnalysis.rootMeanSquareError
            (fun i ↦ σ i / φMC i - avgRelStdDev σ φMC) 0 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    · intro h
      rw [h]
      ring
  rw [hsq_zero, NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
  constructor
  · intro h i j
    have hi : σ i / φMC i - avgRelStdDev σ φMC = 0 := congrFun h i
    have hj : σ j / φMC j - avgRelStdDev σ φMC = 0 := congrFun h j
    linarith
  · intro h
    ext i
    simp only [Pi.zero_apply, sub_eq_zero]
    have hconst : (fun j : Fin I ↦ σ j / φMC j) = fun _ ↦ σ i / φMC i :=
      funext fun j ↦ h j i
    rw [avgRelStdDev, hconst, NumericalAnalysis.meanGridValue_const]

private lemma meanSqRelStdDev_scale_sigma {I : ℕ} (c : ℝ) (σ φMC : Fin I → ℝ) :
    meanSqRelStdDev (c • σ) φMC = c ^ 2 * meanSqRelStdDev σ φMC := by
  rw [meanSqRelStdDev_def, meanSqRelStdDev_def]
  have hsum :
      ∑ i : Fin I, ((c • σ) i / φMC i) ^ 2 = c ^ 2 * ∑ i : Fin I, (σ i / φMC i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  ring

private lemma meanSqRelStdDev_scale_both {I : ℕ} {c : ℝ} (hc : c ≠ 0) (σ φMC : Fin I → ℝ) :
    meanSqRelStdDev (c • σ) (c • φMC) = meanSqRelStdDev σ φMC := by
  rw [meanSqRelStdDev_def, meanSqRelStdDev_def]
  have hsum :
      ∑ i : Fin I, ((c • σ) i / (c • φMC) i) ^ 2 = ∑ i : Fin I, (σ i / φMC i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  rw [hsum]

/-- Mean-square cellwise relative error
`(1 / I) \sum_{i=1}^I (|\phi_{i,mc}^n - \phi_{i,ref}^n| / \phi_{i,ref}^n)^2`,
backed by `NumericalAnalysis.rootMeanSquareError`. -/
def meanSqRelError {I : ℕ} (φMC φRef : Fin I → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError (fun i ↦ |φMC i - φRef i| / φRef i) 0 ^ 2

/-- Definitional expansion of `meanSqRelError`. -/
theorem meanSqRelError_def {I : ℕ} (φMC φRef : Fin I → ℝ) :
    meanSqRelError φMC φRef =
      (1 / (I : ℝ)) * ∑ i : Fin I, (|φMC i - φRef i| / φRef i) ^ 2 := by
  rw [meanSqRelError, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin]
  simp only [Pi.zero_apply, sub_zero]
  ring

theorem meanSqRelError_eq_meanSqRelStdDev {I : ℕ} (φMC φRef : Fin I → ℝ) :
    meanSqRelError φMC φRef = meanSqRelStdDev (fun i ↦ |φMC i - φRef i|) φRef := by rfl

theorem meanSqRelError_nonneg {I : ℕ} (φMC φRef : Fin I → ℝ) : 0 ≤ meanSqRelError φMC φRef :=
  sq_nonneg _

@[simp, grind =]
theorem meanSqRelError_self {I : ℕ} (φ : Fin I → ℝ) : meanSqRelError φ φ = 0 := by
  simp [meanSqRelError_def]

theorem meanSqRelError_pos_iff {I : ℕ} {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, 0 < φRef i) :
    0 < meanSqRelError φMC φRef ↔ φMC ≠ φRef := by
  rw [meanSqRelError_eq_meanSqRelStdDev, meanSqRelStdDev_pos_iff]
  constructor
  · rintro ⟨i, hi, _⟩ heq
    exact hi (by simp [heq])
  · intro hne
    have hex : ∃ i, φMC i ≠ φRef i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, abs_ne_zero.mpr (sub_ne_zero.mpr hi), (hRef i).ne'⟩

theorem avgRelError_sq_le_meanSqRelError {I : ℕ} (φMC φRef : Fin I → ℝ) :
    avgRelError φMC φRef ^ 2 ≤ meanSqRelError φMC φRef :=
  avgRelStdDev_sq_le_meanSqRelStdDev _ _

theorem avgRelError_sq_eq_meanSqRelError_iff {I : ℕ} [NeZero I] (φMC φRef : Fin I → ℝ) :
    avgRelError φMC φRef ^ 2 = meanSqRelError φMC φRef ↔
      ∀ i j, |φMC i - φRef i| / φRef i = |φMC j - φRef j| / φRef j :=
  avgRelStdDev_sq_eq_meanSqRelStdDev_iff _ _

/-- Unreached-cell lower bound on `meanSqRelError`: if `φMC` vanishes on a set `S` of cells where
`0 < φRef`, then `(S.card : ℝ) / (I : ℝ) ≤ meanSqRelError φMC φRef`. -/
theorem meanSqRelError_unreached_lower_bound {I : ℕ} {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, 0 < φRef i) {S : Finset (Fin I)} (hS : ∀ i ∈ S, φMC i = 0) :
    (S.card : ℝ) / (I : ℝ) ≤ meanSqRelError φMC φRef := by
  rw [meanSqRelError_def]
  have hS_sum : (S.card : ℝ) = ∑ i ∈ S, (|φMC i - φRef i| / φRef i) ^ 2 := by
    calc
      (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, (|φMC i - φRef i| / φRef i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hS i hi, zero_sub, abs_neg, abs_of_pos (hRef i), div_self (hRef i).ne', one_pow]
  have hle : (S.card : ℝ) ≤ ∑ i : Fin I, (|φMC i - φRef i| / φRef i) ^ 2 := by
    rw [hS_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
  calc
    (S.card : ℝ) / (I : ℝ) = (1 / (I : ℝ)) * (S.card : ℝ) := by ring
    _ ≤ (1 / (I : ℝ)) * ∑ i : Fin I, (|φMC i - φRef i| / φRef i) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)

/-- Global relative-standard-deviation figure of merit `\eqref{eqn:FOM_sigma}`:
`FOM_\sigma^n = 1 / (\tau^n * [(1 / I) \sum_{i=1}^I (\sigma_i^n / \phi_{i,mc}^n)^2])`. -/
def fomStdDev {I : ℕ} (τ : ℝ) (σ φMC : Fin I → ℝ) : ℝ :=
  1 / (τ * meanSqRelStdDev σ φMC)

/-- Definitional expansion of `fomStdDev` matching Eq. `\eqref{eqn:FOM_sigma}`. -/
theorem fomStdDev_def {I : ℕ} (τ : ℝ) (σ φMC : Fin I → ℝ) :
    fomStdDev τ σ φMC = 1 / (τ * ((1 / (I : ℝ)) * ∑ i : Fin I, (σ i / φMC i) ^ 2)) := by
  rw [fomStdDev, meanSqRelStdDev_def]

theorem fomStdDev_nonneg {I : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (σ φMC : Fin I → ℝ) :
    0 ≤ fomStdDev τ σ φMC :=
  div_nonneg zero_le_one (mul_nonneg hτ (meanSqRelStdDev_nonneg σ φMC))

theorem fomStdDev_pos {I : ℕ} {τ : ℝ} (hτ : 0 < τ) {σ φMC : Fin I → ℝ}
    (hσ : ∃ i, σ i ≠ 0 ∧ φMC i ≠ 0) :
    0 < fomStdDev τ σ φMC := by
  have hm : 0 < meanSqRelStdDev σ φMC := (meanSqRelStdDev_pos_iff σ φMC).mpr hσ
  exact div_pos one_pos (mul_pos hτ hm)

theorem fomStdDev_scale_tau {I : ℕ} (a τ : ℝ) (σ φMC : Fin I → ℝ) :
    fomStdDev (a * τ) σ φMC = a⁻¹ * fomStdDev τ σ φMC := by
  rw [fomStdDev, fomStdDev, mul_assoc, one_div, mul_inv, one_div]

theorem fomStdDev_scale_sigma {I : ℕ} (τ c : ℝ) (σ φMC : Fin I → ℝ) :
    fomStdDev τ (c • σ) φMC = (c ^ 2)⁻¹ * fomStdDev τ σ φMC := by
  rw [fomStdDev, fomStdDev, meanSqRelStdDev_scale_sigma,
    show τ * (c ^ 2 * meanSqRelStdDev σ φMC) = c ^ 2 * (τ * meanSqRelStdDev σ φMC) by ring,
    one_div, mul_inv, one_div]

theorem fomStdDev_scale_both {I : ℕ} {c : ℝ} (hc : c ≠ 0) (τ : ℝ) (σ φMC : Fin I → ℝ) :
    fomStdDev τ (c • σ) (c • φMC) = fomStdDev τ σ φMC := by
  rw [fomStdDev, fomStdDev, meanSqRelStdDev_scale_both hc]

/-- Monte Carlo sample-count invariance of `fomStdDev`: under `1 / √H` standard-deviation
scaling and linear runtime `c * H`, the global figure of merit is invariant for `0 < H`. -/
theorem fomStdDev_sample_invariant {I : ℕ} {c H : ℝ} (hH : 0 < H) (s φMC : Fin I → ℝ) :
    fomStdDev (c * H) (fun i ↦ s i / Real.sqrt H) φMC = fomStdDev c s φMC := by
  have hfun : (fun i ↦ s i / Real.sqrt H) = (Real.sqrt H)⁻¹ • s := by
    ext i
    simp [div_eq_inv_mul]
  rw [hfun, fomStdDev, fomStdDev, meanSqRelStdDev_scale_sigma, inv_pow, Real.sq_sqrt hH.le]
  congr 1
  field_simp [hH.ne']

theorem fomStdDev_antitone_tau {I : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (σ φMC : Fin I → ℝ) :
    fomStdDev τ₂ σ φMC ≤ fomStdDev τ₁ σ φMC := by
  rcases (meanSqRelStdDev_nonneg σ φMC).eq_or_lt with h0 | hm
  · simp [fomStdDev, ← h0]
  · rw [fomStdDev, fomStdDev]
    exact one_div_le_one_div_of_le (mul_pos hτ₁ hm) (mul_le_mul_of_nonneg_right hτ hm.le)

theorem fomStdDev_antitone_relStdDev {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {σ₁ φMC₁ σ₂ φMC₂ : Fin I → ℝ}
    (hpos : ∃ i, σ₁ i ≠ 0 ∧ φMC₁ i ≠ 0)
    (hle : ∀ i, |σ₁ i / φMC₁ i| ≤ |σ₂ i / φMC₂ i|) :
    fomStdDev τ σ₂ φMC₂ ≤ fomStdDev τ σ₁ φMC₁ := by
  have hm₁ : 0 < meanSqRelStdDev σ₁ φMC₁ := (meanSqRelStdDev_pos_iff σ₁ φMC₁).mpr hpos
  have hsq : meanSqRelStdDev σ₁ φMC₁ ≤ meanSqRelStdDev σ₂ φMC₂ := by
    rw [meanSqRelStdDev_def, meanSqRelStdDev_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← sq_abs (σ₁ i / φMC₁ i), ← sq_abs (σ₂ i / φMC₂ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  rw [fomStdDev, fomStdDev]
  exact one_div_le_one_div_of_le (mul_pos hτ hm₁) (mul_le_mul_of_nonneg_left hsq hτ.le)

/-- Uniformity upper bound on `fomStdDev`: for fixed runtime `τ > 0` and positive average relative
standard deviation, `fomStdDev τ σ φMC ≤ 1 / (τ * avgRelStdDev σ φMC ^ 2)`. -/
theorem fomStdDev_le_inv_mul_avgRelStdDev_sq {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {σ φMC : Fin I → ℝ} (havg : 0 < avgRelStdDev σ φMC) :
    fomStdDev τ σ φMC ≤ 1 / (τ * avgRelStdDev σ φMC ^ 2) := by
  have hsq : 0 < avgRelStdDev σ φMC ^ 2 := sq_pos_of_pos havg
  rw [fomStdDev]
  exact one_div_le_one_div_of_le (mul_pos hτ hsq)
    (mul_le_mul_of_nonneg_left (avgRelStdDev_sq_le_meanSqRelStdDev σ φMC) hτ.le)

/-- Spatial uniformity optimality characterization for `fomStdDev`: on a nonempty grid with
`0 < τ` and `0 < avgRelStdDev σ φMC`, `fomStdDev` achieves its upper bound
`1 / (τ * avgRelStdDev σ φMC ^ 2)` if and only if the relative standard deviation `σ i / φMC i`
is spatially uniform. -/
theorem fomStdDev_eq_inv_mul_avgRelStdDev_sq_iff {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {σ φMC : Fin I → ℝ} (havg : 0 < avgRelStdDev σ φMC) :
    fomStdDev τ σ φMC = 1 / (τ * avgRelStdDev σ φMC ^ 2) ↔
      ∀ i j, σ i / φMC i = σ j / φMC j := by
  have hI : I ≠ 0 := by
    rintro rfl
    simp [avgRelStdDev_def] at havg
  have hsq_pos : 0 < avgRelStdDev σ φMC ^ 2 := sq_pos_of_pos havg
  have hm_pos : 0 < meanSqRelStdDev σ φMC :=
    hsq_pos.trans_le (avgRelStdDev_sq_le_meanSqRelStdDev σ φMC)
  rw [fomStdDev, div_eq_div_iff (mul_pos hτ hm_pos).ne' (mul_pos hτ hsq_pos).ne',
    one_mul, one_mul, mul_right_inj' hτ.ne']
  exact @avgRelStdDev_sq_eq_meanSqRelStdDev_iff I ⟨hI⟩ σ φMC

/-- Global relative-error figure of merit `\eqref{eqn:FOM_error}`:
`FOM_{Error}^n =
  1 / (\tau^n * [(1 / I) \sum_{i=1}^I (|\phi_{i,mc}^n - \phi_{i,ref}^n| / \phi_{i,ref}^n)^2])`. -/
def fomError {I : ℕ} (τ : ℝ) (φMC φRef : Fin I → ℝ) : ℝ :=
  1 / (τ * meanSqRelError φMC φRef)

/-- Definitional expansion of `fomError` matching Eq. `\eqref{eqn:FOM_error}`. -/
theorem fomError_def {I : ℕ} (τ : ℝ) (φMC φRef : Fin I → ℝ) :
    fomError τ φMC φRef =
      1 / (τ * ((1 / (I : ℝ)) * ∑ i : Fin I, (|φMC i - φRef i| / φRef i) ^ 2)) := by
  rw [fomError, meanSqRelError_def]

theorem fomError_eq_fomStdDev {I : ℕ} (τ : ℝ) (φMC φRef : Fin I → ℝ) :
    fomError τ φMC φRef = fomStdDev τ (fun i ↦ |φMC i - φRef i|) φRef := by rfl

theorem fomError_nonneg {I : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (φMC φRef : Fin I → ℝ) :
    0 ≤ fomError τ φMC φRef :=
  fomStdDev_nonneg hτ _ _

theorem fomError_pos {I : ℕ} {τ : ℝ} (hτ : 0 < τ) {φMC φRef : Fin I → ℝ}
    (hRef : ∀ i, φRef i ≠ 0) (hne : φMC ≠ φRef) :
    0 < fomError τ φMC φRef := by
  have hex : ∃ i, |φMC i - φRef i| ≠ 0 ∧ φRef i ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (by_contra fun habs ↦ hRef i (h i habs)))
  exact fomStdDev_pos hτ hex

theorem fomError_scale_tau {I : ℕ} (a τ : ℝ) (φMC φRef : Fin I → ℝ) :
    fomError (a * τ) φMC φRef = a⁻¹ * fomError τ φMC φRef :=
  fomStdDev_scale_tau a τ _ _

theorem fomError_scale_flux {I : ℕ} {c : ℝ} (hc : c ≠ 0) (τ : ℝ) (φMC φRef : Fin I → ℝ) :
    fomError τ (c • φMC) (c • φRef) = fomError τ φMC φRef := by
  rw [fomError_def, fomError_def]
  have hsum :
      ∑ i : Fin I, (|(c • φMC) i - (c • φRef) i| / (c • φRef) i) ^ 2 =
        ∑ i : Fin I, (|φMC i - φRef i| / φRef i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, div_pow, mul_pow, sq_abs]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp [hc2]
  rw [hsum]

theorem fomError_antitone_tau {I : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (φMC φRef : Fin I → ℝ) :
    fomError τ₂ φMC φRef ≤ fomError τ₁ φMC φRef :=
  fomStdDev_antitone_tau hτ₁ hτ _ _

theorem fomError_antitone_relError {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {φMC₁ φRef₁ φMC₂ φRef₂ : Fin I → ℝ}
    (hRef₁ : ∀ i, 0 ≤ φRef₁ i) (hRef₂ : ∀ i, 0 ≤ φRef₂ i)
    (hpos : ∃ i, φMC₁ i ≠ φRef₁ i ∧ φRef₁ i ≠ 0)
    (hle : ∀ i, |φMC₁ i - φRef₁ i| / φRef₁ i ≤ |φMC₂ i - φRef₂ i| / φRef₂ i) :
    fomError τ φMC₂ φRef₂ ≤ fomError τ φMC₁ φRef₁ := by
  obtain ⟨i, hi1, hi2⟩ := hpos
  refine fomStdDev_antitone_relStdDev hτ ⟨i, abs_ne_zero.mpr (sub_ne_zero.mpr hi1), hi2⟩
    fun j ↦ ?_
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (hRef₁ j)),
    abs_of_nonneg (div_nonneg (abs_nonneg _) (hRef₂ j))]
  exact hle j

theorem fomError_le_inv_mul_avgRelError_sq {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {φMC φRef : Fin I → ℝ} (havg : 0 < avgRelError φMC φRef) :
    fomError τ φMC φRef ≤ 1 / (τ * avgRelError φMC φRef ^ 2) :=
  fomStdDev_le_inv_mul_avgRelStdDev_sq hτ havg

/-- Unreached-cell upper bound on `fomError`: if particles fail to reach a nonempty set `S` of
cells where `0 < φRef`, then `fomError τ φMC φRef ≤ (I : ℝ) / (τ * (S.card : ℝ))`. -/
theorem fomError_le_of_unreached {I : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {φMC φRef : Fin I → ℝ} (hRef : ∀ i, 0 < φRef i)
    {S : Finset (Fin I)} (hS_ne : S.Nonempty) (hS : ∀ i ∈ S, φMC i = 0) :
    fomError τ φMC φRef ≤ (I : ℝ) / (τ * (S.card : ℝ)) := by
  have ⟨i₀, _⟩ := hS_ne
  have hI : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hfrac : (0 : ℝ) < (S.card : ℝ) / (I : ℝ) := div_pos hScard hI
  have hm := meanSqRelError_unreached_lower_bound hRef hS
  have heq : 1 / (τ * ((S.card : ℝ) / (I : ℝ))) = (I : ℝ) / (τ * (S.card : ℝ)) := by
    field_simp [hI.ne', hScard.ne', hτ.ne']
  rw [fomError, ← heq]
  exact one_div_le_one_div_of_le (mul_pos hτ hfrac) (mul_le_mul_of_nonneg_left hm hτ.le)

/-- Normalized figure of merit `FOM^{method} / FOM^{analog}` relative to analog Monte Carlo. -/
def normalizedFOM (fomMethod fomAnalog : ℝ) : ℝ :=
  fomMethod / fomAnalog

/-- Definitional expansion of `normalizedFOM`. -/
theorem normalizedFOM_def (fomMethod fomAnalog : ℝ) :
    normalizedFOM fomMethod fomAnalog = fomMethod / fomAnalog := by rfl

theorem normalizedFOM_self {fom : ℝ} (hfom : fom ≠ 0) : normalizedFOM fom fom = 1 :=
  div_self hfom

theorem normalizedFOM_fomStdDev_eq {I : ℕ} (τMethod τAnalog : ℝ)
    (σMethod φMethod σAnalog φAnalog : Fin I → ℝ) :
    normalizedFOM (fomStdDev τMethod σMethod φMethod) (fomStdDev τAnalog σAnalog φAnalog) =
      (τAnalog * meanSqRelStdDev σAnalog φAnalog) /
        (τMethod * meanSqRelStdDev σMethod φMethod) := by
  rw [normalizedFOM_def, fomStdDev, fomStdDev, one_div, one_div, div_eq_mul_inv, inv_inv,
    mul_comm, ← div_eq_mul_inv]

theorem normalizedFOM_fomError_eq {I : ℕ} (τMethod τAnalog : ℝ)
    (φMethod φAnalog φRef : Fin I → ℝ) :
    normalizedFOM (fomError τMethod φMethod φRef) (fomError τAnalog φAnalog φRef) =
      (τAnalog * meanSqRelError φAnalog φRef) / (τMethod * meanSqRelError φMethod φRef) := by
  rw [normalizedFOM_def, fomError, fomError, one_div, one_div, div_eq_mul_inv, inv_inv,
    mul_comm, ← div_eq_mul_inv]

theorem one_lt_normalizedFOM_fomError_iff {I : ℕ} {τMethod τAnalog : ℝ}
    (hτM : 0 < τMethod) (hτA : 0 < τAnalog) {φMethod φAnalog φRef : Fin I → ℝ}
    (hRef : ∀ i, φRef i ≠ 0) (hM : φMethod ≠ φRef) (hA : φAnalog ≠ φRef) :
    1 < normalizedFOM (fomError τMethod φMethod φRef) (fomError τAnalog φAnalog φRef) ↔
      τMethod * meanSqRelError φMethod φRef < τAnalog * meanSqRelError φAnalog φRef := by
  have hFM : 0 < fomError τMethod φMethod φRef := fomError_pos hτM hRef hM
  have hFA : 0 < fomError τAnalog φAnalog φRef := fomError_pos hτA hRef hA
  have hdenM : 0 < τMethod * meanSqRelError φMethod φRef := by
    rw [fomError, one_div, inv_pos] at hFM
    exact hFM
  rw [normalizedFOM_fomError_eq, one_lt_div hdenM]

end MeanSquareAndGlobalFOM

/-! ### Joint Cross-Section 4-Cell Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessDx : Fin 4 → ℝ := fun _ ↦ 1
private def witnessPhiRef : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 2000]
private def witnessPhiPrev : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 1000]
private def witnessPhiAux : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 2000]
private def witnessPhiAnalog : Fin 4 → ℝ := ![1, 1 / 2, 0, 0]
private def witnessSigma : Fin 4 → ℝ := ![1 / 100, 1 / 50, 1 / 25, 1 / 20]

private lemma witnessDx_pos (i : Fin 4) : 0 < witnessDx i := by norm_num [witnessDx]

private lemma witnessPhiRef_pos (i : Fin 4) : 0 < witnessPhiRef i := by
  fin_cases i <;> norm_num [witnessPhiRef]

private lemma witnessSigma_pos (i : Fin 4) : 0 < witnessSigma i := by
  fin_cases i <;> norm_num [witnessSigma]

private lemma witnessPhiAux_bounds (i : Fin 4) :
    witnessPhiAux i ∈ Set.Icc (1 / 2000 : ℝ) 1 := by
  fin_cases i <;> norm_num [witnessPhiAux]

private lemma witnessPhiFiltered_eval :
    let φCurr := movingAvgFilter azurv1MAHalfWidth witnessPhiAux
    φCurr 0 = 1 ∧ φCurr 1 = 7 / 12 ∧ φCurr 2 = 1501 / 6000 ∧ φCurr 3 = 1 / 2000 := by
  intro φCurr
  have hma0 : maHalfWidth azurv1MAHalfWidth (0 : Fin 4) = 0 := by simp [maHalfWidth_def]
  have hma1 : maHalfWidth azurv1MAHalfWidth (1 : Fin 4) = 1 := by
    simp [maHalfWidth_def, azurv1MAHalfWidth_def]
  have hma2 : maHalfWidth azurv1MAHalfWidth (2 : Fin 4) = 1 := by
    simp [maHalfWidth_def, azurv1MAHalfWidth_def]
  have hma3 : maHalfWidth azurv1MAHalfWidth (3 : Fin 4) = 0 := by simp [maHalfWidth_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show φCurr 0 = movingAvgFilter azurv1MAHalfWidth witnessPhiAux 0 from rfl,
      movingAvgFilter_of_maHalfWidth_eq_zero _ hma0]
    norm_num [witnessPhiAux]
  · rw [show φCurr 1 = movingAvgFilter azurv1MAHalfWidth witnessPhiAux 1 from rfl,
      movingAvgFilter_eq_sum_maWindow, hma1]
    have hwin1 : maWindow azurv1MAHalfWidth (1 : Fin 4) = {0, 1, 2} := by
      ext j; fin_cases j <;> simp [mem_maWindow, hma1]
    rw [hwin1]; norm_num [witnessPhiAux]
  · rw [show φCurr 2 = movingAvgFilter azurv1MAHalfWidth witnessPhiAux 2 from rfl,
      movingAvgFilter_eq_sum_maWindow, hma2]
    have hwin2 : maWindow azurv1MAHalfWidth (2 : Fin 4) = {1, 2, 3} := by
      ext j; fin_cases j <;> simp [mem_maWindow, hma2]
    rw [hwin2]; norm_num [witnessPhiAux]
  · rw [show φCurr 3 = movingAvgFilter azurv1MAHalfWidth witnessPhiAux 3 from rfl,
      movingAvgFilter_of_maHalfWidth_eq_zero _ hma3]
    norm_num [witnessPhiAux]

/-- Joint cross-section 4-cell (`I = 4`) non-vacuity witness demonstrating simultaneous
consistency of AZURV1 benchmark admissibility and supercriticality, HWW parameter constraints
(`azurv1Rho`, `azurv1EpsMin`, `azurv1MAHalfWidth`, `azurv1UpdateFrac`), moving-average
closure/flux filtering (`movingAvgFilter`), standard-vs-modified weight-window ordering and
window bounds (`wwCenterStandard`, `wwCenter`, `wwFloor`, `wwCeiling`), positive weighted
`L_2`-norm and relative error, relative change rate stability `0 < \alpha^n < 1`, positive
average relative standard deviation and relative error, positive global FOMs `FOM_\sigma` and
`FOM_{Error}`, strict spatial uniformity gap, and normalized FOM efficiency gain (`1 < FOM_method /
FOM_analog`) overcoming higher hybrid runtime (`\tau_{\mathrm{analog}} < \tau`). -/
theorem azurv1_joint_nonvacuity_witness :
    ∃ (dx φRef φPrev φAux φAnalog σ : Fin 4 → ℝ) (τ τAnalog : ℝ),
      let φCurr := movingAvgFilter azurv1MAHalfWidth φAux
      let ww := fun i ↦ wwCenter φCurr azurv1EpsMin i
      let wwStandard := fun i ↦ wwCenterStandard φCurr i
      (∀ i, 0 < dx i) ∧ (∀ i, 0 < φRef i) ∧ 0 < τ ∧ 0 < τAnalog ∧ τAnalog < τ ∧
      (∀ i, 0 < σ i) ∧
      IsAdmissible azurv1Problem ∧
      1 < kInf azurv1SigmaT azurv1SigmaS azurv1SigmaF azurv1NuF ∧
      0 < (1 / (azurv1Speed * azurv1Dt) +
        (1 / 2 : ℝ) * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF)) ∧
      (∀ p : Fin azurv1Updates, azurv1UpdateFrac (p.1 + 1) ∈ Set.Ioo 0 1) ∧
      (∀ i, wwStandard i ≤ ww i ∧ ww i ∈ Set.Icc azurv1EpsMin 1 ∧
        wwFloor (ww i) azurv1Rho < ww i ∧ ww i < wwCeiling (ww i) azurv1Rho) ∧
      0 < weightedL2Norm dx φCurr ∧
      0 < relChangeRate dx φPrev φCurr ∧ relChangeRate dx φPrev φCurr < 1 ∧
      0 < relativeWeightedL2Error dx φRef φCurr ∧
      0 < avgRelStdDev σ φCurr ∧
      0 < avgRelError φCurr φRef ∧
      0 < fomStdDev τ σ φCurr ∧
      0 < fomError τ φCurr φRef ∧
      fomStdDev τ σ φCurr < 1 / (τ * avgRelStdDev σ φCurr ^ 2) ∧
      1 < normalizedFOM (fomError τ φCurr φRef) (fomError τAnalog φAnalog φRef) := by
  refine ⟨witnessDx, witnessPhiRef, witnessPhiPrev, witnessPhiAux, witnessPhiAnalog,
    witnessSigma, 2, 1, ?_⟩
  intro φCurr ww wwStandard
  obtain ⟨h0, h1, h2, h3⟩ := witnessPhiFiltered_eval
  have hφ0 : φCurr 0 = 1 := h0
  have hφ1 : φCurr 1 = 7 / 12 := h1
  have hφ2 : φCurr 2 = 1501 / 6000 := h2
  have hφ3 : φCurr 3 = 1 / 2000 := h3
  have hφCurr_pos : ∀ i : Fin 4, 0 < φCurr i := fun i ↦ by
    fin_cases i
    · change 0 < φCurr 0; rw [hφ0]; norm_num
    · change 0 < φCurr 1; rw [hφ1]; norm_num
    · change 0 < φCurr 2; rw [hφ2]; norm_num
    · change 0 < φCurr 3; rw [hφ3]; norm_num
  have hφCurr_nonneg : ∀ i : Fin 4, 0 ≤ φCurr i := fun i ↦ (hφCurr_pos i).le
  have hmax_pos : 0 < wwMaxFlux φCurr := wwMaxFlux_pos ⟨0, hφCurr_pos 0⟩
  have hww_bounds : ∀ i, wwStandard i ≤ ww i ∧ ww i ∈ Set.Icc azurv1EpsMin 1 ∧
      wwFloor (ww i) azurv1Rho < ww i ∧ ww i < wwCeiling (ww i) azurv1Rho := by
    intro i
    have hstd := wwCenterStandard_le_wwCenter hφCurr_nonneg hmax_pos azurv1EpsMin_pos.le i
    have hmem := wwCenter_mem_Icc hφCurr_nonneg hmax_pos azurv1EpsMin_lt_one.le i
    have hw_pos : 0 < ww i := azurv1EpsMin_pos.trans_le hmem.1
    exact ⟨hstd, hmem, div_lt_self hw_pos azurv1Rho_gt_one,
      lt_mul_of_one_lt_right hw_pos azurv1Rho_gt_one⟩
  have hCurr_ne : φCurr ≠ 0 := fun hzero ↦ by
    have hz0 : φCurr 0 = 0 := congrFun hzero 0
    rw [hφ0] at hz0
    norm_num at hz0
  have hCurr_pos : 0 < weightedL2Norm witnessDx φCurr :=
    (weightedL2Norm_pos_iff witnessDx_pos φCurr).mpr hCurr_ne
  have hCurr_ne_prev : φCurr ≠ witnessPhiPrev := fun heq ↦ by
    have heq1 := congrFun heq 1
    rw [hφ1] at heq1
    norm_num [witnessPhiPrev] at heq1
  have hα_pos : 0 < relChangeRate witnessDx witnessPhiPrev φCurr :=
    (relChangeRate_pos_iff witnessDx_pos hCurr_ne).mpr hCurr_ne_prev
  have hα_lt : relChangeRate witnessDx witnessPhiPrev φCurr < 1 := by
    rw [relChangeRate_def, div_lt_one hCurr_pos]
    refine lt_of_pow_lt_pow_left₀ 2 (weightedL2Norm_nonneg _ _) ?_
    rw [weightedL2Norm_sq (fun i ↦ (witnessDx_pos i).le),
      weightedL2Norm_sq (fun i ↦ (witnessDx_pos i).le), Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Pi.sub_apply, witnessDx, witnessPhiPrev, hφ0, hφ1, hφ2, hφ3]
    norm_num
  have hRef_ne : witnessPhiRef ≠ 0 := fun hzero ↦ by
    have hz0 := congrFun hzero 0
    norm_num [witnessPhiRef] at hz0
  have hCurr_ne_ref : φCurr ≠ witnessPhiRef := fun heq ↦ by
    have heq1 := congrFun heq 1
    rw [hφ1] at heq1
    norm_num [witnessPhiRef] at heq1
  have hAnalog_ne_ref : witnessPhiAnalog ≠ witnessPhiRef := fun heq ↦ by
    have heq2 := congrFun heq 2
    norm_num [witnessPhiAnalog, witnessPhiRef] at heq2
  have hrelW_pos : 0 < relativeWeightedL2Error witnessDx witnessPhiRef φCurr :=
    (relativeWeightedL2Error_pos_iff witnessDx_pos hRef_ne).mpr hCurr_ne_ref
  have hAvgRSD_pos : 0 < avgRelStdDev witnessSigma φCurr :=
    avgRelStdDev_pos (fun i ↦ (witnessSigma_pos i).le) hφCurr_nonneg
      ⟨0, witnessSigma_pos 0, hφCurr_pos 0⟩
  have hAvgRE_pos : 0 < avgRelError φCurr witnessPhiRef :=
    (avgRelError_pos_iff witnessPhiRef_pos).mpr hCurr_ne_ref
  have hFOM_s_pos : 0 < fomStdDev 2 witnessSigma φCurr :=
    fomStdDev_pos (by norm_num) ⟨0, (witnessSigma_pos 0).ne', (hφCurr_pos 0).ne'⟩
  have hFOM_e_pos : 0 < fomError 2 φCurr witnessPhiRef :=
    fomError_pos (by norm_num) (fun i ↦ (witnessPhiRef_pos i).ne') hCurr_ne_ref
  have hFOM_gap : fomStdDev 2 witnessSigma φCurr < 1 / (2 * avgRelStdDev witnessSigma φCurr ^ 2)
    := by
    refine lt_of_le_of_ne (fomStdDev_le_inv_mul_avgRelStdDev_sq (by norm_num) hAvgRSD_pos) ?_
    rw [ne_eq, fomStdDev_eq_inv_mul_avgRelStdDev_sq_iff (by norm_num) hAvgRSD_pos]
    intro hunif
    have h03 := hunif 0 3
    rw [hφ0, hφ3] at h03
    norm_num [witnessSigma] at h03
  have hNormFOM_gt :
      1 < normalizedFOM (fomError 2 φCurr witnessPhiRef)
        (fomError 1 witnessPhiAnalog witnessPhiRef) := by
    rw [one_lt_normalizedFOM_fomError_iff (by norm_num) (by norm_num)
      (fun i ↦ (witnessPhiRef_pos i).ne') hCurr_ne_ref hAnalog_ne_ref]
    rw [meanSqRelError_def, meanSqRelError_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [witnessPhiAnalog, witnessPhiRef, hφ0, hφ1, hφ2, hφ3]
    norm_num
  refine ⟨witnessDx_pos, witnessPhiRef_pos, by norm_num, by norm_num, by norm_num,
    witnessSigma_pos, azurv1_isAdmissible, azurv1_kInf_gt_one,
    azurv1_hlosm_diag_pos ⟨by norm_num, by norm_num⟩, azurv1UpdateFrac_succ_mem_Ioo,
    hww_bounds, hCurr_pos, hα_pos, hα_lt, hrelW_pos, hAvgRSD_pos, hAvgRE_pos, hFOM_s_pos,
    hFOM_e_pos, hFOM_gap, hNormFOM_gt⟩

end NonVacuityWitness

end

end Papers.arxiv_2512_19925
