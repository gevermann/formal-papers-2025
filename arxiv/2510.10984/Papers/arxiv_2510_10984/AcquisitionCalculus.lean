module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Nai-Yuan Chiang, Tucker
   Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra, "A Constrained Multi-Fidelity
   Bayesian Optimization Method", arXiv:2510.10984, https://arxiv.org/abs/2510.10984. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Constrained Bayesian Optimization Acquisition Calculus

This module formalizes the constrained optimization formulation and closed-form Gaussian
acquisition functions for constrained Bayesian optimization in `arXiv:2510.10984` in Lean with
standard axioms: constrained feasibility and exact $\ell_1$ penalty merit, EI and UCB, PoF and
ECI, EMI and penalty updates, hybrid AECI, and the CUCB moment/variance hierarchy.

## Main declarations

* `Papers.arxiv_2510_10984.IsFeasible`, `Papers.arxiv_2510_10984.meritFunction`,
  `Papers.arxiv_2510_10984.observedMerit`, `Papers.arxiv_2510_10984.improvement`,
  `Papers.arxiv_2510_10984.ucb`, `Papers.arxiv_2510_10984.probOfFeasibility`,
  `Papers.arxiv_2510_10984.eci`, `Papers.arxiv_2510_10984.emi`,
  `Papers.arxiv_2510_10984.penaltyUpdate`, `Papers.arxiv_2510_10984.penaltyUpdateLoop`,
  `Papers.arxiv_2510_10984.aeci`, `Papers.arxiv_2510_10984.expectedViolation`,
  `Papers.arxiv_2510_10984.varianceViolation`, `Papers.arxiv_2510_10984.cucb`

## Source correspondence

* `Introduction.tex` & `Bayesian.tex` Sections 2.2–2.6
  (`\label{eqn:improvement}`–`\label{eqn:cucb-4}`).

## Formalization Notes

* `Bayesian.tex`, `\label{eqn:m-max-index}` & `\label{alg:penalty}` line 2: `argmax` vs `argmin`
  for $\psi_i$; witnessed by `argmax_observedMerit_selects_infeasible_and_diverges`.
* `Bayesian.tex`, `\label{eqn:cucb-4}`: omitted
  $\sum_{j=1}^m$ on $\mathbb{E}_t[c_j^+(x)]$; witnessed by
  `cucb_single_term_ne_merit_ucb_two_constraints`.
-/

@[expose] public section

namespace Papers.arxiv_2510_10984

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology NNReal ENNReal

section PrivateGaussianHelpers

private lemma var_toNNReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  simp [hσ.ne']

private lemma sqrt_coe_toNNReal_sq {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ := by
  rw [Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]

private lemma hasLaw_affine_gaussianReal_zero_one (μ σ : ℝ) :
    HasLaw (fun z : ℝ ↦ μ + σ * z) (gaussianReal μ (Real.toNNReal (σ ^ 2))) (gaussianReal 0 1) := by
  have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) σ
  have hadd := gaussianReal_const_add hmul μ
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = Real.toNNReal (σ ^ 2) := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rwa [show σ * 0 + μ = μ by ring, hvar] at hadd

private lemma integrable_pow_mul_gaussianPDFReal_zero_one (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 1 z) := by
  have hnorm : Integrable (fun z : ℝ ↦ ‖z‖ ^ k) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) k (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  have hpow : Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
    hnorm.mono' (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun z ↦ by rw [norm_pow])
  exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun z ↦ z ^ k)).mp hpow).congr
    (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hnorm : Tendsto (fun z : ℝ ↦ ‖z * gaussianPDFReal 0 1 z‖) atBot (𝓝 0) := by
    simpa only [norm_zero] using
      (tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact).norm
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero)]
  exact le_mul_of_one_le_left (gaussianPDFReal_nonneg 0 1 z)
    (by rw [abs_of_neg (by linarith)]; linarith)

private lemma integral_Iic_gaussianPDFReal_zero_one_eq_cdf (w : ℝ) :
    ∫ z in Iic w, gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) w := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦
      gaussianPDFReal_nonneg 0 1 z)]

private lemma integral_Iic_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, z * gaussianPDFReal 0 1 z = -gaussianPDFReal 0 1 w := by
  have hderiv : ∀ z ∈ Iic w,
      HasDerivAt (fun u ↦ -gaussianPDFReal 0 1 u) (z * gaussianPDFReal 0 1 z) z := by
    intro z _; convert (hasDerivAt_gaussianPDFReal 0 1 z).neg using 1; simp
  have hint : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
    simpa using integrable_pow_mul_gaussianPDFReal_zero_one 1
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn
    (by simpa using tendsto_gaussianPDFReal_zero_one_atBot.neg), sub_zero]

private lemma integral_Iic_sq_mul_gaussianPDFReal_zero_one (w : ℝ) :
    ∫ z in Iic w, z ^ 2 * gaussianPDFReal 0 1 z =
      cdf (gaussianReal 0 1) w - w * gaussianPDFReal 0 1 w := by
  have hderiv : ∀ z ∈ Iic w,
      HasDerivAt (fun u ↦ -u * gaussianPDFReal 0 1 u) ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z := by
    intro z _
    have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
      simpa using hasDerivAt_gaussianPDFReal 0 1 z
    convert h1.mul h2 using 1; ring
  have hfun : (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
      fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := by ext z; ring
  have hint : Integrable (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) :=
    hfun ▸ (integrable_pow_mul_gaussianPDFReal_zero_one 2).sub (integrable_gaussianPDFReal 0 1)
  have hbot : Tendsto (fun u : ℝ ↦ -u * gaussianPDFReal 0 1 u) atBot (𝓝 0) := by
    simpa [neg_mul] using
      (tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact).neg
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn hbot
  rw [sub_zero, hfun, integral_sub (integrable_pow_mul_gaussianPDFReal_zero_one 2).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn,
    integral_Iic_gaussianPDFReal_zero_one_eq_cdf] at hftc
  linarith

private lemma memLp_two_hinge_gaussianReal (yTarget μ σ : ℝ) :
    MemLp (fun x : ℝ ↦ max (yTarget - x) 0) 2 (gaussianReal μ (Real.toNNReal (σ ^ 2))) := by
  have hdom : MemLp (fun x : ℝ ↦ |yTarget| + ‖x‖) 2 (gaussianReal μ (Real.toNNReal (σ ^ 2))) :=
    (memLp_const |yTarget|).add (memLp_id_gaussianReal 2 : MemLp (id : ℝ → ℝ) 2 _).norm
  refine hdom.mono' ((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases le_total (yTarget - x) 0 with hle | hge
  · rw [max_eq_right hle]; positivity
  · rw [max_eq_left hge]; linarith [le_abs_self yTarget, neg_le_abs x]

private lemma variance_le_sq_sum_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i ∈ s, MemLp (Y i) 2 P) :
    variance (fun ω ↦ ∑ i ∈ s, Y i ω) P ≤ (∑ i ∈ s, Real.sqrt (variance (Y i) P)) ^ 2 := by
  classical
  have hcov : ∀ i ∈ s, ∀ j ∈ s, covariance (Y i) (Y j) P ≤
      Real.sqrt (variance (Y i) P) * Real.sqrt (variance (Y j) P) := by
    intro i hi j hj
    set a := variance (Y i) P; set b := variance (Y j) P; set c := covariance (Y i) (Y j) P
    have ha : 0 ≤ a := variance_nonneg _ _
    rcases le_or_gt c 0 with hc | hc
    · exact hc.trans (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    · have hsq : c ^ 2 ≤ a * b := by
        rcases eq_or_lt_of_le ha with ha0 | hapos
        · by_contra hlt
          have h1 := variance_nonneg (fun ω ↦ ((b + 1) / (2 * c)) * Y i ω - Y j ω) P
          rw [variance_fun_sub ((hY i hi).const_mul _) (hY j hj),
            variance_const_mul, covariance_const_mul_left] at h1
          change 0 ≤ ((b + 1) / (2 * c)) ^ 2 * a - 2 * (((b + 1) / (2 * c)) * c) + b at h1
          rw [← ha0] at h1
          linarith [show ((b + 1) / (2 * c)) ^ 2 * 0 -
            2 * (((b + 1) / (2 * c)) * c) + b = -1 by field_simp [hc.ne']; ring]
        · have h0 := variance_nonneg (fun ω ↦ (c / a) * Y i ω - Y j ω) P
          rw [variance_fun_sub ((hY i hi).const_mul (c / a)) (hY j hj),
            variance_const_mul, covariance_const_mul_left] at h0
          linarith [mul_nonneg ha h0, show a * ((c / a) ^ 2 * a - 2 * ((c / a) * c) + b) =
            a * b - c ^ 2 by field_simp [hapos.ne']; ring]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hc.le, Real.sqrt_mul ha] at hrt
  rw [variance_fun_sum' hY, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ hcov i hi j hj

end PrivateGaussianHelpers

/-! ## Section 1: Constrained Optimization and Exact Penalty Primitives -/

section ConstrainedPrimitives

/-- Feasibility of $x \in X$ under $m$ inequality constraints $c_j(x) \ge 0$. -/
def IsFeasible {X : Type*} {m : ℕ} (c : Fin m → X → ℝ) (x : X) : Prop := ∀ j, 0 ≤ c j x

/-- Unfolding equation for `IsFeasible`. -/
lemma isFeasible_def {X : Type*} {m : ℕ} (c : Fin m → X → ℝ) (x : X) :
    IsFeasible c x = ∀ j, 0 ≤ c j x := rfl

/-- Characterization of `IsFeasible` by componentwise nonnegativity. -/
@[simp, grind =] theorem isFeasible_iff {X : Type*} {m : ℕ} (c : Fin m → X → ℝ) (x : X) :
    IsFeasible c x ↔ ∀ j, 0 ≤ c j x := Iff.rfl

/-- Feasibility indicator $\Delta(v) \in \{0, 1\}$, equal to $1$ if $\forall j, v_j \ge 0$ and $0$
otherwise. -/
noncomputable def feasibilityIndicator {m : ℕ} (cv : Fin m → ℝ) : ℝ :=
  by classical exact if ∀ j, 0 ≤ cv j then 1 else 0

/-- Unfolding equation for `feasibilityIndicator`. -/
lemma feasibilityIndicator_def {m : ℕ} (cv : Fin m → ℝ) :
    feasibilityIndicator cv = (by classical exact if ∀ j, 0 ≤ cv j then 1 else 0) := rfl

/-- `feasibilityIndicator` equals $1$ when all constraint components are nonnegative. -/
@[simp, grind =] theorem feasibilityIndicator_of_forall_nonneg {m : ℕ} {cv : Fin m → ℝ}
    (h : ∀ j, 0 ≤ cv j) : feasibilityIndicator cv = 1 := by
  classical simp [feasibilityIndicator_def, h]

/-- `feasibilityIndicator` equals $0$ when at least one constraint component is negative. -/
@[simp, grind =] theorem feasibilityIndicator_of_not_forall_nonneg {m : ℕ} {cv : Fin m → ℝ}
    (h : ¬∀ j, 0 ≤ cv j) : feasibilityIndicator cv = 0 := by
  classical simp [feasibilityIndicator_def, h]

/-- Nonnegativity of `feasibilityIndicator`. -/
theorem feasibilityIndicator_nonneg {m : ℕ} (cv : Fin m → ℝ) : 0 ≤ feasibilityIndicator cv := by
  classical rw [feasibilityIndicator_def]; split_ifs <;> norm_num

/-- Upper bound `feasibilityIndicator cv ≤ 1`. -/
theorem feasibilityIndicator_le_one {m : ℕ} (cv : Fin m → ℝ) : feasibilityIndicator cv ≤ 1 := by
  classical rw [feasibilityIndicator_def]; split_ifs <;> norm_num

private lemma measurable_feasibilityIndicator {m : ℕ} :
    Measurable (feasibilityIndicator (m := m)) := by
  let S : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Ici (0 : ℝ)
  have heq : (feasibilityIndicator (m := m)) = S.indicator 1 := by
    ext cv; by_cases h : ∀ j, 0 ≤ cv j
    · rw [feasibilityIndicator_of_forall_nonneg h,
        indicator_of_mem (show cv ∈ S from fun j _ ↦ h j), Pi.one_apply]
    · rw [feasibilityIndicator_of_not_forall_nonneg h,
        indicator_of_notMem fun hmem ↦ h fun j ↦ Set.mem_pi.mp hmem j (mem_univ j)]
  exact heq ▸ measurable_one.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)

/-- Hinge violation $u^+ = \max(-u, 0)$ of a scalar constraint value $u \in \mathbb{R}$. -/
def constraintViolation (u : ℝ) : ℝ := max (-u) 0

/-- Unfolding equation for `constraintViolation`. -/
lemma constraintViolation_def (u : ℝ) : constraintViolation u = max (-u) 0 := rfl

/-- Nonnegativity of `constraintViolation`. -/
@[simp] theorem constraintViolation_nonneg (u : ℝ) : 0 ≤ constraintViolation u := le_max_right _ _

/-- `constraintViolation` at $0$ is $0$. -/
@[simp, grind =] theorem constraintViolation_zero : constraintViolation 0 = 0 := by
  simp [constraintViolation_def]

/-- `constraintViolation u = 0` if and only if $u \ge 0$. -/
@[simp, grind =] theorem constraintViolation_eq_zero_iff (u : ℝ) :
    constraintViolation u = 0 ↔ 0 ≤ u := by
  rw [constraintViolation_def, max_eq_right_iff, neg_nonpos]

/-- When $u \ge 0$, `constraintViolation u = 0`. -/
theorem constraintViolation_of_nonneg {u : ℝ} (hu : 0 ≤ u) : constraintViolation u = 0 :=
  (constraintViolation_eq_zero_iff u).mpr hu

/-- When $u \le 0$, `constraintViolation u = -u`. -/
theorem constraintViolation_of_nonpos {u : ℝ} (hu : u ≤ 0) : constraintViolation u = -u := by
  rw [constraintViolation_def, max_eq_left (neg_nonneg.mpr hu)]

/-- Continuity of `constraintViolation`. -/
@[fun_prop] theorem continuous_constraintViolation : Continuous constraintViolation :=
  continuous_id.neg.max continuous_const

/-- Aggregate $\ell_1$ constraint violation $\sum_{j=1}^m \max(-v_j, 0)$. -/
def totalViolation {m : ℕ} (cv : Fin m → ℝ) : ℝ := ∑ j : Fin m, constraintViolation (cv j)

/-- Unfolding equation for `totalViolation`. -/
lemma totalViolation_def {m : ℕ} (cv : Fin m → ℝ) :
    totalViolation cv = ∑ j : Fin m, constraintViolation (cv j) := rfl

/-- Nonnegativity of `totalViolation`. -/
@[simp] theorem totalViolation_nonneg {m : ℕ} (cv : Fin m → ℝ) : 0 ≤ totalViolation cv :=
  Finset.sum_nonneg fun j _ ↦ constraintViolation_nonneg (cv j)

/-- `totalViolation cv = 0` if and only if every constraint component is nonnegative. -/
@[simp, grind =] theorem totalViolation_eq_zero_iff {m : ℕ} (cv : Fin m → ℝ) :
    totalViolation cv = 0 ↔ ∀ j, 0 ≤ cv j := by
  rw [totalViolation_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ constraintViolation_nonneg _]
  simp [constraintViolation_eq_zero_iff]

/-- Strict positivity of `totalViolation` when the constraint vector is infeasible. -/
theorem totalViolation_pos_of_not_forall_nonneg {m : ℕ} {cv : Fin m → ℝ} (h : ¬∀ j, 0 ≤ cv j) :
    0 < totalViolation cv :=
  lt_of_le_of_ne (totalViolation_nonneg cv)
    (Ne.symm ((not_congr (totalViolation_eq_zero_iff cv)).mpr h))

/-- Exact $\ell_1$ penalty merit function $\varphi(x) = f(x) + \alpha \sum_{j=1}^m c_j^+(x)$. -/
def meritFunction {X : Type*} {m : ℕ} (f : X → ℝ) (c : Fin m → X → ℝ) (α : ℝ) (x : X) : ℝ :=
  f x + α * totalViolation (fun j ↦ c j x)

/-- Unfolding equation for `meritFunction`. -/
lemma meritFunction_def {X : Type*} {m : ℕ} (f : X → ℝ) (c : Fin m → X → ℝ) (α : ℝ) (x : X) :
    meritFunction f c α x = f x + α * totalViolation (fun j ↦ c j x) := rfl

/-- On any feasible point $x$, `meritFunction f c α x` coincides with $f(x)$. -/
@[grind =] theorem meritFunction_of_isFeasible {X : Type*} {m : ℕ} (f : X → ℝ)
    (c : Fin m → X → ℝ) (α : ℝ) {x : X} (hx : IsFeasible c x) : meritFunction f c α x = f x := by
  rw [meritFunction_def, (totalViolation_eq_zero_iff _).mpr hx, mul_zero, add_zero]

/-- Observed exact penalty merit $\psi_i = y_i + \alpha \sum_{j=1}^m c_j^+(x_i)$ at sample $i$. -/
def observedMerit {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ) (α : ℝ) (i : Fin t) : ℝ :=
  y i + α * totalViolation (cObs i)

/-- Unfolding equation for `observedMerit`. -/
lemma observedMerit_def {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ) (α : ℝ) (i : Fin t) :
    observedMerit y cObs α i = y i + α * totalViolation (cObs i) := rfl

/-- At a feasible sample $i$, `observedMerit y cObs α i` equals $y_i$. -/
@[simp, grind =] theorem observedMerit_of_feasible {t m : ℕ} (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (α : ℝ) {i : Fin t} (hi : ∀ j, 0 ≤ cObs i j) :
    observedMerit y cObs α i = y i := by
  rw [observedMerit_def, (totalViolation_eq_zero_iff _).mpr hi, mul_zero, add_zero]

end ConstrainedPrimitives

/-! ## Section 2: Expected Improvement and Upper Confidence Bound -/

section EIAndUCB

/-- Unconstrained improvement $I(y^+, f(x)) = \max(y^+ - f(x), 0)$ over incumbent value $y^+$. -/
def improvement (yPlus fx : ℝ) : ℝ := max (yPlus - fx) 0

/-- Unfolding equation for `improvement`. -/
lemma improvement_def (yPlus fx : ℝ) : improvement yPlus fx = max (yPlus - fx) 0 := rfl

/-- Nonnegativity of `improvement`. -/
@[simp] theorem improvement_nonneg (yPlus fx : ℝ) : 0 ≤ improvement yPlus fx := le_max_right _ _

/-- `improvement` vanishes when $y^+ = f(x)$. -/
@[simp, grind =] theorem improvement_self (y : ℝ) : improvement y y = 0 := by simp [improvement_def]

/-- Relation $\max(y^+ - f(x), 0) = (f(x) - y^+)^+$. -/
theorem improvement_eq_constraintViolation_sub (yPlus fx : ℝ) :
    improvement yPlus fx = constraintViolation (fx - yPlus) := by
  rw [improvement_def, constraintViolation_def, neg_sub]

/-- Best observed objective value $y_t^+ = \min_{1 \le i \le t} y_i$ from $t > 0$ observations. -/
noncomputable def bestObserved {t : ℕ} (ht : 0 < t) (y : Fin t → ℝ) : ℝ :=
  (Finset.univ.image y).min' (by
    have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
    exact Finset.univ_nonempty.image y)

/-- Unfolding equation for `bestObserved`. -/
lemma bestObserved_def {t : ℕ} (ht : 0 < t) (y : Fin t → ℝ) :
    bestObserved ht y = (Finset.univ.image y).min' (by
      have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
      exact Finset.univ_nonempty.image y) := rfl

/-- `bestObserved ht y` bounds every observed objective value from below. -/
theorem bestObserved_le {t : ℕ} (ht : 0 < t) (y : Fin t → ℝ) (i : Fin t) :
    bestObserved ht y ≤ y i :=
  Finset.min'_le _ (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i))

/-- `bestObserved ht y` is attained at some observed sample index. -/
theorem exists_eq_bestObserved {t : ℕ} (ht : 0 < t) (y : Fin t → ℝ) :
    ∃ i : Fin t, y i = bestObserved ht y := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image y) _)
  exact ⟨i, hi⟩

/-- Closed-form display identity $z \sigma \Phi(z) + \sigma \phi(z)$ for
`ProbabilityTheory.expectedImprovement` when $\sigma > 0$. -/
theorem expectedImprovement_eq_paper_form (yPlus μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    expectedImprovement yPlus μ σ =
      standardizedImprovement yPlus μ σ * σ *
          cdf (gaussianReal 0 1) (standardizedImprovement yPlus μ σ) +
        σ * gaussianPDFReal 0 1 (standardizedImprovement yPlus μ σ) := by
  rw [expectedImprovement_of_pos hσ, standardizedImprovement_def, div_mul_cancel₀ _ hσ.ne']

/-- Integrability of `ω ↦ improvement yPlus (F ω)` for $F \sim \mathcal{N}(\mu, \sigma^2)$. -/
theorem integrable_improvement_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (yPlus μ σ : ℝ)
    (hF : HasLaw F (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    Integrable (fun ω ↦ improvement yPlus (F ω)) P :=
  hF.integrable_fun_comp ((memLp_two_hinge_gaussianReal yPlus μ σ).integrable one_le_two)

/-- Measure-theoretic expectation identity for `ProbabilityTheory.expectedImprovement` when
$\sigma \ge 0$. -/
theorem integral_improvement_of_hasLaw_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (yPlus μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hF : HasLaw F (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    ∫ ω, improvement yPlus (F ω) ∂P = expectedImprovement yPlus μ σ := by
  have hmeas : AEStronglyMeasurable (improvement yPlus)
      (gaussianReal μ (Real.toNNReal (σ ^ 2))) :=
    ((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable
  have h1 : (∫ ω, improvement yPlus (F ω) ∂P) =
      ∫ x, improvement yPlus x ∂gaussianReal μ (Real.toNNReal (σ ^ 2)) := hF.integral_comp hmeas
  have h2 : (∫ z, improvement yPlus (μ + σ * z) ∂gaussianReal 0 1) =
      ∫ x, improvement yPlus x ∂gaussianReal μ (Real.toNNReal (σ ^ 2)) :=
    (hasLaw_affine_gaussianReal_zero_one μ σ).integral_comp hmeas
  rw [h1, ← h2, integral_gaussianReal_eq_integral_smul one_ne_zero,
    expectedImprovement_eq_integral_of_nonneg yPlus μ hσ]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [improvement_def, smul_eq_mul, mul_comm])

/-- Measure-theoretic expectation identity for `ProbabilityTheory.expectedImprovement` when
$\sigma > 0$. -/
theorem integral_improvement_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (yPlus μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hF : HasLaw F (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    ∫ ω, improvement yPlus (F ω) ∂P = expectedImprovement yPlus μ σ :=
  integral_improvement_of_hasLaw_nonneg yPlus μ hσ.le hF

/-- Joint continuity of `(μ, σ) ↦ expectedImprovement yPlus μ (max σ 0)` across $\sigma = 0$. -/
theorem continuous_expectedImprovement_max_zero (yPlus : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ expectedImprovement yPlus p.1 (max p.2 0) := by
  have hInt : ∀ p : ℝ × ℝ, expectedImprovement yPlus p.1 (max p.2 0) =
      ∫ z : ℝ, max (yPlus - (p.1 + max p.2 0 * z)) 0 * gaussianPDFReal 0 1 z :=
    fun p ↦ expectedImprovement_eq_integral_of_nonneg yPlus p.1 (le_max_right p.2 0)
  simp_rw [hInt]; rw [continuous_iff_continuousAt]; intro p₀
  let R : ℝ := |yPlus| + (|p₀.1| + 1) + (|max p₀.2 0| + 1)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun z : ℝ ↦ R * (1 + |z|) * gaussianPDFReal 0 1 z) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p ↦
      ((continuous_const.sub (continuous_const.add
        (continuous_const.mul continuous_id))).max continuous_const).measurable.mul
        (measurable_gaussianPDFReal 0 1) |>.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine ae_of_all _ fun z ↦ ?_
    have hball := Metric.mem_ball.mp hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hball
    have hp1 : |p.1 - p₀.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hball
    have hp2 : |p.2 - p₀.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hball
    have hm1 : |p.1| ≤ |p₀.1| + 1 := by linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
    have hm2 : |max p.2 0| ≤ |max p₀.2 0| + 1 := by
      have hlip : |max p.2 0 - max p₀.2 0| ≤ |p.2 - p₀.2| := by
        rw [abs_le]
        constructor <;> cases le_total p.2 0 <;> cases le_total p₀.2 0 <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_abs_self (p.2 - p₀.2), neg_le_abs (p.2 - p₀.2)]
      linarith [abs_sub_abs_le_abs_sub (max p.2 0) (max p₀.2 0)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
      abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero)]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 z)
    have hval : max (yPlus - (p.1 + max p.2 0 * z)) 0 ≤
        |yPlus| + |p.1| + |max p.2 0| * |z| := by
      rcases le_total (yPlus - (p.1 + max p.2 0 * z)) 0 with hle | hge
      · rw [max_eq_right hle]; positivity
      · rw [max_eq_left hge]
        have hmul_le : -(max p.2 0 * z) ≤ |max p.2 0| * |z| := by
          rw [← abs_mul]; exact neg_le_abs _
        linarith [le_abs_self yPlus, neg_le_abs p.1]
    exact hval.trans (by
      dsimp only [R]
      nlinarith [abs_nonneg z, abs_nonneg yPlus, abs_nonneg p₀.1, abs_nonneg (max p₀.2 0)])
  · have habs : Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 1 z) := by
      have hdom : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z + z ^ 2 * gaussianPDFReal 0 1 z) :=
        (integrable_gaussianPDFReal 0 1).add (integrable_pow_mul_gaussianPDFReal_zero_one 2)
      refine hdom.mono'
        (continuous_abs.measurable.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero)]
      have hz : |z| ≤ 1 + z ^ 2 := by
        linarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z]
      linarith [mul_le_mul_of_nonneg_right hz (gaussianPDFReal_nonneg 0 1 z)]
    have hfun : (fun z : ℝ ↦ R * (1 + |z|) * gaussianPDFReal 0 1 z) =
        fun z ↦ R * gaussianPDFReal 0 1 z + R * (|z| * gaussianPDFReal 0 1 z) := by ext z; ring
    rw [hfun]
    exact ((integrable_gaussianPDFReal 0 1).const_mul R).add (habs.const_mul R)
  · exact ae_of_all _ fun z ↦ Continuous.continuousAt (by fun_prop)

/-- Upper Confidence Bound acquisition function $\mathrm{UCB}(\mu, \sigma, \beta) =
\mu + \sqrt{\beta}\,\sigma$. -/
noncomputable def ucb (μ σ β : ℝ) : ℝ := μ + Real.sqrt β * σ

/-- Unfolding equation for `ucb`. -/
lemma ucb_def (μ σ β : ℝ) : ucb μ σ β = μ + Real.sqrt β * σ := rfl

/-- At $\sigma = 0$, `ucb μ 0 β` reduces to $\mu$. -/
@[simp, grind =]
theorem ucb_zero_stdDev (μ β : ℝ) : ucb μ 0 β = μ := by simp [ucb_def]

/-- At $\beta = 0$, `ucb μ σ 0` reduces to $\mu$. -/
@[simp, grind =] theorem ucb_zero_beta (μ σ : ℝ) : ucb μ σ 0 = μ := by simp [ucb_def]

/-- Existence of a maximizer $x_{\mathrm{next}} \in C$ of Expected Improvement on any nonempty
compact domain $C$ when $\mu$ and $\sigma \ge 0$ are continuous on $C$. -/
theorem exists_isMaxOn_expectedImprovement {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (yPlus : ℝ) {μ σ : X → ℝ}
    (hμ : ContinuousOn μ C) (hσ : ContinuousOn σ C) (hσ_nn : ∀ x ∈ C, 0 ≤ σ x) :
    ∃ xNext ∈ C, IsMaxOn (fun x ↦ expectedImprovement yPlus (μ x) (σ x)) C xNext := by
  have hcont : ContinuousOn (fun x ↦ expectedImprovement yPlus (μ x) (max (σ x) 0)) C :=
    (continuous_expectedImprovement_max_zero yPlus).comp_continuousOn (hμ.prodMk hσ)
  have heq : EqOn (fun x ↦ expectedImprovement yPlus (μ x) (max (σ x) 0))
      (fun x ↦ expectedImprovement yPlus (μ x) (σ x)) C :=
    fun x hx ↦ by dsimp only; rw [max_eq_left (hσ_nn x hx)]
  exact hC_comp.exists_isMaxOn hC_ne (hcont.congr heq.symm)

/-- Existence of a maximizer $x_{\mathrm{next}} \in C$ of Upper Confidence Bound on any nonempty
compact domain $C$ when $\mu$ and $\sigma$ are continuous on $C$. -/
theorem exists_isMaxOn_ucb {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (β : ℝ) {μ σ : X → ℝ}
    (hμ : ContinuousOn μ C) (hσ : ContinuousOn σ C) :
    ∃ xNext ∈ C, IsMaxOn (fun x ↦ ucb (μ x) (σ x) β) C xNext :=
  hC_comp.exists_isMaxOn hC_ne (by simp only [ucb_def]; exact hμ.add (continuousOn_const.mul hσ))

end EIAndUCB

/-! ## Section 3: Probability of Feasibility and Expected Constrained Improvement -/

section PoFAndECI

/-- Constrained improvement $I^C(y^+, f(x), c(x)) = \Delta(c(x)) \max(y^+ - f(x), 0)$. -/
noncomputable def constrainedImprovement {m : ℕ} (yPlus fx : ℝ) (cv : Fin m → ℝ) : ℝ :=
  feasibilityIndicator cv * improvement yPlus fx

/-- Unfolding equation for `constrainedImprovement`. -/
lemma constrainedImprovement_def {m : ℕ} (yPlus fx : ℝ) (cv : Fin m → ℝ) :
    constrainedImprovement yPlus fx cv = feasibilityIndicator cv * improvement yPlus fx := rfl

/-- When all constraints are satisfied, `constrainedImprovement` equals `improvement`. -/
@[simp, grind =] theorem constrainedImprovement_of_forall_nonneg {m : ℕ} (yPlus fx : ℝ)
    {cv : Fin m → ℝ} (h : ∀ j, 0 ≤ cv j) :
    constrainedImprovement yPlus fx cv = improvement yPlus fx := by
  simp [constrainedImprovement_def, h]

/-- When any constraint is violated, `constrainedImprovement` vanishes. -/
@[simp, grind =] theorem constrainedImprovement_of_not_forall_nonneg {m : ℕ} (yPlus fx : ℝ)
    {cv : Fin m → ℝ} (h : ¬∀ j, 0 ≤ cv j) : constrainedImprovement yPlus fx cv = 0 := by
  simp [constrainedImprovement_def, h]

/-- Subset of sample indices $i \in \{0, \dots, t - 1\}$ with nonnegative observed constraints. -/
noncomputable def feasibleSampleIndices {t m : ℕ} (cObs : Fin t → Fin m → ℝ) : Finset (Fin t) :=
  by classical exact Finset.univ.filter fun i ↦ ∀ j, 0 ≤ cObs i j

/-- Unfolding equation for `feasibleSampleIndices`. -/
lemma feasibleSampleIndices_def {t m : ℕ} (cObs : Fin t → Fin m → ℝ) : feasibleSampleIndices cObs =
    (by classical exact Finset.univ.filter fun i ↦ ∀ j, 0 ≤ cObs i j) := rfl

/-- Membership characterization for `feasibleSampleIndices`. -/
@[simp, grind =] theorem mem_feasibleSampleIndices_iff {t m : ℕ} (cObs : Fin t → Fin m → ℝ)
    (i : Fin t) : i ∈ feasibleSampleIndices cObs ↔ ∀ j, 0 ≤ cObs i j := by
  classical simp [feasibleSampleIndices_def]

/-- Best feasible observed objective value $y_t^+ = \min \{y_i \mid \forall j, c_{i,j} \ge 0\}$. -/
noncomputable def bestFeasibleObserved {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) : ℝ :=
  ((feasibleSampleIndices cObs).image y).min' (hfeas.image y)

/-- Unfolding equation for `bestFeasibleObserved`. -/
lemma bestFeasibleObserved_def {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) :
    bestFeasibleObserved y cObs hfeas =
      ((feasibleSampleIndices cObs).image y).min' (hfeas.image y) := rfl

/-- `bestFeasibleObserved` is at most $y_i$ for every feasible sample index $i$. -/
theorem bestFeasibleObserved_le {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) {i : Fin t} (hi : ∀ j, 0 ≤ cObs i j) :
    bestFeasibleObserved y cObs hfeas ≤ y i :=
  Finset.min'_le _ (y i) (Finset.mem_image_of_mem y ((mem_feasibleSampleIndices_iff cObs i).mpr hi))

/-- `bestFeasibleObserved` is attained at a feasible sample index. -/
theorem exists_eq_bestFeasibleObserved {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) :
    ∃ i : Fin t, (∀ j, 0 ≤ cObs i j) ∧ y i = bestFeasibleObserved y cObs hfeas := by
  obtain ⟨i, hi, hyi⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((feasibleSampleIndices cObs).image y) (hfeas.image y))
  exact ⟨i, (mem_feasibleSampleIndices_iff cObs i).mp hi, hyi⟩

/-- Closed-form Probability of Feasibility $\mathrm{PF}(\mu_c, \sigma_c) =
\prod_{j=1}^m \Phi(\mu_{c_j} / \sigma_{c_j})$. -/
noncomputable def probOfFeasibility {m : ℕ} (μc σc : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, cdf (gaussianReal 0 1) (μc j / σc j)

/-- Unfolding equation for `probOfFeasibility`. -/
lemma probOfFeasibility_def {m : ℕ} (μc σc : Fin m → ℝ) :
    probOfFeasibility μc σc = ∏ j : Fin m, cdf (gaussianReal 0 1) (μc j / σc j) := rfl

/-- With zero constraints ($m = 0$), `probOfFeasibility` is identically $1$. -/
@[simp, grind =] theorem probOfFeasibility_zero (μc σc : Fin 0 → ℝ) :
    probOfFeasibility μc σc = 1 := by simp [probOfFeasibility_def]

/-- Strict positivity $0 < \mathrm{PF}(\mu_c, \sigma_c)$. -/
theorem probOfFeasibility_pos {m : ℕ} (μc σc : Fin m → ℝ) : 0 < probOfFeasibility μc σc :=
  Finset.prod_pos fun j _ ↦ cdf_gaussianReal_pos 0 one_ne_zero (μc j / σc j)

/-- Upper bound $\mathrm{PF}(\mu_c, \sigma_c) \le 1$. -/
theorem probOfFeasibility_le_one {m : ℕ} (μc σc : Fin m → ℝ) : probOfFeasibility μc σc ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ (cdf_gaussianReal_pos 0 one_ne_zero (μc j / σc j)).le)
    fun j _ ↦ (cdf_gaussianReal_lt_one 0 one_ne_zero (μc j / σc j)).le

/-- Expected Constrained Improvement acquisition function
$\mathrm{ECI} = \mathrm{PF}(\mu_c, \sigma_c) \, \mathrm{EI}(y^+, \mu_f, \sigma_f)$. -/
noncomputable def eci {m : ℕ} (yPlus μf σf : ℝ) (μc σc : Fin m → ℝ) : ℝ :=
  probOfFeasibility μc σc * expectedImprovement yPlus μf σf

/-- Unfolding equation for `eci`. -/
lemma eci_def {m : ℕ} (yPlus μf σf : ℝ) (μc σc : Fin m → ℝ) :
    eci yPlus μf σf μc σc = probOfFeasibility μc σc * expectedImprovement yPlus μf σf := rfl

/-- Nonnegativity of `eci`. -/
theorem eci_nonneg {m : ℕ} (yPlus μf σf : ℝ) (μc σc : Fin m → ℝ) : 0 ≤ eci yPlus μf σf μc σc :=
  mul_nonneg (probOfFeasibility_pos μc σc).le (expectedImprovement_nonneg yPlus μf σf)

/-- Single-constraint Gaussian probability of feasibility: if
$C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ with $\sigma_{c_j} > 0$, then
$P(C_j \ge 0) = \Phi(\mu_{c_j} / \sigma_{c_j})$. -/
theorem measureReal_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Cj : Ω → ℝ} (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    P.real {ω | 0 ≤ Cj ω} = cdf (gaussianReal 0 1) (μcj / σcj) := by
  have hv : Real.toNNReal (σcj ^ 2) ≠ 0 := var_toNNReal_ne_zero hσ
  have hneg : HasLaw (fun ω ↦ -Cj ω) (gaussianReal (-μcj) (Real.toNNReal (σcj ^ 2))) P :=
    gaussianReal_neg hCj
  have hset : {ω | 0 ≤ Cj ω} = {ω | -Cj ω ≤ 0} := by ext ω; simp
  rw [hset, hneg.measureReal_eq (p := fun x : ℝ ↦ x ≤ 0) measurableSet_Iic]
  change (gaussianReal (-μcj) (Real.toNNReal (σcj ^ 2))).real (Iic 0) = _
  rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one (-μcj) hv 0, sub_neg_eq_add, zero_add,
    sqrt_coe_toNNReal_sq hσ]

/-- Product factorization of joint feasibility probability under mutual independence
`ProbabilityTheory.iIndepFun C P`. -/
theorem measureReal_forall_nonneg_eq_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {C : Fin m → Ω → ℝ} (hIndep : iIndepFun C P) :
    P.real {ω | ∀ j, 0 ≤ C j ω} = ∏ j : Fin m, P.real {ω | 0 ≤ C j ω} := by
  have hset : {ω | ∀ j, 0 ≤ C j ω} = ⋂ j : Fin m, {ω | 0 ≤ C j ω} := by ext ω; simp
  have hmeas : ∀ j : Fin m,
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (C j)] {ω | 0 ≤ C j ω} :=
    fun j ↦ ⟨Ici 0, measurableSet_Ici, rfl⟩
  rw [hset, measureReal_def, hIndep.meas_iInter hmeas, ENNReal.toReal_prod]; rfl

/-- Multi-constraint Gaussian probability of feasibility: under mutually independent Gaussian
constraints $C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ with $\sigma_{c_j} > 0$,
$P(\forall j, C_j \ge 0) = \mathrm{PF}(\mu_c, \sigma_c)$. -/
theorem measureReal_forall_nonneg_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {C : Fin m → Ω → ℝ} {μc σc : Fin m → ℝ}
    (hIndep : iIndepFun C P)
    (hLaw : ∀ j, HasLaw (C j) (gaussianReal (μc j) (Real.toNNReal (σc j ^ 2))) P)
    (hσ : ∀ j, 0 < σc j) : P.real {ω | ∀ j, 0 ≤ C j ω} = probOfFeasibility μc σc := by
  rw [measureReal_forall_nonneg_eq_prod_of_iIndepFun hIndep, probOfFeasibility_def]
  exact Finset.prod_congr rfl fun j _ ↦ measureReal_nonneg_of_hasLaw (μc j) (hσ j) (hLaw j)

/-- Conditional-independence expectation theorem for Expected Constrained Improvement: if
$F \sim \mathcal{N}(\mu_f, \sigma_f^2)$ ($\sigma_f > 0$), $C_j \sim \mathcal{N}(\mu_{c_j},
\sigma_{c_j}^2)$ ($\sigma_{c_j} > 0$) are mutually independent, and $F$ is independent of $C$,
then $\mathbb{E}[I^C(y^+, F, C)] = \mathrm{ECI}(y^+, \mu_f, \sigma_f, \mu_c, \sigma_c)$. -/
theorem integral_constrainedImprovement_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {F : Ω → ℝ} {C : Fin m → Ω → ℝ}
    (yPlus μf : ℝ) {σf : ℝ} (hσf : 0 < σf) {μc σc : Fin m → ℝ}
    (hF : HasLaw F (gaussianReal μf (Real.toNNReal (σf ^ 2))) P) (hC_indep : iIndepFun C P)
    (hC_law : ∀ j, HasLaw (C j) (gaussianReal (μc j) (Real.toNNReal (σc j ^ 2))) P)
    (hσc : ∀ j, 0 < σc j) (hFC : IndepFun F (fun ω j ↦ C j ω) P) :
    ∫ ω, constrainedImprovement yPlus (F ω) (fun j ↦ C j ω) ∂P = eci yPlus μf σf μc σc := by
  have hC_meas : AEMeasurable (fun ω j ↦ C j ω) P :=
    AEMeasurable.of_eval fun j ↦ (hC_law j).aemeasurable
  have hψ_meas : AEStronglyMeasurable (improvement yPlus) (P.map F) := by
    rw [hF.map_eq]
    exact ((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable
  have hprod := hFC.symm.integral_fun_comp_mul_comp hC_meas hF.aemeasurable
    measurable_feasibilityIndicator.aestronglyMeasurable hψ_meas
  have hfeas_int : ∫ ω, feasibilityIndicator (fun j ↦ C j ω) ∂P =
      P.real {ω | ∀ j, 0 ≤ C j ω} := by
    have h1 : (fun ω ↦ feasibilityIndicator (fun j ↦ C j ω)) =
        {ω | ∀ j, 0 ≤ C j ω}.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω; by_cases h : ∀ j, 0 ≤ C j ω <;> simp [h]
    have hA_null : NullMeasurableSet {ω | ∀ j, 0 ≤ C j ω} P := by
      have hset : {ω | ∀ j, 0 ≤ C j ω} = ⋂ j : Fin m, C j ⁻¹' Ici 0 := by ext ω; simp
      exact hset ▸ NullMeasurableSet.iInter fun j ↦
        (hC_law j).aemeasurable.nullMeasurable measurableSet_Ici
    rw [h1, integral_indicator₀ hA_null, setIntegral_const, smul_eq_mul, mul_one]
  simp only [constrainedImprovement_def]
  rw [hprod, hfeas_int, measureReal_forall_nonneg_of_iIndepFun hC_indep hC_law hσc,
    integral_improvement_of_hasLaw yPlus μf hσf hF, eci_def]

end PoFAndECI

/-! ## Section 4: Expected Merit Improvement and Penalty Update Rule -/

section EMIAndPenaltyUpdate

/-- Merit improvement $I^M(y_{\mathrm{ref}}, c_{\mathrm{ref}}, \alpha, f(x), c(x)) =
\max(y_{\mathrm{ref}} - f(x), 0) + \alpha \sum_{j=1}^m (c_{\mathrm{ref},j} - c_j^+(x))$. -/
def meritImprovement {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (α fx : ℝ) (cv : Fin m → ℝ) : ℝ :=
  improvement yRef fx + α * ∑ j : Fin m, (cRef j - constraintViolation (cv j))

/-- Unfolding equation for `meritImprovement`. -/
lemma meritImprovement_def {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (α fx : ℝ) (cv : Fin m → ℝ) :
    meritImprovement yRef cRef α fx cv =
      improvement yRef fx + α * ∑ j : Fin m, (cRef j - constraintViolation (cv j)) := rfl

/-- Standardized constraint violation ratio $z^{c_j} = -\mu_{c_j} / \sigma_{c_j}$. -/
noncomputable def emiConstraintZ (μcj σcj : ℝ) : ℝ := -μcj / σcj

/-- Unfolding equation for `emiConstraintZ`. -/
lemma emiConstraintZ_def (μcj σcj : ℝ) : emiConstraintZ μcj σcj = -μcj / σcj := rfl

/-- `emiConstraintZ` coincides with `ProbabilityTheory.standardizedImprovement 0 μcj σcj`. -/
@[simp, grind =] theorem emiConstraintZ_eq_standardizedImprovement (μcj σcj : ℝ) :
    emiConstraintZ μcj σcj = standardizedImprovement 0 μcj σcj := by
  simp [emiConstraintZ_def, standardizedImprovement_def]

/-- Closed-form Expected Merit Improvement acquisition function:
$\mathrm{EMI} = \mathrm{EI}(y_{\mathrm{ref}}, \mu_f, \sigma_f) + \alpha \sum_j c_{\mathrm{ref},j}
+ \alpha \sum_j (\mu_{c_j} \Phi(z^{c_j}) - \sigma_{c_j} \phi(z^{c_j}))$. -/
noncomputable def emi {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ)
    (μc σc : Fin m → ℝ) : ℝ :=
  expectedImprovement yRef μf σf + α * (∑ j : Fin m, cRef j) +
    α * ∑ j : Fin m,
      (μc j * cdf (gaussianReal 0 1) (emiConstraintZ (μc j) (σc j)) -
        σc j * gaussianPDFReal 0 1 (emiConstraintZ (μc j) (σc j)))

/-- Unfolding equation for `emi`. -/
lemma emi_def {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ) (μc σc : Fin m → ℝ) :
    emi yRef cRef α μf σf μc σc =
      expectedImprovement yRef μf σf + α * (∑ j : Fin m, cRef j) +
        α * ∑ j : Fin m,
          (μc j * cdf (gaussianReal 0 1) (emiConstraintZ (μc j) (σc j)) -
            σc j * gaussianPDFReal 0 1 (emiConstraintZ (μc j) (σc j))) := rfl

/-- At zero penalty $\alpha = 0$, `emi` reduces to `expectedImprovement`. -/
@[simp, grind =] theorem emi_zero_penalty {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (μf σf : ℝ)
    (μc σc : Fin m → ℝ) : emi yRef cRef 0 μf σf μc σc = expectedImprovement yRef μf σf := by
  simp [emi_def]

/-- Exact closed-form expansion of `emi` when $\sigma_f > 0$. -/
theorem emi_eq_paper_form {m : ℕ} (yRef : ℝ) (cRef : Fin m → ℝ) (α μf : ℝ) {σf : ℝ}
    (hσf : 0 < σf) (μc σc : Fin m → ℝ) :
    emi yRef cRef α μf σf μc σc =
      standardizedImprovement yRef μf σf * σf *
          cdf (gaussianReal 0 1) (standardizedImprovement yRef μf σf) +
        σf * gaussianPDFReal 0 1 (standardizedImprovement yRef μf σf) +
        α * (∑ j : Fin m, cRef j) +
        α * ∑ j : Fin m,
          (μc j * cdf (gaussianReal 0 1) (emiConstraintZ (μc j) (σc j)) -
            σc j * gaussianPDFReal 0 1 (emiConstraintZ (μc j) (σc j))) := by
  rw [emi_def, expectedImprovement_eq_paper_form yRef μf hσf]

/-- Integrability of `ω ↦ constraintViolation (Cj ω)` for $C_j \sim \mathcal{N}(\mu, \sigma^2)$. -/
theorem integrable_constraintViolation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Cj : Ω → ℝ} (μcj σcj : ℝ)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    Integrable (fun ω ↦ constraintViolation (Cj ω)) P := by
  have heq : (fun ω ↦ constraintViolation (Cj ω)) = fun ω ↦ improvement 0 (Cj ω) := by
    ext ω; simp [constraintViolation_def, improvement_def]
  rw [heq]
  exact integrable_improvement_of_hasLaw 0 μcj σcj hCj

/-- Measure-theoretic expectation identity for Expected Merit Improvement: if
$F \sim \mathcal{N}(\mu_f, \sigma_f^2)$ ($\sigma_f > 0$) and each
$C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ ($\sigma_{c_j} > 0$) on $(\Omega, P)$, then
without any independence assumption between $F$ and $C$ or among the $C_j$,
$\mathbb{E}[I^M(y_{\mathrm{ref}}, c_{\mathrm{ref}}, \alpha, F, C)] = \mathrm{EMI}$. -/
theorem integral_meritImprovement_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {F : Ω → ℝ} {C : Fin m → Ω → ℝ}
    (yRef : ℝ) (cRef : Fin m → ℝ) (α μf : ℝ) {σf : ℝ} (hσf : 0 < σf)
    {μc σc : Fin m → ℝ}
    (hF : HasLaw F (gaussianReal μf (Real.toNNReal (σf ^ 2))) P)
    (hC : ∀ j, HasLaw (C j) (gaussianReal (μc j) (Real.toNNReal (σc j ^ 2))) P)
    (hσc : ∀ j, 0 < σc j) :
    ∫ ω, meritImprovement yRef cRef α (F ω) (fun j ↦ C j ω) ∂P =
      emi yRef cRef α μf σf μc σc := by
  have : IsProbabilityMeasure P := hF.isProbabilityMeasure
  have hintF : Integrable (fun ω ↦ improvement yRef (F ω)) P :=
    integrable_improvement_of_hasLaw yRef μf σf hF
  have hintC : ∀ j : Fin m, Integrable (fun ω ↦ cRef j - constraintViolation (C j ω)) P :=
    fun j ↦ (integrable_const (cRef j)).sub
      (integrable_constraintViolation_of_hasLaw (μc j) (σc j) (hC j))
  simp only [meritImprovement_def]
  rw [integral_add hintF ((integrable_finsetSum Finset.univ fun j _ ↦ hintC j).const_mul α),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hintC j,
    integral_improvement_of_hasLaw yRef μf hσf hF]
  have hterm : ∀ j : Fin m,
      ∫ ω, (cRef j - constraintViolation (C j ω)) ∂P =
        cRef j + (μc j * cdf (gaussianReal 0 1) (emiConstraintZ (μc j) (σc j)) -
          σc j * gaussianPDFReal 0 1 (emiConstraintZ (μc j) (σc j))) := by
    intro j
    rw [integral_sub (integrable_const (cRef j))
      (integrable_constraintViolation_of_hasLaw (μc j) (σc j) (hC j)), integral_const,
      probReal_univ, one_smul]
    have heq : (fun ω ↦ constraintViolation (C j ω)) = fun ω ↦ improvement 0 (C j ω) := by
      ext ω; simp [constraintViolation_def, improvement_def]
    rw [heq, integral_improvement_of_hasLaw 0 (μc j) (hσc j) (hC j),
      expectedImprovement_of_pos (hσc j), ← emiConstraintZ_eq_standardizedImprovement]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, emi_def, add_assoc]

/-- Functional penalty update rule: keeps $\alpha$ unchanged if the reference sample is feasible,
and multiplies $\alpha$ by $c_\alpha$ otherwise. -/
noncomputable def penaltyUpdate {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) : ℝ :=
  by classical exact if ∀ j, 0 ≤ cRef j then α else cAlpha * α

/-- Unfolding equation for `penaltyUpdate`. -/
lemma penaltyUpdate_def {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) :
    penaltyUpdate cRef cAlpha α =
      (by classical exact if ∀ j, 0 ≤ cRef j then α else cAlpha * α) := rfl

/-- `penaltyUpdate` leaves $\alpha$ unchanged when all reference constraints are nonnegative. -/
@[simp, grind =] theorem penaltyUpdate_of_forall_nonneg {m : ℕ} {cRef : Fin m → ℝ}
    (h : ∀ j, 0 ≤ cRef j) (cAlpha α : ℝ) : penaltyUpdate cRef cAlpha α = α := by
  classical simp [penaltyUpdate_def, h]

/-- `penaltyUpdate` scales $\alpha$ by $c_\alpha$ when at least one constraint is negative. -/
@[simp, grind =] theorem penaltyUpdate_of_not_forall_nonneg {m : ℕ} {cRef : Fin m → ℝ}
    (h : ¬∀ j, 0 ≤ cRef j) (cAlpha α : ℝ) : penaltyUpdate cRef cAlpha α = cAlpha * α := by
  classical simp [penaltyUpdate_def, h]

/-- Sequential tail-recursive scan over constraints $k, \dots, m - 1$: sets $c_\alpha \alpha$ and
breaks on the first index with $c_k < 0$, and updates the accumulator to $\alpha$ when
$c_k \ge 0$. -/
noncomputable def penaltyUpdateScan {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) : ℕ → ℝ → ℝ
  | k, acc => by
      classical
      exact if hk : k < m then
        if cRef ⟨k, hk⟩ < 0 then cAlpha * α else penaltyUpdateScan cRef cAlpha α (k + 1) α
      else acc
termination_by k _ => m - k

/-- Imperative sequential loop formulation of the penalty update rule: scans $j = 0, \dots, m - 1$,
setting the working penalty to $\alpha$ when $c_j \ge 0$ and setting $c_\alpha \alpha$ with an
immediate `break` when $c_j < 0$. -/
noncomputable def penaltyUpdateLoop {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) : ℝ :=
  penaltyUpdateScan cRef cAlpha α 0 α

/-- Unfolding equation for `penaltyUpdateLoop`. -/
lemma penaltyUpdateLoop_def {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) :
    penaltyUpdateLoop cRef cAlpha α = penaltyUpdateScan cRef cAlpha α 0 α := rfl

private lemma penaltyUpdateScan_eq {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) :
    ∀ (r k : ℕ) (acc : ℝ), k + r = m → acc = α → (∀ i : Fin m, i.1 < k → 0 ≤ cRef i) →
      penaltyUpdateScan cRef cAlpha α k acc = penaltyUpdate cRef cAlpha α := by
  classical
  intro r; induction r with
  | zero =>
    intro k acc hkr hacc hpref
    rw [penaltyUpdateScan, dite_eq_right (by omega : ¬k < m), hacc]
    exact (penaltyUpdate_of_forall_nonneg (fun i ↦ hpref i (by omega)) cAlpha α).symm
  | succ r ih =>
    intro k acc hkr _ hpref
    have hk : k < m := by omega
    rw [penaltyUpdateScan, dite_eq_left hk]; split_ifs with hneg
    · exact (penaltyUpdate_of_not_forall_nonneg
        (fun hall ↦ not_le_of_gt hneg (hall ⟨k, hk⟩)) cAlpha α).symm
    · refine ih (k + 1) α (by omega) rfl fun i hi ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hpref i hlt
      · exact (Fin.ext heq : i = ⟨k, hk⟩) ▸ not_lt.mp hneg

/-- Exact equivalence between the sequential `for`/`break` loop `penaltyUpdateLoop` and the
functional `penaltyUpdate` for all $m \ge 0$ (and in particular for $0 < m$). -/
theorem penaltyUpdateLoop_eq_penaltyUpdate {m : ℕ} (cRef : Fin m → ℝ) (cAlpha α : ℝ) :
    penaltyUpdateLoop cRef cAlpha α = penaltyUpdate cRef cAlpha α :=
  penaltyUpdateScan_eq cRef cAlpha α m 0 α (Nat.zero_add m) rfl
    fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim

/-- Explicit nonnegative penalty threshold $\alpha^\star \ge 0$ above which every minimizer of
`observedMerit` over a dataset with at least one feasible observation is guaranteed feasible. -/
noncomputable def penaltyThreshold {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin t ↦
    (bestFeasibleObserved y cObs hfeas - y i) / totalViolation (cObs i)

/-- Unfolding equation for `penaltyThreshold`. -/
lemma penaltyThreshold_def {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) :
    penaltyThreshold y cObs hfeas = Finset.univ.fold max 0 fun i : Fin t ↦
      (bestFeasibleObserved y cObs hfeas - y i) / totalViolation (cObs i) := rfl

/-- Nonnegativity of `penaltyThreshold`. -/
theorem penaltyThreshold_nonneg {t m : ℕ} (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (hfeas : (feasibleSampleIndices cObs).Nonempty) : 0 ≤ penaltyThreshold y cObs hfeas := by
  rw [penaltyThreshold_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Exact penalty feasibility theorem for observed merit: whenever at least one feasible sample
exists and $\alpha > \mathrm{penaltyThreshold}$, every minimizer $i_{\min}$ of `observedMerit` is
feasible. -/
theorem isFeasible_of_observedMerit_min_gt_threshold {t m : ℕ} (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (hfeas : (feasibleSampleIndices cObs).Nonempty)
    {α : ℝ} (hα : penaltyThreshold y cObs hfeas < α) {iMin : Fin t}
    (hmin : ∀ i, observedMerit y cObs α iMin ≤ observedMerit y cObs α i) :
    ∀ j, 0 ≤ cObs iMin j := by
  by_contra hinfeas
  obtain ⟨iFeas, hiFeas, hyFeas⟩ := exists_eq_bestFeasibleObserved y cObs hfeas
  have hterm_le : (bestFeasibleObserved y cObs hfeas - y iMin) / totalViolation (cObs iMin) ≤
      penaltyThreshold y cObs hfeas := by
    rw [penaltyThreshold_def, Finset.le_fold_max]; exact Or.inr ⟨iMin, Finset.mem_univ iMin, le_rfl⟩
  have hmul : bestFeasibleObserved y cObs hfeas - y iMin < α * totalViolation (cObs iMin) :=
    (div_lt_iff₀ (totalViolation_pos_of_not_forall_nonneg hinfeas)).mp (hterm_le.trans_lt hα)
  have hcmp := hmin iFeas
  rw [observedMerit_def, observedMerit_of_feasible y cObs α hiFeas, hyFeas] at hcmp; linarith

/-- Existence of an explicit threshold $\alpha^\star \ge 0$ above which every minimizer of
`observedMerit` is feasible. -/
theorem exists_threshold_observedMerit_min_feasible {t m : ℕ} (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (hfeas : (feasibleSampleIndices cObs).Nonempty) :
    ∃ αStar ≥ 0, ∀ α > αStar, ∀ iMin : Fin t,
      (∀ i, observedMerit y cObs α iMin ≤ observedMerit y cObs α i) → ∀ j, 0 ≤ cObs iMin j :=
  ⟨penaltyThreshold y cObs hfeas, penaltyThreshold_nonneg y cObs hfeas,
    fun _ hα _ hmin ↦ isFeasible_of_observedMerit_min_gt_threshold y cObs hfeas hα hmin⟩

/-- Finite-step stabilization of multiplicative penalty updates under any `argmin` selection rule
for `observedMerit`: starting from $\alpha_0 > 0$ with $c_\alpha > 1$ and at least one feasible
observation, iterating $\alpha \mapsto \mathrm{penaltyUpdate}(c_{\mathrm{obs}, i_{\min}(\alpha)},
c_\alpha, \alpha)$ reaches a feasible sample and stabilizes in finitely many steps. -/
theorem penaltyUpdate_stabilizes_finitely {t m : ℕ} (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (hfeas : (feasibleSampleIndices cObs).Nonempty)
    {cAlpha α₀ : ℝ} (hcAlpha : 1 < cAlpha) (hα₀ : 0 < α₀) (iMin : ℝ → Fin t)
    (hiMin : ∀ α, ∀ i, observedMerit y cObs α (iMin α) ≤ observedMerit y cObs α i) :
    let step := fun α ↦ penaltyUpdate (cObs (iMin α)) cAlpha α
    ∃ N : ℕ, (∀ j, 0 ≤ cObs (iMin (step^[N] α₀)) j) ∧
      ∀ k ≥ N, step^[k] α₀ = step^[N] α₀ ∧ ∀ j, 0 ≤ cObs (iMin (step^[k] α₀)) j := by
  classical
  intro step
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((penaltyThreshold y cObs hfeas + 1) / α₀) hcAlpha
  have hthresh : penaltyThreshold y cObs hfeas < cAlpha ^ K * α₀ := by
    have hmul := mul_lt_mul_of_pos_right hK hα₀
    rw [div_mul_cancel₀ _ hα₀.ne'] at hmul; linarith
  by_cases hex : ∃ n ≤ K, ∀ j, 0 ≤ cObs (iMin (step^[n] α₀)) j
  · obtain ⟨N, _, hN_feas⟩ := hex; refine ⟨N, hN_feas, ?_⟩
    have hfixed : step (step^[N] α₀) = step^[N] α₀ :=
      penaltyUpdate_of_forall_nonneg hN_feas cAlpha _
    have hiter : ∀ d : ℕ, step^[N + d] α₀ = step^[N] α₀ := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hfixed]
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨hiter d, (hiter d) ▸ hN_feas⟩
  · have hall_infeas : ∀ n ≤ K, ¬∀ j, 0 ≤ cObs (iMin (step^[n] α₀)) j :=
      fun n hn hfeas_n ↦ hex ⟨n, hn, hfeas_n⟩
    have hpow : ∀ n ≤ K, step^[n] α₀ = cAlpha ^ n * α₀ := fun n hn ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hnK := Nat.le_of_succ_le hn
        rw [Function.iterate_succ_apply']
        dsimp only [step]
        rw [penaltyUpdate_of_not_forall_nonneg (hall_infeas n hnK), ih hnK, pow_succ', mul_assoc]
    exact (hall_infeas K le_rfl (isFeasible_of_observedMerit_min_gt_threshold y cObs hfeas
      ((hpow K le_rfl) ▸ hthresh) (hiMin (step^[K] α₀)))).elim

/-- Source discrepancy counterexample (`argmax` vs `argmin` of `observedMerit`): on the bounded
domain
$C = [-1, 1] \subset \mathbb{R}^1 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ with
$f(x) = \|x\|^2$, $c_0(x) = x_0$, feasible global minimizer $x^{(0)} = 0 \in C$, and infeasible
sample $x^{(1)} = -1 \in C$, for every $\alpha > 0$ and $c_\alpha > 1$, $\psi_0 < \psi_1$, so
`argmax` uniquely selects the infeasible sample $1$ and multiplies $\alpha$ by $c_\alpha$ at every
step. -/
theorem argmax_observedMerit_selects_infeasible_and_diverges :
    let CSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Icc (-1) 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x.ofLp 0
    let xSamp : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 fun _ ↦ (-1 : ℝ)]
    let y : Fin 2 → ℝ := fun i ↦ f (xSamp i)
    let cObs : Fin 2 → Fin 1 → ℝ := fun i j ↦ c j (xSamp i)
    xSamp 0 ∈ CSet ∧ xSamp 1 ∈ CSet ∧
    IsFeasible c (xSamp 0) ∧ ¬IsFeasible c (xSamp 1) ∧ (∀ x ∈ CSet, f (xSamp 0) ≤ f x) ∧
    (∀ α > 0, observedMerit y cObs α 0 < observedMerit y cObs α 1 ∧
      ∀ iMax : Fin 2, (∀ i, observedMerit y cObs α i ≤ observedMerit y cObs α iMax) →
        iMax = 1) ∧
    (∀ cAlpha > 1, ∀ α₀ > 0, ∀ n : ℕ,
      (fun α ↦ penaltyUpdate (cObs 1) cAlpha α)^[n] α₀ = cAlpha ^ n * α₀) := by
  intro CSet f c xSamp y cObs
  refine ⟨by norm_num [CSet, xSamp], by norm_num [CSet, xSamp],
    fun j ↦ by fin_cases j; simp [c, xSamp],
    fun h ↦ by linarith [show (0 : ℝ) ≤ -1 by simpa [c, xSamp] using h 0],
    fun _ _ ↦ by simp [f, xSamp], ?_, ?_⟩
  · intro α hα
    have hm0 : observedMerit y cObs α 0 = 0 := by
      simp [y, cObs, f, c, xSamp, observedMerit_def, totalViolation_def, constraintViolation_def]
    have hm1 : observedMerit y cObs α 1 = 1 + α := by
      simp [y, cObs, f, c, xSamp, observedMerit_def, totalViolation_def, constraintViolation_def,
        EuclideanSpace.norm_sq_eq]
    refine ⟨by linarith, fun iMax hmax ↦ ?_⟩
    fin_cases iMax
    · have h1 : observedMerit y cObs α 1 ≤ observedMerit y cObs α 0 := hmax 1
      linarith
    · rfl
  · intro cAlpha _ α₀ _ n
    have hnot : ¬∀ j : Fin 1, 0 ≤ cObs 1 j := by simp [cObs, c, xSamp]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', penaltyUpdate_of_not_forall_nonneg hnot, ih,
        pow_succ', mul_assoc]

end EMIAndPenaltyUpdate

/-! ## Section 5: Additive Expected Constrained Improvement -/

section AECI

/-- Hybrid additive constrained improvement $I^A = (1 - \beta)\,I^C + \beta\,I^M$. -/
noncomputable def additiveConstrainedImprovement {m : ℕ} (β yPlus yRef : ℝ) (cRef : Fin m → ℝ)
    (α fx : ℝ) (cv : Fin m → ℝ) : ℝ :=
  (1 - β) * constrainedImprovement yPlus fx cv + β * meritImprovement yRef cRef α fx cv

/-- Unfolding equation for `additiveConstrainedImprovement`. -/
lemma additiveConstrainedImprovement_def {m : ℕ} (β yPlus yRef : ℝ) (cRef : Fin m → ℝ)
    (α fx : ℝ) (cv : Fin m → ℝ) :
    additiveConstrainedImprovement β yPlus yRef cRef α fx cv =
      (1 - β) * constrainedImprovement yPlus fx cv +
        β * meritImprovement yRef cRef α fx cv := rfl

/-- At $\beta = 0$, `additiveConstrainedImprovement` reduces to `constrainedImprovement`. -/
@[simp, grind =] theorem additiveConstrainedImprovement_zero {m : ℕ} (yPlus yRef : ℝ)
    (cRef : Fin m → ℝ) (α fx : ℝ) (cv : Fin m → ℝ) :
    additiveConstrainedImprovement 0 yPlus yRef cRef α fx cv =
      constrainedImprovement yPlus fx cv := by simp [additiveConstrainedImprovement_def]

/-- At $\beta = 1$, `additiveConstrainedImprovement` reduces to `meritImprovement`. -/
@[simp, grind =] theorem additiveConstrainedImprovement_one {m : ℕ} (yPlus yRef : ℝ)
    (cRef : Fin m → ℝ) (α fx : ℝ) (cv : Fin m → ℝ) :
    additiveConstrainedImprovement 1 yPlus yRef cRef α fx cv =
      meritImprovement yRef cRef α fx cv := by simp [additiveConstrainedImprovement_def]

/-- Additive Expected Constrained Improvement acquisition function:
$\mathrm{AECI} = (1 - \beta)\,\mathrm{ECI} + \beta\,\mathrm{EMI}$. -/
noncomputable def aeci {m : ℕ} (β yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ)
    (μc σc : Fin m → ℝ) : ℝ :=
  (1 - β) * eci yPlus μf σf μc σc + β * emi yRef cRef α μf σf μc σc

/-- Unfolding equation for `aeci`. -/
lemma aeci_def {m : ℕ} (β yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ) (μc σc : Fin m → ℝ) :
    aeci β yPlus yRef cRef α μf σf μc σc =
      (1 - β) * eci yPlus μf σf μc σc + β * emi yRef cRef α μf σf μc σc := rfl

/-- At $\beta = 0$, `aeci` reduces to `eci`. -/
@[simp, grind =] theorem aeci_zero {m : ℕ} (yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ)
    (μc σc : Fin m → ℝ) : aeci 0 yPlus yRef cRef α μf σf μc σc = eci yPlus μf σf μc σc := by
  simp [aeci_def]

/-- At $\beta = 1$, `aeci` reduces to `emi`. -/
@[simp, grind =] theorem aeci_one {m : ℕ} (yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ)
    (μc σc : Fin m → ℝ) : aeci 1 yPlus yRef cRef α μf σf μc σc = emi yRef cRef α μf σf μc σc := by
  simp [aeci_def]

/-- Feasibility-count switching rule for $\beta \in \{0, 1\}$: $\beta = 1$ if $n_f < N_f$ and $0$
otherwise. -/
def aeciBetaRule (nf Nf : ℕ) : ℝ := if nf < Nf then 1 else 0

/-- Unfolding equation for `aeciBetaRule`. -/
lemma aeciBetaRule_def (nf Nf : ℕ) : aeciBetaRule nf Nf = if nf < Nf then 1 else 0 := rfl

/-- When $n_f < N_f$, `aeciBetaRule nf Nf = 1`. -/
@[simp, grind =] theorem aeciBetaRule_of_lt {nf Nf : ℕ} (h : nf < Nf) : aeciBetaRule nf Nf = 1 := by
  simp [aeciBetaRule_def, h]

/-- When $N_f \le n_f$, `aeciBetaRule nf Nf = 0`. -/
@[simp, grind =] theorem aeciBetaRule_of_le {nf Nf : ℕ} (h : Nf ≤ nf) : aeciBetaRule nf Nf = 0 := by
  simp [aeciBetaRule_def, not_lt.mpr h]

/-- `aeciBetaRule nf Nf` always lies in $[0, 1]$. -/
theorem aeciBetaRule_mem_Icc (nf Nf : ℕ) : aeciBetaRule nf Nf ∈ Icc (0 : ℝ) 1 := by
  rw [aeciBetaRule_def]; split_ifs <;> simp

/-- Convex-combination bounds for `aeci` whenever $\beta \in [0, 1]$:
$\min(\mathrm{ECI}, \mathrm{EMI}) \le \mathrm{AECI} \le \max(\mathrm{ECI}, \mathrm{EMI})$. -/
theorem aeci_bounds_of_mem_Icc {m : ℕ} {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ) (μc σc : Fin m → ℝ) :
    min (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc) ≤
        aeci β yPlus yRef cRef α μf σf μc σc ∧
      aeci β yPlus yRef cRef α μf σf μc σc ≤
        max (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc) := by
  rcases hβ with ⟨h0, h1⟩; rw [aeci_def]
  constructor
  · have hle1 := mul_le_mul_of_nonneg_left
      (min_le_left (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc)) (sub_nonneg.mpr h1)
    have hle2 := mul_le_mul_of_nonneg_left
      (min_le_right (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc)) h0
    linarith
  · have hge1 := mul_le_mul_of_nonneg_left
      (le_max_left (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc)) (sub_nonneg.mpr h1)
    have hge2 := mul_le_mul_of_nonneg_left
      (le_max_right (eci yPlus μf σf μc σc) (emi yRef cRef α μf σf μc σc)) h0
    linarith

/-- At $n_f = 0$ feasible observations with threshold $N_f > 0$, `aeci` under `aeciBetaRule 0 Nf`
equals `emi` identically and is independent of $y^+$, requiring zero feasible initial samples. -/
theorem aeci_betaRule_zero_feasible {m : ℕ} {Nf : ℕ} (hNf : 0 < Nf)
    (yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf σf : ℝ) (μc σc : Fin m → ℝ) :
    aeci (aeciBetaRule 0 Nf) yPlus yRef cRef α μf σf μc σc = emi yRef cRef α μf σf μc σc := by
  rw [aeciBetaRule_of_lt hNf, aeci_one]

/-- Measure-theoretic expectation identity for `aeci` under conditional independence of $F$ and the
mutually independent Gaussian constraints $C_j$. -/
theorem integral_additiveConstrainedImprovement_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {F : Ω → ℝ} {C : Fin m → Ω → ℝ}
    (β yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α μf : ℝ) {σf : ℝ} (hσf : 0 < σf) {μc σc : Fin m → ℝ}
    (hF : HasLaw F (gaussianReal μf (Real.toNNReal (σf ^ 2))) P)
    (hC_indep : iIndepFun C P)
    (hC_law : ∀ j, HasLaw (C j) (gaussianReal (μc j) (Real.toNNReal (σc j ^ 2))) P)
    (hσc : ∀ j, 0 < σc j) (hFC : IndepFun F (fun ω j ↦ C j ω) P) :
    ∫ ω, additiveConstrainedImprovement β yPlus yRef cRef α (F ω) (fun j ↦ C j ω) ∂P =
      aeci β yPlus yRef cRef α μf σf μc σc := by
  have : IsProbabilityMeasure P := hF.isProbabilityMeasure
  have hint_c : Integrable (fun ω ↦ constrainedImprovement yPlus (F ω) (fun j ↦ C j ω)) P := by
    have hdom := integrable_improvement_of_hasLaw yPlus μf σf hF
    have hC_meas : AEMeasurable (fun ω j ↦ C j ω) P :=
      AEMeasurable.of_eval fun j ↦ (hC_law j).aemeasurable
    have hmeas_ind : AEStronglyMeasurable (fun ω ↦ feasibilityIndicator (fun j ↦ C j ω)) P :=
      (measurable_feasibilityIndicator.comp_aemeasurable hC_meas).aestronglyMeasurable
    refine hdom.mono' (hmeas_ind.mul hdom.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [constrainedImprovement_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (feasibilityIndicator_nonneg _), abs_of_nonneg (improvement_nonneg _ _)]
    exact mul_le_of_le_one_left (improvement_nonneg _ _) (feasibilityIndicator_le_one _)
  have hint_m : Integrable
      (fun ω ↦ meritImprovement yRef cRef α (F ω) (fun j ↦ C j ω)) P := by
    simp only [meritImprovement_def]
    exact (integrable_improvement_of_hasLaw yRef μf σf hF).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (integrable_const (cRef j)).sub
        (integrable_constraintViolation_of_hasLaw (μc j) (σc j) (hC_law j))).const_mul α)
  simp only [additiveConstrainedImprovement_def]
  rw [integral_add (hint_c.const_mul (1 - β)) (hint_m.const_mul β),
    integral_const_mul, integral_const_mul,
    integral_constrainedImprovement_of_indep yPlus μf hσf hF hC_indep hC_law hσc hFC,
    integral_meritImprovement_of_hasLaw yRef cRef α μf hσf hF hC_law hσc, aeci_def]

end AECI

/-! ## Section 6: Constrained Upper Confidence Bound -/

section CUCB

/-- Closed-form first moment of hinge violation
$\mathbb{E}[c_j^+] = -\mu_{c_j}\Phi(z^{c_j}) + \sigma_{c_j}\phi(z^{c_j})$. -/
noncomputable def expectedViolation (μcj σcj : ℝ) : ℝ :=
  -μcj * cdf (gaussianReal 0 1) (emiConstraintZ μcj σcj) +
    σcj * gaussianPDFReal 0 1 (emiConstraintZ μcj σcj)

/-- Unfolding equation for `expectedViolation`. -/
lemma expectedViolation_def (μcj σcj : ℝ) : expectedViolation μcj σcj =
    -μcj * cdf (gaussianReal 0 1) (emiConstraintZ μcj σcj) +
      σcj * gaussianPDFReal 0 1 (emiConstraintZ μcj σcj) := rfl

/-- Closed-form second moment of hinge violation
$\mathbb{E}[(c_j^+)^2] = (\mu_{c_j}^2 + \sigma_{c_j}^2)\Phi(z^{c_j}) -
\mu_{c_j}\sigma_{c_j}\phi(z^{c_j})$. -/
noncomputable def expectedViolationSq (μcj σcj : ℝ) : ℝ :=
  (μcj ^ 2 + σcj ^ 2) * cdf (gaussianReal 0 1) (emiConstraintZ μcj σcj) -
    μcj * σcj * gaussianPDFReal 0 1 (emiConstraintZ μcj σcj)

/-- Unfolding equation for `expectedViolationSq`. -/
lemma expectedViolationSq_def (μcj σcj : ℝ) : expectedViolationSq μcj σcj =
    (μcj ^ 2 + σcj ^ 2) * cdf (gaussianReal 0 1) (emiConstraintZ μcj σcj) -
      μcj * σcj * gaussianPDFReal 0 1 (emiConstraintZ μcj σcj) := rfl

/-- Closed-form variance of hinge violation
$\mathrm{Var}[c_j^+] = \mathbb{E}[(c_j^+)^2] - (\mathbb{E}[c_j^+])^2$. -/
noncomputable def varianceViolation (μcj σcj : ℝ) : ℝ :=
  expectedViolationSq μcj σcj - (expectedViolation μcj σcj) ^ 2

/-- Unfolding equation for `varianceViolation`. -/
lemma varianceViolation_def (μcj σcj : ℝ) :
    varianceViolation μcj σcj = expectedViolationSq μcj σcj - (expectedViolation μcj σcj) ^ 2 := rfl

/-- For $\sigma_{c_j} > 0$, `expectedViolation μcj σcj = expectedImprovement 0 μcj σcj`. -/
theorem expectedViolation_eq_expectedImprovement (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj) :
    expectedViolation μcj σcj = expectedImprovement 0 μcj σcj := by
  rw [expectedViolation_def, expectedImprovement_of_pos hσ,
    emiConstraintZ_eq_standardizedImprovement, zero_sub]

/-- Strict positivity $0 < \mathrm{expectedViolation}(\mu_{c_j}, \sigma_{c_j})$ when
$\sigma_{c_j} > 0$. -/
theorem expectedViolation_pos (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj) :
    0 < expectedViolation μcj σcj := by
  rw [expectedViolation_eq_expectedImprovement μcj hσ]; exact expectedImprovement_pos 0 μcj hσ

/-- Measure-theoretic first-moment identity for Gaussian hinge violation: if
$C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ with $\sigma_{c_j} > 0$, then
$\int_\Omega c_j^+(\omega)\,\mathrm{d}P(\omega) =
\mathrm{expectedViolation}(\mu_{c_j}, \sigma_{c_j})$. -/
theorem integral_constraintViolation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Cj : Ω → ℝ} (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    ∫ ω, constraintViolation (Cj ω) ∂P = expectedViolation μcj σcj := by
  have heq : (fun ω ↦ constraintViolation (Cj ω)) = fun ω ↦ improvement 0 (Cj ω) := by
    ext ω; simp [constraintViolation_def, improvement_def]
  rw [heq, integral_improvement_of_hasLaw 0 μcj hσ hCj,
    ← expectedViolation_eq_expectedImprovement μcj hσ]

/-- Square-integrability (`MemLp _ 2 P`) of Gaussian hinge violation. -/
theorem memLp_two_constraintViolation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Cj : Ω → ℝ} (μcj σcj : ℝ)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    MemLp (fun ω ↦ constraintViolation (Cj ω)) 2 P := by
  have heq : (fun ω ↦ constraintViolation (Cj ω)) = (fun x : ℝ ↦ max (0 - x) 0) ∘ Cj := by
    ext ω; simp [constraintViolation_def]
  rw [heq]; exact hCj.memLp_comp (memLp_two_hinge_gaussianReal 0 μcj σcj)

/-- Measure-theoretic second-moment identity for Gaussian hinge violation: if
$C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ with $\sigma_{c_j} > 0$, then
$\int_\Omega (c_j^+(\omega))^2\,\mathrm{d}P(\omega) =
\mathrm{expectedViolationSq}(\mu_{c_j}, \sigma_{c_j})$. -/
theorem integral_constraintViolation_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Cj : Ω → ℝ} (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    ∫ ω, (constraintViolation (Cj ω)) ^ 2 ∂P = expectedViolationSq μcj σcj := by
  let g : ℝ → ℝ := fun x ↦ (constraintViolation x) ^ 2
  have hg_meas : AEStronglyMeasurable g (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) :=
    (continuous_constraintViolation.pow 2).aestronglyMeasurable
  have h1 : (∫ ω, (constraintViolation (Cj ω)) ^ 2 ∂P) =
      ∫ x, g x ∂gaussianReal μcj (Real.toNNReal (σcj ^ 2)) := hCj.integral_comp hg_meas
  have hZ := hasLaw_affine_gaussianReal_zero_one μcj σcj
  have h2 : (∫ z, g (μcj + σcj * z) ∂gaussianReal 0 1) =
      ∫ x, g x ∂gaussianReal μcj (Real.toNNReal (σcj ^ 2)) := hZ.integral_comp hg_meas
  rw [h1, ← h2, integral_gaussianReal_eq_integral_smul one_ne_zero]
  set w := emiConstraintZ μcj σcj
  have hw_def : w = -μcj / σcj := rfl
  have hint : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z • g (μcj + σcj * z)) :=
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun z ↦ g (μcj + σcj * z))).mp
      (memLp_two_constraintViolation_of_hasLaw μcj σcj hZ).integrable_sq
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := w) hint.integrableOn hint.integrableOn]
  have hIoi : ∫ z in Ioi w, gaussianPDFReal 0 1 z • g (μcj + σcj * z) = 0 := by
    have hzero : EqOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z • g (μcj + σcj * z))
        (fun _ ↦ 0) (Ioi w) := by
      intro z hz
      have hpos : 0 ≤ μcj + σcj * z := by
        linarith [(div_lt_iff₀ hσ).mp (show -μcj / σcj < z by simpa [hw_def] using mem_Ioi.mp hz)]
      simp [g, constraintViolation_of_nonneg hpos]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  have hIic : ∫ z in Iic w, gaussianPDFReal 0 1 z • g (μcj + σcj * z) =
      expectedViolationSq μcj σcj := by
    let f0 : ℝ → ℝ := fun z ↦ μcj ^ 2 * gaussianPDFReal 0 1 z
    let f1 : ℝ → ℝ := fun z ↦ (2 * μcj * σcj) * (z * gaussianPDFReal 0 1 z)
    let f2 : ℝ → ℝ := fun z ↦ σcj ^ 2 * (z ^ 2 * gaussianPDFReal 0 1 z)
    have heq : EqOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z • g (μcj + σcj * z))
        (fun z ↦ (f0 z + f1 z) + f2 z) (Iic w) := by
      intro z hz
      have hnonpos : μcj + σcj * z ≤ 0 := by
        linarith [(le_div_iff₀ hσ).mp (show z ≤ -μcj / σcj by simpa [hw_def] using mem_Iic.mp hz)]
      dsimp only [g, f0, f1, f2]; rw [smul_eq_mul, constraintViolation_of_nonpos hnonpos]; ring
    have hi0 : IntegrableOn f0 (Iic w) :=
      ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
    have hi1 : IntegrableOn f1 (Iic w) :=
      ((by simpa using integrable_pow_mul_gaussianPDFReal_zero_one 1 :
        Integrable fun z : ℝ ↦ z * gaussianPDFReal 0 1 z).const_mul _).integrableOn
    have hi2 : IntegrableOn f2 (Iic w) :=
      ((integrable_pow_mul_gaussianPDFReal_zero_one 2).const_mul _).integrableOn
    have hsum12 : (∫ z in Iic w, (f0 z + f1 z) + f2 z) =
        (∫ z in Iic w, f0 z + f1 z) + ∫ z in Iic w, f2 z := integral_add (hi0.add hi1) hi2
    have hsum01 : (∫ z in Iic w, f0 z + f1 z) = (∫ z in Iic w, f0 z) + ∫ z in Iic w, f1 z :=
      integral_add hi0 hi1
    rw [setIntegral_congr_fun measurableSet_Iic heq, hsum12, hsum01]
    dsimp only [f0, f1, f2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Iic_gaussianPDFReal_zero_one_eq_cdf, integral_Iic_mul_gaussianPDFReal_zero_one,
      integral_Iic_sq_mul_gaussianPDFReal_zero_one, expectedViolationSq_def]
    change μcj ^ 2 * cdf (gaussianReal 0 1) w + 2 * μcj * σcj * -gaussianPDFReal 0 1 w +
        σcj ^ 2 * (cdf (gaussianReal 0 1) w - w * gaussianPDFReal 0 1 w) =
      (μcj ^ 2 + σcj ^ 2) * cdf (gaussianReal 0 1) w - μcj * σcj * gaussianPDFReal 0 1 w
    have hws : σcj * w = -μcj := by rw [hw_def]; exact mul_div_cancel₀ _ hσ.ne'
    have hw2 : σcj ^ 2 * w = -μcj * σcj := by
      calc σcj ^ 2 * w = σcj * (σcj * w) := by ring
        _ = σcj * (-μcj) := by rw [hws]
        _ = -μcj * σcj := by ring
    generalize cdf (gaussianReal 0 1) w = C; generalize gaussianPDFReal 0 1 w = P0
    calc μcj ^ 2 * C + 2 * μcj * σcj * -P0 + σcj ^ 2 * (C - w * P0)
        = (μcj ^ 2 + σcj ^ 2) * C - 2 * μcj * σcj * P0 - (σcj ^ 2 * w) * P0 := by ring
      _ = (μcj ^ 2 + σcj ^ 2) * C - 2 * μcj * σcj * P0 - (-μcj * σcj) * P0 := by rw [hw2]
      _ = (μcj ^ 2 + σcj ^ 2) * C - μcj * σcj * P0 := by ring
  rw [hIic, hIoi, add_zero]

/-- Measure-theoretic variance identity for Gaussian hinge violation: if
$C_j \sim \mathcal{N}(\mu_{c_j}, \sigma_{c_j}^2)$ with $\sigma_{c_j} > 0$, then
$\mathrm{Var}[c_j^+] = \mathrm{varianceViolation}(\mu_{c_j}, \sigma_{c_j})$. -/
theorem variance_constraintViolation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Cj : Ω → ℝ} (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj)
    (hCj : HasLaw Cj (gaussianReal μcj (Real.toNNReal (σcj ^ 2))) P) :
    variance (fun ω ↦ constraintViolation (Cj ω)) P = varianceViolation μcj σcj := by
  have : IsProbabilityMeasure P := hCj.isProbabilityMeasure
  rw [variance_eq_sub (memLp_two_constraintViolation_of_hasLaw μcj σcj hCj), Pi.pow_def,
    integral_constraintViolation_sq_of_hasLaw μcj hσ hCj,
    integral_constraintViolation_of_hasLaw μcj hσ hCj, varianceViolation_def]

/-- Nonnegativity $0 \le \mathrm{varianceViolation}(\mu_{c_j}, \sigma_{c_j})$ when
$\sigma_{c_j} > 0$. -/
theorem varianceViolation_nonneg (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj) :
    0 ≤ varianceViolation μcj σcj := by
  rw [← variance_constraintViolation_of_hasLaw μcj hσ
    (hasLaw_affine_gaussianReal_zero_one μcj σcj)]
  exact variance_nonneg _ _

/-- Strict variance contraction $\mathrm{Var}[c_j^+] < \sigma_{c_j}^2$ for every $\mu_{c_j} \in
\mathbb{R}$ and $\sigma_{c_j} > 0$: hinge truncation strictly reduces Gaussian variance. -/
theorem varianceViolation_lt_sq (μcj : ℝ) {σcj : ℝ} (hσ : 0 < σcj) :
    varianceViolation μcj σcj < σcj ^ 2 := by
  set z := emiConstraintZ μcj σcj with hz_def
  let μ0 : Measure ℝ := gaussianReal 0 1
  let A : ℝ → ℝ := fun u ↦ max (z - u) 0
  let B : ℝ → ℝ := fun u ↦ max (u - z) 0
  have hLawA := hasLaw_affine_gaussianReal_zero_one (-z) 1
  have hLawB := hasLaw_affine_gaussianReal_zero_one z (-1)
  have hA_eq : A = fun u ↦ constraintViolation (-z + 1 * u) := by
    ext u; simp [A, constraintViolation_def]; ring_nf
  have hB_eq : B = fun u ↦ constraintViolation (z + (-1) * u) := by
    ext u; simp [B, constraintViolation_def]; ring_nf
  have hA_lp : MemLp A 2 μ0 := hA_eq ▸ memLp_two_constraintViolation_of_hasLaw (-z) 1 hLawA
  have hB_lp : MemLp B 2 μ0 := hB_eq ▸ memLp_two_constraintViolation_of_hasLaw z (-1) hLawB
  have hAB_zero : A * B = 0 := by
    ext u; simp only [Pi.mul_apply, Pi.zero_apply, A, B]; rcases le_total u z with huz | hzu
    · rw [max_eq_right (sub_nonpos.mpr huz), mul_zero]
    · rw [max_eq_right (sub_nonpos.mpr hzu), zero_mul]
  have hcov : covariance A B μ0 = -(μ0[A] * μ0[B]) := by
    rw [covariance_eq_sub hA_lp hB_lp, hAB_zero]; simp
  have hsub_eq : A - B = fun u ↦ z - u := by
    ext u; simp only [Pi.sub_apply, A, B]; rcases le_total u z with huz | hzu
    · rw [max_eq_left (sub_nonneg.mpr huz), max_eq_right (sub_nonpos.mpr huz), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hzu), max_eq_left (sub_nonneg.mpr hzu), zero_sub, neg_sub]
  have hvar_one : variance (A - B) μ0 = 1 := by
    rw [hsub_eq, variance_const_sub (X := fun u : ℝ ↦ u) (μ := μ0) aestronglyMeasurable_id z]
    exact (variance_fun_id_gaussianReal (μ := 0) (v := 1)).trans (by norm_num)
  have hvar_decomp : variance (A - B) μ0 = variance A μ0 + variance B μ0 + 2 * (μ0[A] * μ0[B]) := by
    rw [variance_sub hA_lp hB_lp, hcov]; ring
  have hEA_pos : 0 < μ0[A] := by
    change 0 < ∫ u, A u ∂μ0
    rw [hA_eq, integral_constraintViolation_of_hasLaw (-z) zero_lt_one hLawA]
    exact expectedViolation_pos (-z) zero_lt_one
  have hLawB1 : HasLaw (fun u : ℝ ↦ z + (-1) * u) (gaussianReal z (Real.toNNReal (1 ^ 2))) μ0 := by
    convert hLawB using 3; ring
  have hEB_pos : 0 < μ0[B] := by
    change 0 < ∫ u, B u ∂μ0; rw [hB_eq, integral_constraintViolation_of_hasLaw z zero_lt_one hLawB1]
    exact expectedViolation_pos z zero_lt_one
  have hvarA_lt_one : variance A μ0 < 1 := by
    nlinarith [variance_nonneg B μ0, mul_pos hEA_pos hEB_pos]
  have hscale_eq : (fun u : ℝ ↦ constraintViolation (μcj + σcj * u)) = fun u ↦ σcj * A u := by
    ext u; dsimp only [A, constraintViolation]
    have hz_eq : σcj * (z - u) = -(μcj + σcj * u) := by
      have hsz : σcj * z = -μcj := by rw [hz_def, emiConstraintZ_def, mul_div_cancel₀ _ hσ.ne']
      linarith
    rcases le_total (z - u) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_right (hz_eq ▸ mul_nonpos_of_nonneg_of_nonpos hσ.le hle),
        mul_zero]
    · rw [max_eq_left hge, max_eq_left (hz_eq ▸ mul_nonneg hσ.le hge), hz_eq]
  rw [← variance_constraintViolation_of_hasLaw μcj hσ
    (hasLaw_affine_gaussianReal_zero_one μcj σcj), hscale_eq, variance_const_mul]
  nlinarith [sq_pos_of_pos hσ]

/-- Intermediate variance-based CUCB acquisition function
$\mu_f + \alpha \sum_{j=1}^m \mathbb{E}[c_j^+] + \sqrt{\beta}(\sigma_f + \alpha \sum_{j=1}^m
\sqrt{\mathrm{Var}[c_j^+]})$. -/
noncomputable def cucbVarianceForm {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) : ℝ :=
  μf + α * (∑ j : Fin m, expectedViolation (μc j) (σc j)) +
    Real.sqrt β * (σf + α * ∑ j : Fin m, Real.sqrt (varianceViolation (μc j) (σc j)))

/-- Unfolding equation for `cucbVarianceForm`. -/
lemma cucbVarianceForm_def {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) :
    cucbVarianceForm α β μf σf μc σc = μf + α * (∑ j : Fin m, expectedViolation (μc j) (σc j)) +
      Real.sqrt β * (σf + α * ∑ j : Fin m, Real.sqrt (varianceViolation (μc j) (σc j))) := rfl

/-- Proposed Constrained Upper Confidence Bound acquisition function (maximization convention):
$\mu_f + \alpha \sum_{j=1}^m \mathbb{E}[c_j^+] + \sqrt{\beta}(\sigma_f + \alpha \sum_{j=1}^m
\sigma_{c_j})$. -/
noncomputable def cucb {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) : ℝ :=
  μf + α * (∑ j : Fin m, expectedViolation (μc j) (σc j)) +
    Real.sqrt β * (σf + α * ∑ j : Fin m, σc j)

/-- Unfolding equation for `cucb`. -/
lemma cucb_def {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) : cucb α β μf σf μc σc =
    μf + α * (∑ j : Fin m, expectedViolation (μc j) (σc j)) +
      Real.sqrt β * (σf + α * ∑ j : Fin m, σc j) := rfl

/-- Minimization-form Constrained Upper Confidence Bound acquisition function:
$-(\mu_f + \alpha \sum_{j=1}^m \mathbb{E}[c_j^+]) + \sqrt{\beta}(\sigma_f + \alpha \sum_{j=1}^m
\sigma_{c_j})$. -/
noncomputable def cucbMin {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) : ℝ :=
  -(μf + α * ∑ j : Fin m, expectedViolation (μc j) (σc j)) +
    Real.sqrt β * (σf + α * ∑ j : Fin m, σc j)

/-- Unfolding equation for `cucbMin`. -/
lemma cucbMin_def {m : ℕ} (α β μf σf : ℝ) (μc σc : Fin m → ℝ) : cucbMin α β μf σf μc σc =
    -(μf + α * ∑ j : Fin m, expectedViolation (μc j) (σc j)) +
      Real.sqrt β * (σf + α * ∑ j : Fin m, σc j) := rfl

/-- At zero penalty $\alpha = 0$, `cucb` reduces to unconstrained `ucb μf σf β`. -/
@[simp, grind =] theorem cucb_zero_penalty {m : ℕ} (β μf σf : ℝ) (μc σc : Fin m → ℝ) :
    cucb 0 β μf σf μc σc = ucb μf σf β := by simp [cucb_def, ucb_def]

/-- At $m = 1$ (`Fin 1`), `cucb` coincides with the single-constraint expression
$\mu_f + \alpha \mathbb{E}[c_0^+] + \sqrt{\beta}(\sigma_f + \alpha \sigma_{c_0})$. -/
theorem cucb_fin_one (α β μf σf : ℝ) (μc σc : Fin 1 → ℝ) : cucb α β μf σf μc σc =
    μf + α * expectedViolation (μc 0) (σc 0) + Real.sqrt β * (σf + α * σc 0) := by simp [cucb_def]

/-- Exact three-stage CUCB upper-bound hierarchy on any probability space $(\Omega, P)$ without
independence assumptions: for $\alpha \ge 0$, $\beta \ge 0$, $\sigma_f > 0$, and $\sigma_{c_j} > 0$,
$\mathbb{E}[\varphi] + \sqrt{\beta}\sqrt{\mathrm{Var}[\varphi]} \le
\mathrm{cucbVarianceForm} \le \mathrm{cucb}$. -/
theorem cucb_inequality_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {F : Ω → ℝ} {C : Fin m → Ω → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (μf : ℝ) {σf : ℝ} (hσf : 0 < σf) {μc σc : Fin m → ℝ}
    (hF : HasLaw F (gaussianReal μf (Real.toNNReal (σf ^ 2))) P)
    (hC : ∀ j, HasLaw (C j) (gaussianReal (μc j) (Real.toNNReal (σc j ^ 2))) P)
    (hσc : ∀ j, 0 < σc j) :
    (∫ ω, (F ω + α * ∑ j : Fin m, constraintViolation (C j ω)) ∂P) + Real.sqrt β *
        Real.sqrt (variance (fun ω ↦ F ω + α * ∑ j : Fin m, constraintViolation (C j ω)) P) ≤
      cucbVarianceForm α β μf σf μc σc ∧
    cucbVarianceForm α β μf σf μc σc ≤ cucb α β μf σf μc σc := by
  have : IsProbabilityMeasure P := hF.isProbabilityMeasure
  have hF_lp : MemLp F 2 P := hF.memLp (memLp_id_gaussianReal 2)
  have hC_lp : ∀ j : Fin m, MemLp (fun ω ↦ constraintViolation (C j ω)) 2 P :=
    fun j ↦ memLp_two_constraintViolation_of_hasLaw (μc j) (σc j) (hC j)
  have hβ_sqrt : 0 ≤ Real.sqrt β := Real.sqrt_zero ▸ Real.sqrt_le_sqrt hβ
  have hmean : ∫ ω, (F ω + α * ∑ j : Fin m, constraintViolation (C j ω)) ∂P =
      μf + α * ∑ j : Fin m, expectedViolation (μc j) (σc j) := by
    have hintSum : Integrable (fun ω ↦ ∑ j : Fin m, constraintViolation (C j ω)) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hC_lp j).integrable one_le_two
    rw [integral_add (hF_lp.integrable one_le_two) (hintSum.const_mul α), hF.integral_eq,
      integral_id_gaussianReal, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hC_lp j).integrable one_le_two]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦
      integral_constraintViolation_of_hasLaw (μc j) (hσc j) (hC j)
  have hvarF : variance F P = σf ^ 2 := by
    rw [← variance_id_map hF.aemeasurable, hF.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg σf)]
  let Y : Option (Fin m) → Ω → ℝ
    | none => F
    | some j => fun ω ↦ α * constraintViolation (C j ω)
  have hY_lp : ∀ k ∈ (Finset.univ : Finset (Option (Fin m))), MemLp (Y k) 2 P := by
    intro k _; cases k with | none => exact hF_lp | some j => exact (hC_lp j).const_mul α
  have hsum_eq : (fun ω ↦ F ω + α * ∑ j : Fin m, constraintViolation (C j ω)) =
      fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Option (Fin m))), Y k ω := by
    ext ω; simp [Y, Finset.mul_sum]
  have hstd_le :
      Real.sqrt (variance (fun ω ↦ F ω + α * ∑ j : Fin m, constraintViolation (C j ω)) P) ≤
        σf + α * ∑ j : Fin m, Real.sqrt (varianceViolation (μc j) (σc j)) := by
    rw [hsum_eq]
    have hsq := variance_le_sq_sum_sqrt_variance Finset.univ hY_lp
    have hsum_nn : 0 ≤ ∑ k ∈ (Finset.univ : Finset (Option (Fin m))),
        Real.sqrt (variance (Y k) P) := Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
    refine ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hsum_nn)).trans_eq ?_
    simp only [Fintype.sum_option, Y]; rw [hvarF, Real.sqrt_sq hσf.le, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα,
      variance_constraintViolation_of_hasLaw (μc j) (hσc j) (hC j)]
  refine ⟨hmean ▸ cucbVarianceForm_def α β μf σf μc σc ▸
    add_le_add_right (mul_le_mul_of_nonneg_left hstd_le hβ_sqrt) _, ?_⟩
  rw [cucbVarianceForm_def, cucb_def]
  have hsum_le : ∑ j : Fin m, Real.sqrt (varianceViolation (μc j) (σc j)) ≤ ∑ j : Fin m, σc j :=
    Finset.sum_le_sum fun j _ ↦
      (Real.sqrt_le_sqrt (varianceViolation_lt_sq (μc j) (hσc j)).le).trans_eq
        (Real.sqrt_sq (hσc j).le)
  linarith [mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hsum_le hα) σf) hβ_sqrt]

/-- Source discrepancy counterexample (omitted $\sum_{j=1}^m$ for $m \ge 2$ in CUCB): on the product
Gaussian space $(\Omega, P) = (\mathrm{Fin}\,3 \to \mathbb{R}, \mathcal{N}(0, 1)^{\otimes 3})$ with
$m = 2$, $\alpha = 1$, $\beta = 1$, $F(\omega) = \omega_0$, and $C_j(\omega) = \omega_{j+1}$
(mutually independent $\mathcal{N}(0, 1)$ variables), for every single index
$j_0 \in \mathrm{Fin}\,2$, the true merit UCB $\mathbb{E}[\varphi] +
\sqrt{\beta}\sqrt{\mathrm{Var}[\varphi]}$ strictly exceeds (and is unequal to) the single-term
expression $0 + \alpha \mathbb{E}[c_{j_0}^+] + \sqrt{\beta}\sqrt{\mathrm{Var}[\varphi]}$. -/
theorem cucb_single_term_ne_merit_ucb_two_constraints :
    let P := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 (Real.toNNReal (1 ^ 2)))
    let F : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
    let C : Fin 2 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω j.succ
    let φ : (Fin 3 → ℝ) → ℝ := fun ω ↦ F ω + (1 : ℝ) * ∑ j : Fin 2, constraintViolation (C j ω)
    HasLaw F (gaussianReal 0 (Real.toNNReal (1 ^ 2))) P ∧
    (∀ j : Fin 2, HasLaw (C j) (gaussianReal 0 (Real.toNNReal (1 ^ 2))) P) ∧
    iIndepFun C P ∧ IndepFun F (fun ω j ↦ C j ω) P ∧
    ∀ j₀ : Fin 2,
      (0 : ℝ) + (1 : ℝ) * (∫ ω, constraintViolation (C j₀ ω) ∂P) +
          Real.sqrt 1 * Real.sqrt (variance φ P) <
        (∫ ω, φ ω ∂P) + Real.sqrt 1 * Real.sqrt (variance φ P) ∧
      (∫ ω, φ ω ∂P) + Real.sqrt 1 * Real.sqrt (variance φ P) ≠
        (0 : ℝ) + (1 : ℝ) * (∫ ω, constraintViolation (C j₀ ω) ∂P) +
          Real.sqrt 1 * Real.sqrt (variance φ P) := by
  intro P F C φ
  have hlaw : ∀ k : Fin 3,
      HasLaw (fun ω : Fin 3 → ℝ ↦ ω k) (gaussianReal 0 (Real.toNNReal (1 ^ 2))) P := fun k ↦
    (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 (Real.toNNReal (1 ^ 2))) k).hasLaw
  have hX : iIndepFun (fun (k : Fin 3) (ω : Fin 3 → ℝ) ↦ ω k) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hFC : IndepFun F (fun ω j ↦ C j ω) P := by
    have hcomp := (hX.indepFun_prodMk (fun k ↦ measurable_pi_apply k) 1 2 0
      (by decide) (by decide)).symm.comp measurable_id
      (measurable_pi_iff.mpr fun j ↦ by fin_cases j <;> fun_prop :
        Measurable (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)))
    have heq : ((fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) ∘ fun ω : Fin 3 → ℝ ↦ (ω 1, ω 2)) =
        fun ω j ↦ C j ω := by ext ω j; fin_cases j <;> rfl
    rwa [Function.id_comp, heq] at hcomp
  refine ⟨hlaw 0, fun j ↦ hlaw j.succ, hX.precomp (Fin.succ_injective 2), hFC, fun j₀ ↦ ?_⟩
  have hintF : Integrable F P := ((hlaw 0).memLp (memLp_id_gaussianReal 2)).integrable one_le_two
  have hintC : ∀ j : Fin 2, Integrable (fun ω ↦ constraintViolation (C j ω)) P :=
    fun j ↦ integrable_constraintViolation_of_hasLaw 0 1 (hlaw j.succ)
  have hEC : ∀ j : Fin 2, (∫ ω, constraintViolation (C j ω) ∂P) = expectedViolation 0 1 :=
    fun j ↦ integral_constraintViolation_of_hasLaw 0 zero_lt_one (hlaw j.succ)
  have hEphi : (∫ ω, φ ω ∂P) = 2 * expectedViolation 0 1 := by
    change ∫ ω, (F ω + (1 : ℝ) * ∑ j : Fin 2, constraintViolation (C j ω)) ∂P = _
    rw [integral_add hintF ((integrable_finsetSum Finset.univ fun j _ ↦ hintC j).const_mul 1),
      (hlaw 0).integral_eq, integral_id_gaussianReal, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hintC j]
    simp [hEC, two_mul]
  refine ⟨by linarith [hEphi, hEC j₀, expectedViolation_pos 0 zero_lt_one], fun heq ↦ by
    linarith [heq, hEphi, hEC j₀, expectedViolation_pos 0 zero_lt_one]⟩

end CUCB

end Papers.arxiv_2510_10984
