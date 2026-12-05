module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06603.Defs
public import Papers.arxiv_2504_06603.PoissonStability
public import Papers.arxiv_2504_06603.PoissonPerturbation
public import Papers.arxiv_2504_06603.PoissonPerturbationLemmas
public import Papers.arxiv_2504_06603.CoupledVariance
public import Papers.arxiv_2504_06603.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Intended-Domain Non-Vacuity Witnesses and Statement-Refinement Counterexamples

Provides concrete, non-degenerate multilevel Markovian stochastic approximation models on `Bool`
for *Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian Stochastic
Approximation* (`arXiv:2504.06603`):

1. **Concrete two-state Markovian components**: uniform transition kernel `uniformBoolKernel`,
   stationary probability measure `uniformBoolMeasure`, diagonal coupling kernel `diagBoolKernel`,
   coupled invariant measure `diagBoolMeasure`, discrete metric `boolMetric`, and Rademacher
   innovation field `rademacherBool`.
2. **Joint non-vacuity (`uniformSlopeModel`, `uniformSlopeModel_assumptionsA1`,
   `uniformSlopeModel_joint_nonvacuous`)**: constructs a multilevel MSA model with
   $h_l(\theta) = -(1 + 2^{-l}) \arctan \theta$ having unique root $\theta_l^\star = 0$ and
   uniformly non-degenerate derivative $\partial_\theta h_l(0) = -(1 + 2^{-l}) \le -1$, jointly
   inhabiting all assumptions `(A1)(1)–(14)` and every auxiliary hypothesis of Theorem 4.1
   (`asymptoticVariance_le`), Lemmas A.1–A.6, and Corollary A.1.
3. **Counterexamples documenting `README.md#formalization-notes` (`vanishingSlopeModel`,
   `lemmaA2_counterexample`,
   `theorem41_counterexample`)**: constructs a multilevel MSA model satisfying all standing
   assumptions `(A1)(1)–(14)` with $h_l(\theta) = -2^{-l} \arctan \theta$ ($\theta_l^\star = 0$,
   $\partial_\theta h_l(0) = -2^{-l} < 0$), proving that:
   * without bounding $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r} =
     O(\Delta_l^\beta)$, the $n = 0$ term in Lemma A.2 (`\label{lem:pois_perturb}`) prevents an
     $O(\Delta_l^\beta)$ bound for $|\widehat{\varphi}_{\theta, l} -
     \widehat{\varphi}_{\theta, l-1}|_{V_{\theta, l}^r}$ (`lemmaA2_counterexample`);
   * without uniform derivative non-degeneracy $|\partial_\theta h_l(\theta_l^\star)| \ge c_h > 0$,
     $\Sigma_{(0, 0), l} = \frac{1}{12} 2^l$ diverges while the literal right-hand side of
     Theorem 4.1 (`\label{theo:main}`) remains $O(1)$ (`theorem41_counterexample`).

## Main declarations

* `Papers.«arxiv-2504.06603».uniformSlopeModel`
* `Papers.«arxiv-2504.06603».uniformSlopeModel_assumptionsA1`
* `Papers.«arxiv-2504.06603».uniformSlopeModel_joint_nonvacuous`
* `Papers.«arxiv-2504.06603».vanishingSlopeModel`
* `Papers.«arxiv-2504.06603».vanishingSlopeModel_assumptionsA1`
* `Papers.«arxiv-2504.06603».lemmaA2_counterexample`
* `Papers.«arxiv-2504.06603».theorem41_counterexample`

## Source correspondence

* `main.tex`, Section 3.3 (`\label{ass:1}`), Section 4.1
  (`\label{theo:main}`), and Appendix A (`\label{lem:pois_perturb}`): non-vacuity and sharpness
  models.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

section ConcreteModel

/-- Uniform probability mass function on `Bool` assigning mass $1/2$ to `false` and `true`. -/
def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)

/-- Uniform stationary probability measure $\pi$ on `Bool`. -/
def uniformBoolMeasure : Measure Bool :=
  uniformBoolPMF.toMeasure

instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBoolMeasure :=
  PMF.toMeasure.isProbabilityMeasure uniformBoolPMF

/-- Constant uniform Markov transition kernel $K(x, \cdot) = \pi$ on `Bool`. -/
def uniformBoolKernel : Kernel Bool Bool :=
  Kernel.const Bool uniformBoolMeasure

instance instIsMarkovKernelUniformBool : IsMarkovKernel uniformBoolKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const Bool uniformBoolMeasure))

/-- Diagonal coupling probability mass function on `Bool × Bool` assigning mass $1/2$ to
`(false, false)` and `(true, true)`. -/
def diagBoolPMF : PMF (Bool × Bool) :=
  uniformBoolPMF.map fun b ↦ (b, b)

/-- Diagonal coupled invariant measure $\check{\pi}$ on `Bool × Bool`. -/
def diagBoolMeasure : Measure (Bool × Bool) :=
  diagBoolPMF.toMeasure

instance instIsProbabilityMeasureDiagBool : IsProbabilityMeasure diagBoolMeasure :=
  PMF.toMeasure.isProbabilityMeasure diagBoolPMF

/-- Diagonal Markovian coupling kernel $\check{K}((x, \bar{x}), \cdot) = \check{\pi}$ on
`Bool × Bool`. -/
def diagBoolKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.const (Bool × Bool) diagBoolMeasure

instance instIsMarkovKernelDiagBool : IsMarkovKernel diagBoolKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const (Bool × Bool) diagBoolMeasure))

/-- Rademacher zero-mean innovation field $s : \mathrm{Bool} \to \mathbb{R}$ taking values
$+1$ at `false` and $-1$ at `true`. -/
def rademacherBool (b : Bool) : ℝ :=
  cond b (-1) 1

/-- Discrete $0$–$1$ metric $\mathcal{D}(x, y) = \mathbf{1}_{x \ne y}$ on `Bool`. -/
def boolMetric (x y : Bool) : ℝ :=
  if x = y then 0 else 1

lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ x, f x ∂uniformBoolMeasure = (f false + f true) / 2 := by
  have h1 : uniformBoolMeasure {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [uniformBoolMeasure, uniformBoolPMF,
      PMF.toMeasure_ofFintype_apply _ {false} (MeasurableSet.singleton false),
      tsum_fintype, Fintype.sum_bool]
    simp
  have h2 : uniformBoolMeasure {true} = (2 : ℝ≥0∞)⁻¹ := by
    rw [uniformBoolMeasure, uniformBoolPMF,
      PMF.toMeasure_ofFintype_apply _ {true} (MeasurableSet.singleton true),
      tsum_fintype, Fintype.sum_bool]
    simp
  have : IsProbabilityMeasure uniformBoolMeasure := instIsProbabilityMeasureUniformBool
  rw [integral_fintype, Fintype.sum_bool]
  · simp only [Measure.real, h1, h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  · exact Integrable.of_finite

lemma integral_diagBoolMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂diagBoolMeasure = (f (false, false) + f (true, true)) / 2 := by
  have hmap : diagBoolMeasure = uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) :=
    (PMF.toMeasure_map (p := uniformBoolPMF) (f := fun b : Bool ↦ (b, b))
      Measurable.of_discrete).symm
  rw [hmap, integral_map Measurable.of_discrete.aemeasurable
    (Integrable.of_finite.aestronglyMeasurable), integral_uniformBoolMeasure]

lemma markovOpFun_uniformBoolKernel (f : Bool → ℝ) (x : Bool) :
    markovOpFun uniformBoolKernel f x = (f false + f true) / 2 := by
  rw [markovOpFun_def, uniformBoolKernel, Kernel.const_apply, integral_uniformBoolMeasure]

lemma invariant_uniformBoolKernel :
    uniformBoolKernel.Invariant uniformBoolMeasure := by
  ext s hs
  have hft : uniformBoolMeasure {false, true} = 1 := by
    simpa using (measure_univ (μ := uniformBoolMeasure))
  rw [Measure.bind_apply hs uniformBoolKernel.aemeasurable]
  simp [uniformBoolKernel, Kernel.const_apply, lintegral_const, hft]

lemma invariant_diagBoolKernel :
    diagBoolKernel.Invariant diagBoolMeasure := by
  ext s hs
  have hft : diagBoolMeasure univ = 1 := measure_univ
  rw [Measure.bind_apply hs diagBoolKernel.aemeasurable]
  simp only [diagBoolKernel, Kernel.const_apply, lintegral_const, hft, mul_one]

lemma isKernelCoupling_diagBoolKernel :
    IsKernelCoupling diagBoolKernel uniformBoolKernel uniformBoolKernel := by
  rw [isKernelCoupling_iff]
  intro x xbar
  have hmap : diagBoolMeasure = uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) :=
    (PMF.toMeasure_map (p := uniformBoolPMF) (f := fun b : Bool ↦ (b, b))
      Measurable.of_discrete).symm
  simp only [diagBoolKernel, uniformBoolKernel, Kernel.const_apply, hmap]
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst Measurable.of_discrete]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete]
    exact Measure.map_id

lemma doeblin_uniformBoolKernel :
    IsDoeblinMinorized uniformBoolKernel ((1 : ℝ) / 2) uniformBoolMeasure := by
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, instIsProbabilityMeasureUniformBool, fun _ B _ ↦ ?_⟩
  simp only [uniformBoolKernel, Kernel.const_apply]
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (by norm_num))

lemma drift_uniformBoolKernel :
    SatisfiesUnivariateDrift uniformBoolKernel Set.univ (fun _ : Bool ↦ (1 : ℝ))
      ((1 : ℝ) / 2) 1 := by
  refine ⟨by norm_num, by norm_num, zero_le_one, measurable_const, fun _ ↦ le_rfl,
    fun _ ↦ Integrable.of_finite, fun x _ ↦ ?_, fun _ hx ↦ (hx (Set.mem_univ _)).elim⟩
  have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
  rw [uniformBoolKernel, Kernel.const_apply, integral_const, huniv, one_smul]
  norm_num

lemma integral_rademacherBool :
    ∫ x, rademacherBool x ∂uniformBoolMeasure = 0 := by
  rw [integral_uniformBoolMeasure]
  norm_num [rademacherBool]

lemma pow_uniformBoolKernel_apply (n : ℕ) (x : Bool) :
    (uniformBoolKernel ^ (n + 1)) x = uniformBoolMeasure := by
  have hpow : uniformBoolKernel ^ (n + 1) = (uniformBoolKernel ^ n) ∘ₖ uniformBoolKernel := by
    simpa only [pow_one] using Kernel.pow_add uniformBoolKernel n 1
  have hinv := invariant_uniformBoolKernel.pow n
  rw [hpow, Kernel.comp_apply, uniformBoolKernel, Kernel.const_apply]
  exact hinv.def

lemma poissonSol_rademacherBool (x : Bool) :
    poissonSol uniformBoolKernel uniformBoolMeasure rademacherBool x = rademacherBool x := by
  rw [poissonSol_def, integral_rademacherBool]
  have h0 : markovOpFun (uniformBoolKernel ^ 0) rademacherBool x - 0 = rademacherBool x := by
    rw [markovOpFun_def, pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ x Measurable.of_discrete.stronglyMeasurable, sub_zero]
  have hsucc : ∀ n : ℕ, markovOpFun (uniformBoolKernel ^ (n + 1)) rademacherBool x - 0 = 0 := by
    intro n
    rw [markovOpFun_def, pow_uniformBoolKernel_apply, integral_rademacherBool, sub_self]
  have hsum : Summable (fun n : ℕ ↦ markovOpFun (uniformBoolKernel ^ n) rademacherBool x - 0) := by
    rw [← summable_nat_add_iff 1]
    simp [hsucc]
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0]
  simp [hsucc]

lemma poissonSol_zero_fn (x : Bool) :
    poissonSol uniformBoolKernel uniformBoolMeasure (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [poissonSol_def, markovOpFun_def]

lemma boolMetric_nonneg (x y : Bool) : 0 ≤ boolMetric x y := by
  dsimp [boolMetric]; split_ifs <;> norm_num

lemma boolMetric_symm (x y : Bool) : boolMetric y x ≤ boolMetric x y := by
  dsimp [boolMetric]; split_ifs with h1 h2 <;> simp_all

lemma integral_boolMetric_sq_diag :
    ∫ p : Bool × Bool, (boolMetric p.1 p.2) ^ 2 ∂diagBoolMeasure = 0 := by
  rw [integral_diagBoolMeasure]
  simp [boolMetric]

private lemma abs_arctan_le_two (θ : ℝ) : |Real.arctan θ| ≤ 2 := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan θ, Real.pi_le_four]
  · linarith [Real.arctan_lt_pi_div_two θ, Real.pi_le_four]

private lemma abs_arctan_sub_le (θ θ' : ℝ) : |Real.arctan θ - Real.arctan θ'| ≤ |θ - θ'| := by
  have hderiv : ∀ x : ℝ, x ∈ Set.univ → HasDerivAt Real.arctan ((1 + x ^ 2)⁻¹) x :=
    fun x _ ↦ Real.hasDerivAt_arctan' x
  have hnorm : ∀ x : ℝ, x ∈ Set.univ → ‖(1 + x ^ 2)⁻¹‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hnorm convex_univ trivial trivial

private lemma deriv_const_mul_arctan (c θ : ℝ) :
    deriv (fun t ↦ c * Real.arctan t) θ = c * (1 + θ ^ 2)⁻¹ :=
  ((Real.hasDerivAt_arctan' θ).const_mul c).deriv

private lemma deriv_const_mul_arctan_add (c d θ : ℝ) :
    deriv (fun t ↦ c * Real.arctan t + d) θ = c * (1 + θ ^ 2)⁻¹ :=
  (((Real.hasDerivAt_arctan' θ).const_mul c).add_const d).deriv

private lemma abs_inv_one_add_sq_sub_le (θ θ' : ℝ) :
    |(1 + θ ^ 2)⁻¹ - (1 + θ' ^ 2)⁻¹| ≤ 2 * |θ - θ'| := by
  have hpos1 : 0 < 1 + θ ^ 2 := by positivity
  have hpos2 : 0 < 1 + θ' ^ 2 := by positivity
  have hid : (1 + θ ^ 2)⁻¹ - (1 + θ' ^ 2)⁻¹ =
      ((θ' - θ) * (θ + θ')) / ((1 + θ ^ 2) * (1 + θ' ^ 2)) := by
    field_simp [hpos1.ne', hpos2.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hpos1 hpos2), abs_sub_comm θ' θ,
    div_le_iff₀ (mul_pos hpos1 hpos2)]
  have ha : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (|θ| - 1), sq_abs θ]
  have hb : |θ'| ≤ 1 + θ' ^ 2 := by nlinarith [sq_nonneg (|θ'| - 1), sq_abs θ']
  have h1 : 1 ≤ 1 + θ ^ 2 := by linarith [sq_nonneg θ]
  have h2 : 1 ≤ 1 + θ' ^ 2 := by linarith [sq_nonneg θ']
  have hnum : |θ + θ'| ≤ 2 * ((1 + θ ^ 2) * (1 + θ' ^ 2)) :=
    calc |θ + θ'| ≤ |θ| + |θ'| := abs_add_le _ _
      _ ≤ (1 + θ ^ 2) + (1 + θ' ^ 2) := add_le_add ha hb
      _ ≤ (1 + θ ^ 2) * (1 + θ' ^ 2) + (1 + θ ^ 2) * (1 + θ' ^ 2) :=
          add_le_add (le_mul_of_one_le_right (by linarith) h2)
            (le_mul_of_one_le_left (by linarith) h1)
      _ = 2 * ((1 + θ ^ 2) * (1 + θ' ^ 2)) := by ring
  calc |θ - θ'| * |θ + θ'| ≤ |θ - θ'| * (2 * ((1 + θ ^ 2) * (1 + θ' ^ 2))) :=
        mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
    _ = 2 * |θ - θ'| * ((1 + θ ^ 2) * (1 + θ' ^ 2)) := by ring

/-- Concrete two-state multilevel MSA model template with drift
$H_l(\theta, x) = s_l \arctan \theta + s(x)$ and $H(\theta, x) = s_\infty \arctan \theta + s(x)$
on `Bool`. -/
def arctanBoolModel (sExact : ℝ) (sLevel : ℕ → ℝ) : MultilevelMSAModel Bool where
  refMeasure := Measure.count
  K := fun _ ↦ uniformBoolKernel
  KLevel := fun _ _ ↦ uniformBoolKernel
  pi := fun _ ↦ uniformBoolMeasure
  piLevel := fun _ _ ↦ uniformBoolMeasure
  piDens := fun _ _ ↦ 1 / 2
  piLevelDens := fun _ _ _ ↦ 1 / 2
  H := fun θ x ↦ sExact * Real.arctan θ + rademacherBool x
  HLevel := fun θ l x ↦ sLevel l * Real.arctan θ + rademacherBool x
  KCoupled := fun _ _ ↦ diagBoolKernel
  piCoupled := fun _ _ ↦ diagBoolMeasure

/-- Proof that `arctanBoolModel sExact sLevel` satisfies all standing assumptions `(A1)(1)–(14)`
whenever $|s_\infty| \le 2$, $|s_l| \le 2$, and $|s_l - s_\infty| \le \Delta_l$. -/
def assumptionsA1_arctanBoolModel
    {sExact : ℝ} {sLevel : ℕ → ℝ}
    (hs_exact : |sExact| ≤ 2)
    (hs_bound : ∀ l, |sLevel l| ≤ 2)
    (hs_conv : ∀ l, |sLevel l - sExact| ≤ dyadicStep l) :
    AssumptionsA1 (arctanBoolModel sExact sLevel) where
  isMarkovKernel_K := fun _ ↦ instIsMarkovKernelUniformBool
  isMarkovKernel_KLevel := fun _ _ ↦ instIsMarkovKernelUniformBool
  isProbabilityMeasure_pi := fun _ ↦ instIsProbabilityMeasureUniformBool
  isProbabilityMeasure_piLevel := fun _ _ ↦ instIsProbabilityMeasureUniformBool
  invariant_K := fun _ ↦ invariant_uniformBoolKernel
  invariant_KLevel := fun _ _ ↦ invariant_uniformBoolKernel
  isMarkovKernel_KCoupled := fun _ _ _ ↦ instIsMarkovKernelDiagBool
  isProbabilityMeasure_piCoupled := fun _ _ _ ↦ instIsProbabilityMeasureDiagBool
  isKernelCoupling_KCoupled := fun _ _ _ ↦ isKernelCoupling_diagBoolKernel
  invariant_KCoupled := fun _ _ _ ↦ invariant_diagBoolKernel
  measurable_H := fun _ ↦ Measurable.of_discrete
  measurable_HLevel := fun _ _ ↦ Measurable.of_discrete
  C_level := Set.univ
  measurableSet_C_level := MeasurableSet.univ
  eps_level := 1 / 2
  eps_level_pos := by norm_num
  eps_level_lt_one := by norm_num
  nu_level := fun _ _ ↦ uniformBoolMeasure
  doeblin_level := fun _ _ ↦ doeblin_uniformBoolKernel
  c_nu_level := 1
  c_nu_level_pos := zero_lt_one
  nu_level_C_ge := fun _ _ ↦ by
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    rw [huniv]
  V_level := fun _ _ _ ↦ 1
  lam_level := 1 / 2
  b_level := 1
  drift_level := fun _ _ ↦ drift_uniformBoolKernel
  C_exact := Set.univ
  measurableSet_C_exact := MeasurableSet.univ
  eps_exact := 1 / 2
  eps_exact_pos := by norm_num
  eps_exact_lt_one := by norm_num
  nu_exact := fun _ ↦ uniformBoolMeasure
  doeblin_exact := fun _ ↦ doeblin_uniformBoolKernel
  c_nu_exact := 1
  c_nu_exact_pos := zero_lt_one
  nu_exact_C_ge := fun _ ↦ by
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    rw [huniv]
  V_exact := fun _ _ ↦ 1
  lam_exact := 1 / 2
  b_exact := 1
  drift_exact := fun _ ↦ drift_uniformBoolKernel
  C5 := 5
  C5_pos := by norm_num
  V_level_le_V_exact := fun _ _ _ ↦ by norm_num
  V_prev_le_V_level := fun _ _ _ _ ↦ by norm_num
  H_zero_bound := fun θ x ↦ by
    dsimp [arctanBoolModel]
    rw [Real.sqrt_one, mul_one]
    have hrad : |rademacherBool x| ≤ 1 := by cases x <;> norm_num [rademacherBool]
    calc |sLevel 0 * Real.arctan θ + rademacherBool x|
        ≤ |sLevel 0 * Real.arctan θ| + |rademacherBool x| := abs_add_le _ _
      _ = |sLevel 0| * |Real.arctan θ| + |rademacherBool x| := by rw [abs_mul]
      _ ≤ 2 * 2 + 1 := add_le_add (mul_le_mul (hs_bound 0) (abs_arctan_le_two θ)
          (abs_nonneg _) (by norm_num)) hrad
      _ = 5 := by norm_num
  H_level_bound := fun θ l x _ ↦ by
    dsimp [arctanBoolModel]
    rw [Real.sqrt_one, mul_one]
    have hrad : |rademacherBool x| ≤ 1 := by cases x <;> norm_num [rademacherBool]
    calc |sLevel l * Real.arctan θ + rademacherBool x|
        ≤ |sLevel l * Real.arctan θ| + |rademacherBool x| := abs_add_le _ _
      _ = |sLevel l| * |Real.arctan θ| + |rademacherBool x| := by rw [abs_mul]
      _ ≤ 2 * 2 + 1 := add_le_add (mul_le_mul (hs_bound l) (abs_arctan_le_two θ)
          (abs_nonneg _) (by norm_num)) hrad
      _ = 5 := by norm_num
  dH_level_bound := fun θ l x ↦ by
    dsimp [arctanBoolModel]
    have hpos : (0 : ℝ) < 1 + θ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg θ)
    rw [deriv_const_mul_arctan_add, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc |sLevel l| * (1 + θ ^ 2)⁻¹ ≤ 2 * 1 :=
          mul_le_mul (hs_bound l) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg θ]))
            (inv_nonneg.mpr hpos.le) (by norm_num)
      _ ≤ 5 := by norm_num
  beta := 1
  beta_pos := zero_lt_one
  C6 := fun _ ↦ 1
  C6_pos := fun _ _ ↦ zero_lt_one
  kernel_level_conv := fun r _ θ l _ ↦ by
    dsimp [arctanBoolModel]
    rw [kernelWeightedNorm_def]
    have h0 : (fun x : Bool ↦ weightedTVDist (fun _ ↦ (1 : ℝ) ^ r)
        (uniformBoolKernel x) (uniformBoolKernel x) / (1 : ℝ) ^ r) = fun _ ↦ 0 := by
      ext x; simp
    rw [h0, ciSup_const, Real.rpow_one, one_mul]
    exact (dyadicStep_pos l).le
  C7 := fun _ ↦ 1
  C7_pos := fun _ _ ↦ zero_lt_one
  pi_level_conv := fun r _ θ l ↦ by
    dsimp [arctanBoolModel]
    simp only [weightedTVDist_self, Real.rpow_one, one_mul]
    exact (dyadicStep_pos l).le
  C8 := fun _ ↦ 6
  C8_pos := fun _ _ ↦ by norm_num
  pi_H_conv := fun r _ θ l _ ↦ by
    dsimp [arctanBoolModel]
    have hsub : (fun x ↦ (sLevel l * Real.arctan θ + rademacherBool x) -
        (sExact * Real.arctan θ + rademacherBool x)) =
        fun _ ↦ (sLevel l - sExact) * Real.arctan θ := by ext x; ring
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    rw [hsub, integral_const, huniv, one_smul, Real.rpow_one, abs_mul]
    calc |sLevel l - sExact| * |Real.arctan θ|
        ≤ dyadicStep l * 2 := mul_le_mul (hs_conv l) (abs_arctan_le_two θ) (abs_nonneg _)
          (dyadicStep_pos l).le
      _ ≤ 6 * dyadicStep l := by linarith [dyadicStep_pos l]
  K_H_diff_conv := fun r _ θ l _ ↦ by
    dsimp [arctanBoolModel]
    rw [weightedSupNorm_def]
    have hfun : (fun x : Bool ↦ |markovOpFun uniformBoolKernel
        (fun y ↦ (sLevel l * Real.arctan θ + rademacherBool y) -
          (sLevel (l - 1) * Real.arctan θ + rademacherBool y)) x| / (1 : ℝ) ^ r) =
        fun _ ↦ |(sLevel l - sLevel (l - 1)) * Real.arctan θ| := by
      ext x
      rw [markovOpFun_uniformBoolKernel]
      simp only [Real.one_rpow, div_one]
      congr 1; ring
    rw [hfun, ciSup_const, Real.rpow_one, abs_mul]
    have hdiff_s : |sLevel l - sLevel (l - 1)| ≤ 3 * dyadicStep l := by
      have hstep_prev : dyadicStep (l - 1) = 2 * dyadicStep l := by
        rw [dyadicStep_def, dyadicStep_def]
        have hexp : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
        rw [hexp, zpow_add₀ (by norm_num), zpow_one]
      calc |sLevel l - sLevel (l - 1)|
          = |(sLevel l - sExact) - (sLevel (l - 1) - sExact)| := by ring_nf
        _ ≤ |sLevel l - sExact| + |sLevel (l - 1) - sExact| := abs_sub _ _
        _ ≤ dyadicStep l + dyadicStep (l - 1) := add_le_add (hs_conv l) (hs_conv (l - 1))
        _ = 3 * dyadicStep l := by linarith
    calc |sLevel l - sLevel (l - 1)| * |Real.arctan θ|
        ≤ (3 * dyadicStep l) * 2 := mul_le_mul hdiff_s (abs_arctan_le_two θ) (abs_nonneg _)
          (mul_nonneg (by norm_num) (dyadicStep_pos l).le)
      _ = 6 * dyadicStep l := by ring
  pi_dH_conv := fun r _ θ l _ ↦ by
    dsimp [arctanBoolModel]
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    have hpos : (0 : ℝ) < 1 + θ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg θ)
    simp_rw [deriv_const_mul_arctan_add, integral_sub (integrable_const _) (integrable_const _),
      integral_const, huniv, one_smul]
    rw [Real.rpow_one, ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc |sLevel l - sExact| * (1 + θ ^ 2)⁻¹
        ≤ dyadicStep l * 1 :=
          mul_le_mul (hs_conv l) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg θ]))
            (inv_nonneg.mpr hpos.le) (dyadicStep_pos l).le
      _ ≤ 6 * dyadicStep l := by linarith [dyadicStep_pos l]
  C9 := 1
  C9_pos := zero_lt_one
  dpi_H_conv := fun θ l _ ↦ by
    dsimp [arctanBoolModel]
    simp only [deriv_const', zero_mul, sub_self, integral_zero, abs_zero, Real.rpow_one, one_mul]
    exact (dyadicStep_pos l).le
  deriv_h_eq := fun θ ↦ by
    dsimp [arctanBoolModel]
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    have hh : (fun t ↦ ∫ x, (sExact * Real.arctan t + rademacherBool x) ∂uniformBoolMeasure) =
        fun t ↦ sExact * Real.arctan t := by
      ext t
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
        huniv, one_smul, integral_rademacherBool, add_zero]
    have hhd :
        deriv (fun t ↦
            ∫ x, (sExact * Real.arctan t + rademacherBool x) ∂uniformBoolMeasure) θ =
        deriv (fun t ↦ sExact * Real.arctan t) θ := congrFun (congrArg deriv hh) θ
    rw [hhd, deriv_const_mul_arctan]
    simp only [deriv_const_mul_arctan_add, deriv_const', zero_mul, integral_zero, add_zero,
      integral_const, huniv, one_smul]
  deriv_hLevel_eq := fun θ l ↦ by
    dsimp [arctanBoolModel]
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    have hhl : (fun t ↦ ∫ x, (sLevel l * Real.arctan t + rademacherBool x) ∂uniformBoolMeasure) =
        fun t ↦ sLevel l * Real.arctan t := by
      ext t
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
        huniv, one_smul, integral_rademacherBool, add_zero]
    have hhld :
        deriv (fun t ↦
            ∫ x, (sLevel l * Real.arctan t + rademacherBool x) ∂uniformBoolMeasure) θ =
        deriv (fun t ↦ sLevel l * Real.arctan t) θ := congrFun (congrArg deriv hhl) θ
    rw [hhld, deriv_const_mul_arctan]
    simp only [deriv_const_mul_arctan_add, deriv_const', zero_mul, integral_zero, add_zero,
      integral_const, huniv, one_smul]
  zeta := 1
  zeta_mem := ⟨by norm_num, le_rfl⟩
  C10 := 4
  C10_pos := by norm_num
  dpi_H_holder := fun θ θ' ↦ by
    dsimp [arctanBoolModel]
    simp only [deriv_const', zero_mul, sub_self, integral_zero, abs_zero, Real.rpow_one]
    positivity
  dH_pi_holder := fun θ θ' ↦ by
    dsimp [arctanBoolModel]
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    simp_rw [deriv_const_mul_arctan_add, integral_const, huniv, one_smul]
    rw [Real.rpow_one, ← mul_sub, abs_mul]
    calc |sExact| * |(1 + θ ^ 2)⁻¹ - (1 + θ' ^ 2)⁻¹|
        ≤ 2 * (2 * |θ - θ'|) :=
          mul_le_mul hs_exact (abs_inv_one_add_sq_sub_le θ θ') (abs_nonneg _) (by norm_num)
      _ = 4 * |θ - θ'| := by ring
  C11 := 2
  C11_pos := by norm_num
  H_level_holder := fun θ θ' l x ↦ by
    dsimp [arctanBoolModel]
    have hsub : (sLevel l * Real.arctan θ + rademacherBool x) -
        (sLevel l * Real.arctan θ' + rademacherBool x) =
        sLevel l * (Real.arctan θ - Real.arctan θ') := by ring
    rw [hsub, abs_mul, Real.rpow_one]
    exact mul_le_mul (hs_bound l) (abs_arctan_sub_le θ θ') (abs_nonneg _) (by norm_num)
  C12 := fun _ ↦ 1
  C12_pos := fun _ _ ↦ zero_lt_one
  pi_level_holder := fun r _ θ θ' l ↦ by
    dsimp [arctanBoolModel]
    simp only [weightedTVDist_self, Real.rpow_one, one_mul]
    exact abs_nonneg _
  kernel_level_holder := fun r _ θ θ' l ↦ by
    dsimp [arctanBoolModel]
    rw [kernelWeightedNorm_def]
    have h0 : (fun x : Bool ↦ weightedTVDist (fun _ ↦ (1 : ℝ) ^ r)
        (uniformBoolKernel x) (uniformBoolKernel x) / (1 : ℝ) ^ r) = fun _ ↦ 0 := by
      ext x; simp
    rw [h0, ciSup_const, Real.rpow_one, one_mul]
    exact abs_nonneg _
  D := boolMetric
  D_nonneg := boolMetric_nonneg
  measurable_D_sq := Measurable.of_discrete
  C13 := fun _ ↦ 1
  C13_pos := fun _ _ ↦ zero_lt_one
  kernel_D_lip := fun r _ θ l x y f _ _ ↦ by
    dsimp [arctanBoolModel]
    simp only [uniformBoolKernel, Kernel.const_apply, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (boolMetric_nonneg x y)
  C14 := 2
  C14_pos := by norm_num
  H_level_D_lip := fun θ l x y ↦ by
    dsimp [arctanBoolModel]
    have hsub : (sLevel l * Real.arctan θ + rademacherBool x) -
        (sLevel l * Real.arctan θ + rademacherBool y) =
        rademacherBool x - rademacherBool y := by ring
    rw [hsub]
    cases x <;> cases y <;> norm_num [rademacherBool, boolMetric]

/-! ### 1. Joint Non-Vacuity Model with Uniformly Non-Degenerate Derivative -/

/-- Non-degenerate multilevel MSA model with $h_l(\theta) = -(1 + 2^{-l}) \arctan \theta$ and
$h(\theta) = -\arctan \theta$, having unique root $\theta_l^\star = \theta^\star = 0$ and
uniformly non-degenerate slope $\partial_\theta h_l(0) = -(1 + 2^{-l}) \le -1$. -/
def uniformSlopeModel : MultilevelMSAModel Bool :=
  arctanBoolModel (-1) (fun l ↦ -(1 + dyadicStep l))

/-- Complete witness that `uniformSlopeModel` satisfies all standing assumptions `(A1)(1)–(14)`. -/
def uniformSlopeModel_assumptionsA1 : AssumptionsA1 uniformSlopeModel :=
  assumptionsA1_arctanBoolModel (by norm_num)
    (fun l ↦ by
      rw [abs_neg, abs_of_pos (by linarith [dyadicStep_pos l])]
      linarith [dyadicStep_le_one l])
    (fun l ↦ by
      have heq : -(1 + dyadicStep l) - (-1) = -dyadicStep l := by ring
      rw [heq, abs_neg, abs_of_pos (dyadicStep_pos l)])

/-- Joint non-vacuity check: `uniformSlopeModel` simultaneously inhabits `AssumptionsA1` (via
`uniformSlopeModel_assumptionsA1`), the uniform derivative non-degeneracy hypothesis
`|∂_θ h_l(0)| ≥ 1`, the level-difference rate `|H_{0, l} - H_{0, l-1}| ≤ 0 · Δ_l^1`, and all
auxiliary hypotheses of Theorem 4.1 (`asymptoticVariance_le`), yielding $\Sigma_{(0, 0), l} > 0$
at every level $l \ge 1$. -/
theorem uniformSlopeModel_joint_nonvacuous :
    (∀ l : ℕ, 1 ≤ |deriv (fun t ↦ uniformSlopeModel.hLevel t l) 0|) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ x : Bool,
      |uniformSlopeModel.HLevel 0 l x - uniformSlopeModel.HLevel 0 (l - 1) x| ≤
        0 * (dyadicStep l) ^ uniformSlopeModel_assumptionsA1.beta *
          (uniformSlopeModel_assumptionsA1.V_level 0 (l - 1) x) ^ ((1 : ℝ) / 2)) ∧
    (∀ l : ℕ, 1 ≤ l →
      0 < asymptoticVariance
        (deriv (fun t ↦ uniformSlopeModel.hLevel t l) 0)
        (deriv (fun t ↦ uniformSlopeModel.hLevel t (l - 1)) 0)
        (uniformSlopeModel.KLevel 0 l)
        (uniformSlopeModel.KLevel 0 (l - 1))
        (uniformSlopeModel.piCoupled (0, 0) l)
        (poissonSol (uniformSlopeModel.KLevel 0 l) (uniformSlopeModel.piLevel 0 l)
          (uniformSlopeModel.HLevel 0 l))
        (poissonSol (uniformSlopeModel.KLevel 0 (l - 1))
          (uniformSlopeModel.piLevel 0 (l - 1))
          (uniformSlopeModel.HLevel 0 (l - 1)))) := by
  have hderiv0 : ∀ k : ℕ,
      deriv (fun t ↦ uniformSlopeModel.hLevel t k) 0 = -(1 + dyadicStep k) := by
    intro k
    have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
    rw [uniformSlopeModel_assumptionsA1.deriv_hLevel_eq 0 k]
    dsimp [uniformSlopeModel, arctanBoolModel, uniformSlopeModel_assumptionsA1,
      assumptionsA1_arctanBoolModel]
    simp only [deriv_const_mul_arctan_add, deriv_const', zero_mul, integral_zero, add_zero,
      integral_const, huniv, one_smul]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro l
    rw [hderiv0 l, abs_neg, abs_of_pos (by linarith [dyadicStep_pos l])]
    linarith [dyadicStep_pos l]
  · intro l _ x
    simp [uniformSlopeModel, arctanBoolModel]
  · intro l hl
    have hH1 : poissonSol (uniformSlopeModel.KLevel 0 l) (uniformSlopeModel.piLevel 0 l)
        (uniformSlopeModel.HLevel 0 l) = rademacherBool := by
      ext x
      dsimp [uniformSlopeModel, arctanBoolModel]
      simp only [Real.arctan_zero, mul_zero, zero_add]
      exact poissonSol_rademacherBool x
    have hH2 : poissonSol (uniformSlopeModel.KLevel 0 (l - 1))
        (uniformSlopeModel.piLevel 0 (l - 1)) (uniformSlopeModel.HLevel 0 (l - 1)) =
        rademacherBool := by
      ext x
      dsimp [uniformSlopeModel, arctanBoolModel]
      simp only [Real.arctan_zero, mul_zero, zero_add]
      exact poissonSol_rademacherBool x
    have hKH1 : markovOpFun (uniformSlopeModel.KLevel 0 l) rademacherBool = fun _ ↦ 0 := by
      ext x; rw [uniformSlopeModel, arctanBoolModel, markovOpFun_uniformBoolKernel]
      norm_num [rademacherBool]
    have hKH2 : markovOpFun (uniformSlopeModel.KLevel 0 (l - 1)) rademacherBool = fun _ ↦ 0 := by
      ext x; rw [uniformSlopeModel, arctanBoolModel, markovOpFun_uniformBoolKernel]
      norm_num [rademacherBool]
    rw [hderiv0 l, hderiv0 (l - 1), hH1, hH2, asymptoticVariance_def, hKH1, hKH2]
    have hpi : uniformSlopeModel.piCoupled (0, 0) l = diagBoolMeasure := rfl
    rw [hpi]
    have hI :
        ∫ p : Bool × Bool, ((rademacherBool p.1) ^ 2 - (0 : ℝ) ^ 2) ∂diagBoolMeasure = 1 := by
      rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
    have hI2 :
        ∫ p : Bool × Bool, ((rademacherBool p.2) ^ 2 - (0 : ℝ) ^ 2) ∂diagBoolMeasure = 1 := by
      rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
    have hIc : ∫ p : Bool × Bool,
        (rademacherBool p.1 * rademacherBool p.2 - 0 * 0) ∂diagBoolMeasure = 1 := by
      rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
    rw [hI, hI2, hIc]
    have hstep_prev : dyadicStep (l - 1) = 2 * dyadicStep l := by
      rw [dyadicStep_def, dyadicStep_def]
      have hexp : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_one]
    set d := dyadicStep l
    have hd0 : 0 < d := dyadicStep_pos l
    rw [hstep_prev]
    have hsum : -(1 + d) + -(1 + 2 * d) = -(2 + 3 * d) := by ring
    rw [hsum]
    have h1 : 0 < 2 * (1 + d) := by linarith
    have h2 : 0 < 2 * (1 + 2 * d) := by linarith
    have h3 : 0 < 2 + 3 * d := by linarith
    have hid : -((2 * -(1 + d))⁻¹) * 1 - (2 * -(1 + 2 * d))⁻¹ * 1 +
        2 * (-(2 + 3 * d))⁻¹ * 1 =
        (d ^ 2) / (2 * (1 + d) * (1 + 2 * d) * (2 + 3 * d)) := by
      field_simp [h1.ne', h2.ne', h3.ne']; ring
    rw [hid]
    positivity

/-! ### 2. Counterexamples for Lemma A.2 and Theorem 4.1 (`README.md#formalization-notes`) -/

/-- Multilevel MSA model satisfying all assumptions `(A1)(1)–(14)` with $h_l(\theta) =
-2^{-l} \arctan \theta$ ($\theta_l^\star = 0$, $\partial_\theta h_l(0) = -2^{-l} < 0$), where the
derivative slope vanishes at rate $\Delta_l = 2^{-l}$ as $l \to \infty$. -/
def vanishingSlopeModel : MultilevelMSAModel Bool :=
  arctanBoolModel 0 (fun l ↦ -dyadicStep l)

/-- Complete witness that `vanishingSlopeModel` satisfies all standing assumptions `(A1)(1)–(14)`.
-/
def vanishingSlopeModel_assumptionsA1 : AssumptionsA1 vanishingSlopeModel :=
  assumptionsA1_arctanBoolModel (by norm_num)
    (fun l ↦ by
      rw [abs_neg, abs_of_pos (dyadicStep_pos l)]
      linarith [dyadicStep_le_one l])
    (fun l ↦ by
      rw [sub_zero, abs_neg, abs_of_pos (dyadicStep_pos l)])

private lemma vanishingSlopeModel_V_level (θ : ℝ) (l : ℕ) (x : Bool) :
    vanishingSlopeModel_assumptionsA1.V_level θ l x = 1 := rfl

private lemma vanishingSlopeModel_beta :
    vanishingSlopeModel_assumptionsA1.beta = 1 := rfl

private lemma vanishingSlopeModel_zeta :
    vanishingSlopeModel_assumptionsA1.zeta = 1 := rfl

private lemma vanishingSlopeModel_D (x y : Bool) :
    vanishingSlopeModel_assumptionsA1.D x y = boolMetric x y := rfl

/-- **Counterexample to the literal statement of Lemma A.2 (`\label{lem:pois_perturb}`,
`main.tex:927–950`) without an $O(\Delta_l^\beta)$ condition on
$|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}$ (`README.md#formalization-notes`
Item 1)**:
on `vanishingSlopeModel` (which satisfies `(A1)(1)–(14)` via `vanishingSlopeModel_assumptionsA1`),
taking $r = 1$, $\theta = 0$, $\varphi_{\theta, l} = s$ (Rademacher), and
$\varphi_{\theta, l-1} = 0$ gives $|\varphi_{\theta, l-1}| = 0$,
$|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}} = 1$, and
$K_\theta(\varphi_{\theta, l} - \varphi_{\theta, l-1}) = 0$, yet
$|\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}|_{V_{\theta, l}} = 1$ for all
$l \ge 1$, contradicting any bound $C((0 + 1)\Delta_l^1 + 0) = C 2^{-l}$. -/
theorem lemmaA2_counterexample :
    ¬ ∃ C > 0, ∀ (θ : ℝ) (l : ℕ) (φ_fine φ_coarse : Bool → ℝ) (Mφ Δφ K_diff : ℝ),
      0 ≤ Mφ → 0 ≤ Δφ → 0 ≤ K_diff →
      (∀ x, |φ_coarse x| ≤
        Mφ * (vanishingSlopeModel_assumptionsA1.V_level θ (l - 1) x) ^ (1 : ℝ)) →
      (∀ x, |φ_fine x - φ_coarse x| ≤
        Δφ * (vanishingSlopeModel_assumptionsA1.V_level θ (l - 1) x) ^ (1 : ℝ)) →
      (∀ x, |markovOpFun (vanishingSlopeModel.K θ) (fun y ↦ φ_fine y - φ_coarse y) x| ≤
        K_diff * (vanishingSlopeModel_assumptionsA1.V_level θ (l - 1) x) ^ (1 : ℝ)) →
      1 ≤ l →
      ∀ x, |poissonSol (vanishingSlopeModel.KLevel θ l)
            (vanishingSlopeModel.piLevel θ l) φ_fine x -
          poissonSol (vanishingSlopeModel.KLevel θ (l - 1))
            (vanishingSlopeModel.piLevel θ (l - 1)) φ_coarse x| ≤
        C * ((Mφ + Δφ) * (dyadicStep l) ^ vanishingSlopeModel_assumptionsA1.beta + K_diff) *
          (vanishingSlopeModel_assumptionsA1.V_level θ l x) ^ (1 : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  have hCpos : (0 : ℝ) < C := hC
  obtain ⟨l, hl_pow⟩ := pow_unbounded_of_one_lt (C + 1) one_lt_two
  have hl1 : 1 ≤ l := by
    by_contra h0
    have hlz : l = 0 := by omega
    subst hlz
    rw [pow_zero] at hl_pow
    linarith
  have h := hbound 0 l rademacherBool (fun _ ↦ 0) 0 1 0
    le_rfl zero_le_one le_rfl
    (fun x ↦ by simp [vanishingSlopeModel_V_level])
    (fun x ↦ by
      simp only [sub_zero, vanishingSlopeModel_V_level, Real.rpow_one, one_mul]
      cases x <;> norm_num [rademacherBool])
    (fun x ↦ by
      simp only [sub_zero, zero_mul, vanishingSlopeModel, arctanBoolModel,
        markovOpFun_uniformBoolKernel]
      norm_num [rademacherBool])
    hl1 false
  have hLHS : poissonSol (vanishingSlopeModel.KLevel 0 l)
      (vanishingSlopeModel.piLevel 0 l) rademacherBool false -
      poissonSol (vanishingSlopeModel.KLevel 0 (l - 1))
      (vanishingSlopeModel.piLevel 0 (l - 1)) (fun _ ↦ 0) false = 1 := by
    change poissonSol uniformBoolKernel uniformBoolMeasure rademacherBool false -
      poissonSol uniformBoolKernel uniformBoolMeasure (fun _ ↦ 0) false = 1
    rw [poissonSol_rademacherBool, poissonSol_zero_fn]
    norm_num [rademacherBool]
  rw [hLHS] at h
  simp only [abs_one, zero_add, one_mul, add_zero, vanishingSlopeModel_beta,
    vanishingSlopeModel_V_level, Real.rpow_one, mul_one] at h
  rw [dyadicStep_def, zpow_neg, zpow_natCast] at h
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ l := pow_pos (by norm_num) l
  rw [← div_eq_mul_inv, le_div_iff₀ h2pos] at h
  linarith

/-- **Counterexample to the literal statement of Theorem 4.1 (`\label{theo:main}`,
`main.tex:687–705`) without a uniform derivative lower bound
$|\partial_\theta h_l(\theta_l^\star)| \ge c_h > 0$ (`README.md#formalization-notes` Item 2)**:
on `vanishingSlopeModel` (which satisfies `(A1)(1)–(14)` via `vanishingSlopeModel_assumptionsA1`
with $\beta = \zeta = 1$, $\theta_l^\star = 0$, $\partial_\theta h_l(0) = -2^{-l} < 0$, and
$\check{\pi}(\mathcal{D}^2) = 0$), the asymptotic variance equals
$\Sigma_{(0, 0), l} = \frac{1}{12} 2^l \to +\infty$, whereas the literal right-hand side of
Theorem 4.1 evaluates to $C \cdot \frac{1}{3} 2^l \cdot 1 \cdot (2^{-l} + 0 + 0) = C / 3 = O(1)$.
-/
theorem theorem41_counterexample :
    ¬ ∃ C > 0, ∀ l : ℕ, 1 ≤ l →
      let a : ℝ := deriv (fun t ↦ vanishingSlopeModel.hLevel t l) 0
      let b : ℝ := deriv (fun t ↦ vanishingSlopeModel.hLevel t (l - 1)) 0
      let πc : Measure (Bool × Bool) := vanishingSlopeModel.piCoupled (0, 0) l
      let Hhat_fine : Bool → ℝ := poissonSol (vanishingSlopeModel.KLevel 0 l)
        (vanishingSlopeModel.piLevel 0 l) (vanishingSlopeModel.HLevel 0 l)
      let Hhat_coarse : Bool → ℝ := poissonSol (vanishingSlopeModel.KLevel 0 (l - 1))
        (vanishingSlopeModel.piLevel 0 (l - 1)) (vanishingSlopeModel.HLevel 0 (l - 1))
      let MV : ℝ := max
        (∫ x, vanishingSlopeModel_assumptionsA1.V_level 0 l x
          ∂(vanishingSlopeModel.piLevel 0 l))
        (∫ y, vanishingSlopeModel_assumptionsA1.V_level 0 (l - 1) y
          ∂(vanishingSlopeModel.piLevel 0 (l - 1)))
      asymptoticVariance a b (vanishingSlopeModel.KLevel 0 l)
          (vanishingSlopeModel.KLevel 0 (l - 1)) πc Hhat_fine Hhat_coarse ≤
        C * |(a + b)⁻¹| * MV *
          ((dyadicStep l) ^ vanishingSlopeModel_assumptionsA1.beta +
            |(0 : ℝ) - 0| ^ vanishingSlopeModel_assumptionsA1.zeta +
            Real.sqrt (∫ p : Bool × Bool,
              (vanishingSlopeModel_assumptionsA1.D p.1 p.2) ^ 2 ∂πc)) := by
  rintro ⟨C, hC, hbound⟩
  have hCpos : (0 : ℝ) < C := hC
  obtain ⟨l₀, hl₀_pow⟩ := pow_unbounded_of_one_lt (4 * C) one_lt_two
  set l := l₀ + 1
  have hl1 : 1 ≤ l := Nat.succ_pos l₀
  have hl_pow : 4 * C < (2 : ℝ) ^ l :=
    lt_trans hl₀_pow (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self l₀))
  have h := hbound l hl1
  dsimp only at h
  have hderiv0 : ∀ k : ℕ,
      deriv (fun t ↦ vanishingSlopeModel.hLevel t k) 0 = -dyadicStep k := by
    intro k
    have hfun : (fun t ↦ vanishingSlopeModel.hLevel t k) =
        fun t ↦ -dyadicStep k * Real.arctan t := by
      ext t
      change ∫ x, (-dyadicStep k * Real.arctan t + rademacherBool x) ∂uniformBoolMeasure =
        -dyadicStep k * Real.arctan t
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_const, probReal_univ, one_smul, integral_rademacherBool, add_zero]
    rw [hfun, deriv_const_mul_arctan]
    norm_num
  have hH1 : poissonSol (vanishingSlopeModel.KLevel 0 l) (vanishingSlopeModel.piLevel 0 l)
      (vanishingSlopeModel.HLevel 0 l) = rademacherBool := by
    ext x
    dsimp [vanishingSlopeModel, arctanBoolModel]
    simp only [Real.arctan_zero, mul_zero, zero_add]
    exact poissonSol_rademacherBool x
  have hH2 : poissonSol (vanishingSlopeModel.KLevel 0 (l - 1))
      (vanishingSlopeModel.piLevel 0 (l - 1)) (vanishingSlopeModel.HLevel 0 (l - 1)) =
      rademacherBool := by
    ext x
    dsimp [vanishingSlopeModel, arctanBoolModel]
    simp only [Real.arctan_zero, mul_zero, zero_add]
    exact poissonSol_rademacherBool x
  have hKH1 : markovOpFun (vanishingSlopeModel.KLevel 0 l) rademacherBool = fun _ ↦ 0 := by
    ext x; rw [vanishingSlopeModel, arctanBoolModel, markovOpFun_uniformBoolKernel]
    norm_num [rademacherBool]
  have hKH2 : markovOpFun (vanishingSlopeModel.KLevel 0 (l - 1)) rademacherBool = fun _ ↦ 0 := by
    ext x; rw [vanishingSlopeModel, arctanBoolModel, markovOpFun_uniformBoolKernel]
    norm_num [rademacherBool]
  rw [hderiv0 l, hderiv0 (l - 1), hH1, hH2] at h
  have huniv : uniformBoolMeasure.real univ = 1 := probReal_univ
  have hMV : max
      (∫ x, vanishingSlopeModel_assumptionsA1.V_level 0 l x ∂(vanishingSlopeModel.piLevel 0 l))
      (∫ y, vanishingSlopeModel_assumptionsA1.V_level 0 (l - 1) y
        ∂(vanishingSlopeModel.piLevel 0 (l - 1))) = 1 := by
    simp only [vanishingSlopeModel_V_level]
    change max (∫ _ : Bool, (1 : ℝ) ∂uniformBoolMeasure)
      (∫ _ : Bool, (1 : ℝ) ∂uniformBoolMeasure) = 1
    simp only [integral_const, huniv, smul_eq_mul, mul_one, max_self]
  have hD : ∫ p : Bool × Bool,
      (vanishingSlopeModel_assumptionsA1.D p.1 p.2) ^ 2
      ∂(vanishingSlopeModel.piCoupled (0, 0) l) = 0 := by
    simp only [vanishingSlopeModel_D]
    exact integral_boolMetric_sq_diag
  rw [hMV, hD] at h
  simp only [vanishingSlopeModel_beta, vanishingSlopeModel_zeta, sub_self, abs_zero,
    Real.rpow_one, Real.zero_rpow one_ne_zero, add_zero, Real.sqrt_zero, mul_one] at h
  rw [asymptoticVariance_def, hKH1, hKH2] at h
  have hpi : vanishingSlopeModel.piCoupled (0, 0) l = diagBoolMeasure := rfl
  rw [hpi] at h
  have hI : ∫ p : Bool × Bool, ((rademacherBool p.1) ^ 2 - (0 : ℝ) ^ 2) ∂diagBoolMeasure = 1 := by
    rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
  have hI2 : ∫ p : Bool × Bool, ((rademacherBool p.2) ^ 2 - (0 : ℝ) ^ 2) ∂diagBoolMeasure = 1 := by
    rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
  have hIc : ∫ p : Bool × Bool,
      (rademacherBool p.1 * rademacherBool p.2 - 0 * 0) ∂diagBoolMeasure = 1 := by
    rw [integral_diagBoolMeasure]; norm_num [rademacherBool]
  rw [hI, hI2, hIc] at h
  have hstep_prev : dyadicStep (l - 1) = 2 * dyadicStep l := by
    rw [dyadicStep_def, dyadicStep_def]
    have hexp : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_one]
  set d := dyadicStep l
  have hd0 : 0 < d := dyadicStep_pos l
  rw [hstep_prev] at h
  have hsum_neg : -d + -(2 * d) = -(3 * d) := by ring
  rw [hsum_neg, inv_neg, abs_neg, abs_of_pos (inv_pos.mpr (by linarith))] at h
  have hLHS : -((2 * -d)⁻¹) * 1 - (2 * -(2 * d))⁻¹ * 1 + 2 * -(3 * d)⁻¹ * 1 =
      (12 * d)⁻¹ := by
    field_simp [hd0.ne']; ring
  have hRHS : C * (3 * d)⁻¹ * d = C / 3 := by
    field_simp [hd0.ne']
  rw [hLHS, hRHS] at h
  have hd_inv : d⁻¹ = (2 : ℝ) ^ l := by
    dsimp [d]; rw [dyadicStep_def, zpow_neg, zpow_natCast, inv_inv]
  have hLHS2 : (12 * d)⁻¹ = (2 : ℝ) ^ l / 12 := by
    rw [mul_inv, hd_inv]; ring
  rw [hLHS2] at h
  linarith

end ConcreteModel

end Papers.arxiv_2504_06603
