module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Motivating Example: Stochastic Calculus and Girsanov Transformation

Section 1 of Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard Model through Stochastic
Calculus and Girsanov Transformation"*, `arXiv:2511.13581v1` (eqs. 1.1–1.30): exact weighted
Gaussian cosine formulas (`weightedGaussianExpectation_cosh_cos`,
`weightedGaussianExpectation_expSum_cos`), discrete Brownian-motion change of variables, discrete
Girsanov square completion (`discreteGirsanov_complete_square`,
`measurePreserving_discreteGirsanovMap_volume`, `discreteCoshWeight_girsanov_ratio`,
`discreteItoWeight_girsanov_ratio`), and continuous-time Itô–Girsanov theorems
(`ito_log_weight_indist`, `continuousGirsanov_cosh`, `continuousGirsanov_expSum`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real

/-! ### 1. Weighted Gaussian expectations and exact cosine formulas -/

/-- Weighted standard-normal expectation $\langle G \rangle$ with weight $Z(\sqrt{\beta}\, x)$. -/
def weightedGaussianExpectation (Z G : ℝ → ℝ) (β : ℝ) : ℝ :=
  (∫ x, G x * Z (Real.sqrt β * x) ∂gaussianReal 0 1) / ∫ x, Z (Real.sqrt β * x) ∂gaussianReal 0 1

/-- Hyperbolic cosine weight $Z_\beta(x) = \cosh(\sqrt{\beta}\, x)$. -/
def weightCosh (β x : ℝ) : ℝ := Real.cosh (Real.sqrt β * x)

/-- Exponential-sum identity $Z_\beta(x) = \frac{1}{2}(e^{\sqrt{\beta} x} +
e^{-\sqrt{\beta} x})$. -/
theorem weightCosh_eq_half_exp (β x : ℝ) :
    weightCosh β x = (1 / 2 : ℝ) * (Real.exp (Real.sqrt β * x) + Real.exp (-(Real.sqrt β * x))) :=
  by rw [weightCosh, Real.cosh_eq]; ring

/-- Exponential-sum weight $Z(x) = \sum_{i : \mathrm{Fin}\, n} \exp(\lambda_i x)$. -/
def weightExpSum {n : ℕ} (lam : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i : Fin n, Real.exp (lam i * x)

/-- Every nonempty exponential-sum weight is strictly positive everywhere. -/
theorem weightExpSum_pos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (x : ℝ) : 0 < weightExpSum lam x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Cosine-exponential expectation `∫ cos(μ x) exp(a x) dN(0,1) = exp((a² - μ²)/2) cos(μ a)`. -/
theorem integral_cos_mul_exp_gaussianReal (a μ : ℝ) :
    ∫ x, Real.cos (μ * x) * Real.exp (a * x) ∂gaussianReal 0 1 =
      Real.exp ((a ^ 2 - μ ^ 2) / 2) * Real.cos (μ * a) := by
  let z : ℂ := (a : ℂ) + (μ : ℂ) * Complex.I
  have hzx (x : ℝ) : (z * (x : ℂ)).re = a * x ∧ (z * (x : ℂ)).im = μ * x := by
    simp [z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).mono' (by fun_prop)
      (.of_forall fun x ↦ by rw [Complex.norm_exp, (hzx x).1])
  rw [show ∫ x, Real.cos (μ * x) * Real.exp (a * x) ∂gaussianReal 0 1 =
        (∫ x, Complex.exp (z * (x : ℂ)) ∂gaussianReal 0 1).re by
      simp_rw [show ∀ x, Real.cos (μ * x) * Real.exp (a * x) = (Complex.exp (z * (x : ℂ))).re
        from fun x ↦ by rw [Complex.exp_re, (hzx x).1, (hzx x).2, mul_comm]]
      exact integral_re hint,
    show ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂gaussianReal 0 1 = Complex.exp (z ^ 2 / 2) by
      simpa [complexMGF, id_eq] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z,
    show z ^ 2 / 2 = (((a ^ 2 - μ ^ 2) / 2 : ℝ) : ℂ) + (((μ * a : ℝ) : ℂ) * Complex.I) by
      dsimp only [z]; push_cast; linear_combination (μ : ℂ) ^ 2 / 2 * Complex.I_sq, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

/-- Exact expectation for `G(x) = cos(μ x)` with `Z(x) = ∑ i, exp(λ_i x)`, together with
positivity of the partition function denominator. -/
theorem weightedGaussianExpectation_expSum_cos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (μ : ℝ) :
    0 < (∑ i : Fin n, Real.exp (β * lam i ^ 2 / 2)) ∧
      weightedGaussianExpectation (weightExpSum lam) (fun x ↦ Real.cos (μ * x)) β =
        Real.exp (-(μ ^ 2) / 2) *
          (∑ i : Fin n, Real.exp (β * lam i ^ 2 / 2) * Real.cos (μ * lam i * Real.sqrt β)) /
          ∑ i : Fin n, Real.exp (β * lam i ^ 2 / 2) := by
  refine ⟨Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩, ?_⟩
  rw [weightedGaussianExpectation,
    show ∫ x, Real.cos (μ * x) * weightExpSum lam (Real.sqrt β * x) ∂gaussianReal 0 1 =
        Real.exp (-(μ ^ 2) / 2) * ∑ i : Fin n, Real.exp (β * lam i ^ 2 / 2) *
          Real.cos (μ * lam i * Real.sqrt β) by
      simp_rw [show ∀ x, Real.cos (μ * x) * weightExpSum lam (Real.sqrt β * x) = ∑ i : Fin n,
        Real.cos (μ * x) * Real.exp ((lam i * Real.sqrt β) * x) from fun _ ↦ by
          simp only [weightExpSum, Finset.mul_sum, mul_assoc]]
      rw [integral_finsetSum _ fun i _ ↦ (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) _).mono'
        (by fun_prop) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_cos_mul_exp_gaussianReal, mul_pow, Real.sq_sqrt hβ,
          show (lam i ^ 2 * β - μ ^ 2) / 2 = -(μ ^ 2) / 2 + β * lam i ^ 2 / 2 by ring,
          Real.exp_add, mul_assoc, mul_assoc],
    show ∫ x, weightExpSum lam (Real.sqrt β * x) ∂gaussianReal 0 1 =
        ∑ i : Fin n, Real.exp (β * lam i ^ 2 / 2) by
      simp_rw [show ∀ x, weightExpSum lam (Real.sqrt β * x) = ∑ i : Fin n,
        Real.exp ((lam i * Real.sqrt β) * x) from fun _ ↦ by simp only [weightExpSum, mul_assoc]]
      rw [integral_finsetSum _ fun i _ ↦ integrable_exp_mul_gaussianReal _]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (lam i * Real.sqrt β)
        simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hm
        rw [hm, mul_pow, Real.sq_sqrt hβ]; congr 1; ring]

/-- Exact expectation for `G(x) = cos(μ x)` with hyperbolic cosine weight `Z_β(x) = cosh(√β x)`. -/
theorem weightedGaussianExpectation_cosh_cos {β : ℝ} (hβ : 0 ≤ β) (μ : ℝ) :
    weightedGaussianExpectation Real.cosh (fun x ↦ Real.cos (μ * x)) β =
      Real.exp (-(μ ^ 2) / 2) * Real.cos (μ * Real.sqrt β) := by
  have hc (y : ℝ) : Real.cosh y = (1 / 2 : ℝ) * weightExpSum (![1, -1] : Fin 2 → ℝ) y := by
    simp [weightExpSum, Fin.sum_univ_two, Real.cosh_eq]; ring
  rw [weightedGaussianExpectation, show (fun x ↦ Real.cos (μ * x) * Real.cosh (Real.sqrt β * x)) =
      fun x ↦ (1 / 2 : ℝ) * (Real.cos (μ * x) * weightExpSum (![1, -1] : Fin 2 → ℝ)
        (Real.sqrt β * x)) by ext; rw [hc]; ring,
    show (fun x ↦ Real.cosh (Real.sqrt β * x)) = fun x ↦ (1 / 2 : ℝ) *
      weightExpSum (![1, -1] : Fin 2 → ℝ) (Real.sqrt β * x) by ext; exact hc _,
    integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (by norm_num)]
  change weightedGaussianExpectation (weightExpSum (![1, -1] : Fin 2 → ℝ)) _ β = _
  rw [(weightedGaussianExpectation_expSum_cos (by norm_num : 0 < 2) ![1, -1] hβ μ).2]
  simp [Fin.sum_univ_two, Real.cos_neg]; field_simp [(Real.exp_pos (β / 2)).ne']

/-! ### 2. Discrete Brownian-motion change of variable -/

/-- Discretized Wiener product measure `dP_k(φ) = ∏_{ℓ=1}^k dN(0,1)(φ_ℓ)` on `Fin k → ℝ`. -/
def discreteWienerMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ gaussianReal 0 1

/-- Discretized Brownian motion `x_{t_m}(φ) = √dt ∑_{ℓ < m} φ_ℓ`. -/
def discreteBM (dt : ℝ) {k : ℕ} (m : ℕ) (φ : Fin k → ℝ) : ℝ :=
  Real.sqrt dt * ∑ ℓ : Fin k with ℓ.1 < m, φ ℓ

/-- Single-step increment `dx_{t_ℓ} = x_{t_{ℓ+1}} - x_{t_ℓ} = √dt φ_ℓ`. -/
theorem discreteBM_succ_sub (dt : ℝ) {k : ℕ} (ℓ : Fin k) (φ : Fin k → ℝ) :
    discreteBM dt (ℓ.1 + 1) φ - discreteBM dt ℓ.1 φ = Real.sqrt dt * φ ℓ := by
  have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.1 < ℓ.1 + 1) =
      insert ℓ (Finset.univ.filter fun j : Fin k ↦ j.1 < ℓ.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : ℓ ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < ℓ.1) := by simp
  simp only [discreteBM, hfilt, Finset.sum_insert hnot]; ring

/-- The sum `∑_{ℓ : Fin k} φ_ℓ` of `k` i.i.d. standard normals has law `N(0, k)`. -/
theorem hasLaw_sum_discreteWienerMeasure (k : ℕ) :
    HasLaw (fun φ : Fin k → ℝ ↦ ∑ ℓ : Fin k, φ ℓ) (gaussianReal 0 k) (discreteWienerMeasure k) := by
  have hm : Measurable (fun φ : Fin k → ℝ ↦ ∑ ℓ : Fin k, φ ℓ) := by fun_prop
  have : IsProbabilityMeasure (discreteWienerMeasure k) :=
    show IsProbabilityMeasure (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) from inferInstance
  have : IsProbabilityMeasure ((discreteWienerMeasure k).map (fun φ : Fin k → ℝ ↦ ∑ ℓ, φ ℓ)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  simp_rw [show ∀ φ : Fin k → ℝ, Complex.exp ((t : ℂ) * ((∑ ℓ : Fin k, φ ℓ : ℝ) : ℂ) * Complex.I) =
      ∏ ℓ : Fin k, Complex.exp ((t : ℂ) * (φ ℓ : ℂ) * Complex.I) from fun _ ↦ by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]]
  rw [discreteWienerMeasure,
    integral_fintype_prod_eq_pow (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)),
    Fintype.card_fin, show ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(t ^ 2 : ℂ) / 2) by
        rw [← charFun_apply_real, charFun_gaussianReal]; simp [neg_div], ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- The terminal discrete Brownian position `x_{t_k}` with `dt = β / k` has law `N(0, β)`. -/
theorem hasLaw_discreteBM_end {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 0 < k) :
    HasLaw (discreteBM (β / k) k) (gaussianReal 0 ⟨β, hβ⟩) (discreteWienerMeasure k) := by
  rw [show discreteBM (β / k) k = fun φ ↦ Real.sqrt (β / k) * ∑ ℓ : Fin k, φ ℓ from
    funext fun _ ↦ by simp [discreteBM, Fin.is_lt]]
  have h := gaussianReal_const_mul (hasLaw_sum_discreteWienerMeasure k) (Real.sqrt (β / k))
  have hv : NNReal.mk (Real.sqrt (β / k) ^ 2) (sq_nonneg _) * (k : ℝ≥0) = ⟨β, hβ⟩ := by
    ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast,
      Real.sq_sqrt (div_nonneg hβ (Nat.cast_nonneg k))]
    field_simp [Nat.cast_ne_zero.mpr hk.ne']; rfl
  rwa [mul_zero, hv] at h

/-- The normalized terminal position `x_{t_k} / √β` has standard normal law `N(0, 1)`. -/
theorem hasLaw_discreteBM_div_sqrt {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 0 < k) :
    HasLaw (fun φ ↦ discreteBM (β / k) k φ / Real.sqrt β) (gaussianReal 0 1)
      (discreteWienerMeasure k) := by
  convert gaussianReal_div_const (hasLaw_discreteBM_end hβ.le hk) (Real.sqrt β) using 2
  · simp
  · ext; change (1 : ℝ) = β / Real.sqrt β ^ 2; rw [Real.sq_sqrt hβ.le, div_self hβ.ne']

private lemma weightedGaussianExpectation_of_hasLaw {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ} {Z G : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlaw : HasLaw (fun a ↦ X a / Real.sqrt β) (gaussianReal 0 1) μ)
    (hGZ : AEStronglyMeasurable (fun x ↦ G x * Z (Real.sqrt β * x)) (gaussianReal 0 1))
    (hZ : AEStronglyMeasurable (fun x ↦ Z (Real.sqrt β * x)) (gaussianReal 0 1)) :
    weightedGaussianExpectation Z G β =
      (∫ a, G (X a / Real.sqrt β) * Z (X a) ∂μ) / ∫ a, Z (X a) ∂μ := by
  rw [weightedGaussianExpectation, ← hlaw.map_eq,
    integral_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hGZ),
    integral_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hZ)]
  congr 1 <;> exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hβ).ne'])

/-- Exact discrete Brownian-motion representation of `⟨G⟩` for general weight `Z`. -/
theorem weightedGaussianExpectation_eq_discreteBM {Z G : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    {k : ℕ} (hk : 0 < k)
    (hGZ : AEStronglyMeasurable (fun x ↦ G x * Z (Real.sqrt β * x)) (gaussianReal 0 1))
    (hZ : AEStronglyMeasurable (fun x ↦ Z (Real.sqrt β * x)) (gaussianReal 0 1)) :
    weightedGaussianExpectation Z G β =
      (∫ φ, G (discreteBM (β / k) k φ / Real.sqrt β) * Z (discreteBM (β / k) k φ)
        ∂discreteWienerMeasure k) / ∫ φ, Z (discreteBM (β / k) k φ) ∂discreteWienerMeasure k :=
  weightedGaussianExpectation_of_hasLaw hβ (hasLaw_discreteBM_div_sqrt hβ hk) hGZ hZ

/-- Exact discrete Brownian-motion representation for the weight `Z_β(x) = cosh(√β x)`. -/
theorem weightedGaussianExpectation_cosh_eq_discreteBM {G : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    {k : ℕ} (hk : 0 < k) (hG : AEStronglyMeasurable G (gaussianReal 0 1)) :
    weightedGaussianExpectation Real.cosh G β =
      (∫ φ, G (discreteBM (β / k) k φ / Real.sqrt β) * Real.cosh (discreteBM (β / k) k φ)
        ∂discreteWienerMeasure k) /
      ∫ φ, Real.cosh (discreteBM (β / k) k φ) ∂discreteWienerMeasure k :=
  have hc := (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (μ := gaussianReal 0 1)
  weightedGaussianExpectation_eq_discreteBM hβ hk (hG.mul hc) hc

/-! ### 3. Discrete Girsanov square completion and causal change of variables -/

/-- Hyperbolic identity `tanh²(x) + 1 / cosh²(x) = 1`. -/
theorem tanh_sq_add_inv_cosh_sq (x : ℝ) : Real.tanh x ^ 2 + 1 / Real.cosh x ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (Real.cosh_pos x).ne')]; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Pointwise completing-the-square identity for Gaussian Girsanov shifts. -/
theorem discreteGirsanov_complete_square (φ c : ℝ) :
    Real.exp (c * φ) * Real.exp (-(φ ^ 2) / 2) =
      Real.exp (-((φ - c) ^ 2) / 2) * Real.exp (c ^ 2 / 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Causal discrete Girsanov shift `ψ_ℓ = φ_ℓ - √dt b(x_{t_ℓ})`. -/
def discreteGirsanovMap (b : ℝ → ℝ) (dt : ℝ) {k : ℕ} (φ : Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  φ ℓ - Real.sqrt dt * b (discreteBM dt ℓ.1 φ)

/-- Euler–Maruyama SDE recursion `x_{t_{m+1}} = x_{t_m} + b(x_{t_m}) dt + √dt ψ_m`. -/
def discreteSDEPath (b : ℝ → ℝ) (dt : ℝ) {k : ℕ} (ψ : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => if h : m < k then
      discreteSDEPath b dt ψ m + b (discreteSDEPath b dt ψ m) * dt + Real.sqrt dt * ψ ⟨m, h⟩
    else discreteSDEPath b dt ψ m

/-- Explicit inverse `φ_ℓ = ψ_ℓ + √dt b(x_{t_ℓ}(ψ))` of `discreteGirsanovMap`. -/
def discreteGirsanovInv (b : ℝ → ℝ) (dt : ℝ) {k : ℕ} (ψ : Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  ψ ℓ + Real.sqrt dt * b (discreteSDEPath b dt ψ ℓ.1)

/-- `discreteSDEPath` evaluated on the Girsanov-shifted noise recovers `discreteBM`. -/
theorem discreteSDEPath_discreteGirsanovMap (b : ℝ → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) {k : ℕ}
    (φ : Fin k → ℝ) :
    ∀ m ≤ k, discreteSDEPath b dt (discreteGirsanovMap b dt φ) m = discreteBM dt m φ
  | 0, _ => by simp [discreteSDEPath, discreteBM]
  | m + 1, hm => by
    have hlt := Nat.lt_of_succ_le hm; have hinc := discreteBM_succ_sub dt ⟨m, hlt⟩ φ
    dsimp only at hinc
    rw [discreteSDEPath, dite_eq_left hlt, discreteSDEPath_discreteGirsanovMap b hdt φ m hlt.le,
      discreteGirsanovMap]; dsimp only; rw [mul_sub, ← mul_assoc, Real.mul_self_sqrt hdt]; linarith

/-- `discreteBM` evaluated on `discreteGirsanovInv ψ` equals `discreteSDEPath b dt ψ`. -/
theorem discreteBM_discreteGirsanovInv (b : ℝ → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) {k : ℕ} (ψ : Fin k → ℝ) :
    ∀ m ≤ k, discreteBM dt m (discreteGirsanovInv b dt ψ) = discreteSDEPath b dt ψ m
  | 0, _ => by simp [discreteSDEPath, discreteBM]
  | m + 1, hm => by
    have hlt := Nat.lt_of_succ_le hm
    have hinc := discreteBM_succ_sub dt ⟨m, hlt⟩ (discreteGirsanovInv b dt ψ)
    have ih := discreteBM_discreteGirsanovInv b hdt ψ m hlt.le
    dsimp only [discreteGirsanovInv] at hinc; rw [discreteSDEPath, dite_eq_left hlt, ← ih]
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hdt, ← ih] at hinc; linarith

private lemma measurable_discreteBM (dt : ℝ) {k : ℕ} (m : ℕ) :
    Measurable (discreteBM dt (k := k) m) :=
  measurable_const.mul (Finset.measurable_sum _ fun ℓ _ ↦ measurable_pi_apply ℓ)

private lemma measurable_discreteSDEPath {b : ℝ → ℝ} (hb : Measurable b) (dt : ℝ) {k : ℕ} :
    ∀ m : ℕ, Measurable (fun ψ : Fin k → ℝ ↦ discreteSDEPath b dt ψ m)
  | 0 => measurable_const
  | m + 1 => by
    unfold discreteSDEPath; split_ifs with h
    · exact ((measurable_discreteSDEPath hb dt m).add ((hb.comp (measurable_discreteSDEPath hb dt
        m)).mul_const dt)).add (measurable_const.mul (measurable_pi_apply (⟨m, h⟩ : Fin k)))
    · exact measurable_discreteSDEPath hb dt m

/-- Measurable equivalence implementing the causal discrete Girsanov bijection on `Fin k → ℝ`. -/
def discreteGirsanovEquiv {b : ℝ → ℝ} (hb : Measurable b) {dt : ℝ} (hdt : 0 ≤ dt) (k : ℕ) :
    (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun := discreteGirsanovMap b dt; invFun := discreteGirsanovInv b dt
  left_inv φ := funext fun ℓ ↦ by
    rw [discreteGirsanovInv, discreteSDEPath_discreteGirsanovMap b hdt φ ℓ.1 ℓ.2.le,
      discreteGirsanovMap]; ring
  right_inv ψ := funext fun ℓ ↦ by
    rw [discreteGirsanovMap, discreteBM_discreteGirsanovInv b hdt ψ ℓ.1 ℓ.2.le,
      discreteGirsanovInv]; ring
  measurable_toFun := Measurable.of_eval fun ℓ ↦
    (measurable_pi_apply ℓ).sub (measurable_const.mul (hb.comp (measurable_discreteBM dt ℓ.1)))
  measurable_invFun := Measurable.of_eval fun ℓ ↦ (measurable_pi_apply ℓ).add
    (measurable_const.mul (hb.comp (measurable_discreteSDEPath hb dt ℓ.1)))

/-- Triangular-Jacobian Lebesgue measure preservation for the causal discrete Girsanov
transformation on `Fin k → ℝ`. -/
theorem measurePreserving_discreteGirsanovMap_volume {b : ℝ → ℝ} (hb : Measurable b) (dt : ℝ) :
    ∀ k : ℕ, MeasurePreserving (discreteGirsanovMap b dt (k := k)) volume volume
  | 0 => (show discreteGirsanovMap b dt (k := 0) = id from by ext _ ℓ; exact ℓ.elim0) ▸ .id _
  | k + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    let c : (Fin k → ℝ) → ℝ := fun ψ ↦ Real.sqrt dt * b (discreteBM dt k ψ)
    have hinit (m : ℕ) (hm : m ≤ k) (φ : Fin (k + 1) → ℝ) :
        discreteBM dt m φ = discreteBM dt m (Fin.init φ) := by
      simp only [discreteBM, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_last,
        not_lt.mpr hm, ↓reduceIte, add_zero, Fin.val_castSucc, Fin.init]
    have h1 : MeasurePreserving (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 - c p.2, p.2))
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
      have hm : Measurable (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 - c p.2, p.2)) := (measurable_fst.sub
        ((measurable_const.mul (hb.comp (measurable_discreteBM dt k))).comp measurable_snd)).prodMk
        measurable_snd
      refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA), Measure.prod_apply_symm hA]
      exact lintegral_congr fun y ↦ by
        rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × (Fin k → ℝ) ↦ (p.1 - c p.2, p.2)) ⁻¹' A) =
            (fun x : ℝ ↦ x + (-c y)) ⁻¹' ((fun x : ℝ ↦ (x, y)) ⁻¹' A) by
              ext x; simp [sub_eq_add_neg], measure_preimage_add_right]
    rw [show discreteGirsanovMap b dt (k := k + 1) = e.symm ∘ Prod.map id (discreteGirsanovMap b dt)
        ∘ (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 - c p.2, p.2)) ∘ e from by
      ext φ ℓ; simp only [Function.comp_apply, Prod.map_apply, id_eq]
      refine Fin.lastCases (by simp [e, c, discreteGirsanovMap, hinit k le_rfl φ])
        (fun j ↦ by simp [e, discreteGirsanovMap, hinit j.1 j.2.le φ, Fin.init]) ℓ]
    exact he.symm.comp (((MeasurePreserving.id _).prod
      (measurePreserving_discreteGirsanovMap_volume hb dt k)).comp (h1.comp he))

private lemma map_withDensity_comp_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs; rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]; exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding f s

/-- The discretized Wiener measure `dP_k(φ)` has product standard-normal density on `Fin k → ℝ`. -/
theorem discreteWienerMeasure_eq_withDensity :
    ∀ k : ℕ, discreteWienerMeasure k = volume.withDensity
      (fun φ : Fin k → ℝ ↦ ENNReal.ofReal (∏ ℓ : Fin k, gaussianPDFReal 0 1 (φ ℓ)))
  | 0 => by
    rw [show (fun φ : Fin 0 → ℝ ↦ ENNReal.ofReal (∏ ℓ : Fin 0, gaussianPDFReal 0 1 (φ ℓ))) = 1
      from funext fun _ ↦ by simp, withDensity_one, discreteWienerMeasure]
    exact (Measure.pi_eq fun s _ ↦ by rw [Measure.pi_pi]; simp).symm
  | k + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    rw [discreteWienerMeasure, ← (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) (Fin.last k)).symm.map_eq]
    change Measure.map e.symm ((gaussianReal 0 1).prod (discreteWienerMeasure k)) = _
    rw [discreteWienerMeasure_eq_withDensity k, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      gaussianPDF_def, prod_withDensity (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin k → ℝ))) (f := fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))
        (g := fun φ ↦ ENNReal.ofReal (∏ ℓ : Fin k, gaussianPDFReal 0 1 (φ ℓ))) (by fun_prop)
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun j _ ↦
          (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)))]
    refine (congrArg (Measure.map e.symm) (withDensity_congr_ae (.of_forall fun p ↦ ?_))).trans
      (map_withDensity_comp_equiv e.symm
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm _)
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)]
    dsimp only [Function.comp_apply]; congr 1; symm
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact congrArg₂ (· * ·) (by simp [e]) (Finset.prod_congr rfl fun j _ ↦ by simp [e])

/-- Discrete Doléans–Dade stochastic exponential weight for drift `b` and step `dt`. -/
def discreteStochasticExp (b : ℝ → ℝ) (dt : ℝ) {k : ℕ} (φ : Fin k → ℝ) : ℝ :=
  Real.exp (∑ ℓ : Fin k, (Real.sqrt dt * b (discreteBM dt ℓ.1 φ) * φ ℓ -
    (1 / 2 : ℝ) * b (discreteBM dt ℓ.1 φ) ^ 2 * dt))

private lemma measurable_ofReal_discreteStochasticExp {b : ℝ → ℝ} (hb : Measurable b) (dt : ℝ)
    (k : ℕ) : Measurable (fun φ : Fin k → ℝ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ)) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (Finset.measurable_sum _
    fun ℓ _ ↦ ((measurable_const.mul (hb.comp (measurable_discreteBM dt ℓ.1))).mul
      (measurable_pi_apply ℓ)).sub ((measurable_const.mul
      ((hb.comp (measurable_discreteBM dt ℓ.1)).pow_const 2)).mul_const dt)))

/-- Exact discrete Girsanov measure identity on `Fin k → ℝ`. -/
theorem discreteGirsanov_map_withDensity {b : ℝ → ℝ} (hb : Measurable b) {dt : ℝ} (hdt : 0 ≤ dt)
    (k : ℕ) :
    ((discreteWienerMeasure k).withDensity
      (fun φ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ))).map (discreteGirsanovMap b dt) =
      discreteWienerMeasure k := by
  let e := discreteGirsanovEquiv hb hdt k
  have hpdf_m : Measurable
      (fun φ : Fin k → ℝ ↦ ENNReal.ofReal (∏ ℓ : Fin k, gaussianPDFReal 0 1 (φ ℓ))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun ℓ _ ↦
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply ℓ))
  rw [discreteWienerMeasure_eq_withDensity k,
    ← withDensity_mul volume hpdf_m (measurable_ofReal_discreteStochasticExp hb dt k),
    show (fun φ : Fin k → ℝ ↦ ENNReal.ofReal (∏ ℓ : Fin k, gaussianPDFReal 0 1 (φ ℓ))) *
        (fun φ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ)) =
        (fun φ : Fin k → ℝ ↦ ENNReal.ofReal (∏ ℓ : Fin k, gaussianPDFReal 0 1 (φ ℓ))) ∘ e by
      ext φ; simp only [Pi.mul_apply, Function.comp_apply]
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
        mul_comm, discreteStochasticExp, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, e, discreteGirsanovEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, discreteGirsanovMap]
      rw [mul_left_comm, ← Real.exp_add]; congr 2
      have hsq : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt
      nlinarith [sq_nonneg (b (discreteBM dt ℓ.1 φ))]]
  exact map_withDensity_comp_equiv e (measurePreserving_discreteGirsanovMap_volume hb dt k) _

/-- Exact discrete Girsanov integral transformation for any observable `F : (Fin k → ℝ) → ℝ`. -/
theorem integral_discreteGirsanov {b : ℝ → ℝ} (hb : Measurable b) {dt : ℝ} (hdt : 0 ≤ dt)
    {k : ℕ} (F : (Fin k → ℝ) → ℝ) :
    ∫ φ, F φ * discreteStochasticExp b dt φ ∂discreteWienerMeasure k =
      ∫ ψ, F (discreteGirsanovInv b dt ψ) ∂discreteWienerMeasure k := by
  let e := discreteGirsanovEquiv hb hdt k
  have h1 : ∫ φ, F φ * discreteStochasticExp b dt φ ∂discreteWienerMeasure k =
      ∫ φ, F φ ∂(discreteWienerMeasure k).withDensity
        (fun φ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ)) := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_discreteStochasticExp hb dt
      k) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun φ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (show 0 ≤ discreteStochasticExp b dt φ from
        (Real.exp_pos _).le), smul_eq_mul, mul_comm])
  have h2 : ∫ ψ, F (e.symm ψ) ∂(((discreteWienerMeasure k).withDensity
      (fun φ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ))).map e) =
      ∫ φ, F φ ∂(discreteWienerMeasure k).withDensity
        (fun φ ↦ ENNReal.ofReal (discreteStochasticExp b dt φ)) := by
    rw [e.measurableEmbedding.integral_map]; simp_rw [MeasurableEquiv.symm_apply_apply]
  rw [h1, ← h2, show (e : (Fin k → ℝ) → (Fin k → ℝ)) = discreteGirsanovMap b dt from rfl,
    discreteGirsanov_map_withDensity hb hdt k]; rfl

/-- Discrete Itô-expanded hyperbolic cosine weight on `Fin k → ℝ`. -/
def discreteCoshWeight (β : ℝ) (k : ℕ) (φ : Fin k → ℝ) : ℝ :=
  Real.exp (Real.sqrt (β / k) * ∑ ℓ : Fin k, Real.tanh (discreteBM (β / k) ℓ.1 φ) * φ ℓ +
    (1 / 2 : ℝ) * ∑ ℓ : Fin k, (β / k) / Real.cosh (discreteBM (β / k) ℓ.1 φ) ^ 2)

/-- Factorization `discreteCoshWeight β k φ = exp(β/2) * discreteStochasticExp tanh (β/k) φ`. -/
theorem discreteCoshWeight_eq_exp_mul {β : ℝ} {k : ℕ} (hk : 0 < k) (φ : Fin k → ℝ) :
    discreteCoshWeight β k φ = Real.exp (β / 2) * discreteStochasticExp Real.tanh (β / k) φ := by
  rw [discreteCoshWeight, discreteStochasticExp, ← Real.exp_add]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    show β / 2 = ∑ _ : Fin k, (1 / 2 : ℝ) * (β / k) by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hk.ne'], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show (β / k) / Real.cosh (discreteBM (β / k) ℓ.1 φ) ^ 2 =
      (1 / Real.cosh (discreteBM (β / k) ℓ.1 φ) ^ 2) * (β / k) by ring]
  linear_combination (1 / 2 : ℝ) * (β / k) * tanh_sq_add_inv_cosh_sq _

/-- Discrete Itô-expanded exponential weight for a general positive `C²` function `Z`. -/
def discreteItoWeight (Z : ℝ → ℝ) (β : ℝ) (k : ℕ) (φ : Fin k → ℝ) : ℝ :=
  Z 0 * Real.exp (∑ ℓ : Fin k, ((deriv Z (discreteBM (β / k) ℓ.1 φ) /
      Z (discreteBM (β / k) ℓ.1 φ)) * Real.sqrt (β / k) * φ ℓ + (1 / 2 : ℝ) *
    (deriv (deriv Z) (discreteBM (β / k) ℓ.1 φ) / Z (discreteBM (β / k) ℓ.1 φ) -
      (deriv Z (discreteBM (β / k) ℓ.1 φ) / Z (discreteBM (β / k) ℓ.1 φ)) ^ 2) * (β / k)))

/-- Exact discrete Girsanov representation for general weight `Z` with `Z(0) ≠ 0`. -/
theorem discreteItoWeight_girsanov_ratio {Z : ℝ → ℝ} (hZ0 : Z 0 ≠ 0)
    (hb : Measurable (fun x ↦ deriv Z x / Z x)) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (G : ℝ → ℝ) :
    let b : ℝ → ℝ := fun x ↦ deriv Z x / Z x
    let v : ℝ → ℝ := fun x ↦ deriv (deriv Z) x / Z x
    (∫ φ, G (discreteBM (β / k) k φ / Real.sqrt β) * discreteItoWeight Z β k φ
        ∂discreteWienerMeasure k) / (∫ φ, discreteItoWeight Z β k φ ∂discreteWienerMeasure k) =
      (∫ ψ, G (discreteSDEPath b (β / k) ψ k / Real.sqrt β) * Real.exp ((1 / 2 : ℝ) *
          ∑ ℓ : Fin k, v (discreteSDEPath b (β / k) ψ ℓ.1) * (β / k)) ∂discreteWienerMeasure k) /
        ∫ ψ, Real.exp ((1 / 2 : ℝ) * ∑ ℓ : Fin k, v (discreteSDEPath b (β / k) ψ ℓ.1) * (β / k))
          ∂discreteWienerMeasure k := by
  intro b v; have hdt : 0 ≤ β / k := div_nonneg hβ (Nat.cast_nonneg k)
  let Wv (f : ℕ → ℝ) := Real.exp ((1 / 2 : ℝ) * ∑ ℓ : Fin k, v (f ℓ.1) * (β / k))
  have hstep (F : (Fin k → ℝ) → ℝ) : ∫ φ, F φ * discreteItoWeight Z β k φ ∂discreteWienerMeasure k =
      Z 0 * ∫ ψ, F (discreteGirsanovInv b (β / k) ψ) * Wv (discreteSDEPath b (β / k) ψ)
        ∂discreteWienerMeasure k := by
    simp_rw [show ∀ φ, F φ * discreteItoWeight Z β k φ = Z 0 * ((F φ * Wv (fun m ↦ discreteBM
        (β / k) m φ)) * discreteStochasticExp b (β / k) φ) from fun φ ↦ by
      rw [discreteItoWeight, show Real.exp (∑ ℓ : Fin k, _) = Wv (fun m ↦ discreteBM (β / k) m φ) *
          discreteStochasticExp b (β / k) φ by
        dsimp only [Wv]; rw [discreteStochasticExp, ← Real.exp_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [b, v]; ring]; ring,
      integral_const_mul]
    congr 1; rw [integral_discreteGirsanov hb hdt]
    exact integral_congr_ae (.of_forall fun ψ ↦ by
      dsimp only [Wv]; congr 3; exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [discreteBM_discreteGirsanovInv b hdt ψ ℓ.1 ℓ.2.le])
  have hden := hstep (fun _ ↦ (1 : ℝ)); simp only [one_mul] at hden
  rw [hstep (fun φ ↦ G (discreteBM (β / k) k φ / Real.sqrt β)), hden, mul_div_mul_left _ _ hZ0]
  congr 1; exact integral_congr_ae (.of_forall fun ψ ↦ by
    dsimp only; rw [discreteBM_discreteGirsanovInv b hdt ψ k le_rfl])

/-- Exact discrete Girsanov representation for the hyperbolic tangent drift. -/
theorem discreteCoshWeight_girsanov_ratio {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 0 < k) (G : ℝ → ℝ) :
    (∫ φ, G (discreteBM (β / k) k φ / Real.sqrt β) * discreteCoshWeight β k φ
        ∂discreteWienerMeasure k) / (∫ φ, discreteCoshWeight β k φ ∂discreteWienerMeasure k) =
      ∫ ψ, G (discreteSDEPath Real.tanh (β / k) ψ k / Real.sqrt β) ∂discreteWienerMeasure k := by
  have hdt : 0 ≤ β / k := div_nonneg hβ (Nat.cast_nonneg k)
  have ht : Measurable Real.tanh := (funext Real.tanh_eq_sinh_div_cosh ▸
    (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').measurable)
  have hstep (F : (Fin k → ℝ) → ℝ) : ∫ φ, F φ * discreteCoshWeight β k φ ∂discreteWienerMeasure k =
      Real.exp (β / 2) * ∫ ψ, F (discreteGirsanovInv Real.tanh (β / k) ψ)
        ∂discreteWienerMeasure k := by
    simp_rw [discreteCoshWeight_eq_exp_mul hk, ← mul_assoc, mul_comm _ (Real.exp (β / 2)),
      mul_assoc, integral_const_mul, integral_discreteGirsanov ht hdt]
  have : IsProbabilityMeasure (discreteWienerMeasure k) :=
    show IsProbabilityMeasure (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) from inferInstance
  have hden : ∫ φ, discreteCoshWeight β k φ ∂discreteWienerMeasure k = Real.exp (β / 2) := by
    simpa [one_mul, integral_const, probReal_univ] using hstep (fun _ ↦ (1 : ℝ))
  rw [hstep (fun φ ↦ G (discreteBM (β / k) k φ / Real.sqrt β)), hden,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  exact integral_congr_ae (.of_forall fun ψ ↦ by
    dsimp only; rw [discreteBM_discreteGirsanovInv Real.tanh hdt ψ k le_rfl])

/-! ### 4. Continuous-time Itô formula and Girsanov theorem -/

/-- Second derivative `(log Z)'' = Z''/Z - (Z'/Z)²` for positive `C²` weight `Z`. -/
theorem deriv_deriv_log_comp {Z : ℝ → ℝ} (hZ_pos : ∀ x, 0 < Z x) (hZ : ContDiff ℝ 2 Z) (x : ℝ) :
    deriv (deriv (fun y ↦ Real.log (Z y))) x = deriv (deriv Z) x / Z x - (deriv Z x / Z x) ^ 2 := by
  rw [show deriv (fun y ↦ Real.log (Z y)) = fun y ↦ deriv Z y / Z y from funext fun y ↦
      ((hZ.differentiable (by norm_num) y).hasDerivAt.log (hZ_pos y).ne').deriv,
    (((hZ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt.fun_div
      (hZ.differentiable (by norm_num) x).hasDerivAt (hZ_pos x).ne').deriv]
  field_simp [(hZ_pos x).ne']

/-- Global drift bound `|tanh x| ≤ 1`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [tanh_sq_add_inv_cosh_sq x, div_nonneg zero_le_one (sq_nonneg (Real.cosh x))]

/-- Smoothness and first two derivatives of `weightExpSum lam`. -/
theorem contDiff_and_derivs_weightExpSum {n : ℕ} (lam : Fin n → ℝ) :
    ContDiff ℝ 2 (weightExpSum lam) ∧
      (∀ x, deriv (weightExpSum lam) x = ∑ i : Fin n, lam i * Real.exp (lam i * x)) ∧
      (∀ x, deriv (deriv (weightExpSum lam)) x = ∑ i : Fin n, lam i ^ 2 * Real.exp (lam i * x)) :=
  have hd1 (x : ℝ) : HasDerivAt (weightExpSum lam) (∑ i : Fin n, lam i * Real.exp (lam i * x)) x :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (lam i)).exp
  ⟨ContDiff.sum fun i _ ↦ (contDiff_const.mul contDiff_id).exp, fun x ↦ (hd1 x).deriv, fun x ↦ by
    rw [show deriv (weightExpSum lam) = fun y ↦ ∑ i : Fin n, lam i * Real.exp (lam i * y) from
      funext fun y ↦ (hd1 y).deriv]
    exact (HasDerivAt.fun_sum fun i _ ↦ by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id' x).const_mul (lam i)).exp).const_mul (lam i)).deriv⟩

/-- Global drift bound `|(Z'/Z)(x)| ≤ max_i |λ_i|` for `Z = weightExpSum lam`. -/
theorem abs_deriv_weightExpSum_div_le {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (x : ℝ) :
    |deriv (weightExpSum lam) x / weightExpSum lam x| ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|) := by
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|)
  have hpos := weightExpSum_pos hn lam x
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, (contDiff_and_derivs_weightExpSum lam).2.1 x,
    weightExpSum, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ |lam j|) (Finset.mem_univ i))
      (Real.exp_pos _).le

section ContinuousTime
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Continuous-time Brownian representation of `weightedGaussianExpectation`. -/
theorem weightedGaussianExpectation_eq_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    {Z G : ℝ → ℝ} {β : ℝ≥0} (hβ : 0 < β) (hZ : Continuous Z)
    (hG : AEStronglyMeasurable G (gaussianReal 0 1)) :
    weightedGaussianExpectation Z G (β : ℝ) =
      (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Z (W β ω) ∂P) / ∫ ω, Z (W β ω) ∂P := by
  have hlaw : HasLaw (fun ω ↦ W β ω / Real.sqrt (β : ℝ)) (gaussianReal 0 1) P := by
    convert gaussianReal_div_const (hW.hasLaw_eval β) (Real.sqrt (β : ℝ)) using 2
    · simp
    · ext; change (1 : ℝ) = (β : ℝ) / Real.sqrt (β : ℝ) ^ 2
      rw [Real.sq_sqrt β.coe_nonneg, div_self (NNReal.coe_pos.mpr hβ).ne']
  have hZc : AEStronglyMeasurable (fun x ↦ Z (Real.sqrt (β : ℝ) * x)) (gaussianReal 0 1) :=
    (hZ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  exact weightedGaussianExpectation_of_hasLaw (NNReal.coe_pos.mpr hβ) hlaw (hG.mul hZc) hZc

/-- **Continuous-time Itô factorization for positive `C²` weights**:
`Z(W_t) = Z(0) * exp((1/2) ∫_0^t (Z''/Z)(W_s) ds) * hW.stochasticExp ((Z'/Z) ∘ W) t`. -/
theorem ito_log_weight_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {Z : ℝ → ℝ} (hZ_pos : ∀ x, 0 < Z x) (hZ : ContDiff ℝ 2 Z) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv Z (W s ω) / Z (W s ω)
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (deriv Z) (W s ω) / Z (W s ω)
    LocallyBrownianIntegrable ℱ P H ∧ (fun t ω ↦ Z (W t ω)) ≡ᵐ[P] fun t ω ↦
      Z 0 * Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 t, V s ω ∂nnvolume) * hW.stochasticExp H t ω := by
  intro H V; let F : ℝ → ℝ := fun x ↦ Real.log (Z x)
  have hLogZ := (IsItoProcess.of_brownian hW hc hWp).comp_contDiff (hZ.log fun x ↦ (hZ_pos x).ne')
  have hH_eq : (fun s ω ↦ deriv F (W s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) = H := funext₂ fun s ω ↦ by
    simp only [Pi.one_apply, mul_one, H, F]
    exact ((hZ.differentiable (by norm_num) (W s ω)).hasDerivAt.log (hZ_pos _).ne').deriv
  have hμ_pt (s : ℝ≥0) (ω : Ω) : deriv F (W s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω + (1 / 2 : ℝ) *
      deriv (deriv F) (W s ω) * ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2 = (1 / 2 : ℝ) * (V s ω - (H s ω) ^ 2) :=
    by simp only [Pi.zero_apply, mul_zero, zero_add, Pi.one_apply, one_pow, mul_one, V, H, F]
       rw [deriv_deriv_log_comp hZ_pos hZ (W s ω)]
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hH_eq ▸ hLogZ.locallyBrownianIntegrable_diff
  refine ⟨hH_loc, ?_⟩
  filter_upwards [hLogZ.eq_indist, hLogZ.ae_integrableOn_drift, hH_loc.ae_integrableOn_sq,
    hW.eval_zero_ae_eq_zero] with ω hω hi hsq hW0 t
  have ht : Real.log (Z (W t ω)) = Real.log (Z (W 0 ω)) + (∫ s in Ioc 0 t, (deriv F (W s ω) *
      (0 : ℝ≥0 → Ω → ℝ) s ω + (1 / 2 : ℝ) * deriv (deriv F) (W s ω) * ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2)
      ∂nnvolume) + hW.localItoIntegral (fun s ω' ↦ deriv F (W s ω') * (1 : ℝ≥0 → Ω → ℝ) s ω') t ω :=
    hω t
  rw [hH_eq, hW0, setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμ_pt s ω, integral_const_mul,
    integral_sub (IntegrableOn.congr_fun ((((hi t).congr_fun (fun s _ ↦ hμ_pt s ω)
      measurableSet_Ioc).const_mul 2).add (hsq t)) (fun s _ ↦ by dsimp only [Pi.add_apply]; ring)
      measurableSet_Ioc) (hsq t)] at ht
  rw [← Real.exp_log (hZ_pos (W t ω)), ht, hW.stochasticExp_apply, itoQuadVar_apply,
    show Real.log (Z 0) + (1 / 2 : ℝ) * ((∫ s in Ioc 0 t, V s ω ∂nnvolume) -
        ∫ s in Ioc 0 t, H s ω ^ 2 ∂nnvolume) + hW.localItoIntegral H t ω =
      (Real.log (Z 0) + (1 / 2 : ℝ) * ∫ s in Ioc 0 t, V s ω ∂nnvolume) +
        (hW.localItoIntegral H t ω - (1 / 2 : ℝ) * ∫ s in Ioc 0 t, H s ω ^ 2 ∂nnvolume) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log (hZ_pos 0)]

/-- **Continuous-time Itô factorization for `cosh(W_t)`**. -/
theorem ito_cosh_eq_exp_mul_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ Real.tanh (W s ω)) ∧
      (fun t ω ↦ Real.cosh (W t ω)) ≡ᵐ[P] fun t ω ↦
        Real.exp ((t : ℝ) / 2) * hW.stochasticExp (fun s ω' ↦ Real.tanh (W s ω')) t ω := by
  have hd1 : deriv Real.cosh = Real.sinh := funext fun x ↦ (Real.hasDerivAt_cosh x).deriv
  obtain ⟨hH_loc, hind⟩ := ito_log_weight_indist hW hc hWp Real.cosh_pos Real.contDiff_cosh
  rw [show (fun s ω ↦ deriv Real.cosh (W s ω) / Real.cosh (W s ω)) = fun s ω ↦ Real.tanh (W s ω)
    from funext₂ fun _ _ ↦ by rw [hd1, Real.tanh_eq_sinh_div_cosh]] at hH_loc hind
  refine ⟨hH_loc, hind.mono fun ω hω t ↦ ?_⟩
  have ht := hω t; dsimp only at ht
  simp_rw [hd1, show deriv Real.sinh = Real.cosh from funext fun x ↦ (Real.hasDerivAt_sinh x).deriv,
    div_self (Real.cosh_pos _).ne'] at ht
  rwa [Real.cosh_zero, one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, one_div_mul_eq_div] at ht

/-- **General continuous-time Girsanov representation** for any positive `C²` weight `Z` with
uniformly bounded logarithmic derivative `|Z'/Z| ≤ K`. -/
theorem continuousGirsanov_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {Z : ℝ → ℝ} (hZ_pos : ∀ x, 0 < Z x) (hZ : ContDiff ℝ 2 Z)
    {K : ℝ} (hbdd : ∀ x, |deriv Z x / Z x| ≤ K) (β : ℝ≥0) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv Z (W s ω) / Z (W s ω)
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (deriv Z) (W s ω) / Z (W s ω)
    let Q := girsanovMeasure P (hW.stochasticExp H) β
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ IsFilteredPreBrownianReal ℱ (girsanovDrift W H β) Q ∧
      IsBrownianReal (girsanovDrift W H β) Q ∧
      ∀ G : ℝ → ℝ, (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Z (W β ω) ∂P) / (∫ ω, Z (W β ω) ∂P) =
        (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 β, V s ω
          ∂nnvolume) ∂Q) / ∫ ω, Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 β, V s ω ∂nnvolume) ∂Q := by
  intro H V Q; obtain ⟨hH_loc, hind⟩ := ito_log_weight_indist hW hc hWp hZ_pos hZ
  obtain ⟨hQ, hQP, hPQ, hWQ, hBQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hc
    hH_loc (T := β) (K := K) (fun s _ ω ↦ hbdd (W s ω))
  have hQ_int (g : Ω → ℝ) : ∫ ω, g ω ∂Q = ∫ ω, hW.stochasticExp H β ω * g ω ∂P := by
    simpa only [setIntegral_univ, smul_eq_mul] using setIntegral_girsanovMeasure_eq
      (((hW.isStronglyPredictable_stochasticExp hH_loc.isStronglyPredictable).stronglyAdapted
        β).mono (ℱ.le β)).aestronglyMeasurable.aemeasurable
      (.of_forall fun ω ↦ hW.stochasticExp_nonneg H β ω) MeasurableSet.univ g
  have hstep (f : Ω → ℝ) : ∫ ω, f ω * Z (W β ω) ∂P =
      Z 0 * ∫ ω, f ω * Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 β, V s ω ∂nnvolume) ∂Q := by
    rw [integral_congr_ae ((hind.ae_eq_eval β).mono fun ω hω ↦ by dsimp only at hω; rw [hω]),
      hQ_int, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  refine ⟨hQ, hQP, hPQ, hWQ, hBQ, fun G ↦ ?_⟩
  have hden := hstep (fun _ ↦ (1 : ℝ)); simp only [one_mul] at hden
  rw [hstep (fun ω ↦ G (W β ω / Real.sqrt (β : ℝ))), hden, mul_div_mul_left _ _ (hZ_pos 0).ne']

/-- **Continuous-time Girsanov representation for `Z(x) = cosh(x)`**. -/
theorem continuousGirsanov_cosh (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) (β : ℝ≥0) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.tanh (W s ω)
    let Q := girsanovMeasure P (hW.stochasticExp H) β
    IsProbabilityMeasure Q ∧ IsFilteredPreBrownianReal ℱ (girsanovDrift W H β) Q ∧
      IsBrownianReal (girsanovDrift W H β) Q ∧ (∫ ω, Real.cosh (W β ω) ∂P = Real.exp ((β : ℝ) / 2))
      ∧ ∀ G : ℝ → ℝ, (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Real.cosh (W β ω) ∂P) /
          (∫ ω, Real.cosh (W β ω) ∂P) = ∫ ω, G (W β ω / Real.sqrt (β : ℝ)) ∂Q := by
  intro H Q
  have hd1 : deriv Real.cosh = Real.sinh := funext fun x ↦ (Real.hasDerivAt_cosh x).deriv
  obtain ⟨hQ, _, _, hWQ, hBQ, hrat⟩ := continuousGirsanov_of_bdd hW hc hWp Real.cosh_pos
    Real.contDiff_cosh (K := 1) (fun x ↦ by
      rw [hd1, ← Real.tanh_eq_sinh_div_cosh]; exact abs_tanh_le_one x) β
  rw [show (fun s ω ↦ deriv Real.cosh (W s ω) / Real.cosh (W s ω)) = H from funext₂ fun _ _ ↦ by
    rw [hd1]; exact (Real.tanh_eq_sinh_div_cosh _).symm] at hQ hWQ hBQ hrat
  have : IsProbabilityMeasure Q := hQ
  refine ⟨hQ, hWQ, hBQ, ?_, fun G ↦ ?_⟩
  · obtain ⟨hH_loc, hind⟩ := ito_cosh_eq_exp_mul_stochasticExp hW hc hWp
    rw [integral_congr_ae (hind.ae_eq_eval β), integral_const_mul,
      (hW.martingale_stochasticExp_of_bdd hc hH_loc.isStronglyPredictable zero_le_one
        (fun _ _ ↦ abs_tanh_le_one _)).2.1 β, mul_one]
  · have hV (ω : Ω) : (1 / 2 : ℝ) * ∫ s in Ioc 0 β,
        (deriv (deriv Real.cosh) (W s ω) / Real.cosh (W s ω)) ∂nnvolume = (β : ℝ) / 2 := by
      simp_rw [hd1, show deriv Real.sinh = Real.cosh from
        funext fun x ↦ (Real.hasDerivAt_sinh x).deriv, div_self (Real.cosh_pos _).ne']
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, one_div_mul_eq_div]
    have h := hrat G
    simp_rw [hV, integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    rwa [mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at h

/-- **Continuous-time Girsanov representation for `Z(x) = ∑_{i : Fin n} exp(λ_i x)`**. -/
theorem continuousGirsanov_expSum (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (β : ℝ≥0) :
    let Z := weightExpSum lam
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv Z (W s ω) / Z (W s ω)
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (deriv Z) (W s ω) / Z (W s ω)
    let Q := girsanovMeasure P (hW.stochasticExp H) β
    IsProbabilityMeasure Q ∧ IsFilteredPreBrownianReal ℱ (girsanovDrift W H β) Q ∧
      IsBrownianReal (girsanovDrift W H β) Q ∧
      ∀ G : ℝ → ℝ, (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Z (W β ω) ∂P) / (∫ ω, Z (W β ω) ∂P) =
        (∫ ω, G (W β ω / Real.sqrt (β : ℝ)) * Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 β, V s ω
          ∂nnvolume) ∂Q) / ∫ ω, Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc 0 β, V s ω ∂nnvolume) ∂Q :=
  let ⟨hQ, _, _, hWQ, hBQ, hrat⟩ := continuousGirsanov_of_bdd hW hc hWp (weightExpSum_pos hn lam)
    (contDiff_and_derivs_weightExpSum lam).1 (abs_deriv_weightExpSum_div_le hn lam) β
  ⟨hQ, hWQ, hBQ, hrat⟩

end ContinuousTime

/-- **Canonical Wiener-space instantiation** on `stdWienerInfinitePi` with
`gluedWienerProcess`, `β = 1`, `μ = 2`, and `λ = (-1, 1/2, 3/2)`. -/
theorem exists_wiener_section1_girsanov_witness :
    let hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let Q_cosh := girsanovMeasure stdWienerInfinitePi
      (hW.stochasticExp (fun s ω ↦ Real.tanh (gluedWienerProcess s ω))) 1
    let Z := weightExpSum (![-1, 1 / 2, 3 / 2] : Fin 3 → ℝ)
    let H_sum : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun s ω ↦ deriv Z (gluedWienerProcess s ω) / Z (gluedWienerProcess s ω)
    let Q_sum := girsanovMeasure stdWienerInfinitePi (hW.stochasticExp H_sum) 1
    IsBrownianReal (girsanovDrift gluedWienerProcess (fun s ω ↦
        Real.tanh (gluedWienerProcess s ω)) 1) Q_cosh ∧
      (∫ ω, Real.cos (2 * gluedWienerProcess 1 ω) ∂Q_cosh = Real.exp (-2) * Real.cos 2) ∧
      IsBrownianReal (girsanovDrift gluedWienerProcess H_sum 1) Q_sum := by
  intro hm hW Q_cosh Z H_sum Q_sum
  have hc := ae_of_all stdWienerInfinitePi continuous_gluedWienerProcess
  have hWp := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
    continuous_gluedWienerProcess
  have hcosh := continuousGirsanov_cosh hW hc hWp 1
  refine ⟨hcosh.2.2.1, ?_, (continuousGirsanov_expSum hW hc hWp (by norm_num : 0 < 3)
    ![-1, 1 / 2, 3 / 2] 1).2.2.1⟩
  have hbr := weightedGaussianExpectation_eq_brownian hW zero_lt_one Real.continuous_cosh
    (G := fun x ↦ Real.cos (2 * x)) (by fun_prop)
  have hrat := hcosh.2.2.2.2 (fun x ↦ Real.cos (2 * x))
  have hclosed := weightedGaussianExpectation_cosh_cos zero_le_one 2
  norm_num at hbr hrat hclosed; linarith

end Papers.arxiv_2511_13581
end
end
