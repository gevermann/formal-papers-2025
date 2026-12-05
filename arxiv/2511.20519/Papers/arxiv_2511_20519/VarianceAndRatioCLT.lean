module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20519.Defs
public import Papers.arxiv_2511_20519.BetaGammaBounds
public import PaperLib.Probability.Moments.Cumulant

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moments, Variance Decay, and Superlinear-Ratio Degenerate Limit

Formalizes finite moments, centering, and exact variance of `Z_{d,k}` and `Z^*_{d,k}`,
Lemma `Le1` (`σ_{d_n, k_n} → 0`), and Proposition `prop:k/d>1/2` (`liminf (k_n / d_n) > 1/2`
implies `J(d_n, k_n, ε) → 1`) from `arXiv:2511.20519`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.integral_id_zLaw`, `Papers.arxiv_2511_20519.variance_id_zLaw`,
  `Papers.arxiv_2511_20519.cumulant_id_zLaw`: centering, exact variance `σ_{d,k}^2`, and
  cumulants of `Z_{d,k}`.
* `Papers.arxiv_2511_20519.isInfinitelyDivisible_zStarLaw`,
  `Papers.arxiv_2511_20519.integral_id_zStarLaw`,
  `Papers.arxiv_2511_20519.variance_id_zStarLaw`: infinite divisibility, centering, and unit
  variance of `Z^*_{d,k}`.
* `Papers.arxiv_2511_20519.tendsto_sigmaSq_zero`, `Papers.arxiv_2511_20519.tendsto_sigma_zero`:
  Lemma `Le1`.
* `Papers.arxiv_2511_20519.tendsto_tailSecondMoment_one_of_one_half_lt_liminf`:
  Proposition `prop:k/d>1/2`.

## Source correspondence

* `main.tex`: Section 1 (`L156–170`), Section 4 (`L437–441`,
  `Le1` at `L474–498`, `prop:k/d>1/2` at `L508–550`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Real-cast helpers for `IsAdmissible` -/

theorem IsAdmissible.d_pos_real {d k : ℕ} (h : IsAdmissible d k) : (0 : ℝ) < (d : ℝ) := by
  have := h.four_le_left; positivity

theorem IsAdmissible.k_pos_real {d k : ℕ} (h : IsAdmissible d k) : (0 : ℝ) < (k : ℝ) := by
  have := h.three_le_right; positivity

theorem IsAdmissible.r_pos_real {d k : ℕ} (h : IsAdmissible d k) :
    (0 : ℝ) < ((2 * k - d - 1 : ℕ) : ℝ) := by
  have := h.one_le_two_mul_sub; positivity

theorem IsAdmissible.r_cast_eq {d k : ℕ} (h : IsAdmissible d k) :
    ((2 * k - d - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - (d : ℝ) - 1 := by
  have h1 : 1 ≤ 2 * k - d := by have := h.two_mul_gt; omega
  rw [Nat.cast_sub h1, Nat.cast_sub (by have := h.two_mul_gt; omega)]; push_cast; ring

/-! ### Centering, cumulants, and variance of `Z_{d,k}` and `Z^*_{d,k}` -/

/-- Because `levyMeasure d k` is supported on `(0, 1)`, the exponential-integrability domain
`integrableExpSet id (zLaw d k h)` is all of `ℝ`. -/
theorem integrableExpSet_id_zLaw {d k : ℕ} (h : IsAdmissible d k) :
    integrableExpSet id (zLaw d k h) = Set.univ := by
  rw [zLaw_def, integrableExpSet_id_realLevyMeasure, zTriplet_levyMeasure]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [IntegrableOn, Measure.restrict_eq_zero.mpr (levyMeasure_abs_gt_one d k)]
  exact integrable_zero_measure

theorem zero_mem_interior_integrableExpSet_zLaw {d k : ℕ} (h : IsAdmissible d k) :
    (0 : ℝ) ∈ interior (integrableExpSet id (zLaw d k h)) := by
  rw [integrableExpSet_id_zLaw h, interior_univ]
  exact Set.mem_univ 0

/-- `Z_{d,k}` has finite moments of all orders (`main.tex:169`, `L439`). -/
theorem integrable_pow_zLaw {d k : ℕ} (h : IsAdmissible d k) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (zLaw d k h) :=
  ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_zLaw h) m

/-- Cumulant-generating function formula for `zLaw d k h`. -/
theorem cgf_id_zLaw {d k : ℕ} (h : IsAdmissible d k) (p : ℝ) :
    cgf id (zLaw d k h) p =
      ∫ x, (Real.exp (p * x) - 1 - p * x) ∂levyMeasure d k := by
  have hp : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|}
      (zTriplet d k h).levyMeasure := by
    rw [IntegrableOn, zTriplet_levyMeasure,
      Measure.restrict_eq_zero.mpr (levyMeasure_abs_gt_one d k)]
    exact integrable_zero_measure
  rw [zLaw_def, cgf_id_realLevyMeasure (zTriplet d k h) hp, realLevyCumulant_def,
    zTriplet_drift, zTriplet_var, zTriplet_levyMeasure]
  simp only [zero_mul, zero_div, add_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx
  have hxabs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
  rw [Set.indicator_of_mem hxabs, id_eq]

private lemma norm_mul_exp_sub_one_le_z {p x : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x * (Real.exp (p * x) - 1)‖ ≤ Real.exp 1 * x ^ 2 := by
  have hpx_abs : |p * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx.1]; nlinarith [abs_lt.mpr hp, hx.1, hx.2]
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hbd : |Real.exp (p * x) - 1| ≤ 2 * |p * x| := Real.abs_exp_sub_one_le hpx_abs
  have hp1 : |p * x| ≤ x := by rw [abs_mul, abs_of_pos hx.1]; nlinarith [abs_lt.mpr hp, hx.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
  calc x * |Real.exp (p * x) - 1|
      ≤ x * (2 * |p * x|) := mul_le_mul_of_nonneg_left hbd hx.1.le
    _ ≤ x * (2 * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 zero_le_two) hx.1.le
    _ = 2 * x ^ 2 := by ring
    _ ≤ Real.exp 1 * x ^ 2 := by gcongr

private lemma norm_pow_mul_exp_le_z {m : ℕ} (hm : 2 ≤ m) {p x : ℝ}
    (hp : p ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x ^ m * Real.exp (p * x)‖ ≤ Real.exp 1 * x ^ 2 := by
  have hpow : x ^ m ≤ x ^ 2 := pow_le_pow_of_le_one hx.1.le hx.2.le hm
  have hexp : Real.exp (p * x) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [hp.1, hp.2, hx.1, hx.2])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le m) (Real.exp_pos _).le)]
  exact (mul_le_mul hpow hexp (Real.exp_pos _).le (sq_nonneg x)).trans_eq (mul_comm _ _)

private lemma integrable_cgf_kernel_levyMeasure {d k : ℕ} (h : IsAdmissible d k)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x) - 1 - p * x) (levyMeasure d k) := by
  refine ((integrable_sq_levyMeasure h).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
  filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx
  have hpx_abs : |p * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx.1]; nlinarith [abs_lt.mpr hp, hx.1, hx.2]
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hpsq : (p * x) ^ 2 ≤ x ^ 2 := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
    nlinarith [sq_nonneg x]
  rw [Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_sub_id_le hpx_abs).trans
    (hpsq.trans (le_mul_of_one_le_left (sq_nonneg x) hexp1))

private lemma hasDerivAt_cgf_kernel_levyMeasure {d k : ℕ} (h : IsAdmissible d k)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂levyMeasure d k)
      (∫ x, x * (Real.exp (p * x) - 1) ∂levyMeasure d k) p := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ Real.exp (q * x) - 1 - q * x)
    (F' := fun q x ↦ x * (Real.exp (q * x) - 1))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      Real.exp (q * x) - 1 - q * x).aestronglyMeasurable)
    (integrable_cgf_kernel_levyMeasure h hp)
    (by fun_prop : Continuous fun x ↦ x * (Real.exp (p * x) - 1)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx q hq
        exact norm_mul_exp_sub_one_le_z hq hx)
    ((integrable_sq_levyMeasure h).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert (hqx.exp.sub_const 1).sub hqx using 1; ring)
  exact hd.2

private lemma hasDerivAt_cgf_deriv1_levyMeasure {d k : ℕ} (h : IsAdmissible d k)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂levyMeasure d k)
      (∫ x, x ^ 2 * Real.exp (p * x) ∂levyMeasure d k) p := by
  have hint : Integrable (fun x : ℝ ↦ x * (Real.exp (p * x) - 1)) (levyMeasure d k) := by
    refine ((integrable_sq_levyMeasure h).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx
    exact norm_mul_exp_sub_one_le_z hp hx
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ x * (Real.exp (q * x) - 1))
    (F' := fun q x ↦ x ^ 2 * Real.exp (q * x))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      x * (Real.exp (q * x) - 1)).aestronglyMeasurable)
    hint
    (by fun_prop : Continuous fun x ↦ x ^ 2 * Real.exp (p * x)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx q hq
        exact norm_pow_mul_exp_le_z (le_refl 2) hq hx)
    ((integrable_sq_levyMeasure h).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert (hqx.exp.sub_const 1).const_mul x using 1; ring)
  exact hd.2

private lemma hasDerivAt_cgf_deriv_pow_levyMeasure {d k : ℕ} (h : IsAdmissible d k)
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, x ^ m * Real.exp (q * x) ∂levyMeasure d k)
      (∫ x, x ^ (m + 1) * Real.exp (p * x) ∂levyMeasure d k) p := by
  have hint : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (p * x)) (levyMeasure d k) := by
    refine ((integrable_sq_levyMeasure h).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx
    exact norm_pow_mul_exp_le_z hm hp hx
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ x ^ m * Real.exp (q * x))
    (F' := fun q x ↦ x ^ (m + 1) * Real.exp (q * x))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      x ^ m * Real.exp (q * x)).aestronglyMeasurable)
    hint
    (by fun_prop : Continuous fun x ↦ x ^ (m + 1) * Real.exp (p * x)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_levyMeasure d k] with x hx q hq
        exact norm_pow_mul_exp_le_z (by omega) hq hx)
    ((integrable_sq_levyMeasure h).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert hqx.exp.const_mul (x ^ m) using 1; rw [pow_succ]; ring)
  exact hd.2

private lemma iteratedDeriv_cgf_kernel_levyMeasure_eq_on {d k : ℕ} (h : IsAdmissible d k)
    (j : ℕ) :
    Set.EqOn
      (iteratedDeriv (j + 2)
        (fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂levyMeasure d k))
      (fun q : ℝ ↦ ∫ x, x ^ (j + 2) * Real.exp (q * x) ∂levyMeasure d k)
      (Set.Ioo (-1 : ℝ) 1) := by
  let K : ℝ → ℝ := fun q ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂levyMeasure d k
  have h1 : Set.EqOn (iteratedDeriv 1 K)
      (fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂levyMeasure d k) (Set.Ioo (-1 : ℝ) 1) := by
    intro p hp
    rw [iteratedDeriv_one]
    exact (hasDerivAt_cgf_kernel_levyMeasure h hp).deriv
  induction j with
  | zero =>
    intro p hp
    have hev : iteratedDeriv 1 K =ᶠ[𝓝 p]
        fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂levyMeasure d k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq ↦ h1 hq
    rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_cgf_deriv1_levyMeasure h hp).deriv
  | succ j ih =>
    intro p hp
    have hev : iteratedDeriv (j + 2) K =ᶠ[𝓝 p]
        fun q : ℝ ↦ ∫ x, x ^ (j + 2) * Real.exp (q * x) ∂levyMeasure d k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq ↦ ih hq
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_cgf_deriv_pow_levyMeasure h (by omega) hp).deriv

/-- `Z_{d,k}` is centred: its mean is `0` (`main.tex:156`). -/
theorem integral_id_zLaw {d k : ℕ} (h : IsAdmissible d k) :
    ∫ x : ℝ, x ∂zLaw d k h = 0 := by
  have hcgf : cgf id (zLaw d k h) =
      fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂levyMeasure d k :=
    funext (cgf_id_zLaw h)
  have hc1 : cumulant id 1 (zLaw d k h) = 0 := by
    rw [ProbabilityTheory.cumulant_def, hcgf, iteratedDeriv_one,
      (hasDerivAt_cgf_kernel_levyMeasure h (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)).deriv]
    simp
  rwa [ProbabilityTheory.cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_zLaw h)] at hc1

/-- Cumulant formula for `Z_{d,k}`: for `m ≥ 2`, `κ_m(Z_{d,k}) = ∫ x^m ∂ν_{d,k}`. -/
theorem cumulant_id_zLaw {d k : ℕ} (h : IsAdmissible d k) {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.cumulant id m (zLaw d k h) = ∫ x, x ^ m ∂levyMeasure d k := by
  have hcgf : cgf id (zLaw d k h) =
      fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂levyMeasure d k :=
    funext (cgf_id_zLaw h)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [ProbabilityTheory.cumulant_def, hcgf,
    iteratedDeriv_cgf_kernel_levyMeasure_eq_on h j
      (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)]
  simp only [zero_mul, Real.exp_zero, mul_one]

/-- The variance of `Z_{d,k}` equals `σ_{d,k}^2 = ∫ x^2 ∂ν_{d,k}` (`main.tex:169`, `L439`). -/
theorem variance_id_zLaw {d k : ℕ} (h : IsAdmissible d k) :
    ProbabilityTheory.variance id (zLaw d k h) = sigmaSq d k := by
  rw [← ProbabilityTheory.cumulant_two_eq_variance
      (zero_mem_interior_integrableExpSet_zLaw h),
    cumulant_id_zLaw h (le_refl 2), sigmaSq_def]

/-- `Z^*_{d,k}` is infinitely divisible with Kolmogorov Lévy measure `ν^*_{d,k}`. -/
theorem isInfinitelyDivisible_zStarLaw {d k : ℕ} (h : IsAdmissible d k) :
    IsInfinitelyDivisible (zStarLaw d k h) := by
  have heq : zStarLaw d k h = realLevyMeasure (kolmogorovTriplet (nuStar d k)
      (isLevyMeasure_nuStar h)) := by
    refine realLevyMeasure_eq_of_charFun fun t ↦ ?_
    rw [charFun_zStarLaw h t, realLevyExponent_kolmogorovTriplet (isLevyMeasure_nuStar h)
      (integrable_sq_nuStar h) t]
  rw [heq]
  exact isInfinitelyDivisible_realLevyMeasure _

/-- `Z^*_{d,k}` is centred: its mean is `0`. -/
theorem integral_id_zStarLaw {d k : ℕ} (h : IsAdmissible d k) :
    ∫ x : ℝ, x ∂zStarLaw d k h = 0 := by
  rw [zStarLaw_def, integral_map (by fun_prop : Measurable fun x : ℝ ↦ x / sigma d k).aemeasurable
    (by fun_prop)]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_id_zLaw h, zero_mul]

/-- The variance of `Z^*_{d,k} = Z_{d,k} / σ_{d,k}` equals `1` (`main.tex:441`). -/
theorem variance_id_zStarLaw {d k : ℕ} (h : IsAdmissible d k) :
    ProbabilityTheory.variance id (zStarLaw d k h) = 1 := by
  have hm : Measurable (fun x : ℝ ↦ x / sigma d k) := by fun_prop
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_zStarLaw h, sub_zero]
  rw [zStarLaw_def, integral_map hm.aemeasurable (by fun_prop)]
  have heq : ∫ x : ℝ, (x / sigma d k) ^ 2 ∂zLaw d k h =
      variance (fun x : ℝ ↦ x * (sigma d k)⁻¹) (zLaw d k h) := by
    rw [variance_eq_integral (by fun_prop : Measurable fun x : ℝ ↦ x * (sigma d k)⁻¹).aemeasurable]
    have hint0 : ∫ x : ℝ, x * (sigma d k)⁻¹ ∂zLaw d k h = 0 := by
      rw [integral_mul_const, integral_id_zLaw h, zero_mul]
    simp only [hint0, sub_zero, div_eq_mul_inv]
  rw [heq, variance_mul_const]
  change variance id (zLaw d k h) * (sigma d k)⁻¹ ^ 2 = 1
  rw [variance_id_zLaw h, inv_pow, sigma_sq h, mul_inv_cancel₀ (sigmaSq_pos h).ne']

/-! ### Common `EReal` and real asymptotic helpers -/

private lemma eventually_lt_of_coe_lt_liminf' {u : ℕ → ℝ} {a : ℝ}
    (h : (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop) :
    ∃ b : ℝ, a < b ∧ ∀ᶠ n in Filter.atTop, b < u n := by
  have hb : ∀ L : EReal, (a : EReal) < L → ∃ b : ℝ, a < b ∧ (b : EReal) < L := by
    intro L hL
    induction L using EReal.rec with
    | bot => exact False.elim (not_lt_bot hL)
    | top => exact ⟨a + 1, lt_add_one a, EReal.coe_lt_top (a + 1)⟩
    | coe r =>
      have har : a < r := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(a + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨b, hab, hbL⟩ := hb _ h
  exact ⟨b, hab, (Filter.eventually_lt_of_lt_liminf hbL).mono fun _ hn ↦
    EReal.coe_lt_coe_iff.mp hn⟩

private lemma coe_lt_liminf_of_eventually_lt {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ᶠ n in Filter.atTop, b < u n) :
    (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop := by
  have hle : (b : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (f := Filter.atTop) (by isBoundedDefault)
      (hu.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hab) hle

private lemma tendsto_natCast_atTop {d : ℕ → ℕ}
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp hd

private lemma tendsto_sqrt_atTop_real : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (fun x ↦ (Real.sqrt_eq_rpow x).symm)

private lemma tendsto_rpow_zero_nhds_one {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ c ^ f n) Filter.atTop (𝓝 1) := by
  simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow hf (Or.inl hc.ne')

private lemma tendsto_one_sub_const_rpow_div_two_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - c ^ t) / (2 * t)) (𝓝[≠] 0) (𝓝 (-Real.log c / 2)) := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log c * t)) (Real.log c) 0 := by
    simpa [mul_zero, Real.exp_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log c)).exp
  have hpow : HasDerivAt (fun t : ℝ ↦ c ^ t) (Real.log c) 0 :=
    hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ Real.rpow_def_of_pos hc t)
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hpow).const_mul (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) * Real.log c = -Real.log c / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [slope_def_field, Real.rpow_zero, sub_zero]; field_simp [ht]; ring

/-! ### Lemma `Le1`: `σ_{d_n, k_n} → 0` -/

private lemma sigmaSq_le_sqrt_mul_rpow_of_isAdmissible {d k : ℕ} (h : IsAdmissible d k) :
    sigmaSq d k ≤ (Real.sqrt Real.pi / 2) * Real.sqrt ((d - k : ℕ) : ℝ) *
      ((2 * Real.exp 1 * Real.pi) / ((d - k : ℕ) : ℝ)) ^ (((d - k : ℕ) : ℝ) / 2) := by
  set m : ℕ := d - k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have := h.one_le_sub; positivity
  have hm_cast : (m : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub h.lt.le
  set a : ℝ := (2 * (k : ℝ) - (d : ℝ) - 1) / 2
  set b : ℝ := (m : ℝ) / 2
  have ha : 1 / 2 ≤ a := by
    have : (1 : ℝ) ≤ ((2 * k - d - 1 : ℕ) : ℝ) := by exact_mod_cast h.one_le_two_mul_sub
    dsimp [a]; linarith [h.r_cast_eq]
  have hb : 1 / 2 ≤ b := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.one_le_sub
    dsimp [b]; linarith
  have hab : a + b = ((k : ℝ) - 1) / 2 := by dsimp [a, b]; rw [hm_cast]; ring
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos (by linarith)
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos (by linarith)
  have hGab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  have hgamma_ratio : Real.Gamma a / Real.Gamma (a + b) ≤ Real.pi / Real.Gamma b := by
    have h1 : Real.Gamma b * Real.Gamma a ≤ Real.Gamma (a + b) * Real.pi := by
      linarith [(div_le_div_iff₀ Real.pi_pos hGa).mp (gamma_div_pi_le_gamma_add_div_gamma ha hb)]
    exact (div_le_div_iff₀ hGab hGb).mpr (by linarith)
  have hsig : sigmaSq d k ≤ Real.pi ^ b * Real.pi / Real.Gamma b := by
    rw [sigmaSq_eq_gamma h, ← hm_cast, ← hab]
    change Real.pi ^ b * Real.Gamma a / Real.Gamma (a + b) ≤ _
    rw [mul_div_assoc]
    calc Real.pi ^ b * (Real.Gamma a / Real.Gamma (a + b))
        ≤ Real.pi ^ b * (Real.pi / Real.Gamma b) :=
          mul_le_mul_of_nonneg_left hgamma_ratio (Real.rpow_nonneg Real.pi_pos.le _)
      _ = Real.pi ^ b * Real.pi / Real.Gamma b := by ring
  have hdiv_stir := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.pi ^ b * Real.pi)
    (by positivity) (stirling_lower_bound (by linarith : 0 < b))
  have hsqrt_id : Real.sqrt (2 * Real.pi / b) = 2 * Real.sqrt Real.pi / Real.sqrt (m : ℝ) := by
    have h2b : 2 * Real.pi / b = (2 ^ 2 * Real.pi) / (m : ℝ) := by
      dsimp [b]; field_simp [hm_pos.ne']
    rw [h2b, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hrpow_id : Real.pi ^ b / (b / Real.exp 1) ^ b =
      ((2 * Real.exp 1 * Real.pi) / (m : ℝ)) ^ b := by
    have hbase : Real.pi / (b / Real.exp 1) = (2 * Real.exp 1 * Real.pi) / (m : ℝ) := by
      dsimp [b]; field_simp [hm_pos.ne']
    rw [← Real.div_rpow Real.pi_pos.le (by positivity : 0 ≤ b / Real.exp 1), hbase]
  have heq : Real.pi ^ b * Real.pi / (Real.sqrt (2 * Real.pi / b) * (b / Real.exp 1) ^ b) =
      (Real.sqrt Real.pi / 2) * Real.sqrt (m : ℝ) *
        ((2 * Real.exp 1 * Real.pi) / (m : ℝ)) ^ b := by
    rw [hsqrt_id, ← hrpow_id]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hpow_ne : (b / Real.exp 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hsp, hsm, hpow_ne]; rw [Real.sq_sqrt Real.pi_pos.le]
  exact (hsig.trans hdiv_stir).trans_eq heq

private lemma sigmaSq_le_of_sub_le {d k C₀ : ℕ} (h : IsAdmissible d k) (hle : d - k ≤ C₀)
    (hd : 2 * C₀ + 5 ≤ d) :
    sigmaSq d k ≤ Real.pi ^ ((C₀ : ℝ) / 2) / Real.sqrt (((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2) := by
  have hm_cast : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub h.lt.le
  have hdk_le : (d : ℝ) - (k : ℝ) ≤ (C₀ : ℝ) := by rw [← hm_cast]; exact_mod_cast hle
  have hd_cast : (2 * (C₀ : ℝ) + 5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1_le_dC : (1 : ℝ) ≤ ((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2 := by linarith
  set a : ℝ := (2 * (k : ℝ) - (d : ℝ) - 1) / 2
  set b : ℝ := ((d : ℝ) - (k : ℝ)) / 2
  have ha1_ge : ((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2 ≤ a - 1 := by dsimp [a]; linarith
  have hb : 1 / 2 ≤ b := by
    have : (1 : ℝ) ≤ (d : ℝ) - (k : ℝ) := by rw [← hm_cast]; exact_mod_cast h.one_le_sub
    dsimp [b]; linarith
  have hab : a + b = ((k : ℝ) - 1) / 2 := by dsimp [a, b]; ring
  have hwen := gamma_mul_sub_one_rpow_le_gamma_add (by linarith : 1 ≤ a) (by positivity : 0 ≤ b)
  have hsqrt_le : Real.sqrt (((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2) ≤ (a - 1) ^ b := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (by linarith) ha1_ge (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (h1_le_dC.trans ha1_ge) hb)
  have hgamma_le : Real.Gamma a / Real.Gamma (a + b) ≤
      1 / Real.sqrt (((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2) := by
    have h1 : Real.Gamma a / Real.Gamma (a + b) ≤ 1 / (a - 1) ^ b := by
      rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith))
        (Real.rpow_pos_of_pos (by linarith) b), one_mul]
      exact hwen
    exact h1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le)
  have hpi_le : Real.pi ^ b ≤ Real.pi ^ ((C₀ : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by dsimp [b]; linarith)
  have hgam_nn : 0 ≤ Real.Gamma a / Real.Gamma (a + b) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  rw [sigmaSq_eq_gamma h, ← hab, mul_div_assoc]
  calc Real.pi ^ b * (Real.Gamma a / Real.Gamma (a + b))
      ≤ Real.pi ^ ((C₀ : ℝ) / 2) * (1 / Real.sqrt (((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2)) :=
        mul_le_mul hpi_le hgamma_le hgam_nn (Real.rpow_nonneg Real.pi_pos.le _)
    _ = Real.pi ^ ((C₀ : ℝ) / 2) / Real.sqrt (((d : ℝ) - 2 * (C₀ : ℝ) - 3) / 2) := by ring

/-- Lemma `Le1` (`sigmaSq` form): for any admissible sequence `(d_n, k_n)` with `d_n → ∞`,
`σ_{d_n, k_n}^2 → 0`. -/
theorem tendsto_sigmaSq_zero {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ sigmaSq (d n) (k n)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  have h_decay0 : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt x * (1 / 2 : ℝ) ^ (x / 2))
      Filter.atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (Real.log 2 / 2)
      (div_pos (Real.log_pos one_lt_two) two_pos)
    refine h0.congr (fun x ↦ ?_)
    have hpow : (1 / 2 : ℝ) ^ (x / 2) = Real.exp (-(Real.log 2 / 2) * x) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; ring_nf
    rw [Real.sqrt_eq_rpow, hpow]
  have h_decay : Filter.Tendsto
      (fun x : ℝ ↦ (Real.sqrt Real.pi / 2) * Real.sqrt x * (1 / 2 : ℝ) ^ (x / 2))
      Filter.atTop (𝓝 0) := by
    simpa [mul_assoc] using h_decay0.const_mul (Real.sqrt Real.pi / 2)
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h_decay) ε₀ hε₀
  set C₀ : ℕ := Nat.ceil (max R (4 * Real.exp 1 * Real.pi)) + 1
  have hC₀_cast : max R (4 * Real.exp 1 * Real.pi) ≤ (C₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hd_real := tendsto_natCast_atTop hd
  have hbranch2_lim : Filter.Tendsto
      (fun n ↦ Real.pi ^ ((C₀ : ℝ) / 2) / Real.sqrt (((d n : ℝ) - 2 * (C₀ : ℝ) - 3) / 2))
      Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun n ↦ ((d n : ℝ) - 2 * (C₀ : ℝ) - 3) / 2)
        Filter.atTop Filter.atTop :=
      ((hd_real.atTop_add (tendsto_const_nhds (x := -(2 * (C₀ : ℝ) + 3)))).atTop_mul_const
        (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun n ↦ by ring)
    exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_real.comp hsub)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hd.eventually_ge_atTop (2 * C₀ + 5)).and (hbranch2_lim.eventually (gt_mem_nhds hε₀)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (sigmaSq_pos (hadm n))]
  rcases lt_or_ge C₀ (d n - k n) with hgt | hle
  · have hm_ge : (C₀ : ℝ) ≤ ((d n - k n : ℕ) : ℝ) := by exact_mod_cast hgt.le
    have hm_pos : (0 : ℝ) < ((d n - k n : ℕ) : ℝ) := by
      have := (hadm n).one_le_sub; positivity
    have hbase : (2 * Real.exp 1 * Real.pi) / ((d n - k n : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos two_pos]; linarith [le_max_right R (4 * Real.exp 1 * Real.pi)]
    have hpow := Real.rpow_le_rpow (by positivity) hbase
      (by positivity : 0 ≤ ((d n - k n : ℕ) : ℝ) / 2)
    have hbd := (sigmaSq_le_sqrt_mul_rpow_of_isAdmissible (hadm n)).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hR_m := hR ((d n - k n : ℕ) : ℝ) ((le_max_left R _).trans (hC₀_cast.trans hm_ge))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR_m
    exact hbd.trans_lt hR_m
  · exact (sigmaSq_le_of_sub_le (hadm n) hle (hN n hn).1).trans_lt (hN n hn).2

/-- Lemma `Le1`: for any admissible sequence `(d_n, k_n)` with `d_n → ∞`, `σ_{d_n, k_n} → 0`. -/
theorem tendsto_sigma_zero {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ sigma (d n) (k n)) Filter.atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_sigmaSq_zero hadm hd)
  rw [Real.sqrt_zero] at h
  exact h.congr (fun n ↦ (sigma_def (d n) (k n)).symm)

/-! ### Proposition `prop:k/d>1/2` -/

private lemma ratio_div_lower_of_tendsto_gt_half {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 1 / 2 < α)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 α))
    {ε : ℝ} (hε : 0 < ε) :
    let M : ℝ := 4 * Real.pi / (2 * α - 1)
    ∀ᶠ n in Filter.atTop,
      (1 - (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^
          (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) /
        (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) ≤
      (1 - (sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))) /
        ((((d n : ℝ) - (k n : ℝ)) / 2) /
          (((d n : ℝ) - (k n : ℝ)) / 2 + (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2)) := by
  intro M
  have hM : 0 < M := div_pos (by positivity) (by linarith)
  have hd_real := tendsto_natCast_atTop hd
  have hlim_q : Filter.Tendsto
      (fun n ↦ (k n : ℝ) / (d n : ℝ) - 1 / 2 - 3 / (2 * (d n : ℝ)))
      Filter.atTop (𝓝 ((2 * α - 1) / 2)) := by
    have h1 := (hk.sub_const (1 / 2 : ℝ)).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (hd_real.const_mul_atTop two_pos))
    convert h1 using 2; ring
  have hev1 : ∀ᶠ n in Filter.atTop,
      (2 * α - 1) / 4 ≤ (k n : ℝ) / (d n : ℝ) - 1 / 2 - 3 / (2 * (d n : ℝ)) :=
    hlim_q.eventually (le_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in Filter.atTop, 1 ≤ ((2 * α - 1) / 4) * (d n : ℝ) :=
    (hd_real.const_mul_atTop (by linarith : 0 < (2 * α - 1) / 4)).eventually_ge_atTop 1
  filter_upwards [hev1, hev2] with n hq_ge hdn_ge
  have hn := hadm n
  have hd_pos := hn.d_pos_real; have hk1 := hn.sub_one_pos_real; have hdk := hn.sub_pos_real
  set p_g : ℝ := (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2
  set q_g : ℝ := ((d n : ℝ) - (k n : ℝ)) / 2
  have hp_ge : ((2 * α - 1) / 4) * (d n : ℝ) ≤ p_g - 1 := by
    have h1 : ((k n : ℝ) / (d n : ℝ) - 1 / 2 - 3 / (2 * (d n : ℝ))) * (d n : ℝ) = p_g - 1 := by
      dsimp [p_g]; field_simp [hd_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hq_ge hd_pos.le]
  have hpq_pos : 0 < p_g + q_g := by dsimp [p_g, q_g]; linarith
  have hwen := gamma_mul_sub_one_rpow_le_gamma_add (by linarith : 1 ≤ p_g) (by positivity : 0 ≤ q_g)
  have hgamma_ratio : Real.Gamma p_g / Real.Gamma (p_g + q_g) ≤
      1 / (((2 * α - 1) / 4) * (d n : ℝ)) ^ q_g := by
    have h1 : Real.Gamma p_g / Real.Gamma (p_g + q_g) ≤ 1 / (p_g - 1) ^ q_g := by
      rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos hpq_pos)
        (Real.rpow_pos_of_pos (by linarith) q_g), one_mul]
      exact hwen
    exact h1.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hp_ge (by positivity)))
  have hsigSq_le : sigmaSq (d n) (k n) ≤ (M / (d n : ℝ)) ^ q_g := by
    have hsum : p_g + q_g = ((k n : ℝ) - 1) / 2 := by dsimp [p_g, q_g]; ring
    rw [sigmaSq_eq_gamma hn, ← hsum]
    change Real.pi ^ q_g * Real.Gamma p_g / Real.Gamma (p_g + q_g) ≤ _
    rw [mul_div_assoc]
    have heq : Real.pi ^ q_g * (1 / (((2 * α - 1) / 4) * (d n : ℝ)) ^ q_g) =
        (M / (d n : ℝ)) ^ q_g := by
      have hbase : Real.pi / (((2 * α - 1) / 4) * (d n : ℝ)) = M / (d n : ℝ) := by
        dsimp [M]; field_simp [hd_pos.ne']
      rw [mul_one_div, ← Real.div_rpow Real.pi_pos.le (by linarith), hbase]
    exact (mul_le_mul_of_nonneg_left hgamma_ratio (Real.rpow_nonneg Real.pi_pos.le _)).trans_eq heq
  set t : ℝ := ((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1))
  have hsig_rpow : sigma (d n) (k n) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≤ (M / (d n : ℝ)) ^ t := by
    have h1 : sigma (d n) (k n) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) =
        sigmaSq (d n) (k n) ^ (1 / ((k n : ℝ) - 1)) := by
      rw [← sigma_sq hn, ← Real.rpow_natCast (sigma (d n) (k n)) 2,
        ← Real.rpow_mul (sigma_pos hn).le]
      congr 1; push_cast; ring
    have h2 : ((M / (d n : ℝ)) ^ q_g) ^ (1 / ((k n : ℝ) - 1)) = (M / (d n : ℝ)) ^ t := by
      rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp [q_g, t]; field_simp [hk1.ne']
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (sigmaSq_pos hn).le hsigSq_le (by positivity)
  have heps_rpow : ε ^ ((2 : ℝ) / ((k n : ℝ) - 1)) =
      (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ)))) ^ t := by
    rw [← Real.rpow_mul hε.le]; congr 1; dsimp [t]; field_simp [hdk.ne', hk1.ne']; ring
  have hprod_le : (sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≤
      (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^ t := by
    rw [Real.mul_rpow (sigma_pos hn).le hε.le,
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (by positivity),
      heps_rpow, mul_comm ((ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ)))) ^ t)]
    exact mul_le_mul_of_nonneg_right hsig_rpow (Real.rpow_nonneg (Real.rpow_nonneg hε.le _) _)
  have hden_eq : ((d n : ℝ) - (k n : ℝ)) / 2 /
      (((d n : ℝ) - (k n : ℝ)) / 2 + (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2) =
      ((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1) := by
    rw [show ((d n : ℝ) - (k n : ℝ)) / 2 + (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2 =
      ((k n : ℝ) - 1) / 2 by ring]
    field_simp [hdk.ne', hk1.ne']
  rw [hden_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hprod_le 1) (div_pos hdk hk1).le

private lemma tendsto_tailSecondMoment_one_of_tendsto_gt_half {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 α))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) Filter.atTop (𝓝 1) := by
  rw [show (fun n ↦ tailSecondMoment (d n) (k n) ε) = fun n ↦
      TauCeti.regularizedIncompleteBeta (((d n : ℝ) - (k n : ℝ)) / 2)
        ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2)
        (1 - (sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1)))
    from funext fun n ↦ tailSecondMoment_eq_incompleteBeta (hadm n) hε]
  set p : ℕ → ℝ := fun n ↦ ((d n : ℝ) - (k n : ℝ)) / 2
  set q : ℕ → ℝ := fun n ↦ (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2
  set x : ℕ → ℝ := fun n ↦ 1 - (sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))
  have hp_pos : ∀ n, 0 < p n := fun n ↦ by dsimp [p]; linarith [(hadm n).sub_pos_real]
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by dsimp [q]; linarith [(hadm n).two_mul_sub_pos_real]
  have hd_real := tendsto_natCast_atTop hd
  have ht_lim : Filter.Tendsto (fun n ↦ ((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 ((1 - α) / (2 * α))) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub hk
    have hden : Filter.Tendsto (fun n ↦ 2 * ((k n : ℝ) / (d n : ℝ) - 1 / (d n : ℝ)))
        Filter.atTop (𝓝 (2 * α)) := by
      simpa [sub_zero] using
        (hk.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd_real)).const_mul 2
    refine (hnum.div hden (by linarith)).congr (fun n ↦ ?_)
    have hd_ne := (hadm n).d_pos_real.ne'; have hk1_ne := (hadm n).sub_one_pos_real.ne'
    dsimp only [Pi.div_apply]; field_simp [hd_ne, hk1_ne]
  have hlow := ratio_div_lower_of_tendsto_gt_half hadm hd hα hk hε
  set M : ℝ := 4 * Real.pi / (2 * α - 1)
  have hM : 0 < M := div_pos (by positivity) (by linarith)
  rcases lt_or_eq_of_le hα1 with hα_lt | rfl
  · have hp_top : Filter.Tendsto p Filter.atTop Filter.atTop := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hk).div_const 2).pos_mul_atTop
        (by linarith) hd_real
      refine h1.congr (fun n ↦ ?_)
      have hd_ne := (hadm n).d_pos_real.ne'; dsimp [p]; field_simp [hd_ne]
    have hsub_top : Filter.Tendsto (fun n ↦ (d n : ℝ) - (k n : ℝ)) Filter.atTop Filter.atTop :=
      (hp_top.const_mul_atTop two_pos).congr (fun n ↦ by dsimp [p]; ring)
    have hbase_lim : Filter.Tendsto
        (fun n ↦ ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_zero_nhds_one hε
        (tendsto_const_nhds.div_atTop hsub_top)).mul (tendsto_const_nhds.div_atTop hd_real)
    set c_exp : ℝ := (1 - α) / (4 * α)
    have hc_pos : 0 < c_exp := div_pos (by linarith) (by linarith)
    have hc_lt : c_exp < (1 - α) / (2 * α) :=
      div_lt_div_of_pos_left (sub_pos.mpr hα_lt) (by linarith) (by linarith)
    have hpow_lim : Filter.Tendsto (fun n ↦
        (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^
          (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n ↦
          (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^ c_exp)
          Filter.atTop (𝓝 0) := by
        simpa [Real.zero_rpow hc_pos.ne'] using hbase_lim.rpow_const (Or.inr hc_pos.le)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _) ?_
      filter_upwards [ht_lim.eventually (le_mem_nhds hc_lt),
        hbase_lim.eventually (ge_mem_nhds zero_lt_one)] with n htn hbn
      exact Real.rpow_le_rpow_of_exponent_ge
        (mul_pos (Real.rpow_pos_of_pos hε _) (div_pos hM (hadm n).d_pos_real)) hbn htn
    have hlb_lim : Filter.Tendsto (fun n ↦
        (1 - (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^
            (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) /
          (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1))) Filter.atTop (𝓝 (α / (1 - α))) := by
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_lim).div (ht_lim.const_mul 2)
        (by have := sub_pos.mpr hα_lt; positivity)
      have hlim_eq : (1 - 0) / (2 * ((1 - α) / (2 * α))) = α / (1 - α) := by
        field_simp [show (1 - α) ≠ 0 by linarith, show α ≠ 0 by linarith]; ring
      rw [hlim_eq] at hdiv
      refine hdiv.congr (fun n ↦ ?_)
      dsimp only [Pi.div_apply]
      congr 1
      have hk1_ne := (hadm n).sub_one_pos_real.ne'
      field_simp [hk1_ne]
    have hα_gt_one : 1 < α / (1 - α) := (one_lt_div (by linarith)).mpr (by linarith)
    set b : ℝ := (1 + α / (1 - α)) / 2
    have hb_lt : b < α / (1 - α) := by dsimp [b]; linarith
    have hev_b : ∀ᶠ n in Filter.atTop, b < x n / (p n / (p n + q n)) := by
      filter_upwards [hlow, hlb_lim.eventually (lt_mem_nhds hb_lt)] with n hln hbn
      exact hbn.trans_le hln
    exact tendsto_regularizedIncompleteBeta_one_of_one_lt_liminf hp_pos hq_pos
      (coe_lt_liminf_of_eventually_lt (by dsimp [b]; linarith) hev_b) hp_top
  · have hp_liminf : (0 : EReal) < Filter.liminf (fun n ↦ (p n : EReal)) Filter.atTop := by
      refine coe_lt_liminf_of_eventually_lt (by norm_num : (0 : ℝ) < 1 / 4) ?_
      refine Eventually.of_forall fun n ↦ ?_
      have : (1 : ℝ) ≤ (d n : ℝ) - (k n : ℝ) := by
        rw [← Nat.cast_sub (hadm n).lt.le]; exact_mod_cast (hadm n).one_le_sub
      dsimp [p]; linarith
    have heps_bd : ∀ n, ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) ≤ max 1 (ε ^ (4 : ℝ)) := by
      intro n
      have h1 : (1 : ℝ) ≤ (d n : ℝ) - (k n : ℝ) := by
        rw [← Nat.cast_sub (hadm n).lt.le]; exact_mod_cast (hadm n).one_le_sub
      have hexp : (4 : ℝ) / ((d n : ℝ) - (k n : ℝ)) ≤ 4 := div_le_self (by norm_num) h1
      rcases le_total 1 ε with hε1 | hε1
      · exact (Real.rpow_le_rpow_of_exponent_le hε1 hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_one hε.le hε1 (by positivity)).trans (le_max_left _ _)
    have hdiv_top : Filter.Tendsto (fun n ↦ x n / (p n / (p n + q n)))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]; intro K
      set c : ℝ := Real.exp (-2 * (K + 1))
      have hc : 0 < c := Real.exp_pos _
      have hM_lim : Filter.Tendsto (fun n ↦ max 1 (ε ^ (4 : ℝ)) * (M / (d n : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := max 1 (ε ^ (4 : ℝ)))).mul
          (tendsto_const_nhds.div_atTop hd_real)
      have hc_ev : ∀ᶠ n in Filter.atTop,
          ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ)) ≤ c :=
        (hM_lim.eventually (gt_mem_nhds hc)).mono fun n hn ↦
          (mul_le_mul_of_nonneg_right (heps_bd n) (by positivity)).trans hn.le
      have ht_nhds : Filter.Tendsto (fun n ↦ ((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))
          Filter.atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using ht_lim)
          (Eventually.of_forall fun n ↦
            (div_pos (hadm n).sub_pos_real (mul_pos two_pos (hadm n).sub_one_pos_real)).ne')
      have hslope_lim : Filter.Tendsto (fun n ↦
          (1 - c ^ (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) /
            (2 * (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))))
          Filter.atTop (𝓝 (K + 1)) := by
        rw [show K + 1 = -Real.log c / 2 by dsimp [c]; rw [Real.log_exp]; ring]
        exact (tendsto_one_sub_const_rpow_div_two_mul hc).comp ht_nhds
      filter_upwards [hlow, hc_ev,
        hslope_lim.eventually (lt_mem_nhds (by linarith : K < K + 1))] with n hln hcn hKn
      have hpow_le := Real.rpow_le_rpow (by positivity) hcn
        (div_pos (hadm n).sub_pos_real (mul_pos two_pos (hadm n).sub_one_pos_real)).le
      have hden_pos : 0 < ((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1) :=
        div_pos (hadm n).sub_pos_real (hadm n).sub_one_pos_real
      have h2t : 2 * (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1))) =
          ((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1) := by
        field_simp [(hadm n).sub_one_pos_real.ne']
      have hdiv_le : (1 - c ^ (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) /
            (2 * (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) ≤
          (1 - (ε ^ ((4 : ℝ) / ((d n : ℝ) - (k n : ℝ))) * (M / (d n : ℝ))) ^
              (((d n : ℝ) - (k n : ℝ)) / (2 * ((k n : ℝ) - 1)))) /
            (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) := by
        rw [h2t]; exact div_le_div_of_nonneg_right (sub_le_sub_left hpow_le 1) hden_pos.le
      exact hKn.le.trans (hdiv_le.trans hln)
    exact tendsto_regularizedIncompleteBeta_one_of_tendsto_div_atTop
      hp_pos hq_pos hdiv_top hp_liminf

/-- Proposition `prop:k/d>1/2`: if `(d_n, k_n)` is admissible with `d_n → ∞` and
`liminf (k_n / d_n) > 1 / 2`, then `J(d_n, k_n, ε) → 1` for every `ε > 0`. -/
theorem tendsto_tailSecondMoment_one_of_one_half_lt_liminf {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : (1 / 2 : EReal) <
      Filter.liminf (fun n ↦ (((k n : ℝ) / (d n : ℝ)) : EReal)) Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) Filter.atTop (𝓝 1) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmem : ∀ m, (k (ns m) : ℝ) / (d (ns m) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (hadm (ns m)).d_pos_real.le,
      (div_le_one (hadm (ns m)).d_pos_real).mpr (Nat.cast_lt.mpr (hadm (ns m)).lt).le⟩
  obtain ⟨α, hα_mem, ms, hms_mono, hms_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hsub_top := hns.comp hms_mono.tendsto_atTop
  obtain ⟨b, hb_gt, hb_ev⟩ := eventually_lt_of_coe_lt_liminf' hk
  have hb_le_α : b ≤ α := le_of_tendsto_of_tendsto tendsto_const_nhds hms_lim
    ((hsub_top.eventually hb_ev).mono fun _ h ↦ h.le)
  exact ⟨ms, tendsto_tailSecondMoment_one_of_tendsto_gt_half (fun m ↦ hadm (ns (ms m)))
    (hd.comp hsub_top) (hb_gt.trans_le hb_le_α) hα_mem.2 hms_lim hε⟩

end Papers.arxiv_2511_20519
