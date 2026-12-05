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
public import Papers.arxiv_2511_20519.InfinitelyDivisibleCLT
public import Papers.arxiv_2511_20519.BetaGammaBounds
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density

/-!
# Rescaling Limits of the Lévy Measure and Cumulants of the Limit Law

Formalizes Theorem `thm:rescaling_levy_measure` and the cumulant/moment formula (`eq:cumulants`)
for the limiting non-Gaussian infinitely divisible law $\widetilde Z^{(b)}$ from
`arXiv:2511.20519`, together with the counterexample to the erroneous sign/reality claim for
$\Psi^{(b)}(t)$ at `main.tex:685`, proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.integrableExpSet_id_limitZLaw`,
  `Papers.arxiv_2511_20519.zero_mem_interior_integrableExpSet_limitZLaw`,
  `Papers.arxiv_2511_20519.integrable_pow_limitZLaw`,
  `Papers.arxiv_2511_20519.cgf_id_limitZLaw`,
  `Papers.arxiv_2511_20519.cumulant_id_limitZLaw`,
  `Papers.arxiv_2511_20519.variance_id_limitZLaw`: exponential integrability, CGF, cumulants
  (`eq:cumulants`), finite moments of all orders, and unit variance for $\widetilde Z^{(b)}$.
* `Papers.arxiv_2511_20519.tendsto_levyDensity_div_sigmaSq_limitLevyDensity`,
  `Papers.arxiv_2511_20519.tendsto_charFun_tildeZLaw_limitZLaw`,
  `Papers.arxiv_2511_20519.thm_rescaling_levy_measure_part_a`,
  `Papers.arxiv_2511_20519.thm_rescaling_levy_measure_part_a_tendstoInDistribution`:
  fixed-codimension rescaling limit (`thm:rescaling_levy_measure`, Part (a)).
* `Papers.arxiv_2511_20519.thm_rescaling_levy_measure_part_b`,
  `Papers.arxiv_2511_20519.thm_rescaling_levy_measure_part_b_tendstoInDistribution`:
  diverging-codimension Gaussian rescaling limit (`thm:rescaling_levy_measure`, Part (b)).
* `Papers.arxiv_2511_20519.erratum_psi_not_in_Ioi`: disproof of the claim
  $\Psi^{(b)}(t) \in (0, \infty)$ for every $b \ge 1$ and $t \in \mathbb{R}$.

## Source correspondence

* `main.tex`:
  * Section 1 (`thm:rescaling_levy_measure`, L214–225).
  * Section 4 (`L618–725`, `eq:cumulants`).

## Formalization Notes

* `main.tex:685` claims $\Psi^{(b)}(t) \in (0, \infty)$ for each $t \in \mathbb{R}$, which is
  refuted by `Papers.arxiv_2511_20519.erratum_psi_not_in_Ioi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Exponential integrability, CGF, cumulants, and moments of `Z̃^{(b)}` -/

/-- Because `limitLevyMeasure b` is supported on `(0, 1)`, the exponential-integrability domain
`integrableExpSet id (limitZLaw b hb)` is all of `ℝ`. -/
theorem integrableExpSet_id_limitZLaw {b : ℕ} (hb : 1 ≤ b) :
    integrableExpSet id (limitZLaw b hb) = Set.univ := by
  rw [limitZLaw_def, integrableExpSet_id_realLevyMeasure, limitZTriplet_levyMeasure]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [IntegrableOn, Measure.restrict_eq_zero.mpr (limitLevyMeasure_abs_gt_one b)]
  exact integrable_zero_measure

/-- `0` lies in the interior of `integrableExpSet id (limitZLaw b hb)`. -/
theorem zero_mem_interior_integrableExpSet_limitZLaw {b : ℕ} (hb : 1 ≤ b) :
    (0 : ℝ) ∈ interior (integrableExpSet id (limitZLaw b hb)) := by
  rw [integrableExpSet_id_limitZLaw hb, interior_univ]
  exact Set.mem_univ 0

/-- `Z̃^{(b)}` has finite moments of all orders (`main.tex:222`, `L705`). -/
theorem integrable_pow_limitZLaw {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (limitZLaw b hb) :=
  ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_limitZLaw hb) m

/-- Cumulant-generating function formula for `limitZLaw b hb`:
`cgf id (limitZLaw b hb) p = ∫ x, (exp(px) - 1 - px) ∂limitLevyMeasure b`. -/
theorem cgf_id_limitZLaw {b : ℕ} (hb : 1 ≤ b) (p : ℝ) :
    cgf id (limitZLaw b hb) p =
      ∫ x, (Real.exp (p * x) - 1 - p * x) ∂limitLevyMeasure b := by
  have hp : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|}
      (limitZTriplet b hb).levyMeasure := by
    rw [IntegrableOn, limitZTriplet_levyMeasure,
      Measure.restrict_eq_zero.mpr (limitLevyMeasure_abs_gt_one b)]
    exact integrable_zero_measure
  rw [limitZLaw_def, cgf_id_realLevyMeasure (limitZTriplet b hb) hp, realLevyCumulant_def,
    limitZTriplet_drift, limitZTriplet_var, limitZTriplet_levyMeasure]
  simp only [zero_mul, zero_div, add_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx
  have hxabs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
  rw [Set.indicator_of_mem hxabs, id_eq]

private lemma norm_mul_exp_sub_one_le {p x : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x * (Real.exp (p * x) - 1)‖ ≤ Real.exp 1 * x ^ 2 := by
  have hpx_abs : |p * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx.1]
    nlinarith [abs_lt.mpr hp, hx.1, hx.2]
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

private lemma norm_pow_mul_exp_le {m : ℕ} (hm : 2 ≤ m) {p x : ℝ}
    (hp : p ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x ^ m * Real.exp (p * x)‖ ≤ Real.exp 1 * x ^ 2 := by
  have hpow : x ^ m ≤ x ^ 2 := pow_le_pow_of_le_one hx.1.le hx.2.le hm
  have hexp : Real.exp (p * x) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [hp.1, hp.2, hx.1, hx.2])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le m) (Real.exp_pos _).le)]
  exact (mul_le_mul hpow hexp (Real.exp_pos _).le (sq_nonneg x)).trans_eq (mul_comm _ _)

private lemma integrable_cgf_kernel_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x) - 1 - p * x) (limitLevyMeasure b) := by
  refine ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
  filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx
  have hpx_abs : |p * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx.1]
    nlinarith [abs_lt.mpr hp, hx.1, hx.2]
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hpsq : (p * x) ^ 2 ≤ x ^ 2 := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
    nlinarith [sq_nonneg x]
  rw [Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_sub_id_le hpx_abs).trans
    (hpsq.trans (le_mul_of_one_le_left (sq_nonneg x) hexp1))

private lemma hasDerivAt_cgf_kernel_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂limitLevyMeasure b)
      (∫ x, x * (Real.exp (p * x) - 1) ∂limitLevyMeasure b) p := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ Real.exp (q * x) - 1 - q * x)
    (F' := fun q x ↦ x * (Real.exp (q * x) - 1))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      Real.exp (q * x) - 1 - q * x).aestronglyMeasurable)
    (integrable_cgf_kernel_limitLevyMeasure hb hp)
    (by fun_prop : Continuous fun x ↦ x * (Real.exp (p * x) - 1)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx q hq
        exact norm_mul_exp_sub_one_le hq hx)
    ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert (hqx.exp.sub_const 1).sub hqx using 1; ring)
  exact h.2

private lemma hasDerivAt_cgf_deriv1_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂limitLevyMeasure b)
      (∫ x, x ^ 2 * Real.exp (p * x) ∂limitLevyMeasure b) p := by
  have hint : Integrable (fun x : ℝ ↦ x * (Real.exp (p * x) - 1)) (limitLevyMeasure b) := by
    refine ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx
    exact norm_mul_exp_sub_one_le hp hx
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ x * (Real.exp (q * x) - 1))
    (F' := fun q x ↦ x ^ 2 * Real.exp (q * x))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      x * (Real.exp (q * x) - 1)).aestronglyMeasurable)
    hint
    (by fun_prop : Continuous fun x ↦ x ^ 2 * Real.exp (p * x)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx q hq
        exact norm_pow_mul_exp_le (le_refl 2) hq hx)
    ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert (hqx.exp.sub_const 1).const_mul x using 1; ring)
  exact h.2

private lemma hasDerivAt_cgf_deriv_pow_limitLevyMeasure {b : ℕ} (hb : 1 ≤ b)
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun q : ℝ ↦ ∫ x, x ^ m * Real.exp (q * x) ∂limitLevyMeasure b)
      (∫ x, x ^ (m + 1) * Real.exp (p * x) ∂limitLevyMeasure b) p := by
  have hint : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (p * x)) (limitLevyMeasure b) := by
    refine ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1)).mono' (by fun_prop) ?_
    filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx
    exact norm_pow_mul_exp_le hm hp hx
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (x₀ := p)
    (F := fun q x ↦ x ^ m * Real.exp (q * x))
    (F' := fun q x ↦ x ^ (m + 1) * Real.exp (q * x))
    (bound := fun x ↦ Real.exp 1 * x ^ 2)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q ↦ (by fun_prop : Continuous fun x ↦
      x ^ m * Real.exp (q * x)).aestronglyMeasurable)
    hint
    (by fun_prop : Continuous fun x ↦ x ^ (m + 1) * Real.exp (p * x)).aestronglyMeasurable
    (by filter_upwards [ae_mem_Ioo_limitLevyMeasure b] with x hx q hq
        exact norm_pow_mul_exp_le (by omega) hq hx)
    ((integrable_sq_limitLevyMeasure hb).const_mul (Real.exp 1))
    (ae_of_all _ fun x q _ ↦ by
      have hqx : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      convert hqx.exp.const_mul (x ^ m) using 1; rw [pow_succ]; ring)
  exact h.2

private lemma iteratedDeriv_cgf_kernel_eq_on {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    Set.EqOn
      (iteratedDeriv (j + 2)
        (fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂limitLevyMeasure b))
      (fun q : ℝ ↦ ∫ x, x ^ (j + 2) * Real.exp (q * x) ∂limitLevyMeasure b)
      (Set.Ioo (-1 : ℝ) 1) := by
  let K : ℝ → ℝ := fun q ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂limitLevyMeasure b
  have h1 : Set.EqOn (iteratedDeriv 1 K)
      (fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂limitLevyMeasure b) (Set.Ioo (-1 : ℝ) 1) := by
    intro p hp
    rw [iteratedDeriv_one]
    exact (hasDerivAt_cgf_kernel_limitLevyMeasure hb hp).deriv
  induction j with
  | zero =>
    intro p hp
    have hev : iteratedDeriv 1 K =ᶠ[𝓝 p]
        fun q : ℝ ↦ ∫ x, x * (Real.exp (q * x) - 1) ∂limitLevyMeasure b :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq ↦ h1 hq
    rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_cgf_deriv1_limitLevyMeasure hb hp).deriv
  | succ j ih =>
    intro p hp
    have hev : iteratedDeriv (j + 2) K =ᶠ[𝓝 p]
        fun q : ℝ ↦ ∫ x, x ^ (j + 2) * Real.exp (q * x) ∂limitLevyMeasure b :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq ↦ ih hq
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_cgf_deriv_pow_limitLevyMeasure hb (by omega) hp).deriv

/-- Cumulant formula (`eq:cumulants`, `main.tex:696-705`) for `Z̃^{(b)}`:
for every `m ≥ 2`, `κ_m(Z̃^{(b)}) = (1 / (m - 1)) ^ (b / 2)`. -/
theorem cumulant_id_limitZLaw {b : ℕ} (hb : 1 ≤ b) {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.cumulant id m (limitZLaw b hb) =
      (1 / ((m : ℝ) - 1)) ^ ((b : ℝ) / 2) := by
  have hcgf : cgf id (limitZLaw b hb) =
      fun q : ℝ ↦ ∫ x, (Real.exp (q * x) - 1 - q * x) ∂limitLevyMeasure b :=
    funext (cgf_id_limitZLaw hb)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [ProbabilityTheory.cumulant_def, hcgf,
    iteratedDeriv_cgf_kernel_eq_on hb j (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)]
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact integral_pow_limitLevyMeasure hb hm

/-- Variance of `Z̃^{(b)}` equals `1` (`main.tex:222`, `L705`). -/
theorem variance_id_limitZLaw {b : ℕ} (hb : 1 ≤ b) :
    ProbabilityTheory.variance id (limitZLaw b hb) = 1 := by
  rw [← ProbabilityTheory.cumulant_two_eq_variance
      (zero_mem_interior_integrableExpSet_limitZLaw hb),
    cumulant_id_limitZLaw hb (le_refl 2)]
  norm_num

/-! ### Theorem `thm:rescaling_levy_measure`, Part (a): fixed codimension `d_n - k_n = b` -/

private lemma tendsto_rpow_slope_neg_log {x : ℝ} (hx0 : 0 < x) {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_zero : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 - x ^ u n) / u n) atTop (𝓝 (-Real.log x)) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ x ^ s) (Real.log x) 0 := by
    have heq : (fun s : ℝ ↦ x ^ s) = fun s : ℝ ↦ Real.exp (Real.log x * s) :=
      funext fun s ↦ Real.rpow_def_of_pos hx0 s
    rw [heq]
    have hd := ((hasDerivAt_id 0).const_mul (Real.log x)).exp
    simpa using hd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hu_nhds : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_zero
      (Eventually.of_forall fun n ↦ (hu_pos n).ne')
  have hneg := (hslope.comp hu_nhds).neg
  refine hneg.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, slope]
  rw [vsub_eq_sub, sub_zero, Real.rpow_zero, smul_eq_mul, inv_mul_eq_div]
  ring

private lemma tendsto_k_sub_one_atTop {b : ℕ} {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Tendsto d atTop atTop)
    (hdk : ∀ n, d n - k n = b) :
    Tendsto (fun n ↦ (k n : ℝ) - 1) atTop atTop := by
  have hk_nat : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop] at hd ⊢
    intro M
    obtain ⟨N, hN⟩ := hd (M + b)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn := hN n hn
    have hsub := hdk n
    have hlt := (hadm n).lt
    omega
  exact (tendsto_natCast_atTop_atTop.comp hk_nat).atTop_add tendsto_const_nhds

/-- Pointwise convergence of the rescaled Lévy densities `f_{d_n, k_n} / σ_{d_n, k_n}^2`
to `limitLevyDensity b` on `(0, 1)` when `d_n - k_n = b` is constant (`main.tex:635-643`). -/
theorem tendsto_levyDensity_div_sigmaSq_limitLevyDensity {b : ℕ}
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Tendsto d atTop atTop) (hdk : ∀ n, d n - k n = b)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ levyDensity (d n) (k n) x / sigmaSq (d n) (k n))
      atTop (𝓝 (limitLevyDensity b x)) := by
  have hb : 1 ≤ b := hdk 0 ▸ (hadm 0).one_le_sub
  have hk_top : Tendsto (fun n ↦ (k n : ℝ) - 1) atTop atTop :=
    tendsto_k_sub_one_atTop hadm hd hdk
  let p : ℕ → ℝ := fun n ↦ (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2
  have hp_top : Tendsto p atTop atTop := by
    have hp_eq : p = fun n ↦ ((k n : ℝ) - 1 - b) / 2 := by
      ext n
      have hsub : (d n : ℝ) - (k n : ℝ) = (b : ℝ) := by
        have := hdk n
        have hle := (hadm n).lt.le
        exact_mod_cast (by omega : (d n : ℤ) - (k n : ℤ) = (b : ℤ))
      dsimp [p]; linarith
    rw [hp_eq]
    exact (hk_top.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  have hsub_cast : ∀ n, (d n : ℝ) - (k n : ℝ) = (b : ℝ) := fun n ↦ by
    have := hdk n
    have hle := (hadm n).lt.le
    exact_mod_cast (by omega : (d n : ℤ) - (k n : ℤ) = (b : ℤ))
  have h_eq : (fun n ↦ levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) =
      fun n ↦ (Real.Gamma ((b : ℝ) / 2))⁻¹ *
        x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
        ((1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) / ((2 : ℝ) / ((k n : ℝ) - 1))) ^
          ((b : ℝ) / 2 - 1) *
        (Real.Gamma (p n + (b : ℝ) / 2) / (Real.Gamma (p n) * p n ^ ((b : ℝ) / 2))) *
        (2 * p n / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2) := by
    ext n
    rw [levyDensity_div_sigmaSq_eq (hadm n) hx, hsub_cast n]
    change (2 / ((k n : ℝ) - 1)) * x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
        (1 - x ^ (2 / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
        (Real.Gamma (p n + (b : ℝ) / 2) / (Real.Gamma (p n) * Real.Gamma ((b : ℝ) / 2))) = _
    have hk1 : 0 < (k n : ℝ) - 1 := (hadm n).sub_one_pos_real
    have hh : 0 < (2 : ℝ) / ((k n : ℝ) - 1) := div_pos zero_lt_two hk1
    have hnum : 0 ≤ 1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1)) :=
      sub_nonneg.mpr (Real.rpow_le_one hx.1.le hx.2.le hh.le)
    have hpn : 0 < p n := by dsimp [p]; linarith [(hadm n).two_mul_sub_pos_real]
    have hG1 : Real.Gamma (p n) ≠ 0 := (Real.Gamma_pos_of_pos hpn).ne'
    have hG2 : Real.Gamma ((b : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (b : ℝ) / 2)).ne'
    rw [Real.div_rpow hnum hh.le]
    have h2p : 2 * p n / ((k n : ℝ) - 1) = p n * ((2 : ℝ) / ((k n : ℝ) - 1)) := by ring
    rw [h2p, Real.mul_rpow hpn.le hh.le]
    have hpow_sub : ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2) /
        ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) =
        (2 : ℝ) / ((k n : ℝ) - 1) := by
      rw [← Real.rpow_sub hh]
      have hexp : (b : ℝ) / 2 - ((b : ℝ) / 2 - 1) = 1 := by ring
      rw [hexp, Real.rpow_one]
    have hpn_ne : p n ^ ((b : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpn _).ne'
    have hh_sub_ne : ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hh _).ne'
    symm
    have halg :
        (Real.Gamma ((b : ℝ) / 2))⁻¹ * x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
            ((1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) /
              ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1)) *
            (Real.Gamma (p n + (b : ℝ) / 2) / (Real.Gamma (p n) * p n ^ ((b : ℝ) / 2))) *
            (p n ^ ((b : ℝ) / 2) * ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2)) =
          (((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2) /
              ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1)) *
            x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
            (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
            (Real.Gamma (p n + (b : ℝ) / 2) / (Real.Gamma (p n) * Real.Gamma ((b : ℝ) / 2))) := by
      field_simp [hG1, hG2, hpn_ne, hh_sub_ne]
    rw [halg, hpow_sub]
  have h_b_div_k : Tendsto (fun n ↦ (b : ℝ) / ((k n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk_top
  have h_exp_lim : Tendsto (fun n ↦ x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)))
      atTop (𝓝 (x ^ (-2 : ℝ))) := by
    have hpow : Tendsto (fun n ↦ -1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) atTop (𝓝 (-2)) := by
      have heq : (fun n ↦ -1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) =
          fun n ↦ -2 - (b : ℝ) / ((k n : ℝ) - 1) := by
        ext n
        have hk1 : (k n : ℝ) - 1 ≠ 0 := (hadm n).sub_one_pos_real.ne'
        have hdk' : (d n : ℝ) = (k n : ℝ) + (b : ℝ) := by linarith [hsub_cast n]
        rw [hdk']
        field_simp [hk1]
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (-2 : ℝ))).sub h_b_div_k
    exact ((Real.continuousAt_const_rpow (a := x) (b := -2) hx.1.ne').tendsto).comp hpow
  have h_log_lim :
      Tendsto (fun n ↦ ((1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) /
        ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1))
        atTop (𝓝 ((-Real.log x) ^ ((b : ℝ) / 2 - 1))) := by
    have hslope := tendsto_rpow_slope_neg_log hx.1
      (u := fun n ↦ (2 : ℝ) / ((k n : ℝ) - 1))
      (fun n ↦ div_pos zero_lt_two (hadm n).sub_one_pos_real)
      (tendsto_const_nhds.div_atTop hk_top)
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
    exact ((Real.continuousAt_rpow_const (-Real.log x) ((b : ℝ) / 2 - 1)
      (Or.inl hlog_pos.ne')).tendsto).comp hslope
  have h_gam_lim :
      Tendsto (fun n ↦ Real.Gamma (p n + (b : ℝ) / 2) /
          (Real.Gamma (p n) * p n ^ ((b : ℝ) / 2)))
        atTop (𝓝 1) :=
    (tendsto_gamma_add_div_gamma_mul_rpow (by positivity : (0 : ℝ) ≤ (b : ℝ) / 2)).comp hp_top
  have h_ratio_lim :
      Tendsto (fun n ↦ (2 * p n / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n ↦ 2 * p n / ((k n : ℝ) - 1)) atTop (𝓝 1) := by
      have heq : (fun n ↦ 2 * p n / ((k n : ℝ) - 1)) =
          fun n ↦ 1 - (b : ℝ) / ((k n : ℝ) - 1) := by
        ext n
        have hk1 : (k n : ℝ) - 1 ≠ 0 := (hadm n).sub_one_pos_real.ne'
        have hdk' : (d n : ℝ) = (k n : ℝ) + (b : ℝ) := by linarith [hsub_cast n]
        dsimp [p]
        rw [hdk']
        field_simp [hk1]
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_b_div_k
    have hpow := ((Real.continuousAt_rpow_const (1 : ℝ) ((b : ℝ) / 2)
      (Or.inl one_ne_zero)).tendsto).comp hbase
    simpa only [Function.comp_def, Real.one_rpow] using hpow
  rw [h_eq, limitLevyDensity_of_mem_Ioo hx]
  have hprod :=
    ((((tendsto_const_nhds (x := (Real.Gamma ((b : ℝ) / 2))⁻¹)).mul h_exp_lim).mul
      h_log_lim).mul h_gam_lim).mul h_ratio_lim
  simpa [show ((b : ℝ) - 2) / 2 = (b : ℝ) / 2 - 1 by ring] using hprod

private lemma mul_one_sub_le_one_sub_rpow {x α : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : α * (1 - x) ≤ 1 - x ^ α := by
  have hmvt : ∃ c ∈ Set.Ioo x 1, α * c ^ (α - 1) = ((1 : ℝ) ^ α - x ^ α) / (1 - x) :=
    exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ α * t ^ (α - 1)) hx1
      (fun t ht ↦ (Real.continuousAt_rpow_const t α
        (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt)
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx0.trans ht.1).ne')
  rcases hmvt with ⟨c, ⟨hxc, hc1⟩, hslope⟩
  have hc0 : 0 < c := hx0.trans hxc
  have h1c : 1 ≤ c ^ (α - 1) := by
    calc (1 : ℝ) = c ^ (0 : ℝ) := (Real.rpow_zero c).symm
      _ ≤ c ^ (α - 1) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (sub_nonpos.mpr hα1)
  have hle : α ≤ (1 - x ^ α) / (1 - x) := by
    calc α ≤ α * c ^ (α - 1) := le_mul_of_one_le_right hα0 h1c
      _ = ((1 : ℝ) ^ α - x ^ α) / (1 - x) := hslope
      _ = (1 - x ^ α) / (1 - x) := by rw [Real.one_rpow]
  exact (le_div_iff₀ (sub_pos.mpr hx1)).mp hle

private lemma tildeZLaw_integrand_bound_exists {b : ℕ} (hb : 1 ≤ b)
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Tendsto d atTop atTop) (hdk : ∀ n, d n - k n = b) (t : ℝ) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioo (0 : ℝ) 1) volume ∧
      ∀ᶠ n in atTop, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ‖(levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) •
          (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
          bound x := by
  have hk_top : Tendsto (fun n ↦ (k n : ℝ) - 1) atTop atTop :=
    tendsto_k_sub_one_atTop hadm hd hdk
  have hsub_cast : ∀ n, (d n : ℝ) - (k n : ℝ) = (b : ℝ) := fun n ↦ by
    have := hdk n
    have hle := (hadm n).lt.le
    exact_mod_cast (by omega : (d n : ℤ) - (k n : ℤ) = (b : ℤ))
  have hev_ratio : ∀ᶠ n in atTop, ((d n : ℝ) - 1) / ((k n : ℝ) - 1) ≤ 3 / 2 := by
    have h_lim : Tendsto (fun n ↦ (b : ℝ) / ((k n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hk_top
    filter_upwards [h_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    have hk1 : (k n : ℝ) - 1 ≠ 0 := (hadm n).sub_one_pos_real.ne'
    have hdk' : (d n : ℝ) = (k n : ℝ) + (b : ℝ) := by linarith [hsub_cast n]
    rw [hdk']
    have heq : ((k n : ℝ) + (b : ℝ) - 1) / ((k n : ℝ) - 1) = 1 + (b : ℝ) / ((k n : ℝ) - 1) := by
      field_simp [hk1]; ring
    linarith
  have hcore : ∀ n, ((d n : ℝ) - 1) / ((k n : ℝ) - 1) ≤ 3 / 2 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ‖(levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) •
        (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
        (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma ((b : ℝ) / 2))) *
          x ^ (-1 / 2 : ℝ) * (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
          (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) := by
    intro n hn x hx
    have hk1 : 0 < (k n : ℝ) - 1 := (hadm n).sub_one_pos_real
    have h_pos_dens : 0 ≤ levyDensity (d n) (k n) x / sigmaSq (d n) (k n) :=
      div_nonneg (levyDensity_nonneg (hadm n) x) (sigmaSq_pos (hadm n)).le
    rw [norm_smul, Real.norm_of_nonneg h_pos_dens, levyDensity_div_sigmaSq_eq (hadm n) hx,
      hsub_cast n]
    have hg : ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I‖ ≤
        t ^ 2 * x ^ 2 := by
      have h1 := (norm_cexp_mul_I_sub_one_sub_le (t * x)).trans (min_le_right _ _)
      have h2 : (t * x) ^ 2 / 2 ≤ (t * x) ^ 2 := half_le_self (sq_nonneg _)
      linarith [h1, h2, show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]
    have hxpow : x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) * x ^ 2 ≤ x ^ (-1 / 2 : ℝ) := by
      have hmerge : x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) * x ^ 2 =
          x ^ (1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]
        congr 1; ring
      rw [hmerge]
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
    have hp_pos : 0 < (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2 := by
      linarith [(hadm n).two_mul_sub_pos_real]
    have hG_p : 0 < Real.Gamma ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos hp_pos
    have hG_b : 0 < Real.Gamma ((b : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgam :
        Real.Gamma ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2 + (b : ℝ) / 2) /
          (Real.Gamma ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2) * Real.Gamma ((b : ℝ) / 2)) ≤
          (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) / Real.Gamma ((b : ℝ) / 2) := by
      have hsum : (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2 + (b : ℝ) / 2 =
          ((k n : ℝ) - 1) / 2 := by linarith [hsub_cast n]
      have hle := gamma_add_le_gamma_mul_add_rpow hp_pos (by positivity : (0 : ℝ) ≤ (b : ℝ) / 2)
      rw [hsum] at hle ⊢
      rw [div_le_div_iff₀ (mul_pos hG_p hG_b) hG_b]
      nlinarith [hle, hG_b]
    set gam := Real.Gamma ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2 + (b : ℝ) / 2) /
      (Real.Gamma ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2) * Real.Gamma ((b : ℝ) / 2))
    have hnum_nn : 0 ≤ (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one hx.1.le hx.2.le (by positivity))) _
    have hgam_nn : 0 ≤ gam :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (mul_pos hG_p hG_b).le
    have hx_nn : 0 ≤ x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) := Real.rpow_nonneg hx.1.le _
    calc (2 / ((k n : ℝ) - 1) * x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
            (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) * gam) *
          ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I‖
        ≤ (2 / ((k n : ℝ) - 1) * x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) *
            (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) * gam) *
            (t ^ 2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hg
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hx_nn) hnum_nn) hgam_nn)
      _ = 2 * t ^ 2 / ((k n : ℝ) - 1) *
            (x ^ (-1 - ((d n : ℝ) - 1) / ((k n : ℝ) - 1)) * x ^ 2) *
            (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) * gam := by ring
      _ ≤ 2 * t ^ 2 / ((k n : ℝ) - 1) * x ^ (-1 / 2 : ℝ) *
            (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
            ((((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) / Real.Gamma ((b : ℝ) / 2)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxpow (by positivity)) hnum_nn)
            hgam hgam_nn
            (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)) hnum_nn)
      _ = (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma ((b : ℝ) / 2))) *
            x ^ (-1 / 2 : ℝ) * (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
            (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) := by
          field_simp [hk1.ne', hG_b.ne']
  rcases eq_or_lt_of_le hb with rfl | hb2
  · refine ⟨fun x ↦ (t ^ 2 / Real.Gamma (1 / 2 : ℝ)) *
        (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)), ?_, ?_⟩
    · exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by norm_num, by norm_num⟩).const_mul _
    · filter_upwards [hev_ratio] with n hn x hx
      have hk1 : 0 < (k n : ℝ) - 1 := (hadm n).sub_one_pos_real
      have hk3 : (3 : ℝ) ≤ k n := by exact_mod_cast (hadm n).three_le_right
      have hα0 : 0 < (2 : ℝ) / ((k n : ℝ) - 1) := by positivity
      have hα1 : (2 : ℝ) / ((k n : ℝ) - 1) ≤ 1 := (div_le_one hk1).mpr (by linarith)
      have hmvt := mul_one_sub_le_one_sub_rpow hx.1 hx.2 hα0.le hα1
      have hpos_mvt : 0 < (2 : ℝ) / ((k n : ℝ) - 1) * (1 - x) :=
        mul_pos hα0 (sub_pos.mpr hx.2)
      have hpow_le : (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((1 : ℝ) / 2 - 1) ≤
          ((2 : ℝ) / ((k n : ℝ) - 1) * (1 - x)) ^ ((1 : ℝ) / 2 - 1) := by
        rw [show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num]
        exact Real.rpow_le_rpow_of_nonpos hpos_mvt hmvt (by norm_num)
      have hsplit : ((2 : ℝ) / ((k n : ℝ) - 1) * (1 - x)) ^ ((1 : ℝ) / 2 - 1) =
          ((2 : ℝ) / ((k n : ℝ) - 1)) ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ) := by
        rw [show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num,
          Real.mul_rpow hα0.le (sub_nonneg.mpr hx.2.le)]
      have hinv_pow : ((2 : ℝ) / ((k n : ℝ) - 1)) ^ (-1 / 2 : ℝ) =
          (((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hα0.le, ← Real.inv_rpow hα0.le, inv_div]
      have hcancel : (2 / ((k n : ℝ) - 1)) *
          ((((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) * (((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity : 0 < ((k n : ℝ) - 1) / 2), add_halves, Real.rpow_one]
        field_simp [hk1.ne']
      have hstep := hcore n hn x hx
      rw [Nat.cast_one] at hstep
      have hG12 : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hc1 : 0 ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma (1 / 2 : ℝ))) *
          x ^ (-1 / 2 : ℝ) :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg t))
          (mul_nonneg hk1.le hG12.le)) (Real.rpow_nonneg hx.1.le _)
      have hk_half : 0 ≤ (((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) := by positivity
      have hexp12 : (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
      calc ‖(levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) •
            (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I)‖
          ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma (1 / 2 : ℝ))) * x ^ (-1 / 2 : ℝ) *
              (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((1 : ℝ) / 2 - 1) *
              (((k n : ℝ) - 1) / 2) ^ ((1 : ℝ) / 2) := hstep
        _ ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma (1 / 2 : ℝ))) * x ^ (-1 / 2 : ℝ) *
              (((2 : ℝ) / ((k n : ℝ) - 1) * (1 - x)) ^ ((1 : ℝ) / 2 - 1)) *
              (((k n : ℝ) - 1) / 2) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc1) hk_half
        _ = (t ^ 2 / Real.Gamma (1 / 2 : ℝ)) *
              (2 / ((k n : ℝ) - 1) *
                ((((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) * (((k n : ℝ) - 1) / 2) ^ (1 / 2 : ℝ))) *
              (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) := by
            rw [hsplit, hinv_pow, hexp12]
            field_simp [hk1.ne', hG12.ne']
        _ = (t ^ 2 / Real.Gamma (1 / 2 : ℝ)) *
              (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) := by
            rw [hcancel, mul_one]
  · refine ⟨fun x ↦ (t ^ 2 / Real.Gamma ((b : ℝ) / 2)) *
        (x ^ ((1 / 2 : ℝ) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1)), ?_, ?_⟩
    · exact (real_integrableOn_rpow_mul_neg_log_rpow (p := 1 / 2) (α := (b : ℝ) / 2)
        (by norm_num) (by positivity)).const_mul _
    · filter_upwards [hev_ratio] with n hn x hx
      have hk1 : 0 < (k n : ℝ) - 1 := (hadm n).sub_one_pos_real
      have hα0 : 0 < (2 : ℝ) / ((k n : ℝ) - 1) := by positivity
      have hb_exp : 0 ≤ (b : ℝ) / 2 - 1 := by
        have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
        linarith
      have hexp_le : 1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≤
          ((2 : ℝ) / ((k n : ℝ) - 1)) * (-Real.log x) := by
        have h1 := Real.add_one_le_exp ((2 : ℝ) / ((k n : ℝ) - 1) * Real.log x)
        have heq : Real.exp ((2 : ℝ) / ((k n : ℝ) - 1) * Real.log x) =
            x ^ ((2 : ℝ) / ((k n : ℝ) - 1)) := by
          rw [Real.rpow_def_of_pos hx.1, mul_comm]
        rw [heq] at h1
        linarith
      have hnum_nn : 0 ≤ 1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1)) :=
        sub_nonneg.mpr (Real.rpow_le_one hx.1.le hx.2.le hα0.le)
      have hlog_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
      have hpow_le : (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) ≤
          ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) *
            (-Real.log x) ^ ((b : ℝ) / 2 - 1) := by
        calc (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1)
            ≤ (((2 : ℝ) / ((k n : ℝ) - 1)) * (-Real.log x)) ^ ((b : ℝ) / 2 - 1) :=
              Real.rpow_le_rpow hnum_nn hexp_le hb_exp
          _ = ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) *
                (-Real.log x) ^ ((b : ℝ) / 2 - 1) :=
              Real.mul_rpow hα0.le hlog_nn
      have hcancel : (2 / ((k n : ℝ) - 1)) * ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) *
          (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) = 1 := by
        have h1 : (2 / ((k n : ℝ) - 1)) * ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) =
            ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2) := by
          nth_rw 1 [← Real.rpow_one (2 / ((k n : ℝ) - 1))]
          rw [← Real.rpow_add hα0]
          congr 1; ring
        rw [h1, ← Real.mul_rpow hα0.le (by positivity : 0 ≤ ((k n : ℝ) - 1) / 2)]
        have hmul1 : (2 : ℝ) / ((k n : ℝ) - 1) * (((k n : ℝ) - 1) / 2) = 1 := by
          field_simp [hk1.ne']
        rw [hmul1, Real.one_rpow]
      have hstep := hcore n hn x hx
      have hG : 0 < Real.Gamma ((b : ℝ) / 2) :=
        Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (b : ℝ) / 2)
      have hc2 : 0 ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma ((b : ℝ) / 2))) *
          x ^ (-1 / 2 : ℝ) :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg t))
          (mul_nonneg hk1.le hG.le)) (Real.rpow_nonneg hx.1.le _)
      have hk_pow : 0 ≤ (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) := by positivity
      have hexp12 : (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
      calc ‖(levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) •
            (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I)‖
          ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma ((b : ℝ) / 2))) * x ^ (-1 / 2 : ℝ) *
              (1 - x ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ ((b : ℝ) / 2 - 1) *
              (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) := hstep
        _ ≤ (2 * t ^ 2 / (((k n : ℝ) - 1) * Real.Gamma ((b : ℝ) / 2))) * x ^ (-1 / 2 : ℝ) *
              (((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) *
                (-Real.log x) ^ ((b : ℝ) / 2 - 1)) *
              (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc2) hk_pow
        _ = (t ^ 2 / Real.Gamma ((b : ℝ) / 2)) *
              ((2 / ((k n : ℝ) - 1)) * ((2 : ℝ) / ((k n : ℝ) - 1)) ^ ((b : ℝ) / 2 - 1) *
                (((k n : ℝ) - 1) / 2) ^ ((b : ℝ) / 2)) *
              (x ^ ((1 / 2 : ℝ) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1)) := by
            rw [hexp12]
            field_simp [hk1.ne', hG.ne']
        _ = (t ^ 2 / Real.Gamma ((b : ℝ) / 2)) *
              (x ^ ((1 / 2 : ℝ) - 1) * (-Real.log x) ^ ((b : ℝ) / 2 - 1)) := by
            rw [hcancel, mul_one]

/-- Pointwise convergence of characteristic functions `φ_{Z̃_{d_n, k_n}}(t) → φ_{Z̃^{(b)}}(t)`
for fixed codimension `d_n - k_n = b` (`main.tex:676-694`). -/
theorem tendsto_charFun_tildeZLaw_limitZLaw {b : ℕ} (hb : 1 ≤ b)
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Tendsto d atTop atTop) (hdk : ∀ n, d n - k n = b) (t : ℝ) :
    Tendsto (fun n ↦ charFun (tildeZLaw (d n) (k n) (hadm n)) t)
      atTop (𝓝 (charFun (limitZLaw b hb) t)) := by
  let g : ℝ → ℂ := fun x ↦
    Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I
  obtain ⟨bound, hbound_int, hbound_ev⟩ :=
    tildeZLaw_integrand_bound_exists hb hadm hd hdk t
  have hmeas_F : ∀ n, AEStronglyMeasurable
      (fun x : ℝ ↦ (levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) • g x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
    (((measurable_levyDensity (d n) (k n)).div_const _).smul
      (by fun_prop : Continuous g).measurable).aestronglyMeasurable.restrict
  have hlim_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦ (levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) • g x)
        atTop (𝓝 (limitLevyDensity b x • g x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (tendsto_levyDensity_div_sigmaSq_limitLevyDensity hadm hd hdk hx).smul_const (g x)
  have hbound_ae : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖(levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) • g x‖ ≤ bound x := by
    filter_upwards [hbound_ev] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hn x hx
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas_F) hbound_ae hbound_int hlim_ae
  have h_tilde_eq : ∀ n, ∫ x, g x ∂tildeLevyMeasure (d n) (k n) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (levyDensity (d n) (k n) x / sigmaSq (d n) (k n)) • g x := by
    intro n
    rw [tildeLevyMeasure_eq_withDensity (hadm n),
      TauCeti.Probability.integral_withDensity_ofReal
        ((measurable_levyDensity (d n) (k n)).div_const _).aemeasurable
        (ae_of_all _ fun x ↦ div_nonneg (levyDensity_nonneg (hadm n) x)
          (sigmaSq_pos (hadm n)).le)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [levyDensity_of_notMem_Ioo hx]
  have h_limit_eq : ∫ x, g x ∂limitLevyMeasure b =
      ∫ x in Set.Ioo (0 : ℝ) 1, limitLevyDensity b x • g x := by
    rw [integral_limitLevyMeasure_eq hb g]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [limitLevyDensity_of_notMem_Ioo hx]
  simp_rw [charFun_tildeZLaw, charFun_limitZLaw]
  change Tendsto (fun n ↦ Complex.exp (∫ x, g x ∂tildeLevyMeasure (d n) (k n))) atTop
    (𝓝 (Complex.exp (∫ x, g x ∂limitLevyMeasure b)))
  simp_rw [h_tilde_eq, h_limit_eq]
  exact (Complex.continuous_exp.tendsto _).comp hint_lim

/-- Law-level version of Theorem `thm:rescaling_levy_measure`, Part (a) (`main.tex:218-222`):
if `d_n - k_n = b ≥ 1` is constant and `d_n → ∞`, then `Z̃_{d_n, k_n} → Z̃^{(b)}` in law. -/
theorem thm_rescaling_levy_measure_part_a {b : ℕ} (hb : 1 ≤ b)
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Tendsto d atTop atTop) (hdk : ∀ n, d n - k n = b) :
    Tendsto (fun n ↦ (tildeZLaw (d n) (k n) (hadm n)).toProbabilityMeasure) atTop
      (𝓝 ((limitZLaw b hb).toProbabilityMeasure)) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simpa only [Measure.coe_toProbabilityMeasure] using
    tendsto_charFun_tildeZLaw_limitZLaw hb hadm hd hdk t

/-- Random-variable version of Theorem `thm:rescaling_levy_measure`, Part (a)
(`main.tex:218-222`): convergence in distribution `Z̃_n → Z̃^{(b)}`. -/
theorem thm_rescaling_levy_measure_part_a_tendstoInDistribution {b : ℕ} (hb : 1 ≤ b)
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Tendsto d atTop atTop) (hdk : ∀ n, d n - k n = b)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ztilde : ∀ n, Ω n → ℝ}
    (hZtilde : ∀ n, HasLaw (Ztilde n) (tildeZLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Zlim : Ω' → ℝ} (hZlim : HasLaw Zlim (limitZLaw b hb) P') :
    TendstoInDistribution Ztilde atTop Zlim P P' := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hZtilde n).aemeasurable) hZlim.aemeasurable fun t ↦ ?_
  have hmap : ∀ n, (P n).map (Ztilde n) = tildeZLaw (d n) (k n) (hadm n) :=
    fun n ↦ (hZtilde n).map_eq
  simp_rw [hmap, hZlim.map_eq]
  exact tendsto_charFun_tildeZLaw_limitZLaw hb hadm hd hdk t

/-! ### Theorem `thm:rescaling_levy_measure`, Part (b): diverging codimension `d_n - k_n → ∞` -/

private lemma tendsto_tildeLevyMeasure_tail_sq_zero
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hsub : Tendsto (fun n ↦ d n - k n) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂tildeLevyMeasure (d n) (k n))
      atTop (𝓝 0) := by
  have heq : (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂tildeLevyMeasure (d n) (k n)) =
      fun n ↦ TauCeti.regularizedIncompleteBeta
        (((d n : ℝ) - (k n : ℝ)) / 2) ((2 * (k n : ℝ) - (d n : ℝ) - 1) / 2)
        (1 - ε ^ ((2 : ℝ) / ((k n : ℝ) - 1))) :=
    funext fun n ↦ integral_sq_gt_tildeLevyMeasure_eq_incompleteBeta (hadm n) hε
  rw [heq]
  let p : ℕ → ℝ := fun n ↦ ((d n : ℝ) - (k n : ℝ)) / 2
  let q : ℕ → ℝ := fun n ↦ (2 * (k n : ℝ) - (d n : ℝ) - 1) / 2
  let x : ℕ → ℝ := fun n ↦ 1 - ε ^ ((2 : ℝ) / ((k n : ℝ) - 1))
  have hp : ∀ n, 0 < p n := fun n ↦ by dsimp [p]; linarith [(hadm n).sub_pos_real]
  have hq : ∀ n, 0 < q n := fun n ↦ by dsimp [q]; linarith [(hadm n).two_mul_sub_pos_real]
  have hsub_real : Tendsto (fun n ↦ (d n : ℝ) - (k n : ℝ)) atTop atTop := by
    have hcast : (fun n ↦ (d n : ℝ) - (k n : ℝ)) = fun n ↦ ((d n - k n : ℕ) : ℝ) := by
      ext n; exact (Nat.cast_sub (hadm n).lt.le).symm
    rw [hcast]
    exact tendsto_natCast_atTop_atTop.comp hsub
  have hp_top : Tendsto p atTop atTop := hsub_real.atTop_div_const zero_lt_two
  have hk_top : Tendsto (fun n ↦ (k n : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hsub_real
    have h2k : d n + 1 < 2 * k n := (hadm n).two_mul_gt
    have hle : (d n - k n : ℕ) ≤ k n - 1 := by omega
    have hsub' : (d n : ℝ) - (k n : ℝ) = ((d n - k n : ℕ) : ℝ) :=
      (Nat.cast_sub (hadm n).lt.le).symm
    have hk' : (k n : ℝ) - 1 = ((k n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hadm n).one_le_right, Nat.cast_one]
    rw [hsub', hk']
    exact_mod_cast hle
  have hs_zero : Tendsto (fun n ↦ (2 : ℝ) / ((k n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk_top
  have hslope : Tendsto (fun n ↦ (1 - ε ^ ((2 : ℝ) / ((k n : ℝ) - 1))) /
      ((2 : ℝ) / ((k n : ℝ) - 1))) atTop (𝓝 (-Real.log ε)) :=
    tendsto_rpow_slope_neg_log hε (fun n ↦ div_pos zero_lt_two (hadm n).sub_one_pos_real)
      hs_zero
  have hratio_zero : Tendsto (fun n ↦ x n / (p n / (p n + q n))) atTop (𝓝 0) := by
    have hident : (fun n ↦ x n / (p n / (p n + q n))) =
        fun n ↦ (2 / ((d n : ℝ) - (k n : ℝ))) *
          ((1 - ε ^ ((2 : ℝ) / ((k n : ℝ) - 1))) / ((2 : ℝ) / ((k n : ℝ) - 1))) := by
      ext n
      have hdk_pos : (d n : ℝ) - (k n : ℝ) ≠ 0 := (hadm n).sub_pos_real.ne'
      have hk1 : (k n : ℝ) - 1 ≠ 0 := (hadm n).sub_one_pos_real.ne'
      have hpq : p n + q n = ((k n : ℝ) - 1) / 2 := by dsimp [p, q]; ring
      dsimp [x]
      rw [hpq]
      dsimp [p]
      field_simp [hdk_pos, hk1]
    rw [hident]
    simpa using (tendsto_const_nhds.div_atTop hsub_real).mul hslope
  have hlimsup : Filter.limsup (fun n ↦ ((x n / (p n / (p n + q n))) : EReal)) atTop <
      (1 : EReal) := by
    have hev : ∀ᶠ n in atTop, ((x n / (p n / (p n + q n))) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
      filter_upwards [hratio_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
      exact EReal.coe_le_coe_iff.mpr hn.le
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  exact tendsto_regularizedIncompleteBeta_zero_of_limsup_lt_one hp hq hlimsup hp_top

/-- Law-level version of Theorem `thm:rescaling_levy_measure`, Part (b) (`main.tex:223`):
if `d_n - k_n → ∞`, then `Z̃_{d_n, k_n} → 𝒩(0, 1)` in law. -/
theorem thm_rescaling_levy_measure_part_b {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hsub : Tendsto (fun n ↦ d n - k n) atTop atTop) :
    Tendsto (fun n ↦ (tildeZLaw (d n) (k n) (hadm n)).toProbabilityMeasure) atTop
      (𝓝 ((gaussianReal 0 1).toProbabilityMeasure)) :=
  tendsto_gaussianReal_of_levy_tail_sq_tendsto_zero
    (fun n t ↦ charFun_tildeZLaw (hadm n) t)
    (fun n ↦ integral_sq_tildeLevyMeasure (hadm n))
    (fun _ hε ↦ tendsto_tildeLevyMeasure_tail_sq_zero hadm hsub hε)

/-- Random-variable version of Theorem `thm:rescaling_levy_measure`, Part (b) (`main.tex:223`):
convergence in distribution `Z̃_n → 𝒩(0, 1)` when `d_n - k_n → ∞`. -/
theorem thm_rescaling_levy_measure_part_b_tendstoInDistribution
    {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hsub : Tendsto (fun n ↦ d n - k n) atTop atTop)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ztilde : ∀ n, Ω n → ℝ}
    (hZtilde : ∀ n, HasLaw (Ztilde n) (tildeZLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution Ztilde atTop W P P' :=
  tendstoInDistribution_gaussianReal_of_levy_tail_sq_tendsto_zero
    (fun n ↦ (hZtilde n).aemeasurable) hW
    (fun n t ↦ by rw [(hZtilde n).map_eq, charFun_tildeZLaw (hadm n) t])
    (fun n ↦ integral_sq_tildeLevyMeasure (hadm n))
    (fun _ hε ↦ tendsto_tildeLevyMeasure_tail_sq_zero hadm hsub hε)

/-! ### Erratum counterexample (`main.tex:685`) -/

/-- Counterexample refuting `main.tex:685`, which claims $\Psi^{(b)}(t) \in (0, \infty)$:
for every $b \ge 1$ and every $t \in \mathbb{R}$,
$\mathrm{Re}\,\Psi^{(b)}(t) = \int (\cos(tx) - 1)\,\mathrm{d}\widetilde\nu^{(b)}(x) \le 0$,
so $\Psi^{(b)}(t) \notin (0, \infty)$. -/
theorem erratum_psi_not_in_Ioi {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    let ψ : ℂ := ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
      ((t * x : ℝ) : ℂ) * Complex.I) ∂limitLevyMeasure b
    ¬ (0 < ψ.re ∧ ψ.im = 0) := by
  intro ψ ⟨hre, _⟩
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
      ((t * x : ℝ) : ℂ) * Complex.I) (limitLevyMeasure b) :=
    integrable_cexp_sub_one_sub_id_of_sq (isLevyMeasure_limitLevyMeasure hb)
      (integrable_sq_limitLevyMeasure hb) t
  have hre_eq : ψ.re =
      ∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I).re ∂limitLevyMeasure b :=
    (integral_re hint).symm
  have hnonpos : ∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
      ((t * x : ℝ) : ℂ) * Complex.I).re ∂limitLevyMeasure b ≤ 0 := by
    refine integral_nonpos_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hcos : (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I).re = Real.cos (t * x) - 1 := by
      rw [Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hcos]
    exact sub_nonpos.mpr (Real.cos_le_one (t * x))
  linarith

end Papers.arxiv_2511_20519
