module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modeling of
   stochastic processes in $L_p(T)$ using orthogonal polynomials", arXiv:2503.17532,
   https://arxiv.org/abs/2503.17532, DOI: https://doi.org/10.13189/ujam.2014.020304. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubPhiSpace
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# $\varphi$-Sub-Gaussian $L_p(0, T)$ Modeling Error Bounds

Formalizes the piecewise quadratic-power Kozachenko–Ostrovsky generating function
$\varphi(t) = t^2 / \gamma$ ($|t| < 1$), $|t|^\gamma / \gamma$ ($|t| \ge 1$) for $\gamma > 2$,
its sharp $L^r(\Omega)$ moment bounds, the general $L_p(0, T)$ reliability-and-accuracy error
theorem via Minkowski's integral inequality, its $L^2(\Omega)$-convergent series specialization
(with both $1$-indexed and $0$-indexed variants), an explicit Gaussian counterexample to the
unscaled $\delta$ condition for $L_p(0, T)$ accuracy, and a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2503_17532.mokliachukPhi`: piecewise quadratic-power generating function
  (`isSubPhiConvex_mokliachukPhi`, `isConvOrder_mokliachukPhi_two`).
* `Papers.arxiv_2503_17532.eLpNorm_le_of_hasSubPhiMGF_mokliachukPhi`,
  `Papers.arxiv_2503_17532.integral_abs_rpow_le_of_hasSubPhiMGF_mokliachukPhi`: sharp
  $L^r(\Omega)$ moment bounds for `HasSubPhiMGF (mokliachukPhi γ) ⊤ Z τ P`.
* `Papers.arxiv_2503_17532.subPhi_lp_error_bound`,
  `Papers.arxiv_2503_17532.subPhi_lp_error_bound_rpow`,
  `Papers.arxiv_2503_17532.ae_integrableOn_lp_of_subPhiENorm`: general $L_p(0, T)$
  reliability-and-accuracy bounds.
* `Papers.arxiv_2503_17532.subPhiENorm_sub_le_of_tendsto_L2`,
  `Papers.arxiv_2503_17532.modelingError_lp_bound`,
  `Papers.arxiv_2503_17532.modelingError_lp_bound₀`: series specialization for
  $L^2(\Omega)$-convergent orthogonal expansions and truncated models.
* `Papers.arxiv_2503_17532.theorem2_unscaled_delta_counterexample`,
  `Papers.arxiv_2503_17532.theorem2_repaired_nonvacuous`: Gaussian counterexample to unscaled
  $\delta$ and Rademacher joint non-vacuity witness.

## Source correspondence

* `main.tex`, Section 1, Theorem 2:
  `mokliachukPhi`, `subPhi_lp_error_bound`, `modelingError_lp_bound`, `modelingError_lp_bound₀`.

## Formalization Notes

* In `main.tex` (`arXiv:2503.17532v1`, Theorem 2 `\label{lp_g2}`,
  display after `c_N`), the right-hand side writes $\delta$ instead of $\delta^p$ in
  $c_N \le \delta / (\beta \ln \frac{2}{\alpha})^{p/\beta}$ and
  $c_N < \delta / p^{p(1-1/\gamma)}$ when targeting $L_p(0, T)$ accuracy $\delta$. The
  counterexample `theorem2_unscaled_delta_counterexample` establishes that the unscaled $\delta$
  condition fails for the $L_p(0, T)$-norm event, while `modelingError_lp_bound` proves the bound
  with $\delta^p$ and `subPhi_lp_error_bound_rpow` proves the unscaled $\delta$ bound for the
  $p$-th-power event.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_17532

/-! ### Piecewise quadratic-power generator `mokliachukPhi` -/

section Generator

/-- The piecewise quadratic-power generating function
$\varphi(t) = t^2 / \gamma$ for $|t| < 1$ and $|t|^\gamma / \gamma$ for $|t| \ge 1$. -/
def mokliachukPhi (γ t : ℝ) : ℝ := if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ

lemma mokliachukPhi_def (γ t : ℝ) :
    mokliachukPhi γ t = if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ := rfl

@[grind =]
lemma mokliachukPhi_apply (γ t : ℝ) :
    mokliachukPhi γ t = if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ := rfl

lemma mokliachukPhi_of_abs_lt_one {γ t : ℝ} (ht : |t| < 1) :
    mokliachukPhi γ t = t ^ 2 / γ :=
  ite_eq_left ht

lemma mokliachukPhi_of_one_le_abs {γ t : ℝ} (ht : 1 ≤ |t|) :
    mokliachukPhi γ t = |t| ^ γ / γ :=
  ite_eq_right (not_lt.mpr ht)

lemma even_mokliachukPhi (γ t : ℝ) : mokliachukPhi γ (-t) = mokliachukPhi γ t := by
  simp [mokliachukPhi, abs_neg]

@[simp]
lemma mokliachukPhi_zero (γ : ℝ) : mokliachukPhi γ 0 = 0 := by
  simp [mokliachukPhi]

lemma mokliachukPhi_eq_max {γ : ℝ} (hγ : 2 ≤ γ) (t : ℝ) :
    mokliachukPhi γ t = max (t ^ 2 / γ) (|t| ^ γ / γ) := by
  have hγpos : 0 < γ := by linarith
  by_cases ht : |t| < 1
  · rw [mokliachukPhi_of_abs_lt_one ht, max_eq_left]
    refine div_le_div_of_nonneg_right ?_ hγpos.le
    calc |t| ^ γ ≤ |t| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht.le
          (by norm_num) hγ
      _ = t ^ 2 := by rw [Real.rpow_two, sq_abs]
  · have h1 : 1 ≤ |t| := not_lt.mp ht
    rw [mokliachukPhi_of_one_le_abs h1, max_eq_right]
    refine div_le_div_of_nonneg_right ?_ hγpos.le
    calc t ^ 2 = |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
      _ ≤ |t| ^ γ := Real.rpow_le_rpow_of_exponent_le h1 hγ

theorem continuous_mokliachukPhi {γ : ℝ} (hγ : 2 < γ) : Continuous (mokliachukPhi γ) := by
  have hγ0 : 0 ≤ γ := by linarith
  refine Continuous.congr ?_ (fun t ↦ (mokliachukPhi_eq_max hγ.le t).symm)
  exact ((continuous_pow 2).div_const γ).max
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hγ0).div_const γ)

private lemma abs_convex_combo_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| :=
  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

theorem convexOn_mokliachukPhi {γ : ℝ} (hγ : 2 < γ) :
    ConvexOn ℝ Set.univ (mokliachukPhi γ) := by
  have hγpos : 0 < γ := by linarith
  have h1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / γ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
          a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid
      have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
      linarith
    calc (a * x + b * y) ^ 2 / γ ≤ (a * x ^ 2 + b * y ^ 2) / γ :=
          div_le_div_of_nonneg_right hsq hγpos.le
      _ = a * (x ^ 2 / γ) + b * (y ^ 2 / γ) := by ring
  have h2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ γ / γ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpow := (convexOn_rpow (by linarith : (1 : ℝ) ≤ γ)).2
      (abs_nonneg x) (abs_nonneg y) ha hb hab
    simp only [smul_eq_mul] at hpow
    have hle := (Real.rpow_le_rpow (abs_nonneg _) (abs_convex_combo_le ha hb)
      hγpos.le).trans hpow
    calc |a * x + b * y| ^ γ / γ ≤ (a * |x| ^ γ + b * |y| ^ γ) / γ :=
          div_le_div_of_nonneg_right hle hγpos.le
      _ = a * (|x| ^ γ / γ) + b * (|y| ^ γ / γ) := by ring
  refine (h1.sup h2).congr fun t _ ↦ ?_
  exact (mokliachukPhi_eq_max hγ.le t).symm

theorem isSubPhiConvex_mokliachukPhi {γ : ℝ} (hγ : 2 < γ) :
    IsSubPhiConvex (mokliachukPhi γ) ⊤ := by
  have hγpos : 0 < γ := by linarith
  refine ⟨by simp, fun x _ ↦ even_mokliachukPhi γ x, mokliachukPhi_zero γ,
    (continuous_mokliachukPhi hγ).continuousOn, ?_, ?_,
    ⟨1 / γ, 1 / γ, 1, by positivity, by positivity, zero_lt_one, fun x hx _ ↦ ?_⟩⟩
  · rw [subPhiDom_top]; exact convexOn_mokliachukPhi hγ
  · intro x hx y hy hxy
    simp only [subPhiPosDom_top, Set.mem_Ici] at hx hy
    rw [mokliachukPhi_eq_max hγ.le x, mokliachukPhi_eq_max hγ.le y]
    have hsq : x ^ 2 / γ < y ^ 2 / γ := div_lt_div_of_pos_right (by nlinarith) hγpos
    have hrp : |x| ^ γ / γ < |y| ^ γ / γ := by
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx hxy hγpos) hγpos
    exact max_lt_max hsq hrp
  · rw [mokliachukPhi_of_abs_lt_one hx]
    constructor <;> linarith [show 1 / γ * x ^ 2 = x ^ 2 / γ by ring]

theorem isConvOrder_mokliachukPhi_two {γ : ℝ} (hγ : 2 < γ) :
    IsConvOrder (mokliachukPhi γ) ⊤ 2 := by
  have hγpos : 0 < γ := by linarith
  rw [isConvOrder_iff, show {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < ⊤} = Set.Ici 0
    by ext; simp]
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x / γ) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul]; rw [show (a * x + b * y) / γ = a * (x / γ) + b * (y / γ) by ring]⟩
  have hrp : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (γ / 2) / γ) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      (convexOn_rpow (by linarith : (1 : ℝ) ≤ γ / 2)).smul (inv_nonneg.mpr hγpos.le)
  refine (hlin.sup hrp).congr fun x hx ↦ ?_
  simp only [Set.mem_Ici] at hx
  dsimp only [Pi.sup_apply]
  rw [mokliachukPhi_eq_max hγ.le, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx,
    abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul hx,
    show (1 : ℝ) / 2 * γ = γ / 2 by ring]

end Generator

/-! ### Sharp $L^r(\Omega)$ moment bounds -/

section MomentBounds

variable {Ω : Type*} [MeasurableSpace Ω]

lemma hasSubPhiMGF_of_subPhiENorm_le {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hφ : IsSubPhiConvex φ lam₀) (hZ : subPhiENorm φ lam₀ Z P ≤ (τ : ℝ≥0∞)) :
    HasSubPhiMGF φ lam₀ Z τ P := by
  have hfin : subPhiENorm φ lam₀ Z P < ⊤ := lt_of_le_of_lt hZ ENNReal.coe_lt_top
  have hmgf := hasSubPhiMGF_of_subPhiENorm_lt_top hφ.lam₀_pos hφ.map_zero hφ.continuousOn hfin
  refine hmgf.mono hφ ?_
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]
  exact hZ

private lemma aemeasurable_of_hasSubPhiMGF {φ : ℝ → ℝ} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hZ : HasSubPhiMGF φ ⊤ Z τ P) : AEMeasurable Z P := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ from zero_le) with hτ | hτ
  · rw [← hτ] at hZ
    exact aemeasurable_zero.congr hZ.ae_eq_zero_of_zero.symm
  · have hτpos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    have hint := (hZ.2 hτ (1 / (τ : ℝ)) ENNReal.ofReal_lt_top).1
    exact aemeasurable_of_aemeasurable_exp_mul (one_div_pos.mpr hτpos).ne'
      hint.1.aemeasurable

theorem eLpNorm_le_of_hasSubPhiMGF_mokliachukPhi {γ β r : ℝ} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β) (hr : 1 ≤ r)
    (hZ : HasSubPhiMGF (mokliachukPhi γ) ⊤ Z τ P) :
    eLpNorm Z (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (2 ^ (1 / r) * (r / Real.exp 1) ^ (1 / β) * (τ : ℝ)) := by
  have hr0 : 0 < r := by linarith
  have hγ0 : 0 < γ := by linarith
  set u : ℝ := r ^ (1 / γ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hr0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow hr (by positivity)
  have hphi_u : mokliachukPhi γ u = r / γ := by
    rw [mokliachukPhi_of_one_le_abs (by rwa [abs_of_pos hu0]), abs_of_pos hu0]
    dsimp only [u]
    rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
  have hbase := eLpNorm_le_of_hasSubPhiMGF hZ (isSubPhiConvex_mokliachukPhi hγ)
    hr0 hu0 ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at hbase
  refine hbase.trans_eq ?_
  congr 1
  have h1β : 1 / β = 1 - 1 / γ := by
    simpa [one_div] using hγβ.one_sub_inv.symm
  have hr_div_u : r / u = r ^ (1 / β) := by
    rw [h1β, Real.rpow_sub hr0, Real.rpow_one]
  have hexp_eq : Real.exp (mokliachukPhi γ u / r) / Real.exp 1 = (Real.exp 1)⁻¹ ^ (1 / β) := by
    rw [hphi_u, div_div, mul_comm γ r, ← div_div, div_self hr0.ne', ← Real.exp_sub,
      show (1 : ℝ) / γ - 1 = -(1 / β) by linarith, ← Real.exp_one_rpow (-(1 / β)),
      Real.rpow_neg (Real.exp_pos 1).le, Real.inv_rpow (Real.exp_pos 1).le]
  calc 2 ^ (1 / r) * (r / (Real.exp 1 * u)) * Real.exp (mokliachukPhi γ u / r) * (τ : ℝ)
      = 2 ^ (1 / r) * ((r / u) * (Real.exp (mokliachukPhi γ u / r) / Real.exp 1)) * (τ : ℝ) := by
        ring
    _ = 2 ^ (1 / r) * (r ^ (1 / β) * (Real.exp 1)⁻¹ ^ (1 / β)) * (τ : ℝ) := by
        rw [hr_div_u, hexp_eq]
    _ = 2 ^ (1 / r) * (r / Real.exp 1) ^ (1 / β) * (τ : ℝ) := by
        rw [← Real.mul_rpow hr0.le (inv_nonneg.mpr (Real.exp_pos 1).le), ← div_eq_mul_inv]

theorem integral_abs_rpow_le_of_hasSubPhiMGF_mokliachukPhi {γ β r : ℝ} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β) (hr : 1 ≤ r)
    (hZ : HasSubPhiMGF (mokliachukPhi γ) ⊤ Z τ P) :
    Integrable (fun ω ↦ |Z ω| ^ r) P ∧
      ∫ ω, |Z ω| ^ r ∂P ≤ 2 * (r / Real.exp 1) ^ (r / β) * (τ : ℝ) ^ r := by
  have hr0 : 0 < r := by linarith
  have hβ0 : 0 < β := hγβ.symm.pos
  have hZ_meas : AEStronglyMeasurable Z P := (aemeasurable_of_hasSubPhiMGF hZ).aestronglyMeasurable
  have h_elp := eLpNorm_le_of_hasSubPhiMGF_mokliachukPhi hγ hγβ hr hZ
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hZ_meas, ENNReal.toReal_ofReal hr0.le] at h_elp
  have h_pow := ENNReal.rpow_le_rpow h_elp hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le] at h_pow
  have hrpow_eq : (2 ^ (1 / r) * (r / Real.exp 1) ^ (1 / β) * (τ : ℝ)) ^ r =
      2 * (r / Real.exp 1) ^ (r / β) * (τ : ℝ) ^ r := by
    rw [Real.mul_rpow (by positivity) τ.coe_nonneg,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hr0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  rw [hrpow_eq] at h_pow
  have h_lint : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ r) ∂P ≤
      ENNReal.ofReal (2 * (r / Real.exp 1) ^ (r / β) * (τ : ℝ) ^ r) := by
    refine le_of_eq_of_le ?_ h_pow
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  have h_int : Integrable (fun ω ↦ |Z ω| ^ r) P := by
    have hZ_abs : AEMeasurable (fun ω ↦ |Z ω| ^ r) P :=
      (continuous_abs.measurable.comp_aemeasurable hZ_meas.aemeasurable).pow_const r
    refine ⟨hZ_abs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
    exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
  refine ⟨h_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ by positivity)]
  exact h_lint

theorem eLpNorm_le_of_subPhiENorm_mokliachukPhi {γ β r : ℝ} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β) (hr : 1 ≤ r)
    (hZ : subPhiENorm (mokliachukPhi γ) ⊤ Z P ≤ (τ : ℝ≥0∞)) :
    eLpNorm Z (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (2 ^ (1 / r) * (r / Real.exp 1) ^ (1 / β) * (τ : ℝ)) :=
  eLpNorm_le_of_hasSubPhiMGF_mokliachukPhi hγ hγβ hr
    (hasSubPhiMGF_of_subPhiENorm_le (isSubPhiConvex_mokliachukPhi hγ) hZ)

theorem integral_abs_rpow_le_of_subPhiENorm_mokliachukPhi {γ β r : ℝ} {Z : Ω → ℝ} {τ : ℝ≥0}
    {P : Measure Ω} (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β) (hr : 1 ≤ r)
    (hZ : subPhiENorm (mokliachukPhi γ) ⊤ Z P ≤ (τ : ℝ≥0∞)) :
    Integrable (fun ω ↦ |Z ω| ^ r) P ∧
      ∫ ω, |Z ω| ^ r ∂P ≤ 2 * (r / Real.exp 1) ^ (r / β) * (τ : ℝ) ^ r :=
  integral_abs_rpow_le_of_hasSubPhiMGF_mokliachukPhi hγ hγβ hr
    (hasSubPhiMGF_of_subPhiENorm_le (isSubPhiConvex_mokliachukPhi hγ) hZ)

end MomentBounds

/-! ### General $L_p(0, T)$ reliability-and-accuracy error bounds -/

section GeneralLpBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aestronglyMeasurable_uncurry_swap {P : Measure Ω} {μ₀ : Measure ℝ}
    [SFinite P] [SFinite μ₀] {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) (μ₀.prod P)) :
    AEStronglyMeasurable (fun z : Ω × ℝ ↦ Y z.2 z.1) (P.prod μ₀) :=
  hY.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := P) (ν := μ₀)).quasiMeasurePreserving

private lemma aemeasurable_ofReal_abs_rpow_swap {P : Measure Ω} {μ₀ : Measure ℝ} {p : ℝ}
    {Y : ℝ → Ω → ℝ} (hY_swap : AEStronglyMeasurable (fun z : Ω × ℝ ↦ Y z.2 z.1) (P.prod μ₀)) :
    AEMeasurable (Function.uncurry fun ω t ↦ ENNReal.ofReal (|Y t ω| ^ p)) (P.prod μ₀) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuous_abs.measurable.comp_aemeasurable hY_swap.aemeasurable).pow_const p)

private lemma lintegral_minkowski_subPhi_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β r : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hpr : p ≤ r) {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Icc 0 T)).prod P))
    {τ : ℝ → ℝ≥0}
    (hY_sub : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞))
    (hτ_int : IntegrableOn (fun t ↦ (τ t : ℝ) ^ p) (Set.Icc 0 T) volume) :
    ∫⁻ ω, (∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p) ∂P ≤
      ENNReal.ofReal (2 * (r / Real.exp 1) ^ (r / β) *
        (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) ^ (r / p)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := hp.trans hpr
  have hβ0 : 0 < β := hγβ.symm.pos
  have hrp1 : 1 ≤ r / p := (one_le_div hp0).mpr hpr
  have hpr0 : 0 ≤ p / r := by positivity
  set μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hY_swap := aestronglyMeasurable_uncurry_swap hY
  have hf_meas := aemeasurable_ofReal_abs_rpow_swap (p := p) hY_swap
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := μ₀)
    (f := fun ω t ↦ ENNReal.ofReal (|Y t ω| ^ p)) hf_meas hrp1
  rw [one_div_div] at hmink
  have h_inner : ∀ᵐ t ∂μ₀, (∫⁻ ω, (ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p) ∂P) ^ (p / r) ≤
      ENNReal.ofReal (2 ^ (p / r) * (r / Real.exp 1) ^ (p / β) * (τ t : ℝ) ^ p) := by
    filter_upwards [hY_sub] with t ht
    have h_mom := integral_abs_rpow_le_of_subPhiENorm_mokliachukPhi hγ hγβ hr1 ht
    have h_lint_t : ∫⁻ ω, (ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p) ∂P =
        ENNReal.ofReal (∫ ω, |Y t ω| ^ r ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal h_mom.1 (ae_of_all _ fun _ ↦ by positivity)]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne']
    rw [h_lint_t]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h_mom.2) hpr0).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr0]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), show r / β * (p / r) = p / β by field_simp,
      ← Real.rpow_mul (τ t).coe_nonneg, mul_div_cancel₀ _ hr0.ne']
  have hc_nn : 0 ≤ ∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p :=
    integral_nonneg fun _ ↦ by positivity
  have hτ_meas : AEMeasurable (fun t ↦ ENNReal.ofReal ((τ t : ℝ) ^ p)) μ₀ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hτ_int.aestronglyMeasurable.aemeasurable
  have h_rhs : ∫⁻ t in Set.Icc 0 T, (∫⁻ ω, (ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p) ∂P) ^ (p / r) ≤
      ENNReal.ofReal (2 ^ (p / r) * (r / Real.exp 1) ^ (p / β) *
        ∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) := by
    refine (lintegral_mono_ae h_inner).trans_eq ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 ^ (p / r) * (r / Real.exp 1) ^ (p / β))]
    rw [lintegral_const_mul'' _ hτ_meas]
    change ENNReal.ofReal (2 ^ (p / r) * (r / Real.exp 1) ^ (p / β)) *
        ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal ((τ t : ℝ) ^ p) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hτ_int (ae_of_all _ fun _ ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have h_tot := hmink.trans h_rhs
  have h_final := ENNReal.rpow_le_rpow h_tot (by positivity : 0 ≤ r / p)
  rw [← ENNReal.rpow_mul, show p / r * (r / p) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h_final
  refine h_final.trans_eq ?_
  congr 1
  rw [Real.mul_rpow (by positivity) hc_nn, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), show p / r * (r / p) = 1 by field_simp, Real.rpow_one,
    ← Real.rpow_mul (by positivity), show p / β * (r / p) = r / β by field_simp]

theorem ae_integrableOn_lp_of_subPhiENorm {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Icc 0 T)).prod P))
    {τ : ℝ → ℝ≥0}
    (hY_sub : ∀ t ∈ Set.Icc 0 T, subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞))
    (hτ_int : IntegrableOn (fun t ↦ (τ t : ℝ) ^ p) (Set.Icc 0 T) volume) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t ↦ |Y t ω| ^ p) (Set.Icc 0 T) volume := by
  have hp0 : 0 < p := by linarith
  set μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  set β : ℝ := Real.conjExponent γ
  have hγβ : Real.HolderConjugate γ β := .conjExponent (by linarith)
  have hY_ae : ∀ᵐ t ∂μ₀, subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞) :=
    ae_restrict_of_forall_mem measurableSet_Icc hY_sub
  have h_bound := lintegral_minkowski_subPhi_bound hp hγ hγβ le_rfl hY hY_ae hτ_int
  rw [div_self hp0.ne'] at h_bound
  simp only [ENNReal.rpow_one] at h_bound
  have hY_swap := aestronglyMeasurable_uncurry_swap hY
  have h_fin : ∀ᵐ ω ∂P, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (|Y t ω| ^ p) < ⊤ := by
    have hf_meas := aemeasurable_ofReal_abs_rpow_swap (p := p) hY_swap
    exact ae_lt_top' (hf_meas.lintegral_prod_right')
      (lt_of_le_of_lt h_bound ENNReal.ofReal_lt_top).ne
  have h_slice : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t ↦ Y t ω) μ₀ := by
    set g := hY_swap.aemeasurable.mk _
    have hg_meas : Measurable g := hY_swap.aemeasurable.measurable_mk
    have h_ae : ∀ᵐ z ∂P.prod μ₀, Y z.2 z.1 = g z := hY_swap.aemeasurable.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae] with ω hω
    exact (hg_meas.comp measurable_prodMk_left).aestronglyMeasurable.congr
      (hω.mono fun t ht ↦ ht.symm)
  filter_upwards [h_fin, h_slice] with ω hω_fin hω_meas
  have h_abs_p : AEMeasurable (fun t ↦ |Y t ω| ^ p) μ₀ :=
    (continuous_abs.measurable.comp_aemeasurable hω_meas.aemeasurable).pow_const p
  refine ⟨h_abs_p.aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]

private lemma subPhi_lp_error_bound_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Icc 0 T)).prod P))
    {τ : ℝ → ℝ≥0}
    (hY_sub : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞))
    (hτ_int : IntegrableOn (fun t ↦ (τ t : ℝ) ^ p) (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) ≤ δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) ≤ δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} ≤ α := by
  have hp0 : 0 < p := by linarith
  have hβ0 : 0 < β := hγβ.symm.pos
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  set c : ℝ := ∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p
  set r : ℝ := max p (β * Real.log (2 / α))
  have hpr : p ≤ r := le_max_left _ _
  have hr_log : β * Real.log (2 / α) ≤ r := le_max_right _ _
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have h1β : 1 - 1 / γ = 1 / β := by simpa [one_div] using hγβ.one_sub_inv
  have hc_r : c ≤ δ ^ p / r ^ (p / β) := by
    dsimp only [r]
    rcases le_total p (β * Real.log (2 / α)) with hle | hge
    · simpa [max_eq_right hle] using hc1
    · rw [max_eq_left hge, ← mul_one_div p β, ← h1β]; exact hc2
  set μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hY_swap := aestronglyMeasurable_uncurry_swap hY
  have hf_meas := aemeasurable_ofReal_abs_rpow_swap (p := p) hY_swap
  have hG_meas : AEMeasurable
      (fun ω ↦ (∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p)) P :=
    (hf_meas.lintegral_prod_right').pow_const (r / p)
  have h_mink := lintegral_minkowski_subPhi_bound hp hγ hγβ hpr hY hY_sub hτ_int
  have h_sub : {ω | δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} ⊆
      {ω | ENNReal.ofReal (δ ^ r) ≤
        (∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p)} := by
    intro ω hω
    change δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p) at hω
    have h_pos_int : 0 < ∫ t in Set.Icc 0 T, |Y t ω| ^ p := by
      by_contra hle; push Not at hle
      have h0 : ∫ t in Set.Icc 0 T, |Y t ω| ^ p = 0 :=
        le_antisymm hle (integral_nonneg fun _ ↦ by positivity)
      rw [h0, Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hω
      linarith
    have h_int_ω : IntegrableOn (fun t ↦ |Y t ω| ^ p) (Set.Icc 0 T) volume := by
      by_contra hn
      change ¬ Integrable (fun t ↦ |Y t ω| ^ p) (volume.restrict (Set.Icc 0 T)) at hn
      rw [integral_undef hn] at h_pos_int
      exact lt_irrefl 0 h_pos_int
    have h_pow_p : δ ^ p < ∫ t in Set.Icc 0 T, |Y t ω| ^ p := by
      have h1 := Real.rpow_lt_rpow hδ.le hω hp0
      rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hp0.ne',
        Real.rpow_one] at h1
    have h_pow_r : δ ^ r ≤ (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (r / p) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hδ.le p) h_pow_p.le (by positivity : 0 ≤ r / p)
      rwa [← Real.rpow_mul hδ.le, mul_div_cancel₀ _ hp0.ne'] at h1
    change ENNReal.ofReal (δ ^ r) ≤ (∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (|Y t ω| ^ p)) ^ (r / p)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_ω (ae_of_all _ fun _ ↦ by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h_pow_r
  have h_markov := mul_meas_ge_le_lintegral₀ hG_meas (ENNReal.ofReal (δ ^ r))
  have h_meas_le : P {ω | δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} ≤
      ENNReal.ofReal (2 * (r / Real.exp 1) ^ (r / β) * c ^ (r / p) / δ ^ r) := by
    have hδr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ r) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ r)
    have h1 := mul_le_mul_right (measure_mono (μ := P) h_sub) (ENNReal.ofReal (δ ^ r))
    have h2 := h1.trans (h_markov.trans h_mink)
    rw [mul_comm] at h2
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hδr_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hδ r)] at h2
    exact h2
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ by positivity
  have h_real_le : P.real {ω | δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} ≤
      2 * (r / Real.exp 1) ^ (r / β) * c ^ (r / p) / δ ^ r := by
    rw [Measure.real_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) h_meas_le
  refine h_real_le.trans ?_
  have hc_div : c / δ ^ p ≤ 1 / r ^ (p / β) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hδ p) (Real.rpow_pos_of_pos hr0 _), one_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)).mp hc_r
  have hc_pow : c ^ (r / p) / δ ^ r ≤ r ^ (-(r / β)) := by
    calc c ^ (r / p) / δ ^ r
        = c ^ (r / p) / (δ ^ p) ^ (r / p) := by
          rw [← Real.rpow_mul hδ.le, mul_div_cancel₀ _ hp0.ne']
      _ = (c / δ ^ p) ^ (r / p) := (Real.div_rpow hc_nn (Real.rpow_nonneg hδ.le p) (r / p)).symm
      _ ≤ (1 / r ^ (p / β)) ^ (r / p) :=
          Real.rpow_le_rpow (by positivity) hc_div (by positivity)
      _ = r ^ (-(r / β)) := by
          rw [one_div, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le,
            show -(p / β) * (r / p) = -(r / β) by field_simp]
  calc 2 * (r / Real.exp 1) ^ (r / β) * c ^ (r / p) / δ ^ r
      = 2 * (r / Real.exp 1) ^ (r / β) * (c ^ (r / p) / δ ^ r) := by ring
    _ ≤ 2 * (r / Real.exp 1) ^ (r / β) * r ^ (-(r / β)) := by gcongr
    _ = 2 * ((r / Real.exp 1) ^ (r / β) * (r⁻¹) ^ (r / β)) := by
        rw [Real.rpow_neg hr0.le, Real.inv_rpow hr0.le]; ring
    _ = 2 * Real.exp (-r / β) := by
        rw [← Real.mul_rpow (by positivity) (inv_nonneg.mpr hr0.le),
          show r / Real.exp 1 * r⁻¹ = (Real.exp 1)⁻¹ by field_simp,
          Real.inv_rpow (Real.exp_pos 1).le, Real.exp_one_rpow, ← Real.exp_neg,
          show -(r / β) = -r / β by ring]
    _ ≤ 2 * Real.exp (-Real.log (2 / α)) := by
        gcongr; rw [neg_div, neg_le_neg_iff]; exact (le_div_iff₀ hβ0).mpr (by linarith)
    _ = α := by
        rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hα0), inv_div]
        ring

theorem subPhi_lp_error_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Icc 0 T)).prod P))
    {τ : ℝ → ℝ≥0}
    (hY_sub : ∀ t ∈ Set.Icc 0 T, subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞))
    (hτ_int : IntegrableOn (fun t ↦ (τ t : ℝ) ^ p) (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) ≤ δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) < δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} ≤ α :=
  subPhi_lp_error_bound_ae hp hγ hγβ hα0 hα1 hδ hY
    (ae_restrict_of_forall_mem measurableSet_Icc hY_sub) hτ_int hc1 hc2.le

theorem subPhi_lp_error_bound_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {Y : ℝ → Ω → ℝ}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Icc 0 T)).prod P))
    {τ : ℝ → ℝ≥0}
    (hY_sub : ∀ t ∈ Set.Icc 0 T, subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞))
    (hτ_int : IntegrableOn (fun t ↦ (τ t : ℝ) ^ p) (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, (τ t : ℝ) ^ p) < δ / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < ∫ t in Set.Icc 0 T, |Y t ω| ^ p} ≤ α := by
  have hp0 : 0 < p := by linarith
  set δ' : ℝ := δ ^ (1 / p)
  have hδ' : 0 < δ' := Real.rpow_pos_of_pos hδ _
  have hδ'_pow : δ' ^ p = δ := by
    dsimp only [δ']
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h_eq : {ω | δ < ∫ t in Set.Icc 0 T, |Y t ω| ^ p} =
      {ω | δ' < (∫ t in Set.Icc 0 T, |Y t ω| ^ p) ^ (1 / p)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hnn : 0 ≤ ∫ t in Set.Icc 0 T, |Y t ω| ^ p := integral_nonneg fun _ ↦ by positivity
    exact (Real.rpow_lt_rpow_iff hδ.le hnn (one_div_pos.mpr hp0)).symm
  rw [h_eq]
  exact subPhi_lp_error_bound hp hγ hγβ hα0 hα1 hδ' hY hY_sub hτ_int
    (by rwa [hδ'_pow]) (by rwa [hδ'_pow])

end GeneralLpBound

/-! ### Series specialization for orthogonal-expansion models -/

section SeriesSpecialization

variable {Ω : Type*} [MeasurableSpace Ω]

theorem subPhiENorm_le_of_tendstoInMeasure {φ : ℝ → ℝ} {S : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {P : Measure Ω} (hφ : IsSubPhiConvex φ ⊤) (hZ : AEStronglyMeasurable Z P)
    (h_tend : TendstoInMeasure P S atTop Z) {σ : ℝ≥0}
    (hS : ∀ᶠ M in atTop, subPhiENorm φ ⊤ (S M) P ≤ (σ : ℝ≥0∞)) :
    subPhiENorm φ ⊤ Z P ≤ (σ : ℝ≥0∞) := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hS
  have h_tend' : TendstoInMeasure P (fun n ↦ S (n + M₀)) atTop Z :=
    fun ε hε ↦ (h_tend ε hε).comp (tendsto_add_atTop_nat M₀)
  obtain ⟨ns, _, h_ae⟩ := h_tend'.exists_seq_tendsto_ae
  have hMGF : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * Z ω)) P ∧
      mgf Z P lam ≤ Real.exp (φ (lam * (σ : ℝ))) := fun lam ↦ by
    have h_each : ∀ i : ℕ, Integrable (fun ω ↦ Real.exp (lam * S (ns i + M₀) ω)) P ∧
        mgf (S (ns i + M₀)) P lam ≤ Real.exp (φ (lam * (σ : ℝ))) := fun i ↦
      (hasSubPhiMGF_of_subPhiENorm_le hφ (hM₀ _ (Nat.le_add_left M₀ (ns i)))).integrable_and_mgf_le
        hφ.map_zero ENNReal.ofReal_lt_top
    have hf_meas : ∀ i : ℕ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (lam * S (ns i + M₀) ω))) P :=
      fun i ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        ((aemeasurable_of_hasSubPhiMGF
          (hasSubPhiMGF_of_subPhiENorm_le hφ
            (hM₀ _ (Nat.le_add_left M₀ (ns i))))).const_mul lam).exp
    have h_lim : ∀ᵐ ω ∂P,
        ENNReal.ofReal (Real.exp (lam * Z ω)) =
          Filter.atTop.liminf (fun i ↦ ENNReal.ofReal (Real.exp (lam * S (ns i + M₀) ω))) := by
      filter_upwards [h_ae] with ω hω
      exact (((ENNReal.continuous_ofReal.comp Real.continuous_exp).comp
        (continuous_const.mul continuous_id)).tendsto _).comp hω |>.liminf_eq.symm
    have h_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (φ (lam * (σ : ℝ)))) := by
      rw [lintegral_congr_ae h_lim]
      refine (lintegral_liminf_le' hf_meas).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun i ↦ ?_).frequently
      rw [← ofReal_integral_eq_lintegral_ofReal (h_each i).1
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (h_each i).2
    have hint_Z : Integrable (fun ω ↦ Real.exp (lam * Z ω)) P := by
      refine ⟨((hZ.aemeasurable.const_mul lam).exp).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
    refine ⟨hint_Z, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, mgf,
      ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact h_lint
  refine subPhiENorm_le_of_hasSubPhiMGF ⟨fun h0 lam ↦ ?_, fun _ lam _ ↦ hMGF lam⟩
  simpa [h0, hφ.map_zero] using hMGF lam

private lemma subPhiENorm_finset_sum_mul_le {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ : 2 < γ) {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    {τξ : ℕ → ℝ≥0} (s : Finset ℕ)
    (hξ_sub : ∀ k ∈ s, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    (c : ℕ → ℝ) :
    subPhiENorm (mokliachukPhi γ) ⊤ (fun ω ↦ ∑ k ∈ s, c k * ξ k ω) P ≤
      ENNReal.ofReal (√(∑ k ∈ s, (τξ k : ℝ) ^ 2 * c k ^ 2)) := by
  have hφ := isSubPhiConvex_mokliachukPhi hγ
  have hconv := isConvOrder_mokliachukPhi_two hγ
  have h_indep_c : iIndepFun (fun k ω ↦ c k * ξ k ω) P :=
    hξ_indep.comp (fun k x ↦ c k * x) (fun k ↦ measurable_const.mul measurable_id)
  have hpyth := subPhiENorm_sum_sq_le hφ hconv h_indep_c s
  have hsq_le : (subPhiENorm (mokliachukPhi γ) ⊤ (fun ω ↦ ∑ k ∈ s, c k * ξ k ω) P) ^ 2 ≤
      ENNReal.ofReal (∑ k ∈ s, (τξ k : ℝ) ^ 2 * c k ^ 2) := by
    refine hpyth.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [subPhiENorm_const_mul (fun x _ ↦ even_mokliachukPhi γ x) (c k), mul_pow,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hpow2 :
        (subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P) ^ 2 ≤ ENNReal.ofReal ((τξ k : ℝ) ^ 2) := by
      have h1 := pow_le_pow_left' (hξ_sub k hk) 2
      simpa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (τξ k).coe_nonneg] using h1
    refine (mul_le_mul_of_nonneg_left hpow2 zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hrpow := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

theorem subPhiENorm_sub_le_of_tendsto_L2 {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ : 2 < γ) (N : ℕ) (t : ℝ) {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) {τξ : ℕ → ℝ≥0}
    (hξ_sub : ∀ k, 1 ≤ k → subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {a aHat : ℕ → ℝ → ℝ}
    (h_sum : Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
    (h_lim : Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0)) :
    subPhiENorm (mokliachukPhi γ) ⊤
        (fun ω ↦ X t ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω) P ≤
      ENNReal.ofReal (Real.sqrt
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2)) := by
  have hφ := isSubPhiConvex_mokliachukPhi hγ
  have hξ_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (ξ k) P := fun k hk ↦
    (aemeasurable_of_hasSubPhiMGF
      (hasSubPhiMGF_of_subPhiENorm_le hφ (hξ_sub k hk))).aestronglyMeasurable
  set S : ℕ → Ω → ℝ := fun M ω ↦ ∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω
  set XN : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω
  have hS_meas : ∀ M, AEStronglyMeasurable (S M) P := fun M ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 M) fun k hk ↦
      (hξ_meas k (Finset.mem_Icc.mp hk).1).const_mul (a k t)
  have hXN_meas : AEStronglyMeasurable XN P :=
    Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 N) fun k hk ↦
      (hξ_meas k (Finset.mem_Icc.mp hk).1).const_mul (aHat k t)
  have h_fin_M : ∃ M, eLpNorm (fun ω ↦ S M ω - X t ω) 2 P < ⊤ :=
    (h_lim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
  obtain ⟨M₁, hM₁⟩ := h_fin_M
  have hX_meas : AEStronglyMeasurable (X t) P := by
    have hdiff := aestronglyMeasurable_of_eLpNorm_ne_top hM₁.ne
    exact ((hS_meas M₁).sub hdiff).congr (ae_of_all _ fun ω ↦ by simp [S])
  have h_tendInMeas :
      TendstoInMeasure P (fun M ω ↦ S M ω - XN ω) atTop (fun ω ↦ X t ω - XN ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ?_
    refine h_lim.congr fun M ↦ ?_
    congr 1
    ext ω
    dsimp only [Pi.sub_apply, S, XN]
    ring
  set V : ℝ := ∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
    ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2
  have hV_nn : 0 ≤ V := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (tsum_nonneg fun _ ↦ by positivity)
  set σ : ℝ≥0 := Real.toNNReal (√V)
  have hσ_eq : (σ : ℝ≥0∞) = ENNReal.ofReal (√V) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg V)]
  rw [← hσ_eq]
  refine subPhiENorm_le_of_tendstoInMeasure hφ (hX_meas.sub hXN_meas) h_tendInMeas ?_
  refine Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ ?_⟩
  let b : ℕ → ℝ := fun k ↦ if k ≤ N then a k t - aHat k t else a k t
  have h_split : ∀ f : ℕ → ℝ, Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ico (N + 1) (M + 1) := by
    intro _
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj : Disjoint (Finset.Icc 1 N) (Finset.Ico (N + 1) (M + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2
    omega
  have h_eq_b : (fun ω ↦ S M ω - XN ω) = (fun ω ↦ ∑ k ∈ Finset.Icc 1 M, b k * ξ k ω) := by
    ext ω
    dsimp only [S, XN]
    rw [h_split (fun _ ↦ 0), Finset.sum_union h_disj, Finset.sum_union h_disj]
    have h1 : ∑ k ∈ Finset.Icc 1 N, b k * ξ k ω =
        ∑ k ∈ Finset.Icc 1 N, a k t * ξ k ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      simp [b, hk.2, sub_mul]
    have h2 : ∑ k ∈ Finset.Ico (N + 1) (M + 1), b k * ξ k ω =
        ∑ k ∈ Finset.Ico (N + 1) (M + 1), a k t * ξ k ω := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      have hnot : ¬ (k ≤ N) := by omega
      simp [b, hnot]
    rw [h1, h2]
    ring
  rw [h_eq_b]
  have h_bound_M := subPhiENorm_finset_sum_mul_le hγ hξ_indep (Finset.Icc 1 M)
    (fun k hk ↦ hξ_sub k (Finset.mem_Icc.mp hk).1) b
  refine h_bound_M.trans (hσ_eq ▸ ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  rw [h_split (fun _ ↦ 0), Finset.sum_union h_disj]
  have hsum1 : ∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * b k ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    simp [b, hk.2, sq_abs]
  have hsum2 : ∑ k ∈ Finset.Ico (N + 1) (M + 1), (τξ k : ℝ) ^ 2 * b k ^ 2 ≤
      ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 := by
    have hsub : ∑ k ∈ Finset.Ico (N + 1) (M + 1), (τξ k : ℝ) ^ 2 * b k ^ 2 =
        ∑ k ∈ Finset.range (M - N), (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [show M + 1 - (N + 1) = M - N by omega]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [b, show N + 1 + k = k + N + 1 by omega]
    rw [hsub]
    exact h_sum.sum_le_tsum (Finset.range (M - N)) fun k _ ↦ by positivity
  exact add_le_add hsum1.le hsum2

theorem subPhiENorm_sub_le_of_tendsto_L2₀ {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ : 2 < γ) (N : ℕ) (t : ℝ) {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) {τξ : ℕ → ℝ≥0}
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {a aHat : ℕ → ℝ → ℝ}
    (h_sum : Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
    (h_lim : Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.range M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0)) :
    subPhiENorm (mokliachukPhi γ) ⊤
        (fun ω ↦ X t ω - ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω) P ≤
      ENNReal.ofReal (Real.sqrt
        (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2)) := by
  have hφ := isSubPhiConvex_mokliachukPhi hγ
  have hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) P := fun k ↦
    (aemeasurable_of_hasSubPhiMGF
      (hasSubPhiMGF_of_subPhiENorm_le hφ (hξ_sub k))).aestronglyMeasurable
  set S : ℕ → Ω → ℝ := fun M ω ↦ ∑ k ∈ Finset.range M, a k t * ξ k ω
  set XN : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω
  have hS_meas : ∀ M, AEStronglyMeasurable (S M) P := fun M ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
      (hξ_meas k).const_mul (a k t)
  have hXN_meas : AEStronglyMeasurable XN P :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k _ ↦
      (hξ_meas k).const_mul (aHat k t)
  obtain ⟨M₁, hM₁⟩ :=
    (h_lim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
  have hX_meas : AEStronglyMeasurable (X t) P := by
    have hdiff := aestronglyMeasurable_of_eLpNorm_ne_top hM₁.ne
    exact ((hS_meas M₁).sub hdiff).congr (ae_of_all _ fun ω ↦ by simp [S])
  have h_tendInMeas :
      TendstoInMeasure P (fun M ω ↦ S M ω - XN ω) atTop (fun ω ↦ X t ω - XN ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ?_
    refine h_lim.congr fun M ↦ ?_
    congr 1
    ext ω
    dsimp only [Pi.sub_apply, S, XN]
    ring
  set V : ℝ := ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
    ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2
  set σ : ℝ≥0 := Real.toNNReal (√V)
  have hσ_eq : (σ : ℝ≥0∞) = ENNReal.ofReal (√V) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg V)]
  rw [← hσ_eq]
  refine subPhiENorm_le_of_tendstoInMeasure hφ (hX_meas.sub hXN_meas) h_tendInMeas ?_
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun M hNM ↦ ?_⟩
  let b : ℕ → ℝ := fun k ↦ if k ≤ N then a k t - aHat k t else a k t
  have h_split : Finset.range M = Finset.range (N + 1) ∪ Finset.Ico (N + 1) M := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) M) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  have h_eq_b : (fun ω ↦ S M ω - XN ω) = (fun ω ↦ ∑ k ∈ Finset.range M, b k * ξ k ω) := by
    ext ω
    dsimp only [S, XN]
    rw [h_split, Finset.sum_union h_disj, Finset.sum_union h_disj]
    have h1 : ∑ k ∈ Finset.range (N + 1), b k * ξ k ω =
        ∑ k ∈ Finset.range (N + 1), a k t * ξ k ω -
          ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      simp [b, Nat.lt_succ_iff.mp hk, sub_mul]
    have h2 : ∑ k ∈ Finset.Ico (N + 1) M, b k * ξ k ω =
        ∑ k ∈ Finset.Ico (N + 1) M, a k t * ξ k ω := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      have hnot : ¬ (k ≤ N) := by omega
      simp [b, hnot]
    rw [h1, h2]
    ring
  rw [h_eq_b]
  have h_bound_M := subPhiENorm_finset_sum_mul_le hγ hξ_indep (Finset.range M)
    (fun k _ ↦ hξ_sub k) b
  refine h_bound_M.trans (hσ_eq ▸ ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  rw [h_split, Finset.sum_union h_disj]
  have hsum1 : ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * b k ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    simp [b, Nat.lt_succ_iff.mp hk, sq_abs]
  have hsum2 : ∑ k ∈ Finset.Ico (N + 1) M, (τξ k : ℝ) ^ 2 * b k ^ 2 ≤
      ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 := by
    have hsub : ∑ k ∈ Finset.Ico (N + 1) M, (τξ k : ℝ) ^ 2 * b k ^ 2 =
        ∑ k ∈ Finset.range (M - (N + 1)), (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [b, show N + 1 + k = k + N + 1 by omega]
    rw [hsub]
    exact h_sum.sum_le_tsum (Finset.range (M - (N + 1))) fun k _ ↦ by positivity
  exact add_le_add hsum1.le hsum2

theorem modelingError_lp_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (N : ℕ) {X : ℝ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) {τξ : ℕ → ℝ≥0}
    (hξ_sub : ∀ k, 1 ≤ k → subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {a aHat : ℕ → ℝ → ℝ}
    (haHat : ∀ k ∈ Finset.Icc 1 N, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_sum : ∀ t ∈ Set.Icc 0 T,
      Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
    (h_lim : ∀ t ∈ Set.Icc 0 T, Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0))
    (h_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2))
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T,
      |X t ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω| ^ p) ^ (1 / p)} ≤ α := by
  have hφ := isSubPhiConvex_mokliachukPhi hγ
  set Y : ℝ → Ω → ℝ := fun t ω ↦ X t ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω
  set τ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (Real.sqrt
    (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
      ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
  have h_tau_rpow : ∀ t, (τ t : ℝ) ^ p =
      (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2) := fun t ↦ by
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
    dsimp only [τ]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1; ring
  have hY_meas : AEStronglyMeasurable (Function.uncurry Y)
      ((volume.restrict (Set.Icc 0 T)).prod P) := by
    refine hX.sub ?_
    change AEStronglyMeasurable
      (fun z : ℝ × Ω ↦ ∑ k ∈ Finset.Icc 1 N, aHat k z.1 * ξ k z.2)
      ((volume.restrict (Set.Icc 0 T)).prod P)
    refine Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 N) fun k hk ↦ ?_
    have ha_meas := (haHat k hk).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Icc 0 T)) (ν := P))
    have hξ_meas := ((aemeasurable_of_hasSubPhiMGF (hasSubPhiMGF_of_subPhiENorm_le hφ
      (hξ_sub k (Finset.mem_Icc.mp hk).1))).aestronglyMeasurable).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Icc 0 T)) (ν := P))
    exact ha_meas.mul hξ_meas
  have hY_sub : ∀ t ∈ Set.Icc 0 T,
      subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞) := fun t ht ↦ by
    have h1 := subPhiENorm_sub_le_of_tendsto_L2 hγ N t hξ_indep hξ_sub (aHat := aHat)
      (h_sum t ht) (h_lim t ht)
    refine h1.trans_eq ?_
    dsimp only [τ]
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  simp_rw [← h_tau_rpow] at h_int hc1 hc2
  exact subPhi_lp_error_bound hp hγ hγβ hα0 hα1 hδ hY_meas hY_sub h_int hc1 hc2

theorem modelingError_lp_bound₀ {P : Measure Ω} [IsProbabilityMeasure P]
    {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ) (hγβ : Real.HolderConjugate γ β)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (N : ℕ) {X : ℝ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) {τξ : ℕ → ℝ≥0}
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {a aHat : ℕ → ℝ → ℝ}
    (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_sum : ∀ t ∈ Set.Icc 0 T,
      Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
    (h_lim : ∀ t ∈ Set.Icc 0 T, Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.range M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0))
    (h_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2))
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T,
      |X t ω - ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω| ^ p) ^ (1 / p)} ≤ α := by
  have hφ := isSubPhiConvex_mokliachukPhi hγ
  set Y : ℝ → Ω → ℝ := fun t ω ↦ X t ω - ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω
  set τ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (Real.sqrt
    (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
      ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2))
  have h_tau_rpow : ∀ t, (τ t : ℝ) ^ p =
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2) := fun t ↦ by
    have hnn : 0 ≤ ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
    dsimp only [τ]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1; ring
  have hY_meas : AEStronglyMeasurable (Function.uncurry Y)
      ((volume.restrict (Set.Icc 0 T)).prod P) := by
    refine hX.sub ?_
    change AEStronglyMeasurable
      (fun z : ℝ × Ω ↦ ∑ k ∈ Finset.range (N + 1), aHat k z.1 * ξ k z.2)
      ((volume.restrict (Set.Icc 0 T)).prod P)
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k hk ↦ ?_
    have ha_meas := (haHat k hk).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Icc 0 T)) (ν := P))
    have hξ_meas := ((aemeasurable_of_hasSubPhiMGF (hasSubPhiMGF_of_subPhiENorm_le hφ
      (hξ_sub k))).aestronglyMeasurable).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Icc 0 T)) (ν := P))
    exact ha_meas.mul hξ_meas
  have hY_sub : ∀ t ∈ Set.Icc 0 T,
      subPhiENorm (mokliachukPhi γ) ⊤ (Y t) P ≤ (τ t : ℝ≥0∞) := fun t ht ↦ by
    have h1 := subPhiENorm_sub_le_of_tendsto_L2₀ hγ N t hξ_indep hξ_sub (aHat := aHat)
      (h_sum t ht) (h_lim t ht)
    refine h1.trans_eq ?_
    dsimp only [τ]
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  simp_rw [← h_tau_rpow] at h_int hc1 hc2
  exact subPhi_lp_error_bound hp hγ hγβ hα0 hα1 hδ hY_meas hY_sub h_int hc1 hc2

end SeriesSpecialization

/-! ### Counterexample to unscaled `δ` and joint non-vacuity witness -/

section Witnesses

lemma hasSubPhiMGF_mokliachukPhi_four_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {P : Measure Ω} (hZ : HasSubgaussianMGF Z 1 P) :
    HasSubPhiMGF (mokliachukPhi 4) ⊤ Z (Real.toNNReal √2) P := by
  have hτ_pos : (0 : ℝ) < Real.toNNReal √2 := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
    exact Real.sqrt_pos.mpr two_pos
  refine ⟨fun h0 ↦ absurd (congrArg NNReal.toReal h0) hτ_pos.ne',
    fun _ lam _ ↦ ⟨hZ.integrable_exp_mul lam, (hZ.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)⟩⟩
  simp only [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
  by_cases hlam : |lam * √2| < 1
  · rw [mokliachukPhi_of_abs_lt_one hlam, mul_pow, Real.sq_sqrt two_pos.le]; ring_nf; rfl
  · have h1 : 1 ≤ |lam * √2| := not_lt.mp hlam
    rw [mokliachukPhi_of_one_le_abs h1, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq1 : 1 ≤ 2 * lam ^ 2 := by
      have h2 := pow_le_pow_left₀ zero_le_one h1 2
      rwa [one_pow, sq_abs, mul_pow, Real.sq_sqrt two_pos.le, mul_comm (lam ^ 2) 2] at h2
    have h4 : |lam * √2| ^ 4 / ((4 : ℕ) : ℝ) = lam ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, mul_pow, Real.sq_sqrt two_pos.le]
      norm_num
      ring
    rw [h4]
    nlinarith [sq_nonneg lam, hsq1]

private lemma log_four_lt_two : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
  have hexp12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hexp12 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have hsq := pow_lt_pow_left₀ (by linarith : (2 : ℝ) < Real.exp 1) (by norm_num) two_ne_zero
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
  exact hexp2

/-- Counterexample showing that replacing $\delta^p$ by $\delta$ on the right-hand side of the
$c_N$ threshold fails for the $L_p(0, T)$-norm error event, even when all standing assumptions
(orthonormality, independence, $B(\varphi)$ regularity, and $L^2(\Omega)$ convergence) hold. -/
theorem theorem2_unscaled_delta_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ : ℝ) (N : ℕ) (ξ : ℕ → Ω → ℝ) (τξ : ℕ → ℝ≥0)
      (a aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      iIndepFun ξ P ∧
      (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
      (∀ k, ∫ ω, ξ k ω ^ 2 ∂P = 1) ∧
      (∀ k l, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0) ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      (∀ k ∈ Finset.Icc 1 N, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      (∀ t ∈ Set.Icc 0 T,
        Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2)) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto
        (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
        atTop (𝓝 0)) ∧
      IntegrableOn (fun t ↦
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2))
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) ≤
        δ / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) <
        δ / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω | δ < (∫ t in Set.Icc 0 T,
        |X t ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ ω k
  let τξ : ℕ → ℝ≥0 := fun _ ↦ Real.toNNReal √2
  let a : ℕ → ℝ → ℝ := fun k _ ↦ if k = 1 then 1 / 40 else 0
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let X : ℝ → Ω → ℝ := fun _ ω ↦ (1 / 40 : ℝ) * ω 1
  refine ⟨Ω, mΩ, P, hP, 1, 2, 4, 4 / 3, 1 / 2, 1 / 100, 1, ξ, τξ, a, aHat, X,
    one_pos, by norm_num, by norm_num, Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have h_indep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have h_law : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).hasLaw
  have h_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0 := fun k ↦ by
    rw [(h_law k).integral_eq, integral_id_gaussianReal]
  have h_int1 : ∀ k, Integrable (ξ k) P := fun k ↦
    (h_law k).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have h_sq : ∀ k, ∫ ω, ξ k ω ^ 2 ∂P = 1 := fun k ↦ by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    have hcomp : ∫ ω, ξ k ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 1 :=
      (h_law k).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hcomp]
    simpa [sub_zero, NNReal.coe_one] using hv
  have h_orth : ∀ k l, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0 := fun k l hkl ↦ by
    have hindep : IndepFun (ξ k) (ξ l) P := h_indep.indepFun hkl
    rw [hindep.integral_fun_mul_eq_mul_integral
      (h_int1 k).aestronglyMeasurable (h_int1 l).aestronglyMeasurable,
      h_mean k, h_mean l, mul_zero]
  have h_sub : ∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞) := fun k ↦ by
    have hsg : HasSubgaussianMGF (ξ k) 1 P := ⟨fun t ↦ by
        have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) t
        exact (h_law k).integrable_fun_comp h1,
      fun t ↦ by
        rw [mgf_gaussianReal (h_law k) t]
        simp [zero_mul, zero_add, NNReal.coe_one]⟩
    exact subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_mokliachukPhi_four_of_hasSubgaussianMGF hsg)
  have hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Icc 0 1)).prod P) :=
    (measurable_const.mul ((measurable_pi_apply 1).comp measurable_snd)).aestronglyMeasurable
  have haHat_meas : ∀ k ∈ Finset.Icc 1 1,
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 1)) := fun _ _ ↦
    aestronglyMeasurable_const
  have h_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun k ↦ (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) := fun t _ ↦ by
    simp [a, summable_zero]
  have h_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0) := fun t _ ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have heq : (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) = 0 := by
      ext ω
      rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [a, hk])
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h1)]
      simp [a, ξ, X]
    simp [heq]
  have h_val : ∀ t : ℝ,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2) = 1 / 800 := by
    intro t
    have h0 : ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2 = 0 := by simp [a]
    rw [h0, add_zero, div_self two_ne_zero, Real.rpow_one]
    simp only [Finset.Icc_self, Finset.sum_singleton, τξ, a, ↓reduceIte, aHat, sub_zero]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
      abs_of_nonneg (by norm_num)]
    norm_num
  have h_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2))
      (Set.Icc 0 1) volume := by
    simp_rw [h_val]
    exact integrableOn_const (hs := by simp [Real.volume_Icc])
  have hc_eq : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) = 1 / 800 := by
    simp_rw [h_val, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    norm_num
  have hc1 : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) ≤
      (1 / 100) / (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) := by
    rw [hc_eq]
    have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    have hpow_lt : (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) < 5 := by
      have h1 : (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((3 : ℝ) / 2) <
          (8 / 3 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by linarith [log_four_lt_two]) (by norm_num)
      have h2 : (8 / 3 : ℝ) ^ (3 / 2 : ℝ) < 5 := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      simpa [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num] using h1.trans h2
    calc (1 / 800 : ℝ) ≤ (1 / 100) / 5 := by norm_num
      _ ≤ (1 / 100) / (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) :=
          div_le_div_of_nonneg_left (by norm_num)
            (Real.rpow_pos_of_pos (by positivity) _) hpow_lt.le
  have hc2 : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) <
      (1 / 100) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
    rw [hc_eq]
    have hpow_lt : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) < 3 := by
      rw [show (2 : ℝ) * (1 - 1 / 4) = 3 / 2 by norm_num,
        ← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (1 / 800 : ℝ) < (1 / 100) / 3 := by norm_num
      _ < (1 / 100) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) :=
          div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos two_pos _) hpow_lt
  have h_fail : (1 / 2 : ℝ) < P.real {ω | (1 / 100 : ℝ) < (∫ t in Set.Icc 0 1,
      |X t ω - ∑ k ∈ Finset.Icc 1 1, aHat k t * ξ k ω| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))} := by
    have h_ev_eq : {ω | (1 / 100 : ℝ) < (∫ t in Set.Icc 0 1,
        |X t ω - ∑ k ∈ Finset.Icc 1 1, aHat k t * ξ k ω| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))} =
        {ω : Ω | (2 / 5 : ℝ) < |ξ 1 ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.Icc_self, Finset.sum_singleton, aHat, zero_mul,
        sub_zero, X, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ξ]
      norm_num; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      constructor <;> intro h <;> linarith
    rw [h_ev_eq]
    have h_compl_eq : {ω : Ω | (2 / 5 : ℝ) < |ξ 1 ω|} = {ω : Ω | |ξ 1 ω| ≤ 2 / 5}ᶜ := by
      ext ω; simp [not_le]
    have h_mset : MeasurableSet {ω : Ω | |ξ 1 ω| ≤ (2 / 5 : ℝ)} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply 1)) measurable_const
    rw [h_compl_eq, measureReal_compl h_mset]
    have h_pre : P {ω : Ω | |ξ 1 ω| ≤ 2 / 5} = gaussianReal 0 1 (Set.Icc (-2 / 5) (2 / 5)) := by
      have hset : {ω : Ω | |ξ 1 ω| ≤ 2 / 5} = ξ 1 ⁻¹' Set.Icc (-2 / 5) (2 / 5) := by
        ext ω; simp [abs_le, neg_div]
      rw [hset, ← Measure.map_apply (measurable_pi_apply 1) measurableSet_Icc, (h_law 1).map_eq]
    have h_pi : 3 < Real.pi := by
      have hsin := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
      linarith [Real.sin_pi_div_six]
    have h_sqrt_pi : (12 / 5 : ℝ) < √(2 * Real.pi * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, Real.lt_sqrt (by norm_num)]; linarith
    have h_pdf_le : ∫ x in Set.Icc (-2 / 5 : ℝ) (2 / 5), gaussianPDFReal 0 1 x ≤ 1 / 3 := by
      have hpt : ∀ x, gaussianPDFReal 0 1 x ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := fun x ↦ by
        simp only [gaussianPDFReal, sub_zero]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
      refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc
        fun x _ ↦ hpt x).trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
      norm_num
      have h1 : (4 / 5 : ℝ) * (√(2 * Real.pi))⁻¹ < (4 / 5) * (5 / 12) := by
        refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
        simpa using h_sqrt_pi
      have hmul : (√Real.pi)⁻¹ * (√2)⁻¹ = (√(2 * Real.pi))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul Real.pi_pos.le, mul_comm]
      rw [hmul]; linarith
    have h_real_le : P.real {ω : Ω | |ξ 1 ω| ≤ 2 / 5} ≤ 1 / 3 := by
      rw [Measure.real_def, h_pre, gaussianReal_apply_eq_integral 0 one_ne_zero]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (ENNReal.ofReal_le_ofReal h_pdf_le)
    linarith [probReal_univ (μ := P)]
  exact ⟨h_indep, h_mean, h_sq, h_orth, h_sub, hX_meas, haHat_meas, h_sum, h_lim,
    h_int, hc1, hc2, h_fail⟩

/-- Joint non-vacuity witness showing that all hypotheses of `modelingError_lp_bound` hold
simultaneously on a concrete infinite Rademacher series process with nonzero truncation error,
nonzero infinite tail, and parameters `(T = 1, p = 2, γ = 4, β = 4/3, α = 1/2, δ = 1)`. -/
theorem theorem2_repaired_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ : ℝ) (N : ℕ) (ξ : ℕ → Ω → ℝ) (τξ : ℕ → ℝ≥0)
      (a aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ),
      0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧
      iIndepFun ξ P ∧
      (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
      (∀ k, ∫ ω, ξ k ω ^ 2 ∂P = 1) ∧
      (∀ k l, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0) ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      (∀ k ∈ Finset.Icc 1 N, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      (∀ t ∈ Set.Icc 0 T,
        Summable (fun k ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2)) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto
        (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
        atTop (𝓝 0)) ∧
      IntegrableOn (fun t ↦
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2))
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        (∑ k ∈ Finset.Icc 1 N, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
          ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a (k + N + 1) t ^ 2) ^ (p / 2)) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      P.real {ω | δ < (∫ t in Set.Icc 0 T,
        |X t ω - ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω| ^ p) ^ (1 / p)} ≤ α := by
  let Ω := ℕ → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
  have hP : IsProbabilityMeasure P := inferInstance
  let clip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hclip_bd : ∀ x, |clip x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ clip (ω k)
  let τξ : ℕ → ℝ≥0 := fun _ ↦ Real.toNNReal √2
  let a : ℕ → ℝ → ℝ := fun k _ ↦ (1 / 4 : ℝ) ^ k
  let aHat : ℕ → ℝ → ℝ := fun k _ ↦ (1 / 4 : ℝ) ^ k / 2
  let X : ℝ → Ω → ℝ := fun _ ω ↦ ∑' k : ℕ, (if k = 0 then 0 else (1 / 4 : ℝ) ^ k * ξ k ω)
  have h_eval_law : ∀ k, HasLaw (fun ω : Ω ↦ ω k) TauCeti.Probability.rademacherMeasure P :=
    fun k ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k).hasLaw
  have h_ae_clip : ∀ k, ξ k =ᵐ[P] fun ω : Ω ↦ ω k := fun k ↦ by
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (h_eval_law k).map_eq
    filter_upwards [hae] with ω hω
    rcases hω with h1 | h1 <;> simp [ξ, clip, h1]
  have h_law : ∀ k, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P := fun k ↦
    (h_eval_law k).congr (h_ae_clip k)
  have h_indep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ clip x) (fun _ ↦ hclip_meas)
  have h_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0 := fun k ↦ by
    rw [(h_law k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have h_int1 : ∀ k, Integrable (ξ k) P := fun k ↦
    (h_law k).integrable (TauCeti.Probability.integrable_rademacherMeasure id)
  have h_sq : ∀ k, ∫ ω, ξ k ω ^ 2 ∂P = 1 := fun k ↦ by
    have hcomp := (h_law k).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    simpa using hcomp.trans (TauCeti.Probability.integral_pow_rademacherMeasure 2)
  have h_orth : ∀ k l, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0 := fun k l hkl ↦ by
    have hindep : IndepFun (ξ k) (ξ l) P := h_indep.indepFun hkl
    rw [hindep.integral_fun_mul_eq_mul_integral
      (h_int1 k).aestronglyMeasurable (h_int1 l).aestronglyMeasurable,
      h_mean k, h_mean l, mul_zero]
  have h_sub : ∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞) := fun k ↦ by
    have hsg : HasSubgaussianMGF (ξ k) 1 P := ⟨fun t ↦
        (h_law k).integrable_fun_comp
          (TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t),
      fun t ↦ by
        have hmgf : mgf (ξ k) P t = mgf id TauCeti.Probability.rademacherMeasure t := by
          rw [← mgf_id_map (h_law k).aemeasurable, (h_law k).map_eq]
        rw [hmgf, TauCeti.Probability.mgf_id_rademacherMeasure]
        simpa using Real.cosh_le_exp_half_sq t⟩
    exact subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_mokliachukPhi_four_of_hasSubgaussianMGF hsg)
  have h_term_meas : ∀ k : ℕ, Measurable (fun z : ℝ × Ω ↦
      if k = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ k * ξ k z.2) := fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact measurable_const.mul (hclip_meas.comp ((measurable_pi_apply k).comp measurable_snd))
  have hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Icc 0 1)).prod P) := by
    have hm : Measurable (Function.uncurry X) := by
      change Measurable (fun z : ℝ × Ω ↦ ∑' k : ℕ,
        if k = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ k * ξ k z.2)
      exact Measurable.tsum h_term_meas
    exact hm.aestronglyMeasurable
  have haHat_meas : ∀ k ∈ Finset.Icc 1 1,
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 1)) := fun _ _ ↦
    aestronglyMeasurable_const
  have h_geom_sum : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ) ^ k)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h_summable_ω : ∀ ω : Ω,
      Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ k * ξ k ω) := fun ω ↦ by
    refine Summable.of_norm_bounded h_geom_sum fun k ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k)]
      exact mul_le_of_le_one_right (by positivity) (hclip_bd (ω k))
  have h_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun k ↦ (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) := fun t _ ↦ by
    have hg : Summable (fun k : ℕ ↦ (2 : ℝ) * (1 / 16 : ℝ) ^ (k + 2)) :=
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num)).comp_injective (add_left_injective 2)).mul_left 2
    refine hg.congr fun k ↦ ?_
    simp only [τξ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), a,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← pow_mul, show (1 / 4 : ℝ) ^ ((k + 1 + 1) * 2) = ((1 / 4 : ℝ) ^ 2) ^ (k + 2) by
      rw [← pow_mul]; congr 1; omega]
    norm_num
  have h_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto
      (fun M ↦ eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0) := fun t _ ↦ by
    have h_tail_tend : Tendsto (fun M ↦ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1)) atTop (𝓝 0) := by
      have h_eq : ∀ M, ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1) = (4 / 3 : ℝ) * (1 / 4) ^ (M + 1) :=
        fun M ↦ by
          have hpow : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1) = (1 / 4 : ℝ) ^ (M + 1) * (1 / 4) ^ k :=
            fun k ↦ by rw [← pow_add]; congr 1; omega
          simp_rw [hpow, tsum_mul_left,
            tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
          ring
      simp_rw [h_eq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1) |>.const_mul (4 / 3 : ℝ)
    have hX_t : Measurable (X t) := Measurable.tsum fun k ↦
      (h_term_meas k).comp ((measurable_const : Measurable fun _ : Ω ↦ t).prodMk measurable_id)
    have h_le : ∀ M, eLpNorm (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) 2 P ≤
        ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1)) := fun M ↦ by
      have hm : AEStronglyMeasurable
          (fun ω ↦ (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω) P :=
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (hclip_meas.comp (measurable_pi_apply k)).aestronglyMeasurable.const_mul _).sub
          hX_t.aestronglyMeasurable
      have h_pt : ∀ ω, ‖(∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω‖ ≤
          ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1) := fun ω ↦ by
        have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by ext; simp
        have hsum_eq : ∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω =
            ∑ k ∈ Finset.range (M + 1), if k = 0 then 0 else (1 / 4 : ℝ) ^ k * ξ k ω := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), hIco]
          simp only [↓reduceIte, zero_add]
          refine (Finset.sum_congr rfl fun k hk ↦ ?_).symm
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [hk0, a]
        have hdiff : (∑ k ∈ Finset.Icc 1 M, a k t * ξ k ω) - X t ω =
            -(∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1) * ξ (k + M + 1) ω) := by
          dsimp only [X]
          rw [hsum_eq, ← (h_summable_ω ω).sum_add_tsum_nat_add (M + 1)]
          have hshift : (∑' k : ℕ, if k + (M + 1) = 0 then (0 : ℝ) else
              (1 / 4 : ℝ) ^ (k + (M + 1)) * ξ (k + (M + 1)) ω) =
              ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1) * ξ (k + M + 1) ω :=
            tsum_congr fun _ ↦ by simp [add_assoc]
          rw [hshift]; ring
        have hle : ∀ k : ℕ, ‖(1 / 4 : ℝ) ^ (k + M + 1) * ξ (k + M + 1) ω‖ ≤
            (1 / 4 : ℝ) ^ (k + M + 1) := fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hclip_bd _)
        have hinj : Function.Injective (fun k : ℕ ↦ k + M + 1) := fun a b h ↦ by
          dsimp only at h; omega
        have h_sum_shift : Summable (fun k : ℕ ↦ ‖(1 / 4 : ℝ) ^ (k + M + 1) * ξ (k + M + 1) ω‖) :=
          (h_geom_sum.comp_injective hinj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
        rw [hdiff, norm_neg]
        exact (norm_tsum_le_tsum_norm h_sum_shift).trans
          (Summable.tsum_le_tsum hle h_sum_shift (h_geom_sum.comp_injective hinj))
      refine (eLpNorm_le_of_ae_bound hm (C := ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + M + 1))
        (ae_of_all _ h_pt)).trans ?_
      simp [measure_univ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) h_le
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tail_tend
  have h_val : ∀ t : ℝ,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2) = 19 / 480 := by
    intro t
    have htail : ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2 = 1 / 120 := by
      have h_eq : ∀ k : ℕ, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2 =
          (1 / 128 : ℝ) * (1 / 16) ^ k := fun k ↦ by
        simp only [τξ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), a,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show (1 / 4 : ℝ) ^ (k + 1 + 1) = (1 / 16) * (1 / 4) ^ k by ring, mul_pow,
          show ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
      simp_rw [h_eq, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)]
      norm_num
    rw [htail, div_self two_ne_zero, Real.rpow_one]
    simp only [Finset.Icc_self, Finset.sum_singleton, τξ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2),
      a, aHat, pow_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 4 : ℝ) - 1 / 4 / 2 = 1 / 8 by norm_num,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have h_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2))
      (Set.Icc 0 1) volume := by
    simp_rw [h_val]
    exact integrableOn_const (hs := by simp [Real.volume_Icc])
  have hc_eq : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) = 19 / 480 := by
    simp_rw [h_val, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    norm_num
  have hc1 : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) ≤
      (1 : ℝ) ^ (2 : ℝ) / (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) := by
    rw [hc_eq, Real.one_rpow]
    have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    have hpow_lt : (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) < 5 := by
      have h1 : (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((3 : ℝ) / 2) <
          (8 / 3 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by linarith [log_four_lt_two]) (by norm_num)
      have h2 : (8 / 3 : ℝ) ^ (3 / 2 : ℝ) < 5 := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      simpa [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num] using h1.trans h2
    calc (19 / 480 : ℝ) ≤ 1 / 5 := by norm_num
      _ ≤ 1 / (4 / 3 * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hpow_lt.le
  have hc2 : (∫ t in Set.Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.Icc 1 1, (τξ k : ℝ) ^ 2 * |a k t - aHat k t| ^ 2 +
        ∑' k, (τξ (k + 1 + 1) : ℝ) ^ 2 * a (k + 1 + 1) t ^ 2) ^ ((2 : ℝ) / 2)) <
      (1 : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
    rw [hc_eq, Real.one_rpow]
    have hpow_lt : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) < 3 := by
      rw [show (2 : ℝ) * (1 - 1 / 4) = 3 / 2 by norm_num,
        ← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (19 / 480 : ℝ) < 1 / 3 := by norm_num
      _ < 1 / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) :=
          one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos two_pos _) hpow_lt
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h_bound := modelingError_lp_bound (P := P) (T := 1) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) hγβ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos 1 hX_meas h_indep
    (fun k _ ↦ h_sub k) haHat_meas h_sum h_lim h_int hc1 hc2
  exact ⟨Ω, mΩ, P, hP, 1, 2, 4, 4 / 3, 1 / 2, 1, 1, ξ, τξ, a, aHat, X,
    one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    h_indep, h_mean, h_sq, h_orth, h_sub, hX_meas, haHat_meas, h_sum, h_lim,
    h_int, hc1, hc2, h_bound⟩

end Witnesses

end Papers.arxiv_2503_17532
