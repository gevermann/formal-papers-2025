module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Compactness.Compact

/-!
# Polar Variational Theory and First Integrals

Variational calculus for polar-type curve energy functionals
$$E_\alpha[u, v] = \int_a^b u(t)^\alpha \sqrt{u'(t)^2 + g(u(t))^2 v'(t)^2}\, dt$$
under standard Lean axioms, supporting `g = Real.sinh` ($\mathbb{H}^2$) and `g = Real.sin`
($\mathbb{S}^2$).

## Main declarations

* `eq_zero_on_Icc_of_integral_mul_eq_zero`: fundamental lemma of variations for `C^2` variations.
* `polarSpeedSq`, `polarLagrangian`, `polarEnergy`, `IsPolarStationary`, `polarCurvatureBracket`:
  polar metric speed squared, energy integrand, energy functional, stationarity, curvature bracket.
* `isPolarStationary_iff_polarCurvatureBracket`, `_Ioo`, `_within`: Euler–Lagrange equivalences.
* `polar_secondDeriv_u_of_unitSpeed`, `polar_alpha_eq_of_unitSpeed_deriv_eq_zero`,
  `hasDerivAt_polarFirstIntegral_of_unitSpeed`, `polarFirstIntegral_const_on`, `_Ioo`,
  `polar_unitSpeed_ode_of_firstIntegral`: radial ODE, extremum identity, and angular first integral.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 2.1 (`\label{en-h}`–`\label{h-p}`), Section 2.4,
  Section 3.1 (`\label{en-s}`–`\label{s-p1}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval

/-! ### Fundamental lemma of calculus of variations for `C^2` variations -/

section FundamentalLemma

private def cubicBump (t₀ δ t : ℝ) : ℝ := max 0 (δ ^ 2 - (t - t₀) ^ 2) ^ 3

private lemma hasDerivAt_posPart_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max 0 y ^ (n + 1)) ((n + 1 : ℝ) * max 0 x ^ n) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((n + 1 : ℝ) * max 0 x ^ n) x := by
      rw [max_eq_left hx.le, zero_pow (Nat.one_le_iff_ne_zero.mp hn), mul_zero]
      exact hasDerivAt_const x 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_left hy.le, zero_pow (Nat.succ_ne_zero n)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [max_self, zero_pow (Nat.succ_ne_zero n),
      zero_pow (Nat.one_le_iff_ne_zero.mp hn), mul_zero, smul_zero, sub_zero, zero_add]
    rw [Asymptotics.isLittleO_iff]; intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 c, lt_min zero_lt_one hc, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.norm_of_nonneg (pow_nonneg (le_max_left 0 y) _), Real.norm_eq_abs]
    have hmy : max 0 y ≤ |y| := max_le (abs_nonneg y) (le_abs_self y)
    have hyn : max 0 y ^ n ≤ c := by
      rw [(Nat.sub_add_cancel hn).symm, pow_succ]
      simpa using mul_le_mul (pow_le_one₀ (le_max_left 0 y)
        (hmy.trans (hy.le.trans (min_le_left _ _))))
        (hmy.trans (hy.le.trans (min_le_right _ _))) (le_max_left 0 y) zero_le_one
    rw [pow_succ]; exact mul_le_mul hyn hmy (le_max_left 0 y) hc.le
  · have hd : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1)) ((n + 1 : ℝ) * max 0 x ^ n) x := by
      rw [max_eq_right hx.le]; simpa using hasDerivAt_pow (n + 1) x
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy; rw [max_eq_right hy.le]

private lemma contDiff_cubicBump (t₀ δ : ℝ) : ContDiff ℝ 2 (cubicBump t₀ δ) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ max 0 y ^ 3) (3 * max 0 x ^ 2) x := fun x ↦ by
    convert hasDerivAt_posPart_pow (n := 2) (by decide) x using 1; norm_num
  have h2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 3 * max 0 y ^ 2) (6 * max 0 x) x := fun x ↦ by
    convert (hasDerivAt_posPart_pow (n := 1) le_rfl x).const_mul 3 using 1; ring
  have hpos : ContDiff ℝ 2 (fun x : ℝ ↦ max 0 x ^ 3) := by
    rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (h1 x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv (fun y : ℝ ↦ max 0 y ^ 3) = fun x ↦ 3 * max 0 x ^ 2 from
      funext fun x ↦ (h1 x).deriv, show ((1 : ℕ) : ℕ∞ω) = 1 from rfl, contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (h2 x).differentiableAt, ?_⟩
    rw [show deriv (fun y : ℝ ↦ 3 * max 0 y ^ 2) = fun x ↦ 6 * max 0 x from
      funext fun x ↦ (h2 x).deriv]; fun_prop
  exact hpos.comp (by fun_prop)

private lemma cubicBump_eq_zero_of_abs_ge {t₀ δ t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ |t - t₀|) :
    cubicBump t₀ δ t = 0 := by
  have hsq : δ ^ 2 ≤ (t - t₀) ^ 2 := by nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]
  rw [cubicBump, max_eq_left (sub_nonpos.mpr hsq)]; norm_num

private lemma not_pos_on_Ioo_of_integral_mul_eq_zero {f : ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η a = 0 → η b = 0 → ∫ t in a..b, f t * η t = 0)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hft₀ : 0 < f t₀) : False := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hf.continuousAt (mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) Ioo_subset_Icc_self)).eventually
      (lt_mem_nhds hft₀))
  set δ : ℝ := min (r / 2) (min (t₀ - a) (b - t₀))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  have hδ_left : δ ≤ t₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_right : δ ≤ b - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hint : ∫ t in a..b, f t * cubicBump t₀ δ t = 0 :=
    h (cubicBump t₀ δ) (contDiff_cubicBump t₀ δ)
      (cubicBump_eq_zero_of_abs_ge hδ_pos.le (by rw [abs_of_neg (sub_neg.mpr ht₀.1)]; linarith))
      (cubicBump_eq_zero_of_abs_ge hδ_pos.le (by rw [abs_of_pos (sub_pos.mpr ht₀.2)]; linarith))
  have hnonneg : ∀ t : ℝ, 0 ≤ f t * cubicBump t₀ δ t := fun t ↦ by
    by_cases ht : |t - t₀| < δ
    · have hdist : dist t t₀ < r := by
        rw [Real.dist_eq]; exact ht.trans_le ((min_le_left _ _).trans (half_lt_self hr_pos).le)
      exact mul_nonneg (hr hdist).le (pow_nonneg (le_max_left _ _) 3)
    · rw [cubicBump_eq_zero_of_abs_ge hδ_pos.le (not_lt.mp ht), mul_zero]
  have hpos_int : 0 < ∫ t in a..b, f t * cubicBump t₀ δ t := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
      ((hf.mul (contDiff_cubicBump t₀ δ).continuous.continuousOn).intervalIntegrable_of_Icc
        hab.le)]
    refine ⟨hab, ((Measure.measure_Ioo_pos volume).mpr
      ((sub_lt_self t₀ hδ_pos).trans (lt_add_of_pos_right t₀ hδ_pos))).trans_le
      (measure_mono fun t ht ↦ ?_)⟩
    have habs : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hdist : dist t t₀ < r := by
      rw [Real.dist_eq]; exact habs.trans_le ((min_le_left _ _).trans (half_lt_self hr_pos).le)
    have hbump_pos : 0 < cubicBump t₀ δ t := pow_pos (lt_max_of_lt_right (sub_pos.mpr
      (by nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]))) 3
    exact ⟨Function.mem_support.mpr (mul_pos (hr hdist) hbump_pos).ne',
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  linarith

/-- Fundamental lemma of the calculus of variations on `[a, b]` for continuous functions tested
against `C^2` variations vanishing at both endpoints. -/
theorem eq_zero_on_Icc_of_integral_mul_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η a = 0 → η b = 0 → ∫ t in a..b, f t * η t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  have hIoo : ∀ t ∈ Set.Ioo a b, f t = 0 := by
    intro t ht; by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine not_pos_on_Ioo_of_integral_mul_eq_zero hab hf.neg ?_ ht (neg_pos.mpr hneg)
      intro η hη ha hb
      simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, neg_eq_zero]
      exact h η hη ha hb
    · exact not_pos_on_Ioo_of_integral_mul_eq_zero hab hf h ht hpos
  intro t ht
  have hnebot : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  have hev : f =ᶠ[𝓝[Set.Ioo a b] t] 0 := eventually_nhdsWithin_of_forall fun s hs ↦ hIoo s hs
  exact tendsto_nhds_unique ((hf t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' hev.symm)

end FundamentalLemma

/-! ### Polar curve energy and Euler–Lagrange equivalence -/

section EulerLagrange

/-- Squared Riemannian metric speed `u' ^ 2 + g u ^ 2 * v' ^ 2` in warped polar coordinates. -/
def polarSpeedSq (g : ℝ → ℝ) (u u' v' : ℝ) : ℝ := u' ^ 2 + g u ^ 2 * v' ^ 2

/-- Defining formula for `Papers.arxiv_2510_00544.polarSpeedSq`. -/
@[simp, grind =]
theorem polarSpeedSq_def (g : ℝ → ℝ) (u u' v' : ℝ) :
    polarSpeedSq g u u' v' = u' ^ 2 + g u ^ 2 * v' ^ 2 := rfl

/-- Polar moment-of-inertia integrand `u ^ α * Real.sqrt (polarSpeedSq g u u' v')`. -/
noncomputable def polarLagrangian (α : ℝ) (g : ℝ → ℝ) (u u' v' : ℝ) : ℝ :=
  u ^ α * Real.sqrt (polarSpeedSq g u u' v')

/-- Defining formula for `Papers.arxiv_2510_00544.polarLagrangian`. -/
theorem polarLagrangian_def (α : ℝ) (g : ℝ → ℝ) (u u' v' : ℝ) : polarLagrangian α g u u' v' =
    u ^ α * Real.sqrt (polarSpeedSq g u u' v') := rfl

/-- Polar `α`-energy functional along `(u, v)` over `[a, b]`. -/
noncomputable def polarEnergy (α : ℝ) (g u v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, polarLagrangian α g (u t) (deriv u t) (deriv v t)

/-- Defining formula for `Papers.arxiv_2510_00544.polarEnergy`. -/
theorem polarEnergy_def (α : ℝ) (g u v : ℝ → ℝ) (a b : ℝ) :
    polarEnergy α g u v a b = ∫ t in a..b, polarLagrangian α g (u t) (deriv u t) (deriv v t) := rfl

/-- Fixed-endpoint `C^2` stationarity of `(u, v)` for `polarEnergy α g · · a b`. -/
def IsPolarStationary (α : ℝ) (g u v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ η ζ : ℝ → ℝ, ContDiff ℝ 2 η → ContDiff ℝ 2 ζ → η a = 0 → η b = 0 → ζ a = 0 → ζ b = 0 →
    HasDerivAt (fun ε ↦ polarEnergy α g (fun t ↦ u t + ε * η t) (fun t ↦ v t + ε * ζ t) a b) 0 0

/-- Defining formula for `Papers.arxiv_2510_00544.IsPolarStationary`. -/
theorem isPolarStationary_def (α : ℝ) (g u v : ℝ → ℝ) (a b : ℝ) : IsPolarStationary α g u v a b ↔
    ∀ η ζ : ℝ → ℝ, ContDiff ℝ 2 η → ContDiff ℝ 2 ζ → η a = 0 → η b = 0 → ζ a = 0 → ζ b = 0 →
      HasDerivAt (fun ε ↦ polarEnergy α g (fun t ↦ u t + ε * η t) (fun t ↦ v t + ε * ζ t) a b) 0
        0 := Iff.rfl

/-- Euler–Lagrange curvature bracket for `polarLagrangian α g`: vanishing of this expression
characterizes stationary curves away from the pole `u = 0`. -/
def polarCurvatureBracket (α : ℝ) (g g' : ℝ → ℝ) (u u' u'' v' v'' : ℝ) : ℝ :=
  α * g u * v' * (u' ^ 2 + g u ^ 2 * v' ^ 2) +
    u * (v' * g' u * (2 * u' ^ 2 + g u ^ 2 * v' ^ 2) + g u * (u' * v'' - u'' * v'))

/-- Defining formula for `Papers.arxiv_2510_00544.polarCurvatureBracket`. -/
theorem polarCurvatureBracket_def (α : ℝ) (g g' : ℝ → ℝ) (u u' u'' v' v'' : ℝ) :
    polarCurvatureBracket α g g' u u' u'' v' v'' =
      α * g u * v' * (u' ^ 2 + g u ^ 2 * v' ^ 2) +
        u * (v' * g' u * (2 * u' ^ 2 + g u ^ 2 * v' ^ 2) + g u * (u' * v'' - u'' * v')) := rfl

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := by
  simp_rw [sq]; convert hf.mul hf using 1; ring

private lemma hasDerivAt_add_fun {f k : ℝ → ℝ} {f' k' t : ℝ} (hf : HasDerivAt f f' t)
    (hk : HasDerivAt k k' t) : HasDerivAt (fun s ↦ f s + k s) (f' + k') t := hf.add hk

private lemma hasDerivAt_mul_fun {f k : ℝ → ℝ} {f' k' t : ℝ} (hf : HasDerivAt f f' t)
    (hk : HasDerivAt k k' t) : HasDerivAt (fun s ↦ f s * k s) (f' * k t + f t * k') t := hf.mul hk

private lemma hasDerivAt_div_fun {f k : ℝ → ℝ} {f' k' t : ℝ} (hf : HasDerivAt f f' t)
    (hk : HasDerivAt k k' t) (hk0 : k t ≠ 0) :
    HasDerivAt (fun s ↦ f s / k s) ((f' * k t - f t * k') / k t ^ 2) t := hf.div hk hk0

private lemma polarSpeedSq_hasDerivAt (t : ℝ) {g u u' v' : ℝ → ℝ} {u1 u2 v2 g1 : ℝ}
    (hg : HasDerivAt g g1 (u t)) (hu : HasDerivAt u u1 t)
    (hu' : HasDerivAt u' u2 t) (hv' : HasDerivAt v' v2 t) :
    HasDerivAt (fun s ↦ polarSpeedSq g (u s) (u' s) (v' s))
      (2 * u' t * u2 + 2 * g (u t) * g1 * u1 * v' t ^ 2 + 2 * g (u t) ^ 2 * v' t * v2) t := by
  simp only [polarSpeedSq_def]
  have hcomp : HasDerivAt (fun s ↦ g (u s)) (g1 * u1) t := hg.comp t hu
  convert hasDerivAt_add_fun (hasDerivAt_sq hu')
    (hasDerivAt_mul_fun (hasDerivAt_sq hcomp) (hasDerivAt_sq hv')) using 1; ring

private lemma continuous_prod_add_mul {a b : ℝ} {f k : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hk : Continuous k) :
    Continuous (fun p : ℝ × ↥(Set.Icc a b) ↦ f p.2 + p.1 * k p.2) :=
  (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_snd |>.add
    (continuous_fst.mul (hk.comp (continuous_snd (X := ℝ) (Y := ↥(Set.Icc a b))).subtype_val))

private lemma integral_mul_deriv_eq_neg_of_vanish {P P' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P [[a, b]]) (hφ : ContDiff ℝ 2 φ)
    (hderiv : ∀ t ∈ Set.Ioo (min a b) (max a b), HasDerivAt P (P' t) t)
    (hP' : ContinuousOn P' (Set.Icc a b)) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ t in a..b, P t * deriv φ t = - ∫ t in a..b, P' t * φ t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hP
    hφ.continuous.continuousOn hderiv (fun t _ ↦ (hφ.differentiable (by norm_num) t).hasDerivAt)
    (hP'.intervalIntegrable_of_Icc hab) ((hφ.continuous_deriv (by norm_num)).intervalIntegrable a b)
  rw [ha, hb, mul_zero, mul_zero, sub_self, zero_sub] at h; exact h

private lemma integral_add_neg_neg {f g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hh : ContinuousOn h (Set.Icc a b)) :
    (∫ t in a..b, f t) + - (∫ t in a..b, g t) + - (∫ t in a..b, h t) =
      ∫ t in a..b, (f t - g t - h t) := by
  have if' : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have ig' : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have ih' : IntervalIntegrable h volume a b := hh.intervalIntegrable_of_Icc hab
  rw [← sub_eq_add_neg, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub if' ig', ← intervalIntegral.integral_sub (if'.sub ig') ih']

private lemma sq_deriv_le_sq_derivWithin {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) : deriv f t ^ 2 ≤ derivWithin f s t ^ 2 := by
  by_cases hd : DifferentiableAt ℝ f t
  · rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin hs]
  · rw [deriv_zero_of_not_differentiableAt hd, zero_pow (by decide)]; exact sq_nonneg _

private lemma polarSpeedSq_deriv_le_derivWithin {g u v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) : polarSpeedSq g (u t) (deriv u t) (deriv v t) ≤
      polarSpeedSq g (u t) (derivWithin u s t) (derivWithin v s t) :=
  add_le_add (sq_deriv_le_sq_derivWithin hs)
    (mul_le_mul_of_nonneg_left (sq_deriv_le_sq_derivWithin hs) (sq_nonneg _))

private lemma eulerLagrange_u_identity {α u0 u1 u2 v1 v2 g0 g1 R0 : ℝ} (hR0 : R0 ≠ 0)
    (huα : u0 ^ α = u0 ^ (α - 1) * u0) (hRsq : R0 ^ 2 = u1 ^ 2 + g0 ^ 2 * v1 ^ 2) :
    (α * u0 ^ (α - 1) * R0 + u0 ^ α * g0 * g1 * v1 ^ 2 / R0) - (((α * u0 ^ (α - 1) * u1 * u1 +
      u0 ^ α * u2) * R0 - (u0 ^ α * u1) * ((u1 * u2 + g0 * g1 * u1 * v1 ^ 2 +
      g0 ^ 2 * v1 * v2) / R0)) / R0 ^ 2) = u0 ^ (α - 1) * g0 * v1 / R0 ^ 3 * (α * g0 * v1 *
      (u1 ^ 2 + g0 ^ 2 * v1 ^ 2) + u0 * (v1 * g1 * (2 * u1 ^ 2 + g0 ^ 2 * v1 ^ 2) +
      g0 * (u1 * v2 - u2 * v1))) := by rw [huα]; field_simp; rw [hRsq]; ring

private lemma eulerLagrange_v_identity {α u0 u1 u2 v1 v2 g0 g1 R0 : ℝ} (hR0 : R0 ≠ 0)
    (huα : u0 ^ α = u0 ^ (α - 1) * u0) (hRsq : R0 ^ 2 = u1 ^ 2 + g0 ^ 2 * v1 ^ 2) :
    -(((α * u0 ^ (α - 1) * u1 * g0 ^ 2 * v1 + u0 ^ α * (2 * g0 * g1 * u1) * v1 +
      u0 ^ α * g0 ^ 2 * v2) * R0 - (u0 ^ α * g0 ^ 2 * v1) * ((u1 * u2 + g0 * g1 * u1 * v1 ^ 2 +
      g0 ^ 2 * v1 * v2) / R0)) / R0 ^ 2) = -(u0 ^ (α - 1) * g0 * u1 / R0 ^ 3 * (α * g0 * v1 *
      (u1 ^ 2 + g0 ^ 2 * v1 ^ 2) + u0 * (v1 * g1 * (2 * u1 ^ 2 + g0 ^ 2 * v1 ^ 2) +
      g0 * (u1 * v2 - u2 * v1)))) := by rw [huα]; field_simp; rw [hRsq]; ring

private lemma contDiffOn_Icc_derivWithin_props {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ContinuousOn f (Set.Icc a b) ∧
      ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) ∧
      ContinuousOn (iteratedDerivWithin 2 f (Set.Icc a b)) (Set.Icc a b) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt f (derivWithin f (Set.Icc a b) t) t ∧
        HasDerivAt (derivWithin f (Set.Icc a b)) (iteratedDerivWithin 2 f (Set.Icc a b) t) t) := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.derivWithin hud (by norm_num)
  have hiter : iteratedDerivWithin 2 f (Set.Icc a b) =
      derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) := by
    ext t; simp [iteratedDerivWithin_eq_iterate]
  refine ⟨hf.continuousOn, hf1.continuousOn,
    by rw [hiter]; exact hf1.continuousOn_derivWithin hud le_rfl, fun t ht ↦ ?_⟩
  have hmem : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact ⟨by
    rw [derivWithin_of_mem_nhds hmem]
    exact ((hf.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt
      hmem).hasDerivAt,
    by
    rw [hiter, derivWithin_of_mem_nhds hmem]
    exact ((hf1.differentiableOn (by decide) t (Ioo_subset_Icc_self ht)).differentiableAt
      hmem).hasDerivAt⟩

private lemma continuousOn_polarCurvatureBracket_Icc
    (α : ℝ) {g g' u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) (hv : ContDiffOn ℝ 2 v (Set.Icc a b)) :
    ContinuousOn
      (fun t ↦ polarCurvatureBracket α g g' (u t) (derivWithin u (Set.Icc a b) t)
        (iteratedDerivWithin 2 u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)
        (iteratedDerivWithin 2 v (Set.Icc a b) t))
      (Set.Icc a b) := by
  obtain ⟨hu_c, hu1_c, hu2_c, -⟩ := contDiffOn_Icc_derivWithin_props hab hu
  obtain ⟨-, hv1_c, hv2_c, -⟩ := contDiffOn_Icc_derivWithin_props hab hv
  have hg'_c : Continuous g' := by
    rw [show g' = deriv g from funext fun x ↦ (hg' x).deriv.symm]
    exact hg.continuous_deriv (by norm_num)
  have hg0_c := hg.continuous.comp_continuousOn hu_c
  simp only [polarCurvatureBracket_def]
  exact ((((continuousOn_const.mul hg0_c).mul hv1_c).mul
    ((hu1_c.pow 2).add ((hg0_c.pow 2).mul (hv1_c.pow 2)))).add
    (hu_c.mul (((hv1_c.mul (hg'_c.comp_continuousOn hu_c)).mul
      ((continuousOn_const.mul (hu1_c.pow 2)).add ((hg0_c.pow 2).mul (hv1_c.pow 2)))).add
      (hg0_c.mul ((hu1_c.mul hv2_c).sub (hu2_c.mul hv1_c))))))

private lemma hasDerivAt_polarEnergy_param
    (α : ℝ) {g g' u v η ζ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) (hv : ContDiffOn ℝ 2 v (Set.Icc a b))
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ) (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hreg : ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (u t) (derivWithin u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)) :
    HasDerivAt
      (fun ε ↦ polarEnergy α g (fun t ↦ u t + ε * η t) (fun t ↦ v t + ε * ζ t) a b)
      (∫ t in a..b,
        let u1 := derivWithin u (Set.Icc a b) t; let v1 := derivWithin v (Set.Icc a b) t
        let R0 := Real.sqrt (polarSpeedSq g (u t) u1 v1)
        (α * u t ^ (α - 1) * R0 + u t ^ α * g (u t) * g' (u t) * v1 ^ 2 / R0) * η t +
          (u t ^ α * u1 / R0) * deriv η t + (u t ^ α * g (u t) ^ 2 * v1 / R0) * deriv ζ t)
      0 := by
  obtain ⟨hu_c, hu1_c, -, hu_d⟩ := contDiffOn_Icc_derivWithin_props hab hu
  obtain ⟨-, hv1_c, -, hv_d⟩ := contDiffOn_Icc_derivWithin_props hab hv
  set u₁ := derivWithin u (Set.Icc a b); set v₁ := derivWithin v (Set.Icc a b)
  set uε : ℝ → ℝ → ℝ := fun ε t ↦ u t + ε * η t
  set u₁ε : ℝ → ℝ → ℝ := fun ε t ↦ u₁ t + ε * deriv η t
  set v₁ε : ℝ → ℝ → ℝ := fun ε t ↦ v₁ t + ε * deriv ζ t
  set Sε : ℝ → ℝ → ℝ := fun ε t ↦ polarSpeedSq g (uε ε t) (u₁ε ε t) (v₁ε ε t)
  set F : ℝ → ℝ → ℝ := fun ε t ↦ polarLagrangian α g (uε ε t) (u₁ε ε t) (v₁ε ε t)
  have hg'_c : Continuous g' := by
    rw [show g' = deriv g from funext fun x ↦ (hg' x).deriv.symm]
    exact hg.continuous_deriv (by norm_num)
  have hη'_c := hη.continuous_deriv (by norm_num); have hζ'_c := hζ.continuous_deriv (by norm_num)
  have huε_p := continuous_prod_add_mul hu_c hη.continuous
  have hu1ε_p := continuous_prod_add_mul hu1_c hη'_c
  have hv1ε_p := continuous_prod_add_mul hv1_c hζ'_c
  have hSε_p : Continuous (fun p : ℝ × ↥(Set.Icc a b) ↦ Sε p.1 p.2) := by
    simp only [Sε, polarSpeedSq_def]
    exact (hu1ε_p.pow 2).add (((hg.continuous.comp huε_p).pow 2).mul (hv1ε_p.pow 2))
  have hopen : IsOpen {p : ℝ × ↥(Set.Icc a b) | 0 < uε p.1 p.2 ∧ 0 < Sε p.1 p.2} :=
    (isOpen_lt continuous_const huε_p).and (isOpen_lt continuous_const hSε_p)
  have hsub : ({(0 : ℝ)} ×ˢ (univ : Set ↥(Set.Icc a b))) ⊆
      {p : ℝ × ↥(Set.Icc a b) | 0 < uε p.1 p.2 ∧ 0 < Sε p.1 p.2} := by
    rintro ⟨ε, t⟩ ⟨hε0, -⟩; rcases mem_singleton_iff.mp hε0 with rfl
    exact ⟨by simpa [uε] using hu_pos t.1 t.2, by simpa [Sε, uε, u₁ε, v₁ε] using hreg t.1 t.2⟩
  obtain ⟨U, W, hUo, -, h0U, hunivW, hUW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_univ hopen hsub
  obtain ⟨ε₁, hε₁_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo 0 (h0U rfl)
  set r₀ : ℝ := ε₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hε₁_pos
  have hpos_cb : ∀ ε ∈ Metric.closedBall (0 : ℝ) r₀, ∀ t ∈ Set.Icc a b,
      0 < uε ε t ∧ 0 < Sε ε t := fun ε hε t ht ↦
    hUW (show (ε, (⟨t, ht⟩ : ↥(Set.Icc a b))) ∈ U ×ˢ W from
      ⟨hball_sub ((Metric.closedBall_subset_ball (half_lt_self hε₁_pos)) hε), hunivW (mem_univ _)⟩)
  set F' : ℝ → ℝ → ℝ := fun ε t ↦ α * uε ε t ^ (α - 1) * η t * Real.sqrt (Sε ε t) +
    uε ε t ^ α * ((2 * u₁ε ε t * deriv η t + 2 * g (uε ε t) * g' (uε ε t) * η t * v₁ε ε t ^ 2 +
      2 * g (uε ε t) ^ 2 * v₁ε ε t * deriv ζ t) / (2 * Real.sqrt (Sε ε t)))
  have hF'_cont : ContinuousOn (fun p : ℝ × ↥(Set.Icc a b) ↦ F' p.1 p.2)
      (Metric.closedBall (0 : ℝ) r₀ ×ˢ (univ : Set ↥(Set.Icc a b))) := by
    have hproj : Continuous (fun p : ℝ × ↥(Set.Icc a b) ↦ (p.2 : ℝ)) :=
      (continuous_snd (X := ℝ) (Y := ↥(Set.Icc a b))).subtype_val
    have hK : ∀ p ∈ Metric.closedBall (0 : ℝ) r₀ ×ˢ (univ : Set ↥(Set.Icc a b)),
        0 < uε p.1 p.2 ∧ 0 < Sε p.1 p.2 := fun p hp ↦ hpos_cb p.1 hp.1 p.2.1 p.2.2
    refine (((continuousOn_const.mul (huε_p.continuousOn.rpow_const (p := α - 1) fun p hp ↦
      Or.inl (hK p hp).1.ne')).mul (hη.continuous.comp hproj).continuousOn).mul
      hSε_p.sqrt.continuousOn).add ((huε_p.continuousOn.rpow_const (p := α) fun p hp ↦
      Or.inl (hK p hp).1.ne').mul (((((continuous_const.mul hu1ε_p).mul (hη'_c.comp hproj)).add
      (((((continuous_const.mul (hg.continuous.comp huε_p)).mul (hg'_c.comp huε_p)).mul
      (hη.continuous.comp hproj)).mul (hv1ε_p.pow 2)))).add (((continuous_const.mul
      ((hg.continuous.comp huε_p).pow 2)).mul hv1ε_p).mul (hζ'_c.comp hproj))).continuousOn.div
      (continuous_const.mul hSε_p.sqrt).continuousOn fun p hp ↦
        mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hK p hp).2)))
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℝ) r₀ |>.prod isCompact_univ).exists_bound_of_continuousOn hF'_cont
  have hF_diff : ∀ t ∈ Set.Icc a b, ∀ ε ∈ Metric.ball (0 : ℝ) r₀,
      HasDerivAt (fun e ↦ F e t) (F' ε t) ε := fun t ht ε hε ↦ by
    obtain ⟨huε_pos, hSε_pos⟩ := hpos_cb ε (Metric.ball_subset_closedBall hε) t ht
    have h1 : HasDerivAt (fun e ↦ uε e t) (η t) ε := by
      simpa [uε] using ((hasDerivAt_id ε).mul_const (η t)).const_add (u t)
    have h2 : HasDerivAt (fun e ↦ u₁ε e t) (deriv η t) ε := by
      simpa [u₁ε] using ((hasDerivAt_id ε).mul_const (deriv η t)).const_add (u₁ t)
    have h3 : HasDerivAt (fun e ↦ v₁ε e t) (deriv ζ t) ε := by
      simpa [v₁ε] using ((hasDerivAt_id ε).mul_const (deriv ζ t)).const_add (v₁ t)
    have hS_d := polarSpeedSq_hasDerivAt ε (hg' (uε ε t)) h1 h2 h3
    have hrpow_d : HasDerivAt (fun e ↦ uε e t ^ α) (α * uε ε t ^ (α - 1) * η t) ε := by
      convert h1.rpow_const (Or.inl huε_pos.ne') using 1; ring
    simp only [F, polarLagrangian_def]
    convert hasDerivAt_mul_fun hrpow_d (hS_d.sqrt hSε_pos.ne') using 1
  have hF_cont : ∀ ε ∈ Metric.ball (0 : ℝ) r₀, ContinuousOn (F ε) (Set.Icc a b) := fun ε hε ↦ by
    have huε_c : ContinuousOn (uε ε) (Set.Icc a b) :=
      hu_c.add (continuousOn_const.mul hη.continuous.continuousOn)
    have hSε_c : ContinuousOn (Sε ε) (Set.Icc a b) :=
      ((hu1_c.add (continuousOn_const.mul hη'_c.continuousOn)).pow 2).add
        (((hg.continuous.comp_continuousOn huε_c).pow 2).mul
          ((hv1_c.add (continuousOn_const.mul hζ'_c.continuousOn)).pow 2))
    exact (huε_c.rpow_const fun t ht ↦
      Or.inl (hpos_cb ε (Metric.ball_subset_closedBall hε) t ht).1.ne').mul hSε_c.sqrt
  have hF'0_cont : ContinuousOn (F' 0) (Set.Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr (hF'_cont.comp_continuous
      (continuous_const.prodMk continuous_id) fun t ↦ ⟨mem_closedBall_self hr₀_pos.le, mem_univ t⟩)
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) r₀)
    (F := F) (F' := F') (bound := fun _ ↦ M) (Metric.ball_mem_nhds 0 hr₀_pos)
    (eventually_nhds_iff.mpr ⟨Metric.ball 0 r₀, fun ε hε ↦ by
      rw [uIoc_of_le hab.le]
      exact ((hF_cont ε hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
      Metric.isOpen_ball, Metric.mem_ball_self hr₀_pos⟩)
    ((hF_cont 0 (Metric.mem_ball_self hr₀_pos)).intervalIntegrable_of_Icc hab.le)
    (by rw [uIoc_of_le hab.le]
        exact (hF'0_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hM (ε, ⟨t, Ioc_subset_Icc_self ht⟩) ⟨Metric.ball_subset_closedBall hε, mem_univ _⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le hab.le] at ht; exact hF_diff t (Ioc_subset_Icc_self ht) ε hε)
  simp_rw [(fun ε : ℝ ↦ by
    rw [polarEnergy_def, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [Ioo_ae_eq_Ioc] with t hteq htIoc
    have ht : t ∈ Set.Ioo a b := hteq.mpr htIoc
    have hdu : deriv (fun s ↦ u s + ε * η s) t = u₁ε ε t :=
      ((hu_d t ht).1.add ((hη.differentiable (by norm_num) t).hasDerivAt.const_mul ε)).deriv
    have hdv : deriv (fun s ↦ v s + ε * ζ s) t = v₁ε ε t :=
      ((hv_d t ht).1.add ((hζ.differentiable (by norm_num) t).hasDerivAt.const_mul ε)).deriv
    simp only [F, uε, hdu, hdv] :
    ∀ ε : ℝ, polarEnergy α g (fun t ↦ u t + ε * η t) (fun t ↦ v t + ε * ζ t) a b =
      ∫ t in a..b, F ε t)]
  have hF0_eq : (∫ t in a..b, F' 0 t) = ∫ t in a..b,
      ((α * u t ^ (α - 1) * Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t)) +
          u t ^ α * g (u t) * g' (u t) * v₁ t ^ 2 /
            Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t))) * η t +
        (u t ^ α * u₁ t / Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t))) * deriv η t +
        (u t ^ α * g (u t) ^ 2 * v₁ t / Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t))) *
          deriv ζ t) := intervalIntegral.integral_congr fun t _ ↦ by
    simp only [F', uε, u₁ε, v₁ε, Sε, zero_mul, add_zero]; ring
  simpa [u₁, v₁, hF0_eq] using hparam.2

private lemma hasDerivAt_polarEnergy_variation
    (α : ℝ) {g g' u v η ζ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) (hv : ContDiffOn ℝ 2 v (Set.Icc a b))
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ)
    (hηa : η a = 0) (hηb : η b = 0) (hζa : ζ a = 0) (hζb : ζ b = 0)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hreg : ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (u t) (derivWithin u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)) :
    HasDerivAt
      (fun ε ↦ polarEnergy α g (fun t ↦ u t + ε * η t) (fun t ↦ v t + ε * ζ t) a b)
      (∫ t in a..b,
        let u1 := derivWithin u (Set.Icc a b) t; let u2 := iteratedDerivWithin 2 u (Set.Icc a b) t
        let v1 := derivWithin v (Set.Icc a b) t; let v2 := iteratedDerivWithin 2 v (Set.Icc a b) t
        let R0 := Real.sqrt (polarSpeedSq g (u t) u1 v1)
        u t ^ (α - 1) * g (u t) / R0 ^ 3 *
          polarCurvatureBracket α g g' (u t) u1 u2 v1 v2 * (v1 * η t - u1 * ζ t))
      0 := by
  obtain ⟨hu_c, hu1_c, hu2_c, hu_d⟩ := contDiffOn_Icc_derivWithin_props hab hu
  obtain ⟨-, hv1_c, hv2_c, hv_d⟩ := contDiffOn_Icc_derivWithin_props hab hv
  set u₁ := derivWithin u (Set.Icc a b); set u₂ := iteratedDerivWithin 2 u (Set.Icc a b)
  set v₁ := derivWithin v (Set.Icc a b); set v₂ := iteratedDerivWithin 2 v (Set.Icc a b)
  have hg'_c : Continuous g' := by
    rw [show g' = deriv g from funext fun x ↦ (hg' x).deriv.symm]
    exact hg.continuous_deriv (by norm_num)
  have hη'_c := hη.continuous_deriv (by norm_num); have hζ'_c := hζ.continuous_deriv (by norm_num)
  set R : ℝ → ℝ := fun t ↦ Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t))
  have hR_pos : ∀ t ∈ Set.Icc a b, 0 < R t := fun t ht ↦ Real.sqrt_pos.mpr (hreg t ht)
  have hg0_c := hg.continuous.comp_continuousOn hu_c; have hg1_c := hg'_c.comp_continuousOn hu_c
  have hR_c : ContinuousOn R (Set.Icc a b) :=
    ((hu1_c.pow 2).add ((hg0_c.pow 2).mul (hv1_c.pow 2))).sqrt
  have huα_c := hu_c.rpow_const (p := α) fun t ht ↦ Or.inl (hu_pos t ht).ne'
  have huα1_c := hu_c.rpow_const (p := α - 1) fun t ht ↦ Or.inl (hu_pos t ht).ne'
  set D : ℝ → ℝ := fun t ↦
    (u₁ t * u₂ t + g (u t) * g' (u t) * u₁ t * v₁ t ^ 2 + g (u t) ^ 2 * v₁ t * v₂ t) / R t
  set P₁ : ℝ → ℝ := fun t ↦ u t ^ α * u₁ t / R t
  set P₂ : ℝ → ℝ := fun t ↦ u t ^ α * g (u t) ^ 2 * v₁ t / R t
  set P₁' : ℝ → ℝ := fun t ↦
    ((α * u t ^ (α - 1) * u₁ t * u₁ t + u t ^ α * u₂ t) * R t - u t ^ α * u₁ t * D t) / R t ^ 2
  set P₂' : ℝ → ℝ := fun t ↦ ((α * u t ^ (α - 1) * u₁ t * g (u t) ^ 2 * v₁ t +
    u t ^ α * (2 * g (u t) * g' (u t) * u₁ t) * v₁ t + u t ^ α * g (u t) ^ 2 * v₂ t) * R t -
    u t ^ α * g (u t) ^ 2 * v₁ t * D t) / R t ^ 2
  set Q : ℝ → ℝ := fun t ↦ α * u t ^ (α - 1) * R t + u t ^ α * g (u t) * g' (u t) * v₁ t ^ 2 / R t
  have hP1_c : ContinuousOn P₁ [[a, b]] :=
    uIcc_of_le hab.le ▸ (huα_c.mul hu1_c).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hP2_c : ContinuousOn P₂ [[a, b]] := uIcc_of_le hab.le ▸
    ((huα_c.mul (hg0_c.pow 2)).mul hv1_c).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hP_deriv : ∀ t ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt P₁ (P₁' t) t ∧ HasDerivAt P₂ (P₂' t) t := fun t ht ↦ by
    rw [min_eq_left hab.le, max_eq_right hab.le] at ht
    have htIcc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    obtain ⟨hut, hu1t⟩ := hu_d t ht; obtain ⟨_, hv1t⟩ := hv_d t ht
    have hgt : HasDerivAt (fun s ↦ g (u s)) (g' (u t) * u₁ t) t := (hg' (u t)).comp t hut
    have hRt : HasDerivAt R (D t) t := by
      convert (polarSpeedSq_hasDerivAt t (hg' (u t)) hut hu1t hv1t).sqrt
        (hreg t htIcc).ne' using 1; ring
    have huαt : HasDerivAt (fun s ↦ u s ^ α) (α * u t ^ (α - 1) * u₁ t) t := by
      convert hut.rpow_const (Or.inl (hu_pos t htIcc).ne') using 1; ring
    refine ⟨?_, ?_⟩
    · convert hasDerivAt_div_fun (hasDerivAt_mul_fun huαt hu1t) hRt (hR_pos t htIcc).ne' using 1
    · convert hasDerivAt_div_fun
        (hasDerivAt_mul_fun (hasDerivAt_mul_fun huαt (hasDerivAt_sq hgt)) hv1t)
        hRt (hR_pos t htIcc).ne' using 1; ring
  have hD_c : ContinuousOn D (Set.Icc a b) := (((hu1_c.mul hu2_c).add
    (((hg0_c.mul hg1_c).mul hu1_c).mul (hv1_c.pow 2))).add
    (((hg0_c.pow 2).mul hv1_c).mul hv2_c)).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hP1'_c : ContinuousOn P₁' (Set.Icc a b) := (((((continuousOn_const.mul huα1_c).mul hu1_c).mul
    hu1_c).add (huα_c.mul hu2_c)).mul hR_c |>.sub ((huα_c.mul hu1_c).mul hD_c)).div
    (hR_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hR_pos t ht).ne'
  have hP2'_c : ContinuousOn P₂' (Set.Icc a b) := ((((((continuousOn_const.mul huα1_c).mul
    hu1_c).mul (hg0_c.pow 2)).mul hv1_c).add ((huα_c.mul (((continuousOn_const.mul hg0_c).mul
    hg1_c).mul hu1_c)).mul hv1_c)).add ((huα_c.mul (hg0_c.pow 2)).mul hv2_c) |>.mul hR_c |>.sub
    (((huα_c.mul (hg0_c.pow 2)).mul hv1_c).mul hD_c)).div
    (hR_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hR_pos t ht).ne'
  have hQ_c : ContinuousOn Q (Set.Icc a b) := ((continuousOn_const.mul huα1_c).mul hR_c).add
    ((((huα_c.mul hg0_c).mul hg1_c).mul (hv1_c.pow 2)).div hR_c fun t ht ↦ (hR_pos t ht).ne')
  have hiQ : IntervalIntegrable (fun t ↦ Q t * η t) volume a b :=
    (hQ_c.mul hη.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  have hi1 : IntervalIntegrable (fun t ↦ P₁ t * deriv η t) volume a b :=
    ((uIcc_of_le hab.le ▸ hP1_c).mul hη'_c.continuousOn).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun t ↦ P₂ t * deriv ζ t) volume a b :=
    ((uIcc_of_le hab.le ▸ hP2_c).mul hζ'_c.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint_eq : (∫ t in a..b, (Q t * η t + P₁ t * deriv η t + P₂ t * deriv ζ t)) =
      ∫ t in a..b, (u t ^ (α - 1) * g (u t) / R t ^ 3 *
        polarCurvatureBracket α g g' (u t) (u₁ t) (u₂ t) (v₁ t) (v₂ t) *
        (v₁ t * η t - u₁ t * ζ t)) := by
    rw [intervalIntegral.integral_add (hiQ.add hi1) hi2, intervalIntegral.integral_add hiQ hi1,
      integral_mul_deriv_eq_neg_of_vanish hab.le hP1_c hη (fun t ht ↦ (hP_deriv t ht).1)
        hP1'_c hηa hηb,
      integral_mul_deriv_eq_neg_of_vanish hab.le hP2_c hζ (fun t ht ↦ (hP_deriv t ht).2)
        hP2'_c hζa hζb,
      integral_add_neg_neg hab.le (f := fun t ↦ Q t * η t) (g := fun t ↦ P₁' t * η t)
        (h := fun t ↦ P₂' t * ζ t) (hQ_c.mul hη.continuous.continuousOn)
        (hP1'_c.mul hη.continuous.continuousOn) (hP2'_c.mul hζ.continuous.continuousOn)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    have huα : u t ^ α = u t ^ (α - 1) * u t := by
      rw [Real.rpow_sub_one (hu_pos t ht).ne' α, div_mul_cancel₀ _ (hu_pos t ht).ne']
    have hRsq : R t ^ 2 = u₁ t ^ 2 + g (u t) ^ 2 * v₁ t ^ 2 := by
      simpa [R, polarSpeedSq_def] using Real.sq_sqrt (hreg t ht).le
    calc Q t * η t - P₁' t * η t - P₂' t * ζ t
        = (Q t - P₁' t) * η t + (-P₂' t) * ζ t := by ring
      _ = u t ^ (α - 1) * g (u t) / R t ^ 3 *
            polarCurvatureBracket α g g' (u t) (u₁ t) (u₂ t) (v₁ t) (v₂ t) *
            (v₁ t * η t - u₁ t * ζ t) := by
          rw [eulerLagrange_u_identity (α := α) (u2 := u₂ t) (v2 := v₂ t)
              (g1 := g' (u t)) (hR_pos t ht).ne' huα hRsq,
            eulerLagrange_v_identity (α := α) (u2 := u₂ t) (v2 := v₂ t)
              (g1 := g' (u t)) (hR_pos t ht).ne' huα hRsq]
          simp only [polarCurvatureBracket_def]; ring
  rw [← hint_eq]
  exact hasDerivAt_polarEnergy_param α hab hg hg' hu hv hη hζ hu_pos hreg

/-- Euler–Lagrange equivalence on `[a, b]` using within-interval derivatives (`derivWithin` and
`iteratedDerivWithin 2`) for `C^2` functions on `[a, b]`. -/
theorem isPolarStationary_iff_polarCurvatureBracket_within
    (α : ℝ) {g g' u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) (hv : ContDiffOn ℝ 2 v (Set.Icc a b))
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t) (hg_pos : ∀ t ∈ Set.Icc a b, 0 < g (u t))
    (hreg : ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (u t) (derivWithin u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)) :
    IsPolarStationary α g u v a b ↔ ∀ t ∈ Set.Icc a b,
      polarCurvatureBracket α g g' (u t) (derivWithin u (Set.Icc a b) t)
        (iteratedDerivWithin 2 u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)
        (iteratedDerivWithin 2 v (Set.Icc a b) t) = 0 := by
  obtain ⟨hu_c, hu1_c, -, -⟩ := contDiffOn_Icc_derivWithin_props hab hu
  obtain ⟨-, hv1_c, -, -⟩ := contDiffOn_Icc_derivWithin_props hab hv
  set u₁ := derivWithin u (Set.Icc a b); set u₂ := iteratedDerivWithin 2 u (Set.Icc a b)
  set v₁ := derivWithin v (Set.Icc a b); set v₂ := iteratedDerivWithin 2 v (Set.Icc a b)
  set W : ℝ → ℝ := fun t ↦ u t ^ (α - 1) * g (u t) / Real.sqrt (polarSpeedSq g (u t) (u₁ t)
    (v₁ t)) ^ 3 * polarCurvatureBracket α g g' (u t) (u₁ t) (u₂ t) (v₁ t) (v₂ t)
  constructor
  · intro hstat
    have hg0_c := hg.continuous.comp_continuousOn hu_c
    have hW_c : ContinuousOn W (Set.Icc a b) := ((hu_c.rpow_const fun t ht ↦
      Or.inl (hu_pos t ht).ne').mul hg0_c |>.div (((hu1_c.pow 2).add ((hg0_c.pow 2).mul
      (hv1_c.pow 2))).sqrt.pow 3) fun t ht ↦ pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr
      (hreg t ht))).mul (continuousOn_polarCurvatureBracket_Icc α hab hg hg' hu hv)
    have hWv : ∀ t ∈ Set.Icc a b, W t * v₁ t = 0 :=
      eq_zero_on_Icc_of_integral_mul_eq_zero hab (hW_c.mul hv1_c) fun η hη ha hb ↦ by
        simpa [W, u₁, u₂, v₁, v₂, mul_assoc] using (hasDerivAt_polarEnergy_variation α hab hg hg' hu
          hv hη (contDiff_const (c := (0 : ℝ))) ha hb rfl rfl hu_pos hreg).unique
          (hstat η (fun _ ↦ 0) hη (contDiff_const (c := (0 : ℝ))) ha hb rfl rfl)
    have hWu : ∀ t ∈ Set.Icc a b, -(W t * u₁ t) = 0 :=
      eq_zero_on_Icc_of_integral_mul_eq_zero hab (hW_c.mul hu1_c).neg fun ζ hζ ha hb ↦ by
        simpa [W, u₁, u₂, v₁, v₂, mul_assoc] using (hasDerivAt_polarEnergy_variation α hab hg hg' hu
          hv (contDiff_const (c := (0 : ℝ))) hζ rfl rfl ha hb hu_pos hreg).unique
          (hstat (fun _ ↦ 0) ζ (contDiff_const (c := (0 : ℝ))) hζ rfl rfl ha hb)
    intro t ht
    have hW0 : W t = 0 := by
      by_cases hv0 : v₁ t = 0
      · exact (mul_eq_zero.mp (neg_eq_zero.mp (hWu t ht))).resolve_right fun h ↦ by
          have hr := hreg t ht; simp [polarSpeedSq_def, h, hv0] at hr
      · exact (mul_eq_zero.mp (hWv t ht)).resolve_right hv0
    exact (mul_eq_zero.mp hW0).resolve_left (div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos
      (hu_pos t ht) _).ne' (hg_pos t ht).ne') (pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr (hreg t ht))))
  · intro hbracket η ζ hη hζ hηa hηb hζa hζb
    convert hasDerivAt_polarEnergy_variation α hab hg hg' hu hv
      hη hζ hηa hηb hζa hζb hu_pos hreg using 1
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp only [u₁, u₂, v₁, v₂, hbracket t (Ioc_subset_Icc_self ht), mul_zero, zero_mul]).symm

/-- Euler–Lagrange equivalence on the open interval `(a, b)` for `C^2` curves on `[a, b]`. -/
theorem isPolarStationary_iff_polarCurvatureBracket_Ioo
    (α : ℝ) {g g' u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) (hv : ContDiffOn ℝ 2 v (Set.Icc a b))
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t) (hg_pos : ∀ t ∈ Set.Icc a b, 0 < g (u t))
    (hreg : ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (u t) (derivWithin u (Set.Icc a b) t) (derivWithin v (Set.Icc a b) t)) :
    IsPolarStationary α g u v a b ↔ ∀ t ∈ Set.Ioo a b,
      polarCurvatureBracket α g g' (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0 := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rw [isPolarStationary_iff_polarCurvatureBracket_within α hab hg hg' hu hv hu_pos hg_pos hreg]
  have hinterior : ∀ t ∈ Set.Ioo a b, polarCurvatureBracket α g g' (u t)
      (derivWithin u (Set.Icc a b) t) (iteratedDerivWithin 2 u (Set.Icc a b) t)
      (derivWithin v (Set.Icc a b) t) (iteratedDerivWithin 2 v (Set.Icc a b) t) =
      polarCurvatureBracket α g g' (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) := fun t ht ↦ by
    have hmem : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    rw [derivWithin_of_mem_nhds hmem, derivWithin_of_mem_nhds hmem,
      iteratedDerivWithin_eq_iteratedDeriv hud ((hu t (Ioo_subset_Icc_self ht)).contDiffAt hmem)
        (Ioo_subset_Icc_self ht),
      iteratedDerivWithin_eq_iteratedDeriv hud ((hv t (Ioo_subset_Icc_self ht)).contDiffAt hmem)
        (Ioo_subset_Icc_self ht)]
    simp [iteratedDeriv_eq_iterate]
  constructor
  · intro h t ht; rw [← hinterior t ht]; exact h t (Ioo_subset_Icc_self ht)
  · intro h t ht
    have hB_c := continuousOn_polarCurvatureBracket_Icc α hab hg hg' hu hv
    have hnebot : (𝓝[Set.Ioo a b] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
    have hev : (fun s ↦ polarCurvatureBracket α g g' (u s) (derivWithin u (Set.Icc a b) s)
        (iteratedDerivWithin 2 u (Set.Icc a b) s) (derivWithin v (Set.Icc a b) s)
        (iteratedDerivWithin 2 v (Set.Icc a b) s)) =ᶠ[𝓝[Set.Ioo a b] t] 0 :=
      eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Pi.zero_apply]; rw [hinterior s hs]; exact h s hs
    exact tendsto_nhds_unique ((hB_c t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' hev.symm)

/-- Euler–Lagrange equivalence on the closed interval `[a, b]` using two-sided derivatives `deriv`
and `deriv (deriv _)` when `u` and `v` are `C^2` in a neighborhood of `[a, b]`. -/
theorem isPolarStationary_iff_polarCurvatureBracket
    (α : ℝ) {g g' u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t) (hg_pos : ∀ t ∈ Set.Icc a b, 0 < g (u t))
    (hreg : ∀ t ∈ Set.Icc a b, 0 < polarSpeedSq g (u t) (deriv u t) (deriv v t)) :
    IsPolarStationary α g u v a b ↔ ∀ t ∈ Set.Icc a b,
      polarCurvatureBracket α g g' (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0 := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have heq_deriv : ∀ t ∈ Set.Icc a b, derivWithin u (Set.Icc a b) t = deriv u t ∧
      iteratedDerivWithin 2 u (Set.Icc a b) t = deriv (deriv u) t ∧
      derivWithin v (Set.Icc a b) t = deriv v t ∧
      iteratedDerivWithin 2 v (Set.Icc a b) t = deriv (deriv v) t := fun t ht ↦ by
    refine ⟨((hu t ht).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
      (hud.uniqueDiffWithinAt ht), ?_,
      ((hv t ht).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
      (hud.uniqueDiffWithinAt ht), ?_⟩
    · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu t ht) ht]; simp [iteratedDeriv_eq_iterate]
    · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hv t ht) ht]; simp [iteratedDeriv_eq_iterate]
  rw [isPolarStationary_iff_polarCurvatureBracket_within α hab hg hg' (fun t ht ↦
    (hu t ht).contDiffWithinAt) (fun t ht ↦ (hv t ht).contDiffWithinAt) hu_pos hg_pos fun t ht ↦ by
      obtain ⟨hdu, -, hdv, -⟩ := heq_deriv t ht; rw [hdu, hdv]; exact hreg t ht]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hdu, hd2u, hdv, hd2v⟩ := heq_deriv t ht; rw [hdu, hd2u, hdv, hd2v]

private lemma hasDerivAt_polarEnergy_general_param
    (α : ℝ) {g g' : ℝ → ℝ} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    {U V U_ε Ut_ε Vt_ε : ℝ → ℝ → ℝ}
    (hU_pos : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, 0 < U ε t)
    (hreg_ε : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (U ε t) (deriv (U ε) t) (deriv (V ε) t))
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hVt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ut_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hVtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Vt_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hU_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ U s t) (U_ε ε t) ε)
    (hUt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (U s) t) (Ut_ε ε t) ε)
    (hVt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (V s) t) (Vt_ε ε t) ε) :
    HasDerivAt (fun ε ↦ polarEnergy α g (U ε) (V ε) a b)
      (∫ t in a..b,
        let R0 := Real.sqrt (polarSpeedSq g (U 0 t) (deriv (U 0) t) (deriv (V 0) t))
        (α * U 0 t ^ (α - 1) * R0 +
            U 0 t ^ α * g (U 0 t) * g' (U 0 t) * deriv (V 0) t ^ 2 / R0) * U_ε 0 t +
          (U 0 t ^ α * deriv (U 0) t / R0) * Ut_ε 0 t +
          (U 0 t ^ α * g (U 0 t) ^ 2 * deriv (V 0) t / R0) * Vt_ε 0 t)
      0 := by
  set r₀ : ℝ := δ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ
  have hcball_sub : ∀ ε ∈ Metric.closedBall (0 : ℝ) r₀, ε ∈ Set.Ioo (-δ) δ := fun ε hε ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hε
    have hε' : -(δ / 2) ≤ ε ∧ ε ≤ δ / 2 := abs_le.mp hε
    exact ⟨by linarith, by linarith⟩
  set S : ℝ → ℝ → ℝ := fun ε t ↦ polarSpeedSq g (U ε t) (deriv (U ε) t) (deriv (V ε) t)
  set F : ℝ → ℝ → ℝ := fun ε t ↦ polarLagrangian α g (U ε t) (deriv (U ε) t) (deriv (V ε) t)
  set F' : ℝ → ℝ → ℝ := fun ε t ↦ α * U ε t ^ (α - 1) * U_ε ε t * Real.sqrt (S ε t) +
    U ε t ^ α * ((2 * deriv (U ε) t * Ut_ε ε t +
      2 * g (U ε t) * g' (U ε t) * U_ε ε t * deriv (V ε) t ^ 2 +
      2 * g (U ε t) ^ 2 * deriv (V ε) t * Vt_ε ε t) / (2 * Real.sqrt (S ε t)))
  have hg'_c : Continuous g' := by
    rw [show g' = deriv g from funext fun x ↦ (hg' x).deriv.symm]
    exact hg.continuous_deriv (by norm_num)
  have hS_cont : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) := by
    simp only [S, polarSpeedSq_def]
    exact (hUt_cont.pow 2).add
      (((hg.continuous.comp_continuousOn hU_cont).pow 2).mul (hVt_cont.pow 2))
  have hF'_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) := by
    have hg0 := hg.continuous.comp_continuousOn hU_cont
    have hg1 := hg'_c.comp_continuousOn hU_cont
    refine (((continuousOn_const.mul (hU_cont.rpow_const fun p hp ↦
      Or.inl (hU_pos p.1 hp.1 p.2 hp.2).ne')).mul hUε_cont).mul hS_cont.sqrt).add
      ((hU_cont.rpow_const fun p hp ↦ Or.inl (hU_pos p.1 hp.1 p.2 hp.2).ne').mul
        (((((continuousOn_const.mul hUt_cont).mul hUtε_cont).add
          ((((continuousOn_const.mul hg0).mul hg1).mul hUε_cont).mul (hVt_cont.pow 2))).add
          (((continuousOn_const.mul (hg0.pow 2)).mul hVt_cont).mul hVtε_cont)).div
          (continuousOn_const.mul hS_cont.sqrt) fun p hp ↦
            mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hreg_ε p.1 hp.1 p.2 hp.2))))
  have hK_sub : Metric.closedBall (0 : ℝ) r₀ ×ˢ Set.Icc a b ⊆ Set.Ioo (-δ) δ ×ˢ Set.Icc a b :=
    Set.prod_mono (fun ε hε ↦ hcball_sub ε hε) Subset.rfl
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : ℝ) r₀).prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.mono hK_sub)
  have hF_cont : ∀ ε ∈ Metric.ball (0 : ℝ) r₀, ContinuousOn (F ε) (Set.Icc a b) := fun ε hε ↦ by
    have hε_mem : ε ∈ Set.Ioo (-δ) δ := hcball_sub ε (Metric.ball_subset_closedBall hε)
    have hmap : ContinuousOn (fun t : ℝ ↦ (ε, t)) (Set.Icc a b) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hU_c := hU_cont.comp hmap fun t ht ↦ ⟨hε_mem, ht⟩
    have hS_c := hS_cont.comp hmap fun t ht ↦ ⟨hε_mem, ht⟩
    exact (hU_c.rpow_const fun t ht ↦ Or.inl (hU_pos ε hε_mem t ht).ne').mul hS_c.sqrt
  have hF'0_cont : ContinuousOn (F' 0) (Set.Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht⟩
  have hF_diff : ∀ t ∈ Set.Icc a b, ∀ ε ∈ Metric.ball (0 : ℝ) r₀,
      HasDerivAt (fun e ↦ F e t) (F' ε t) ε := fun t ht ε hε ↦ by
    have hε_mem : ε ∈ Set.Ioo (-δ) δ := hcball_sub ε (Metric.ball_subset_closedBall hε)
    have hS_d := polarSpeedSq_hasDerivAt ε (hg' (U ε t))
      (hU_deriv ε hε_mem t ht) (hUt_deriv ε hε_mem t ht) (hVt_deriv ε hε_mem t ht)
    have hrpow_d : HasDerivAt (fun e ↦ U e t ^ α) (α * U ε t ^ (α - 1) * U_ε ε t) ε := by
      convert (hU_deriv ε hε_mem t ht).rpow_const (Or.inl (hU_pos ε hε_mem t ht).ne') using 1
      ring
    simp only [F, polarLagrangian_def]
    convert hasDerivAt_mul_fun hrpow_d (hS_d.sqrt (hreg_ε ε hε_mem t ht).ne') using 1
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) r₀)
    (F := F) (F' := F') (bound := fun _ ↦ M) (Metric.ball_mem_nhds 0 hr₀_pos)
    (eventually_nhds_iff.mpr ⟨Metric.ball 0 r₀, fun ε hε ↦ by
      rw [uIoc_of_le hab.le]
      exact ((hF_cont ε hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
      Metric.isOpen_ball, Metric.mem_ball_self hr₀_pos⟩)
    ((hF_cont 0 (Metric.mem_ball_self hr₀_pos)).intervalIntegrable_of_Icc hab.le)
    (by rw [uIoc_of_le hab.le]
        exact (hF'0_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hM (ε, t) ⟨Metric.ball_subset_closedBall hε, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le hab.le] at ht; exact hF_diff t (Ioc_subset_Icc_self ht) ε hε)
  have hF0_eq : (∫ t in a..b, F' 0 t) = ∫ t in a..b,
      let R0 := Real.sqrt (polarSpeedSq g (U 0 t) (deriv (U 0) t) (deriv (V 0) t))
      (α * U 0 t ^ (α - 1) * R0 +
          U 0 t ^ α * g (U 0 t) * g' (U 0 t) * deriv (V 0) t ^ 2 / R0) * U_ε 0 t +
        (U 0 t ^ α * deriv (U 0) t / R0) * Ut_ε 0 t +
        (U 0 t ^ α * g (U 0 t) ^ 2 * deriv (V 0) t / R0) * Vt_ε 0 t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [F', S]; ring
  simpa [polarEnergy_def, F, hF0_eq] using hparam.2

/-- First variation of `polarEnergy` vanishes at `ε = 0` for a general two-parameter variation
`(U ε, V ε)` about a curve `(u, v)` satisfying the polar curvature bracket equation on `[a, b]`. -/
theorem hasDerivAt_polarEnergy_of_polarCurvatureBracket_eq_zero
    (α : ℝ) {g g' u v : ℝ → ℝ} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hg : ContDiff ℝ 2 g) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < polarSpeedSq g (u t) (deriv u t) (deriv v t))
    (hbr : ∀ t ∈ Set.Icc a b,
      polarCurvatureBracket α g g' (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0)
    {U V U_ε Ut_ε Vt_ε : ℝ → ℝ → ℝ} {η ζ : ℝ → ℝ}
    (hU0 : ∀ t ∈ Set.Icc a b, U 0 t = u t)
    (hUt0 : ∀ t ∈ Set.Icc a b, deriv (U 0) t = deriv u t)
    (hVt0 : ∀ t ∈ Set.Icc a b, deriv (V 0) t = deriv v t)
    (hU_pos : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, 0 < U ε t)
    (hreg_ε : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq g (U ε t) (deriv (U ε) t) (deriv (V ε) t))
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hVt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hUtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ut_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hVtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Vt_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b))
    (hU_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ U s t) (U_ε ε t) ε)
    (hUt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (U s) t) (Ut_ε ε t) ε)
    (hVt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (V s) t) (Vt_ε ε t) ε)
    (hη_eq : ∀ t ∈ Set.Icc a b, η t = U_ε 0 t)
    (hη_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt η (Ut_ε 0 t) (Set.Icc a b) t)
    (hζ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ζ (Vt_ε 0 t) (Set.Icc a b) t)
    (hηa : η a = 0) (hηb : η b = 0) (hζa : ζ a = 0) (hζb : ζ b = 0) :
    HasDerivAt (fun ε ↦ polarEnergy α g (U ε) (V ε) a b) 0 0 := by
  have hparam := hasDerivAt_polarEnergy_general_param α hab hδ hg hg' hU_pos hreg_ε
    hU_cont hUt_cont hVt_cont hUε_cont hUtε_cont hVtε_cont hU_deriv hUt_deriv hVt_deriv
  set u₁ := deriv u; set u₂ := deriv (deriv u)
  set v₁ := deriv v; set v₂ := deriv (deriv v)
  set R : ℝ → ℝ := fun t ↦ Real.sqrt (polarSpeedSq g (u t) (u₁ t) (v₁ t))
  set D : ℝ → ℝ := fun t ↦
    (u₁ t * u₂ t + g (u t) * g' (u t) * u₁ t * v₁ t ^ 2 + g (u t) ^ 2 * v₁ t * v₂ t) / R t
  set P₁ : ℝ → ℝ := fun t ↦ u t ^ α * u₁ t / R t
  set P₂ : ℝ → ℝ := fun t ↦ u t ^ α * g (u t) ^ 2 * v₁ t / R t
  set P₁' : ℝ → ℝ := fun t ↦
    ((α * u t ^ (α - 1) * u₁ t * u₁ t + u t ^ α * u₂ t) * R t - u t ^ α * u₁ t * D t) / R t ^ 2
  set P₂' : ℝ → ℝ := fun t ↦ ((α * u t ^ (α - 1) * u₁ t * g (u t) ^ 2 * v₁ t +
    u t ^ α * (2 * g (u t) * g' (u t) * u₁ t) * v₁ t + u t ^ α * g (u t) ^ 2 * v₂ t) * R t -
    u t ^ α * g (u t) ^ 2 * v₁ t * D t) / R t ^ 2
  set Q : ℝ → ℝ := fun t ↦ α * u t ^ (α - 1) * R t + u t ^ α * g (u t) * g' (u t) * v₁ t ^ 2 / R t
  have hg'_c : Continuous g' := by
    rw [show g' = deriv g from funext fun x ↦ (hg' x).deriv.symm]
    exact hg.continuous_deriv (by norm_num)
  have hu_c : ContinuousOn u (Set.Icc a b) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hu1_c : ContinuousOn u₁ (Set.Icc a b) := fun t ht ↦
    ((hu t ht).derivWithin (by norm_num) : ContDiffAt ℝ 1 u₁ t).continuousAt.continuousWithinAt
  have hu2_c : ContinuousOn u₂ (Set.Icc a b) := fun t ht ↦
    (((hu t ht).derivWithin (by norm_num) : ContDiffAt ℝ 1 u₁ t).derivWithin
      (by norm_num) : ContDiffAt ℝ 0 u₂ t).continuousAt.continuousWithinAt
  have hv1_c : ContinuousOn v₁ (Set.Icc a b) := fun t ht ↦
    ((hv t ht).derivWithin (by norm_num) : ContDiffAt ℝ 1 v₁ t).continuousAt.continuousWithinAt
  have hv2_c : ContinuousOn v₂ (Set.Icc a b) := fun t ht ↦
    (((hv t ht).derivWithin (by norm_num) : ContDiffAt ℝ 1 v₁ t).derivWithin
      (by norm_num) : ContDiffAt ℝ 0 v₂ t).continuousAt.continuousWithinAt
  have hη_c : ContinuousOn η (Set.Icc a b) := fun t ht ↦ (hη_deriv t ht).continuousWithinAt
  have hζ_c : ContinuousOn ζ (Set.Icc a b) := fun t ht ↦ (hζ_deriv t ht).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hUtε0_c : ContinuousOn (Ut_ε 0) (Set.Icc a b) :=
    hUtε_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨h0_mem, ht⟩
  have hVtε0_c : ContinuousOn (Vt_ε 0) (Set.Icc a b) :=
    hVtε_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨h0_mem, ht⟩
  have hR_pos : ∀ t ∈ Set.Icc a b, 0 < R t := fun t ht ↦ Real.sqrt_pos.mpr (hreg t ht)
  have hg0_c := hg.continuous.comp_continuousOn hu_c
  have hg1_c := hg'_c.comp_continuousOn hu_c
  have hR_c : ContinuousOn R (Set.Icc a b) :=
    ((hu1_c.pow 2).add ((hg0_c.pow 2).mul (hv1_c.pow 2))).sqrt
  have huα_c := hu_c.rpow_const (p := α) fun t ht ↦ Or.inl (hu_pos t ht).ne'
  have huα1_c := hu_c.rpow_const (p := α - 1) fun t ht ↦ Or.inl (hu_pos t ht).ne'
  have hP1_c : ContinuousOn P₁ (Set.Icc a b) :=
    (huα_c.mul hu1_c).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hP2_c : ContinuousOn P₂ (Set.Icc a b) :=
    ((huα_c.mul (hg0_c.pow 2)).mul hv1_c).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hD_c : ContinuousOn D (Set.Icc a b) := (((hu1_c.mul hu2_c).add
    (((hg0_c.mul hg1_c).mul hu1_c).mul (hv1_c.pow 2))).add
    (((hg0_c.pow 2).mul hv1_c).mul hv2_c)).div hR_c fun t ht ↦ (hR_pos t ht).ne'
  have hP1'_c : ContinuousOn P₁' (Set.Icc a b) := (((((continuousOn_const.mul huα1_c).mul hu1_c).mul
    hu1_c).add (huα_c.mul hu2_c)).mul hR_c |>.sub ((huα_c.mul hu1_c).mul hD_c)).div
    (hR_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hR_pos t ht).ne'
  have hP2'_c : ContinuousOn P₂' (Set.Icc a b) := ((((((continuousOn_const.mul huα1_c).mul
    hu1_c).mul (hg0_c.pow 2)).mul hv1_c).add ((huα_c.mul (((continuousOn_const.mul hg0_c).mul
    hg1_c).mul hu1_c)).mul hv1_c)).add ((huα_c.mul (hg0_c.pow 2)).mul hv2_c) |>.mul hR_c |>.sub
    (((huα_c.mul (hg0_c.pow 2)).mul hv1_c).mul hD_c)).div
    (hR_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hR_pos t ht).ne'
  have hQ_c : ContinuousOn Q (Set.Icc a b) := ((continuousOn_const.mul huα1_c).mul hR_c).add
    ((((huα_c.mul hg0_c).mul hg1_c).mul (hv1_c.pow 2)).div hR_c fun t ht ↦ (hR_pos t ht).ne')
  have hP_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt P₁ (P₁' t) t ∧ HasDerivAt P₂ (P₂' t) t :=
    fun t ht ↦ by
    have htIcc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    have hut : HasDerivAt u (u₁ t) t := ((hu t htIcc).differentiableAt (by norm_num)).hasDerivAt
    have hu1t : HasDerivAt u₁ (u₂ t) t :=
      (((hu t htIcc).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by norm_num)).hasDerivAt
    have hv1t : HasDerivAt v₁ (v₂ t) t :=
      (((hv t htIcc).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by norm_num)).hasDerivAt
    have hgt : HasDerivAt (fun s ↦ g (u s)) (g' (u t) * u₁ t) t := (hg' (u t)).comp t hut
    have hRt : HasDerivAt R (D t) t := by
      convert (polarSpeedSq_hasDerivAt t (hg' (u t)) hut hu1t hv1t).sqrt
        (hreg t htIcc).ne' using 1; ring
    have huαt : HasDerivAt (fun s ↦ u s ^ α) (α * u t ^ (α - 1) * u₁ t) t := by
      convert hut.rpow_const (Or.inl (hu_pos t htIcc).ne') using 1; ring
    refine ⟨?_, ?_⟩
    · convert hasDerivAt_div_fun (hasDerivAt_mul_fun huαt hu1t) hRt (hR_pos t htIcc).ne' using 1
    · convert hasDerivAt_div_fun
        (hasDerivAt_mul_fun (hasDerivAt_mul_fun huαt (hasDerivAt_sq hgt)) hv1t)
        hRt (hR_pos t htIcc).ne' using 1; ring
  have hftc1 : ∫ t in a..b, (P₁' t * η t + P₁ t * Ut_ε 0 t) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hP1_c.mul hη_c)
      (fun t ht ↦ (hP_deriv t ht).1.mul
        ((hη_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
      (((hP1'_c.mul hη_c).add (hP1_c.mul hUtε0_c)).intervalIntegrable_of_Icc hab.le)
    simp only [Pi.mul_apply, hηa, hηb, mul_zero, sub_self] at h; exact h
  have hftc2 : ∫ t in a..b, (P₂' t * ζ t + P₂ t * Vt_ε 0 t) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hP2_c.mul hζ_c)
      (fun t ht ↦ (hP_deriv t ht).2.mul
        ((hζ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
      (((hP2'_c.mul hζ_c).add (hP2_c.mul hVtε0_c)).intervalIntegrable_of_Icc hab.le)
    simp only [Pi.mul_apply, hζa, hζb, mul_zero, sub_self] at h; exact h
  have hiP1'η : IntervalIntegrable (fun t ↦ P₁' t * η t) volume a b :=
    (hP1'_c.mul hη_c).intervalIntegrable_of_Icc hab.le
  have hiP1Ut : IntervalIntegrable (fun t ↦ P₁ t * Ut_ε 0 t) volume a b :=
    (hP1_c.mul hUtε0_c).intervalIntegrable_of_Icc hab.le
  have hiP2'ζ : IntervalIntegrable (fun t ↦ P₂' t * ζ t) volume a b :=
    (hP2'_c.mul hζ_c).intervalIntegrable_of_Icc hab.le
  have hiP2Vt : IntervalIntegrable (fun t ↦ P₂ t * Vt_ε 0 t) volume a b :=
    (hP2_c.mul hVtε0_c).intervalIntegrable_of_Icc hab.le
  have hint1 : ∫ t in a..b, P₁ t * Ut_ε 0 t = - ∫ t in a..b, P₁' t * η t := by
    have hadd := intervalIntegral.integral_add hiP1'η hiP1Ut; linarith [hftc1, hadd]
  have hint2 : ∫ t in a..b, P₂ t * Vt_ε 0 t = - ∫ t in a..b, P₂' t * ζ t := by
    have hadd := intervalIntegral.integral_add hiP2'ζ hiP2Vt; linarith [hftc2, hadd]
  have hint_rew : (∫ t in a..b,
      let R0 := Real.sqrt (polarSpeedSq g (U 0 t) (deriv (U 0) t) (deriv (V 0) t))
      (α * U 0 t ^ (α - 1) * R0 +
          U 0 t ^ α * g (U 0 t) * g' (U 0 t) * deriv (V 0) t ^ 2 / R0) * U_ε 0 t +
        (U 0 t ^ α * deriv (U 0) t / R0) * Ut_ε 0 t +
        (U 0 t ^ α * g (U 0 t) ^ 2 * deriv (V 0) t / R0) * Vt_ε 0 t) =
      ∫ t in a..b, (Q t * η t + P₁ t * Ut_ε 0 t + P₂ t * Vt_ε 0 t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    simp only [Q, P₁, P₂, R, u₁, v₁, hU0 t ht, hUt0 t ht, hVt0 t ht, ← hη_eq t ht]
  have hiQ : IntervalIntegrable (fun t ↦ Q t * η t) volume a b :=
    (hQ_c.mul hη_c).intervalIntegrable_of_Icc hab.le
  have hint_zero : (∫ t in a..b, (Q t * η t + P₁ t * Ut_ε 0 t + P₂ t * Vt_ε 0 t)) = 0 := by
    rw [intervalIntegral.integral_add (hiQ.add hiP1Ut) hiP2Vt,
      intervalIntegral.integral_add hiQ hiP1Ut, hint1, hint2,
      show ((∫ t in a..b, Q t * η t) + -∫ t in a..b, P₁' t * η t) +
          -∫ t in a..b, P₂' t * ζ t =
        ∫ t in a..b, (Q t * η t - P₁' t * η t - P₂' t * ζ t) from
        integral_add_neg_neg hab.le (hQ_c.mul hη_c) (hP1'_c.mul hη_c) (hP2'_c.mul hζ_c),
      intervalIntegral.integral_of_le hab.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t htIoc ↦ ?_
    have ht : t ∈ Set.Icc a b := Ioc_subset_Icc_self htIoc
    have huα : u t ^ α = u t ^ (α - 1) * u t := by
      rw [Real.rpow_sub_one (hu_pos t ht).ne' α, div_mul_cancel₀ _ (hu_pos t ht).ne']
    have hRsq : R t ^ 2 = u₁ t ^ 2 + g (u t) ^ 2 * v₁ t ^ 2 := by
      simpa [R, polarSpeedSq_def] using Real.sq_sqrt (hreg t ht).le
    calc Q t * η t - P₁' t * η t - P₂' t * ζ t
        = (Q t - P₁' t) * η t + (-P₂' t) * ζ t := by ring
      _ = u t ^ (α - 1) * g (u t) / R t ^ 3 *
            polarCurvatureBracket α g g' (u t) (u₁ t) (u₂ t) (v₁ t) (v₂ t) *
            (v₁ t * η t - u₁ t * ζ t) := by
          rw [eulerLagrange_u_identity (α := α) (u2 := u₂ t) (v2 := v₂ t)
              (g1 := g' (u t)) (hR_pos t ht).ne' huα hRsq,
            eulerLagrange_v_identity (α := α) (u2 := u₂ t) (v2 := v₂ t)
              (g1 := g' (u t)) (hR_pos t ht).ne' huα hRsq]
          simp only [polarCurvatureBracket_def]; ring
      _ = 0 := by rw [hbr t ht, mul_zero, zero_mul]
  rw [hint_rew, hint_zero] at hparam
  exact hparam

end EulerLagrange

/-! ### Unit-speed first integral, radial ODE, and extremum identity -/

section UnitSpeedFirstIntegral

/-- Second-order radial ODE for a unit-speed stationary curve in warped polar coordinates. -/
theorem polar_secondDeriv_u_of_unitSpeed {α u u' u'' v' v'' g g' : ℝ} (hu : u ≠ 0) (hg : g ≠ 0)
    (hspeed : u' ^ 2 + g ^ 2 * v' ^ 2 = 1)
    (hderiv : u' * u'' + g * g' * u' * v' ^ 2 + g ^ 2 * v' * v'' = 0)
    (hbracket : polarCurvatureBracket α (fun _ ↦ g) (fun _ ↦ g') u u' u'' v' v'' = 0) :
    u'' = g ^ 2 * v' ^ 2 * (α / u + g' / g) := by
  have hpoly : (α * g ^ 2 * v' ^ 2 + u * g * g' * v' ^ 2 - u * u'') * (u' ^ 2 + g ^ 2 * v' ^ 2) =
      g * v' * polarCurvatureBracket α (fun _ ↦ g) (fun _ ↦ g') u u' u'' v' v'' -
        u * u' * (u' * u'' + g * g' * u' * v' ^ 2 + g ^ 2 * v' * v'') := by
    simp only [polarCurvatureBracket_def]; ring
  rw [hspeed, mul_one, hbracket, hderiv, mul_zero, mul_zero, sub_self] at hpoly
  field_simp; linear_combination (by linarith : u * u'' = α * g ^ 2 * v' ^ 2 + u * g * g' * v' ^ 2)

/-- Extremum identity relating `α` to `u * u'' - u * (g' / g)` at points where `u' = 0`. -/
theorem polar_alpha_eq_of_unitSpeed_deriv_eq_zero {α u u' u'' v' v'' g g' : ℝ} (hu : u ≠ 0)
    (hg : g ≠ 0) (hu' : u' = 0) (hspeed : u' ^ 2 + g ^ 2 * v' ^ 2 = 1)
    (hderiv : u' * u'' + g * g' * u' * v' ^ 2 + g ^ 2 * v' * v'' = 0)
    (hbracket : polarCurvatureBracket α (fun _ ↦ g) (fun _ ↦ g') u u' u'' v' v'' = 0) :
    α = u * u'' - u * (g' / g) := by
  have hu'' := polar_secondDeriv_u_of_unitSpeed hu hg hspeed hderiv hbracket
  rw [show g ^ 2 * v' ^ 2 = 1 by rw [hu', zero_pow (by decide), zero_add] at hspeed; exact hspeed,
    one_mul] at hu''
  have h1 := congr_arg (u * ·) hu''
  rw [mul_add, mul_div_cancel₀ _ hu] at h1; linarith

private lemma hasDerivAt_and_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨(hf.differentiableAt (by norm_num)).hasDerivAt, ((hf.derivWithin (by norm_num) :
    ContDiffAt ℝ 1 (deriv f) t).differentiableAt (by norm_num)).hasDerivAt⟩

private lemma unitSpeed_deriv_identity {g g' u v : ℝ → ℝ} {t : ℝ}
    (hg : HasDerivAt g (g' (u t)) (u t)) (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t)
    (hspeed_deriv : HasDerivAt (fun s ↦ polarSpeedSq g (u s) (deriv u s) (deriv v s)) 0 t) :
    deriv u t * deriv (deriv u) t + g (u t) * g' (u t) * deriv u t * deriv v t ^ 2 +
      g (u t) ^ 2 * deriv v t * deriv (deriv v) t = 0 := by
  obtain ⟨hut, hu1t⟩ := hasDerivAt_and_deriv_of_contDiffAt hu
  obtain ⟨-, hv1t⟩ := hasDerivAt_and_deriv_of_contDiffAt hv
  linarith [(polarSpeedSq_hasDerivAt t hg hut hu1t hv1t).unique hspeed_deriv]

private lemma hasDerivAt_polarFirstIntegral_of_unitSpeed_deriv
    (α : ℝ) {g g' u v : ℝ → ℝ} {t : ℝ} (hg : HasDerivAt g (g' (u t)) (u t))
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) (hu_pos : 0 < u t)
    (hspeed_val : polarSpeedSq g (u t) (deriv u t) (deriv v t) = 1)
    (hspeed_deriv : HasDerivAt (fun s ↦ polarSpeedSq g (u s) (deriv u s) (deriv v s)) 0 t)
    (hbracket : polarCurvatureBracket α g g' (u t) (deriv u t)
      (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) = 0) :
    HasDerivAt (fun s ↦ u s ^ α * g (u s) ^ 2 * deriv v s) 0 t := by
  obtain ⟨hut, -⟩ := hasDerivAt_and_deriv_of_contDiffAt hu
  obtain ⟨-, hv1t⟩ := hasDerivAt_and_deriv_of_contDiffAt hv
  have hgt : HasDerivAt (fun s ↦ g (u s)) (g' (u t) * deriv u t) t := hg.comp t hut
  have huα : HasDerivAt (fun s ↦ u s ^ α) (α * u t ^ (α - 1) * deriv u t) t := by
    convert hut.rpow_const (Or.inl hu_pos.ne') using 1; ring
  have hF : HasDerivAt (fun s ↦ u s ^ α * g (u s) ^ 2 * deriv v s)
      (u t ^ (α - 1) * g (u t) * (α * g (u t) * deriv u t * deriv v t +
        2 * u t * g' (u t) * deriv u t * deriv v t + u t * g (u t) * deriv (deriv v) t)) t := by
    convert hasDerivAt_mul_fun (hasDerivAt_mul_fun huα (hasDerivAt_sq hgt)) hv1t using 1
    rw [(by rw [Real.rpow_sub_one hu_pos.ne' α, div_mul_cancel₀ _ hu_pos.ne'] :
      u t ^ α = u t ^ (α - 1) * u t)]; ring
  have hderiv := unitSpeed_deriv_identity hg hu hv hspeed_deriv
  have hpoly : (α * g (u t) * deriv u t * deriv v t + 2 * u t * g' (u t) * deriv u t * deriv v t +
      u t * g (u t) * deriv (deriv v) t) * (deriv u t ^ 2 + g (u t) ^ 2 * deriv v t ^ 2) =
      deriv u t * polarCurvatureBracket α g g' (u t) (deriv u t)
        (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) + u t * g (u t) * deriv v t *
        (deriv u t * deriv (deriv u) t + g (u t) * g' (u t) * deriv u t * deriv v t ^ 2 +
          g (u t) ^ 2 * deriv v t * deriv (deriv v) t) := by
    simp only [polarCurvatureBracket_def]; ring
  rw [(by simpa [polarSpeedSq_def] using hspeed_val :
      deriv u t ^ 2 + g (u t) ^ 2 * deriv v t ^ 2 = 1),
    mul_one, hbracket, hderiv, mul_zero, mul_zero, add_zero] at hpoly
  rw [hpoly, mul_zero] at hF; exact hF

/-- Conservation of the angular first integral `u ^ α * g u ^ 2 * deriv v` along unit-speed
stationary curves: its derivative vanishes at every point `t` where unit-speed holds locally. -/
theorem hasDerivAt_polarFirstIntegral_of_unitSpeed (α : ℝ) {g g' u v : ℝ → ℝ} {t : ℝ}
    (hg : HasDerivAt g (g' (u t)) (u t)) (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t)
    (hu_pos : 0 < u t) (hspeed : ∀ᶠ s in 𝓝 t, polarSpeedSq g (u s) (deriv u s) (deriv v s) = 1)
    (hbracket : polarCurvatureBracket α g g' (u t) (deriv u t)
      (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) = 0) :
    HasDerivAt (fun s ↦ u s ^ α * g (u s) ^ 2 * deriv v s) 0 t :=
  hasDerivAt_polarFirstIntegral_of_unitSpeed_deriv α hg hu hv hu_pos
    hspeed.self_of_nhds ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hspeed) hbracket

/-- Constancy of the angular first integral `u t ^ α * g (u t) ^ 2 * deriv v t` on any convex
interval `I` along a unit-speed stationary curve. -/
theorem polarFirstIntegral_const_on (α : ℝ) {g g' u v : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hg : ∀ t ∈ I, HasDerivAt g (g' (u t)) (u t))
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ I, 0 < u t)
    (hspeed : ∀ t ∈ I, polarSpeedSq g (u t) (deriv u t) (deriv v t) = 1)
    (hbracket : ∀ t ∈ I, polarCurvatureBracket α g g' (u t) (deriv u t)
      (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    u t₁ ^ α * g (u t₁) ^ 2 * deriv v t₁ = u t₂ ^ α * g (u t₂) ^ 2 * deriv v t₂ := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · rfl
  set J : Set ℝ := Set.uIcc t₁ t₂
  have hJI : J ⊆ I := hI.ordConnected.uIcc_subset ht₁ ht₂
  have hud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (min_lt_max.mpr hne)
  have hF_deriv : ∀ t ∈ J, HasDerivAt (fun s ↦ u s ^ α * g (u s) ^ 2 * deriv v s) 0 t :=
    fun t htJ ↦ by
      have htI : t ∈ I := hJI htJ
      obtain ⟨hut, hu1t⟩ := hasDerivAt_and_deriv_of_contDiffAt (hu t htI)
      obtain ⟨-, hv1t⟩ := hasDerivAt_and_deriv_of_contDiffAt (hv t htI)
      have hS_d := polarSpeedSq_hasDerivAt t (hg t htI) hut hu1t hv1t
      have hS_zero : 2 * deriv u t * deriv (deriv u) t +
          2 * g (u t) * g' (u t) * deriv u t * deriv v t ^ 2 +
          2 * g (u t) ^ 2 * deriv v t * deriv (deriv v) t = 0 := by
        rw [← hS_d.hasDerivWithinAt.derivWithin (hud.uniqueDiffWithinAt htJ),
          ((hasDerivWithinAt_const t J (1 : ℝ)).congr (fun s hs ↦ hspeed s (hJI hs))
            (hspeed t htI)).derivWithin (hud.uniqueDiffWithinAt htJ)]
      rw [hS_zero] at hS_d
      exact hasDerivAt_polarFirstIntegral_of_unitSpeed_deriv α (hg t htI) (hu t htI) (hv t htI)
        (hu_pos t htI) (hspeed t htI) hS_d (hbracket t htI)
  refine (convex_uIcc t₁ t₂).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [HasFDerivWithinAt.fderivWithin (hF_deriv t ht).hasDerivWithinAt
        (hud.uniqueDiffWithinAt ht)]
      simp) left_mem_uIcc right_mem_uIcc

/-- Constancy of the angular first integral on an open interval `(a, b)` for `C^2` curves on
`(a, b)`. -/
theorem polarFirstIntegral_const_on_Ioo (α : ℝ) {g g' u v : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' (u t)) (u t))
    (hu : ContDiffOn ℝ 2 u (Set.Ioo a b)) (hv : ContDiffOn ℝ 2 v (Set.Ioo a b))
    (hu_pos : ∀ t ∈ Set.Ioo a b, 0 < u t)
    (hspeed : ∀ t ∈ Set.Ioo a b, polarSpeedSq g (u t) (deriv u t) (deriv v t) = 1)
    (hbracket : ∀ t ∈ Set.Ioo a b, polarCurvatureBracket α g g' (u t) (deriv u t)
      (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b) :
    u t₁ ^ α * g (u t₁) ^ 2 * deriv v t₁ = u t₂ ^ α * g (u t₂) ^ 2 * deriv v t₂ :=
  polarFirstIntegral_const_on α (convex_Ioo a b) hg
    (fun t ht ↦ (hu t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2))
    (fun t ht ↦ (hv t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2)) hu_pos hspeed hbracket ht₁ ht₂

/-- Reduction of the unit-speed stationary curve system to a first-order and second-order ODE
in `u` alone once `u ^ α * g u ^ 2 * deriv v = c`. -/
theorem polar_unitSpeed_ode_of_firstIntegral (α c : ℝ) {g g' u v : ℝ → ℝ} {t : ℝ}
    (hc : u t ^ α * g (u t) ^ 2 * deriv v t = c) (hg : HasDerivAt g (g' (u t)) (u t))
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) (hu_pos : 0 < u t) (hg_ne : g (u t) ≠ 0)
    (hspeed : ∀ᶠ s in 𝓝 t, polarSpeedSq g (u s) (deriv u s) (deriv v s) = 1)
    (hbracket : polarCurvatureBracket α g g' (u t) (deriv u t)
      (deriv (deriv u) t) (deriv v t) (deriv (deriv v) t) = 0) :
    deriv u t ^ 2 + c ^ 2 / (u t ^ (2 * α) * g (u t) ^ 2) = 1 ∧
      deriv (deriv u) t = c ^ 2 / (u t ^ (2 * α + 1) * g (u t) ^ 2) *
        (α + u t * (g' (u t) / g (u t))) := by
  have hspeed_eq : deriv u t ^ 2 + g (u t) ^ 2 * deriv v t ^ 2 = 1 := by
    simpa [polarSpeedSq_def] using hspeed.self_of_nhds
  have huα_ne : u t ^ α ≠ 0 := (Real.rpow_pos_of_pos hu_pos α).ne'
  have hgv_sq : g (u t) ^ 2 * deriv v t ^ 2 = c ^ 2 / (u t ^ (2 * α) * g (u t) ^ 2) := by
    rw [← hc, show u t ^ (2 * α) = (u t ^ α) ^ 2 by
      (rw [mul_comm, Real.rpow_mul hu_pos.le, Real.rpow_two])]; field_simp
  refine ⟨by rw [← hgv_sq]; exact hspeed_eq, ?_⟩
  rw [polar_secondDeriv_u_of_unitSpeed hu_pos.ne' hg_ne hspeed_eq (unitSpeed_deriv_identity hg hu hv
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hspeed)) (by simpa
    [polarCurvatureBracket_def] using hbracket : polarCurvatureBracket α (fun _ ↦ g (u t))
    (fun _ ↦ g' (u t)) (u t) (deriv u t) (deriv (deriv u) t) (deriv v t)
    (deriv (deriv v) t) = 0), hgv_sq, (by rw [Real.rpow_add hu_pos (2 * α) 1, Real.rpow_one] :
    u t ^ (2 * α + 1) = u t ^ (2 * α) * u t)]; field_simp

end UnitSpeedFirstIntegral

end Papers.arxiv_2510_00544
