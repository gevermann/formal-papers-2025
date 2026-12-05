module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.FisherInformation.VanTrees
public import Papers.arxiv_2509_18709.LowerBoundStrongBase

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimax Dynamic Regret Lower Bounds under Global Minimal Separation

Minimax dynamic regret lower bounds for nonstationary uncensored newsvendor over continuous-CDF
instances satisfying `α`-global minimal separation on `[0, xBar]` under switch (`S`) and TV (`V`)
budgets (`arXiv:2509.18709v1`, `\label{thm:lb-str}`, `\label{subsec:Proof of Theorem thm:lb-str}`).

Note on source proof presentation: both statements in `\label{thm:lb-str}` hold at `xBar = 1` and
`α = 1/2` (with `1 ≤ T`, and `V ≤ T` in Part (2)); here Part (1) uses shifted knots
`l_1(θ) = 3/24 + θ` on `[0, 1]` and `LowerBoundStrongBase` uses the smooth `[0, 1]` density
`1 ± 2ε sin(2πx)` (`|ε| ≤ 1/4`), keeping both parts on `[0, 1]` with density `≥ 1/2`.

## Formalization notes

* `\label{thm:lb-str}` fixes `α = 1/2` (`xBar = 1`) in `main.tex:656, 669` and requires `V ≤ T`
  in Part (2) (fails for `V > T` or `α * xBar = 1`; see `README.md#formalization-notes`).
* `\label{subsec:Proof of Theorem thm:lb-str}` (`main.tex:1426–1519`) omits `+ θ` in `l_1(θ)` and
  misplaces `+ 1` inside `cos` in Part (1), uses a `[0, 2]` step density falling below `1/2` in
  Part (2), and writes `ε` instead of `ε^2` in `main.tex:1516` and `TV = 4ε` instead of `2ε` in
  `main.tex:1519` (all repaired by the `[0, 1]` raised-cosine and smooth sinusoidal proofs in
  `LowerBoundStrongBase.lean` and this file).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 3. Raised-Cosine Family and Van Trees Reduction (`\label{thm:lb-str}`, Part 1) -/
section CosineVanTrees

/-- Canonical shift-invariant density profile `ρ_0(u)` on `ℝ` (`u = x - θ`) with knots
`1/8, 3/8, 5/8, 7/8`. -/
def lbProfile (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then 3 / 2
  else if u ≤ 3 / 8 then 1 / 2 + (Real.cos (4 * Real.pi * (u - 1 / 8)) + 1) / 2
  else if u ≤ 5 / 8 then 1 / 2
  else if u ≤ 7 / 8 then 1 / 2 + (Real.cos (4 * Real.pi * (7 / 8 - u)) + 1) / 2
  else 3 / 2

/-- Spatial derivative `ρ_0'(u)` of `lbProfile`. -/
def lbProfileDeriv (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then 0
  else if u ≤ 3 / 8 then -2 * Real.pi * Real.sin (4 * Real.pi * (u - 1 / 8))
  else if u ≤ 5 / 8 then 0
  else if u ≤ 7 / 8 then 2 * Real.pi * Real.sin (4 * Real.pi * (7 / 8 - u))
  else 0

/-- Parametric density `ρ(x | θ) = lbProfile (x - θ)` used in Part (1) of `\label{thm:lb-str}`. -/
def lbCosDensity (x θ : ℝ) : ℝ := lbProfile (x - θ)
/-- Partial derivative `∂_θ ρ(x | θ) = -lbProfileDeriv (x - θ)`. -/
def lbCosDensityDeriv (x θ : ℝ) : ℝ := -lbProfileDeriv (x - θ)

private lemma half_le_lbProfile (u : ℝ) : 1 / 2 ≤ lbProfile u := by
  unfold lbProfile
  have h1 := Real.neg_one_le_cos (4 * Real.pi * (u - 1 / 8))
  have h2 := Real.neg_one_le_cos (4 * Real.pi * (7 / 8 - u)); split_ifs <;> linarith

private lemma lbProfile_le_two (u : ℝ) : lbProfile u ≤ 2 := by
  unfold lbProfile
  have h1 := Real.cos_le_one (4 * Real.pi * (u - 1 / 8))
  have h2 := Real.cos_le_one (4 * Real.pi * (7 / 8 - u)); split_ifs <;> linarith

private lemma lbCos_nn (x θ : ℝ) : 0 ≤ lbCosDensity x θ := by
  dsimp only [lbCosDensity]; linarith [half_le_lbProfile (x - θ)]
private lemma lbCos_pos (x θ : ℝ) : 0 < lbCosDensity x θ := by
  dsimp only [lbCosDensity]; linarith [half_le_lbProfile (x - θ)]

private lemma hd_lbProfile (u : ℝ) : HasDerivAt lbProfile (lbProfileDeriv u) u := by
  have hpi1 : 4 * Real.pi * ((7 / 8 : ℝ) - 5 / 8) = Real.pi := by ring
  have hpi2 : 4 * Real.pi * ((3 / 8 : ℝ) - 1 / 8) = Real.pi := by ring
  have hd1 : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ 1 / 2 + (Real.cos (4 * Real.pi * (t - 1 / 8)) + 1) / 2)
      (-2 * Real.pi * Real.sin (4 * Real.pi * (x - 1 / 8))) x := fun x ↦ by
    have ha := ((hasDerivAt_id' x).sub_const (1 / 8 : ℝ)).const_mul (4 * Real.pi)
    exact (((ha.cos.add_const 1).div_const 2).const_add (1 / 2 : ℝ)).congr_deriv (by ring)
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ 1 / 2 + (Real.cos (4 * Real.pi * (7 / 8 - t)) + 1) / 2)
      (2 * Real.pi * Real.sin (4 * Real.pi * (7 / 8 - x))) x := fun x ↦ by
    have ha := ((hasDerivAt_id' x).const_sub (7 / 8 : ℝ)).const_mul (4 * Real.pi)
    exact (((ha.cos.add_const 1).div_const 2).const_add (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd_five (by norm_num) (by norm_num) (by norm_num) (fun x ↦ hasDerivAt_const x (3 / 2 : ℝ))
    hd1 (fun x ↦ hasDerivAt_const x (1 / 2 : ℝ)) hd2 (fun x ↦ hasDerivAt_const x (3 / 2 : ℝ))
    (by rw [sub_self, mul_zero, Real.cos_zero]; norm_num)
    (by rw [sub_self, mul_zero, Real.sin_zero]; ring)
    (by rw [hpi2, Real.cos_pi]; norm_num) (by rw [hpi2, Real.sin_pi]; ring)
    (by rw [hpi1, Real.cos_pi]; norm_num) (by rw [hpi1, Real.sin_pi]; ring)
    (by rw [sub_self, mul_zero, Real.cos_zero]; norm_num)
    (by rw [sub_self, mul_zero, Real.sin_zero]; ring) u

private lemma cont_lbProfile : Continuous lbProfile :=
  continuous_iff_continuousAt.mpr fun u ↦ (hd_lbProfile u).continuousAt

private lemma cont_lbProfileDeriv : Continuous lbProfileDeriv := by
  have hpi1 : 4 * Real.pi * ((7 / 8 : ℝ) - 5 / 8) = Real.pi := by ring
  have hpi2 : 4 * Real.pi * ((3 / 8 : ℝ) - 1 / 8) = Real.pi := by ring
  have hc_ite : ∀ (a : ℝ) (f g : ℝ → ℝ), Continuous f → Continuous g → f a = g a →
      Continuous (fun x ↦ if x ≤ a then f x else g x) := fun a f g hf hg hv ↦
    continuous_if_le continuous_id continuous_const hf.continuousOn hg.continuousOn
      fun _ hx ↦ hx ▸ hv
  have hc4 := hc_ite (7 / 8 : ℝ) (fun x ↦ 2 * Real.pi * Real.sin (4 * Real.pi * (7 / 8 - x)))
    (fun _ ↦ 0) (by fun_prop) continuous_const (by rw [sub_self, mul_zero, Real.sin_zero, mul_zero])
  have hc3 := hc_ite (5 / 8 : ℝ) (fun _ ↦ 0) _ continuous_const hc4 (by
    rw [ite_eq_left (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8), hpi1, Real.sin_pi, mul_zero])
  have hc2 := hc_ite (3 / 8 : ℝ) (fun x ↦ -2 * Real.pi * Real.sin (4 * Real.pi * (x - 1 / 8)))
    _ (by fun_prop) hc3
    (by rw [ite_eq_left (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8), hpi2, Real.sin_pi, mul_zero])
  exact hc_ite (1 / 8 : ℝ) (fun _ ↦ 0) _ continuous_const hc2 (by
    rw [ite_eq_left (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)]
    change (0 : ℝ) = -2 * Real.pi * Real.sin (4 * Real.pi * (1 / 8 - 1 / 8))
    rw [sub_self, mul_zero, Real.sin_zero, mul_zero])

private lemma abs_lbProfileDeriv_le (u : ℝ) : |lbProfileDeriv u| ≤ 2 * Real.pi := by
  unfold lbProfileDeriv; split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  · rw [abs_zero]; positivity

private def lbProfileAnti (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then (3 / 2) * u
  else if u ≤ 3 / 8 then u + Real.sin (4 * Real.pi * (u - 1 / 8)) / (8 * Real.pi) + 1 / 16
  else if u ≤ 5 / 8 then (1 / 2) * u + 1 / 4
  else if u ≤ 7 / 8 then u - Real.sin (4 * Real.pi * (7 / 8 - u)) / (8 * Real.pi) - 1 / 16
  else (3 / 2) * u - 1 / 2

private lemma hd_lbProfileAnti (u : ℝ) : HasDerivAt lbProfileAnti (lbProfile u) u := by
  have hpi1 : 4 * Real.pi * ((7 / 8 : ℝ) - 5 / 8) = Real.pi := by ring
  have hpi2 : 4 * Real.pi * ((3 / 8 : ℝ) - 1 / 8) = Real.pi := by ring
  have hdiv : (4 * Real.pi) / (8 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
  have hd1 : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ t + Real.sin (4 * Real.pi * (t - 1 / 8)) / (8 * Real.pi) + 1 / 16)
      (1 / 2 + (Real.cos (4 * Real.pi * (x - 1 / 8)) + 1) / 2) x := fun x ↦ by
    have ha := ((hasDerivAt_id' x).sub_const (1 / 8 : ℝ)).const_mul (4 * Real.pi)
    exact (((hasDerivAt_id' x).add (ha.sin.div_const (8 * Real.pi))).add_const
      (1 / 16 : ℝ)).congr_deriv (by rw [mul_one, mul_div_assoc, hdiv]; ring)
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ t - Real.sin (4 * Real.pi * (7 / 8 - t)) / (8 * Real.pi) - 1 / 16)
      (1 / 2 + (Real.cos (4 * Real.pi * (7 / 8 - x)) + 1) / 2) x := fun x ↦ by
    have ha := ((hasDerivAt_id' x).const_sub (7 / 8 : ℝ)).const_mul (4 * Real.pi)
    refine (((hasDerivAt_id' x).sub (ha.sin.div_const (8 * Real.pi))).sub_const
      (1 / 16 : ℝ)).congr_deriv ?_
    rw [show Real.cos (4 * Real.pi * (7 / 8 - x)) * (4 * Real.pi * -1) / (8 * Real.pi) =
      -(Real.cos (4 * Real.pi * (7 / 8 - x)) * ((4 * Real.pi) / (8 * Real.pi))) by ring, hdiv]; ring
  have hdLin : ∀ c x : ℝ, HasDerivAt (fun t : ℝ ↦ c * t) c x := fun c x ↦ by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  exact hd_five (by norm_num) (by norm_num) (by norm_num) (hdLin (3 / 2)) hd1
    (fun x ↦ (hdLin (1 / 2) x).add_const (1 / 4 : ℝ)) hd2
    (fun x ↦ (hdLin (3 / 2) x).sub_const (1 / 2 : ℝ))
    (by rw [sub_self, mul_zero, Real.sin_zero]; norm_num)
    (by rw [sub_self, mul_zero, Real.cos_zero]; norm_num)
    (by rw [hpi2, Real.sin_pi]; norm_num) (by rw [hpi2, Real.cos_pi]; norm_num)
    (by rw [hpi1, Real.sin_pi]; norm_num) (by rw [hpi1, Real.cos_pi]; norm_num)
    (by rw [sub_self, mul_zero, Real.sin_zero]; norm_num)
    (by rw [sub_self, mul_zero, Real.cos_zero]; norm_num) u

private lemma ii_lbCos (θ a b : ℝ) :
    ∫ x in a..b, lbCosDensity x θ = lbProfileAnti (b - θ) - lbProfileAnti (a - θ) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ lbProfileAnti (x - θ))
    (fun x _ ↦ by
      have hc := (hd_lbProfileAnti (x - θ)).comp x ((hasDerivAt_id' x).sub_const θ)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp [lbCosDensity]; ring))
    ((cont_lbProfile.comp (continuous_id.sub continuous_const)).intervalIntegrable a b)

private lemma int_lbCos_one {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40)) :
    ∫ x in (0 : ℝ)..1, lbCosDensity x θ = 1 := by
  obtain ⟨_, _⟩ := hθ; rw [ii_lbCos, zero_sub]
  have h1 : lbProfileAnti (1 - θ) = (3 / 2) * (1 - θ) - 1 / 2 := by
    unfold lbProfileAnti; rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have h0 : lbProfileAnti (-θ) = (3 / 2) * (-θ) := by rw [lbProfileAnti, ite_eq_left (by linarith)]
  rw [h1, h0]; ring

private lemma int_lbCosDeriv_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40)) :
    ∫ x in (0 : ℝ)..1, lbCosDensityDeriv x θ = 0 := by
  obtain ⟨_, _⟩ := hθ
  have hright : lbProfile (1 - θ) = 3 / 2 := by
    unfold lbProfile; rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hleft : lbProfile (-θ) = 3 / 2 := by rw [lbProfile, ite_eq_left (by linarith)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -lbProfile (t - θ))
      (lbCosDensityDeriv x θ) x := fun x _ ↦
    (((hd_lbProfile (x - θ)).comp x ((hasDerivAt_id' x).sub_const θ)).const_mul (-1 : ℝ)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv
      (by rw [lbCosDensityDeriv]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cont_lbProfileDeriv.comp (continuous_id.sub continuous_const)).neg.intervalIntegrable 0 1),
    zero_sub, hright, hleft]; ring

/-- Probability measure `P_θ` on `[0, 1]` with density `lbCosDensity · θ`. -/
def lbCosMeasure (θ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (lbCosDensity x θ)

private lemma lbCosMeasure_props {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40)) :
    IsProbabilityMeasure (lbCosMeasure θ) ∧ lbCosMeasure θ (Set.Icc 0 1)ᶜ = 0 ∧
      Continuous (cdf (lbCosMeasure θ)) ∧ IsGlobalMinSep (1 / 2) 1 (lbCosMeasure θ) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        cdf (lbCosMeasure θ) y = lbProfileAnti (y - θ) - lbProfileAnti (-θ) := by
  have hf_eq : (fun x ↦ lbCosDensity x θ) = lbProfile ∘ (id - fun _ ↦ θ) := rfl
  obtain ⟨hp, hs, hc, hsep, hcdf⟩ := densityMeasure_props
    (cont_lbProfile.comp (continuous_id.sub continuous_const))
    (fun x _ ↦ half_le_lbProfile (x - θ)) (int_lbCos_one hθ)
  exact ⟨hp, hs, hc, hsep, fun y hy ↦ (hcdf y hy).trans (by rw [← hf_eq, ii_lbCos, zero_sub])⟩

private lemma lbCosMeasure_quad {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40)) (x : ℝ) :
    optNewsvendorCost 1 1 1 (lbCosMeasure θ) =
        newsvendorCost 1 1 (lbCosMeasure θ) (1 / 2 - 2 * θ) ∧
      (1 / 2 : ℝ) * (clampOrder 1 x - (1 / 2 - 2 * θ)) ^ 2 ≤
        newsvendorCost 1 1 (lbCosMeasure θ) (clampOrder 1 x) -
          optNewsvendorCost 1 1 1 (lbCosMeasure θ) := by
  have hθ1 := hθ.1; have hθ2 := hθ.2
  obtain ⟨hp, hsupp, hcc, hsep, hcdf⟩ := lbCosMeasure_props hθ
  let xStar : ℝ := 1 / 2 - 2 * θ
  have hxStar : xStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [xStar]; linarith, by dsimp [xStar]; linarith⟩
  have hg_star : newsvendorGrad 1 1 (lbCosMeasure θ) xStar = 0 := by
    rw [newsvendorGrad_def, hcdf xStar hxStar]
    have h1 : lbProfileAnti (xStar - θ) = (1 / 2) * (1 / 2 - 3 * θ) + 1 / 4 := by
      unfold lbProfileAnti; rw [ite_eq_right (by dsimp [xStar]; linarith),
        ite_eq_right (by dsimp [xStar]; linarith), ite_eq_left (by dsimp [xStar]; linarith)]
      dsimp [xStar]; ring
    have h0 : lbProfileAnti (-θ) = (3 / 2) * (-θ) := by rw [lbProfileAnti, ite_eq_left (by
      linarith)]
    rw [h1, h0]; ring
  have hopt : optNewsvendorCost 1 1 1 (lbCosMeasure θ) =
      newsvendorCost 1 1 (lbCosMeasure θ) xStar :=
    le_antisymm (optNewsvendorCost_le zero_le_one zero_le_one _ hxStar)
      (le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨_, hz, hz_eq⟩ ↦ hz_eq ▸
        (hsep.isMinOn_iff_newsvendorGrad_eq_zero zero_le_one zero_le_one (by norm_num)
          hxStar).mpr hg_star hz)
  refine ⟨hopt, ?_⟩; rw [hopt]
  refine strong_convex_quad_unit hsupp hcc (fun {a b} ha hb hab ↦ ?_) hxStar hg_star
    (clampOrder_mem_Icc zero_le_one x)
  rw [hcdf _ hb, hcdf _ ha, sub_sub_sub_cancel_right, ← ii_lbCos]
  exact (by simp [smul_eq_mul, mul_comm] : (1 / 2 : ℝ) * (b - a) = ∫ _t in a..b, (1 / 2 : ℝ))
    |>.trans_le (intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((cont_lbProfile.comp (continuous_id.sub continuous_const)).intervalIntegrable a b)
      fun t _ ↦ half_le_lbProfile (t - θ))

private lemma lbCos_fisher_le (x θ : ℝ) :
    (lbCosDensityDeriv x θ) ^ 2 / lbCosDensity x θ ≤ 8 * Real.pi ^ 2 := by
  have hnum : (lbCosDensityDeriv x θ) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    rw [lbCosDensityDeriv, neg_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_lbProfileDeriv_le (x - θ)) 2
  have hden := half_le_lbProfile (x - θ)
  calc (lbCosDensityDeriv x θ) ^ 2 / lbCosDensity x θ
    _ ≤ (2 * Real.pi) ^ 2 / (1 / 2 : ℝ) := by gcongr; exact hden
    _ = 8 * Real.pi ^ 2 := by ring

private lemma cosineSqPrior_le40 (φ : ℝ) : cosineSqPrior (1 / 40) φ ≤ 40 := by
  rw [cosineSqPrior_def]; nlinarith [sq_nonneg (Real.cos (Real.pi * φ / (2 * (1 / 40)))),
    Real.cos_le_one (Real.pi * φ / (2 * (1 / 40))),
    Real.neg_one_le_cos (Real.pi * φ / (2 * (1 / 40)))]

private lemma bfi_lbCos_le :
    bayesFisherInfo (volume.restrict (Set.Icc (0 : ℝ) 1)) lbCosDensity lbCosDensityDeriv
      (cosineSqPrior (1 / 40)) (-1 / 40) (1 / 40) ≤ 8 * Real.pi ^ 2 := by
  have _ := prob_unitIcc; have hr : (0 : ℝ) < 1 / 40 := by norm_num
  have hl_c : Continuous (cosineSqPrior (1 / 40)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_cosineSqPrior hr θ).continuousAt
  have hj : Continuous (Function.uncurry fun θ x ↦
      (lbCosDensityDeriv x θ) ^ 2 / lbCosDensity x θ) :=
    (((cont_lbProfileDeriv.comp (continuous_snd.sub continuous_fst) |>.neg).pow 2).div
      (cont_lbProfile.comp (continuous_snd.sub continuous_fst)) fun p ↦ (lbCos_pos p.2 p.1).ne')
  have hsl : ∀ θ : ℝ, ∫ x, (lbCosDensityDeriv x θ) ^ 2 / lbCosDensity x θ
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ 8 * Real.pi ^ 2 := fun θ ↦
    (integral_mono ((hj.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
      (integrable_const _) fun x ↦ lbCos_fisher_le x θ).trans_eq (by simp)
  have hf_int : IntervalIntegrable (fun θ ↦ cosineSqPrior (1 / 40) θ *
      ∫ x, (lbCosDensityDeriv x θ) ^ 2 / lbCosDensity x θ
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) volume (-1 / 40) (1 / 40) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr <|
      (Integrable.of_bound hj.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (8 * Real.pi ^ 2) (ae_of_all _ fun θ ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (lbCos_nn x θ))]
          exact hsl θ)).bdd_mul hl_c.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
            rw [Real.norm_of_nonneg (cosineSqPrior_nonneg hr θ)]; exact cosineSqPrior_le40 θ)
  rw [bayesFisherInfo_def]
  exact (intervalIntegral.integral_mono_on (by norm_num) hf_int
    ((hl_c.mul continuous_const).intervalIntegrable _ _) fun θ _ ↦
    mul_le_mul_of_nonneg_left (hsl θ) (cosineSqPrior_nonneg hr θ)).trans_eq <| by
      change ∫ u in (-1 / 40 : ℝ)..(1 / 40), cosineSqPrior (1 / 40) u * (8 * Real.pi ^ 2) = _
      rw [intervalIntegral.integral_mul_const,
        show (-1 / 40 : ℝ) = -(1 / 40) by norm_num, integral_cosineSqPrior_eq_one hr, one_mul]

/-- Raised-cosine-squared prior probability measure supported on `[-1/40, 1/40]`. -/
def lbCosPriorMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 / 40 : ℝ) (1 / 40))).withDensity fun θ ↦
    ENNReal.ofReal (cosineSqPrior (1 / 40) θ)

private lemma prob_lbCosPrior : IsProbabilityMeasure lbCosPriorMeasure := by
  have hr : (0 : ℝ) < 1 / 40 := by norm_num
  have hl_c : Continuous (cosineSqPrior (1 / 40)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_cosineSqPrior hr θ).continuousAt
  exact ⟨by rw [lbCosPriorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hl_c.integrableOn_Icc
      (ae_of_all _ fun θ ↦ cosineSqPrior_nonneg hr θ), ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by norm_num), show (-1 / 40 : ℝ) = -(1 / 40) by norm_num,
    integral_cosineSqPrior_eq_one hr, ENNReal.ofReal_one]⟩

private lemma int_lbCosPrior (g : ℝ → ℝ) :
    ∫ θ, g θ ∂lbCosPriorMeasure =
      ∫ θ in (-1 / 40 : ℝ)..(1 / 40), cosineSqPrior (1 / 40) θ * g θ := by
  have hr : (0 : ℝ) < 1 / 40 := by norm_num
  have hl_c : Continuous (cosineSqPrior (1 / 40)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_cosineSqPrior hr θ).continuousAt
  rw [lbCosPriorMeasure, integral_withDensity_eq_integral_toReal_smul
      hl_c.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num), restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  change (ENNReal.ofReal (cosineSqPrior (1 / 40) θ)).toReal * g θ = _
  rw [ENNReal.toReal_ofReal (cosineSqPrior_nonneg hr θ)]

/-- Clamping `θ : ℝ` to `[-1/40, 1/40]`. -/
def clampTheta (θ : ℝ) : ℝ := max (-1 / 40) (min (1 / 40) θ)
private lemma clampTheta_mem (θ : ℝ) : clampTheta θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma clampTheta_self {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40)) :
    clampTheta θ = θ := by rw [clampTheta, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Batch parameter selector assigning `clampTheta (θ k)` to batch `k = t / Δ`. -/
def cosBatchParam (Δ S : ℕ) (θ : Fin S → ℝ) (t : ℕ) : ℝ :=
  if h : t / Δ < S then clampTheta (θ ⟨t / Δ, h⟩) else 0

private lemma cosBatchParam_mem (Δ S : ℕ) (θ : Fin S → ℝ) (t : ℕ) :
    cosBatchParam Δ S θ t ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40) := by
  dsimp only [cosBatchParam]; split_ifs; exacts [clampTheta_mem _, ⟨by norm_num, by norm_num⟩]

/-- Multi-batch demand distribution sequence over `S` batches of length `Δ` drawn from the
raised-cosine family `lbCosMeasure`. -/
def minSepCosBatchDist (Δ S : ℕ) (θ : Fin S → ℝ) (t : ℕ) : Measure ℝ :=
  lbCosMeasure (cosBatchParam Δ S θ t)

private lemma minSepCosBatchDist_mem_S {T S Δ : ℕ} (hΔ : 1 ≤ Δ) (θ : Fin S → ℝ) :
    IsMinSepInstanceS T 1 (1 / 2) S (minSepCosBatchDist Δ S θ) := by
  classical
  refine ⟨⟨fun t _ ↦ ⟨(lbCosMeasure_props (cosBatchParam_mem Δ S θ t)).1,
      (lbCosMeasure_props (cosBatchParam_mem Δ S θ t)).2.1,
      (lbCosMeasure_props (cosBatchParam_mem Δ S θ t)).2.2.1⟩, ?_⟩,
    fun t _ ↦ (lbCosMeasure_props (cosBatchParam_mem Δ S θ t)).2.2.2.1⟩
  rw [switchCount_def]
  calc ∑ t ∈ Finset.Ioc 0 (T - 1),
        @ite _ (minSepCosBatchDist Δ S θ t = minSepCosBatchDist Δ S θ (t - 1))
          (Classical.propDecidable _) 0 1
    _ ≤ ∑ _t ∈ (Finset.Ioc 0 (T - 1)).filter
          (fun t ↦ min (t / Δ) S ≠ min ((t - 1) / Δ) S), 1 := by
        rw [Finset.sum_filter]; refine Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hm : min (t / Δ) S = min ((t - 1) / Δ) S
        · have hp : cosBatchParam Δ S θ t = cosBatchParam Δ S θ (t - 1) := by
            rcases lt_or_ge (t / Δ) S with h1 | h1 <;> rcases lt_or_ge ((t - 1) / Δ) S with h2 | h2
            · have hd : t / Δ = (t - 1) / Δ := by
                rw [min_eq_left h1.le, min_eq_left h2.le] at hm; exact hm
              simp only [cosBatchParam, hd]
            · rw [min_eq_left h1.le, min_eq_right h2] at hm; omega
            · rw [min_eq_right h1, min_eq_left h2.le] at hm; omega
            · simp [cosBatchParam, not_lt.mpr h1, not_lt.mpr h2]
          simp [minSepCosBatchDist, hp, hm]
        · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    _ = ((Finset.Ioc 0 (T - 1)).filter
          (fun t ↦ min (t / Δ) S ≠ min ((t - 1) / Δ) S)).card := by simp
    _ ≤ S := filter_min_div_ne_card_le hΔ

private def clampedCosRegret (φ u : ℝ) : ℝ :=
  newsvendorCost 1 1 (lbCosMeasure (clampTheta φ)) (clampOrder 1 u) -
    newsvendorCost 1 1 (lbCosMeasure (clampTheta φ)) (1 / 2 - 2 * clampTheta φ)

private lemma meas_clampedCosRegret : Measurable (Function.uncurry clampedCosRegret) := by
  have _ := prob_unitIcc
  have hc1 : Continuous clampTheta := continuous_const.max (continuous_const.min continuous_id)
  have hm_loss : ∀ {f : ℝ × ℝ → ℝ}, Measurable f →
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ newsvendorLoss 1 1 (f q.1) q.2) := fun hf ↦ by
    simp_rw [newsvendorLoss_def, one_mul]
    exact (((hf.comp measurable_fst).sub measurable_snd).max measurable_const).add
      ((measurable_snd.sub (hf.comp measurable_fst)).max measurable_const)
  have hm_f : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      (newsvendorLoss 1 1 (clampOrder 1 q.1.2) q.2 -
        newsvendorLoss 1 1 (1 / 2 - 2 * clampTheta q.1.1) q.2) *
        lbCosDensity q.2 (clampTheta q.1.1)) :=
    ((hm_loss ((measurable_clampOrder 1).comp measurable_snd)).sub
      (hm_loss (measurable_const.sub (measurable_const.mul
        (hc1.measurable.comp measurable_fst))))).mul
      (cont_lbProfile.measurable.comp
        (measurable_snd.sub (hc1.measurable.comp (measurable_fst.comp measurable_fst))))
  have heq : Function.uncurry clampedCosRegret =
      fun p : ℝ × ℝ ↦ ∫ d, (newsvendorLoss 1 1 (clampOrder 1 p.2) d -
        newsvendorLoss 1 1 (1 / 2 - 2 * clampTheta p.1) d) *
        lbCosDensity d (clampTheta p.1) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    ext ⟨φ, u⟩; have hφ := clampTheta_mem φ
    have hm_d : Measurable (fun d ↦ lbCosDensity d (clampTheta φ)) :=
      (cont_lbProfile.comp (continuous_id.sub continuous_const)).measurable
    have hint : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → Integrable (fun d ↦
        newsvendorLoss 1 1 x d * lbCosDensity d (clampTheta φ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun {x} hx ↦ by
      have hm1 : Measurable (fun d : ℝ ↦ newsvendorLoss 1 1 x d) := by
        simp_rw [newsvendorLoss_def, one_mul]
        exact ((measurable_const.sub measurable_id).max measurable_const).add
          ((measurable_id.sub measurable_const).max measurable_const)
      exact Integrable.of_bound (hm1.mul hm_d).aestronglyMeasurable 4
        ((ae_restrict_mem measurableSet_Icc).mono fun d hd ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (newsvendorLoss_nonneg zero_le_one zero_le_one x d)
            (lbCos_nn d (clampTheta φ)))]
          have h1 : newsvendorLoss 1 1 x d ≤ 2 :=
            (newsvendorLoss_le_of_mem_Icc zero_le_one zero_le_one hx hd).trans_eq (by norm_num)
          have h2 := lbProfile_le_two (d - clampTheta φ)
          change newsvendorLoss 1 1 x d * lbProfile (d - clampTheta φ) ≤ 4
          nlinarith [newsvendorLoss_nonneg zero_le_one zero_le_one x d, lbCos_nn d (clampTheta φ)])
    have hwd : ∀ x : ℝ, ∫ d, newsvendorLoss 1 1 x d ∂lbCosMeasure (clampTheta φ) =
        ∫ d, lbCosDensity d (clampTheta φ) * newsvendorLoss 1 1 x d
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := fun x ↦ by
      rw [lbCosMeasure, integral_withDensity_eq_integral_toReal_smul hm_d.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun d ↦ ?_); dsimp only
      rw [ENNReal.toReal_ofReal (lbCos_nn d _), smul_eq_mul]
    dsimp [clampedCosRegret]; rw [newsvendorCost_def, newsvendorCost_def, hwd, hwd]
    simp_rw [mul_comm (lbCosDensity _ _)]
    rw [← integral_sub (hint (clampOrder_mem_Icc zero_le_one u))
      (hint ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)]
    exact integral_congr_ae (ae_of_all _ fun d ↦ by ring)
  rw [heq]; exact hm_f.stronglyMeasurable.integral_prod_right'.measurable

private lemma clampedCosRegret_eq (φ u : ℝ) :
    clampedCosRegret φ u = newsvendorCost 1 1 (lbCosMeasure (clampTheta φ)) (clampOrder 1 u) -
        optNewsvendorCost 1 1 1 (lbCosMeasure (clampTheta φ)) := by
  rw [clampedCosRegret, (lbCosMeasure_quad (clampTheta_mem φ) u).1]

private lemma clampedCosRegret_nn (φ u : ℝ) : 0 ≤ clampedCosRegret φ u := by
  rw [clampedCosRegret_eq]; exact sub_nonneg.mpr
    (optNewsvendorCost_le zero_le_one zero_le_one _ (clampOrder_mem_Icc zero_le_one u))

private lemma clampedCosRegret_le2 (φ u : ℝ) : clampedCosRegret φ u ≤ 2 := by
  have _ := (lbCosMeasure_props (clampTheta_mem φ)).1; rw [clampedCosRegret_eq]
  have h1 :=
    cost_le_two (lbCosMeasure_props (clampTheta_mem φ)).2.1 (clampOrder_mem_Icc zero_le_one u)
  have h2 :=
    optNewsvendorCost_nonneg zero_le_one zero_le_one zero_le_one (lbCosMeasure (clampTheta φ))
  linarith

private lemma cont_prod_lbCos (m : ℕ) : Continuous (Function.uncurry (prodDensity lbCosDensity m))
  := by
  rw [show Function.uncurry (prodDensity lbCosDensity m) =
      fun p : (Fin m → ℝ) × ℝ ↦ ∏ i : Fin m, lbCosDensity (p.1 i) p.2 from
    funext fun p ↦ prodDensity_def lbCosDensity m p.1 p.2]
  have hf : ∀ i : Fin m, Continuous (fun p : (Fin m → ℝ) × ℝ ↦ lbCosDensity (p.1 i) p.2) :=
    fun i ↦ cont_lbProfile.comp (((continuous_apply i).comp continuous_fst).sub continuous_snd)
  fun_prop

private lemma prod_lbCos_nn (m : ℕ) (x : Fin m → ℝ) (φ : ℝ) :
    0 ≤ prodDensity lbCosDensity m x φ := by
  rw [prodDensity_def]; exact Finset.prod_nonneg fun i _ ↦ lbCos_nn (x i) φ

private lemma prod_lbCos_le (m : ℕ) (x : Fin m → ℝ) (φ : ℝ) :
    prodDensity lbCosDensity m x φ ≤ (2 : ℝ) ^ m := by
  rw [prodDensity_def]; exact (Finset.prod_le_prod₀ (fun i _ ↦ lbCos_nn (x i) φ)
    (fun i _ ↦ lbProfile_le_two (x i - φ))).trans_eq (by simp)

private lemma int_pi_lbCos {m : ℕ} (g : (Fin m → ℝ) → ℝ) (φ : ℝ) :
    ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ lbCosMeasure (clampTheta φ)) =
      ∫ x : Fin m → ℝ, g x * prodDensity lbCosDensity m x (clampTheta φ)
        ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have _ := prob_unitIcc
  have hc : Continuous (fun x ↦ lbCosDensity x (clampTheta φ)) :=
    cont_lbProfile.comp (continuous_id.sub continuous_const)
  have hd := pi_withDensity_ofReal (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun (_ : Fin m) z ↦ lbCosDensity z (clampTheta φ)) (fun _ ↦ hc.measurable)
    (fun _ z ↦ lbCos_nn z _) (fun _ z ↦ lbProfile_le_two _)
  have hmp : Measurable (fun x : Fin m → ℝ ↦
      ENNReal.ofReal (∏ i : Fin m, lbCosDensity (x i) (clampTheta φ))) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      hc.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  change ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦
    (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun z ↦
      ENNReal.ofReal (lbCosDensity z (clampTheta φ))) = _
  rw [hd, integral_withDensity_eq_integral_toReal_smul hmp (ae_of_all _ fun _ ↦
    ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ lbCos_nn _ _), smul_eq_mul, mul_comm,
    prodDensity_def]

private lemma integrable_cosBatchPeriod {T S Δ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (decide : (t : Fin T) → Ω → (Fin t.val → ℝ) → ℝ)
    (hdec : ∀ t, Measurable (Function.uncurry (decide t))) (t : Fin T)
    (μS : Measure (Fin S → ℝ)) [IsFiniteMeasure μS] (μΩ : Measure Ω) [IsFiniteMeasure μΩ] :
    Integrable (fun p : (Fin S → ℝ) × Ω ↦
      ∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ S p.1 t.val)
        (clampOrder 1 (decide t p.2 (historyPrefix t ω))) -
        optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ S p.1 t.val))
        ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ S p.1 i.val)) (μS.prod μΩ) := by
  have _ := prob_unitIcc
  have hcm : Measurable clampTheta :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hpm : ∀ i : ℕ, Measurable (fun θ : Fin S → ℝ ↦ cosBatchParam Δ S θ i) := fun i ↦ by
    dsimp only [cosBatchParam]; split_ifs; exacts [hcm.comp (measurable_pi_apply _),
      measurable_const]
  have heq : (fun p : (Fin S → ℝ) × Ω ↦
      ∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ S p.1 t.val)
        (clampOrder 1 (decide t p.2 (historyPrefix t ω))) -
        optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ S p.1 t.val))
        ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ S p.1 i.val)) =
      fun p ↦ ∫ ω, clampedCosRegret (cosBatchParam Δ S p.1 t.val)
        (decide t p.2 (historyPrefix t ω)) *
        (∏ i : Fin T, lbCosDensity (ω i) (cosBatchParam Δ S p.1 i.val))
          ∂(Measure.pi fun _ : Fin T ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := funext fun p ↦ by
    have hd := pi_withDensity_ofReal (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun (i : Fin T) z ↦ lbCosDensity z (cosBatchParam Δ S p.1 i.val))
      (fun _ ↦ (cont_lbProfile.comp (continuous_id.sub continuous_const)).measurable)
      (fun _ z ↦ lbCos_nn z _) (fun _ z ↦ lbProfile_le_two _)
    have hmp : Measurable (fun ω : Fin T → ℝ ↦
        ENNReal.ofReal (∏ i : Fin T, lbCosDensity (ω i) (cosBatchParam Δ S p.1 i.val))) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (cont_lbProfile.comp (continuous_id.sub continuous_const)).measurable.comp
          (measurable_pi_apply i)).ennreal_ofReal
    have hc := clampTheta_self (cosBatchParam_mem Δ S p.1 t.val)
    change ∫ ω, _ ∂(Measure.pi fun i : Fin T ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (lbCosDensity x (cosBatchParam Δ S p.1 i.val))) = _
    rw [hd, integral_withDensity_eq_integral_toReal_smul hmp (ae_of_all _ fun _ ↦
      ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
    rw [minSepCosBatchDist, ← hc, ← clampedCosRegret_eq, hc,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ lbCos_nn _ _), smul_eq_mul, mul_comm]
  rw [heq]
  have hmq : Measurable (fun q : ((Fin S → ℝ) × Ω) × (Fin T → ℝ) ↦
      clampedCosRegret (cosBatchParam Δ S q.1.1 t.val) (decide t q.1.2 (historyPrefix t q.2)) *
        (∏ i : Fin T, lbCosDensity (q.2 i) (cosBatchParam Δ S q.1.1 i.val))) :=
    (meas_clampedCosRegret.comp (((hpm t.val).comp (measurable_fst.comp measurable_fst)).prodMk
      ((hdec t).comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_historyPrefix t).comp measurable_snd))))).mul
      (Finset.measurable_prod _ fun i _ ↦ cont_lbProfile.measurable.comp
        (((measurable_pi_apply i).comp measurable_snd).sub
          ((hpm i.val).comp (measurable_fst.comp measurable_fst))))
  exact (Integrable.of_bound hmq.aestronglyMeasurable (2 * (2 : ℝ) ^ T) (ae_of_all _ fun q ↦ by
    have hnn := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦
      lbCos_nn (q.2 i) (cosBatchParam Δ S q.1.1 i.val)
    have hle : ∏ i : Fin T, lbCosDensity (q.2 i) (cosBatchParam Δ S q.1.1 i.val) ≤ (2 : ℝ) ^ T :=
      (Finset.prod_le_prod₀ (fun i _ ↦ lbCos_nn _ _) (fun i _ ↦ lbProfile_le_two _)).trans_eq (by
        simp)
    rw [Real.norm_of_nonneg (mul_nonneg (clampedCosRegret_nn _ _) hnn)]
    exact mul_le_mul (clampedCosRegret_le2 _ _) hle hnn (by norm_num))).integral_prod_left

private lemma vanTrees_lbCos_1d (m : ℕ) {T_est : (Fin m → ℝ) → ℝ} (hTm : Measurable T_est) :
    1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 200)) ≤
      ∫ φ, ∫ x : Fin m → ℝ, clampedCosRegret φ (T_est x)
        ∂(Measure.pi fun _ : Fin m ↦ lbCosMeasure (clampTheta φ)) ∂lbCosPriorMeasure := by
  have _ := prob_lbCosPrior; have _ := prob_unitIcc
  have hr : (0 : ℝ) < 1 / 40 := by norm_num
  have h40 : (-1 / 40 : ℝ) = -(1 / 40) := by norm_num
  have hcd : ∀ φ, Continuous (fun x ↦ lbCosDensity x φ) := fun _ ↦
    cont_lbProfile.comp (continuous_id.sub continuous_const)
  have hcd' : ∀ φ, Continuous (fun x ↦ lbCosDensityDeriv x φ) := fun _ ↦
    (cont_lbProfileDeriv.comp (continuous_id.sub continuous_const)).neg
  have hlc : Continuous (cosineSqPrior (1 / 40)) :=
    continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_cosineSqPrior hr φ).continuousAt
  let X0 : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  let Tcl : (Fin m → ℝ) → ℝ := fun x ↦ clampOrder 1 (T_est x)
  have hTcl : Measurable Tcl := (measurable_clampOrder 1).comp hTm
  have hin : ∀ φ : ℝ, (∫ x : Fin m → ℝ, clampedCosRegret φ (T_est x)
        ∂(Measure.pi fun _ : Fin m ↦ lbCosMeasure (clampTheta φ))) =
      ∫ x : Fin m → ℝ, clampedCosRegret φ (T_est x) *
        prodDensity lbCosDensity m x (clampTheta φ) ∂X0 := fun φ ↦ int_pi_lbCos _ φ
  have hfc := cont_prod_lbCos m
  have hf'c :
      Continuous (Function.uncurry (prodDensityDeriv lbCosDensity lbCosDensityDeriv m)) := by
    rw [show Function.uncurry (prodDensityDeriv lbCosDensity lbCosDensityDeriv m) =
        fun p : (Fin m → ℝ) × ℝ ↦ ∑ i : Fin m, lbCosDensityDeriv (p.1 i) p.2 *
          ∏ j ∈ Finset.univ.erase i, lbCosDensity (p.1 j) p.2 from
      funext fun p ↦ prodDensityDeriv_def lbCosDensity lbCosDensityDeriv m p.1 p.2]
    have hf1 : ∀ i : Fin m, Continuous (fun p : (Fin m → ℝ) × ℝ ↦ lbCosDensity (p.1 i) p.2) :=
      fun i ↦ cont_lbProfile.comp (((continuous_apply i).comp continuous_fst).sub continuous_snd)
    have hd1 : ∀ i : Fin m,
        Continuous (fun p : (Fin m → ℝ) × ℝ ↦ lbCosDensityDeriv (p.1 i) p.2) := fun i ↦
      (cont_lbProfileDeriv.comp (((continuous_apply i).comp continuous_fst).sub continuous_snd)).neg
    fun_prop
  have hsq4 : ∀ (x : Fin m → ℝ) (φ : ℝ), φ ∈ Set.Icc (-1 / 40 : ℝ) (1 / 40) →
      (Tcl x - (1 / 2 - 2 * φ)) ^ 2 ≤ 4 := fun x φ hφ ↦ by
    have hm := clampOrder_mem_Icc zero_le_one (T_est x)
    have ha : |Tcl x - (1 / 2 - 2 * φ)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hm.1, hφ.1], by linarith [hm.2, hφ.2]⟩
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq (by norm_num)
  have hmse : Integrable (fun p : (Fin m → ℝ) × ℝ ↦ (Tcl p.1 - (1 / 2 - 2 * p.2)) ^ 2 *
      (prodDensity lbCosDensity m p.1 p.2 * cosineSqPrior (1 / 40) p.2))
      (X0.prod (volume.restrict (Set.Icc (-1 / 40 : ℝ) (1 / 40)))) := by
    refine Integrable.of_bound ((((hTcl.comp measurable_fst).sub
        (measurable_const.sub (measurable_const.mul measurable_snd))).pow_const 2).mul
        (hfc.measurable.mul (hlc.measurable.comp measurable_snd))).aestronglyMeasurable
      (4 * ((2 : ℝ) ^ m * 40)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (prod_lbCos_nn m _ _) (cosineSqPrior_nonneg hr p.2)))]
    exact mul_le_mul (hsq4 p.1 p.2 hp) (mul_le_mul (prod_lbCos_le m _ _) (cosineSqPrior_le40 p.2)
      (cosineSqPrior_nonneg hr p.2) (by positivity))
      (mul_nonneg (prod_lbCos_nn m _ _) (cosineSqPrior_nonneg hr p.2)) (by norm_num)
  have hfif : Integrable (fun p : (Fin m → ℝ) × ℝ ↦
      ((prodDensityDeriv lbCosDensity lbCosDensityDeriv m p.1 p.2) ^ 2 /
        prodDensity lbCosDensity m p.1 p.2) * cosineSqPrior (1 / 40) p.2)
      (X0.prod (volume.restrict (Set.Icc (-1 / 40 : ℝ) (1 / 40)))) := by
    refine Integrable.of_bound (((hf'c.measurable.pow_const 2).div hfc.measurable).mul
        (hlc.measurable.comp measurable_snd)).aestronglyMeasurable
      (((m : ℝ) * (2 * Real.pi) * (2 : ℝ) ^ (m - 1)) ^ 2 / ((1 / 2 : ℝ) ^ m) * 40) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
      with p _
    have hnum : |prodDensityDeriv lbCosDensity lbCosDensityDeriv m p.1 p.2| ≤
        (m : ℝ) * (2 * Real.pi) * (2 : ℝ) ^ (m - 1) := by
      rw [prodDensityDeriv_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (2 * Real.pi) * (2 : ℝ) ^ (m - 1)) fun i _ ↦ ?_).trans_eq
          (by simp [mul_assoc]))
      have henn := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦ lbCos_nn (p.1 j) p.2
      rw [abs_mul, lbCosDensityDeriv, abs_neg, abs_of_nonneg henn]
      exact mul_le_mul (abs_lbProfileDeriv_le _) ((Finset.prod_le_prod₀ (fun _ _ ↦ lbCos_nn _ _)
        fun _ _ ↦ lbProfile_le_two _).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])) henn (by positivity)
    have hden : (1 / 2 : ℝ) ^ m ≤ prodDensity lbCosDensity m p.1 p.2 := by
      rw [prodDensity_def]; exact (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
        fun i _ ↦ half_le_lbProfile (p.1 i - p.2)).trans_eq' (by simp)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (prod_lbCos_nn m _ _))
      (cosineSqPrior_nonneg hr p.2)), ← sq_abs (prodDensityDeriv _ _ _ _ _)]
    exact mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hnum 2)
      (by positivity) hden) (cosineSqPrior_le40 p.2) (cosineSqPrior_nonneg hr p.2) (by positivity)
  have hfil : IntervalIntegrable (fun φ ↦ (cosineSqPriorDeriv (1 / 40) φ) ^ 2 /
      cosineSqPrior (1 / 40) φ) volume (-1 / 40) (1 / 40) := by
    refine intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_
    rw [← priorFisherInfo_def, h40, priorFisherInfo_cosineSqPrior hr]
    exact div_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num)
  have hbfi : bayesFisherInfo X0 (prodDensity lbCosDensity m)
      (prodDensityDeriv lbCosDensity lbCosDensityDeriv m)
      (cosineSqPrior (1 / 40)) (-1 / 40) (1 / 40) ≤ (m : ℝ) * (8 * Real.pi ^ 2) := by
    rw [bayesFisherInfo_prodDensity_eq_mul (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (f := lbCosDensity) (f' := lbCosDensityDeriv) m (a := -1 / 40) (b := 1 / 40)
      (by norm_num) (fun x φ _ ↦ lbCos_nn x φ) (fun x φ _ h0 ↦ absurd h0 (lbCos_pos x φ).ne')
      (fun φ hφ ↦ by
        rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
          int_lbCos_one hφ])
      (fun φ hφ ↦ by
        rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
          int_lbCosDeriv_zero hφ])
      (fun φ _ ↦ (hcd' φ).aestronglyMeasurable)
      (fun φ _ ↦ Integrable.of_bound (((hcd' φ).pow 2).div (hcd φ)
        fun z ↦ (lbCos_pos z φ).ne').aestronglyMeasurable (8 * Real.pi ^ 2) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (lbCos_nn z φ))]
          exact lbCos_fisher_le z φ))]
    exact mul_le_mul_of_nonneg_left bfi_lbCos_le (Nat.cast_nonneg _)
  have hpfi : priorFisherInfo (cosineSqPrior (1 / 40)) (cosineSqPriorDeriv (1 / 40))
      (-1 / 40) (1 / 40) = 1600 * Real.pi ^ 2 := by rw [h40, priorFisherInfo_cosineSqPrior hr]; ring
  have hdpos : 0 < bayesFisherInfo X0 (prodDensity lbCosDensity m)
      (prodDensityDeriv lbCosDensity lbCosDensityDeriv m) (cosineSqPrior (1 / 40)) (-1 / 40) (1 /
        40) +
      priorFisherInfo (cosineSqPrior (1 / 40)) (cosineSqPriorDeriv (1 / 40)) (-1 / 40) (1 / 40) :=
        by
    have _ := bayesFisherInfo_nonneg (μ := X0) (f := prodDensity lbCosDensity m)
      (f' := prodDensityDeriv lbCosDensity lbCosDensityDeriv m) (a := -1 / 40) (b := 1 / 40)
      (by norm_num) (fun φ _ ↦ cosineSqPrior_nonneg hr φ) (fun x φ _ ↦ prod_lbCos_nn m x φ)
    rw [hpfi]; positivity
  have hvt := vanTrees_inequality_of_psi (μ := X0) (a := -1 / 40) (b := 1 / 40) (by norm_num)
    (lp := cosineSqPrior (1 / 40)) (lp' := cosineSqPriorDeriv (1 / 40))
    (fun φ _ ↦ cosineSqPrior_nonneg hr φ) (h40.symm ▸ cosineSqPrior_neg_self hr)
    (cosineSqPrior_self hr) (fun φ _ ↦ hasDerivAt_cosineSqPrior hr φ)
    (fun φ _ ↦ cosineSqPriorDeriv_eq_zero_of_eq_zero hr)
    (f := prodDensity lbCosDensity m) (f' := prodDensityDeriv lbCosDensity lbCosDensityDeriv m)
    (fun x φ _ ↦ prod_lbCos_nn m x φ) (fun x φ _ h0 ↦ by
      rw [prodDensity_def] at h0; exact absurd h0 (ne_of_gt (Finset.prod_pos fun i _ ↦
        lbCos_pos _ _)))
    (ae_of_all X0 fun x φ _ ↦ hasDerivAt_prodDensity fun i ↦
      (((hd_lbProfile (x i - φ)).comp φ ((hasDerivAt_id' φ).const_sub (x i))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [lbCosDensityDeriv]; ring))
    (fun φ hφ ↦ integral_prodDensity_eq_one m (by
      rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
        int_lbCos_one hφ]))
    (fun φ hφ ↦ integral_prodDensityDeriv_eq_zero m (hcd φ).integrableOn_Icc
      (hcd' φ).integrableOn_Icc (by
        rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
          int_lbCosDeriv_zero hφ]))
    hfc.aestronglyMeasurable hf'c.aestronglyMeasurable (ψ := fun φ ↦ 1 / 2 - 2 * φ)
    (ψ' := fun _ ↦ -2) (fun φ _ ↦
      ((hasDerivAt_const φ (1 / 2 : ℝ)).sub ((hasDerivAt_id' φ).const_mul 2)).congr_deriv
        (by ring)) intervalIntegrable_const hTcl.aestronglyMeasurable hmse hfif hfil hdpos
  have hnum_eq : (∫ φ in (-1 / 40 : ℝ)..(1 / 40), cosineSqPrior (1 / 40) φ * (-2 : ℝ)) ^ 2 = 4 := by
    rw [intervalIntegral.integral_mul_const, h40, integral_cosineSqPrior_eq_one hr]; norm_num
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hdpos
    (show bayesFisherInfo X0 (prodDensity lbCosDensity m)
        (prodDensityDeriv lbCosDensity lbCosDensityDeriv m) (cosineSqPrior (1 / 40)) (-1 / 40) (1 /
          40)
        + priorFisherInfo (cosineSqPrior (1 / 40)) (cosineSqPriorDeriv (1 / 40))
          (-1 / 40) (1 / 40) ≤ 8 * Real.pi ^ 2 * ((m : ℝ) + 200) by rw [hpfi]; linarith)
  rw [hnum_eq] at hvt
  have hrate : 1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 200)) ≤
      ∫ φ in (-1 / 40 : ℝ)..(1 / 40), (1 / 2 : ℝ) * (cosineSqPrior (1 / 40) φ *
        ∫ x : Fin m → ℝ, (Tcl x - (1 / 2 - 2 * φ)) ^ 2 * prodDensity lbCosDensity m x φ ∂X0) := by
    rw [intervalIntegral.integral_const_mul]; have hpos : 0 < Real.pi ^ 2 * ((m : ℝ) + 200) := by
      positivity
    calc 1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 200))
      _ = (1 / 2 : ℝ) * (4 / (8 * Real.pi ^ 2 * ((m : ℝ) + 200))) := by field_simp [hpos.ne']; ring
      _ ≤ _ := by linarith
  rw [int_lbCosPrior]; refine hrate.trans ?_
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    restrict_Ioc_eq_restrict_Icc]
  have hil : Integrable (fun φ : ℝ ↦ (1 / 2 : ℝ) * (cosineSqPrior (1 / 40) φ *
      ∫ x : Fin m → ℝ, (Tcl x - (1 / 2 - 2 * φ)) ^ 2 * prodDensity lbCosDensity m x φ ∂X0))
      (volume.restrict (Set.Icc (-1 / 40 : ℝ) (1 / 40))) := by
    rw [show (fun φ : ℝ ↦ (1 / 2 : ℝ) * (cosineSqPrior (1 / 40) φ *
        ∫ x : Fin m → ℝ, (Tcl x - (1 / 2 - 2 * φ)) ^ 2 * prodDensity lbCosDensity m x φ ∂X0)) =
        fun φ : ℝ ↦ (1 / 2 : ℝ) * ∫ x : Fin m → ℝ, (Tcl x - (1 / 2 - 2 * φ)) ^ 2 *
          (prodDensity lbCosDensity m x φ * cosineSqPrior (1 / 40) φ) ∂X0 from funext fun φ ↦ by
      congr 1; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]
    exact hmse.integral_prod_right.const_mul (1 / 2)
  have hmp : Measurable (fun q : ℝ × (Fin m → ℝ) ↦
      clampedCosRegret q.1 (T_est q.2) * prodDensity lbCosDensity m q.2 (clampTheta q.1)) :=
    (meas_clampedCosRegret.comp (measurable_fst.prodMk (hTm.comp measurable_snd))).mul
      (hfc.measurable.comp (measurable_snd.prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
          measurable_fst)))
  have hri : ∀ φ : ℝ, Integrable (fun x : Fin m → ℝ ↦
      clampedCosRegret φ (T_est x) * prodDensity lbCosDensity m x (clampTheta φ)) X0 := fun φ ↦
    Integrable.of_bound (hmp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2 * (2 : ℝ) ^ m) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (clampedCosRegret_nn _ _) (prod_lbCos_nn m _ _))]
        exact mul_le_mul (clampedCosRegret_le2 _ _) (prod_lbCos_le m _ _) (prod_lbCos_nn m _ _)
          (by norm_num))
  have hir : Integrable (fun φ : ℝ ↦ cosineSqPrior (1 / 40) φ *
      ∫ x : Fin m → ℝ, clampedCosRegret φ (T_est x)
        ∂(Measure.pi fun _ : Fin m ↦ lbCosMeasure (clampTheta φ)))
      (volume.restrict (Set.Icc (-1 / 40 : ℝ) (1 / 40))) := by
    simp_rw [hin]
    refine (Integrable.of_bound hmp.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (2 * (2 : ℝ) ^ m) (ae_of_all _ fun φ ↦ ?_)).bdd_mul hlc.aestronglyMeasurable
      (ae_of_all _ fun φ ↦ by
        rw [Real.norm_of_nonneg (cosineSqPrior_nonneg hr φ)]; exact cosineSqPrior_le40 φ)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦
      mul_nonneg (clampedCosRegret_nn _ _) (prod_lbCos_nn m _ _))]
    exact (integral_mono (hri φ) (integrable_const _) fun x ↦ mul_le_mul (clampedCosRegret_le2 _ _)
      (prod_lbCos_le m _ _) (prod_lbCos_nn m _ _) (by norm_num)).trans_eq (by simp [X0,
        probReal_univ])
  refine integral_mono_ae hil hir ((ae_restrict_mem measurableSet_Icc).mono fun φ hφ ↦ ?_)
  dsimp only; rw [hin φ, mul_left_comm (1 / 2 : ℝ) (cosineSqPrior (1 / 40) φ)]
  have hc_eq : clampTheta φ = φ := clampTheta_self hφ
  refine mul_le_mul_of_nonneg_left ?_ (cosineSqPrior_nonneg hr φ); rw [← integral_const_mul]
  refine integral_mono (Integrable.of_bound ((((hTcl.sub measurable_const).pow_const 2).mul
      (hfc.comp (continuous_id.prodMk continuous_const)).measurable).const_mul (1 / 2)
      |>.aestronglyMeasurable) ((1 / 2 : ℝ) * (4 * (2 : ℝ) ^ m)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by
          norm_num) (mul_nonneg (sq_nonneg _) (prod_lbCos_nn m _ _)))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hsq4 x φ hφ) (prod_lbCos_le m _ _)
          (prod_lbCos_nn m _ _) (by norm_num)) (by norm_num))) (hc_eq ▸ hri φ) fun x ↦ ?_
  rw [hc_eq, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (prod_lbCos_nn m _ _)
  rw [clampedCosRegret_eq, hc_eq]; exact (lbCosMeasure_quad hφ _).2

private lemma one_period_vanTrees_cos_lb {T S Δ : ℕ} (hΔ : 1 ≤ Δ) (π : CausalPolicy T)
    (k : Fin S) (m : Fin Δ) (ht : k.val * Δ + m.val < T) :
    1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200)) ≤
      ∫ θ, (∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ S θ (k.val * Δ + m.val))
        (clampOrder 1 (π.decide ⟨k.val * Δ + m.val, ht⟩ (historyPrefix ⟨k.val * Δ + m.val, ht⟩ ω)))
        - optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ S θ (k.val * Δ + m.val)))
        ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ S θ i.val))
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) := by
  have _ := prob_lbCosPrior; have _ := prob_unitIcc
  have hpc : ∀ u : ℝ, IsProbabilityMeasure (lbCosMeasure (clampTheta u)) :=
    fun u ↦ (lbCosMeasure_props (clampTheta_mem u)).1
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero
    fun h0 ↦ Fin.elim0 (h0 ▸ k))).symm⟩
  let t : Fin T := ⟨k.val * Δ + m.val, ht⟩
  have hk_div : t.val / Δ = k.val := by
    rw [show t.val = Δ * k.val + m.val by dsimp [t]; ring, Nat.mul_add_div hΔ,
      Nat.div_eq_of_lt m.isLt, add_zero]
  have hineq : ∀ θ : Fin (S' + 1) → ℝ,
      (∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val)
        (clampOrder 1 (π.decide t (historyPrefix t ω))) -
        optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val))
        ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ (S' + 1) θ i.val)) =
      ∫ hist : Fin t.val → ℝ, clampedCosRegret (θ k) (π.decide t hist)
        ∂(Measure.pi fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) θ i.val) := fun θ ↦ by
    have _ : ∀ i : Fin T, IsProbabilityMeasure (minSepCosBatchDist Δ (S' + 1) θ i.val) :=
      fun i ↦ (lbCosMeasure_props (cosBatchParam_mem Δ (S' + 1) θ i.val)).1
    have hklt : t.val / Δ < S' + 1 := by rw [hk_div]; exact k.isLt
    have hpt : cosBatchParam Δ (S' + 1) θ t.val = clampTheta (θ k) := by
      rw [cosBatchParam, dite_eq_left hklt,
        show (⟨t.val / Δ, hklt⟩ : Fin (S' + 1)) = k from Fin.ext hk_div]
    calc ∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val)
          (clampOrder 1 (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val))
          ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ (S' + 1) θ i.val)
      _ = ∫ ω, clampedCosRegret (θ k) (π.decide t (historyPrefix t ω))
            ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ (S' + 1) θ i.val) :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; rw [minSepCosBatchDist, hpt, ← clampedCosRegret_eq])
      _ = ∫ hist : Fin t.val → ℝ, clampedCosRegret (θ k) (π.decide t hist)
            ∂((Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ (S' + 1) θ i.val).map
              (historyPrefix t)) :=
          (integral_map (measurable_historyPrefix t).aemeasurable
            ((meas_clampedCosRegret.comp (measurable_const.prodMk measurable_id)).comp
              (π.measurable_decide t)).aestronglyMeasurable).symm
      _ = _ := by rw [map_historyPrefix]
  rw [show (fun θ : Fin (S' + 1) → ℝ ↦
      ∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val)
        (clampOrder 1 (π.decide t (historyPrefix t ω))) -
        optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ (S' + 1) θ t.val))
        ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ (S' + 1) θ i.val)) =
      fun θ ↦ ∫ hist : Fin t.val → ℝ, clampedCosRegret (θ k) (π.decide t hist)
        ∂(Measure.pi fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) θ i.val) from
    funext hineq]
  let eIns : ℝ × (Fin S' → ℝ) ≃ᵐ (Fin (S' + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (S' + 1) ↦ ℝ) k).symm
  have hmpS := (measurePreserving_piFinSuccAbove (fun _ : Fin (S' + 1) ↦ lbCosPriorMeasure) k).symm
  let eHist : (Fin t.val → ℝ) ≃ᵐ (Fin (k.val * Δ) → ℝ) × (Fin m.val → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin (k.val * Δ) ⊕ Fin m.val ↦ ℝ)
  have hq : ∀ j : Fin (k.val * Δ), j.val / Δ < S' := fun j ↦ by
    have hj : j.val / Δ < k.val := Nat.div_lt_of_lt_mul (by nlinarith [j.isLt] : j.val < Δ * k.val)
    have hk := k.isLt; omega
  let P_bef (θr : Fin S' → ℝ) : Measure (Fin (k.val * Δ) → ℝ) :=
    Measure.pi fun j : Fin (k.val * Δ) ↦ lbCosMeasure (clampTheta (θr ⟨j.val / Δ, hq j⟩))
  let P_bat (φ : ℝ) : Measure (Fin m.val → ℝ) :=
    Measure.pi fun _ : Fin m.val ↦ lbCosMeasure (clampTheta φ)
  have hek : ∀ (φ : ℝ) (θr : Fin S' → ℝ), eIns (φ, θr) k = φ := fun _ _ ↦ by simp [eIns]
  have hsplit : ∀ (φ : ℝ) (θr : Fin S' → ℝ),
      (∫ hist : Fin t.val → ℝ, clampedCosRegret φ (π.decide t hist)
        ∂(Measure.pi fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr)) i.val)) =
      ∫ y : Fin (k.val * Δ) → ℝ, ∫ x : Fin m.val → ℝ,
        clampedCosRegret φ (π.decide t (eHist.symm (y, x))) ∂(P_bat φ) ∂(P_bef θr) := fun φ θr ↦ by
    have _ : ∀ i : Fin t.val,
        IsProbabilityMeasure (minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr)) i.val) := fun i ↦
      (lbCosMeasure_props (cosBatchParam_mem Δ (S' + 1) (eIns (φ, θr)) i.val)).1
    have _ : ∀ j : Fin (k.val * Δ),
        IsProbabilityMeasure (lbCosMeasure (clampTheta (θr ⟨j.val / Δ, hq j⟩))) := fun _ ↦ hpc _
    have _ : ∀ _ : Fin m.val, IsProbabilityMeasure (lbCosMeasure (clampTheta φ)) := fun _ ↦ hpc φ
    have hmpH : MeasurePreserving eHist
        (Measure.pi fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr)) i.val)
        ((P_bef θr).prod (P_bat φ)) := by
      have h1 := (measurePreserving_piCongrLeft
        (fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr)) i.val)
        finSumFinEquiv).symm
      have h2 := measurePreserving_sumPiEquivProdPi (fun b : Fin (k.val * Δ) ⊕ Fin m.val ↦
        minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr)) (finSumFinEquiv b).val)
      have hpe : ((Measure.pi fun j : Fin (k.val * Δ) ↦ minSepCosBatchDist Δ (S' + 1)
            (eIns (φ, θr)) (finSumFinEquiv (m := k.val * Δ) (n := m.val) (Sum.inl j)).val).prod
          (Measure.pi fun j : Fin m.val ↦ minSepCosBatchDist Δ (S' + 1) (eIns (φ, θr))
            (finSumFinEquiv (m := k.val * Δ) (n := m.val) (Sum.inr j)).val)) =
          (P_bef θr).prod (P_bat φ) := by
        congr 1
        · refine congrArg Measure.pi (funext fun j ↦ ?_)
          have hev : (finSumFinEquiv (m := k.val * Δ) (n := m.val) (Sum.inl j)).val = j.val := by
            simp [finSumFinEquiv_apply_left]
          have hltS : j.val / Δ < S' + 1 := Nat.lt_succ_of_lt (hq j)
          have hsc : k.succAbove ⟨j.val / Δ, hq j⟩ = ⟨j.val / Δ, hltS⟩ := by
            ext; rw [Fin.succAbove_of_castSucc_lt k ⟨j.val / Δ, hq j⟩
              (Nat.div_lt_of_lt_mul (by nlinarith [j.isLt] : j.val < Δ * k.val))]; rfl
          rw [minSepCosBatchDist, cosBatchParam, hev, dite_eq_left hltS, ← hsc]; simp [eIns]
        · refine congrArg Measure.pi (funext fun j ↦ ?_)
          have hev : (finSumFinEquiv (m := k.val * Δ) (n := m.val) (Sum.inr j)).val =
              k.val * Δ + j.val := by simp [finSumFinEquiv_apply_right]
          have hd : (k.val * Δ + j.val) / Δ = k.val := by
            rw [show k.val * Δ + j.val = Δ * k.val + j.val by ring, Nat.mul_add_div hΔ,
              Nat.div_eq_of_lt (j.isLt.trans m.isLt), add_zero]
          have hklt : (k.val * Δ + j.val) / Δ < S' + 1 := by rw [hd]; exact k.isLt
          rw [minSepCosBatchDist, cosBatchParam, hev, dite_eq_left hklt,
            show (⟨(k.val * Δ + j.val) / Δ, hklt⟩ : Fin (S' + 1)) = k from Fin.ext hd, hek]
      rw [← hpe]; exact h2.comp h1
    rw [← hmpH.symm.integral_comp']
    have hmy : Measurable (fun p : (Fin (k.val * Δ) → ℝ) × (Fin m.val → ℝ) ↦
        clampedCosRegret φ (π.decide t (eHist.symm p))) :=
      (meas_clampedCosRegret.comp (measurable_const.prodMk measurable_id)).comp
        ((π.measurable_decide t).comp eHist.symm.measurable)
    exact integral_prod _ (Integrable.of_bound hmy.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (clampedCosRegret_nn _ _)]; exact clampedCosRegret_le2 _ _))
  rw [← hmpS.integral_comp']
  let P_rest : Measure (Fin S' → ℝ) := Measure.pi fun _ : Fin S' ↦ lbCosPriorMeasure
  have _ : IsProbabilityMeasure P_rest := Measure.pi.instIsProbabilityMeasure _
  let F : ℝ × (Fin S' → ℝ) → ℝ := fun q ↦
    ∫ y : Fin (k.val * Δ) → ℝ, ∫ x : Fin m.val → ℝ,
      clampedCosRegret q.1 (π.decide t (eHist.symm (y, x))) ∂(P_bat q.1) ∂(P_bef q.2)
  have hceq : (fun x : ℝ × (Fin S' → ℝ) ↦
      ∫ hist : Fin t.val → ℝ, clampedCosRegret (eIns x k) (π.decide t hist)
        ∂(Measure.pi fun i : Fin t.val ↦ minSepCosBatchDist Δ (S' + 1) (eIns x) i.val)) = F :=
    funext fun ⟨φ, θr⟩ ↦ by dsimp only [F]; rw [hek, hsplit]
  rw [hceq]
  have hfull : Integrable F (lbCosPriorMeasure.prod P_rest) :=
    ((hmpS.integrable_comp_emb eIns.measurableEmbedding).mpr
      (((integrable_cosBatchPeriod (Δ := Δ) (Ω := Unit) (fun s _ h ↦ π.decide s h)
        (fun s ↦ (π.measurable_decide s).comp measurable_snd) t
        (Measure.pi fun _ : Fin (S' + 1) ↦ lbCosPriorMeasure)
        (Measure.dirac ())).integral_prod_left).congr
        (ae_of_all _ fun θ ↦ by simpa using hineq θ))).congr
      (ae_of_all _ fun q ↦ by simp only [Function.comp_apply]; exact congrFun hceq q)
  have hdm : Measurable (Function.uncurry fun (y : Fin (k.val * Δ) → ℝ) (x : Fin m.val → ℝ) ↦
      π.decide t (eHist.symm (y, x))) := (π.measurable_decide t).comp eHist.symm.measurable
  rw [integral_prod_symm _ hfull]
  refine (by simp [integral_const, probReal_univ] :
      1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200)) =
        ∫ _, (1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200))) ∂P_rest).trans_le
    (integral_mono (integrable_const _) hfull.integral_prod_right fun θr ↦ ?_)
  have _ : ∀ j : Fin (k.val * Δ),
      IsProbabilityMeasure (lbCosMeasure (clampTheta (θr ⟨j.val / Δ, hq j⟩))) := fun _ ↦ hpc _
  have _ : IsProbabilityMeasure (P_bef θr) := Measure.pi.instIsProbabilityMeasure _
  have hde : ∀ p : ℝ × (Fin (k.val * Δ) → ℝ),
      (∫ x : Fin m.val → ℝ, clampedCosRegret p.1 (π.decide t (eHist.symm (p.2, x))) ∂(P_bat p.1)) =
      ∫ x : Fin m.val → ℝ, clampedCosRegret p.1 (π.decide t (eHist.symm (p.2, x))) *
        prodDensity lbCosDensity m.val x (clampTheta p.1)
          ∂(Measure.pi fun _ : Fin m.val ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun p ↦ int_pi_lbCos _ p.1
  have hmj : Measurable (fun r : (ℝ × (Fin (k.val * Δ) → ℝ)) × (Fin m.val → ℝ) ↦
      clampedCosRegret r.1.1 (π.decide t (eHist.symm (r.1.2, r.2))) *
        prodDensity lbCosDensity m.val r.2 (clampTheta r.1.1)) :=
    (meas_clampedCosRegret.comp ((measurable_fst.comp measurable_fst).prodMk
      (hdm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
      ((cont_prod_lbCos m.val).measurable.comp (measurable_snd.prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
          (measurable_fst.comp measurable_fst))))
  have hpair : Integrable (fun p : ℝ × (Fin (k.val * Δ) → ℝ) ↦
      ∫ x : Fin m.val → ℝ, clampedCosRegret p.1 (π.decide t (eHist.symm (p.2, x)))
        ∂(P_bat p.1)) (lbCosPriorMeasure.prod (P_bef θr)) := by
    simp_rw [hde]
    exact (Integrable.of_bound hmj.aestronglyMeasurable (2 * (2 : ℝ) ^ m.val)
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (clampedCosRegret_nn _ _) (prod_lbCos_nn m.val _ _))]
        exact mul_le_mul (clampedCosRegret_le2 _ _) (prod_lbCos_le m.val _ _)
          (prod_lbCos_nn m.val _ _) (by norm_num))).integral_prod_left
  dsimp only [F]; rw [← integral_prod _ hpair, integral_prod_symm _ hpair]
  exact (by simp [integral_const, probReal_univ] :
    1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200)) =
      ∫ _, (1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200))) ∂(P_bef θr)).trans_le
    (integral_mono (integrable_const _) hpair.integral_prod_right fun y ↦
      vanTrees_lbCos_1d m.val (hdm.comp (measurable_const.prodMk measurable_id)))

private lemma harmonic_batch_lb {T S : ℕ} (hS : 1 ≤ S) (h8S : 8 * S ≤ T) :
    (1 / (400 * Real.pi ^ 2)) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ∑ m : Fin (T / S), 1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200)) := by
  let Δ : ℕ := T / S
  have hΔ8 : 8 ≤ Δ := (Nat.le_div_iff_mul_le hS).mpr h8S
  have hT0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS0 : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have htele : Real.log (((Δ : ℝ) + 200) / 200) ≤ ∑ m ∈ Finset.range Δ, 1 / ((m : ℝ) + 200) := by
    have hsum : ∑ m ∈ Finset.range Δ, Real.log (((m : ℝ) + 201) / ((m : ℝ) + 200)) =
        Real.log (((Δ : ℝ) + 200) / 200) := by
      induction Δ with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ,
          ← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp; ring
    rw [← hsum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm : 0 < (m : ℝ) + 200 := by positivity
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by rw [div_sub_one hm.ne']; ring)
  have hT_lt : (T : ℝ) ≤ (S : ℝ) * ((Δ : ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ T hS).le
  have hbern : (T : ℝ) / (8 * (S : ℝ)) ≤ (((Δ : ℝ) + 200) / 200) ^ (100 : ℕ) := by
    have h1 : (T : ℝ) / (8 * (S : ℝ)) ≤ ((Δ : ℝ) + 1) / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hΔr : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ8
    have h2 : ((Δ : ℝ) + 1) / 8 ≤ 1 + (100 : ℕ) * ((Δ : ℝ) / 200) := by norm_num; linarith
    have h3 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (Δ : ℝ) / 200) 100
    have h4 : 1 + (Δ : ℝ) / 200 = ((Δ : ℝ) + 200) / 200 := by ring
    linarith [h4 ▸ h3]
  have hlog : Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤ 100 * Real.log (((Δ : ℝ) + 200) / 200) := by
    have h1 := Real.log_le_log (by positivity) hbern; rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hfin : ∑ m : Fin Δ, 1 / (4 * Real.pi ^ 2 * ((m.val : ℝ) + 200)) =
      (1 / (4 * Real.pi ^ 2)) * ∑ m ∈ Finset.range Δ, 1 / ((m : ℝ) + 200) := by
    rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm; simp [hm]; ring
  rw [hfin]
  calc (1 / (400 * Real.pi ^ 2)) * Real.log ((T : ℝ) / (8 * (S : ℝ)))
    _ ≤ (1 / (400 * Real.pi ^ 2)) * (100 * Real.log (((Δ : ℝ) + 200) / 200)) := by gcongr
    _ = (1 / (4 * Real.pi ^ 2)) * Real.log (((Δ : ℝ) + 200) / 200) := by ring
    _ ≤ (1 / (4 * Real.pi ^ 2)) * ∑ m ∈ Finset.range Δ, 1 / ((m : ℝ) + 200) := by gcongr

/-- Multi-batch Van Trees minimax lower bound across `S` batches of length `Δ = T / S` for
deterministic causal policies (`8 * S ≤ T`). -/
theorem vanTrees_cos_batch_lower_bound {T S : ℕ} (hS : 1 ≤ S) (h8S : 8 * S ≤ T)
    (π : CausalPolicy T) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ∫ θ, expectedDynamicRegret 1 1 1 T π (minSepCosBatchDist (T / S) S θ)
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) := by
  classical
  have _ := prob_lbCosPrior; let Δ : ℕ := T / S; have hΔ : 1 ≤ Δ := Nat.div_pos (by omega) hS
  have hSΔ : S * Δ ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T S
  have hht : ∀ (k : Fin S) (m : Fin Δ), k.val * Δ + m.val < T := fun k m ↦ by
    have hk : (k.val + 1) * Δ ≤ S * Δ := Nat.mul_le_mul_right Δ k.isLt; nlinarith [m.isLt]
  let term (θ : Fin S → ℝ) (t : Fin T) : ℝ :=
    ∫ ω, (newsvendorCost 1 1 (minSepCosBatchDist Δ S θ t.val)
      (clampOrder 1 (π.decide t (historyPrefix t ω))) -
      optNewsvendorCost 1 1 1 (minSepCosBatchDist Δ S θ t.val))
      ∂(Measure.pi fun i : Fin T ↦ minSepCosBatchDist Δ S θ i.val)
  have hint_t : ∀ t : Fin T, Integrable (fun θ ↦ term θ t)
      (Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) := fun t ↦ by
    simpa using (integrable_cosBatchPeriod (Δ := Δ) (Ω := Unit) (fun s _ h ↦ π.decide s h)
      (fun s ↦ (π.measurable_decide s).comp measurable_snd) t
      (Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) (Measure.dirac ())).integral_prod_left
  have hsum : (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ∑ k : Fin S, ∑ m : Fin Δ, ∫ θ, term θ ⟨k.val * Δ + m.val, hht k m⟩
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) :=
    (show (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) =
        ∑ _k : Fin S, (1 / (400 * Real.pi ^ 2)) * Real.log ((T : ℝ) / (8 * (S : ℝ))) by
      simp [Finset.sum_const]; ring).trans_le
      ((Finset.sum_le_sum fun _ _ ↦ harmonic_batch_lb hS h8S).trans
        (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦
          one_period_vanTrees_cos_lb hΔ π k m (hht k m)))
  refine hsum.trans ?_
  have hpull : ∑ k : Fin S, ∑ m : Fin Δ, ∫ θ, term θ ⟨k.val * Δ + m.val, hht k m⟩
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) =
      ∫ θ, ∑ k : Fin S, ∑ m : Fin Δ, term θ ⟨k.val * Δ + m.val, hht k m⟩
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hint_t ⟨k.val * Δ + m.val, hht k m⟩]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_finsetSum Finset.univ fun m _ ↦
      hint_t ⟨k.val * Δ + m.val, hht k m⟩).symm
  rw [hpull]
  refine integral_mono (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ hint_t ⟨k.val * Δ + m.val, hht k m⟩)
    (by simpa [expectedDynamicRegret_def] using integrable_finsetSum Finset.univ fun t _ ↦ hint_t t)
    fun θ ↦ ?_
  rw [expectedDynamicRegret_def]
  let idx : Fin S × Fin Δ → Fin T := fun p ↦ ⟨p.1.val * Δ + p.2.val, hht p.1 p.2⟩
  have hinj : Function.Injective idx := fun ⟨k1, m1⟩ ⟨k2, m2⟩ heq ↦ by
    have hv : k1.val * Δ + m1.val = k2.val * Δ + m2.val := congrArg Fin.val heq
    have d1 : (k1.val * Δ + m1.val) / Δ = k1.val := by
      rw [mul_comm k1.val Δ, Nat.mul_add_div hΔ, Nat.div_eq_of_lt m1.isLt, add_zero]
    have d2 : (k2.val * Δ + m2.val) / Δ = k2.val := by
      rw [mul_comm k2.val Δ, Nat.mul_add_div hΔ, Nat.div_eq_of_lt m2.isLt, add_zero]
    have hk : k1.val = k2.val := by rw [← d1, ← d2, hv]
    exact Prod.ext (Fin.ext hk) (Fin.ext (by nlinarith [hk]))
  change ∑ k : Fin S, ∑ m : Fin Δ, term θ (idx (k, m)) ≤ ∑ t : Fin T, term θ t
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_image (s := Finset.univ) (f := term θ) (g := idx) fun _ _ _ _ h ↦ hinj h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (optNewsvendorCost_le zero_le_one zero_le_one _
      (clampOrder_mem_Icc zero_le_one _))

/-- Randomized-policy corollary of `vanTrees_cos_batch_lower_bound`. -/
theorem vanTrees_cos_batch_lower_bound_rand {T S : ℕ} (hS : 1 ≤ S) (h8S : 8 * S ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ∫ θ, expectedDynamicRegretRand 1 1 1 T ρ (minSepCosBatchDist (T / S) S θ)
        ∂(Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure) := by
  have _ := ρ.isProb_seed; have _ := prob_lbCosPrior
  let P_S : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure
  have _ : IsProbabilityMeasure P_S := Measure.pi.instIsProbabilityMeasure _
  have hrew : ∀ θ : Fin S → ℝ,
      expectedDynamicRegretRand 1 1 1 T ρ (minSepCosBatchDist (T / S) S θ) =
        ∫ u, expectedDynamicRegret 1 1 1 T (ρ.fixSeed u)
          (minSepCosBatchDist (T / S) S θ) ∂ρ.seed := fun θ ↦
    expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
      (fun t _ ↦ (lbCosMeasure_props (cosBatchParam_mem (T / S) S θ t)).1)
      (fun t _ ↦ (lbCosMeasure_props (cosBatchParam_mem (T / S) S θ t)).2.1)
  simp_rw [hrew]
  have hj : Integrable (fun p : (Fin S → ℝ) × Ω ↦
      expectedDynamicRegret 1 1 1 T (ρ.fixSeed p.2) (minSepCosBatchDist (T / S) S p.1))
      (P_S.prod ρ.seed) := by
    simp_rw [expectedDynamicRegret_def]
    exact integrable_finsetSum Finset.univ fun t _ ↦
      integrable_cosBatchPeriod (Δ := T / S) ρ.decide ρ.measurable_decide t P_S ρ.seed
  rw [← integral_prod _ hj, integral_prod_symm _ hj]
  exact (by simp [integral_const, probReal_univ] :
      (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) =
        ∫ _, ((1 / (400 * Real.pi ^ 2)) * (S : ℝ) *
          Real.log ((T : ℝ) / (8 * (S : ℝ)))) ∂ρ.seed).trans_le
    (integral_mono (integrable_const _) hj.integral_prod_right fun u ↦
      vanTrees_cos_batch_lower_bound hS h8S (ρ.fixSeed u))

end CosineVanTrees

/-! ### 5. Main Theorems (`\label{thm:lb-str}`) and Randomized Corollaries -/
section MainTheorems

private lemma lb_str_switch_small {T S : ℕ} (hSmall : S = 0 ∨ T < 8 * S) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤ 0 := by
  rcases hSmall with rfl | hT
  · simp
  · have hS1 : 1 ≤ S := by omega
    have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
    rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT0
    · simp
    · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT0
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast hT.le)))

private lemma minSepS_pairs (T S : ℕ) :
    ∀ G, IsMinSepInstanceS T 1 (1 / 2) S G →
      ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 1)ᶜ = 0 :=
  fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩

private lemma minSepV_pairs (T : ℕ) (V : ℝ) :
    ∀ G, IsMinSepInstanceV T 1 (1 / 2) V G →
      ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 1)ᶜ = 0 :=
  fun _ hG t ht ↦ ⟨(hG.1.1 t ht).1, (hG.1.1 t ht).2.1⟩

private lemma lb_str_tv_params {T : ℕ} {V : ℝ} (hT : 1 ≤ T) (hV0 : 0 < V) (hVT : V ≤ (T : ℝ)) :
    ∃ (K Δ : ℕ) (ε : ℝ), 1 ≤ K ∧ 1 ≤ Δ ∧ T ≤ K * Δ ∧
      ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤
        (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) := by
  let y : ℝ := ((T : ℝ) / V) ^ ((2 : ℝ) / 3)
  let Δ₀ : ℕ := Nat.ceil y
  have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hV0).mpr hVT) (by norm_num)
  have hΔ₀ : 1 ≤ Δ₀ := Nat.one_le_cast.mp (hy1.trans (Nat.le_ceil y))
  have hexp_15 : ∀ c : ℝ, c ≤ 4 → c * Real.exp (-16) ≤ Real.exp (-1) := fun c hc ↦ by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h15 : c ≤ Real.exp 15 :=
      hc.trans <| (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 15).trans <|
        (pow_le_pow_left₀ (by norm_num) h2e 15).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    rw [show (-1 : ℝ) = -16 + 15 by norm_num, Real.exp_add, mul_comm (Real.exp (-16))]
    exact mul_le_mul_of_nonneg_right h15 (Real.exp_pos _).le
  by_cases hT_lt : T < Δ₀
  · let ε : ℝ := (4 * Real.sqrt (T : ℝ))⁻¹
    refine ⟨1, T, ε, le_rfl, hT, by simp, by simp [hV0.le], inv_pos.mpr (by positivity), ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
      simpa [ε] using inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * Real.sqrt (T : ℝ))
    · have hT32 : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (T : ℝ) / V :=
        (Real.rpow_le_rpow (by positivity) (Nat.lt_ceil.mp hT_lt).le (by norm_num)).trans_eq
          (by dsimp [y]; rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg T) hV0.le)]; norm_num)
      have hVT32 : V * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (T : ℝ) := by linarith [(le_div_iff₀ hV0).mp hT32]
      have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
      have hrate : V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3 / 2)]
        have hlhs : (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
            V * (T : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hV0.le,
            ← Real.rpow_mul (Nat.cast_nonneg T)]; norm_num
        have hVT12 : V * (T : ℝ) ^ ((1 : ℝ) / 2) ≤ V * (T : ℝ) ^ ((3 : ℝ) / 2) / (T : ℝ) := by
          rw [le_div_iff₀ hTpos, mul_assoc, ← Real.rpow_add_one hTpos.ne']; norm_num
        rw [hlhs, Real.one_rpow]; exact hVT12.trans ((div_le_one hTpos).mpr hVT32)
      have hεsq : ε ^ 2 = (16 * (T : ℝ))⁻¹ := by
        dsimp [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hTpos.le]; norm_num
      have hexp_le : ((T - 1 : ℕ) : ℝ) * 16 * ε ^ 2 ≤ 1 := by
        rw [hεsq]; have hsub : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
        calc ((T - 1 : ℕ) : ℝ) * 16 * (16 * (T : ℝ))⁻¹
          _ ≤ (T : ℝ) * 16 * (16 * (T : ℝ))⁻¹ := by gcongr
          _ = 1 := by field_simp [hTpos.ne']
      have hexp := (hexp_15 2 (by norm_num)).trans (Real.exp_le_exp.mpr (neg_le_neg hexp_le))
      have hmain : (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 = 1 / 256 := by
        rw [hεsq]; field_simp [hTpos.ne']; norm_num
      rw [hmain]
      calc (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)
        _ = (Real.exp (-16) / 128) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ (Real.exp (-16) / 128) * 1 := by gcongr
        _ = (1 / 256 : ℝ) * (2 * Real.exp (-16)) := by ring
        _ ≤ (1 / 256 : ℝ) * Real.exp (-(((T - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) := by gcongr
  · let K : ℕ := (T + Δ₀ - 1) / Δ₀; let ε : ℝ := (4 * Real.sqrt (Δ₀ : ℝ))⁻¹
    have hK : 1 ≤ K := Nat.div_pos (by omega) hΔ₀
    have hT_le_KΔ : T ≤ K * Δ₀ := by
      have hlt : T + Δ₀ - 1 < K * Δ₀ + Δ₀ := by
        rw [mul_comm K Δ₀]; simpa [K, Nat.mul_succ] using Nat.lt_mul_div_succ (T + Δ₀ - 1) hΔ₀
      by_contra hlt'; have h1 : K * Δ₀ + 1 ≤ T := Nat.succ_le_of_lt (not_le.mp hlt'); omega
    have hKm1_lt : (K - 1) * Δ₀ < T := by
      have hmul : K * Δ₀ ≤ (T + Δ₀ - 1 : ℕ) := Nat.div_mul_le_self (T + Δ₀ - 1) Δ₀
      have hKmul : K * Δ₀ = (K - 1) * Δ₀ + Δ₀ := by
        calc K * Δ₀ = ((K - 1) + 1) * Δ₀ := by rw [Nat.sub_add_cancel hK]
          _ = (K - 1) * Δ₀ + Δ₀ := by ring
      omega
    have hΔ₀_pos : (0 : ℝ) < (Δ₀ : ℝ) := by positivity
    have hsΔ : 0 < Real.sqrt (Δ₀ : ℝ) := Real.sqrt_pos.mpr hΔ₀_pos
    have htv : ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V := by
      rw [show 4 * ε = (Real.sqrt (Δ₀ : ℝ))⁻¹ by dsimp [ε]; field_simp [hsΔ.ne']]
      have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ (T : ℝ) / (Δ₀ : ℝ) := by
        rw [le_div_iff₀ hΔ₀_pos]; exact_mod_cast hKm1_lt.le
      have hcub : ((T : ℝ) / V) ^ 2 ≤ ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) ^ 2 := by
        have hy3 : y ^ 3 = ((T : ℝ) / V) ^ 2 := by
          dsimp [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg T) hV0.le)]
          norm_num
        have hΔ3 : ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) ^ 2 = (Δ₀ : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt hΔ₀_pos.le]; ring
        rw [← hy3, hΔ3]; exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil y) 3
      have hTV_le := le_of_sq_le_sq hcub (by positivity)
      have hT_le_VΔ : (T : ℝ) ≤ V * ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) := by
        linarith [(div_le_iff₀ hV0).mp hTV_le]
      calc ((K - 1 : ℕ) : ℝ) * (Real.sqrt (Δ₀ : ℝ))⁻¹
        _ ≤ ((T : ℝ) / (Δ₀ : ℝ)) * (Real.sqrt (Δ₀ : ℝ))⁻¹ := by gcongr
        _ = (T : ℝ) / ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) := by field_simp [hΔ₀_pos.ne', hsΔ.ne']
        _ ≤ V := (div_le_iff₀ (by positivity)).mpr hT_le_VΔ
    refine ⟨K, Δ₀, ε, hK, hΔ₀, hT_le_KΔ, htv, inv_pos.mpr (by positivity), ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.sqrt (Δ₀ : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hΔ₀)
      simpa [ε] using inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * Real.sqrt (Δ₀ : ℝ))
    · have hεsq : ε ^ 2 = (16 * (Δ₀ : ℝ))⁻¹ := by
        dsimp [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hΔ₀_pos.le]; norm_num
      have hexp_le : ((Δ₀ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 ≤ 1 := by
        rw [hεsq]; have hsub : ((Δ₀ - 1 : ℕ) : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast Nat.sub_le Δ₀ 1
        calc ((Δ₀ - 1 : ℕ) : ℝ) * 16 * (16 * (Δ₀ : ℝ))⁻¹
          _ ≤ (Δ₀ : ℝ) * 16 * (16 * (Δ₀ : ℝ))⁻¹ := by gcongr
          _ = 1 := by field_simp [hΔ₀_pos.ne']
      have hexp := (hexp_15 4 le_rfl).trans (Real.exp_le_exp.mpr (neg_le_neg hexp_le))
      have hΔ_lt : (Δ₀ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
      have hΔ_le2y : (Δ₀ : ℝ) ≤ 2 * y := by linarith
      have hrate : (1 / 512 : ℝ) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) ≤
          (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 := by
        rw [hεsq]
        have heq_rhs : (1 / 16 : ℝ) * (T : ℝ) * (16 * (Δ₀ : ℝ))⁻¹ = (T : ℝ) / (256 * (Δ₀ : ℝ)) := by
          field_simp [hΔ₀_pos.ne']; ring
        rw [heq_rhs, le_div_iff₀ (by positivity)]
        have hVT_eq : V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) * (2 * y) = 2 * (T : ℝ) := by
          dsimp [y]; rw [Real.div_rpow (Nat.cast_nonneg T) hV0.le]
          have hTadd : (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) = (T : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
          field_simp [(Real.rpow_pos_of_pos hV0 _).ne']; linarith
        calc (1 / 512 : ℝ) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) * (256 * (Δ₀ : ℝ))
          _ = (1 / 2 : ℝ) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) * (Δ₀ : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) * (2 * y)) := by gcongr
          _ = (T : ℝ) := by rw [hVT_eq]; ring
      calc (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)
        _ = (1 / 512 : ℝ) * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) * (4 * Real.exp (-16)) :=
            by ring
        _ ≤ (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ₀ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) :=
            mul_le_mul hrate hexp (by positivity) (by positivity)

/-- **Theorem (`\label{thm:lb-str}`, part 1)**: minimax dynamic regret lower bound
`(1 / (400 * π^2)) * S * log(T / (8 * S))` over continuous-CDF demand instances on `[0, 1]`
satisfying `1/2`-global minimal separation and switch-number budget `S` (`1 ≤ T`) at
`h = b = 1`, `xBar = 1`, `α = 1/2`. -/
theorem thm_lb_str_switch {T S : ℕ} (hT : 1 ≤ T) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceS T 1 (1 / 2) S G},
        expectedDynamicRegret 1 1 1 T π G.1 := by
  by_cases hS8 : 1 ≤ S ∧ 8 * S ≤ T
  · obtain ⟨hS, h8S⟩ := hS8
    have _ := prob_lbCosPrior
    let P_S : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure
    have _ : IsProbabilityMeasure P_S := Measure.pi.instIsProbabilityMeasure _
    have hΔ : 1 ≤ T / S := Nat.div_pos (by omega) hS
    refine le_ciInf fun π ↦ ?_
    have hint : Integrable (fun θ : Fin S → ℝ ↦
        expectedDynamicRegret 1 1 1 T π (minSepCosBatchDist (T / S) S θ)) P_S := by
      simp_rw [expectedDynamicRegret_def]
      exact integrable_finsetSum Finset.univ fun t _ ↦ by
        simpa using (integrable_cosBatchPeriod (Δ := T / S) (Ω := Unit)
          (fun s _ h ↦ π.decide s h)
          (fun s ↦ (π.measurable_decide s).comp measurable_snd) t P_S
          (Measure.dirac ())).integral_prod_left
    have hsup_le :
        ∫ θ, expectedDynamicRegret 1 1 1 T π (minSepCosBatchDist (T / S) S θ) ∂P_S ≤
          ⨆ G : {G // IsMinSepInstanceS T 1 (1 / 2) S G},
            expectedDynamicRegret 1 1 1 T π G.1 :=
      (integral_mono hint (integrable_const _) fun θ ↦
        le_ciSup (bddAbove_regret_unit _ (minSepS_pairs T S) π)
          ⟨minSepCosBatchDist (T / S) S θ, minSepCosBatchDist_mem_S hΔ θ⟩).trans_eq
        (by simp [integral_const, probReal_univ])
    exact (vanTrees_cos_batch_lower_bound hS h8S π).trans hsup_le
  · refine (lb_str_switch_small (by omega)).trans (le_ciInf fun π ↦ le_ciSup_of_le
      (bddAbove_regret_unit _ (minSepS_pairs T S) π)
      ⟨minSepCosBatchDist T S (fun _ ↦ 0), minSepCosBatchDist_mem_S hT _⟩
      (regret_nonneg_unit _ _))

/-- Feasible `[0, 1]`-valued causal-policy variant of `thm_lb_str_switch`. -/
theorem thm_lb_str_switch_mem_Icc {T S : ℕ} (hT : 1 ≤ T) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc (0 : ℝ) 1},
        ⨆ G : {G // IsMinSepInstanceS T 1 (1 / 2) S G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 1 (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) :=
  mem_Icc_minimax_ge (IsMinSepInstanceS T 1 (1 / 2) S) (minSepS_pairs T S)
    ⟨minSepCosBatchDist T S (fun _ ↦ 0), minSepCosBatchDist_mem_S hT _⟩
    (thm_lb_str_switch hT)

/-- Randomized-policy corollary of `thm_lb_str_switch`. -/
theorem thm_lb_str_switch_rand {T S : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (1 / (400 * Real.pi ^ 2)) * (S : ℝ) * Real.log ((T : ℝ) / (8 * (S : ℝ))) ≤
      ⨆ G : {G // IsMinSepInstanceS T 1 (1 / 2) S G}, expectedDynamicRegretRand 1 1 1 T ρ G.1 := by
  have _ := ρ.isProb_seed
  by_cases hS8 : 1 ≤ S ∧ 8 * S ≤ T
  · obtain ⟨hS, h8S⟩ := hS8
    have _ := prob_lbCosPrior
    let P_S : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ lbCosPriorMeasure
    have _ : IsProbabilityMeasure P_S := Measure.pi.instIsProbabilityMeasure _
    have hΔ : 1 ≤ T / S := Nat.div_pos (by omega) hS
    have hint : Integrable (fun θ : Fin S → ℝ ↦
        expectedDynamicRegretRand 1 1 1 T ρ (minSepCosBatchDist (T / S) S θ)) P_S := by
      have hrew : ∀ θ, expectedDynamicRegretRand 1 1 1 T ρ (minSepCosBatchDist (T / S) S θ) =
          ∫ u, expectedDynamicRegret 1 1 1 T (ρ.fixSeed u)
            (minSepCosBatchDist (T / S) S θ) ∂ρ.seed := fun θ ↦
        expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
          (fun t _ ↦ (lbCosMeasure_props (cosBatchParam_mem (T / S) S θ t)).1)
          (fun t _ ↦ (lbCosMeasure_props (cosBatchParam_mem (T / S) S θ t)).2.1)
      simp_rw [hrew]
      have hj : Integrable (fun p : (Fin S → ℝ) × Ω ↦
          expectedDynamicRegret 1 1 1 T (ρ.fixSeed p.2) (minSepCosBatchDist (T / S) S p.1))
          (P_S.prod ρ.seed) := by
        simp_rw [expectedDynamicRegret_def]
        exact integrable_finsetSum Finset.univ fun t _ ↦
          integrable_cosBatchPeriod (Δ := T / S) ρ.decide ρ.measurable_decide t P_S ρ.seed
      exact hj.integral_prod_left
    have hsup_le :
        ∫ θ, expectedDynamicRegretRand 1 1 1 T ρ (minSepCosBatchDist (T / S) S θ) ∂P_S ≤
          ⨆ G : {G // IsMinSepInstanceS T 1 (1 / 2) S G},
            expectedDynamicRegretRand 1 1 1 T ρ G.1 :=
      (integral_mono hint (integrable_const _) fun θ ↦
        le_ciSup (bddAbove_regretRand_unit _ (minSepS_pairs T S) ρ)
          ⟨minSepCosBatchDist (T / S) S θ, minSepCosBatchDist_mem_S hΔ θ⟩).trans_eq
        (by simp [integral_const, probReal_univ])
    exact (vanTrees_cos_batch_lower_bound_rand hS h8S ρ).trans hsup_le
  · refine (lb_str_switch_small (by omega)).trans (le_ciSup_of_le
      (bddAbove_regretRand_unit _ (minSepS_pairs T S) ρ)
      ⟨minSepCosBatchDist T S (fun _ ↦ 0), minSepCosBatchDist_mem_S hT _⟩ ?_)
    have hG := minSepCosBatchDist_mem_S (T := T) (S := S) (Δ := T) hT (fun _ ↦ 0)
    rw [expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
      (fun t ht ↦ (hG.1.1 t ht).1) (fun t ht ↦ (hG.1.1 t ht).2.1)]
    exact integral_nonneg fun u ↦ regret_nonneg_unit _ _

/-- **Theorem (`\label{thm:lb-str}`, part 2)**: minimax dynamic regret lower bound
`(exp (-16) / 128) * V ^ (2/3) * T ^ (1/3)` over continuous-CDF demand instances on `[0, 1]`
satisfying `1/2`-global minimal separation and total-variation budget `V` (`1 ≤ T`, `0 ≤ V ≤ T`)
at `h = b = 1`, `xBar = 1`, `α = 1/2`. -/
theorem thm_lb_str_tv {T : ℕ} {V : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ)) :
    (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsMinSepInstanceV T 1 (1 / 2) V G},
        expectedDynamicRegret 1 1 1 T π G.1 := by
  rcases eq_or_lt_of_le hV0 with rfl | hV0'
  · rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact le_ciInf fun π ↦ le_ciSup_of_le (bddAbove_regret_unit _ (minSepV_pairs T 0) π)
      ⟨sinBatchDist T 0 (fun _ : Fin 1 ↦ true),
        sinBatchDist_mem_V hT (by omega) le_rfl (by simp) _⟩
      (regret_nonneg_unit _ _)
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, htv, hε0, hε1, hbound⟩ := lb_str_tv_params hT hV0' hVT
    refine le_ciInf fun π ↦ hbound.trans ((sin_batch_minimax_avg_lower_bound hΔ hTK hε0 hε1 π).trans
      (avg_le_ciSup_unit (IsMinSepInstanceV T 1 (1 / 2) V) (expectedDynamicRegret 1 1 1 T π)
        (bddAbove_regret_unit _ (minSepV_pairs T V) π)
        (sinBatchDist Δ ε) fun σ ↦ sinBatchDist_mem_V hΔ hTK hε0.le htv σ))

/-- Feasible `[0, 1]`-valued causal-policy variant of `thm_lb_str_tv`. -/
theorem thm_lb_str_tv_mem_Icc {T : ℕ} {V : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ)) :
    (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc (0 : ℝ) 1},
        ⨆ G : {G // IsMinSepInstanceV T 1 (1 / 2) V G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 1 (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) :=
  mem_Icc_minimax_ge (IsMinSepInstanceV T 1 (1 / 2) V) (minSepV_pairs T V)
    ⟨sinBatchDist T 0 (fun _ : Fin 1 ↦ true),
      sinBatchDist_mem_V hT (by omega) le_rfl (by simp [hV0]) _⟩
    (thm_lb_str_tv hT hV0 hVT)

/-- Randomized-policy corollary of `thm_lb_str_tv`. -/
theorem thm_lb_str_tv_rand {T : ℕ} {V : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (Real.exp (-16) / 128) * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤
      ⨆ G : {G // IsMinSepInstanceV T 1 (1 / 2) V G},
        expectedDynamicRegretRand 1 1 1 T ρ G.1 := by
  rcases eq_or_lt_of_le hV0 with rfl | hV0'
  · rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    have hG := sinBatchDist_mem_V (T := T) (K := 1) (Δ := T) hT (by omega) (V := 0) le_rfl
      (by simp) (fun _ : Fin 1 ↦ true)
    refine le_ciSup_of_le (bddAbove_regretRand_unit _ (minSepV_pairs T 0) ρ) ⟨_, hG⟩ ?_
    have _ := ρ.isProb_seed
    rw [expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
      (fun t ht ↦ (hG.1.1 t ht).1) (fun t ht ↦ (hG.1.1 t ht).2.1)]
    exact integral_nonneg fun u ↦ regret_nonneg_unit _ _
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, htv, hε0, hε1, hbound⟩ := lb_str_tv_params hT hV0' hVT
    exact hbound.trans ((sin_batch_minimax_avg_lower_bound_rand hΔ hTK hε0 hε1 ρ).trans
      (avg_le_ciSup_unit (IsMinSepInstanceV T 1 (1 / 2) V) (expectedDynamicRegretRand 1 1 1 T ρ)
        (bddAbove_regretRand_unit _ (minSepV_pairs T V) ρ)
        (sinBatchDist Δ ε) fun σ ↦ sinBatchDist_mem_V hΔ hTK hε0.le htv σ))

end MainTheorems

end Papers.arxiv_2509_18709

end
