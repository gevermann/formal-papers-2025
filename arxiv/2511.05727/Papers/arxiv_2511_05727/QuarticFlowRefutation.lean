module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_05727.Defs
public import Papers.arxiv_2511_05727.RefutationAndErrata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Quartic Characteristic Flows, Blowup Poles, and `t > 0` Refutations
  (`arXiv:2511.05727v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

1. **Finite-time blowup on `(a, ∞)` (`quarticRealChar_blowup_before_time`,
   `norm_claimedDynResolventCorr_tendsto_atTop_of_blowup`)**: for every `t > 0` and `a > 0`,
   there exist `z₀ > a` and `τ ∈ (0, t)` such that the exact quartic characteristic
   `quarticRealChar a z₀` blows up to `+∞` at time `τ < t`, creating a pole of
   `claimedDynResolventCorr` on `(a, ∞) ⊂ ℂ \ [-a, a]`.
2. **Local complex analytic quartic characteristic flow (`quarticLocalFlow`)**: solves
   `ζ 0 z = z`, `∂_t ζ = charVectorField (quarticQ a) a ζ`, and the autonomous transport
   identity `∂_t ζ = charVectorField (quarticQ a) a z * ∂_w ζ` near `t = 0` at every `x > a`.
3. **Unconditional `t > 0` quartic refutations of `Eqs. (3), (55)`** at the concrete
   `quartic_standing_hypotheses_inhabited` parameters `(β = 2, N = 2, a = quarticEdge,
   z = 2a, z' = 3a)` using `quarticLocalFlow quarticEdge`:
   - `claimedDynResolventCorr_quartic_symm_ne_eventually_pos`
   - `claimedDynResolventCorr_quartic_dual_pde_ne_eventually_pos`
   - `claimedDynResolventCorr_quartic_eq44_pde_ne_eventually_pos`

## Source correspondence

`mainNPB.tex` (v1, compiled lines 184–192, 405, 415–445, 485).
-/

public section

namespace Papers.arxiv_2511_05727

open Bornology Complex Filter Polynomial Set
open scoped Real Topology

private lemma ofReal_ne0_f {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr

private lemma ofReal_gt_notMem_Icc_f {a x : ℝ} (hx : a < x) :
    (x : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a := by
  rintro ⟨y, hy, hy_eq⟩
  have hre := congrArg Complex.re hy_eq
  simp only [Complex.ofReal_re] at hre
  linarith [hy.2]

private lemma ofReal_mul_notMem_Icc_f {a c : ℝ} (ha : 0 < a) (hc : 1 < c) :
    ((c * a : ℝ) : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a :=
  ofReal_gt_notMem_Icc_f (by nlinarith)

private lemma eval_quarticQ_f (a : ℝ) (w : ℂ) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval w = w ^ 2 + (a : ℂ) ^ 2 / 2 := by
  rw [quarticQ_def]
  simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]

private lemma quarticQ_ne_zero_of_gt_f {a x : ℝ} (ha : 0 < a) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
  rw [eval_quarticQ_f]
  have hpos : 0 < x ^ 2 + a ^ 2 / 2 := by positivity
  exact_mod_cast hpos.ne'

/-! ### Part 1: Finite-Time Blowup on `(a, ∞)` and Singularities Off `[-a, a]` -/

/-- Auxiliary tanh-type variable `u(s) = √3 (r₀ e^{a^2 √3 s} - 1) / (r₀ e^{a^2 √3 s} + 1)`
solving `du/ds = (a^2 / 2)(3 - u^2)` on `(0, 1)` for `z₀ > a`. -/
noncomputable def quarticCharU (a z₀ s : ℝ) : ℝ :=
  let u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  let r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  let e := r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * s)
  Real.sqrt 3 * (e - 1) / (e + 1)

theorem quarticCharU_def (a z₀ s : ℝ) :
    quarticCharU a z₀ s =
      let u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
      let r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
      let e := r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * s)
      Real.sqrt 3 * (e - 1) / (e + 1) :=
  (rfl)

/-- Finite blowup time `T_*(z₀) = (a^2 √3)⁻¹ log(((√3+1)/(√3-1)) / r₀)` at which
`quarticRealChar a z₀ s → +∞` (`quarticCharU a z₀ s → 1`). -/
noncomputable def quarticBlowupTime (a z₀ : ℝ) : ℝ :=
  let u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  let r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  (a ^ 2 * Real.sqrt 3)⁻¹ * Real.log (((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / r₀)

theorem quarticBlowupTime_def (a z₀ : ℝ) :
    quarticBlowupTime a z₀ =
      let u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
      let r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
      (a ^ 2 * Real.sqrt 3)⁻¹ * Real.log (((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / r₀) :=
  (rfl)

/-- Exact closed-form real quartic characteristic `ζ(s) = a / √(1 - u(s)^2)` on `(a, ∞)`. -/
noncomputable def quarticRealChar (a z₀ s : ℝ) : ℝ :=
  a / Real.sqrt (1 - quarticCharU a z₀ s ^ 2)

theorem quarticRealChar_def (a z₀ s : ℝ) :
    quarticRealChar a z₀ s = a / Real.sqrt (1 - quarticCharU a z₀ s ^ 2) :=
  (rfl)

private lemma quartic_u₀_bounds {a z₀ : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    0 < Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀ ∧ Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀ < 1 := by
  have hzpos : 0 < z₀ := ha.trans hz₀
  have hdiff : 0 < z₀ ^ 2 - a ^ 2 := by nlinarith
  refine ⟨div_pos (Real.sqrt_pos.mpr hdiff) hzpos, ?_⟩
  rw [div_lt_one hzpos, Real.sqrt_lt' hzpos]
  nlinarith

private lemma quartic_r₀_bounds {u₀ : ℝ} (hu0 : 0 < u₀) (hu1 : u₀ < 1) :
    1 < (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀) ∧
      (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀) < (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1) := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden1 : 0 < Real.sqrt 3 - u₀ := by linarith
  have hden2 : 0 < Real.sqrt 3 - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [one_lt_div hden1]; linarith
  · rw [div_lt_div_iff₀ hden1 hden2]; nlinarith

theorem quarticBlowupTime_pos {a z₀ : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    0 < quarticBlowupTime a z₀ := by
  rw [quarticBlowupTime_def]
  dsimp only
  obtain ⟨hu0, hu1⟩ := quartic_u₀_bounds ha hz₀
  obtain ⟨hr1, hr2⟩ := quartic_r₀_bounds hu0 hu1
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlog : 0 < Real.log (((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) /
      ((Real.sqrt 3 + Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀) /
        (Real.sqrt 3 - Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀))) :=
    Real.log_pos ((one_lt_div (zero_lt_one.trans hr1)).mpr hr2)
  exact mul_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos ha) h3)) hlog

theorem quarticCharU_zero {a z₀ : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    quarticCharU a z₀ 0 = Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀ := by
  rw [quarticCharU_def]
  dsimp only
  set u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  obtain ⟨_, hu1⟩ := quartic_u₀_bounds ha hz₀
  have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden : Real.sqrt 3 - u₀ ≠ 0 := by linarith
  have hrp : (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀) + 1 ≠ 0 := by
    have hpos_r₀ : 0 < (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀) :=
      div_pos (by linarith [quartic_u₀_bounds ha hz₀ |>.1, h3]) (by linarith)
    linarith
  rw [mul_zero, Real.exp_zero, mul_one]
  field_simp [hden, hrp]
  ring

theorem quarticRealChar_zero {a z₀ : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    quarticRealChar a z₀ 0 = z₀ := by
  rw [quarticRealChar_def, quarticCharU_zero ha hz₀]
  have hzpos : 0 < z₀ := ha.trans hz₀
  have hdiff : 0 ≤ z₀ ^ 2 - a ^ 2 := by nlinarith
  rw [div_pow, Real.sq_sqrt hdiff, one_sub_div (pow_ne_zero 2 hzpos.ne'),
    show z₀ ^ 2 - (z₀ ^ 2 - a ^ 2) = a ^ 2 by ring,
    Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq hzpos.le]
  field_simp [ha.ne', hzpos.ne']

theorem quarticCharU_mem_Ioo {a z₀ s : ℝ} (ha : 0 < a) (hz₀ : a < z₀)
    (hs0 : 0 ≤ s) (hs1 : s < quarticBlowupTime a z₀) :
    quarticCharU a z₀ s ∈ Set.Ioo 0 1 := by
  rw [quarticCharU_def]
  dsimp only
  obtain ⟨hu0, hu1⟩ := quartic_u₀_bounds ha hz₀
  obtain ⟨hr1, hr2⟩ := quartic_r₀_bounds hu0 hu1
  have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3pos : 0 < Real.sqrt 3 := by linarith
  set u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  set r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  set e := r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * s)
  have he_gt_1 : 1 < e := by
    have hexp : 1 ≤ Real.exp (a ^ 2 * Real.sqrt 3 * s) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (sq_nonneg a) h3pos.le) hs0)
    nlinarith
  have he_lt : e < (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1) := by
    rw [quarticBlowupTime_def] at hs1
    dsimp only at hs1
    have hκ : 0 < a ^ 2 * Real.sqrt 3 := mul_pos (sq_pos_of_pos ha) h3pos
    have hmul : a ^ 2 * Real.sqrt 3 * s <
        Real.log (((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / r₀) := by
      have := mul_lt_mul_of_pos_left hs1 hκ
      rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at this
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos (div_pos (by linarith) (by linarith)) (by linarith))] at hexp
    have := mul_lt_mul_of_pos_left hexp (by linarith : 0 < r₀)
    rwa [mul_div_cancel₀ _ (by linarith)] at this
  refine ⟨div_pos (mul_pos h3pos (by linarith)) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  have hsub : 0 < Real.sqrt 3 - 1 := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [lt_div_iff₀ hsub] at he_lt
  nlinarith

private lemma hasDerivAt_sqrt3_tanh {r₀ κ : ℝ} (hr₀ : 0 < r₀) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * (r₀ * Real.exp (κ * t) - 1) /
        (r₀ * Real.exp (κ * t) + 1))
      ((κ / (2 * Real.sqrt 3)) *
        (3 - (Real.sqrt 3 * (r₀ * Real.exp (κ * s) - 1) / (r₀ * Real.exp (κ * s) + 1)) ^ 2))
      s := by
  set E := fun t : ℝ ↦ r₀ * Real.exp (κ * t)
  have hE : ∀ t, HasDerivAt E (r₀ * (κ * Real.exp (κ * t))) t := fun t ↦ by
    have hd := (((hasDerivAt_id' t).const_mul κ).exp).const_mul r₀
    simpa [E, mul_comm] using hd.congr_deriv (by ring)
  have hden : E s + 1 ≠ 0 := by
    have : 0 < E s := mul_pos hr₀ (Real.exp_pos _)
    linarith
  have hd_num := ((hE s).sub_const 1).const_mul (Real.sqrt 3)
  have hd_den := (hE s).add_const 1
  refine (hd_num.div hd_den hden).congr_deriv ?_
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hden, h3ne]
  dsimp only [E]
  rw [hsq3]
  ring

theorem hasDerivAt_quarticCharU {a z₀ s : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    HasDerivAt (quarticCharU a z₀) ((a ^ 2 / 2) * (3 - quarticCharU a z₀ s ^ 2)) s := by
  obtain ⟨hu0, hu1⟩ := quartic_u₀_bounds ha hz₀
  obtain ⟨hr1, _⟩ := quartic_r₀_bounds hu0 hu1
  set u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  set r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  have hr₀ : 0 < r₀ := by linarith
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hκ_eq : a ^ 2 * Real.sqrt 3 / (2 * Real.sqrt 3) = a ^ 2 / 2 := by
    field_simp [h3ne]
  have hd := hasDerivAt_sqrt3_tanh hr₀ (κ := a ^ 2 * Real.sqrt 3) s
  rw [hκ_eq] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (quarticCharU_def a z₀ t).symm)

private lemma hasDerivAt_quarticRealChar_of_mem_Ioo {a z₀ s : ℝ} (ha : 0 < a) (hz₀ : a < z₀)
    (hu : quarticCharU a z₀ s ∈ Set.Ioo 0 1) :
    a < quarticRealChar a z₀ s ∧
      HasDerivAt (fun t : ℝ ↦ (quarticRealChar a z₀ t : ℂ))
        (charVectorField (quarticQ a) a (quarticRealChar a z₀ s : ℂ)) s := by
  set u := quarticCharU a z₀ s
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hz_gt : a < quarticRealChar a z₀ s := by
    rw [quarticRealChar_def, lt_div_iff₀ (Real.sqrt_pos.mpr h1u)]
    have hlt : Real.sqrt (1 - u ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith [hu.1, hu.2]
    nlinarith
  refine ⟨hz_gt, ?_⟩
  have hdu := hasDerivAt_quarticCharU ha hz₀ (s := s)
  have hd_rad : HasDerivAt (fun t ↦ 1 - quarticCharU a z₀ t ^ 2)
      (-2 * u * ((a ^ 2 / 2) * (3 - u ^ 2))) s := by
    have hd := (hasDerivAt_const s (1 : ℝ)).sub (hdu.pow 2)
    refine hd.congr_deriv ?_
    ring
  have hd_sqrt := hd_rad.sqrt h1u.ne'
  have hd_real : HasDerivAt (quarticRealChar a z₀)
      ((quarticRealChar a z₀ s ^ 2 + a ^ 2 / 2) * Real.sqrt (quarticRealChar a z₀ s ^ 2 - a ^ 2))
      s := by
    have hd_div := ((hasDerivAt_const s a).div hd_sqrt
      (Real.sqrt_pos.mpr h1u).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (quarticRealChar_def a z₀ t).symm)
    refine hd_div.congr_deriv ?_
    have hsq_rad : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have hsq_ζ : quarticRealChar a z₀ s ^ 2 - a ^ 2 = a ^ 2 * u ^ 2 / (1 - u ^ 2) := by
      rw [quarticRealChar_def, div_pow, hsq_rad]; field_simp [h1u.ne']; ring
    have hrt_ζ : Real.sqrt (quarticRealChar a z₀ s ^ 2 - a ^ 2) =
        a * u / Real.sqrt (1 - u ^ 2) := by
      rw [hsq_ζ, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq ha.le, Real.sqrt_sq hu.1.le]
    change (0 * Real.sqrt (1 - u ^ 2) - a * (-2 * u * (a ^ 2 / 2 * (3 - u ^ 2)) /
      (2 * Real.sqrt (1 - u ^ 2)))) / Real.sqrt (1 - u ^ 2) ^ 2 = _
    rw [hrt_ζ, quarticRealChar_def]
    change _ = ((a / Real.sqrt (1 - u ^ 2)) ^ 2 + a ^ 2 / 2) * (a * u / Real.sqrt (1 - u ^ 2))
    rw [div_pow, hsq_rad]
    field_simp [h1u.ne', (Real.sqrt_pos.mpr h1u).ne']
    rw [hsq_rad]; ring
  have hd_c := hd_real.ofReal_comp
  refine hd_c.congr_deriv ?_
  rw [charVectorField_def, eval_quarticQ_f, cutSqrt_ofReal_gt ha hz_gt]
  push_cast
  ring

theorem hasDerivAt_quarticRealChar {a z₀ s : ℝ} (ha : 0 < a) (hz₀ : a < z₀)
    (hs0 : 0 ≤ s) (hs1 : s < quarticBlowupTime a z₀) :
    a < quarticRealChar a z₀ s ∧
      HasDerivAt (fun t : ℝ ↦ (quarticRealChar a z₀ t : ℂ))
        (charVectorField (quarticQ a) a (quarticRealChar a z₀ s : ℂ)) s :=
  hasDerivAt_quarticRealChar_of_mem_Ioo ha hz₀ (quarticCharU_mem_Ioo ha hz₀ hs0 hs1)

theorem quarticRealChar_tendsto_atTop {a z₀ : ℝ} (ha : 0 < a) (hz₀ : a < z₀) :
    Tendsto (quarticRealChar a z₀) (𝓝[<] quarticBlowupTime a z₀) atTop := by
  obtain ⟨hu0, hu1⟩ := quartic_u₀_bounds ha hz₀
  obtain ⟨hr1, _⟩ := quartic_r₀_bounds hu0 hu1
  have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3pos : 0 < Real.sqrt 3 := by linarith
  have hκ : 0 < a ^ 2 * Real.sqrt 3 := mul_pos (sq_pos_of_pos ha) h3pos
  set u₀ := Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀
  set r₀ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  set T := quarticBlowupTime a z₀
  have hT_pos : 0 < T := quarticBlowupTime_pos ha hz₀
  have hU_lim : Tendsto (quarticCharU a z₀) (𝓝[<] T) (𝓝 1) := by
    have hcont : Continuous (quarticCharU a z₀) := by
      rw [funext (quarticCharU_def a z₀)]
      refine (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub continuous_const)).div
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).add continuous_const) fun s ↦ ?_
      have : 0 < r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * s) := mul_pos (by linarith) (Real.exp_pos _)
      linarith
    have hval : quarticCharU a z₀ T = 1 := by
      rw [quarticCharU_def]
      dsimp only
      have hmul : a ^ 2 * Real.sqrt 3 * T =
          Real.log (((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / r₀) := by
        dsimp only [T]; rw [quarticBlowupTime_def]; dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
      rw [hmul, Real.exp_log (div_pos (div_pos (by linarith) (by linarith)) (by linarith)),
        mul_div_cancel₀ _ (by linarith)]
      have hsub : Real.sqrt 3 - 1 ≠ 0 := by linarith
      field_simp [hsub]
      ring
    exact hval ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hden_lim : Tendsto (fun s ↦ Real.sqrt (1 - quarticCharU a z₀ s ^ 2)) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hU_lim.pow 2)))
    · filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
      have hu := quarticCharU_mem_Ioo ha hz₀ hs.1.le hs.2
      exact Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
  rw [funext (quarticRealChar_def a z₀)]
  exact (tendsto_inv_nhdsGT_zero.comp hden_lim).const_mul_atTop ha |>.congr
    (fun s ↦ by simp [div_eq_mul_inv])

private lemma r₀_inv_u₀ {r : ℝ} (hr : 1 < r) :
    let u := Real.sqrt 3 * (r - 1) / (r + 1)
    (Real.sqrt 3 + u) / (Real.sqrt 3 - u) = r := by
  intro u
  have hr1 : r + 1 ≠ 0 := by linarith
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsub : Real.sqrt 3 - u ≠ 0 := by
    dsimp only [u]
    rw [sub_ne_zero, ne_comm]
    have hlt : Real.sqrt 3 * (r - 1) < Real.sqrt 3 * (r + 1) :=
      mul_lt_mul_of_pos_left (by linarith) h3pos
    exact ne_of_lt ((div_lt_iff₀ (by linarith)).mpr hlt)
  dsimp only [u]
  field_simp [hr1, hsub]
  ring

/-- For EVERY `t > 0` and `a > 0`, there exist a real initial point `z₀ ∈ (a, ∞)`
(`(z₀ : ℂ) ∉ [-a, a]`) and a finite blowup time `τ ∈ (0, t)` such that `quarticRealChar a z₀`
solves the quartic characteristic ODE `dζ/ds = charVectorField (quarticQ a) a ζ` on `[0, τ)`
and blows up to `+∞` as `s → τ⁻`. -/
theorem quarticRealChar_blowup_before_time {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ z₀ τ : ℝ, a < z₀ ∧ (z₀ : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      0 < τ ∧ τ < t ∧
      quarticRealChar a z₀ 0 = z₀ ∧
      (∀ s ∈ Set.Ico 0 τ, a < quarticRealChar a z₀ s ∧
        HasDerivAt (fun r : ℝ ↦ (quarticRealChar a z₀ r : ℂ))
          (charVectorField (quarticQ a) a (quarticRealChar a z₀ s : ℂ)) s) ∧
      Tendsto (quarticRealChar a z₀) (𝓝[<] τ) atTop := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3pos : 0 < Real.sqrt 3 := by linarith
  have hκ : 0 < a ^ 2 * Real.sqrt 3 := mul_pos (sq_pos_of_pos ha) h3pos
  set R_top := (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)
  have hR_top : 1 < R_top := by
    rw [one_lt_div (by linarith)]; linarith
  set τ := min (t / 2) ((2 * a ^ 2 * Real.sqrt 3)⁻¹ * Real.log R_top)
  have hτ_pos : 0 < τ := lt_min (half_pos ht)
    (mul_pos (inv_pos.mpr (by positivity)) (Real.log_pos hR_top))
  have hτ_lt_t : τ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hκτ : a ^ 2 * Real.sqrt 3 * τ < Real.log R_top := by
    have hle := min_le_right (t / 2) ((2 * a ^ 2 * Real.sqrt 3)⁻¹ * Real.log R_top)
    have h1 := mul_le_mul_of_nonneg_left hle hκ.le
    have hlog_pos : 0 < Real.log R_top := Real.log_pos hR_top
    calc a ^ 2 * Real.sqrt 3 * τ
        ≤ a ^ 2 * Real.sqrt 3 * ((2 * a ^ 2 * Real.sqrt 3)⁻¹ * Real.log R_top) := h1
      _ = Real.log R_top / 2 := by field_simp [hκ.ne']
      _ < Real.log R_top := half_lt_self hlog_pos
  set r₀_w := R_top * Real.exp (-(a ^ 2 * Real.sqrt 3 * τ))
  have hr₀_gt1 : 1 < r₀_w := by
    have hexp : R_top⁻¹ < Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) := by
      rw [Real.exp_neg, inv_lt_inv₀ (by linarith) (Real.exp_pos _),
        ← Real.exp_log (by linarith : 0 < R_top)]
      exact Real.exp_lt_exp.mpr hκτ
    have := mul_lt_mul_of_pos_left hexp (by linarith : 0 < R_top)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  have hr₀_lt : r₀_w < R_top := by
    have hexp : Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hκ hτ_pos))
    nlinarith
  set u₀ := Real.sqrt 3 * (r₀_w - 1) / (r₀_w + 1)
  have hu₀_pos : 0 < u₀ := div_pos (mul_pos h3pos (by linarith)) (by linarith)
  have hu₀_lt1 : u₀ < 1 := by
    rw [div_lt_one (by linarith)]
    have hr_exp : r₀_w * (Real.sqrt 3 - 1) < Real.sqrt 3 + 1 := by
      rwa [lt_div_iff₀ (by linarith)] at hr₀_lt
    nlinarith
  set z₀ := a / Real.sqrt (1 - u₀ ^ 2)
  have h1u₀ : 0 < 1 - u₀ ^ 2 := by nlinarith
  have hz₀_gt : a < z₀ := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr h1u₀)]
    have hlt : Real.sqrt (1 - u₀ ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    nlinarith
  have hu₀_eq : Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀ = u₀ := by
    have hsq_rad : Real.sqrt (1 - u₀ ^ 2) ^ 2 = 1 - u₀ ^ 2 := Real.sq_sqrt h1u₀.le
    have hsq : z₀ ^ 2 - a ^ 2 = a ^ 2 * u₀ ^ 2 / (1 - u₀ ^ 2) := by
      dsimp only [z₀]; rw [div_pow, hsq_rad]; field_simp [h1u₀.ne']; ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
      Real.sqrt_sq hu₀_pos.le]
    dsimp only [z₀]
    field_simp [ha.ne', (Real.sqrt_pos.mpr h1u₀).ne']
  have hr₀_eq : (Real.sqrt 3 + Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀) /
      (Real.sqrt 3 - Real.sqrt (z₀ ^ 2 - a ^ 2) / z₀) = r₀_w := by
    rw [hu₀_eq]
    exact r₀_inv_u₀ hr₀_gt1
  have hT_eq : quarticBlowupTime a z₀ = τ := by
    rw [quarticBlowupTime_def]
    dsimp only
    rw [hr₀_eq]
    have hdiv : R_top / r₀_w = Real.exp (a ^ 2 * Real.sqrt 3 * τ) := by
      dsimp only [r₀_w]
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos _).ne', (by linarith : R_top ≠ 0)]
    rw [hdiv, Real.log_exp]
    field_simp [hκ.ne']
  refine ⟨z₀, τ, hz₀_gt, ofReal_gt_notMem_Icc_f hz₀_gt, hτ_pos, hτ_lt_t,
    quarticRealChar_zero ha hz₀_gt, fun s hs ↦ hasDerivAt_quarticRealChar ha hz₀_gt hs.1
      (hT_eq ▸ hs.2), hT_eq ▸ quarticRealChar_tendsto_atTop ha hz₀_gt⟩

/-- As `ζ ∈ (a, ∞)` tends to `+∞`, `‖claimedDynResolventCorr (quarticQ a) β N a ζ z z'‖ → ∞`
for any fixed `z > a` and `z' ∉ [-a, a]`, showing finite-time characteristic blowup produces a
genuine pole singularity of `Γ_claimed` on `(a, ∞) ⊂ ℂ \ [-a, a]`. -/
theorem norm_claimedDynResolventCorr_tendsto_atTop_of_blowup {β N a z : ℝ} (hβ : 0 < β)
    (hN : 0 < N) (ha : 0 < a) (hz : a < z) {z' : ℂ}
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) :
    Tendsto (fun ζ : ℝ ↦ ‖claimedDynResolventCorr (quarticQ a) β N a (ζ : ℂ) (z : ℂ) z'‖)
      atTop atTop := by
  have hcz : cutSqrt a (z : ℂ) ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha (ofReal_gt_notMem_Icc_f hz)
  have hcz' : cutSqrt a z' ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  have hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval (z : ℂ) ≠ 0 :=
    quarticQ_ne_zero_of_gt_f ha
  let L : ℂ := -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (cutSqrt a z' - z') /
    (((quarticQ a).map (algebraMap ℝ ℂ)).eval (z : ℂ) * cutSqrt a (z : ℂ) * cutSqrt a z')
  have hL0 : L ≠ 0 := by
    have hsub0 : cutSqrt a z' - z' ≠ 0 := by
      intro h0
      have hsq : cutSqrt a z' ^ 2 = z' ^ 2 := by rw [sub_eq_zero.mp h0]
      rw [cutSqrt_sq ha.ne'] at hsq
      have ha0 : (a : ℂ) ^ 2 = 0 := by linear_combination -hsq
      exact ofReal_ne0_f ha.ne' (sq_eq_zero_iff.mp ha0)
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ofReal_ne0_f
      (mul_pos hβ (pow_pos hN 2)).ne'))) hsub0) (mul_ne_zero (mul_ne_zero hQz hcz) hcz')
  have hdiv_lim : Tendsto (fun ζ : ℝ ↦
      claimedDynResolventCorr (quarticQ a) β N a (ζ : ℂ) (z : ℂ) z' / (ζ : ℂ)) atTop (𝓝 L) := by
    have hofR : Tendsto (fun ζ : ℝ ↦ (ζ : ℂ)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    have hcs : Tendsto (fun ζ : ℝ ↦ cutSqrt a (ζ : ℂ) / (ζ : ℂ)) atTop (𝓝 1) :=
      (tendsto_cutSqrt_div_id_cobounded ha).comp hofR
    have hinv : Tendsto (fun ζ : ℝ ↦ (ζ : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp hofR
    have hQ : Tendsto (fun ζ : ℝ ↦
        ((quarticQ a).map (algebraMap ℝ ℂ)).eval (ζ : ℂ) / (ζ : ℂ) ^ 2) atTop (𝓝 1) := by
      have ht : Tendsto (fun ζ : ℝ ↦ 1 + ((a : ℂ) ^ 2 / 2) * ((ζ : ℂ)⁻¹ ^ 2)) atTop
          (𝓝 (1 + ((a : ℂ) ^ 2 / 2) * (0 ^ 2))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
      rw [zero_pow two_ne_zero, mul_zero, add_zero] at ht
      refine ht.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun ζ hζ ↦ ?_)
      dsimp only
      rw [eval_quarticQ_f]
      field_simp [ofReal_ne0_f hζ.ne']
    have h1 : Tendsto (fun ζ : ℝ ↦ (a : ℂ) ^ 2 / (ζ : ℂ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul ((a : ℂ) ^ 2)
    have hnum2 : Tendsto (fun ζ : ℝ ↦
        (a : ℂ) ^ 2 / (ζ : ℂ) - z' + (cutSqrt a (ζ : ℂ) / (ζ : ℂ)) * cutSqrt a z') atTop
        (𝓝 (0 - z' + 1 * cutSqrt a z')) :=
      (h1.sub tendsto_const_nhds).add (hcs.mul_const (cutSqrt a z'))
    have hden2 : Tendsto (fun ζ : ℝ ↦ (1 - z' * (ζ : ℂ)⁻¹) ^ 2) atTop (𝓝 ((1 - z' * 0) ^ 2)) :=
      (tendsto_const_nhds.sub (hinv.const_mul z')).pow 2
    have hcomb := (tendsto_const_nhds (x := -((β * N ^ 2 : ℝ) : ℂ)⁻¹).mul
      ((hQ.mul hnum2).div (tendsto_const_nhds.mul hden2) (by
        have h0 : (((quarticQ a).map (algebraMap ℝ ℂ)).eval (z : ℂ) * cutSqrt a (z : ℂ) *
            cutSqrt a z') * (1 - z' * 0) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hQz hcz) hcz') (by norm_num)
        exact h0)))
    have hlim_eq : -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        ((1 * (0 - z' + 1 * cutSqrt a z')) /
          (((quarticQ a).map (algebraMap ℝ ℂ)).eval (z : ℂ) * cutSqrt a (z : ℂ) * cutSqrt a z' *
            (1 - z' * 0) ^ 2)) = L := by
      dsimp only [L]
      field_simp [hQz, hcz, hcz']
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' (Eventually.mono (eventually_gt_atTop (max a ‖z'‖)) fun ζ hζ ↦ ?_)
    have hζ0 : (ζ : ℂ) ≠ 0 := ofReal_ne0_f (ha.trans (le_max_left a ‖z'‖ |>.trans_lt hζ)).ne'
    have hζz' : (ζ : ℂ) - z' ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(ζ : ℂ)‖ ≤ ‖z'‖ := by rw [h]
      rw [Complex.norm_real, Real.norm_of_nonneg (ha.trans ((le_max_left a ‖z'‖).trans_lt
        hζ)).le] at hn
      linarith [le_max_right a ‖z'‖]
    simp only [Pi.div_apply]
    rw [claimedDynResolventCorr_def]
    field_simp [hζ0, hζz', hQz, hcz, hcz']
  have hnorm_lim := hdiv_lim.norm
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  have hnorm_id : Tendsto (fun ζ : ℝ ↦ ‖(ζ : ℂ)‖) atTop atTop := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  refine (hnorm_lim.pos_mul_atTop hL_pos hnorm_id).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun ζ hζ ↦ ?_)
  dsimp only
  rw [← norm_mul, div_mul_cancel₀ _ (ofReal_ne0_f hζ.ne')]

/-! ### Part 2: Local Complex Quartic Characteristic Flow Witness (`quarticLocalFlow`) -/

/-- Complexified auxiliary tanh-type characteristic coordinate
`U(s, w) = √3 (E - 1) / (E + 1)` with `u₀(w) = cutSqrt a w / w` and
`r₀(w) = (√3 + u₀) / (√3 - u₀)`, `E = r₀ e^{a^2 √3 s}`. -/
noncomputable def quarticLocalU (a s : ℝ) (w : ℂ) : ℂ :=
  let u₀ := cutSqrt a w / w
  let r₀ := ((Real.sqrt 3 : ℂ) + u₀) / ((Real.sqrt 3 : ℂ) - u₀)
  let E := r₀ * Complex.exp ((a ^ 2 * Real.sqrt 3 * s : ℝ) : ℂ)
  (Real.sqrt 3 : ℂ) * (E - 1) / (E + 1)

theorem quarticLocalU_def (a s : ℝ) (w : ℂ) :
    quarticLocalU a s w =
      let u₀ := cutSqrt a w / w
      let r₀ := ((Real.sqrt 3 : ℂ) + u₀) / ((Real.sqrt 3 : ℂ) - u₀)
      let E := r₀ * Complex.exp ((a ^ 2 * Real.sqrt 3 * s : ℝ) : ℂ)
      (Real.sqrt 3 : ℂ) * (E - 1) / (E + 1) :=
  (rfl)

/-- Local complex analytic quartic characteristic flow
`ζ(s, w) = a * exp(-(1/2) log(1 - quarticLocalU a s w ^ 2))`, solving `ζ(0, x) = x`,
`∂_s ζ(s, x) = charVectorField (quarticQ a) a (ζ(s, x))`, and the autonomous transport
identity `∂_s ζ(s, x) = charVectorField (quarticQ a) a x * ∂_w ζ(s, w)|_{w=x}` for small `s`
at every `x > a > 0`. -/
noncomputable def quarticLocalFlow (a s : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) * Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - quarticLocalU a s w ^ 2))

theorem quarticLocalFlow_def (a s : ℝ) (w : ℂ) :
    quarticLocalFlow a s w =
      (a : ℂ) * Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - quarticLocalU a s w ^ 2)) :=
  (rfl)

theorem quarticLocalU_ofReal {a x : ℝ} (ha : 0 < a) (hx : a < x) (s : ℝ) :
    quarticLocalU a s (x : ℂ) = (quarticCharU a x s : ℂ) := by
  rw [quarticLocalU_def, quarticCharU_def, cutSqrt_ofReal_gt ha hx]
  dsimp only
  rw [← Complex.ofReal_exp]
  push_cast
  rfl

theorem quarticLocalFlow_ofReal_of_mem_Ioo {a x s : ℝ} (ha : 0 < a) (hx : a < x)
    (hs : quarticCharU a x s ∈ Set.Ioo 0 1) :
    quarticLocalFlow a s (x : ℂ) = (quarticRealChar a x s : ℂ) := by
  have h1u : 0 < 1 - quarticCharU a x s ^ 2 := by nlinarith [hs.1, hs.2]
  have hy2 : Real.sqrt (1 - quarticCharU a x s ^ 2) ^ 2 = 1 - quarticCharU a x s ^ 2 :=
    Real.sq_sqrt h1u.le
  have hlog : Real.log (1 - quarticCharU a x s ^ 2) =
      2 * Real.log (Real.sqrt (1 - quarticCharU a x s ^ 2)) := by
    rw [← hy2, Real.log_pow]
    norm_num
  have hexp_real : Real.exp (-(1 / 2) * Real.log (1 - quarticCharU a x s ^ 2)) =
      (Real.sqrt (1 - quarticCharU a x s ^ 2))⁻¹ := by
    rw [hlog, show -(1 / 2 : ℝ) * (2 * Real.log (Real.sqrt (1 - quarticCharU a x s ^ 2))) =
        -Real.log (Real.sqrt (1 - quarticCharU a x s ^ 2)) by ring,
      Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr h1u)]
  rw [quarticLocalFlow_def, quarticLocalU_ofReal ha hx s, quarticRealChar_def]
  rw [show (1 : ℂ) - (quarticCharU a x s : ℂ) ^ 2 = ((1 - quarticCharU a x s ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_log h1u.le,
    show -(1 / 2 : ℂ) * (Real.log (1 - quarticCharU a x s ^ 2) : ℂ) =
      ((-(1 / 2) * Real.log (1 - quarticCharU a x s ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, hexp_real, ← Complex.ofReal_mul, ← div_eq_mul_inv]

theorem quarticLocalFlow_eventually_mem_Ioo {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    ∀ᶠ s : ℝ in 𝓝 0, quarticCharU a x s ∈ Set.Ioo 0 1 :=
  (hasDerivAt_quarticCharU ha hx (s := 0)).continuousAt.eventually_mem
    (isOpen_Ioo.mem_nhds (quarticCharU_mem_Ioo ha hx le_rfl (quarticBlowupTime_pos ha hx)))

theorem quarticLocalFlow_zero {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    quarticLocalFlow a 0 (x : ℂ) = (x : ℂ) := by
  have h0 : quarticCharU a x 0 ∈ Set.Ioo 0 1 :=
    quarticCharU_mem_Ioo ha hx le_rfl (quarticBlowupTime_pos ha hx)
  rw [quarticLocalFlow_ofReal_of_mem_Ioo ha hx h0, quarticRealChar_zero ha hx]

theorem quarticLocalFlow_eventually_time_ode {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ ↦ quarticLocalFlow a s (x : ℂ))
        (charVectorField (quarticQ a) a (quarticLocalFlow a t (x : ℂ))) t := by
  refine (quarticLocalFlow_eventually_mem_Ioo ha hx).mono fun t ht ↦ ?_
  have hev : ∀ᶠ s : ℝ in 𝓝 t, quarticCharU a x s ∈ Set.Ioo 0 1 :=
    (hasDerivAt_quarticCharU ha hx (s := t)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  have heq : ∀ᶠ s : ℝ in 𝓝 t, quarticLocalFlow a s (x : ℂ) = (quarticRealChar a x s : ℂ) :=
    hev.mono fun s hs ↦ quarticLocalFlow_ofReal_of_mem_Ioo ha hx hs
  rw [quarticLocalFlow_ofReal_of_mem_Ioo ha hx ht]
  exact (hasDerivAt_quarticRealChar_of_mem_Ioo ha hx ht).2.congr_of_eventuallyEq heq

private lemma quarticLocalFlow_hasDerivAt_w_of_mem_Ioo {a x t : ℝ} (ha : 0 < a) (hx : a < x)
    (ht : quarticCharU a x t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun w : ℂ ↦ quarticLocalFlow a t w)
      (charVectorField (quarticQ a) a (quarticRealChar a x t : ℂ) /
        charVectorField (quarticQ a) a (x : ℂ)) (x : ℂ) := by
  have hxpos : 0 < x := ha.trans hx
  have hx_not : (x : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a := ofReal_gt_notMem_Icc_f hx
  have hxC0 : (x : ℂ) ≠ 0 := ofReal_ne0_f hxpos.ne'
  have hcz : cutSqrt a (x : ℂ) ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hx_not
  have hcs_x : cutSqrt a (x : ℂ) = (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) := cutSqrt_ofReal_gt ha hx
  obtain ⟨hu₀_pos, hu₀_lt1⟩ := quartic_u₀_bounds ha hx
  set u₀ : ℝ := Real.sqrt (x ^ 2 - a ^ 2) / x
  set r₀ : ℝ := (Real.sqrt 3 + u₀) / (Real.sqrt 3 - u₀)
  set expκ : ℝ := Real.exp (a ^ 2 * Real.sqrt 3 * t)
  set E : ℝ := r₀ * expκ
  set u : ℝ := Real.sqrt 3 * (E - 1) / (E + 1)
  set F : ℝ := quarticRealChar a x t
  have hu_eq : quarticCharU a x t = u := rfl
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr₀_pos : 0 < r₀ := div_pos (by linarith) (by linarith)
  have hE_pos : 0 < E := mul_pos hr₀_pos (Real.exp_pos _)
  have hE1_ne : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : E + 1 ≠ 0)
  have h3u₀_ne : (Real.sqrt 3 : ℂ) - (u₀ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : Real.sqrt 3 - u₀ ≠ 0)
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [ht.1, ht.2]
  have hslit : (1 : ℂ) - quarticLocalU a t (x : ℂ) ^ 2 ∈ Complex.slitPlane := by
    rw [quarticLocalU_ofReal ha hx t, Complex.mem_slitPlane_iff]
    left
    rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact h1u
  have hdu₀ : HasDerivAt (fun w : ℂ ↦ cutSqrt a w / w)
      ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * cutSqrt a (x : ℂ))) (x : ℂ) := by
    have hd := (hasDerivAt_cutSqrt_complex ha hx_not).div (hasDerivAt_id' (x : ℂ)) hxC0
    refine hd.congr_deriv ?_
    have hsq := cutSqrt_sq ha.ne' (x : ℂ)
    field_simp [hxC0, hcz]
    linear_combination -hsq
  have hu₀_at : cutSqrt a (x : ℂ) / (x : ℂ) = (u₀ : ℂ) := by
    rw [hcs_x]; push_cast [u₀]; rfl
  have hdr₀ : HasDerivAt (fun w : ℂ ↦
      ((Real.sqrt 3 : ℂ) + cutSqrt a w / w) / ((Real.sqrt 3 : ℂ) - cutSqrt a w / w))
      (2 * (Real.sqrt 3 : ℂ) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 *
        ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * cutSqrt a (x : ℂ)))) (x : ℂ) := by
    have hd := (((hasDerivAt_const (x : ℂ) (Real.sqrt 3 : ℂ)).fun_add hdu₀).fun_div
      ((hasDerivAt_const (x : ℂ) (Real.sqrt 3 : ℂ)).fun_sub hdu₀)
      (by rw [hu₀_at]; exact h3u₀_ne))
    refine hd.congr_deriv ?_
    rw [hu₀_at]
    field_simp [h3u₀_ne, hxC0, hcz]
    ring
  have hE_at : (((Real.sqrt 3 : ℂ) + cutSqrt a (x : ℂ) / (x : ℂ)) /
      ((Real.sqrt 3 : ℂ) - cutSqrt a (x : ℂ) / (x : ℂ))) *
      Complex.exp ((a ^ 2 * Real.sqrt 3 * t : ℝ) : ℂ) = (E : ℂ) := by
    rw [hu₀_at, ← Complex.ofReal_exp]
    push_cast [E, r₀, expκ]
    rfl
  have hdE : HasDerivAt (fun w : ℂ ↦
      (((Real.sqrt 3 : ℂ) + cutSqrt a w / w) / ((Real.sqrt 3 : ℂ) - cutSqrt a w / w)) *
        Complex.exp ((a ^ 2 * Real.sqrt 3 * t : ℝ) : ℂ))
      (2 * (Real.sqrt 3 : ℂ) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 *
        ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * cutSqrt a (x : ℂ))) * (expκ : ℂ)) (x : ℂ) := by
    have hexpκ_c : Complex.exp ((a ^ 2 * Real.sqrt 3 * t : ℝ) : ℂ) = (expκ : ℂ) := by
      rw [← Complex.ofReal_exp]
    exact hexpκ_c ▸ hdr₀.mul_const (Complex.exp ((a ^ 2 * Real.sqrt 3 * t : ℝ) : ℂ))
  have hdU : HasDerivAt (quarticLocalU a t)
      ((2 * (Real.sqrt 3 : ℂ) / ((E : ℂ) + 1) ^ 2) *
        (2 * (Real.sqrt 3 : ℂ) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 *
          ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * cutSqrt a (x : ℂ))) * (expκ : ℂ))) (x : ℂ) := by
    have hq := ((((hdE.fun_sub (hasDerivAt_const (x : ℂ) (1 : ℂ))).const_mul
      (Real.sqrt 3 : ℂ)).fun_div (hdE.fun_add (hasDerivAt_const (x : ℂ) (1 : ℂ)))
      (by rw [hE_at]; exact hE1_ne)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (quarticLocalU_def a t w).symm))
    refine hq.congr_deriv ?_
    rw [hE_at]
    field_simp [hE1_ne, h3u₀_ne, hxC0, hcz]
    ring
  set dU : ℂ := (2 * (Real.sqrt 3 : ℂ) / ((E : ℂ) + 1) ^ 2) *
    (2 * (Real.sqrt 3 : ℂ) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 *
      ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * cutSqrt a (x : ℂ))) * (expκ : ℂ))
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - quarticLocalU a t w ^ 2))
      (-(2 * (u : ℂ) * dU) / (1 - (u : ℂ) ^ 2)) (x : ℂ) := by
    have hd_arg : HasDerivAt (fun w : ℂ ↦ 1 - quarticLocalU a t w ^ 2)
        (-(2 * (u : ℂ) * dU)) (x : ℂ) := by
      have hd := (hasDerivAt_const (x : ℂ) (1 : ℂ)).sub (hdU.pow 2)
      refine hd.congr_deriv ?_
      rw [quarticLocalU_ofReal ha hx t, hu_eq]
      ring
    have hcl := (Complex.hasDerivAt_log hslit).comp (x : ℂ) hd_arg
    refine hcl.congr_deriv ?_
    rw [quarticLocalU_ofReal ha hx t, hu_eq]
    ring
  have hd_exp := (hd_log.const_mul (-(1 / 2 : ℂ))).cexp.const_mul (a : ℂ)
  have hflow_at : quarticLocalFlow a t (x : ℂ) = (F : ℂ) :=
    quarticLocalFlow_ofReal_of_mem_Ioo ha hx ht
  have hd_flow : HasDerivAt (fun w : ℂ ↦ quarticLocalFlow a t w)
      ((F : ℂ) * (-(1 / 2 : ℂ) * (-(2 * (u : ℂ) * dU) / (1 - (u : ℂ) ^ 2)))) (x : ℂ) := by
    refine hd_exp.congr_deriv ?_
    have hmul : (a : ℂ) * (Complex.exp (-(1 / 2 : ℂ) *
        Complex.log (1 - quarticLocalU a t (x : ℂ) ^ 2)) *
        (-(1 / 2 : ℂ) * (-(2 * (u : ℂ) * dU) / (1 - (u : ℂ) ^ 2)))) =
        quarticLocalFlow a t (x : ℂ) *
          (-(1 / 2 : ℂ) * (-(2 * (u : ℂ) * dU) / (1 - (u : ℂ) ^ 2))) := by
      rw [quarticLocalFlow_def]; ring
    rw [hmul, hflow_at]
  refine hd_flow.congr_deriv ?_
  have hF_gt : a < F := (hasDerivAt_quarticRealChar_of_mem_Ioo ha hx ht).1
  have hcut_F : cutSqrt a (F : ℂ) = (F : ℂ) * (u : ℂ) := by
    have hsq_rad : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have hsq_F : F ^ 2 - a ^ 2 = a ^ 2 * u ^ 2 / (1 - u ^ 2) := by
      dsimp only [F]; rw [quarticRealChar_def, hu_eq, div_pow, hsq_rad]; field_simp [h1u.ne']; ring
    have hrt_F : Real.sqrt (F ^ 2 - a ^ 2) = F * u := by
      have hu_nn : 0 ≤ u := ht.1.le
      dsimp only [F]
      rw [hsq_F, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq ha.le, Real.sqrt_sq hu_nn, quarticRealChar_def, hu_eq]
      ring
    rw [cutSqrt_ofReal_gt ha hF_gt, hrt_F]
    push_cast; rfl
  have hvx0 : charVectorField (quarticQ a) a (x : ℂ) ≠ 0 := by
    rw [charVectorField_def]; exact mul_ne_zero (quarticQ_ne_zero_of_gt_f ha) hcz
  have hsq3_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hx_rad : (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) = (x : ℂ) * (u₀ : ℂ) := by
    have hmul_u₀ : x * u₀ = Real.sqrt (x ^ 2 - a ^ 2) := mul_div_cancel₀ _ hxpos.ne'
    exact_mod_cast hmul_u₀.symm
  have hx_sq : (u₀ : ℂ) ^ 2 * (x : ℂ) ^ 2 = (x : ℂ) ^ 2 - (a : ℂ) ^ 2 := by
    rw [← mul_pow, mul_comm (u₀ : ℂ), ← hx_rad, ← hcs_x, cutSqrt_sq ha.ne']
  have hF_sq : (F : ℂ) ^ 2 * (1 - (u : ℂ) ^ 2) = (a : ℂ) ^ 2 := by
    have hsq_rad : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (by
      dsimp only [F]; rw [quarticRealChar_def, hu_eq, div_pow, hsq_rad]
      field_simp [h1u.ne'] : F ^ 2 * (1 - u ^ 2) = a ^ 2)
    push_cast at h ⊢; exact h
  have h1uC : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1u.ne'
  have hr₀C : (r₀ : ℂ) = ((Real.sqrt 3 : ℂ) + (u₀ : ℂ)) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) := by
    push_cast [r₀]; rfl
  have hE_eq : (E : ℂ) = (r₀ : ℂ) * (expκ : ℂ) := by push_cast [E]; rfl
  have hu_eqC : (u : ℂ) = (Real.sqrt 3 : ℂ) * ((E : ℂ) - 1) / ((E : ℂ) + 1) := by
    push_cast [u]; rfl
  have h_key1 : ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) * ((Real.sqrt 3 : ℂ) + (u₀ : ℂ)) * (x : ℂ) ^ 2 =
      2 * ((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) := by
    linear_combination (x : ℂ) ^ 2 * hsq3_c - hx_sq
  have h_key2 : 3 - (u : ℂ) ^ 2 = 12 * (E : ℂ) / ((E : ℂ) + 1) ^ 2 := by
    rw [hu_eqC]
    field_simp [hE1_ne]
    linear_combination -((E : ℂ) - 1) ^ 2 * hsq3_c
  have hQ_x_ne : ((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) ≠ 0 := by
    have h := quarticQ_ne_zero_of_gt_f (x := x) ha
    rwa [eval_quarticQ_f] at h
  have hr₀C_ne : (r₀ : ℂ) ≠ 0 := ofReal_ne0_f hr₀_pos.ne'
  have hden_r : ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 * (r₀ : ℂ) =
      ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) * ((Real.sqrt 3 : ℂ) + (u₀ : ℂ)) := by
    rw [hr₀C]
    field_simp [h3u₀_ne]
  have hhalf : ((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) / (2 * ((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2)) =
      1 / 2 := by
    rw [mul_comm (2 : ℂ), div_mul_eq_div_div, div_self hQ_x_ne, one_div]
  have hs_ne : (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) ≠ 0 := hcs_x ▸ hcz
  have h_dU_simp : dU * (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ)) =
      (3 - (u : ℂ) ^ 2) * (a : ℂ) ^ 2 / 2 := by
    have hexp_div : (expκ : ℂ) = (E : ℂ) / (r₀ : ℂ) := by
      rw [hE_eq, mul_div_cancel_left₀ _ hr₀C_ne]
    dsimp only [dU]
    rw [hcs_x, hexp_div]
    calc (2 * (Real.sqrt 3 : ℂ) / ((E : ℂ) + 1) ^ 2) *
          (2 * (Real.sqrt 3 : ℂ) / ((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 *
            ((a : ℂ) ^ 2 / ((x : ℂ) ^ 2 * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ))) *
            ((E : ℂ) / (r₀ : ℂ))) *
          (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ))
        = (4 * (Real.sqrt 3 : ℂ) ^ 2 * (E : ℂ) / ((E : ℂ) + 1) ^ 2) * (a : ℂ) ^ 2 *
            (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) /
              ((((Real.sqrt 3 : ℂ) - (u₀ : ℂ)) ^ 2 * (r₀ : ℂ)) * (x : ℂ) ^ 2)) *
            ((Real.sqrt (x ^ 2 - a ^ 2) : ℂ) / (Real.sqrt (x ^ 2 - a ^ 2) : ℂ)) := by
          field_simp [hE1_ne, h3u₀_ne, hr₀C_ne, hxC0, hs_ne]
          ring
      _ = (12 * (E : ℂ) / ((E : ℂ) + 1) ^ 2) * (a : ℂ) ^ 2 *
            (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) / (2 * ((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2))) * 1 := by
          rw [hsq3_c, hden_r, h_key1, div_self hs_ne]
          ring
      _ = (3 - (u : ℂ) ^ 2) * (a : ℂ) ^ 2 / 2 := by
          rw [← h_key2, hhalf]
          ring
  rw [eq_div_iff hvx0, charVectorField_def, charVectorField_def, eval_quarticQ_f, eval_quarticQ_f,
    hcut_F, hcs_x]
  calc (F : ℂ) * (-(1 / 2 : ℂ) * (-(2 * (u : ℂ) * dU) / (1 - (u : ℂ) ^ 2))) *
        (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ))
      = (F : ℂ) * (u : ℂ) / (1 - (u : ℂ) ^ 2) *
          (dU * (((x : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ))) := by
        ring
    _ = (F : ℂ) * (u : ℂ) / (1 - (u : ℂ) ^ 2) * ((3 - (u : ℂ) ^ 2) * (a : ℂ) ^ 2 / 2) := by
        rw [h_dU_simp]
    _ = ((F : ℂ) ^ 2 + (a : ℂ) ^ 2 / 2) * ((F : ℂ) * (u : ℂ)) := by
        rw [← hF_sq]
        field_simp [h1uC]
        ring

theorem quarticLocalFlow_eventually_transport {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ dζw : ℂ,
      HasDerivAt (fun w : ℂ ↦ quarticLocalFlow a t w) dζw (x : ℂ) ∧
      HasDerivAt (fun s : ℝ ↦ quarticLocalFlow a s (x : ℂ))
        (charVectorField (quarticQ a) a (x : ℂ) * dζw) t := by
  have hvx0 : charVectorField (quarticQ a) a (x : ℂ) ≠ 0 := by
    rw [charVectorField_def]
    exact mul_ne_zero (quarticQ_ne_zero_of_gt_f ha)
      (cutSqrt_ne_zero_of_notMem_Icc ha (ofReal_gt_notMem_Icc_f hx))
  filter_upwards [quarticLocalFlow_eventually_mem_Ioo ha hx,
    quarticLocalFlow_eventually_time_ode ha hx] with t ht hode
  refine ⟨charVectorField (quarticQ a) a (quarticRealChar a x t : ℂ) /
      charVectorField (quarticQ a) a (x : ℂ),
    quarticLocalFlow_hasDerivAt_w_of_mem_Ioo ha hx ht, hode.congr_deriv ?_⟩
  rw [quarticLocalFlow_ofReal_of_mem_Ioo ha hx ht, mul_div_cancel₀ _ hvx0]

/-! ### Part 3: Unconditional `t > 0` Concrete Quartic Refutations (`Eqs. (3), (55)`) -/

private lemma two_mul_quarticEdge_ne_three :
    ((2 * quarticEdge : ℝ) : ℂ) ≠ ((3 * quarticEdge : ℝ) : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  linarith [quarticEdge_pos]

private lemma two_mul_quarticEdge_ne_neg_three :
    ((2 * quarticEdge : ℝ) : ℂ) ≠ -((3 * quarticEdge : ℝ) : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [quarticEdge_pos]

/-- Unconditional concrete `t > 0` symmetry refutation of `Eqs. (3), (55)` (`mainNPB.tex:184, 485`)
at the `quartic_standing_hypotheses_inhabited` parameters `(β = 2, N = 2, a = quarticEdge,
z = 2a, z' = 3a)` using the explicitly verified local flow `quarticLocalFlow quarticEdge`. -/
theorem claimedDynResolventCorr_quartic_symm_ne_eventually_pos :
    let a : ℝ := quarticEdge
    let z : ℂ := ((2 * a : ℝ) : ℂ)
    let z' : ℂ := ((3 * a : ℝ) : ℂ)
    let ζ : ℝ → ℂ → ℂ := quarticLocalFlow a
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      claimedDynResolventCorr (quarticQ a) 2 2 a (ζ t z) z z' ≠
        claimedDynResolventCorr (quarticQ a) 2 2 a (ζ t z') z' z) ∧
    ∃ t : ℝ, 0 < t ∧
      claimedDynResolventCorr (quarticQ a) 2 2 a (ζ t z) z z' ≠
        claimedDynResolventCorr (quarticQ a) 2 2 a (ζ t z') z' z := by
  intro a z z' ζ
  have h2gt : a < 2 * a := by linarith [quarticEdge_pos]
  have h3gt : a < 3 * a := by linarith [quarticEdge_pos]
  have hode2 := (quarticLocalFlow_eventually_time_ode quarticEdge_pos h2gt).self_of_nhds
  have hode3 := (quarticLocalFlow_eventually_time_ode quarticEdge_pos h3gt).self_of_nhds
  rw [quarticLocalFlow_zero quarticEdge_pos h2gt] at hode2
  rw [quarticLocalFlow_zero quarticEdge_pos h3gt] at hode3
  exact claimedDynResolventCorr_symm_ne_eventually_pos (by norm_num) (by norm_num)
    quarticEdge_pos (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num))
    (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num)) two_mul_quarticEdge_ne_three
    two_mul_quarticEdge_ne_neg_three (quarticQ_ne_zero_of_gt_f quarticEdge_pos)
    (quarticQ_ne_zero_of_gt_f quarticEdge_pos) (quarticLocalFlow_zero quarticEdge_pos h2gt)
    (quarticLocalFlow_zero quarticEdge_pos h3gt) hode2 hode3

/-- Unconditional concrete `t > 0` dual-PDE refutation of `Eqs. (3), (55)` at the
`quartic_standing_hypotheses_inhabited` parameters `(β = 2, N = 2, a = quarticEdge, z = 2a,
z' = 3a)` using `quarticLocalFlow quarticEdge`. -/
theorem claimedDynResolventCorr_quartic_dual_pde_ne_eventually_pos :
    let a : ℝ := quarticEdge
    let z : ℂ := ((2 * a : ℝ) : ℂ)
    let z' : ℂ := ((3 * a : ℝ) : ℂ)
    let ζ : ℝ → ℂ → ℂ := quarticLocalFlow a
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s z) z w) t z' ≠ 0) ∧
    ∃ t : ℝ, 0 < t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s z) z w) t z' ≠ 0 := by
  intro a z z' ζ
  have h2gt : a < 2 * a := by linarith [quarticEdge_pos]
  exact claimedDynResolventCorr_pdeResidual_dual_ne_eventually_pos (by norm_num) (by norm_num)
    quarticEdge_pos (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num))
    (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num)) two_mul_quarticEdge_ne_three
    two_mul_quarticEdge_ne_neg_three (quarticQ_ne_zero_of_gt_f quarticEdge_pos)
    (quarticLocalFlow_zero quarticEdge_pos h2gt)
    (quarticLocalFlow_eventually_time_ode quarticEdge_pos h2gt)

/-- Unconditional concrete `t > 0` `Eq. (44)` PDE-residual refutation of `Eqs. (3), (55)` at
`(β = 2, N = 2, a = quarticEdge, z = 2a, z' = 3a)` using `quarticLocalFlow quarticEdge`, valid
for EVERY right-continuous counterterm slope `δm₁` matching `Γ_eq` at `t = 0`. -/
theorem claimedDynResolventCorr_quartic_eq44_pde_ne_eventually_pos
    {δm₁ δm₂ : ℝ → ℂ}
    (hδm₁_0 : δm₁ 0 =
      ((2 * (2 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
        (((3 * quarticEdge : ℝ) : ℂ) / cutSqrt quarticEdge ((3 * quarticEdge : ℝ) : ℂ) - 1))
    (hδm₁_cont : ContinuousWithinAt δm₁ (Set.Ici 0) 0) :
    let a : ℝ := quarticEdge
    let z : ℂ := ((2 * a : ℝ) : ℂ)
    let z' : ℂ := ((3 * a : ℝ) : ℂ)
    let ζ : ℝ → ℂ → ℂ := quarticLocalFlow a
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s w) w z') t z = δm₁ t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s w) w z') t z ≠ 0) ∧
    ∃ t : ℝ, 0 < t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s w) w z') t z = δm₁ t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) 2 2 a (ζ s w) w z') t z ≠ 0 := by
  intro a z z' ζ
  have h2gt : a < 2 * a := by linarith [quarticEdge_pos]
  exact claimedDynResolventCorr_eq44_pdeResidual_ne_eventually_pos (by norm_num) (by norm_num)
    quarticEdge_pos (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num))
    (ofReal_mul_notMem_Icc_f quarticEdge_pos (by norm_num)) two_mul_quarticEdge_ne_three
    (quarticQ_ne_zero_of_gt_f quarticEdge_pos)
    (quarticLocalFlow_zero quarticEdge_pos h2gt)
    (quarticLocalFlow_eventually_transport quarticEdge_pos h2gt) hδm₁_0 hδm₁_cont

end Papers.arxiv_2511_05727

