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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_05727.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Harmonic Case and Cut-Boundary Foundations (`arXiv:2511.05727v1`)

Formalization of `cutSqrt` cut-boundary regularity, Section 4.1 (Laurent moments and
fluctuation counterterms, including `tendsto_laurentMoment_one` and `tendsto_laurentMoment_two`),
and Section 5.1 (harmonic dynamical correlations) of `arXiv:2511.05727v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Source: `mainNPB.tex` (v1, lines
380–406, 440–444, 502–556).
-/

public section

namespace Papers.arxiv_2511_05727

open Complex Filter Asymptotics Polynomial Bornology
open scoped Topology BigOperators Real

private theorem ofReal_ne0 {a : ℝ} (ha : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
private theorem notMem_cut_of_im_ne {a : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ ofReal '' Set.Icc (-a) a := fun ⟨_, _, h⟩ ↦ hz (by simpa using (congrArg im h).symm)
private theorem cosh_I_mul (α : ℝ) : cosh (I * (α : ℂ)) = (Real.cos α : ℂ) := by
  rw [mul_comm, cosh_mul_I, ofReal_cos]
private theorem sinh_I_mul (α : ℝ) : sinh (I * (α : ℂ)) = I * (Real.sin α : ℂ) := by
  rw [mul_comm, sinh_mul_I, ofReal_sin]; ring
private theorem eval_poly_hasDerivAt (P : ℝ[X]) (z : ℂ) : HasDerivAt (fun w : ℂ ↦
    (P.map (algebraMap ℝ ℂ)).eval w) ((P.derivative.map (algebraMap ℝ ℂ)).eval z) z := by
  simpa [derivative_map] using (P.map (algebraMap ℝ ℂ)).hasDerivAt z
private theorem sq_sqrt_c {r : ℝ} (hr : 0 ≤ r) : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by
  exact_mod_cast Real.sq_sqrt hr
private theorem eval_quarticQ (a : ℝ) (w : ℂ) : ((quarticQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 2 + (a : ℂ) ^ 2 / 2 := by rw [quarticQ_def]; simp [coe_algebraMap]
private theorem eval_deriv_quarticQ (a : ℝ) (w : ℂ) :
    ((quarticQ a).derivative.map (algebraMap ℝ ℂ)).eval w = 2 * w := by
  rw [quarticQ_def, derivative_add, derivative_X_pow, derivative_C]; simp [coe_algebraMap]
private theorem eval_sexticQ (a : ℝ) (w : ℂ) : ((sexticQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 4 + (a : ℂ) ^ 2 / 2 * w ^ 2 + 3 / 8 * (a : ℂ) ^ 4 := by
  rw [sexticQ_def]; simp [coe_algebraMap]
private theorem eval_octicQ (a : ℝ) (w : ℂ) : ((octicQ a).map (algebraMap ℝ ℂ)).eval w =
    w ^ 6 + (a : ℂ) ^ 2 / 2 * w ^ 4 + 3 / 8 * (a : ℂ) ^ 4 * w ^ 2 + 5 / 16 * (a : ℂ) ^ 6 := by
  rw [octicQ_def]; simp [coe_algebraMap]

/-! ### Analyticity, conjugation, and cut-boundary limits of `cutSqrt` -/

/-- The branch-cut interval `[-a, a]` embedded in `ℂ` is closed. -/
theorem isClosed_ofReal_Icc_cut (a : ℝ) : IsClosed (Complex.ofReal '' Set.Icc (-a) a) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed
/-- Outside the unit circle image, `joukowskyOuter` is continuous. -/
theorem continuousAt_joukowskyOuter_of_one_lt {w₀ : ℂ} (hw₀ : 1 < ‖joukowskyOuter w₀‖) :
    ContinuousAt joukowskyOuter w₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε; set u₀ := joukowskyOuter w₀
  have h1 : 0 < 1 - ‖u₀‖⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hw₀)
  refine ⟨ε * (1 - ‖u₀‖⁻¹) / 2, by positivity, fun {w} hw ↦ ?_⟩; set u := joukowskyOuter w
  have hden : 1 - ‖u₀‖⁻¹ ≤ ‖1 - (u * u₀)⁻¹‖ := by
    have hinv : ‖(u * u₀)⁻¹‖ ≤ ‖u₀‖⁻¹ := by
      rw [norm_inv, norm_mul]; exact inv_anti₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (one_le_norm_joukowskyOuter w))
    linarith [norm_sub_norm_le (1 : ℂ) (u * u₀)⁻¹, norm_one (α := ℂ)]
  have hj := joukowsky_joukowskyOuter w; have hj₀ := joukowsky_joukowskyOuter w₀
  rw [joukowsky_def] at hj hj₀
  have hid : (u - u₀) * (1 - (u * u₀)⁻¹) = 2 * (w - w₀) := by
    rw [mul_inv]
    linear_combination 2 * hj - 2 * hj₀ - u₀⁻¹ * mul_inv_cancel₀ (joukowskyOuter_ne_zero w) +
      u⁻¹ * mul_inv_cancel₀ (joukowskyOuter_ne_zero w₀)
  have hnorm : ‖u - u₀‖ * ‖1 - (u * u₀)⁻¹‖ = 2 * ‖w - w₀‖ := by
    rw [← norm_mul, hid, norm_mul, Complex.norm_ofNat]
  rw [dist_eq_norm] at hw ⊢; nlinarith [norm_nonneg (u - u₀)]
/-- `cutSqrt a` is continuous at every point away from `[-a, a]`. -/
theorem continuousAt_cutSqrt_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Icc (-a) a) : ContinuousAt (cutSqrt a) z₀ := by
  have hu := (continuousAt_joukowskyOuter_of_one_lt
    (one_lt_norm_joukowskyOuter_of_notMem_Icc ha hz₀)).comp
    (f := fun z : ℂ ↦ z / (a : ℂ)) (continuousAt_id.div_const (a : ℂ))
  exact (show cutSqrt a = fun z : ℂ ↦ (a : ℂ) * (joukowskyOuter (z / (a : ℂ)) -
    (joukowskyOuter (z / (a : ℂ)))⁻¹) / 2 from funext (cutSqrt_def a)) ▸
    (continuousAt_const.mul (hu.sub (hu.inv₀ (joukowskyOuter_ne_zero _)))).div_const 2
/-- Away from `[-a, a]`, `cutSqrt a` has complex derivative `z / cutSqrt a z`. -/
theorem hasDerivAt_cutSqrt_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (cutSqrt a) (z₀ / cutSqrt a z₀) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope]; have hcont := continuousAt_cutSqrt_of_notMem_Icc ha hz₀
  have hne₀ := cutSqrt_ne_zero_of_notMem_Icc ha hz₀
  have hadd0 : cutSqrt a z₀ + cutSqrt a z₀ ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hne₀
  have hlim : Tendsto (fun z : ℂ ↦ (z + z₀) / (cutSqrt a z + cutSqrt a z₀))
      (𝓝[≠] z₀) (𝓝 (z₀ / cutSqrt a z₀)) := by
    rw [show z₀ / cutSqrt a z₀ = (z₀ + z₀) / (cutSqrt a z₀ + cutSqrt a z₀) by field_simp [hne₀]]
    exact ((continuousAt_id.add continuousAt_const).div (hcont.add continuousAt_const)
      hadd0 : ContinuousAt (fun z ↦ (z + z₀) / (cutSqrt a z + cutSqrt a z₀))
      z₀).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (hcont.add continuousAt_const).continuousWithinAt.eventually_ne hadd0] with z hzne hadd
  have hdiff : cutSqrt a z - cutSqrt a z₀ =
      (z - z₀) * (z + z₀) / (cutSqrt a z + cutSqrt a z₀) :=
    eq_div_of_mul_eq hadd (by linear_combination cutSqrt_sq ha.ne' z - cutSqrt_sq ha.ne' z₀)
  rw [slope_def_field, hdiff]; field_simp [sub_ne_zero.mpr hzne, hadd]
/-- Conjugation symmetry `cutSqrt a (conj z) = conj (cutSqrt a z)` off `[-a, a]`. -/
theorem cutSqrt_conj_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    cutSqrt a (starRingEnd ℂ z) = starRingEnd ℂ (cutSqrt a z) := by
  have hu : joukowskyOuter (starRingEnd ℂ z / (a : ℂ)) =
      starRingEnd ℂ (joukowskyOuter (z / (a : ℂ))) :=
    (show starRingEnd ℂ z / (a : ℂ) = joukowsky (starRingEnd ℂ (joukowskyOuter (z / (a : ℂ)))) by
      rw [joukowsky_conj, joukowsky_joukowskyOuter, map_div₀, conj_ofReal]) ▸
      joukowskyOuter_joukowsky (by simpa using one_lt_norm_joukowskyOuter_of_notMem_Icc ha hz)
  rw [cutSqrt_def, hu, cutSqrt_def]; simp only [map_div₀, map_mul, map_sub, map_inv₀, conj_ofReal,
    map_ofNat]
/-- Imaginary part of `cutSqrt a (λ - i ε)` is negative for `a > 0, ε > 0`. -/
theorem im_cutSqrt_sub_mul_I_neg {a lam ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (cutSqrt a ((lam : ℂ) - I * (ε : ℂ))).im < 0 := by
  set z : ℂ := (lam : ℂ) - I * (ε : ℂ); set u := joukowskyOuter (z / (a : ℂ))
  have hzim : z.im ≠ 0 := by simp [z, hε.ne']
  have h1u := one_lt_norm_joukowskyOuter_of_notMem_Icc ha (notMem_cut_of_im_ne hzim)
  have hns : 1 < normSq u := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have h2a : (a : ℂ) * (u + u⁻¹) = 2 * z := by
    have hj : (u + u⁻¹) / 2 = z / (a : ℂ) := by
      simpa [joukowsky_def] using joukowsky_joukowskyOuter (z / (a : ℂ))
    rw [show u + u⁻¹ = 2 * ((u + u⁻¹) / 2) by ring, hj]; field_simp [ofReal_ne0 ha.ne']
  have him_u : a * (u.im * (1 - (normSq u)⁻¹)) = -2 * ε := by
    have := congrArg im h2a; simp [z, mul_im, add_im, inv_im, div_eq_mul_inv] at this; linarith
  have hu_im : u.im < 0 := by nlinarith [mul_pos ha (sub_pos.mpr (inv_lt_one_of_one_lt₀ hns))]
  rw [cutSqrt_def, show ((a : ℂ) * (u - u⁻¹) / 2).im = a * (u.im * (1 + (normSq u)⁻¹)) / 2 by
    simp only [div_ofNat_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, inv_im]
    ring]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos hu_im (by positivity)))
    two_pos
/-- Lower-edge Sokhotski boundary limit `cutSqrt a (λ - i ε) → -i √(a^2 - λ^2)` for `|λ| ≤ a`. -/
theorem tendsto_cutSqrt_sub_im_nhdsWithin {a lam : ℝ} (ha : 0 < a) (hlam : |lam| ≤ a) :
    Tendsto (fun ε : ℝ ↦ cutSqrt a ((lam : ℂ) - Complex.I * (ε : ℂ))) (𝓝[>] 0)
      (𝓝 (-Complex.I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ))) := by
  set R := Real.sqrt (a ^ 2 - lam ^ 2)
  have hrsq : (R : ℂ) ^ 2 = (a : ℂ) ^ 2 - (lam : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by linarith [sq_le_sq.mpr (hlam.trans_eq (abs_of_pos ha).symm)])
  have hlim_sq : Tendsto (fun ε : ℝ ↦
      cutSqrt a ((lam : ℂ) - I * (ε : ℂ)) ^ 2 - (-I * (R : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [fun ε : ℝ ↦ show cutSqrt a ((lam : ℂ) - I * (ε : ℂ)) ^ 2 - (-I * (R : ℂ)) ^ 2 =
        ((lam : ℂ) - I * (ε : ℂ)) ^ 2 - (lam : ℂ) ^ 2 by
      rw [cutSqrt_sq ha.ne', mul_pow, neg_sq, I_sq]; linear_combination hrsq]
    have hc : Continuous fun ε : ℝ ↦ ((lam : ℂ) - I * (ε : ℂ)) ^ 2 - (lam : ℂ) ^ 2 := by fun_prop
    exact Tendsto.mono_left (by simpa using hc.continuousAt (x := 0) |>.tendsto) nhdsWithin_le_nhds
  rcases (Real.sqrt_nonneg (a ^ 2 - lam ^ 2)).eq_or_lt with hr0 | hr_pos
  · simp only [← hr0, R, ofReal_zero, mul_zero, zero_pow two_ne_zero, sub_zero] at hlim_sq ⊢
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim_sq ⊢; simp_rw [norm_pow] at hlim_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [norm_zero] using hlim_sq.norm.div_const R)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set s := cutSqrt a ((lam : ℂ) - I * (ε : ℂ))
    have him : (s + -I * (R : ℂ)).im = s.im - R := by simp; ring
    have hden : R ≤ ‖s + -I * (R : ℂ)‖ := (show R ≤ -(s.im - R) by
      linarith [im_cutSqrt_sub_mul_I_neg (lam := lam) ha hε]).trans
      ((neg_le_abs _).trans (him ▸ abs_im_le_norm _))
    exact (le_div_iff₀ hr_pos).mpr ((mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans_eq
      (by rw [← norm_mul]; congr 1; ring))
/-- Upper-edge Sokhotski boundary limit `cutSqrt a (λ + i ε) → i √(a^2 - λ^2)` for `|λ| ≤ a`. -/
theorem tendsto_cutSqrt_add_im_nhdsWithin {a lam : ℝ} (ha : 0 < a) (hlam : |lam| ≤ a) :
    Tendsto (fun ε : ℝ ↦ cutSqrt a ((lam : ℂ) + Complex.I * (ε : ℂ))) (𝓝[>] 0)
      (𝓝 (Complex.I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ))) := by
  have hlim := continuous_conj.continuousAt.tendsto.comp (tendsto_cutSqrt_sub_im_nhdsWithin ha hlam)
  simp only [Function.comp_def, map_mul, map_neg, conj_I, conj_ofReal, neg_neg] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (show (lam : ℂ) + I * (ε : ℂ) = starRingEnd ℂ ((lam : ℂ) - I * (ε : ℂ)) by simp) ▸
    (cutSqrt_conj_of_notMem_Icc ha (notMem_cut_of_im_ne (by simp [hε.ne']))).symm

/-! ### Section 4.1: Laurent moment extraction and fluctuation counterterms -/

private theorem hasBound_of_laurent {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ}
    (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ j : ℕ, ‖δm j‖ ≤ C * r ^ (j + 1) := by
  set r : ℝ := max R 0 + 1; have hr : 0 < r := by positivity
  have hRlt : R < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; dsimp [r]; linarith [le_max_left R 0]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum (r : ℂ) hRlt).summable.tendsto_atTop_zero.norm 1
    zero_lt_one
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun j ↦ ‖δm j / (r : ℂ) ^ (j + 1)‖)
  refine ⟨r, max M 1, hr, by positivity, fun j ↦ (div_le_iff₀ (pow_pos hr (j + 1))).mp (by
    rw [← Real.norm_of_nonneg hr.le, ← Complex.norm_real, ← norm_pow, ← norm_div]
    by_cases hj : j < N + 1
    · exact le_trans (Finset.le_sup' (fun j ↦ ‖δm j / (r : ℂ) ^ (j + 1)‖)
        (Finset.mem_range.mpr hj)) (le_max_left M 1)
    · simpa [Real.dist_eq] using le_trans (hN j (by omega)).le (le_max_right M 1))⟩
/-- Laurent-moment extraction for `ϕ(z) = ∑_{j ≥ 1} δm_j / z^{j+1}` (`δm_0 = 0`). -/
theorem tendsto_laurentMoment_cobounded {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ} (h0 : δm 0 = 0)
    (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z)) (k : ℕ) :
    Tendsto (fun Z : ℂ ↦ Z ^ (k + 1) * ϕ Z - ∑ j ∈ Finset.Icc 1 (k - 1), Z ^ (k - j) * δm j)
      (cobounded ℂ) (𝓝 (δm k)) := by
  obtain ⟨r, C, hr, hC, hbound⟩ := hasBound_of_laurent hsum; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using (tendsto_const_nhds (x := 2 * C * r ^ (k + 2))).mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop))
  filter_upwards [(tendsto_norm_cobounded_atTop).eventually_gt_atTop (max R (2 * r))] with Z hZ
  have hRZ : R < ‖Z‖ := (le_max_left _ _).trans_lt hZ
  have hrZ : 2 * r < ‖Z‖ := (le_max_right _ _).trans_lt hZ
  have hZ0 : Z ≠ 0 := norm_ne_zero_iff.mp (by linarith); have hZn : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  have hmul : Z ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), δm j / Z ^ (j + 1) =
      (∑ j ∈ Finset.Icc 1 (k - 1), Z ^ (k - j) * δm j) + δm k := by
    rw [Finset.sum_range_succ, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hZ0)]; congr 1
    cases k with | zero => simp | succ k' =>
      have hIco : Finset.Ico 1 (k' + 1) = Finset.Icc 1 k' := Finset.Ico_succ_right_eq_Icc 1 k'
      rw [Finset.sum_range_succ', h0, zero_div, add_zero, Nat.add_sub_cancel,
        ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_add' (fun j ↦ δm j / Z ^ (j + 1)) 0 k' 1, zero_add, hIco, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjk := (Finset.mem_Icc.mp hj).2
      rw [show Z ^ (k' + 1 + 1) = Z ^ (k' + 1 - j) * Z ^ (j + 1) by rw [← pow_add]; congr 1; omega]
      field_simp [hZ0]
  have hs0 := (hsum Z hRZ).tsum_eq ▸ ((hsum Z hRZ).summable.sum_add_tsum_nat_add (k + 1)).symm
  have htail : Z ^ (k + 1) * ∑' m : ℕ, δm (m + (k + 1)) / Z ^ (m + (k + 1) + 1) =
      ∑' m : ℕ, δm (m + (k + 1)) / Z ^ (m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + (k + 1) + 1 = (k + 1) + (m + 1) by ring, pow_add]; field_simp [hZ0]; ring
  rw [show Z ^ (k + 1) * ϕ Z - ∑ j ∈ Finset.Icc 1 (k - 1), Z ^ (k - j) * δm j - δm k =
      ∑' m : ℕ, δm (m + (k + 1)) / Z ^ (m + 1) by rw [hs0, mul_add, hmul, htail]; ring]
  have hlt1 : r / ‖Z‖ < 1 := (div_lt_one hZn).mpr (by linarith)
  have hterm (m : ℕ) :
      ‖δm (m + (k + 1)) / Z ^ (m + 1)‖ ≤ C * r ^ (k + 2) * ‖Z‖⁻¹ * (r / ‖Z‖) ^ m := by
    rw [norm_div, norm_pow]
    refine (div_le_div_of_nonneg_right (hbound _) (by positivity)).trans_eq ?_
    rw [show m + (k + 1) + 1 = (k + 2) + m by ring, pow_add, pow_succ', div_pow]; ring
  have hgeo :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left (C * r ^ (k + 2) * ‖Z‖⁻¹)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeo
  have h12 : (1 - r / ‖Z‖)⁻¹ ≤ 2 := (inv_le_comm₀ (sub_pos.mpr hlt1) (by norm_num)).mpr
    (by have : r / ‖Z‖ < 1 / 2 := (div_lt_iff₀ hZn).mpr (by linarith); linarith)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hterm hgeo).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
  nlinarith [mul_nonneg (mul_nonneg hC (pow_nonneg hr.le (k + 2))) (inv_nonneg.mpr hZn.le)]
/-- First Laurent fluctuation moment limit `lim_{Z → ∞} Z^2 ϕ(Z) = δm_1`. -/
theorem tendsto_laurentMoment_one {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ} (h0 : δm 0 = 0)
    (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z)) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * ϕ Z) (cobounded ℂ) (𝓝 (δm 1)) := by
  simpa using tendsto_laurentMoment_cobounded h0 hsum 1
/-- Second Laurent fluctuation moment limit `lim_{Z → ∞} (Z^3 ϕ(Z) - Z δm_1) = δm_2`. -/
theorem tendsto_laurentMoment_two {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ} (h0 : δm 0 = 0)
    (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z)) :
    Tendsto (fun Z : ℂ ↦ Z ^ 3 * ϕ Z - Z * δm 1) (cobounded ℂ) (𝓝 (δm 2)) := by
  simpa [Finset.Icc_self] using tendsto_laurentMoment_cobounded h0 hsum 2
/-- Polynomial division remainder limit `lim_{z → ∞} z (z^{n-1} ϕ(z) - δP(z)) = δm_{n-1}`. -/
theorem tendsto_mul_monomial_mul_sub_fluctuationCounterterm {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ}
    (h0 : δm 0 = 0) (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z))
    {n : ℕ} (hn : 2 ≤ n) : Tendsto (fun z : ℂ ↦ z * (z ^ (n - 1) * ϕ z -
      (fluctuationCounterterm n δm).eval z)) (cobounded ℂ) (𝓝 (δm (n - 1))) := by
  refine (tendsto_laurentMoment_cobounded h0 hsum (n - 1)).congr' ?_
  filter_upwards [eventually_ne_cobounded 0] with z _
  rw [fluctuationCounterterm_def, ← coe_evalRingHom, map_sum, show n - 1 + 1 = n by omega,
    show n - 1 - 1 = n - 2 by omega, mul_sub, Finset.mul_sum, show z * (z ^ (n - 1) * ϕ z) =
      z ^ n * ϕ z by rw [← mul_assoc, ← pow_succ']; congr 2; omega]
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_); have hjle := (Finset.mem_Icc.mp hj).2
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [show n - 1 - j = n - 2 - j + 1 by omega, pow_succ]; ring
/-- Fluctuation counterterm remainder asymptotic `z^{n-1} ϕ(z) - δP(z) = O(z⁻¹)` for `1 ≤ n`. -/
theorem isBigO_monomial_mul_sub_fluctuationCounterterm {R : ℝ} {δm : ℕ → ℂ} {ϕ : ℂ → ℂ}
    (h0 : δm 0 = 0) (hsum : ∀ Z : ℂ, R < ‖Z‖ → HasSum (fun j : ℕ ↦ δm j / Z ^ (j + 1)) (ϕ Z))
    {n : ℕ} (hn : 1 ≤ n) : (fun z : ℂ ↦ z ^ (n - 1) * ϕ z -
      (fluctuationCounterterm n δm).eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z⁻¹) := by
  have hlim : Tendsto (fun z : ℂ ↦ z * (z ^ (n - 1) * ϕ z -
      (fluctuationCounterterm n δm).eval z)) (cobounded ℂ) (𝓝 (δm (n - 1))) := by
    rcases hn.eq_or_lt with rfl | hn1
    · simpa [fluctuationCounterterm_def, h0] using tendsto_laurentMoment_cobounded h0 hsum 0
    · exact tendsto_mul_monomial_mul_sub_fluctuationCounterterm h0 hsum hn1
  obtain ⟨C, hC⟩ := hlim.norm.isBoundedUnder_le
  refine IsBigO.of_bound C ?_; filter_upwards [hC, eventually_ne_cobounded 0] with z hz hz0
  rw [show z ^ (n - 1) * ϕ z - (fluctuationCounterterm n δm).eval z = (z * (z ^ (n - 1) * ϕ z -
    (fluctuationCounterterm n δm).eval z)) * z⁻¹ by field_simp [hz0], norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
/-- Quartic specialization `δP(z) = z δm_1 + δm_2` of `fluctuationCounterterm`. -/
theorem eval_fluctuationCounterterm_quartic (δm : ℕ → ℂ) (z : ℂ) :
    (fluctuationCounterterm 4 δm).eval z = z * δm 1 + δm 2 := by
  rw [fluctuationCounterterm_def, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by norm_num)]; simp; ring
/-- Quartic counterterm spatial derivative `δP'(z) = δm_1`. -/
theorem eval_derivative_fluctuationCounterterm_quartic (δm : ℕ → ℂ) (z : ℂ) :
    (fluctuationCounterterm 4 δm).derivative.eval z = δm 1 := by
  rw [fluctuationCounterterm_def, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by norm_num)]; simp

/-! ### Section 5.1: Complete harmonic case `V(λ) = λ^2 / 2` -/

/-- Characteristic trajectory `ζ(t, z) = z cosh t + √(z^2 - 2) sinh t` for `V(λ) = λ^2 / 2`. -/
noncomputable def harmonicChar (z : ℂ) (t : ℝ) : ℂ :=
  z * Complex.cosh (t : ℂ) + cutSqrt harmonicEdge z * Complex.sinh (t : ℂ)
/-- Unfolding identity for `harmonicChar`. -/
theorem harmonicChar_def : harmonicChar = fun (z : ℂ) (t : ℝ) ↦
    z * Complex.cosh (t : ℂ) + cutSqrt harmonicEdge z * Complex.sinh (t : ℂ) := (rfl)
/-- Pointwise evaluation formula for `harmonicChar`. -/
@[simp] theorem harmonicChar_apply (z : ℂ) (t : ℝ) : harmonicChar z t =
    z * Complex.cosh (t : ℂ) + cutSqrt harmonicEdge z * Complex.sinh (t : ℂ) := (rfl)
/-- Initial condition `harmonicChar z 0 = z`. -/
theorem harmonicChar_zero (z : ℂ) : harmonicChar z 0 = z := by simp
/-- Angular uniformization `harmonicChar (√2 cosh χ) t = √2 cosh (t + χ)` for `0 < χ.re`. -/
theorem harmonicChar_cosh {χ : ℂ} (hχ : 0 < χ.re) (t : ℝ) :
    harmonicChar ((harmonicEdge : ℂ) * Complex.cosh χ) t =
      (harmonicEdge : ℂ) * Complex.cosh ((t : ℂ) + χ) := by
  rw [harmonicChar_apply, cutSqrt_cosh harmonicEdge_pos.ne' hχ, cosh_add]; ring
/-- Every point outside `[-a, a]` is parameterized as `a cosh χ` with `0 < χ.re`. -/
theorem exists_cosh_eq_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    ∃ χ : ℂ, 0 < χ.re ∧ z = (a : ℂ) * Complex.cosh χ := by
  set u := joukowskyOuter (z / (a : ℂ))
  refine ⟨log u, by rw [log_re]; exact Real.log_pos (one_lt_norm_joukowskyOuter_of_notMem_Icc
    ha hz), ?_⟩
  rw [show cosh (log u) = joukowsky u by rw [cosh, exp_neg, exp_log (joukowskyOuter_ne_zero _),
    joukowsky_def], joukowsky_joukowskyOuter, mul_div_cancel₀ _ (ofReal_ne0 ha.ne')]
private theorem ofReal_mul_cosh_notMem_Icc {a : ℝ} (ha : 0 < a) {χ : ℂ} (hχ : 0 < χ.re) :
    (a : ℂ) * cosh χ ∉ ofReal '' Set.Icc (-a) a := by
  rintro ⟨x, ⟨hx1, hx2⟩, hxeq⟩
  have hc : cosh χ = (Real.cosh χ.re * Real.cos χ.im : ℝ) +
      I * (Real.sinh χ.re * Real.sin χ.im : ℝ) := by
    conv_lhs => rw [← re_add_im χ]
    rw [cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  have him : a * (Real.sinh χ.re * Real.sin χ.im) = 0 := by
    simpa only [hc, ofReal_im, im_ofReal_mul, add_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
      one_mul, mul_zero, add_zero, zero_add] using (congrArg im hxeq).symm
  have hsin0 : Real.sin χ.im = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left
    ha.ne')).resolve_left (Real.sinh_pos_iff.mpr hχ).ne'
  have hre : x = a * (Real.cosh χ.re * Real.cos χ.im) := by
    simpa only [hc, ofReal_re, re_ofReal_mul, add_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] using congrArg re hxeq
  have h1 : Real.cos χ.im ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq χ.im, sq_eq_zero_iff.mpr hsin0]
  have hc2 : 1 < Real.cosh χ.re ^ 2 := by nlinarith [Real.one_lt_cosh.mpr hχ.ne']
  nlinarith [sq_pos_of_pos ha, hc2, show x ^ 2 ≤ a ^ 2 by nlinarith,
    show x ^ 2 = a ^ 2 * Real.cosh χ.re ^ 2 by rw [hre, mul_pow, mul_pow, h1]; ring]
/-- The harmonic characteristic flow preserves `ℂ \ [-√2, √2]` for `0 ≤ t`. -/
theorem harmonicChar_notMem_Icc {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) {t : ℝ} (ht : 0 ≤ t) :
    harmonicChar z t ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge := by
  obtain ⟨χ, hχ, rfl⟩ := exists_cosh_eq_of_notMem_Icc harmonicEdge_pos hz
  rw [harmonicChar_cosh hχ]; exact ofReal_mul_cosh_notMem_Icc harmonicEdge_pos (by simp; linarith)
/-- Branch evaluation `cutSqrt (√2) (harmonicChar z t) = z sinh t + √(z^2 - 2) cosh t`. -/
theorem cutSqrt_harmonicChar {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) {t : ℝ} (ht : 0 ≤ t) :
    cutSqrt harmonicEdge (harmonicChar z t) =
      z * Complex.sinh (t : ℂ) + cutSqrt harmonicEdge z * Complex.cosh (t : ℂ) := by
  obtain ⟨χ, hχ, rfl⟩ := exists_cosh_eq_of_notMem_Icc harmonicEdge_pos hz
  rw [harmonicChar_cosh hχ, cutSqrt_cosh harmonicEdge_pos.ne' (by simp; linarith), sinh_add,
    cutSqrt_cosh harmonicEdge_pos.ne' hχ]; ring
/-- Time derivative `dζ/dt = √(ζ^2 - 2)` for `harmonicChar` when `0 ≤ t` and `z ∉ [-√2, √2]`. -/
theorem hasDerivAt_harmonicChar_time {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (harmonicChar z) (cutSqrt harmonicEdge (harmonicChar z t)) t := by
  rw [cutSqrt_harmonicChar hz ht]
  exact (((hasDerivAt_cosh (t : ℂ)).comp_ofReal.const_mul z).add ((hasDerivAt_sinh
    (t : ℂ)).comp_ofReal.const_mul (cutSqrt harmonicEdge z))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (harmonicChar_apply z s).symm)
/-- Spatial derivative `∂_z ζ(t, z) = √(ζ^2 - 2) / √(z^2 - 2)` for `0 ≤ t`, `z ∉ [-√2, √2]`. -/
theorem hasDerivAt_harmonicChar_space {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun w : ℂ ↦ harmonicChar w t)
      (cutSqrt harmonicEdge (harmonicChar z t) / cutSqrt harmonicEdge z) z := by
  refine ((((hasDerivAt_id z).mul_const (cosh (t : ℂ))).add ((hasDerivAt_cutSqrt_of_notMem_Icc
    harmonicEdge_pos hz).mul_const (sinh (t : ℂ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (harmonicChar_apply w t).symm)).congr_deriv ?_
  rw [cutSqrt_harmonicChar hz ht]; field_simp [cutSqrt_ne_zero_of_notMem_Icc harmonicEdge_pos hz]
  ring
private theorem norm_harmonicChar_ge (z : ℂ) (t : ℝ) :
    let u := joukowskyOuter (z / (harmonicEdge : ℂ))
    (harmonicEdge / 2) * (‖u‖ * Real.exp t - ‖u⁻¹‖ * Real.exp (-t)) ≤ ‖harmonicChar z t‖ := by
  intro u; have hj := joukowsky_joukowskyOuter (z / (harmonicEdge : ℂ)); rw [joukowsky_def] at hj
  have hz : z = (harmonicEdge : ℂ) * (u + u⁻¹) / 2 := by
    field_simp [ofReal_ne0 harmonicEdge_pos.ne'] at hj ⊢; linear_combination -hj
  have hchar : harmonicChar z t =
      ((harmonicEdge : ℂ) / 2) * (u * exp (t : ℂ) + u⁻¹ * exp (-(t : ℂ))) := by
    rw [harmonicChar_apply, cutSqrt_def]
    change z * _ + ((harmonicEdge : ℂ) * (u - u⁻¹) / 2) * _ = _; rw [hz, cosh, sinh]; ring
  rw [hchar, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg harmonicEdge_pos.le,
    Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg harmonicEdge_pos.le two_pos.le)
  simpa [norm_neg, norm_mul, norm_exp] using
    norm_sub_norm_le (u * exp (t : ℂ)) (-(u⁻¹ * exp (-(t : ℂ))))
/-- Infinite escape time (`n = 2`): for fixed `t : ℝ`, `ζ(t, z) → ∞` as `‖z‖ → ∞`. -/
theorem tendsto_harmonicChar_cobounded_space (t : ℝ) :
    Tendsto (fun z : ℂ ↦ harmonicChar z t) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' (cobounded ℂ) (Eventually.of_forall fun z ↦ ?_)
    (tendsto_const_nhds.pos_mul_atTop (div_pos harmonicEdge_pos two_pos)
      ((((tendsto_norm_cobounded_atTop (E := ℂ)).atTop_div_const harmonicEdge_pos).atTop_mul_const
        (Real.exp_pos t)).atTop_add (tendsto_const_nhds (x := -Real.exp (-t)))))
  set u := joukowskyOuter (z / (harmonicEdge : ℂ))
  have hu1 : 1 ≤ ‖u‖ := one_le_norm_joukowskyOuter _
  have hu_inv : ‖u⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hu1
  have hnz : ‖z‖ / harmonicEdge ≤ ‖u‖ := by
    rw [show ‖z‖ / harmonicEdge = ‖(u + u⁻¹) / 2‖ by rw [← Real.norm_of_nonneg
      harmonicEdge_pos.le, ← Complex.norm_real, ← norm_div, ← joukowsky_def,
      joukowsky_joukowskyOuter], norm_div, Complex.norm_ofNat]
    linarith [norm_add_le u u⁻¹, hu_inv, hu1]
  have hdiff : ‖z‖ / harmonicEdge * Real.exp t - Real.exp (-t) ≤
      ‖u‖ * Real.exp t - ‖u⁻¹‖ * Real.exp (-t) := by
    nlinarith [mul_le_mul_of_nonneg_right hnz (Real.exp_pos t).le,
      mul_le_mul_of_nonneg_right hu_inv (Real.exp_pos (-t)).le]
  exact (mul_le_mul_of_nonneg_left hdiff
    (div_nonneg harmonicEdge_pos.le two_pos.le)).trans (norm_harmonicChar_ge z t)
/-- Infinite escape time (`n = 2`): for fixed `z ∉ [-√2, √2]`, `ζ(t, z) → ∞` as `t → +∞`. -/
theorem tendsto_harmonicChar_atTop_time {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) :
    Tendsto (fun t : ℝ ↦ harmonicChar z t) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono' atTop (Eventually.of_forall (norm_harmonicChar_ge z))
    (tendsto_const_nhds.pos_mul_atTop (div_pos harmonicEdge_pos two_pos)
      ((tendsto_const_nhds.pos_mul_atTop (zero_lt_one.trans
        (one_lt_norm_joukowskyOuter_of_notMem_Icc harmonicEdge_pos hz))
        Real.tendsto_exp_atTop).atTop_add (by simpa using (tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg)))
/-- Dynamical resolvent correlation `Γ(z, z'; t)` for the harmonic potential `V(λ) = λ^2 / 2`. -/
noncomputable def harmonicGamma (β N : ℝ) (t : ℝ) (z z' : ℂ) : ℂ :=
  claimedDynResolventCorr 1 β N harmonicEdge (harmonicChar z t) z z'
/-- Unfolding identity for `harmonicGamma`. -/
theorem harmonicGamma_def (β N : ℝ) : harmonicGamma β N = fun t z z' ↦
    claimedDynResolventCorr 1 β N harmonicEdge (harmonicChar z t) z z' := (rfl)
/-- Pointwise evaluation formula for `harmonicGamma`. -/
theorem harmonicGamma_apply (β N : ℝ) (t : ℝ) (z z' : ℂ) : harmonicGamma β N t z z' =
    claimedDynResolventCorr 1 β N harmonicEdge (harmonicChar z t) z z' := (rfl)
/-- Initial condition `Γ(z, z'; 0) = Γ_eq(z, z')`. -/
theorem harmonicGamma_zero (β N : ℝ) (z z' : ℂ) :
    harmonicGamma β N 0 z z' = eqResolventCorr β N harmonicEdge z z' := by
  rw [harmonicGamma_apply, harmonicChar_zero, claimedDynResolventCorr_def, eqResolventCorr_def]
  simp
private theorem cosh_sub_cosh (x y : ℂ) :
    cosh x - cosh y = 2 * sinh ((x + y) / 2) * sinh ((x - y) / 2) := by
  have ha := cosh_add ((x + y) / 2) ((x - y) / 2)
  have hb := cosh_add ((x + y) / 2) (-((x - y) / 2))
  rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at ha
  rw [cosh_neg, sinh_neg, show (x + y) / 2 + -((x - y) / 2) = y by ring] at hb
  linear_combination ha - hb
private theorem sinh_ne_zero_of_re_pos {χ : ℂ} (hχ : 0 < χ.re) : sinh χ ≠ 0 := fun h ↦ by
  have := congrArg (fun w : ℂ ↦ Real.log ‖w‖)
    (sub_eq_zero.mp (show exp χ - exp (-χ) = 0 by rw [sinh] at h; linear_combination 2 * h))
  simp [norm_exp] at this; linarith
private theorem sinh_half_ne_of_cosh_ne {ξ χ' : ℂ} (hne : cosh ξ ≠ cosh χ') :
    sinh ((ξ - χ') / 2) ≠ 0 ∧ sinh ((ξ + χ') / 2) ≠ 0 := by
  have hdiff : 2 * sinh ((ξ + χ') / 2) * sinh ((ξ - χ') / 2) ≠ 0 := by
    rw [← cosh_sub_cosh]; exact sub_ne_zero.mpr hne
  exact ⟨right_ne_zero_of_mul hdiff, right_ne_zero_of_mul (left_ne_zero_of_mul hdiff)⟩
private theorem claimedDynResolventCorr_one_cosh_core (β N a : ℝ) (ha : a ≠ 0) (ξ χ χ' : ℂ)
    (hsin : sinh ((ξ - χ') / 2) ≠ 0) (hsinp : sinh ((ξ + χ') / 2) ≠ 0)
    (hsχ : sinh χ ≠ 0) (hsχ' : sinh χ' ≠ 0) :
    -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * ((a : ℂ) ^ 2 - ((a : ℂ) * cosh ξ) * ((a : ℂ) * cosh χ') +
        ((a : ℂ) * sinh ξ) * ((a : ℂ) * sinh χ')) /
      (((a : ℂ) * sinh χ) * ((a : ℂ) * sinh χ') * ((a : ℂ) * cosh ξ - (a : ℂ) * cosh χ') ^ 2) =
      ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ * (sinh χ * sinh χ' * sinh ((ξ + χ') / 2) ^ 2)⁻¹ := by
  have hnum : (a : ℂ) ^ 2 - ((a : ℂ) * cosh ξ) * ((a : ℂ) * cosh χ') +
      ((a : ℂ) * sinh ξ) * ((a : ℂ) * sinh χ') = -2 * (a : ℂ) ^ 2 * sinh ((ξ - χ') / 2) ^ 2 := by
    have hd := cosh_add ((ξ - χ') / 2) ((ξ - χ') / 2)
    rw [show (ξ - χ') / 2 + (ξ - χ') / 2 = ξ - χ' by ring, sub_eq_add_neg, cosh_add, cosh_neg,
      sinh_neg] at hd
    linear_combination -((a : ℂ) ^ 2) * (hd + cosh_sq_sub_sinh_sq ((ξ - χ') / 2))
  have hden : (a : ℂ) * cosh ξ - (a : ℂ) * cosh χ' =
      2 * (a : ℂ) * sinh ((ξ + χ') / 2) * sinh ((ξ - χ') / 2) := by
    rw [← mul_sub, cosh_sub_cosh]; ring
  rw [hnum, hden]
  rcases eq_or_ne β 0 with rfl | hβ <;> [simp; rcases eq_or_ne N 0 with rfl | hN <;>
    [simp; (push_cast; field_simp [ofReal_ne0 ha, hsin, hsinp, hsχ, hsχ', hβ, hN])]]
/-- Angular equivalence `Γ_eq(a cosh χ, a cosh χ') = eqResolventCorrAngle β N a χ χ'`. -/
theorem eqResolventCorr_cosh {β N a : ℝ} (ha : a ≠ 0) {χ χ' : ℂ}
    (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hne : Complex.cosh χ ≠ Complex.cosh χ') :
    eqResolventCorr β N a ((a : ℂ) * Complex.cosh χ) ((a : ℂ) * Complex.cosh χ') =
      eqResolventCorrAngle β N a χ χ' := by
  obtain ⟨hsin, hsinp⟩ := sinh_half_ne_of_cosh_ne hne
  rw [eqResolventCorr_def, eqResolventCorrAngle_def, cutSqrt_cosh ha hχ, cutSqrt_cosh ha hχ']
  exact claimedDynResolventCorr_one_cosh_core β N a ha χ χ χ' hsin hsinp
    (sinh_ne_zero_of_re_pos hχ) (sinh_ne_zero_of_re_pos hχ')
/-- Angular expression for the harmonic dynamical resolvent correlation. -/
theorem harmonicGamma_cosh {β N : ℝ} {t : ℝ} (ht : 0 ≤ t) {χ χ' : ℂ}
    (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hne : Complex.cosh ((t : ℂ) + χ) ≠ Complex.cosh χ') :
    harmonicGamma β N t ((harmonicEdge : ℂ) * Complex.cosh χ)
        ((harmonicEdge : ℂ) * Complex.cosh χ') =
      ((4 * β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        (Complex.sinh χ * Complex.sinh χ' * Complex.sinh (((t : ℂ) + χ + χ') / 2) ^ 2)⁻¹ := by
  obtain ⟨hsin, hsinp⟩ := sinh_half_ne_of_cosh_ne hne
  rw [harmonicGamma_apply, claimedDynResolventCorr_def, harmonicChar_cosh hχ,
    cutSqrt_cosh harmonicEdge_pos.ne' (by simp; linarith),
    cutSqrt_cosh harmonicEdge_pos.ne' hχ, cutSqrt_cosh harmonicEdge_pos.ne' hχ']
  simp only [Polynomial.map_one, Polynomial.eval_one, div_one, mul_one]
  rw [claimedDynResolventCorr_one_cosh_core β N harmonicEdge harmonicEdge_pos.ne' ((t : ℂ) + χ)
    χ χ' hsin hsinp (sinh_ne_zero_of_re_pos hχ) (sinh_ne_zero_of_re_pos hχ'),
    show 2 * β * N ^ 2 * harmonicEdge ^ 2 = 4 * β * N ^ 2 by rw [harmonicEdge_sq]; ring]
/-- Equivalence between `harmonicGamma` in angular coordinates and `eqResolventCorrAngle`
rescaled by `sinh (t + χ) / sinh χ` (and `claimedDynResolventCorrAngle`). -/
theorem harmonicGamma_cosh_eq_eqResolventCorrAngle {β N : ℝ} {t : ℝ} (ht : 0 ≤ t) {χ χ' : ℂ}
    (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hne : Complex.cosh ((t : ℂ) + χ) ≠ Complex.cosh χ') :
    harmonicGamma β N t ((harmonicEdge : ℂ) * Complex.cosh χ)
        ((harmonicEdge : ℂ) * Complex.cosh χ') =
      eqResolventCorrAngle β N harmonicEdge ((t : ℂ) + χ) χ' *
        (Complex.sinh ((t : ℂ) + χ) / Complex.sinh χ) ∧
      harmonicGamma β N t ((harmonicEdge : ℂ) * Complex.cosh χ)
        ((harmonicEdge : ℂ) * Complex.cosh χ') =
      claimedDynResolventCorrAngle 1 β N harmonicEdge ((t : ℂ) + χ) χ χ' := by
  have hg := harmonicGamma_cosh (β := β) (N := N) ht hχ hχ' hne
  have h2a : 2 * β * N ^ 2 * harmonicEdge ^ 2 = 4 * β * N ^ 2 := by rw [harmonicEdge_sq]; ring
  exact ⟨by rw [hg, eqResolventCorrAngle_def, h2a]; field_simp [sinh_ne_zero_of_re_pos hχ,
    sinh_ne_zero_of_re_pos (by simp; linarith : 0 < ((t : ℂ) + χ).re)],
    by rw [hg, claimedDynResolventCorrAngle_def, h2a]; simp⟩
/-- Exchange symmetry `Γ(z, z'; t) = Γ(z', z; t)` in the harmonic case. -/
theorem harmonicGamma_symm {β N : ℝ} {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge)
    (h1 : harmonicChar z t ≠ z') (h2 : harmonicChar z' t ≠ z) :
    harmonicGamma β N t z z' = harmonicGamma β N t z' z := by
  obtain ⟨χ, hχ, rfl⟩ := exists_cosh_eq_of_notMem_Icc harmonicEdge_pos hz
  obtain ⟨χ', hχ', rfl⟩ := exists_cosh_eq_of_notMem_Icc harmonicEdge_pos hz'
  rw [harmonicChar_cosh hχ] at h1; rw [harmonicChar_cosh hχ'] at h2
  rw [harmonicGamma_cosh ht hχ hχ' (fun h ↦ h1 (by rw [h])),
    harmonicGamma_cosh ht hχ' hχ (fun h ↦ h2 (by rw [h])),
    show (t : ℂ) + χ + χ' = (t : ℂ) + χ' + χ by ring, mul_comm (sinh χ) (sinh χ')]
/-- Exact linearized PDE satisfaction for `harmonicGamma` with zero counterterm `P_Γ = 0`. -/
theorem linearizedResolventPdeResidual_harmonicGamma {β N : ℝ} {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge)
    (hdisj : harmonicChar z t ≠ z') :
    linearizedResolventPdeResidual 1 harmonicEdge (fun _ _ ↦ 0)
      (fun s w ↦ harmonicGamma β N s w z') t z = 0 := by
  rw [linearizedResolventPdeResidual_def]
  let F : ℂ → ℂ := fun ζ ↦ (-((β * N ^ 2 : ℝ) : ℂ)⁻¹ / cutSqrt harmonicEdge z') *
    ((harmonicEdge : ℂ) ^ 2 - ζ * z' + cutSqrt harmonicEdge ζ * cutSqrt harmonicEdge z') /
    (ζ - z') ^ 2
  obtain ⟨F', hF⟩ : ∃ F' : ℂ, HasDerivAt F F' (harmonicChar z t) := ⟨_,
    (((((hasDerivAt_const _ ((harmonicEdge : ℂ) ^ 2)).sub ((hasDerivAt_id _).mul_const z')).add
      ((hasDerivAt_cutSqrt_of_notMem_Icc harmonicEdge_pos
        (harmonicChar_notMem_Icc hz ht)).mul_const (cutSqrt harmonicEdge z'))).const_mul _).div
      (((hasDerivAt_id _).sub_const z').pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hdisj)))⟩
  have hsz := cutSqrt_ne_zero_of_notMem_Icc harmonicEdge_pos hz
  have hsz' := cutSqrt_ne_zero_of_notMem_Icc harmonicEdge_pos hz'
  have hG (w : ℂ) (hw : w ∉ ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) (s : ℝ) :
      cutSqrt harmonicEdge w * harmonicGamma β N s w z' = F (harmonicChar w s) := by
    simp only [harmonicGamma_apply, claimedDynResolventCorr_def, Polynomial.map_one,
      Polynomial.eval_one, div_one, F]
    field_simp [cutSqrt_ne_zero_of_notMem_Icc harmonicEdge_pos hw, hsz']
  have hdt := (((hF.scomp t (hasDerivAt_harmonicChar_time hz ht)).const_mul
    (cutSqrt harmonicEdge z)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      ((inv_mul_eq_iff_eq_mul₀ hsz).mpr (hG z hz s).symm).symm)).deriv
  have hds : HasDerivAt (fun w : ℂ ↦ eval w (Polynomial.map (algebraMap ℝ ℂ) 1) *
      cutSqrt harmonicEdge w * harmonicGamma β N t w z' - 0)
      ((cutSqrt harmonicEdge (harmonicChar z t) / cutSqrt harmonicEdge z) * F') z :=
    ((hF.scomp z (hasDerivAt_harmonicChar_space hz ht)).congr_of_eventuallyEq (by
      filter_upwards [(isClosed_ofReal_Icc_cut harmonicEdge).isOpen_compl.mem_nhds hz] with w hw
      simpa only [Polynomial.map_one, Polynomial.eval_one, one_mul, sub_zero,
        Function.comp_apply] using hG w hw t)).congr_deriv (by rw [smul_eq_mul])
  rw [hdt, hds.deriv]; ring
/-- Large-`t` limit `e^t Γ(a cosh χ, a cosh χ'; t) → (β N^2)⁻¹ e^{-χ-χ'}/(sinh χ sinh χ')`. -/
theorem tendsto_exp_mul_harmonicGamma_atTop (β N : ℝ) {χ χ' : ℂ}
    (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (t : ℂ) *
      harmonicGamma β N t ((harmonicEdge : ℂ) * Complex.cosh χ)
        ((harmonicEdge : ℂ) * Complex.cosh χ'))
      atTop (𝓝 (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (Complex.exp (-χ) / Complex.sinh χ) *
        (Complex.exp (-χ') / Complex.sinh χ'))) := by
  have hcob := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_harmonicChar_atTop_time (ofReal_mul_cosh_notMem_Icc harmonicEdge_pos hχ))
  have hexp : Tendsto (fun t : ℝ ↦ exp (-((t : ℂ) + χ + χ'))) atTop (𝓝 0) := by
    simp_rw [show ∀ t : ℝ, exp (-((t : ℂ) + χ + χ')) =
      ((Real.exp (-t) : ℝ) : ℂ) * exp (-(χ + χ')) by
      intro t; rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring]
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).mul_const (exp (-(χ + χ')))
  have hconst := (tendsto_const_nhds (x := ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (exp (-χ) / sinh χ) *
    (exp (-χ') / sinh χ'))).mul
    ((((tendsto_const_nhds (x := (1 : ℂ))).sub hexp).pow 2).inv₀ (by norm_num))
  rw [sub_zero, one_pow, inv_one, mul_one] at hconst; refine hconst.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hcob.eventually_gt_atTop ‖(harmonicEdge : ℂ) * cosh χ'‖] with t ht hgt
  have hne : cosh ((t : ℂ) + χ) ≠ cosh χ' := fun h ↦ lt_irrefl _ (by
    rwa [harmonicChar_cosh hχ, h] at hgt)
  have h1ne : 1 - exp (-((t : ℂ) + χ + χ')) ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) <| by
    have hn : ‖exp (-((t : ℂ) + χ + χ'))‖ < 1 := by
      rw [norm_exp, show (-((t : ℂ) + χ + χ')).re = -t - (χ.re + χ'.re) by simp; ring]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    rwa [← sub_eq_zero.mp h0, norm_one] at hn
  have hsinh2 : sinh (((t : ℂ) + χ + χ') / 2) ^ 2 =
      exp (t : ℂ) * exp χ * exp χ' * (1 - exp (-((t : ℂ) + χ + χ'))) ^ 2 / 4 := by
    rw [show sinh (((t : ℂ) + χ + χ') / 2) = exp (((t : ℂ) + χ + χ') / 2) *
        (1 - exp (-((t : ℂ) + χ + χ'))) / 2 by
      rw [sinh, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring_nf, div_pow, mul_pow,
      ← Complex.exp_nat_mul, show (2 : ℕ) * (((t : ℂ) + χ + χ') / 2) = (t : ℂ) + χ + χ' by
        push_cast; ring, Complex.exp_add, Complex.exp_add]; norm_num
  rw [harmonicGamma_cosh ht hχ hχ' hne, hsinh2, Complex.exp_neg χ, Complex.exp_neg χ']
  rcases eq_or_ne β 0 with rfl | hβ <;> [simp; rcases eq_or_ne N 0 with rfl | hN <;>
    [simp; (push_cast; field_simp [h1ne, sinh_ne_zero_of_re_pos hχ,
      sinh_ne_zero_of_re_pos hχ', hβ, hN, Complex.exp_ne_zero])]]
private theorem two_sub_sq_pos {lam : ℝ} (hlam : |lam| < harmonicEdge) : 0 < 2 - lam ^ 2 := by
  have := sq_lt_sq.mpr (hlam.trans_eq (abs_of_pos harmonicEdge_pos).symm)
  rw [harmonicEdge_sq] at this; linarith
/-- Exact rational-in-`cosh` harmonic dynamical density correlation `C(λ, λ'; t)`. -/
noncomputable def harmonicDensityCorr (β N t lam lamp : ℝ) : ℝ :=
  (-4 - 4 * lam ^ 2 * lamp ^ 2 + lam * lamp * (7 + 2 * (lam ^ 2 + lamp ^ 2)) * Real.cosh t -
    4 * (lam ^ 2 + lamp ^ 2 - 1) * Real.cosh (2 * t) + lam * lamp * Real.cosh (3 * t)) /
    (2 * Real.pi ^ 2 * β * N ^ 2 * Real.sqrt ((2 - lam ^ 2) * (2 - lamp ^ 2)) *
      (lam ^ 2 + lamp ^ 2 - 1 - 2 * lam * lamp * Real.cosh t + Real.cosh (2 * t)) ^ 2)
/-- Unfolding identity for `harmonicDensityCorr`. -/
theorem harmonicDensityCorr_def (β N t lam lamp : ℝ) : harmonicDensityCorr β N t lam lamp =
    (-4 - 4 * lam ^ 2 * lamp ^ 2 + lam * lamp * (7 + 2 * (lam ^ 2 + lamp ^ 2)) * Real.cosh t -
      4 * (lam ^ 2 + lamp ^ 2 - 1) * Real.cosh (2 * t) + lam * lamp * Real.cosh (3 * t)) /
      (2 * Real.pi ^ 2 * β * N ^ 2 * Real.sqrt ((2 - lam ^ 2) * (2 - lamp ^ 2)) *
        (lam ^ 2 + lamp ^ 2 - 1 - 2 * lam * lamp * Real.cosh t + Real.cosh (2 * t)) ^ 2) := (rfl)
/-- Repaired trigonometric harmonic dynamical density correlation (`(8 π^2 β N^2)⁻¹`). -/
noncomputable def harmonicDensityCorrTrig (β N t theta thetap : ℝ) : ℝ :=
  (8 * Real.pi ^ 2 * β * N ^ 2)⁻¹ * (Real.sin theta * Real.sin thetap)⁻¹ *
    (((Complex.sinh (((t : ℂ) + Complex.I * ((theta + thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re +
      ((Complex.sinh (((t : ℂ) + Complex.I * ((theta - thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re)
/-- Unfolding identity for `harmonicDensityCorrTrig`. -/
theorem harmonicDensityCorrTrig_def (β N t theta thetap : ℝ) :
    harmonicDensityCorrTrig β N t theta thetap =
      (8 * Real.pi ^ 2 * β * N ^ 2)⁻¹ * (Real.sin theta * Real.sin thetap)⁻¹ *
        (((Complex.sinh (((t : ℂ) + Complex.I * ((theta + thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re +
          ((Complex.sinh (((t : ℂ) + Complex.I * ((theta - thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re) :=
  (rfl)
/-- Equal-time evaluation `C(λ, λ'; 0) = C_eq(λ, λ')` for `|λ| ≤ √2` and `λ ≠ λ'`. -/
theorem harmonicDensityCorr_zero {β N lam lamp : ℝ}
    (hlam : |lam| ≤ harmonicEdge) (hne : lam ≠ lamp) :
    harmonicDensityCorr β N 0 lam lamp = brezinZeeKernel β N harmonicEdge lam lamp := by
  rw [harmonicDensityCorr_def, brezinZeeKernel_def, harmonicEdge_sq]
  have h1 : 0 ≤ 2 - lam ^ 2 := by
    have := sq_le_sq.mpr (hlam.trans_eq (abs_of_pos harmonicEdge_pos).symm)
    rw [harmonicEdge_sq] at this; linarith
  simp only [mul_zero, Real.cosh_zero, mul_one, Real.sqrt_mul h1 _,
    show lam ^ 2 + lamp ^ 2 - 1 - 2 * lam * lamp + 1 = (lam - lamp) ^ 2 by ring]
  rcases eq_or_ne (Real.sqrt (2 - lam ^ 2) * Real.sqrt (2 - lamp ^ 2)) 0 with h0 | h0
  · simp [h0]
  · rcases eq_or_ne β 0 with rfl | hβ <;> [simp; rcases eq_or_ne N 0 with rfl | hN <;>
      [simp; (field_simp [sub_ne_zero.mpr hne, h0, hβ, hN, Real.pi_ne_zero]; ring)]]
private theorem re_inv_sinh_sq_add_I_mul (t α : ℝ) (hnd : Real.cosh t - Real.cos α ≠ 0) :
    ((sinh (((t : ℂ) + I * (α : ℂ)) / 2) ^ 2)⁻¹).re =
      2 * (Real.cosh t * Real.cos α - 1) / (Real.cosh t - Real.cos α) ^ 2 := by
  set S := Real.sinh (t / 2) * Real.cos (α / 2); set C := Real.cosh (t / 2) * Real.sin (α / 2)
  have hsinh : sinh (((t : ℂ) + I * (α : ℂ)) / 2) = (S : ℂ) + I * (C : ℂ) := by
    rw [show ((t : ℂ) + I * (α : ℂ)) / 2 = ((t / 2 : ℝ) : ℂ) + I * ((α / 2 : ℝ) : ℂ) by
      push_cast; ring, sinh_add, cosh_I_mul, sinh_I_mul, ← ofReal_sinh, ← ofReal_cosh]
    dsimp [S, C]; push_cast; ring
  have hc2 : Real.cosh t = 2 * Real.sinh (t / 2) ^ 2 + 1 := by
    have := Real.cosh_add (t / 2) (t / 2); rw [add_halves] at this
    linear_combination this + Real.cosh_sq_sub_sinh_sq (t / 2)
  have ha2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_add (α / 2) (α / 2); rw [add_halves] at this
    linear_combination this + Real.sin_sq_add_cos_sq (α / 2)
  have hadd : S ^ 2 + C ^ 2 = (Real.cosh t - Real.cos α) / 2 := by
    dsimp [S, C]; rw [hc2, ha2]; linear_combination Real.sinh (t / 2) ^ 2 *
      Real.sin_sq_add_cos_sq (α / 2) + Real.sin (α / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (t / 2)
  have hsub : S ^ 2 - C ^ 2 = (Real.cosh t * Real.cos α - 1) / 2 := by
    dsimp [S, C]; rw [hc2, ha2]; linear_combination Real.sinh (t / 2) ^ 2 *
      Real.sin_sq_add_cos_sq (α / 2) - Real.sin (α / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (t / 2)
  rw [inv_re, map_pow normSq, hsinh, show normSq ((S : ℂ) + I * (C : ℂ)) = S ^ 2 + C ^ 2 by
      simp [normSq_apply, sq], show (((S : ℂ) + I * (C : ℂ)) ^ 2).re = S ^ 2 - C ^ 2 by
      simp [sq], hadd, hsub]; field_simp [hnd]
private theorem cosh_sub_cos_ne_zero {t α : ℝ} (ht : 0 ≤ t) (h0 : t = 0 → Real.cos α ≠ 1) :
    Real.cosh t - Real.cos α ≠ 0 := ht.eq_or_lt.elim
  (fun h ↦ by simp [← h, sub_ne_zero, (h0 h.symm).symm])
  (fun hp ↦ by linarith [Real.one_lt_cosh.mpr hp.ne', Real.cos_le_one α])
private theorem harmonicDensityCorr_alg (u c cp s sp : ℝ) (hs : s ^ 2 = 1 - c ^ 2)
    (hsp : sp ^ 2 = 1 - cp ^ 2) : 32 * ((u * (c * cp - s * sp) - 1) * (u - (c * cp + s * sp)) ^ 2
      + (u - (c * cp - s * sp)) ^ 2 * (u * (c * cp + s * sp) - 1)) = 8 * (4 * (-1 - 4 * c ^ 2 *
      cp ^ 2) + 2 * u * c * cp * (7 + 4 * (c ^ 2 + cp ^ 2)) - 4 * (2 * (c ^ 2 + cp ^ 2) - 1) *
      (2 * u ^ 2 - 1) + 2 * u * c * cp * (4 * u ^ 2 - 3)) := by
  have h1 : 2 * (u * (c * cp - s * sp) - 1) * (u - (c * cp + s * sp)) ^ 2 +
      2 * (u * (c * cp + s * sp) - 1) * (u - (c * cp - s * sp)) ^ 2 = 4 * ((u * c * cp - 1) *
      ((u - c * cp) ^ 2 + s ^ 2 * sp ^ 2) + 2 * u * (u - c * cp) * s ^ 2 * sp ^ 2) := by ring
  linear_combination 16 * h1 + 64 * ((u * c * cp - 1) * (1 - c ^ 2) + 2 * u * (u - c * cp) *
    (1 - c ^ 2)) * hsp + 64 * ((u * c * cp - 1) * sp ^ 2 + 2 * u * (u - c * cp) * sp ^ 2) * hs
/-- Equivalence between the repaired trigonometric correlation formula (`(8 π^2 β N^2)⁻¹`) and
the rational-in-`cosh` density correlation `harmonicDensityCorr`. -/
theorem harmonicDensityCorrTrig_eq_harmonicDensityCorr {β N t theta thetap : ℝ}
    (htheta : theta ∈ Set.Ioo 0 Real.pi) (hthetap : thetap ∈ Set.Ioo 0 Real.pi)
    (ht : 0 ≤ t) (hne : t ≠ 0 ∨ Real.cos theta ≠ Real.cos thetap) :
    harmonicDensityCorrTrig β N t theta thetap =
      harmonicDensityCorr β N t (harmonicEdge * Real.cos theta)
        (harmonicEdge * Real.cos thetap) := by
  have hst := Real.sin_pos_of_mem_Ioo htheta; have hstp := Real.sin_pos_of_mem_Ioo hthetap
  have hnd1 := cosh_sub_cos_ne_zero (α := theta + thetap) ht fun _ hc ↦ by
    linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [htheta.1, hthetap.1, Real.pi_pos])
      (by linarith [htheta.2, hthetap.2])).mp hc, htheta.1, hthetap.1]
  have hnd2 := cosh_sub_cos_ne_zero (α := theta - thetap) ht fun h0 hc ↦ (hne.resolve_left
    (not_not.mpr h0)) (by rw [sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [htheta.1, hthetap.2, Real.pi_pos]) (by linarith [htheta.2, hthetap.1,
        Real.pi_pos])).mp hc)])
  have hs_sq : Real.sin theta ^ 2 = 1 - Real.cos theta ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq theta]
  have hsp_sq : Real.sin thetap ^ 2 = 1 - Real.cos thetap ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq thetap]
  have hc2 : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
    rw [Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq t
  have hprod : harmonicEdge * Real.cos theta * (harmonicEdge * Real.cos thetap) =
      2 * Real.cos theta * Real.cos thetap := by
    linear_combination Real.cos theta * Real.cos thetap * harmonicEdge_sq
  have hsqrt : Real.sqrt ((2 - 2 * Real.cos theta ^ 2) * (2 - 2 * Real.cos thetap ^ 2)) =
      2 * Real.sin theta * Real.sin thetap := by
    have hsq : (2 - 2 * Real.cos theta ^ 2) * (2 - 2 * Real.cos thetap ^ 2) =
        (2 * Real.sin theta * Real.sin thetap) ^ 2 := by
      linear_combination -4 * (1 - Real.cos theta ^ 2) * hsp_sq - 4 * Real.sin thetap ^ 2 * hs_sq
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [harmonicDensityCorrTrig_def, re_inv_sinh_sq_add_I_mul t _ hnd1,
    re_inv_sinh_sq_add_I_mul t _ hnd2, harmonicDensityCorr_def]
  simp only [mul_pow, harmonicEdge_sq]
  rw [hsqrt, show 2 * Real.cos theta ^ 2 + 2 * Real.cos thetap ^ 2 - 1 - 2 * (harmonicEdge *
        Real.cos theta) * (harmonicEdge * Real.cos thetap) * Real.cosh t + Real.cosh (2 * t) =
      2 * (Real.cosh t - Real.cos (theta + thetap)) * (Real.cosh t - Real.cos (theta - thetap)) by
      rw [Real.cos_add, Real.cos_sub, hc2, mul_assoc 2, hprod]
      linear_combination 2 * Real.sin theta ^ 2 * hsp_sq + 2 * (1 - Real.cos thetap ^ 2) * hs_sq]
  rcases eq_or_ne β 0 with rfl | hβ; · simp
  rcases eq_or_ne N 0 with rfl | hN; · simp
  rw [Real.cos_add] at hnd1; rw [Real.cos_sub] at hnd2
  rw [Real.cos_add, Real.cos_sub, hc2, Real.cosh_three_mul, hprod]
  field_simp [hβ, hN, Real.pi_ne_zero, hst.ne', hstp.ne', hnd1, hnd2]
  convert harmonicDensityCorr_alg (Real.cosh t) (Real.cos theta) (Real.cos thetap)
    (Real.sin theta) (Real.sin thetap) hs_sq hsp_sq using 1 <;> ring
/-- Repaired trigonometric factor `(8 π^2 β N^2)⁻¹` for `Eq. (61)` (`mainNPB.tex:537`, matching
`Eq. (62)` at `mainNPB.tex:548`) differs from the printed `(4 π β N^2)⁻¹`. -/
theorem repaired_eq61_factor_ne_paper {β N : ℝ} (hβ : β ≠ 0) (hN : N ≠ 0) :
    (8 * Real.pi ^ 2 * β * N ^ 2)⁻¹ ≠ (4 * Real.pi * β * N ^ 2)⁻¹ := fun h ↦ by
  linarith [Real.two_le_pi, (mul_eq_zero.mp (show 4 * Real.pi * β * N ^ 2 * (2 * Real.pi - 1) = 0
    by linear_combination inv_inj.mp h)).resolve_left
    (mul_ne_zero (mul_ne_zero (by positivity) hβ) (pow_ne_zero 2 hN))]
private theorem exists_angle_of_abs_lt {lam : ℝ} (hlam : |lam| < harmonicEdge) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, harmonicEdge * Real.cos θ = lam := by
  have hm : lam / harmonicEdge ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [abs_div, abs_of_pos harmonicEdge_pos]; exact (div_lt_one harmonicEdge_pos).mpr hlam)
  exact ⟨Real.arccos (lam / harmonicEdge), ⟨Real.arccos_pos.mpr hm.2, Real.arccos_lt_pi.mpr hm.1⟩,
    by rw [Real.cos_arccos hm.1.le hm.2.le, mul_div_cancel₀ _ harmonicEdge_pos.ne']⟩
private theorem tendsto_im_shift_cutSqrt_pair (sg θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hsg : sg = -1 ∨ sg = 1) : let l : ℝ := harmonicEdge * Real.cos θ
    let χ : ℂ := (sg : ℂ) * I * (θ : ℂ)
    cosh χ = (Real.cos θ : ℂ) ∧ sinh χ = (sg : ℂ) * I * (Real.sin θ : ℂ) ∧ sinh χ ≠ 0 ∧
      Tendsto (fun ε : ℝ ↦ (l : ℂ) + (sg : ℂ) * I * (ε : ℂ)) (𝓝[>] 0)
        (𝓝 ((harmonicEdge : ℂ) * cosh χ)) ∧
      Tendsto (fun ε : ℝ ↦ cutSqrt harmonicEdge ((l : ℂ) + (sg : ℂ) * I * (ε : ℂ))) (𝓝[>] 0)
        (𝓝 ((harmonicEdge : ℂ) * sinh χ)) := by
  intro l χ
  have htrig : cosh χ = (Real.cos θ : ℂ) ∧ sinh χ = (sg : ℂ) * I * (Real.sin θ : ℂ) := by
    rcases hsg with rfl | rfl <;> simp [χ, cosh_I_mul, sinh_I_mul, cosh_neg, sinh_neg]
  have hle : |l| ≤ harmonicEdge := by
    simpa [l, abs_mul, abs_of_pos harmonicEdge_pos] using
      mul_le_of_le_one_right harmonicEdge_pos.le (Real.abs_cos_le_one θ)
  have hsin : harmonicEdge * Real.sin θ = Real.sqrt (harmonicEdge ^ 2 - l ^ 2) := by
    rw [show harmonicEdge ^ 2 - l ^ 2 = (harmonicEdge * Real.sin θ) ^ 2 by
      rw [show l = harmonicEdge * Real.cos θ from rfl, mul_pow, mul_pow, harmonicEdge_sq]
      linear_combination 2 * (Real.sin_sq_add_cos_sq θ).symm,
      Real.sqrt_sq (mul_nonneg harmonicEdge_pos.le (Real.sin_pos_of_mem_Ioo hθ).le)]
  refine ⟨htrig.1, htrig.2, htrig.2 ▸ mul_ne_zero (mul_ne_zero (ofReal_ne0
    (by rcases hsg with rfl | rfl <;> norm_num)) I_ne_zero)
    (ofReal_ne0 (Real.sin_pos_of_mem_Ioo hθ).ne'), ?_, ?_⟩
  · rw [htrig.1, ← ofReal_mul]; exact Tendsto.mono_left (by simpa [l] using ((by fun_prop :
      Continuous fun ε : ℝ ↦ (l : ℂ) + (sg : ℂ) * I * (ε : ℂ)).continuousAt (x := 0)).tendsto)
      nhdsWithin_le_nhds
  · rw [show (harmonicEdge : ℂ) * sinh χ = (sg : ℂ) * I * (Real.sqrt (harmonicEdge ^ 2 - l ^ 2) :
      ℂ) by rw [htrig.2, ← hsin]; push_cast; ring]
    rcases hsg with rfl | rfl
    · simpa [sub_eq_add_neg, neg_mul] using tendsto_cutSqrt_sub_im_nhdsWithin harmonicEdge_pos hle
    · simpa [one_mul] using tendsto_cutSqrt_add_im_nhdsWithin harmonicEdge_pos hle
private theorem tendsto_harmonicGamma_im_shift (β N t : ℝ) (ht : 0 < t) {theta thetap : ℝ}
    (htheta : theta ∈ Set.Ioo 0 Real.pi) (hthetap : thetap ∈ Set.Ioo 0 Real.pi) (sg₁ sg₂ : ℝ)
    (h1 : sg₁ = -1 ∨ sg₁ = 1) (h2 : sg₂ = -1 ∨ sg₂ = 1) : Tendsto (fun p : ℝ × ℝ ↦
      harmonicGamma β N t ((harmonicEdge * Real.cos theta : ℂ) + (sg₁ : ℂ) * I * (p.1 : ℂ))
        ((harmonicEdge * Real.cos thetap : ℂ) + (sg₂ : ℂ) * I * (p.2 : ℂ)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (((4 * β * N ^ 2 : ℝ) : ℂ)⁻¹ * (-(((sg₁ * sg₂ : ℝ) : ℂ) *
        ((Real.sin theta * Real.sin thetap : ℝ) : ℂ)) * sinh (((t : ℂ) + I *
          ((sg₁ * theta + sg₂ * thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹)) := by
  let χ₁ : ℂ := (sg₁ : ℂ) * I * (theta : ℂ); let χ₂ : ℂ := (sg₂ : ℂ) * I * (thetap : ℂ)
  let ξ₁ : ℂ := (t : ℂ) + χ₁
  obtain ⟨_, hs1, hsz1, hz1, hcsz1⟩ := tendsto_im_shift_cutSqrt_pair sg₁ theta htheta h1
  obtain ⟨hc2, hs2, hsz2, hz2, hcsz2⟩ := tendsto_im_shift_cutSqrt_pair sg₂ thetap hthetap h2
  have hre : 0 < ξ₁.re := by rcases h1 with rfl | rfl <;> simp [ξ₁, χ₁, ht]
  have hnot_ζ := ofReal_mul_cosh_notMem_Icc harmonicEdge_pos hre
  have hζ1 : Tendsto (fun ε : ℝ ↦ harmonicChar (((harmonicEdge * Real.cos theta : ℝ) : ℂ) +
      (sg₁ : ℂ) * I * (ε : ℂ)) t) (𝓝[>] 0) (𝓝 ((harmonicEdge : ℂ) * cosh ξ₁)) :=
    (((hz1.mul_const (cosh (t : ℂ))).add (hcsz1.mul_const (sinh (t : ℂ)))).congr fun _ ↦
      (harmonicChar_apply _ _).symm).trans_eq (by simp [ξ₁, cosh_add]; ring)
  have hcsζ1 : Tendsto (fun ε : ℝ ↦ cutSqrt harmonicEdge (harmonicChar
      (((harmonicEdge * Real.cos theta : ℝ) : ℂ) + (sg₁ : ℂ) * I * (ε : ℂ)) t)) (𝓝[>] 0)
      (𝓝 ((harmonicEdge : ℂ) * sinh ξ₁)) := by
    simpa [Function.comp_def, cutSqrt_cosh harmonicEdge_pos.ne' hre] using
      (continuousAt_cutSqrt_of_notMem_Icc harmonicEdge_pos hnot_ζ).tendsto.comp hζ1
  have hne_cosh : cosh ξ₁ ≠ cosh χ₂ := fun heq ↦ hnot_ζ ⟨harmonicEdge * Real.cos thetap,
    abs_le.mp (by simpa [abs_mul, abs_of_pos harmonicEdge_pos] using
      mul_le_of_le_one_right harmonicEdge_pos.le (Real.abs_cos_le_one thetap)),
    by rw [heq, hc2]; push_cast; rfl⟩
  have haC := ofReal_ne0 harmonicEdge_pos.ne'
  obtain ⟨hsin, hsinp⟩ := sinh_half_ne_of_cosh_ne hne_cosh
  have hquot := ((((tendsto_const_nhds (x := (harmonicEdge : ℂ) ^ 2)).sub
      ((hζ1.comp tendsto_fst).mul (hz2.comp tendsto_snd))).add
      ((hcsζ1.comp tendsto_fst).mul (hcsz2.comp tendsto_snd))).const_mul
    (-((β * N ^ 2 : ℝ) : ℂ)⁻¹)).div (((hcsz1.comp tendsto_fst).mul (hcsz2.comp tendsto_snd)).mul
      (((hζ1.comp tendsto_fst).sub (hz2.comp tendsto_snd)).pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero haC hsz1) (mul_ne_zero haC hsz2))
      (pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hne_cosh (mul_left_cancel₀ haC h))))
  rw [claimedDynResolventCorr_one_cosh_core β N harmonicEdge harmonicEdge_pos.ne' ξ₁ χ₁ χ₂ hsin
      hsinp hsz1 hsz2, show 2 * β * N ^ 2 * harmonicEdge ^ 2 = 4 * β * N ^ 2 by
      rw [harmonicEdge_sq]; ring, hs1, hs2, show sinh ((ξ₁ + χ₂) / 2) = sinh (((t : ℂ) + I *
        ((sg₁ * theta + sg₂ * thetap : ℝ) : ℂ)) / 2) by dsimp [ξ₁, χ₁, χ₂]; push_cast; ring,
    show (sg₁ : ℂ) * I * (Real.sin theta : ℂ) * ((sg₂ : ℂ) * I * (Real.sin thetap : ℂ)) =
      -(((sg₁ * sg₂ : ℝ) : ℂ) * ((Real.sin theta * Real.sin thetap : ℝ) : ℂ)) by
      simp only [ofReal_mul]; linear_combination (sg₁ : ℂ) * (sg₂ : ℂ) * (Real.sin theta : ℂ) *
        (Real.sin thetap : ℂ) * I_sq] at hquot
  refine hquot.congr fun p ↦ ?_
  simp only [Function.comp_def, Pi.div_apply, harmonicGamma_apply, claimedDynResolventCorr_def,
    Polynomial.map_one, Polynomial.eval_one, div_one, mul_one, ofReal_mul]
/-- Sokhotski discontinuity inversion of `harmonicGamma` yields `harmonicDensityCorr` for `t > 0`
and `|λ|, |λ'| < √2`. -/
theorem tendsto_sokhotski_harmonicGamma_eq_harmonicDensityCorr {β N t lam lamp : ℝ}
    (ht : 0 < t) (hlam : |lam| < harmonicEdge) (hlamp : |lamp| < harmonicEdge) :
    Tendsto (fun p : ℝ × ℝ ↦ ((2 * Complex.I * (Real.pi : ℂ)) ^ 2)⁻¹ *
        (harmonicGamma β N t ((lam : ℂ) - Complex.I * (p.1 : ℂ))
            ((lamp : ℂ) - Complex.I * (p.2 : ℂ)) -
          harmonicGamma β N t ((lam : ℂ) - Complex.I * (p.1 : ℂ))
            ((lamp : ℂ) + Complex.I * (p.2 : ℂ)) -
          harmonicGamma β N t ((lam : ℂ) + Complex.I * (p.1 : ℂ))
            ((lamp : ℂ) - Complex.I * (p.2 : ℂ)) +
          harmonicGamma β N t ((lam : ℂ) + Complex.I * (p.1 : ℂ))
            ((lamp : ℂ) + Complex.I * (p.2 : ℂ))))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (harmonicDensityCorr β N t lam lamp : ℂ)) := by
  obtain ⟨theta, htheta, hcos⟩ := exists_angle_of_abs_lt hlam
  obtain ⟨thetap, hthetap, hcosp⟩ := exists_angle_of_abs_lt hlamp
  rw [← hcos, ← hcosp, ← harmonicDensityCorrTrig_eq_harmonicDensityCorr htheta hthetap ht.le
    (Or.inl ht.ne'), harmonicDensityCorrTrig_def]
  have hT := tendsto_harmonicGamma_im_shift β N t ht htheta hthetap
  have hcomb := ((((hT (-1) (-1) (Or.inl rfl) (Or.inl rfl)).sub
    (hT (-1) 1 (Or.inl rfl) (Or.inr rfl))).sub (hT 1 (-1) (Or.inr rfl) (Or.inl rfl))).add
    (hT 1 1 (Or.inr rfl) (Or.inr rfl))).const_mul ((2 * I * (Real.pi : ℂ)) ^ 2)⁻¹
  convert hcomb using 2
  · simp only [ofReal_neg, ofReal_one, ofReal_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  · rcases eq_or_ne β 0 with rfl | hβ; · simp
    rcases eq_or_ne N 0 with rfl | hN; · simp
    have hre_fn (α : ℝ) : (sinh (((t : ℂ) + I * ((-α : ℝ) : ℂ)) / 2) ^ 2)⁻¹ +
        (sinh (((t : ℂ) + I * (α : ℂ)) / 2) ^ 2)⁻¹ =
        (2 : ℂ) * (((sinh (((t : ℂ) + I * (α : ℂ)) / 2) ^ 2)⁻¹).re : ℂ) := by
      set z : ℂ := ((t : ℂ) + I * (α : ℂ)) / 2
      rw [show ((t : ℂ) + I * ((-α : ℝ) : ℂ)) / 2 = starRingEnd ℂ z by
        simp [z, map_div₀, map_add, map_mul, conj_ofReal, map_ofNat], sinh_conj, ← map_pow,
        ← map_inv₀, add_comm, add_conj]; norm_num
    simp only [neg_mul, mul_neg, one_mul, neg_neg, ofReal_one, ofReal_neg, inv_neg, mul_inv,
      ofReal_mul, ofReal_inv, ofReal_pow, ofReal_ofNat]
    rw [show -theta + -thetap = -(theta + thetap) by ring,
      show -theta + thetap = -(theta - thetap) by ring,
      show theta + -thetap = theta - thetap by ring,
      eq_sub_of_add_eq (hre_fn (theta + thetap)), eq_sub_of_add_eq (hre_fn (theta - thetap))]
    field_simp [hβ, hN, ofReal_ne0 Real.pi_ne_zero,
      ofReal_ne0 (Real.sin_pos_of_mem_Ioo htheta).ne',
      ofReal_ne0 (Real.sin_pos_of_mem_Ioo hthetap).ne', I_ne_zero]
    rw [I_sq, ofReal_add]; ring
/-- Large-`t` asymptotic `e^t C(λ, λ'; t) → (π^2 β N^2)⁻¹ λ λ' / (√(2 - λ^2) √(2 - λ'^2))`. -/
theorem tendsto_exp_mul_harmonicDensityCorr_atTop (β N : ℝ) {lam lamp : ℝ}
    (hlam : |lam| < harmonicEdge) (hlamp : |lamp| < harmonicEdge) :
    Tendsto (fun t : ℝ ↦ Real.exp t * harmonicDensityCorr β N t lam lamp) atTop
      (𝓝 ((Real.pi ^ 2 * β * N ^ 2)⁻¹ * (lam * lamp) /
        (Real.sqrt (2 - lam ^ 2) * Real.sqrt (2 - lamp ^ 2)))) := by
  have h1 := two_sub_sq_pos hlam; have h2 := two_sub_sq_pos hlamp
  rcases eq_or_ne β 0 with rfl | hβ; · simp [harmonicDensityCorr_def]
  rcases eq_or_ne N 0 with rfl | hN; · simp [harmonicDensityCorr_def]
  let num : ℝ → ℝ := fun u ↦ (-4 - 4 * lam ^ 2 * lamp ^ 2) * u ^ 3 +
    lam * lamp * (7 + 2 * (lam ^ 2 + lamp ^ 2)) * (1 + u ^ 2) / 2 * u ^ 2 -
    4 * (lam ^ 2 + lamp ^ 2 - 1) * (1 + u ^ 4) / 2 * u + lam * lamp * (1 + u ^ 6) / 2
  let den : ℝ → ℝ := fun u ↦ (lam ^ 2 + lamp ^ 2 - 1) * u ^ 2 - lam * lamp * (1 + u ^ 2) * u +
    (1 + u ^ 4) / 2
  let K : ℝ :=
    2 * Real.pi ^ 2 * (β * N ^ 2) * (Real.sqrt (2 - lam ^ 2) * Real.sqrt (2 - lamp ^ 2))
  have hden0 : den 0 = 1 / 2 := by dsimp [den]; ring
  have hK0 : K * den 0 ^ 2 ≠ 0 := by rw [hden0]; dsimp [K]; positivity
  have hlim := ((by fun_prop : Continuous num).continuousAt.div
    (by fun_prop : Continuous fun u ↦ K * den u ^ 2).continuousAt hK0).tendsto.comp
    (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
  rw [show (num / fun u ↦ K * den u ^ 2) 0 = (Real.pi ^ 2 * β * N ^ 2)⁻¹ * (lam * lamp) /
    (Real.sqrt (2 - lam ^ 2) * Real.sqrt (2 - lamp ^ 2)) by dsimp [num, den, K]; ring_nf] at hlim
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def, Pi.div_apply, num, den, K]
  rw [harmonicDensityCorr_def, Real.sqrt_mul h1.le (2 - lamp ^ 2)]
  simp only [Real.cosh_eq, Real.exp_neg, show (2 : ℝ) * t = t + t by ring,
    show (3 : ℝ) * t = t + (t + t) by ring, Real.exp_add]
  field_simp [(Real.exp_pos t).ne']
/-- Sign switch (short time): `C_eq(λ, λ') < 0` for all `|λ|, |λ'| < √2`, `λ ≠ λ'`. -/
theorem brezinZeeKernel_harmonic_neg {β N lam lamp : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hlam : |lam| < harmonicEdge) (hlamp : |lamp| < harmonicEdge) (hne : lam ≠ lamp) :
    brezinZeeKernel β N harmonicEdge lam lamp < 0 := by
  rw [brezinZeeKernel_def, harmonicEdge_sq]
  have h1 := two_sub_sq_pos hlam; have h2 := two_sub_sq_pos hlamp
  have hnum : 0 < 2 - lam * lamp := by
    have : |lam * lamp| < 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg lam, abs_nonneg lamp, harmonicEdge_sq]
    linarith [abs_lt.mp this]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hnum)
    (mul_pos (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
/-- Sign switch (large time): `C(λ, λ'; t) > 0` for large `t` whenever `λ λ' > 0`. -/
theorem harmonicDensityCorr_eventually_pos {β N lam lamp : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hlam : |lam| < harmonicEdge) (hlamp : |lamp| < harmonicEdge) (hprod : 0 < lam * lamp) :
    ∀ᶠ t : ℝ in atTop, 0 < harmonicDensityCorr β N t lam lamp := by
  have h1 := two_sub_sq_pos hlam; have h2 := two_sub_sq_pos hlamp
  filter_upwards [(tendsto_exp_mul_harmonicDensityCorr_atTop β N hlam hlamp).eventually_const_lt
    (by positivity : 0 < (Real.pi ^ 2 * β * N ^ 2)⁻¹ * (lam * lamp) /
      (Real.sqrt (2 - lam ^ 2) * Real.sqrt (2 - lamp ^ 2)))] with t ht
  exact pos_of_mul_pos_right ht (Real.exp_pos t).le


end Papers.arxiv_2511_05727
