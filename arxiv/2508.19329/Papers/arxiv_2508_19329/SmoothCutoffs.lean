module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.FreeFermionNoGo
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Smooth Momentum-Space Cutoff Functions and Periodized Non-Γ TRIM Bump

Formalization of the smooth non-analytic bump function `B(k, w)`, the smooth quantized-charge
transition function `g(k, α, ω)`, and the `2πℤ³`-periodized sum `∑_{α ≠ Γ} B(k - k_α, π/2)`
over the 7 non-Γ TRIMs used in Section 4.2 (`sec:nononsiteU(1)`) of `arXiv:2508.19329v1`.
-/

public section

namespace Papers.arxiv_2508_19329

/-! ## 1. Smooth Bump Function `B(k, w)` -/

/-- Smooth bump function `B(k, w)`, equal to `exp(|k|² / (|k|² - w²))` for `|k| < w` and `0`
for `|k| ≥ w`. -/
noncomputable def bumpFn (w : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  if 0 < w then Real.exp 1 * expNegInvGlue ((w ^ 2 - ∑ i : Fin 3, k i ^ 2) / w ^ 2) else 0

theorem bumpFn_eq_ite {w : ℝ} (hw : 0 < w) (k : Fin 3 → ℝ) :
    bumpFn w k = if ∑ i : Fin 3, k i ^ 2 < w ^ 2 then
      Real.exp ((∑ i : Fin 3, k i ^ 2) / ((∑ i : Fin 3, k i ^ 2) - w ^ 2)) else 0 := by
  simp only [bumpFn, hw, ↓reduceIte]; split_ifs with hlt
  · have hpos : 0 < (w ^ 2 - ∑ i : Fin 3, k i ^ 2) / w ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos hw)
    simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte, ← Real.exp_add]; congr 1
    have : w ^ 2 - ∑ i : Fin 3, k i ^ 2 ≠ 0 := by linarith
    have : (∑ i : Fin 3, k i ^ 2) - w ^ 2 ≠ 0 := by linarith
    have := hw.ne'; field_simp; ring
  · rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg w)),
      mul_zero]

@[fun_prop] theorem bumpFn_contDiff {w : ℝ} {n : ℕ∞} : ContDiff ℝ n (bumpFn w) := by
  change ContDiff ℝ n (fun k : Fin 3 → ℝ => if 0 < w then
    Real.exp 1 * expNegInvGlue ((w ^ 2 - ∑ i : Fin 3, k i ^ 2) / w ^ 2) else 0)
  split_ifs with hw
  · exact contDiff_const.mul (expNegInvGlue.contDiff.comp <| (contDiff_const.sub
      (ContDiff.sum fun i _ => (contDiff_pi.mp contDiff_id i).pow 2)).div_const _)
  · exact contDiff_const

@[fun_prop] theorem bumpFn_continuous (w : ℝ) : Continuous (bumpFn w) :=
  (bumpFn_contDiff (w := w) (n := 0)).continuous

theorem bumpFn_nonneg (w : ℝ) (k : Fin 3 → ℝ) : 0 ≤ bumpFn w k := by
  by_cases hw : 0 < w
  · simp only [bumpFn, hw, ↓reduceIte]
    exact mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)
  · simp [bumpFn, hw]

theorem bumpFn_zero_of_norm_ge {w : ℝ} (k : Fin 3 → ℝ)
    (h : w ≤ 0 ∨ w ^ 2 ≤ ∑ i : Fin 3, k i ^ 2) : bumpFn w k = 0 := by
  rcases h with hw | hge
  · simp [bumpFn, not_lt.mpr hw]
  · by_cases hw : 0 < w
    · rw [bumpFn_eq_ite hw, ite_eq_right_iff.mpr fun hlt => absurd hlt (not_lt.mpr hge)]
    · simp [bumpFn, hw]

theorem bumpFn_pos_of_norm_lt {w : ℝ} (hw : 0 < w) {k : Fin 3 → ℝ}
    (hlt : ∑ i : Fin 3, k i ^ 2 < w ^ 2) : 0 < bumpFn w k := by
  rw [bumpFn_eq_ite hw, ite_eq_left_iff.mpr fun h => absurd hlt h]; exact Real.exp_pos _

theorem bumpFn_at_zero {w : ℝ} (hw : 0 < w) : bumpFn w 0 = 1 := by
  rw [bumpFn_eq_ite hw, ite_eq_left_iff.mpr fun h => by simp [sq_pos_of_pos hw] at h]; simp

theorem bumpFn_le_one (w : ℝ) (k : Fin 3 → ℝ) : bumpFn w k ≤ 1 := by
  by_cases hw : 0 < w
  · rw [bumpFn_eq_ite hw]; split_ifs with hlt
    · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonneg_of_nonpos
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
    · norm_num
  · simp [bumpFn, hw]

theorem bumpFn_lt_one_of_ne_zero {w : ℝ} (hw : 0 < w) {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    bumpFn w k < 1 := by
  have hsum_pos : 0 < ∑ i : Fin 3, k i ^ 2 := by
    by_contra hle; rw [not_lt] at hle
    exact hk (funext fun i => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (k j))).mp (le_antisymm hle
      (Finset.sum_nonneg fun j _ => sq_nonneg (k j))) i (Finset.mem_univ i)))
  rw [bumpFn_eq_ite hw]; split_ifs with hlt
  · exact Real.exp_lt_one_iff.mpr (div_neg_of_pos_of_neg hsum_pos (by linarith))
  · norm_num

theorem bumpFn_neg (w : ℝ) (k : Fin 3 → ℝ) : bumpFn w (-k) = bumpFn w k := by simp [bumpFn]

theorem bumpFn_rotXY (w : ℝ) (k : Fin 3 → ℝ) : bumpFn w ![-k 0, -k 1, k 2] = bumpFn w k := by
  simp [bumpFn, Fin.sum_univ_three]

/-! ## 2. Smooth Transition Function `g(k, α, ω)` -/

/-- Smooth transition function `g(k, α, ω)` from `0` (`|k| ≤ α`) to `1` (`|k| ≥ α + ω`). -/
noncomputable def transitionFn (α ω : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  let r := Real.sqrt (∑ i : Fin 3, k i ^ 2)
  expNegInvGlue (r - α) / (expNegInvGlue (r - α) + expNegInvGlue (α + ω - r))

private theorem transitionFn_denom_pos {α ω : ℝ} (hω : 0 < ω) (k : Fin 3 → ℝ) :
    0 < expNegInvGlue (Real.sqrt (∑ i : Fin 3, k i ^ 2) - α) +
      expNegInvGlue (α + ω - Real.sqrt (∑ i : Fin 3, k i ^ 2)) := by
  rcases le_or_gt (Real.sqrt (∑ i : Fin 3, k i ^ 2) - α) 0 with h | h
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg _)

theorem transitionFn_eq_zero_of_le {α ω : ℝ} {k : Fin 3 → ℝ}
    (h : Real.sqrt (∑ i : Fin 3, k i ^ 2) ≤ α) : transitionFn α ω k = 0 := by
  simp [transitionFn, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h)]

theorem transitionFn_eq_one_of_ge {α ω : ℝ} (hω : 0 < ω) {k : Fin 3 → ℝ}
    (h : α + ω ≤ Real.sqrt (∑ i : Fin 3, k i ^ 2)) : transitionFn α ω k = 1 := by
  have hp : 0 < expNegInvGlue (Real.sqrt (∑ i : Fin 3, k i ^ 2) - α) :=
    expNegInvGlue.pos_of_pos (by linarith)
  dsimp only [transitionFn]
  rw [expNegInvGlue.zero_of_nonpos (show α + ω - Real.sqrt (∑ i, k i ^ 2) ≤ 0 by linarith),
    add_zero, div_self hp.ne']

theorem transitionFn_nonneg (α ω : ℝ) (k : Fin 3 → ℝ) : 0 ≤ transitionFn α ω k :=
  div_nonneg (expNegInvGlue.nonneg _) (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem transitionFn_le_one (α ω : ℝ) (k : Fin 3 → ℝ) : transitionFn α ω k ≤ 1 := by
  dsimp only [transitionFn]
  have h1 := expNegInvGlue.nonneg (Real.sqrt (∑ i : Fin 3, k i ^ 2) - α)
  have h2 := expNegInvGlue.nonneg (α + ω - Real.sqrt (∑ i : Fin 3, k i ^ 2))
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with hd | hd
  · rw [← hd, div_zero]; norm_num
  · exact (div_le_one hd).mpr (le_add_of_nonneg_right h2)

theorem transitionFn_pos_of_gt {α ω : ℝ} (hω : 0 < ω) {k : Fin 3 → ℝ}
    (h : α < Real.sqrt (∑ i : Fin 3, k i ^ 2)) : 0 < transitionFn α ω k :=
  div_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr h)) (@transitionFn_denom_pos α ω hω k)

theorem transitionFn_lt_one_of_lt {α ω : ℝ} {k : Fin 3 → ℝ}
    (h : Real.sqrt (∑ i : Fin 3, k i ^ 2) < α + ω) : transitionFn α ω k < 1 := by
  dsimp only [transitionFn]
  have h1 := expNegInvGlue.nonneg (Real.sqrt (∑ i : Fin 3, k i ^ 2) - α)
  have h2 := expNegInvGlue.pos_of_pos (by linarith : 0 < α + ω - Real.sqrt (∑ i : Fin 3, k i ^ 2))
  exact (div_lt_one (by linarith)).mpr (lt_add_of_pos_right _ h2)

theorem transitionFn_formula_interior {α ω : ℝ} {k : Fin 3 → ℝ}
    (h1 : α < Real.sqrt (∑ i : Fin 3, k i ^ 2)) (h2 : Real.sqrt (∑ i : Fin 3, k i ^ 2) < α + ω) :
    let r := Real.sqrt (∑ i : Fin 3, k i ^ 2)
    transitionFn α ω k = Real.exp (-(r - α)⁻¹) /
      (Real.exp (-(r - α)⁻¹) + Real.exp (-(ω - r + α)⁻¹)) := by
  dsimp only [transitionFn]
  have ha : ¬ Real.sqrt (∑ i : Fin 3, k i ^ 2) - α ≤ 0 := by linarith
  have hb : ¬ α + ω - Real.sqrt (∑ i : Fin 3, k i ^ 2) ≤ 0 := by linarith
  simp only [expNegInvGlue, ha, hb, ↓reduceIte]; congr 3; ring_nf

theorem transitionFn_neg (α ω : ℝ) (k : Fin 3 → ℝ) :
    transitionFn α ω (-k) = transitionFn α ω k := by simp [transitionFn]

theorem transitionFn_rotXY (α ω : ℝ) (k : Fin 3 → ℝ) :
    transitionFn α ω ![-k 0, -k 1, k 2] = transitionFn α ω k := by
  simp [transitionFn, Fin.sum_univ_three]

theorem transitionFn_contDiff_of_ne_zero {α ω : ℝ} (hω : 0 < ω) {k₀ : Fin 3 → ℝ} (hk₀ : k₀ ≠ 0)
    {n : ℕ∞} : ContDiffAt ℝ n (transitionFn α ω) k₀ := by
  have hsum : (∑ i : Fin 3, k₀ i ^ 2) ≠ 0 := fun h => hk₀ <| funext fun i => sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i))
  have hr : ContDiffAt ℝ n (fun k : Fin 3 → ℝ => Real.sqrt (∑ i : Fin 3, k i ^ 2)) k₀ :=
    ContDiffAt.sqrt (ContDiff.contDiffAt (ContDiff.sum fun i _ =>
      (contDiff_pi.mp contDiff_id i).pow 2)) hsum
  have hnum := expNegInvGlue.contDiff.contDiffAt.comp k₀ (hr.sub (contDiffAt_const (c := α)))
  have hden2 := expNegInvGlue.contDiff.contDiffAt.comp k₀ ((contDiffAt_const (c := α + ω)).sub hr)
  exact hnum.div (hnum.add hden2) (@transitionFn_denom_pos α ω hω k₀).ne'

theorem transitionFn_contDiff {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) {n : ℕ∞} :
    ContDiff ℝ n (transitionFn α ω) := by
  rw [contDiff_iff_contDiffAt]; intro k₀; by_cases hk₀ : k₀ = 0
  · subst hk₀
    have hev : transitionFn α ω =ᶠ[nhds (0 : Fin 3 → ℝ)] fun _ => 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (half_pos hα)) fun k hk => ?_
      rw [Metric.mem_ball, dist_zero_right] at hk
      refine transitionFn_eq_zero_of_le (Real.sqrt_le_iff.mpr ⟨hα.le, ?_⟩)
      have hc (i : Fin 3) : k i ^ 2 ≤ (α / 2) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self (abs_nonneg (k i)) ((norm_le_pi_norm k i).trans hk.le)
      simp only [Fin.sum_univ_three]; nlinarith [hc 0, hc 1, hc 2, sq_pos_of_pos hα]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · exact transitionFn_contDiff_of_ne_zero hω hk₀

theorem transitionFn_continuous {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    Continuous (transitionFn α ω) := (transitionFn_contDiff hα hω (n := 0)).continuous

/-! ## 3. Periodized Non-Γ TRIM Bump `nonGammaTrimBump` -/

/-- Wrap `s : ℝ` to the nearest `2πℤ` fundamental interval `[-π, π)`. -/
noncomputable def wrapCenterZero (s : ℝ) : ℝ := s - 2 * Real.pi * round (s / (2 * Real.pi))

private theorem wrapCenterZero_periodic (s : ℝ) :
    wrapCenterZero (s + 2 * Real.pi) = wrapCenterZero s := by
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [wrapCenterZero, add_div, div_self hpi, round_add_one, Int.cast_add, Int.cast_one]; ring

private theorem wrapCenterZero_sq_neg (s : ℝ) : wrapCenterZero (-s) ^ 2 = wrapCenterZero s ^ 2 := by
  let x := s / (2 * Real.pi)
  have hx : wrapCenterZero s = (2 * Real.pi) * (x - round x) := by
    simp [wrapCenterZero, x]; field_simp
  have hnx : wrapCenterZero (-s) = (2 * Real.pi) * (-x - round (-x)) := by
    simp [wrapCenterZero, x, neg_div]; field_simp
  rw [hx, hnx, mul_pow]; conv_rhs => rw [mul_pow]
  congr 1; by_cases hhalf : ∃ n : ℤ, x = n + 1 / 2
  · obtain ⟨n, hn⟩ := hhalf
    have h1 : round x = n + 1 := round_eq_iff.mpr (by rw [hn]; push_cast; constructor <;> linarith)
    have h2 : round (-x) = -n := round_eq_iff.mpr (by rw [hn]; push_cast; constructor <;> linarith)
    rw [h1, h2, hn]; push_cast; ring
  · have hlt : |x - round x| < 1 / 2 := lt_of_le_of_ne (abs_sub_round x) fun heq => hhalf <| by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with h | h
      · exact ⟨round x, by linarith⟩
      · exact ⟨round x - 1, by push_cast; linarith⟩
    have hneg : round (-x) = -round x := round_eq_iff.mpr (by
      rw [abs_lt] at hlt; push_cast; constructor <;> linarith)
    rw [hneg]; push_cast; ring

private theorem wrapCenterZero_sub_shift_neg_sq (flg : Bool) (t : ℝ) :
    wrapCenterZero (-t - if flg then Real.pi else 0) ^ 2 =
      wrapCenterZero (t - if flg then Real.pi else 0) ^ 2 := by
  cases flg
  · simp [wrapCenterZero_sq_neg]
  · simp only [↓reduceIte]
    have hp : wrapCenterZero (-(t - Real.pi) - 2 * Real.pi) = wrapCenterZero (-(t - Real.pi)) := by
      simpa [sub_add_cancel] using (wrapCenterZero_periodic (-(t - Real.pi) - 2 * Real.pi)).symm
    rw [show -t - Real.pi = -(t - Real.pi) - 2 * Real.pi by ring, hp, wrapCenterZero_sq_neg]

private theorem abs_wrapCenterZero_le_abs_sub (s : ℝ) (n : ℤ) :
    |wrapCenterZero s| ≤ |s - 2 * Real.pi * n| := by
  have h1 : wrapCenterZero s = (2 * Real.pi) * (s / (2 * Real.pi) - round (s / (2 * Real.pi))) := by
    simp [wrapCenterZero]; field_simp
  have h2 : s - 2 * Real.pi * n = (2 * Real.pi) * (s / (2 * Real.pi) - n) := by field_simp
  rw [h1, h2, abs_mul (2 * Real.pi), abs_mul (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (round_le _ n) (abs_nonneg _)

private theorem round_div_two_pi_eq_of_abs_lt {s : ℝ} {n : ℤ}
    (h : |s - 2 * Real.pi * n| < Real.pi) : round (s / (2 * Real.pi)) = n := by
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  exact round_eq_iff.mpr (by
    rw [abs_lt] at h; constructor <;> [rw [le_div_iff₀ hpi]; rw [div_lt_iff₀ hpi]] <;> linarith)

private theorem abs_wrapCenterZero_gt_half_pi {s s₀ : ℝ}
    (h0 : 3 * Real.pi / 4 ≤ |wrapCenterZero s₀|) (hd : |s - s₀| < Real.pi / 4) :
    Real.pi / 2 < |wrapCenterZero s| := by
  let m := round (s / (2 * Real.pi)); have hm := h0.trans (abs_wrapCenterZero_le_abs_sub s₀ m)
  have htri : |s₀ - 2 * Real.pi * m| - |s - 2 * Real.pi * m| ≤ |s₀ - s| := by
    simpa [show (s₀ - 2 * Real.pi * m) - (s - 2 * Real.pi * m) = s₀ - s by ring] using
      abs_sub_abs_le_abs_sub (s₀ - 2 * Real.pi * m) (s - 2 * Real.pi * m)
  rw [abs_sub_comm s₀ s] at htri; change Real.pi / 2 < |s - 2 * Real.pi * m|; linarith

/-- Coordinatewise difference of `k` from TRIM `b` modulo `2πℤ`. -/
noncomputable def trimCoordDiff (b : Fin 3 → Bool) (k : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  wrapCenterZero (k i - if b i then Real.pi else 0)

/-- Single periodized smooth bump `B(k - k_b, π/2)` centered at TRIM `b`. -/
noncomputable def trimTerm (b : Fin 3 → Bool) (k : Fin 3 → ℝ) : ℝ :=
  bumpFn (Real.pi / 2) (trimCoordDiff b k)

/-- Periodized smooth bump sum centered at all `7` non-Γ TRIMs. -/
noncomputable def nonGammaTrimBump (k : Fin 3 → ℝ) : ℝ :=
  ∑ b : {b : Fin 3 → Bool // b ≠ fun _ => false}, trimTerm b.1 k

theorem nonGammaTrimBump_periodic (k : Fin 3 → ℝ) (i : Fin 3) :
    nonGammaTrimBump (k + Pi.single i (2 * Real.pi)) = nonGammaTrimBump k := by
  refine Finset.sum_congr rfl fun b _ => congrArg (bumpFn (Real.pi / 2)) (funext fun j => ?_)
  by_cases hij : j = i
  · subst hij; simp only [trimCoordDiff, Pi.add_apply, Pi.single_eq_same]
    rw [show k j + 2 * Real.pi - (if b.1 j then Real.pi else 0) =
      (k j - if b.1 j then Real.pi else 0) + 2 * Real.pi by ring, wrapCenterZero_periodic]
  · simp [trimCoordDiff, hij]

private theorem nonGammaTrimBump_sign_symm (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (k : Fin 3 → ℝ) : nonGammaTrimBump (fun i => s i * k i) = nonGammaTrimBump k := by
  refine Finset.sum_congr rfl fun b _ => ?_; dsimp only [trimTerm, bumpFn]; split_ifs
  · congr 4; refine Finset.sum_congr rfl fun i _ => ?_
    rcases hs i with h | h <;> simp [trimCoordDiff, h, wrapCenterZero_sub_shift_neg_sq]
  · rfl

theorem nonGammaTrimBump_neg (k : Fin 3 → ℝ) : nonGammaTrimBump (-k) = nonGammaTrimBump k := by
  rw [show (-k : Fin 3 → ℝ) = fun i => (-1 : ℝ) * k i from funext fun _ => by simp]
  exact nonGammaTrimBump_sign_symm (fun _ => -1) (fun _ => Or.inr rfl) k

theorem nonGammaTrimBump_rotXY (k : Fin 3 → ℝ) :
    nonGammaTrimBump ![-k 0, -k 1, k 2] = nonGammaTrimBump k := by
  have h : ![-k 0, -k 1, k 2] = fun i : Fin 3 => (![-1, -1, 1] : Fin 3 → ℝ) i * k i := by
    ext i; fin_cases i <;> simp
  rw [h]; exact nonGammaTrimBump_sign_symm ![-1, -1, 1] (fun i => by fin_cases i <;> simp) k

private theorem trimTerm_contDiffAt (b : Fin 3 → Bool) (k₀ : Fin 3 → ℝ) {n : ℕ∞} :
    ContDiffAt ℝ n (trimTerm b) k₀ := by
  let shift (i : Fin 3) : ℝ := if b i then Real.pi else 0; let s₀ (i : Fin 3) : ℝ := k₀ i - shift i
  by_cases hfar : ∃ i : Fin 3, 3 * Real.pi / 4 ≤ |wrapCenterZero (s₀ i)|
  · obtain ⟨i, hi⟩ := hfar
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds k₀ (by positivity : 0 < Real.pi / 4)) fun k hk => ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hk
    have hwrap := abs_wrapCenterZero_gt_half_pi (s₀ := s₀ i) (s := k i - shift i) hi
      (by simpa [s₀, shift, Real.dist_eq] using hk i)
    have hsq : (Real.pi / 2) ^ 2 ≤ trimCoordDiff b k i ^ 2 := by
      nlinarith [sq_abs (trimCoordDiff b k i), abs_nonneg (trimCoordDiff b k i),
        show Real.pi / 2 < |trimCoordDiff b k i| from hwrap, Real.pi_pos]
    exact bumpFn_zero_of_norm_ge _ (Or.inr <| hsq.trans
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)))
  · push Not at hfar
    let n₀ (i : Fin 3) : ℤ := round (s₀ i / (2 * Real.pi))
    let c₀ (i : Fin 3) : ℝ := shift i + 2 * Real.pi * n₀ i
    have hev : trimTerm b =ᶠ[nhds k₀] fun k => bumpFn (Real.pi / 2) (fun i => k i - c₀ i) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds k₀ (by positivity : 0 < Real.pi / 4))
        fun k hk => congrArg (bumpFn (Real.pi / 2)) (funext fun i => ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hk
      have hki : |k i - k₀ i| < Real.pi / 4 := by simpa [Real.dist_eq] using hk i
      have hfi : |s₀ i - 2 * Real.pi * n₀ i| < 3 * Real.pi / 4 := hfar i
      have hbd : |(k i - shift i) - 2 * Real.pi * n₀ i| < Real.pi := by
        rw [show (k i - shift i) - 2 * Real.pi * n₀ i =
          (k i - k₀ i) + (s₀ i - 2 * Real.pi * n₀ i) by dsimp [s₀]; ring]
        exact (abs_add_le _ _).trans_lt (by linarith)
      dsimp only [trimCoordDiff, wrapCenterZero, c₀, shift]
      rw [round_div_two_pi_eq_of_abs_lt hbd]; ring
    exact (bumpFn_contDiff.comp (contDiff_pi.mpr fun i =>
      (contDiff_pi.mp contDiff_id i).sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev

@[fun_prop] theorem nonGammaTrimBump_contDiff {n : ℕ∞} : ContDiff ℝ n nonGammaTrimBump :=
  contDiff_iff_contDiffAt.mpr fun k => ContDiffAt.sum fun b _ => trimTerm_contDiffAt b.1 k

@[fun_prop] theorem nonGammaTrimBump_continuous : Continuous nonGammaTrimBump :=
  (nonGammaTrimBump_contDiff (n := 0)).continuous

theorem nonGammaTrimBump_nonneg (k : Fin 3 → ℝ) : 0 ≤ nonGammaTrimBump k :=
  Finset.sum_nonneg fun _ _ => bumpFn_nonneg _ _

private theorem abs_wrapCenterZero_add_sub_pi_ge (t : ℝ) :
    Real.pi ≤ |wrapCenterZero t| + |wrapCenterZero (t - Real.pi)| := by
  let n₁ := round (t / (2 * Real.pi)); let n₂ := round ((t - Real.pi) / (2 * Real.pi))
  have hge1 : (1 : ℝ) ≤ |1 + 2 * ((n₂ - n₁ : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : (1 + 2 * (n₂ - n₁) : ℤ) ≠ 0)
  have hpi := le_mul_of_one_le_right Real.pi_pos.le hge1
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos,
    show Real.pi * (1 + 2 * ((n₂ - n₁ : ℤ) : ℝ)) =
      (t - 2 * Real.pi * n₁) - ((t - Real.pi) - 2 * Real.pi * n₂) by push_cast; ring] at hpi
  have htri := abs_sub_le (t - 2 * Real.pi * n₁) 0 ((t - Real.pi) - 2 * Real.pi * n₂)
  rw [sub_zero, zero_sub, abs_neg] at htri; exact hpi.trans htri

private theorem trimTerm_eq_zero_of_abs_ge {b : Fin 3 → Bool} {k : Fin 3 → ℝ} {i : Fin 3}
    (h : Real.pi / 2 ≤ |trimCoordDiff b k i|) : trimTerm b k = 0 := by
  have hsq : (Real.pi / 2) ^ 2 ≤ trimCoordDiff b k i ^ 2 := by
    nlinarith [sq_abs (trimCoordDiff b k i), abs_nonneg (trimCoordDiff b k i), Real.pi_pos]
  exact bumpFn_zero_of_norm_ge _ (Or.inr <| hsq.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)))

private theorem trimTerm_disjoint {b₁ b₂ : Fin 3 → Bool} (hne : b₁ ≠ b₂) (k : Fin 3 → ℝ) :
    trimTerm b₁ k = 0 ∨ trimTerm b₂ k = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, b₁ i ≠ b₂ i := by by_contra h; push Not at h; exact hne (funext h)
  have hsum : Real.pi ≤ |trimCoordDiff b₁ k i| + |trimCoordDiff b₂ k i| := by
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all only [ne_eq, not_true_eq_false]
    · simpa [trimCoordDiff, h1, h2] using abs_wrapCenterZero_add_sub_pi_ge (k i)
    · simpa [trimCoordDiff, h1, h2, add_comm] using abs_wrapCenterZero_add_sub_pi_ge (k i)
  rcases le_total (Real.pi / 2) |trimCoordDiff b₁ k i| with h | h
  · exact Or.inl (trimTerm_eq_zero_of_abs_ge (i := i) h)
  · exact Or.inr (trimTerm_eq_zero_of_abs_ge (i := i) (by linarith))

theorem nonGammaTrimBump_le_one (k : Fin 3 → ℝ) : nonGammaTrimBump k ≤ 1 := by
  classical
  by_cases hex : ∃ b : {b : Fin 3 → Bool // b ≠ fun _ => false}, trimTerm b.1 k ≠ 0
  · obtain ⟨b₀, hb₀⟩ := hex
    rw [nonGammaTrimBump, Finset.sum_eq_single b₀
      (fun b _ hne => (trimTerm_disjoint (fun h => hne (Subtype.ext h)) k).resolve_right hb₀)
      (fun h => False.elim (h (Finset.mem_univ b₀)))]
    exact bumpFn_le_one _ _
  · push Not at hex; rw [nonGammaTrimBump, Finset.sum_eq_zero (fun b _ => hex b)]; norm_num

private theorem exists_true_of_ne_false {b : Fin 3 → Bool} (hb : b ≠ fun _ => false) :
    ∃ i, b i = true := by
  by_contra hno; push Not at hno; exact hb (funext fun i => Bool.eq_false_iff.mpr (hno i))

theorem nonGammaTrimBump_eq_zero_of_ball {k : Fin 3 → ℝ}
    (hk : ∑ i : Fin 3, k i ^ 2 < (Real.pi / 2) ^ 2) : nonGammaTrimBump k = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_; obtain ⟨i, hi⟩ := exists_true_of_ne_false b.2
  have hki2 := lt_of_le_of_lt (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hk
  have hki : |k i| < Real.pi / 2 := by
    by_contra hge; rw [not_lt] at hge
    have : (Real.pi / 2) ^ 2 ≤ k i ^ 2 := by nlinarith [sq_abs (k i), Real.pi_pos]
    linarith
  have hr0 : round (k i / (2 * Real.pi)) = 0 :=
    round_div_two_pi_eq_of_abs_lt (n := 0) (by simpa using hki.trans (by linarith [Real.pi_pos]))
  have hwrap0 : |wrapCenterZero (k i)| < Real.pi / 2 := by simpa [wrapCenterZero, hr0] using hki
  have := abs_wrapCenterZero_add_sub_pi_ge (k i)
  exact trimTerm_eq_zero_of_abs_ge (i := i) (by
    change Real.pi / 2 ≤ |wrapCenterZero (k i - if b.1 i then Real.pi else 0)|
    rw [hi, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; linarith)

theorem nonGammaTrimBump_eq_zero_of_two_pi_lattice {k : Fin 3 → ℝ}
    (hk : ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : nonGammaTrimBump k = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  obtain ⟨i, hi⟩ := exists_true_of_ne_false b.2; obtain ⟨m, hm⟩ := hk i
  have hw0 : wrapCenterZero (k i) = 0 := by
    simp only [wrapCenterZero, hm, mul_div_cancel_right₀ _
      (mul_ne_zero two_ne_zero Real.pi_ne_zero), round_intCast]; ring
  have hpi := abs_wrapCenterZero_add_sub_pi_ge (k i); rw [hw0, abs_zero, zero_add] at hpi
  exact trimTerm_eq_zero_of_abs_ge (i := i) (by
    change Real.pi / 2 ≤ |wrapCenterZero (k i - if b.1 i then Real.pi else 0)|
    rw [hi, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; linarith [Real.pi_pos])

theorem nonGammaTrimBump_eq_one_of_nonGamma_isTRIM {k : Fin 3 → ℝ} (hk : IsTRIM 3 k)
    (hnot : ¬ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : nonGammaTrimBump k = 1 := by
  classical
  have hcoord (i : Fin 3) : (∃ m : ℤ, k i = m * (2 * Real.pi)) ∨
      (∃ m : ℤ, k i = (2 * m + 1 : ℤ) * Real.pi) := by
    obtain ⟨n, hn⟩ := (isTRIM_def 3 k).mp hk i
    rcases Int.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q, by rw [hn, hq]; push_cast; ring⟩
    · exact Or.inr ⟨q, by rw [hn, hq]⟩
  let b₀ : Fin 3 → Bool := fun i => decide (¬ ∃ m : ℤ, k i = m * (2 * Real.pi))
  have hb₀ : b₀ ≠ fun _ => false := fun h => hnot fun i => by
    have := congrFun h i; dsimp only [b₀] at this
    simpa only [decide_eq_false_iff_not, not_not] using this
  have hzero (i : Fin 3) : trimCoordDiff b₀ k i = 0 := by
    by_cases he : ∃ m : ℤ, k i = m * (2 * Real.pi)
    · obtain ⟨m, hm⟩ := he; dsimp only [trimCoordDiff, b₀, wrapCenterZero]
      rw [ite_eq_right_iff.mpr (fun hd => False.elim (by simp [hm] at hd)), sub_zero, hm,
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), round_intCast]; ring
    · obtain ⟨m, hm⟩ := (hcoord i).resolve_left he; dsimp only [trimCoordDiff, b₀, wrapCenterZero]
      rw [ite_eq_left_iff.mpr (fun hd => False.elim (hd (by simp [he]))), hm,
        show ((2 * m + 1 : ℤ) * Real.pi - Real.pi) / (2 * Real.pi) = (m : ℝ) by
          push_cast; field_simp; ring, round_intCast]; push_cast; ring
  have hterm0 : trimTerm b₀ k = 1 := by
    rw [trimTerm, show trimCoordDiff b₀ k = 0 from funext hzero,
      bumpFn_at_zero (half_pos Real.pi_pos)]
  rw [nonGammaTrimBump, Finset.sum_eq_single ⟨b₀, hb₀⟩ (fun b _ hne =>
      (trimTerm_disjoint (fun h => hne (Subtype.ext h)) k).resolve_right (by simp [hterm0]))
    (fun h => False.elim (h (Finset.mem_univ _)))]; exact hterm0

end Papers.arxiv_2508_19329
