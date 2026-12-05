module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.DriftReachability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Sliding Approximation for Non-Sliding Truncated Trajectories

Formalizes Theorem 2 (`\label{thm:convergence}`, Eq. `\eqref{eq:convergence}`, `main.tex:989–996`)
of `arXiv:2508.03942` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Piecewise non-sliding truncated trajectories (`NonSlidingTruncatedTraj`)**: global trajectories
   `(x(t), y(t))` on `[0, ∞)` with strictly increasing switching times `0 = τ 0 < τ 1 < ... → +∞`
   alternating cleanly between `F_+` (in `ℋ_+`) and `F_-` (in `ℋ_-`) without sliding segments.
2. **Global `O(1)` deviation & `O(1/t)` convergence (`Theorem 2`)**:
   uniform bounds `‖x(t) - x₀ - t • f_{rd,s}^0‖ ≤ C_x`, `‖y(t) - y₀‖ ≤ C_y`, and
   `‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` depending only on `max ‖y₀‖ |H(x₀, y₀)|`.
3. **Non-vacuity (`nonSlidingTruncatedTraj_exists`)**: constructive realization of
   `NonSlidingTruncatedTraj` starting from any point in `ℋ₀⁺` in the repelling sliding regime.

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.NonSlidingTruncatedTraj`: piecewise non-sliding
  trajectory structure for the truncated full system `\eqref{eq:slfxy}`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.thm_convergence`: asymptotic sliding approximation
  Theorem 2.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.nonSlidingTruncatedTraj_exists`: explicit
  construction proving joint inhabitation of `NonSlidingTruncatedTraj` in the repelling regime.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.not_thm_convergence_normY_only`,
  `LinearizedSlowFast.thm_convergence_on_H0`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 5
  (`\label{sec:swbeh}`, lines 988–996): Theorem `\ref{thm:convergence}`, Eq.
  `\eqref{eq:convergence}`.

## Formalization notes

- In `main.tex:995` (Theorem `\ref{thm:convergence}`), the `O(1/t)` bound is stated to depend only
  on `|y₀|`. Outside `ℋ₀`, initial states with `y₀ = 0` and large `switchFun x₀ 0 > 0` undergo an
  arbitrarily long `F_+` pre-segment before entering `ℋ₀⁺`, making any uniform `C_x` independent
  of `|H(x₀, y₀)|` impossible (`not_thm_convergence_normY_only`); restricting to `ℋ₀` recovers a
  strictly `‖y₀‖`-only bound (`thm_convergence_on_H0`). See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

namespace LinearizedSlowFast

private lemma two_seg_smul_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c d : V) (s t u : ℝ) :
    c - a - (u - s) • d = (b - a - (t - s) • d) + (c - b - (u - t) • d) := by
  module

private lemma three_seg_smul_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c e d : V) (s t u : ℝ) :
    e - a - u • d =
      (b - a - s • d) + ((c - b) - (t - s) • d) + (e - c - (u - t) • d) := by
  module

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Non-sliding piecewise trajectories and Theorem 2 -/

/-- A non-sliding piecewise truncated trajectory `(x(t), y(t))` on `[0, ∞)` starting at
`(x₀, y₀)` partitioned by switching times `0 = τ 0 < τ 1 < τ 2 < ...` tending to `+∞` with
alternating non-sliding flow segments along `F_+` (`side k = true`, `H > 0` on `(τ k, τ (k+1))`)
and `F_-` (`side k = false`, `H < 0` on `(τ k, τ (k+1))`) and switching points `(x (τ (k+1)),
y (τ (k+1))) ∈ ℋ₀` (`main.tex:989–996`). -/
structure NonSlidingTruncatedTraj (L : LinearizedSlowFast E F) (x₀ : E) (y₀ : F)
    (x : ℝ → E) (y : ℝ → F) where
  /-- Switching time sequence `τ : ℕ → ℝ`. -/
  τ : ℕ → ℝ
  /-- Branch indicator `side k = true` for `F_+` and `false` for `F_-` on `[τ k, τ (k+1)]`. -/
  side : ℕ → Bool
  /-- Initial time `τ 0 = 0`. -/
  τ_zero : τ 0 = 0
  /-- Strict monotonicity of switching times. -/
  τ_strictMono : StrictMono τ
  /-- Unboundedness of switching times (`τ k → +∞`). -/
  τ_tendsto : Tendsto τ atTop atTop
  /-- Initial condition `(x 0, y 0) = (x₀, y₀)`. -/
  init : x 0 = x₀ ∧ y 0 = y₀
  /-- Alternating non-sliding flow law on each segment `[τ k, τ (k+1)]` and switching on `ℋ₀`. -/
  segment : ∀ k : ℕ,
    (∀ t ∈ Icc (τ k) (τ (k + 1)),
      if side k then
        x t = L.flowXPlus (t - τ k) (x (τ k)) ∧ y t = L.flowYPlus (t - τ k) (y (τ k))
      else
        x t = L.flowXMinus (t - τ k) (x (τ k)) ∧ y t = L.flowYMinus (t - τ k) (y (τ k))) ∧
    (∀ t ∈ Ioo (τ k) (τ (k + 1)),
      if side k then 0 < L.switchFun (x t) (y t) else L.switchFun (x t) (y t) < 0) ∧
    L.switchFun (x (τ (k + 1))) (y (τ (k + 1))) = 0 ∧
    side (k + 1) = !side k

private noncomputable def stepRadius (K yslNorm r : ℝ) : ℝ :=
  r + yslNorm + K * (r + yslNorm)

private lemma stepRadius_le_self {K yslNorm r : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ yslNorm) (hr : 0 ≤ r) :
    r ≤ stepRadius K yslNorm r := by
  dsimp [stepRadius]
  have : 0 ≤ yslNorm + K * (r + yslNorm) := add_nonneg hy (mul_nonneg hK (add_nonneg hr hy))
  linarith

private lemma stepRadius_nonneg {K yslNorm r : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ yslNorm) (hr : 0 ≤ r) :
    0 ≤ stepRadius K yslNorm r :=
  hr.trans (stepRadius_le_self hK hy hr)

/-- **Theorem 2 (`\label{thm:convergence}`, `main.tex:989–996`)**: For
any `R ≥ 0`, there exist `C_x ≥ 0` and `C_y ≥ 0` such that every non-sliding piecewise truncated
trajectory `(x(t), y(t))` starting at `(x₀, y₀)` with `‖y₀‖ ≤ R` and `|L.switchFun x₀ y₀| ≤ R`
satisfies `‖x(t) - x₀ - t • f_{rd,s}^0‖ ≤ C_x` and `‖y(t) - y₀‖ ≤ C_y` for all `t ≥ 0`, and
`‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` for all `t ≥ 1`. -/
theorem thm_convergence (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_x C_y : ℝ, 0 ≤ C_x ∧ 0 ≤ C_y ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → |L.switchFun x₀ y₀| ≤ R → NonSlidingTruncatedTraj L x₀ y₀ x y →
        (∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y) ∧
        (∀ t : ℝ, 1 ≤ t → ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t) := by
  have hrep' := hrep; rw [L.isRepellingSlidingCase_def] at hrep'
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  have hc₁ : 0 < L.TMinus - L.SMinus := sub_pos.2 hrep'.1
  have hc₂ : 0 < L.SPlus - L.TPlus := sub_pos.2 hrep'.2.2
  set yslNorm : ℝ := ‖L.yslMinus‖ + ‖L.yslPlus‖
  have hysl_nn : 0 ≤ yslNorm := by positivity
  have hstepR_ge : ∀ r : ℝ, 0 ≤ r → r ≤ stepRadius K yslNorm r := fun r hr ↦
    stepRadius_le_self (le_of_lt hK) hysl_nn hr
  set R₁ := stepRadius K yslNorm R
  set R₂ := stepRadius K yslNorm R₁
  set R₃ := stepRadius K yslNorm R₂
  have hR₁ : 0 ≤ R₁ := hR.trans (hstepR_ge R hR)
  have hR₂ : 0 ≤ R₂ := hR₁.trans (hstepR_ge R₁ hR₁)
  have hR₃ : 0 ≤ R₃ := hR₂.trans (hstepR_ge R₂ hR₂)
  obtain ⟨B_y, hBy, horb⟩ := L.exists_returnMapY_orbit_bound hrep hR₃
  obtain ⟨t_up, ht_up, hup⟩ := L.exists_returnTime_upper_bound hrep hBy
  set B_seg : ℝ := max 1 (max
    ((R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₃ + ‖L.yslPlus‖)) / (L.SPlus - L.TPlus))
    ((R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₃ + ‖L.yslMinus‖)) / (L.TMinus - L.SMinus)))
  have hB_seg : 0 ≤ B_seg := le_trans zero_le_one (le_max_left _ _)
  set M_x : ℝ := (‖L.hy₀.comp L.gyInv‖ * (2 * B_y) / L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) *
    ‖L.fMinus₀ - L.fPlus₀‖
  have hMx : 0 ≤ M_x := by have := L.hrdx₀_sub_pos; dsimp [M_x]; positivity
  set V_max : ℝ := ‖L.fPlus₀‖ + ‖L.fMinus₀‖ + ‖L.frds₀‖
  set C_x : ℝ := 3 * B_seg * V_max + M_x + 2 * t_up * V_max
  set C_y : ℝ := stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) + R
  have hV_nn : 0 ≤ V_max := by dsimp [V_max]; positivity
  have hCy_nn : 0 ≤ C_y := add_nonneg
    (stepRadius_nonneg (le_of_lt hK) hysl_nn
      (stepRadius_nonneg (le_of_lt hK) hysl_nn (hR₃.trans (le_max_left _ _)))) hR
  refine ⟨C_x, C_y, by positivity, hCy_nn, fun x₀ y₀ x y hy₀_norm hH₀_norm traj ↦ ?_⟩
  have hseg_y : ∀ (z : F) (r : ℝ), 0 ≤ r → ‖z‖ ≤ r → ∀ s : ℝ, 0 ≤ s →
      ‖L.flowYPlus s z‖ ≤ stepRadius K yslNorm r ∧
        ‖L.flowYMinus s z‖ ≤ stepRadius K yslNorm r := by
    intro z r hr hz s hs
    have h1 := L.norm_flowY_le hK hα hdecay hs hz (ysl := L.yslPlus)
    have h2 := L.norm_flowY_le hK hα hdecay hs hz (ysl := L.yslMinus)
    have : 0 ≤ ‖L.yslMinus‖ + K * ‖L.yslMinus‖ := by positivity
    have : 0 ≤ ‖L.yslPlus‖ + K * ‖L.yslPlus‖ := by positivity
    rw [L.flowYPlus_eq, L.flowYMinus_eq]; dsimp [stepRadius, yslNorm]
    exact ⟨by nlinarith, by nlinarith⟩
  have hseg_x : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (traj.τ k) (traj.τ (k + 1)) →
      ‖x t - x (traj.τ k) - (t - traj.τ k) • L.frds₀‖ ≤ (t - traj.τ k) * V_max := by
    intro k t ht
    have hfl := (traj.segment k).1 t ht; have hdt : 0 ≤ t - traj.τ k := sub_nonneg.2 ht.1
    cases hside : traj.side k
    · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
      rw [hfl.1, L.flowXMinus_eq, add_sub_cancel_left]
      have hsub : ‖(t - traj.τ k) • L.fMinus₀ - (t - traj.τ k) • L.frds₀‖ ≤
          (t - traj.τ k) * ‖L.fMinus₀‖ + (t - traj.τ k) * ‖L.frds₀‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hdt])
      exact hsub.trans (by dsimp [V_max]; nlinarith [norm_nonneg L.fPlus₀])
    · simp only [hside, ↓reduceIte] at hfl
      rw [hfl.1, L.flowXPlus_eq, add_sub_cancel_left]
      have hsub : ‖(t - traj.τ k) • L.fPlus₀ - (t - traj.τ k) • L.frds₀‖ ≤
          (t - traj.τ k) * ‖L.fPlus₀‖ + (t - traj.τ k) * ‖L.frds₀‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hdt])
      exact hsub.trans (by dsimp [V_max]; nlinarith [norm_nonneg L.fMinus₀])
  have hdur_bound : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → r ≤ R₃ →
      ‖y (traj.τ k)‖ ≤ r → |L.switchFun (x (traj.τ k)) (y (traj.τ k))| ≤ R →
      traj.τ (k + 1) - traj.τ k ≤ B_seg ∧ ‖y (traj.τ (k + 1))‖ ≤ stepRadius K yslNorm r := by
    intro k r hr hr3 hyk hHk
    have hdt : 0 < traj.τ (k + 1) - traj.τ k := sub_pos.2 (traj.τ_strictMono (Nat.lt_succ_self k))
    have hfl := (traj.segment k).1 (traj.τ (k + 1))
      (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self k))))
    have hsw := (traj.segment k).2.2.1
    cases hside : traj.side k
    · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
      have hy_next : ‖y (traj.τ (k + 1))‖ ≤ stepRadius K yslNorm r := by
        rw [hfl.2]; exact (hseg_y _ r hr hyk _ (le_of_lt hdt)).2
      rw [hfl.1, hfl.2, L.switchFun_flowMinus_eq, L.switchAlongMinus_eq, L.hrdx₀_fMinus₀_eq] at hsw
      have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hdt))
        ((norm_sub_le _ _).trans (by linarith) : ‖y (traj.τ k) - L.yslMinus‖ ≤ R₃ + ‖L.yslMinus‖)
      have hdiv : traj.τ (k + 1) - traj.τ k ≤
          (R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₃ + ‖L.yslMinus‖)) / (L.TMinus - L.SMinus) :=
        (le_div_iff₀ hc₁).2 (by have := (abs_le.1 hHk).1; have := (abs_le.1 hrem).2; linarith)
      exact ⟨hdiv.trans ((le_max_right _ _).trans (le_max_right _ _)), hy_next⟩
    · simp only [hside, ↓reduceIte] at hfl
      have hy_next : ‖y (traj.τ (k + 1))‖ ≤ stepRadius K yslNorm r := by
        rw [hfl.2]; exact (hseg_y _ r hr hyk _ (le_of_lt hdt)).1
      rw [hfl.1, hfl.2, L.switchFun_flowPlus_eq, L.switchAlongPlus_eq, L.hrdx₀_fPlus₀_eq] at hsw
      have hrem := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
        (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt hdt))
        ((norm_sub_le _ _).trans (by linarith) : ‖y (traj.τ k) - L.yslPlus‖ ≤ R₃ + ‖L.yslPlus‖)
      have hdiv : traj.τ (k + 1) - traj.τ k ≤
          (R + ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₃ + ‖L.yslPlus‖)) / (L.SPlus - L.TPlus) :=
        (le_div_iff₀ hc₂).2 (by have := (abs_le.1 hHk).2; have := (abs_le.1 hrem).1; linarith)
      exact ⟨hdiv.trans ((le_max_left _ _).trans (le_max_right _ _)), hy_next⟩
  have hy0_eq : x (traj.τ 0) = x₀ ∧ y (traj.τ 0) = y₀ := by rw [traj.τ_zero]; exact traj.init
  have hb0 := hdur_bound 0 R hR
    ((hstepR_ge R hR).trans ((hstepR_ge R₁ hR₁).trans (hstepR_ge R₂ hR₂)))
    (by rw [hy0_eq.2]; exact hy₀_norm) (by rw [hy0_eq.1, hy0_eq.2]; exact hH₀_norm)
  have hb1 := hdur_bound 1 R₁ hR₁ ((hstepR_ge R₁ hR₁).trans (hstepR_ge R₂ hR₂)) hb0.2
    (by rw [(traj.segment 0).2.2.1, abs_zero]; exact hR)
  have hb2 := hdur_bound 2 R₂ hR₂ (hstepR_ge R₂ hR₂) hb1.2
    (by rw [(traj.segment 1).2.2.1, abs_zero]; exact hR)
  have hplus_lands : ∀ k : ℕ, L.switchFun (x (traj.τ k)) (y (traj.τ k)) = 0 →
      traj.side k = true → L.TPlus ≤ L.hy₀ (y (traj.τ (k + 1))) := by
    intro k hHk hside
    have hdt : 0 < traj.τ (k + 1) - traj.τ k := sub_pos.2 (traj.τ_strictMono (Nat.lt_succ_self k))
    have hfl := (traj.segment k).1 (traj.τ (k + 1))
      (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self k))))
    simp only [hside, ↓reduceIte] at hfl
    have hsw1 := (traj.segment k).2.2.1
    rw [hfl.1, hfl.2, L.switchFun_flowPlus_eq, hHk, zero_add] at hsw1
    have hpos_Ioo : ∀ s ∈ Ioo 0 (traj.τ (k + 1) - traj.τ k),
        0 < L.switchAlongPlus s (y (traj.τ k)) := by
      intro s hs
      have hmem : traj.τ k + s ∈ Ioo (traj.τ k) (traj.τ (k + 1)) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hpos := (traj.segment k).2.1 (traj.τ k + s) hmem
      have hfls := (traj.segment k).1 (traj.τ k + s) (Ioo_subset_Icc_self hmem)
      simp only [hside, ↓reduceIte, add_sub_cancel_left] at hpos hfls
      rwa [hfls.1, hfls.2, L.switchFun_flowPlus_eq, hHk, zero_add] at hpos
    have hderiv_le := nonpos_deriv_at_first_zero
      (f := fun s ↦ -L.switchAlongPlus s (y (traj.τ k)))
      (f' := fun s ↦ -(L.TPlus - L.hy₀ (L.flowYPlus s (y (traj.τ k)))))
      (fun s ↦ (L.hasDerivAt_switchAlongPlus (y (traj.τ k)) s).neg) hdt
      (by simp [hsw1]) (fun s hs ↦ neg_lt_zero.2 (hpos_Ioo s hs))
    rw [hfl.2]; linarith
  have hex_entry : ∃ k₀ : ℕ, k₀ ≤ 3 ∧ traj.side k₀ = false ∧
      L.switchFun (x (traj.τ k₀)) (y (traj.τ k₀)) = 0 ∧
      L.TPlus ≤ L.hy₀ (y (traj.τ k₀)) ∧ ‖y (traj.τ k₀)‖ ≤ R₃ ∧ traj.τ k₀ ≤ 3 * B_seg := by
    have h1_sw := (traj.segment 0).2.2.1
    cases hs1 : traj.side 1
    · by_cases hy1 : L.TPlus ≤ L.hy₀ (y (traj.τ 1))
      · exact ⟨1, by omega, hs1, h1_sw, hy1,
          hb0.2.trans ((hstepR_ge R₁ hR₁).trans (hstepR_ge R₂ hR₂)),
          by linarith [traj.τ_zero, hb0.1]⟩
      · have hs2 : traj.side 2 = true := by rw [(traj.segment 1).2.2.2, hs1]; rfl
        have hs3 : traj.side 3 = false := by rw [(traj.segment 2).2.2.2, hs2]; rfl
        exact ⟨3, le_rfl, hs3, (traj.segment 2).2.2.1, hplus_lands 2 (traj.segment 1).2.2.1 hs2,
          hb2.2, by linarith [traj.τ_zero, hb0.1, hb1.1, hb2.1]⟩
    · have hs2 : traj.side 2 = false := by rw [(traj.segment 1).2.2.2, hs1]; rfl
      exact ⟨2, by omega, hs2, (traj.segment 1).2.2.1, hplus_lands 1 h1_sw hs1,
        hb1.2.trans (hstepR_ge R₂ hR₂), by linarith [traj.τ_zero, hb0.1, hb1.1]⟩
  obtain ⟨k₀, hk₀_le, hk₀_side, hk₀_sw, hk₀_H, hk₀_norm, hk₀_τ⟩ := hex_entry
  have horb_k₀ := horb (y (traj.τ k₀)) hk₀_H hk₀_norm
  have htwo_seg : ∀ k : ℕ,
      L.switchFun (x (traj.τ k)) (y (traj.τ k)) = 0 →
      L.TPlus ≤ L.hy₀ (y (traj.τ k)) →
      traj.side k = false →
      (x (traj.τ (k + 2)), y (traj.τ (k + 2))) = L.returnMap (x (traj.τ k), y (traj.τ k)) ∧
      traj.τ (k + 1) - traj.τ k = L.returnTimeMinus (y (traj.τ k)) ∧
      traj.τ (k + 2) - traj.τ (k + 1) = L.returnTimePlus (y (traj.τ k)) ∧
      traj.side (k + 2) = false := by
    intro k hsw_k hy_k hside_k
    have hy_gt_TMinus : L.TMinus < L.hy₀ (y (traj.τ k)) := lt_of_lt_of_le hrep'.2.1 hy_k
    have hdt₁ : 0 < traj.τ (k + 1) - traj.τ k := sub_pos.2 (traj.τ_strictMono (Nat.lt_succ_self k))
    have hfl₁ := (traj.segment k).1 (traj.τ (k + 1))
      (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self k))))
    simp only [hside_k, Bool.false_eq_true, ↓reduceIte] at hfl₁
    have hsw₁ : L.switchAlongMinus (traj.τ (k + 1) - traj.τ k) (y (traj.τ k)) = 0 := by
      have h0 := (traj.segment k).2.2.1
      rwa [hfl₁.1, hfl₁.2, L.switchFun_flowMinus_eq, hsw_k, zero_add] at h0
    have hdt₁_eq : traj.τ (k + 1) - traj.τ k = L.returnTimeMinus (y (traj.τ k)) := by
      rw [returnTimeMinus_apply]; refine le_antisymm ?_
        (by rw [tMinus_def]; exact csInf_le ⟨0, fun _ ht ↦ le_of_lt ht.1⟩ ⟨hdt₁, hsw₁⟩)
      by_contra hgt; push Not at hgt
      have hmem : traj.τ k + L.tMinus (y (traj.τ k)) ∈ Ioo (traj.τ k) (traj.τ (k + 1)) :=
        ⟨by linarith [L.tMinus_pos hy_gt_TMinus], by linarith⟩
      have hneg := (traj.segment k).2.1 _ hmem
      have hfls := (traj.segment k).1 _ (Ioo_subset_Icc_self hmem)
      simp only [hside_k, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left] at hneg hfls
      rw [hfls.1, hfls.2, L.switchFun_flowMinus_eq, hsw_k, zero_add,
        L.switchAlongMinus_tMinus hy_gt_TMinus] at hneg
      exact lt_irrefl 0 hneg
    have hside_k1 : traj.side (k + 1) = true := by rw [(traj.segment k).2.2.2, hside_k]; rfl
    have hy_k1_lt : L.hy₀ (y (traj.τ (k + 1))) < L.TPlus := by
      rw [hfl₁.2, hdt₁_eq, returnTimeMinus_apply]
      exact lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hy_gt_TMinus) hrep'.2.1
    have hdt₂ : 0 < traj.τ (k + 2) - traj.τ (k + 1) :=
      sub_pos.2 (traj.τ_strictMono (Nat.lt_succ_self (k + 1)))
    have hfl₂ := (traj.segment (k + 1)).1 (traj.τ (k + 2))
      (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self (k + 1)))))
    simp only [hside_k1, ↓reduceIte] at hfl₂
    have hsw₂ :
        L.switchAlongPlus (traj.τ (k + 2) - traj.τ (k + 1)) (y (traj.τ (k + 1))) = 0 := by
      have h0 := (traj.segment (k + 1)).2.2.1
      rwa [hfl₂.1, hfl₂.2, L.switchFun_flowPlus_eq, (traj.segment k).2.2.1, zero_add] at h0
    have hdt₂_eq : traj.τ (k + 2) - traj.τ (k + 1) = L.returnTimePlus (y (traj.τ k)) := by
      rw [returnTimePlus_apply, ← returnTimeMinus_apply, ← hdt₁_eq, ← hfl₁.2]
      refine le_antisymm ?_
        (by rw [tPlus_def]; exact csInf_le ⟨0, fun _ ht ↦ le_of_lt ht.1⟩ ⟨hdt₂, hsw₂⟩)
      by_contra hgt; push Not at hgt
      have hmem :
          traj.τ (k + 1) + L.tPlus (y (traj.τ (k + 1))) ∈ Ioo (traj.τ (k + 1)) (traj.τ (k + 2)) :=
        ⟨by linarith [L.tPlus_pos hy_k1_lt], by linarith⟩
      have hpos := (traj.segment (k + 1)).2.1 _ hmem
      have hfls := (traj.segment (k + 1)).1 _ (Ioo_subset_Icc_self hmem)
      simp only [hside_k1, ↓reduceIte, add_sub_cancel_left] at hpos hfls
      rw [hfls.1, hfls.2, L.switchFun_flowPlus_eq, (traj.segment k).2.2.1, zero_add,
        L.switchAlongPlus_tPlus hy_k1_lt] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨by rw [returnMap_apply, returnMapX_apply, returnMapY_apply, hfl₂.1, hfl₂.2,
        hfl₁.1, hfl₁.2, hdt₁_eq, hdt₂_eq, L.flowXMinus_eq, L.flowXPlus_eq, add_assoc],
      hdt₁_eq, hdt₂_eq, by rw [(traj.segment (k + 1)).2.2.2, hside_k1]; rfl⟩
  have hstep_return : ∀ ℓ : ℕ,
      (x (traj.τ (k₀ + 2 * ℓ)), y (traj.τ (k₀ + 2 * ℓ))) =
        L.returnMap^[ℓ] (x (traj.τ k₀), y (traj.τ k₀)) ∧
      traj.τ (k₀ + 2 * ℓ) - traj.τ k₀ = L.totalTravelTime (y (traj.τ k₀)) ℓ ∧
      traj.side (k₀ + 2 * ℓ) = false := by
    intro ℓ; induction ℓ with
    | zero => simp [hk₀_side]
    | succ ℓ ih =>
      obtain ⟨hxy_ℓ, hτ_ℓ, hside_ℓ⟩ := ih; set k := k₀ + 2 * ℓ
      have hmem_ℓ : L.switchFun (x (traj.τ k)) (y (traj.τ k)) = 0 ∧
          L.TPlus ≤ L.hy₀ (y (traj.τ k)) := by
        simpa [← hxy_ℓ] using (L.mapsTo_returnMap hrep).iterate ℓ
          (x := (x (traj.τ k₀), y (traj.τ k₀))) ⟨hk₀_sw, hk₀_H⟩
      have hy_iter : y (traj.τ k) = L.returnMapY^[ℓ] (y (traj.τ k₀)) := by
        have h2 := (L.iterate_returnMapX_eq (x (traj.τ k₀)) (y (traj.τ k₀)) ℓ).2
        rwa [← hxy_ℓ] at h2
      obtain ⟨hstep_k, _, _, hside_k2⟩ := htwo_seg k hmem_ℓ.1 hmem_ℓ.2 hside_ℓ
      rw [show k₀ + 2 * (ℓ + 1) = k + 2 by dsimp [k]; omega]
      refine ⟨by rw [Function.iterate_succ_apply', ← hxy_ℓ, hstep_k], ?_, hside_k2⟩
      rw [totalTravelTime_apply, totalTravelTimeMinus_apply, totalTravelTimePlus_apply,
        Finset.sum_range_succ, Finset.sum_range_succ, ← hy_iter]
      rw [totalTravelTime_apply, totalTravelTimeMinus_apply, totalTravelTimePlus_apply] at hτ_ℓ
      linarith
  have hprefix_bound : ∀ t : ℝ, 0 ≤ t → t ≤ traj.τ k₀ →
      ‖x t - x₀ - t • L.frds₀‖ ≤ 3 * B_seg * V_max ∧ ‖y t - y₀‖ ≤ C_y := by
    intro t ht0 htk₀
    have hex_j : ∃ j ≤ k₀, t ∈ Icc (traj.τ j) (traj.τ (j + 1)) := by
      have hind : ∀ m : ℕ, t ≤ traj.τ m → ∃ j ≤ m, t ∈ Icc (traj.τ j) (traj.τ (j + 1)) := by
        intro m; induction m with
        | zero => intro hm0; exact ⟨0, le_rfl, ⟨by linarith [traj.τ_zero],
            hm0.trans (le_of_lt (traj.τ_strictMono Nat.zero_lt_one))⟩⟩
        | succ m ih =>
          intro hm; by_cases htm : t ≤ traj.τ m
          · obtain ⟨j, hj, hmem⟩ := ih htm; exact ⟨j, Nat.le_succ_of_le hj, hmem⟩
          · push Not at htm; exact ⟨m, Nat.le_succ m, ⟨le_of_lt htm, hm⟩⟩
      exact hind k₀ htk₀
    obtain ⟨j, hjk₀, htj⟩ := hex_j
    have hyj_norm : ‖y (traj.τ j)‖ ≤ max R₃ B_y := by
      have hj3 : j ≤ 3 := hjk₀.trans hk₀_le
      have hr3 : ‖y (traj.τ j)‖ ≤ R₃ := by
        rcases j with _ | _ | _ | _ | j
        · rw [hy0_eq.2]; exact hy₀_norm.trans
            ((hstepR_ge R hR).trans ((hstepR_ge R₁ hR₁).trans (hstepR_ge R₂ hR₂)))
        · exact hb0.2.trans ((hstepR_ge R₁ hR₁).trans (hstepR_ge R₂ hR₂))
        · exact hb1.2.trans (hstepR_ge R₂ hR₂)
        · exact hb2.2
        · omega
      exact hr3.trans (le_max_left _ _)
    have hyt_norm : ‖y t‖ ≤ stepRadius K yslNorm (max R₃ B_y) := by
      have hfl := (traj.segment j).1 t htj; have hdt : 0 ≤ t - traj.τ j := sub_nonneg.2 htj.1
      cases hside : traj.side j
      · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hfl
        rw [hfl.2]; exact (hseg_y _ _ (hR₃.trans (le_max_left _ _)) hyj_norm _ hdt).2
      · simp only [hside, ↓reduceIte] at hfl
        rw [hfl.2]; exact (hseg_y _ _ (hR₃.trans (le_max_left _ _)) hyj_norm _ hdt).1
    have hx_prefix : ∀ m ≤ k₀, ‖x (traj.τ m) - x₀ - traj.τ m • L.frds₀‖ ≤ traj.τ m * V_max := by
      intro m; induction m with
      | zero => intro _; rw [hy0_eq.1, traj.τ_zero]; simp
      | succ m ih =>
        intro hm
        have hdecomp : x (traj.τ (m + 1)) - x₀ - traj.τ (m + 1) • L.frds₀ =
            (x (traj.τ m) - x₀ - traj.τ m • L.frds₀) +
              (x (traj.τ (m + 1)) - x (traj.τ m) - (traj.τ (m + 1) - traj.τ m) • L.frds₀) := by
          rw [sub_smul]; abel
        rw [hdecomp]
        have hadd := add_le_add (ih (Nat.le_of_succ_le hm))
          (hseg_x m (traj.τ (m + 1))
            (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self m)))))
        exact (norm_add_le _ _).trans (hadd.trans (le_of_eq (by ring)))
    have hdecomp_t : x t - x₀ - t • L.frds₀ =
        (x (traj.τ j) - x₀ - traj.τ j • L.frds₀) +
          (x t - x (traj.τ j) - (t - traj.τ j) • L.frds₀) := by rw [sub_smul]; abel
    have hxt : ‖x t - x₀ - t • L.frds₀‖ ≤ 3 * B_seg * V_max := by
      rw [hdecomp_t]
      have hV : 0 ≤ V_max := by dsimp [V_max]; positivity
      have h1 : ‖(x (traj.τ j) - x₀ - traj.τ j • L.frds₀) +
            (x t - x (traj.τ j) - (t - traj.τ j) • L.frds₀)‖ ≤
          traj.τ j * V_max + (t - traj.τ j) * V_max :=
        (norm_add_le _ _).trans (add_le_add (hx_prefix j hjk₀) (hseg_x j t htj))
      have h2 : traj.τ j * V_max + (t - traj.τ j) * V_max = t * V_max := by ring
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (htk₀.trans hk₀_τ) hV)
    have hstep1_le2 : stepRadius K yslNorm (max R₃ B_y) ≤
        stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) :=
      hstepR_ge _ (le_trans (hR₃.trans (le_max_left _ _))
        (hstepR_ge _ (hR₃.trans (le_max_left _ _))))
    exact ⟨hxt, (norm_sub_le _ _).trans (by dsimp [C_y]; linarith)⟩
  have hmain_t : ∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y := by
    intro t ht0
    by_cases htk₀ : t ≤ traj.τ k₀
    · obtain ⟨hxt, hyt⟩ := hprefix_bound t ht0 htk₀
      have : 0 ≤ M_x + 2 * t_up * V_max := by positivity
      exact ⟨by dsimp [C_x]; linarith, hyt⟩
    · push Not at htk₀
      have hex_m : ∃ m : ℕ, t < traj.τ (k₀ + 2 * (m + 1)) := by
        obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 traj.τ_tendsto (t + 1))
        refine ⟨N, by linarith [hN (k₀ + 2 * (N + 1)) (by omega)]⟩
      classical
      have hex_min : ∃ ℓ : ℕ, traj.τ (k₀ + 2 * ℓ) ≤ t ∧ t < traj.τ (k₀ + 2 * (ℓ + 1)) := by
        obtain ⟨M, hM⟩ := hex_m
        induction M with
        | zero => exact ⟨0, le_of_lt htk₀, hM⟩
        | succ m ih =>
          by_cases htm : t < traj.τ (k₀ + 2 * (m + 1))
          · exact ih htm
          · exact ⟨m + 1, not_lt.1 htm, hM⟩
      obtain ⟨ℓ, hlower, hupper⟩ := hex_min
      set k : ℕ := k₀ + 2 * ℓ
      obtain ⟨hxy_ℓ, hτ_ℓ, hside_k⟩ := hstep_return ℓ
      have hmem_ℓ : L.switchFun (x (traj.τ k)) (y (traj.τ k)) = 0 ∧
          L.TPlus ≤ L.hy₀ (y (traj.τ k)) := by
        simpa [← hxy_ℓ] using (L.mapsTo_returnMap hrep).iterate ℓ
          (x := (x (traj.τ k₀), y (traj.τ k₀))) ⟨hk₀_sw, hk₀_H⟩
      have hy_iter : y (traj.τ k) = L.returnMapY^[ℓ] (y (traj.τ k₀)) := by
        have h2 := (L.iterate_returnMapX_eq (x (traj.τ k₀)) (y (traj.τ k₀)) ℓ).2
        rwa [← hxy_ℓ] at h2
      have hyk_norm : ‖y (traj.τ k)‖ ≤ B_y := by rw [hy_iter]; exact horb_k₀ ℓ
      have hup_k := hup (y (traj.τ k)) hmem_ℓ.2 hyk_norm
      have hdt₁ : 0 < traj.τ (k + 1) - traj.τ k :=
        sub_pos.2 (traj.τ_strictMono (Nat.lt_succ_self k))
      have hfl₁ := (traj.segment k).1 (traj.τ (k + 1))
        (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self k))))
      rw [show traj.side k = false from hside_k] at hfl₁
      simp only [Bool.false_eq_true, ↓reduceIte] at hfl₁
      obtain ⟨_, hdt₁_eq, hdt₂_eq, _⟩ := htwo_seg k hmem_ℓ.1 hmem_ℓ.2 hside_k
      have hside_k1 : traj.side (k + 1) = true := by
        rw [(traj.segment k).2.2.2, show traj.side k = false from hside_k]; rfl
      have hdrift_k :
          ‖(x (traj.τ k) - x (traj.τ k₀)) - (traj.τ k - traj.τ k₀) • L.frds₀‖ ≤ M_x := by
        have h1 := L.iterate_returnMapX_sub_drift_norm_le hrep hBy hk₀_sw hk₀_H horb_k₀ ℓ
        have hx_eq : (L.returnMap^[ℓ] (x (traj.τ k₀), y (traj.τ k₀))).1 = x (traj.τ k) := by
          rw [← hxy_ℓ]
        rwa [hx_eq, ← hτ_ℓ] at h1
      have ht_lt_k2 : t < traj.τ (k + 2) := by
        rwa [← show k₀ + 2 * (ℓ + 1) = k + 2 by dsimp [k]; omega]
      have hmax_nn : 0 ≤ max R₃ B_y := hR₃.trans (le_max_left _ _)
      have hstep1_nn : 0 ≤ stepRadius K yslNorm (max R₃ B_y) :=
        hmax_nn.trans (hstepR_ge _ hmax_nn)
      have hstep1_le : stepRadius K yslNorm (max R₃ B_y) ≤
          stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) :=
        hstepR_ge _ hstep1_nn
      have hy_k1_norm : ‖y (traj.τ (k + 1))‖ ≤ stepRadius K yslNorm (max R₃ B_y) := by
        rw [hfl₁.2]
        exact (hseg_y _ _ hmax_nn (hyk_norm.trans (le_max_right _ _)) _ (le_of_lt hdt₁)).2
      have htail : ‖x t - x (traj.τ k) - (t - traj.τ k) • L.frds₀‖ ≤ 2 * t_up * V_max ∧
          ‖y t‖ ≤ stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) := by
        by_cases htk1 : t ≤ traj.τ (k + 1)
        · have hfl := (traj.segment k).1 t ⟨hlower, htk1⟩
          rw [show traj.side k = false from hside_k] at hfl
          simp only [Bool.false_eq_true, ↓reduceIte] at hfl
          have hyt : ‖y t‖ ≤ stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) := by
            rw [hfl.2]
            exact ((hseg_y _ _ hmax_nn (hyk_norm.trans (le_max_right _ _)) _
              (sub_nonneg.2 hlower)).2).trans hstep1_le
          have hdt_le : t - traj.τ k ≤ 2 * t_up := by
            have h1 : traj.τ (k + 1) - traj.τ k ≤ t_up := hdt₁_eq.trans_le hup_k.1
            have h2 : 0 ≤ t_up := le_of_lt ht_up
            linarith
          exact ⟨(hseg_x k t ⟨hlower, htk1⟩).trans (mul_le_mul_of_nonneg_right hdt_le hV_nn), hyt⟩
        · push Not at htk1
          have hdecomp_tail := two_seg_smul_decomp (x (traj.τ k)) (x (traj.τ (k + 1))) (x t)
            L.frds₀ (traj.τ k) (traj.τ (k + 1)) t
          have hxt : ‖x t - x (traj.τ k) - (t - traj.τ k) • L.frds₀‖ ≤ 2 * t_up * V_max := by
            rw [hdecomp_tail]
            have hseg1 := hseg_x k (traj.τ (k + 1))
              (right_mem_Icc.2 (le_of_lt (traj.τ_strictMono (Nat.lt_succ_self k))))
            have hseg2 := hseg_x (k + 1) t ⟨le_of_lt htk1, le_of_lt ht_lt_k2⟩
            have h1 : ‖(x (traj.τ (k + 1)) - x (traj.τ k) -
                  (traj.τ (k + 1) - traj.τ k) • L.frds₀) +
                  (x t - x (traj.τ (k + 1)) - (t - traj.τ (k + 1)) • L.frds₀)‖ ≤
                (t - traj.τ k) * V_max :=
              ((norm_add_le _ _).trans (add_le_add hseg1 hseg2)).trans_eq
                (by rw [← add_mul, sub_add_sub_cancel'])
            have hdt_le : t - traj.τ k ≤ 2 * t_up := by
              have h1' : traj.τ (k + 1) - traj.τ k ≤ t_up := hdt₁_eq.trans_le hup_k.1
              have h2' : traj.τ (k + 2) - traj.τ (k + 1) ≤ t_up := hdt₂_eq.trans_le hup_k.2
              linarith [ht_lt_k2]
            exact h1.trans (mul_le_mul_of_nonneg_right hdt_le hV_nn)
          have hfl := (traj.segment (k + 1)).1 t ⟨le_of_lt htk1, le_of_lt ht_lt_k2⟩
          rw [show traj.side (k + 1) = true from hside_k1] at hfl
          simp only [↓reduceIte] at hfl
          have hyt : ‖y t‖ ≤ stepRadius K yslNorm (stepRadius K yslNorm (max R₃ B_y)) := by
            rw [hfl.2]
            exact (hseg_y _ _ hstep1_nn hy_k1_norm _ (sub_nonneg.2 (le_of_lt htk1))).1
          exact ⟨hxt, hyt⟩
      have hdecomp_all := three_seg_smul_decomp x₀ (x (traj.τ k₀)) (x (traj.τ k)) (x t) L.frds₀
        (traj.τ k₀) (traj.τ k) t
      have htau_k₀_nn : 0 ≤ traj.τ k₀ := by
        calc (0 : ℝ) = traj.τ 0 := traj.τ_zero.symm
        _ ≤ traj.τ k₀ := traj.τ_strictMono.monotone (Nat.zero_le k₀)
      have hpref_k₀ := hprefix_bound (traj.τ k₀) htau_k₀_nn le_rfl
      have hxt_all : ‖x t - x₀ - t • L.frds₀‖ ≤ C_x := by
        rw [hdecomp_all]
        have h12 : ‖(x (traj.τ k₀) - x₀ - traj.τ k₀ • L.frds₀) +
              ((x (traj.τ k) - x (traj.τ k₀)) - (traj.τ k - traj.τ k₀) • L.frds₀)‖ ≤
            3 * B_seg * V_max + M_x :=
          (norm_add_le _ _).trans (add_le_add hpref_k₀.1 hdrift_k)
        exact (norm_add_le _ _).trans (add_le_add h12 htail.1)
      have hyt_all : ‖y t - y₀‖ ≤ C_y :=
        (norm_sub_le _ _).trans (add_le_add htail.2 hy₀_norm)
      exact ⟨hxt_all, hyt_all⟩
  refine ⟨hmain_t, fun t ht1 ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hrewrite : t⁻¹ • (x t - x₀) - L.frds₀ = t⁻¹ • (x t - x₀ - t • L.frds₀) := by
    conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt ht_pos)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hmain_t t (le_of_lt ht_pos)).1 (inv_nonneg.2 (le_of_lt ht_pos))

private lemma nonSlidingTruncatedTraj_exists_side_false (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F}
    (hH0 : L.switchFun x₀ y₀ = 0) (hy₀ : L.TPlus ≤ L.hy₀ y₀) :
    ∃ x : ℝ → E, ∃ y : ℝ → F,
      ∃ traj : NonSlidingTruncatedTraj L x₀ y₀ x y, traj.side 0 = false := by
  have hrep' := hrep; rw [L.isRepellingSlidingCase_def] at hrep'
  let p : ℕ → E × F := fun ℓ ↦ L.returnMap^[ℓ] (x₀, y₀)
  have hp_mem : ∀ ℓ : ℕ, L.switchFun (p ℓ).1 (p ℓ).2 = 0 ∧ L.TPlus ≤ L.hy₀ (p ℓ).2 := fun ℓ ↦
    (L.mapsTo_returnMap hrep).iterate ℓ ⟨hH0, hy₀⟩
  let q : ℕ → E × F := fun ℓ ↦
    (L.flowXMinus (L.returnTimeMinus (p ℓ).2) (p ℓ).1,
      L.flowYMinus (L.returnTimeMinus (p ℓ).2) (p ℓ).2)
  let segDur : ℕ → ℝ := fun k ↦
    if k % 2 = 0 then L.returnTimeMinus (p (k / 2)).2 else L.returnTimePlus (p (k / 2)).2
  let nodePt : ℕ → E × F := fun k ↦ if k % 2 = 0 then p (k / 2) else q (k / 2)
  let τ : ℕ → ℝ := Nat.rec 0 (fun k acc ↦ acc + segDur k)
  let side : ℕ → Bool := fun k ↦ k % 2 = 1
  have hq_mem : ∀ ℓ : ℕ, L.switchFun (q ℓ).1 (q ℓ).2 = 0 ∧ L.hy₀ (q ℓ).2 < L.TPlus := by
    intro ℓ
    have hgt : L.TMinus < L.hy₀ (p ℓ).2 := lt_of_lt_of_le hrep'.2.1 (hp_mem ℓ).2
    refine ⟨?_, ?_⟩
    · dsimp [q]
      rw [L.switchFun_flowMinus_eq, (hp_mem ℓ).1, zero_add, returnTimeMinus_apply]
      exact L.switchAlongMinus_tMinus hgt
    · dsimp [q]; rw [returnTimeMinus_apply]
      exact lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hgt) hrep'.2.1
  have hq_next : ∀ ℓ : ℕ,
      L.flowXPlus (L.returnTimePlus (p ℓ).2) (q ℓ).1 = (p (ℓ + 1)).1 ∧
      L.flowYPlus (L.returnTimePlus (p ℓ).2) (q ℓ).2 = (p (ℓ + 1)).2 := by
    intro ℓ
    have hsuc : p (ℓ + 1) = L.returnMap (p ℓ) :=
      Function.iterate_succ_apply' L.returnMap ℓ (x₀, y₀)
    dsimp only [q]
    rw [hsuc, returnMap_apply, returnMapX_apply, returnMapY_apply,
      L.flowXMinus_eq, L.flowXPlus_eq, add_assoc]
    exact ⟨rfl, rfl⟩
  have hdur_pos : ∀ k : ℕ, 0 < segDur k := by
    intro k; dsimp [segDur]; split_ifs
    · exact L.returnTimeMinus_pos hrep (hp_mem _).2
    · exact L.returnTimePlus_pos hrep (hp_mem _).2
  have hτ_strict : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change τ k < τ k + segDur k; linarith [hdur_pos k]
  obtain ⟨B_y, _, horb⟩ := L.exists_returnMapY_orbit_bound hrep (norm_nonneg y₀)
  obtain ⟨t_low, ht_low, hlow⟩ := L.exists_returnTime_lower_bound hrep (norm_nonneg y₀ |>.trans
    (show ‖y₀‖ ≤ B_y by simpa using horb y₀ hy₀ le_rfl 0))
  have hp2 : ∀ ℓ : ℕ, (p ℓ).2 = L.returnMapY^[ℓ] y₀ := fun ℓ ↦
    (L.iterate_returnMapX_eq x₀ y₀ ℓ).2
  have hdur_low : ∀ k : ℕ, t_low ≤ segDur k := by
    intro k; dsimp [segDur]
    have hy_mem : L.TPlus ≤ L.hy₀ (p (k / 2)).2 := (hp_mem _).2
    have hy_norm : ‖(p (k / 2)).2‖ ≤ B_y := by rw [hp2]; exact horb y₀ hy₀ le_rfl _
    split_ifs
    · exact (hlow _ hy_mem hy_norm).1
    · exact (hlow _ hy_mem hy_norm).2
  have hτ_ge : ∀ k : ℕ, (k : ℝ) * t_low ≤ τ k := by
    intro k; induction k with
    | zero => simp [τ]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      change τ k + segDur k ≥ _
      linarith [hdur_low k]
  have hτ_tendsto : Tendsto τ atTop atTop :=
    tendsto_atTop_mono hτ_ge (tendsto_natCast_atTop_atTop.atTop_mul_const ht_low)
  classical
  have hex_Ico : ∀ {t : ℝ}, 0 ≤ t → ∃ k : ℕ, t ∈ Ico (τ k) (τ (k + 1)) := by
    intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hτ_tendsto (t + 1))
    have hltN : t < τ N := by linarith [hN N le_rfl]
    clear hN
    induction N with
    | zero => exfalso; change t < 0 at hltN; linarith
    | succ N ih =>
      rcases lt_or_ge t (τ N) with hlt | hge
      · exact ih hlt
      · exact ⟨N, hge, hltN⟩
  let idx (t : ℝ) : ℕ := if h : 0 ≤ t then Classical.choose (hex_Ico h) else 0
  have hidx_Ico : ∀ (t : ℝ) (ht : 0 ≤ t), t ∈ Ico (τ (idx t)) (τ (idx t + 1)) := fun t ht ↦ by
    have heq : idx t = Classical.choose (hex_Ico ht) := dite_eq_left ht
    rw [heq]; exact Classical.choose_spec (hex_Ico ht)
  have hidx_mem : ∀ (t : ℝ), 0 ≤ t → t ∈ Icc (τ (idx t)) (τ (idx t + 1)) := fun t ht ↦
    Ico_subset_Icc_self (hidx_Ico t ht)
  let x : ℝ → E := fun t ↦
    let k := idx t
    if k % 2 = 0 then L.flowXMinus (t - τ k) (nodePt k).1
    else L.flowXPlus (t - τ k) (nodePt k).1
  let y : ℝ → F := fun t ↦
    let k := idx t
    if k % 2 = 0 then L.flowYMinus (t - τ k) (nodePt k).2
    else L.flowYPlus (t - τ k) (nodePt k).2
  have hxy_node : ∀ k : ℕ, x (τ k) = (nodePt k).1 ∧ y (τ k) = (nodePt k).2 := by
    intro k
    have hmem_k := hidx_Ico (τ k)
      (by linarith [hτ_ge k, mul_nonneg (Nat.cast_nonneg k) (le_of_lt ht_low)])
    have hk_eq : idx (τ k) = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : idx (τ k) + 1 ≤ k := hlt
        have := hτ_strict.monotone hle
        linarith [hmem_k.2]
      · have := hτ_strict hgt
        linarith [hmem_k.1]
    dsimp [x, y]; rw [hk_eq, sub_self]
    split_ifs <;> simp
  refine ⟨x, y, {
    τ := τ
    side := side
    τ_zero := rfl
    τ_strictMono := hτ_strict
    τ_tendsto := hτ_tendsto
    init := by
      have h0 := hxy_node 0
      change x 0 = x₀ ∧ y 0 = y₀
      simpa [nodePt, p, show τ 0 = 0 from rfl] using h0
    segment := fun k ↦ ?_ }, rfl⟩
  have hseg_idx : ∀ t ∈ Ioo (τ k) (τ (k + 1)), idx t = k := by
    intro t ht
    have hmem_t := hidx_mem t
      (by linarith [hτ_ge k, mul_nonneg (Nat.cast_nonneg k) (le_of_lt ht_low), ht.1])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : idx t + 1 ≤ k := hlt
      have := hτ_strict.monotone this; linarith [hmem_t.2, ht.1]
    · have : k + 1 ≤ idx t := hgt
      have := hτ_strict.monotone this; linarith [hmem_t.1, ht.2]
  have hnode_succ : ∀ k : ℕ,
      (if k % 2 = 0 then
        (L.flowXMinus (segDur k) (nodePt k).1, L.flowYMinus (segDur k) (nodePt k).2)
      else
        (L.flowXPlus (segDur k) (nodePt k).1, L.flowYPlus (segDur k) (nodePt k).2)) =
        nodePt (k + 1) := by
    intro j
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hj0 : j % 2 = 0 := by omega
      have hj1 : (j + 1) % 2 ≠ 0 := by omega
      have hd0 : j / 2 = m := by omega
      have hd1 : (j + 1) / 2 = m := by omega
      simp only [hj0, ↓reduceIte, segDur, nodePt, hj1, hd0, hd1, q]
    · have hj0 : j % 2 ≠ 0 := by omega
      have hj1 : (j + 1) % 2 = 0 := by omega
      have hd0 : j / 2 = m := by omega
      have hd1 : (j + 1) / 2 = m + 1 := by omega
      simp only [hj0, ↓reduceIte, segDur, nodePt, hj1, hd0, hd1]
      exact Prod.ext (hq_next m).1 (hq_next m).2
  have hxy_on_Icc : ∀ t ∈ Icc (τ k) (τ (k + 1)),
      if side k then
        x t = L.flowXPlus (t - τ k) (x (τ k)) ∧ y t = L.flowYPlus (t - τ k) (y (τ k))
      else
        x t = L.flowXMinus (t - τ k) (x (τ k)) ∧ y t = L.flowYMinus (t - τ k) (y (τ k)) := by
    intro t ht
    have hside_iff : side k = true ↔ k % 2 = 1 := by simp [side]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [sub_self]
      cases hsk : side k <;> simp [L.flowXPlus_zero, L.flowYPlus_zero,
        L.flowXMinus_zero, L.flowYMinus_zero]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have hsucc := hnode_succ k
        have hd_eq : τ (k + 1) - τ k = segDur k := by change τ k + segDur k - τ k = segDur k; ring
        rw [hd_eq, (hxy_node k).1, (hxy_node k).2, (hxy_node (k + 1)).1, (hxy_node (k + 1)).2]
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hsf : side k = false := by simp [side, hk0]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]; simp only [hk0, ↓reduceIte] at hsucc
          exact ⟨congrArg Prod.fst hsucc.symm, congrArg Prod.snd hsucc.symm⟩
        · have hst : side k = true := by simp [side, hk1]
          simp only [hst, ↓reduceIte]; simp only [hk1, Nat.one_ne_zero, ↓reduceIte] at hsucc
          exact ⟨congrArg Prod.fst hsucc.symm, congrArg Prod.snd hsucc.symm⟩
      · have hidx_k := hseg_idx t ⟨ht_gt, ht_lt⟩
        rw [(hxy_node k).1, (hxy_node k).2]
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hsf : side k = false := by simp [side, hk0]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          dsimp [x, y]; rw [hidx_k]; simp [hk0]
        · have hst : side k = true := by simp [side, hk1]
          simp only [hst, ↓reduceIte]
          dsimp [x, y]; rw [hidx_k]; simp [hk1]
  refine ⟨hxy_on_Icc, fun t ht ↦ ?_, ?_, ?_⟩
  · have hfl := hxy_on_Icc t (Ioo_subset_Icc_self ht)
    have hidx_k := hseg_idx t ht
    have hdt_Ioo : t - τ k ∈ Ioo 0 (segDur k) := by
      have : τ (k + 1) = τ k + segDur k := rfl
      exact ⟨sub_pos.2 ht.1, by linarith [ht.2]⟩
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hsf : side k = false := by simp [side, hk0]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
      have hd_eq : segDur k = L.tMinus (p (k / 2)).2 := by simp [segDur, hk0]
      have hnd : nodePt k = p (k / 2) := by simp [nodePt, hk0]
      have hgt : L.TMinus < L.hy₀ (p (k / 2)).2 := lt_of_lt_of_le hrep'.2.1 (hp_mem _).2
      rw [hfl.1, hfl.2, (hxy_node k).1, (hxy_node k).2, hnd, L.switchFun_flowMinus_eq,
        (hp_mem _).1, zero_add]
      exact L.switchAlongMinus_neg_of_mem_Ioo hgt (hd_eq ▸ hdt_Ioo)
    · have hst : side k = true := by simp [side, hk1]
      simp only [hst, ↓reduceIte] at hfl ⊢
      have hd_eq : segDur k = L.tPlus (q (k / 2)).2 := by
        simp [segDur, hk1, q, returnTimePlus_apply, returnTimeMinus_apply]
      have hnd : nodePt k = q (k / 2) := by simp [nodePt, hk1]
      rw [hfl.1, hfl.2, (hxy_node k).1, (hxy_node k).2, hnd, L.switchFun_flowPlus_eq,
        (hq_mem _).1, zero_add]
      exact L.switchAlongPlus_pos_of_mem_Ioo (hq_mem _).2 (hd_eq ▸ hdt_Ioo)
  · rw [(hxy_node (k + 1)).1, (hxy_node (k + 1)).2]
    dsimp [nodePt]; split_ifs
    · exact (hp_mem _).1
    · exact (hq_mem _).1
  · dsimp [side]; rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp [hk0, hk1']
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp [hk1, hk0']

/-- Non-vacuity witness for `NonSlidingTruncatedTraj`: every `(x₀, y₀) ∈ ℋ₀⁺` in the repelling
sliding regime admits a non-sliding piecewise truncated trajectory `(x(t), y(t))` built by
alternating `F_-` and `F_+` segments at the iterates of `returnMap`. -/
theorem nonSlidingTruncatedTraj_exists (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {x₀ : E} {y₀ : F}
    (hH0 : L.switchFun x₀ y₀ = 0) (hy₀ : L.TPlus ≤ L.hy₀ y₀) :
    ∃ x : ℝ → E, ∃ y : ℝ → F, Nonempty (NonSlidingTruncatedTraj L x₀ y₀ x y) := by
  obtain ⟨x, y, traj, _⟩ := L.nonSlidingTruncatedTraj_exists_side_false hrep hH0 hy₀
  exact ⟨x, y, ⟨traj⟩⟩

/-- Disproof of the literal `‖y₀‖`-only uniformity claim in Theorem 2 (`main.tex:995`): for
every repelling-sliding `LinearizedSlowFast E F` and every `R ≥ 0`, there exists **no** constant
`C_x ≥ 0` depending only on `‖y₀‖ ≤ R` such that every non-sliding truncated trajectory starting
with `‖y₀‖ ≤ R` satisfies `‖t⁻¹ • (x(t) - x₀) - f_{rd,s}^0‖ ≤ C_x / t` for large `t` (even
allowing an arbitrary trajectory-dependent transient threshold `T₀`). Indeed, starting at
`(x₀, 0)` with large `switchFun x₀ 0 > 0` forces an arbitrarily long `F_+` pre-segment before
entering `ℋ₀⁺`, creating a permanent `O(|H(x₀, 0)|)` slow-drift offset. -/
theorem not_thm_convergence_normY_only (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ¬ ∃ C_x : ℝ, 0 ≤ C_x ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → NonSlidingTruncatedTraj L x₀ y₀ x y →
        ∃ T₀ : ℝ, ∀ t : ℝ, max 1 T₀ ≤ t →
          ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t := by
  rintro ⟨C_x, hCx, hbd⟩
  have hdiff_ne : L.fPlus₀ - L.frds₀ ≠ 0 := by
    intro h0
    have := congrArg L.hrdx₀ h0
    rw [map_sub, L.hrdx₀_frds₀_eq_zero, sub_zero, map_zero] at this
    exact L.hrdx₀_fPlus₀_neg.ne this
  have hdiff_pos : 0 < ‖L.fPlus₀ - L.frds₀‖ := norm_pos_iff.2 hdiff_ne
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  let R_y : ℝ := ‖L.yslPlus‖ + K * ‖L.yslPlus‖
  have hRy : 0 ≤ R_y := by positivity
  have hy_bd : ∀ s : ℝ, 0 ≤ s → ‖L.flowYPlus s 0‖ ≤ R_y := fun s hs ↦ by
    rw [L.flowYPlus_eq]
    have h1 := L.norm_flowY_le hK hα hdecay hs (by simp : ‖(0 : F)‖ ≤ 0) (ysl := L.yslPlus)
    simpa [R_y] using h1
  obtain ⟨C_tail, _, hCtail, _, htail_bd⟩ := L.thm_convergence hrep hRy
  let B : ℝ := (C_x + C_tail + 1) / ‖L.fPlus₀ - L.frds₀‖
  have hB_pos : 0 < B := by positivity
  obtain ⟨x₀, _, t₁, ht₁_gt, ht₁_Ico, ht₁_sw, ht₁_H⟩ := L.exists_reach_time_gt_of_normY hrep B
  have ht₁_pos : 0 < t₁ := hB_pos.trans ht₁_gt
  let x₁ : E := L.flowXPlus t₁ x₀
  let y₁ : F := L.flowYPlus t₁ 0
  obtain ⟨x_tail, y_tail, traj_tail, hside0⟩ :=
    L.nonSlidingTruncatedTraj_exists_side_false hrep ht₁_sw ht₁_H
  let τ : ℕ → ℝ := fun k ↦ Nat.casesOn k 0 (fun m ↦ t₁ + traj_tail.τ m)
  let side : ℕ → Bool := fun k ↦ Nat.casesOn k true traj_tail.side
  let x : ℝ → E := fun t ↦ if t ≤ t₁ then L.flowXPlus t x₀ else x_tail (t - t₁)
  let y : ℝ → F := fun t ↦ if t ≤ t₁ then L.flowYPlus t 0 else y_tail (t - t₁)
  have htail_eq : ∀ u : ℝ, t₁ ≤ u → x u = x_tail (u - t₁) ∧ y u = y_tail (u - t₁) := by
    intro u hu
    dsimp [x, y]
    split_ifs with hle
    · obtain rfl := le_antisymm hle hu
      rw [sub_self]
      exact ⟨traj_tail.init.1.symm, traj_tail.init.2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hτ_ge : ∀ m : ℕ, t₁ ≤ t₁ + traj_tail.τ m := fun m ↦ by
    have h0 : (0 : ℝ) ≤ traj_tail.τ m := by
      rw [← traj_tail.τ_zero]; exact traj_tail.τ_strictMono.monotone (Nat.zero_le m)
    linarith
  let traj : NonSlidingTruncatedTraj L x₀ 0 x y := {
    τ := τ
    side := side
    τ_zero := rfl
    τ_strictMono := strictMono_nat_of_lt_succ fun k ↦ by
      cases k with
      | zero => change (0 : ℝ) < t₁ + traj_tail.τ 0; rw [traj_tail.τ_zero, add_zero]; exact ht₁_pos
      | succ m =>
        change t₁ + traj_tail.τ m < t₁ + traj_tail.τ (m + 1)
        linarith [traj_tail.τ_strictMono (Nat.lt_succ_self m)]
    τ_tendsto := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 traj_tail.τ_tendsto (M - t₁)
      refine ⟨N + 1, fun k hk ↦ ?_⟩
      cases k with
      | zero => omega
      | succ m =>
        change M ≤ t₁ + traj_tail.τ m
        linarith [hN m (Nat.succ_le_succ_iff.1 hk)]
    init := by
      dsimp [x, y]
      rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim),
        ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowXPlus_zero, L.flowYPlus_zero]
      exact ⟨rfl, rfl⟩
    segment := fun k ↦ by
      cases k with
      | zero =>
        have hτ0 : τ 0 = 0 := rfl
        have hτ1 : τ (0 + 1) = t₁ := by simp [τ, traj_tail.τ_zero]
        have hside0' : side 0 = true := rfl
        have hx0_eq : x 0 = x₀ := by
          dsimp [x]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowXPlus_zero]
        have hy0_eq : y 0 = 0 := by
          dsimp [y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht₁_pos.le).elim), L.flowYPlus_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hside0', hτ0, hτ1]
          intro t ht
          simp only [↓reduceIte, sub_zero, hx0_eq, hy0_eq]
          dsimp [x, y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht.2).elim),
            ite_eq_left_iff.2 (fun h ↦ (h ht.2).elim)]
          exact ⟨rfl, rfl⟩
        · rw [hside0', hτ0, hτ1]
          intro t ht
          simp only [↓reduceIte]
          dsimp [x, y]
          rw [ite_eq_left_iff.2 (fun h ↦ (h ht.2.le).elim),
            ite_eq_left_iff.2 (fun h ↦ (h ht.2.le).elim)]
          exact ht₁_Ico t ⟨ht.1.le, ht.2⟩
        · rw [hτ1]
          obtain ⟨hx1, hy1⟩ := htail_eq t₁ le_rfl
          rw [sub_self] at hx1 hy1
          rw [hx1, hy1, traj_tail.init.1, traj_tail.init.2]
          exact ht₁_sw
        · rw [hside0']; simpa [side] using hside0
      | succ m =>
        have hm1 : t₁ ≤ τ (m + 1) := hτ_ge m
        have hnode := htail_eq (τ (m + 1)) hm1
        have hτ_sub : τ (m + 1) - t₁ = traj_tail.τ m := by dsimp [τ]; ring
        rw [hτ_sub] at hnode
        have hseg := traj_tail.segment m
        have hside_eq : side (m + 1) = traj_tail.side m := rfl
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
        · have ht_ge : t₁ ≤ t := hm1.trans ht.1
          have ht_tail := htail_eq t ht_ge
          have ht1 : τ (m + 1) ≤ t := ht.1
          have ht2 : t ≤ τ (m + 2) := ht.2
          have ht_Icc : t - t₁ ∈ Icc (traj_tail.τ m) (traj_tail.τ (m + 1)) :=
            ⟨by dsimp [τ] at ht1; linarith, by dsimp [τ] at ht2; linarith⟩
          have hfl := hseg.1 (t - t₁) ht_Icc
          have hdt : t - τ (m + 1) = (t - t₁) - traj_tail.τ m := by dsimp [τ]; ring
          rw [hside_eq, ht_tail.1, ht_tail.2, hnode.1, hnode.2, hdt]
          exact hfl
        · have ht_ge : t₁ ≤ t := hm1.trans ht.1.le
          have ht_tail := htail_eq t ht_ge
          have ht1 : τ (m + 1) < t := ht.1
          have ht2 : t < τ (m + 2) := ht.2
          have ht_Ioo : t - t₁ ∈ Ioo (traj_tail.τ m) (traj_tail.τ (m + 1)) :=
            ⟨by dsimp [τ] at ht1; linarith, by dsimp [τ] at ht2; linarith⟩
          rw [hside_eq, ht_tail.1, ht_tail.2]
          exact hseg.2.1 (t - t₁) ht_Ioo
        · have hsucc := htail_eq (τ (m + 2)) (hτ_ge (m + 1))
          have hτ_sub2 : τ (m + 2) - t₁ = traj_tail.τ (m + 1) := by dsimp [τ]; ring
          rw [hsucc.1, hsucc.2, hτ_sub2]
          exact hseg.2.2.1
        · exact hseg.2.2.2 }
  obtain ⟨T₀, hT₀⟩ := hbd x₀ 0 x y (by simpa using hR) traj
  let t : ℝ := max 1 (max T₀ (t₁ + 1))
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_ge_T0 : max 1 T₀ ≤ t := max_le ht_ge1 ((le_max_left _ _).trans (le_max_right _ _))
  have ht_gt_t1 : t₁ < t := by
    have : t₁ + 1 ≤ t := (le_max_right T₀ (t₁ + 1)).trans (le_max_right 1 _)
    linarith
  have hx_bd : ‖x t - x₀ - t • L.frds₀‖ ≤ C_x := by
    have h1 := hT₀ t ht_ge_T0
    have hrewrite : x t - x₀ - t • L.frds₀ = t • (t⁻¹ • (x t - x₀) - L.frds₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rw [hrewrite, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc
      t * ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ t * (C_x / t) :=
        mul_le_mul_of_nonneg_left h1 ht_pos.le
      _ = C_x := mul_div_cancel₀ _ ht_pos.ne'
  have hxt_tail : x t = x_tail (t - t₁) := (htail_eq t ht_gt_t1.le).1
  have htail_bd_t : ‖x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀‖ ≤ C_tail := by
    have hspec := (htail_bd x₁ y₁ x_tail y_tail (hy_bd t₁ ht₁_pos.le)
      (by rw [ht₁_sw, abs_zero]; exact hRy) traj_tail).1 (t - t₁) (by linarith)
    exact hspec.1
  have hx₁_eq : x₁ = x₀ + t₁ • L.fPlus₀ := L.flowXPlus_eq t₁ x₀
  have hdiff_id : t₁ • (L.fPlus₀ - L.frds₀) =
      (x t - x₀ - t • L.frds₀) - (x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀) := by
    rw [hxt_tail, hx₁_eq]; module
  have hnorm_le : t₁ * ‖L.fPlus₀ - L.frds₀‖ ≤ C_x + C_tail := by
    calc
      t₁ * ‖L.fPlus₀ - L.frds₀‖ = ‖t₁ • (L.fPlus₀ - L.frds₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le]
      _ ≤ ‖x t - x₀ - t • L.frds₀‖ + ‖x_tail (t - t₁) - x₁ - (t - t₁) • L.frds₀‖ := by
        rw [hdiff_id]; exact norm_sub_le _ _
      _ ≤ C_x + C_tail := add_le_add hx_bd htail_bd_t
  have hnorm_gt : C_x + C_tail + 1 < t₁ * ‖L.fPlus₀ - L.frds₀‖ := by
    have hmul := mul_lt_mul_of_pos_right ht₁_gt hdiff_pos
    have hB_eq : B * ‖L.fPlus₀ - L.frds₀‖ = C_x + C_tail + 1 := by
      dsimp [B]; exact div_mul_cancel₀ _ hdiff_pos.ne'
    linarith
  linarith

/-- Specialization of Theorem 2 to initial points `(x₀, y₀) ∈ ℋ₀`:
when `L.switchFun x₀ y₀ = 0`, the constants `C_x, C_y` depend strictly on `‖y₀‖ ≤ R`. -/
theorem thm_convergence_on_H0 (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_x C_y : ℝ, 0 ≤ C_x ∧ 0 ≤ C_y ∧
      ∀ (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F),
        ‖y₀‖ ≤ R → L.switchFun x₀ y₀ = 0 → NonSlidingTruncatedTraj L x₀ y₀ x y →
        (∀ t : ℝ, 0 ≤ t → ‖x t - x₀ - t • L.frds₀‖ ≤ C_x ∧ ‖y t - y₀‖ ≤ C_y) ∧
        (∀ t : ℝ, 1 ≤ t → ‖t⁻¹ • (x t - x₀) - L.frds₀‖ ≤ C_x / t) := by
  obtain ⟨C_x, C_y, hCx, hCy, h⟩ := L.thm_convergence hrep hR
  exact ⟨C_x, C_y, hCx, hCy, fun x₀ y₀ x y hy hsw ↦
    h x₀ y₀ x y hy (by rw [hsw, abs_zero]; exact hR)⟩

end General

end LinearizedSlowFast

end Papers.arxiv_2508_03942
