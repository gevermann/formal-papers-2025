module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468,
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16468.Adaptive
public import Papers.arxiv_2510_16468.AdaptiveSteps
public import Papers.arxiv_2510_16468.Smoothness

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Inner-Check Complexity Bound and Counterexample

Formalization of the repaired inner-loop inequality-check count complexity bound and
counterexample to the check-count lemma from Section 4 (`FW_L0,L1.tex`, `arXiv:2510.16468v5`)
of A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions*,
on general real Hilbert spaces `E`.

## Main declarations

- **Repaired check-count bounds**:
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le_succ`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le_of_isL0L1Smooth`.
- **Counterexample to the check-count bound**:
  `Papers.«arxiv-2510.16468».exists_adapt_checks_gt_claimed_bound`.

## Source correspondence

- Section 4 unlabelled check-count lemma in `FW_L0,L1.tex` (`arXiv:2510.16468v5`):
  In `FW_L0,L1.tex` (v5), Algorithm 2 updates one parameter at a time via the alternating
  `toggle` flag (uncapped in the TeX listing), and the check-count lemma states
  `∑_{i=0}^N n_i ≤ N (1 + log(ρ + 1) / log(ρ - 1)) +`
  `(1 / log(ρ - 1)) log((2 ρ max{L₀, L₁}) / (L₀₀ + L₁₀))` by treating both parameters as
  multiplied on every failed check and summing `N + 1` terms over `N` outer iterations.
  The Lean formalization models Algorithm 2 with explicit upper caps `L₀Max, L₁Max`
  (`IsAdaptL0L1FWTraj`). The counterexample
  `Papers.«arxiv-2510.16468».exists_adapt_checks_gt_claimed_bound` on
  `EuclideanSpace ℝ (Fin 1)` (`Q = Metric.closedBall 0 1`, `f x = 5000 * ‖x‖ ^ 2`,
  `L₀ = 10 ^ 4`, `L₁ = 1`, `rho = 10`, `L₀₀ = L₁₀ = 1`, `L₀Max = L₁Max = 10 ^ 8`,
  `x₀ = (10⁻¹ ^ 4) • e₀`) shows `nChecks 0 ≥ 10`, strictly exceeding both the `N = 0` and
  `1`-iteration forms of the capped `min(ρ L₀, L₀Max) + min(ρ L₁, L₁Max)` bound; the repaired
  `O(N)` bound via the product `L₀In i * L₁In i` across pairs of inner checks is proved in
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le`,
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le_succ`, and
  `Papers.«arxiv-2510.16468».IsAdaptL0L1FWTraj.sum_checks_le_of_isL0L1Smooth`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Repaired check-count bound and Section 3 counterexample -/

section CheckCountBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section CheckHelpers

variable {Q : Set E} {f : E → ℝ} {L₀ L₁ rho L₀Max L₁Max L₀₀ L₁₀ : ℝ}
  {x s : ℕ → E} {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}

private theorem per_step_check_bound_of_quad_exp_bnd
    (htraj :
      IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2) (i : ℕ) :
    (nChecks i : ℝ) ≤ 3 + 4 * Real.log (rho + 1) / Real.log (rho - 1) +
      2 / Real.log (rho - 1) * Real.log ((L₀Out i * L₁Out i) / (L₀In i * L₁In i)) := by
  have hrho0 := zero_lt_two.trans hrho
  have hrho1' := one_lt_two.trans hrho
  have hm1 : 0 < rho - 1 := sub_pos.2 hrho1'
  have hp1 : 0 < rho + 1 := by linarith
  rcases htraj.pos_bounds_in_out hrho1' hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max i with
    ⟨ha_pos, ha_max, hb_pos, hb_max, _⟩
  obtain ⟨t, hnt, _, hfail, hL₀eq, hL₁eq, _⟩ := htraj.step_spec i
  have hlmo := htraj.isLMO i
  have hmem_i := htraj.mem hQ hrho1'.le hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max i
  have hpassMax := adaptCheckPasses_of_quad_exp_bnd (s := s i) hL₀_nn hL₁_nn hL₀ hL₁
    (hL₀₀.trans_le hL₀₀Max) (hL₁₀.trans_le hL₁₀Max)
    (by rw [inner_sub_right]; linarith [hlmo (x i) hmem_i]) (hub (x i))
  set g := ‖gradient f (x i)‖
  have hg_nn : 0 ≤ g := norm_nonneg _
  set L₀d := adaptDivL₀ (L₀In i) (L₁In i) g rho
  set L₁d := adaptDivL₁ (L₀In i) (L₁In i) g rho
  set trace := adaptInnerTrace g rho L₀Max L₁Max L₀d L₁d (togIn i)
  have hL₀d_pos := adaptDivL₀_pos ha_pos hb_pos.le hg_nn hrho0
  have hL₁d_pos := adaptDivL₁_pos ha_pos.le hb_pos hg_nn hrho0
  have hL₀d_max := (adaptDivL₀_le ha_pos.le hb_pos.le hg_nn hrho1'.le).trans ha_max
  have hL₁d_max := (adaptDivL₁_le ha_pos.le hb_pos.le hg_nn hrho1'.le).trans hb_max
  let P : ℕ → ℝ := fun j ↦ (trace j).1 * (trace j).2.1
  have htr_inv := adaptInnerTrace_inv (togIn i) hg_nn hrho1' hL₀d_pos hL₀d_max hL₁d_pos hL₁d_max
  have hP_two : ∀ j : ℕ, j + 2 < t → (rho - 1) * P j ≤ P (j + 2) := fun j hjt ↦ by
    have h2 := adaptInnerTrace_two_step_growth (togIn i) hg_nn hrho hL₀d_pos hL₀d_max hL₁d_pos
      hL₁d_max j
    have hm := adaptInnerTrace_mono (togIn i) hg_nn hrho.le hL₀d_pos.le hL₀d_max hL₁d_pos.le
      hL₁d_max (Nat.le_add_right j 2)
    have hnb : (trace (j + 2)).1 < L₀Max ∨ (trace (j + 2)).2.1 < L₁Max := by
      by_contra hb
      push Not at hb
      exact hfail (j + 2) hjt ((le_antisymm (htr_inv _).2.1 hb.1) ▸
        (le_antisymm (htr_inv _).2.2.2 hb.2) ▸ hpassMax)
    rcases hnb with h1 | h2'
    · have hle1 := ((min_lt_iff.1 (h2.1.trans_lt h1)).resolve_right (lt_irrefl L₀Max)).le
      exact (by simp only [P]; ring : (rho - 1) * P j = ((rho - 1) * (trace j).1) *
        (trace j).2.1).trans_le (mul_le_mul ((min_eq_left hle1) ▸ h2.1) hm.2
          (htr_inv j).2.2.1.le (htr_inv _).1.le)
    · have hle2 := ((min_lt_iff.1 (h2.2.trans_lt h2')).resolve_right (lt_irrefl L₁Max)).le
      exact (by simp only [P]; ring : (rho - 1) * P j = (trace j).1 * ((rho - 1) *
        (trace j).2.1)).trans_le (mul_le_mul hm.1 ((min_eq_left hle2) ▸ h2.2)
          (mul_nonneg hm1.le (htr_inv j).2.2.1.le) (htr_inv _).1.le)
  set m : ℕ := (t - 1) / 2
  have hP_pow : ∀ r ≤ m, (rho - 1) ^ r * P 0 ≤ P (2 * r) := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ k ih =>
      exact (by ring : (rho - 1) ^ (k + 1) * P 0 =
        (rho - 1) * ((rho - 1) ^ k * P 0)).trans_le ((mul_le_mul_of_nonneg_left
          (ih (Nat.le_of_succ_le hr)) hm1.le).trans (hP_two (2 * k) (by omega)))
  have hm_mono := adaptInnerTrace_mono (togIn i) hg_nn hrho.le hL₀d_pos.le hL₀d_max hL₁d_pos.le
    hL₁d_max (by omega : 2 * m ≤ t)
  have hP0 : (L₀In i * L₁In i) / (rho + 1) ^ 2 ≤ P 0 := by
    simp only [P, trace, adaptInnerTrace_zero]
    rw [sq, ← div_mul_div_comm]
    exact mul_le_mul (adaptDivL₀_ge_div_add_one ha_pos.le hb_pos.le hg_nn hrho0)
      (adaptDivL₁_ge_div_add_one ha_pos.le hb_pos.le hg_nn hrho0)
      (div_nonneg hb_pos.le hp1.le) hL₀d_pos.le
  have hPt : (rho - 1) ^ m / (rho + 1) ^ 2 * (L₀In i * L₁In i) ≤ L₀Out i * L₁Out i := by
    have h_out : P (2 * m) ≤ L₀Out i * L₁Out i := by
      rw [hL₀eq, hL₁eq]
      exact mul_le_mul hm_mono.1 hm_mono.2 (htr_inv _).2.2.1.le (htr_inv _).1.le
    have h1 := (hP_pow m le_rfl).trans h_out
    have h2 := mul_le_mul_of_nonneg_left hP0 (pow_nonneg hm1.le m)
    linarith [show (rho - 1) ^ m / (rho + 1) ^ 2 * (L₀In i * L₁In i) =
      (rho - 1) ^ m * ((L₀In i * L₁In i) / (rho + 1) ^ 2) by ring]
  have hratio : (rho - 1) ^ m / (rho + 1) ^ 2 ≤ (L₀Out i * L₁Out i) / (L₀In i * L₁In i) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos ha_pos hb_pos)]
    have hm := mul_le_mul_of_nonneg_right hPt (by positivity : 0 ≤ (rho + 1) ^ 2)
    rwa [show (rho - 1) ^ m / (rho + 1) ^ 2 * (L₀In i * L₁In i) * (rho + 1) ^ 2 =
      (rho - 1) ^ m * (L₀In i * L₁In i) by field_simp] at hm
  have hlog_pos := Real.log_pos (by linarith : 1 < rho - 1)
  have hlog_le := Real.log_le_log (by positivity) hratio
  rw [Real.log_div (pow_ne_zero _ hm1.ne') (pow_ne_zero _ hp1.ne'), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at hlog_le
  have hmul :=
    mul_le_mul_of_nonneg_left hlog_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_pos.le)
  rw [show 2 / Real.log (rho - 1) * ((m : ℝ) * Real.log (rho - 1) - 2 * Real.log (rho + 1)) =
    2 * (m : ℝ) - 4 * Real.log (rho + 1) / Real.log (rho - 1) by
      field_simp [hlog_pos.ne']; ring] at hmul
  have : (nChecks i : ℝ) ≤ 2 * (m : ℝ) + 3 := by
    rw [hnt]
    exact_mod_cast (by omega : t + 1 ≤ 2 * ((t - 1) / 2) + 3)
  linarith

private theorem sum_checks_le_of_quad_exp_bnd
    (htraj :
      IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (3 + 4 * Real.log (rho + 1) / Real.log (rho - 1)) +
        2 / Real.log (rho - 1) * Real.log ((L₀Max * L₁Max) / (L₀₀ * L₁₀)) := by
  have hpos := fun k ↦
    htraj.pos_bounds_in_out (one_lt_two.trans hrho) hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max k
  have hsum_step : ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (3 + 4 * Real.log (rho + 1) / Real.log (rho - 1)) + 2 / Real.log (rho - 1) *
        ∑ i ∈ Finset.range N, (Real.log (L₀In (i + 1) * L₁In (i + 1)) -
          Real.log (L₀In i * L₁In i)) :=
    (Finset.sum_le_sum fun i _ ↦ per_step_check_bound_of_quad_exp_bnd htraj hQ hL₀_nn hL₁_nn
      hL₀ hL₁ hrho hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max hub i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨_, _, _, _, _, _, hL₀in, hL₁in, _⟩ := htraj.step_spec i
      rw [← hL₀in, ← hL₁in, Real.log_div (mul_pos (hpos (i + 1)).1 (hpos (i + 1)).2.2.1).ne'
        (mul_pos (hpos i).1 (hpos i).2.2.1).ne'])
  rw [Finset.sum_range_sub (fun i ↦ Real.log (L₀In i * L₁In i)) N, htraj.L₀In_zero,
    htraj.L₁In_zero,
    ← Real.log_div (mul_pos (hpos N).1 (hpos N).2.2.1).ne' (mul_pos hL₀₀ hL₁₀).ne'] at hsum_step
  have hlog_pos := Real.log_pos (by linarith : 1 < rho - 1)
  have hlog_cap := Real.log_le_log (div_pos (mul_pos (hpos N).1 (hpos N).2.2.1)
    (mul_pos hL₀₀ hL₁₀)) (div_le_div_of_nonneg_right
      (mul_le_mul (hpos N).2.1 (hpos N).2.2.2.1 (hpos N).2.2.1.le (hL₀₀.trans_le hL₀₀Max).le)
      (mul_pos hL₀₀ hL₁₀).le)
  linarith [mul_le_mul_of_nonneg_left hlog_cap
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_pos.le)]

namespace IsAdaptL0L1FWTraj

/-- **Repaired inner-check complexity bound over `N` outer iterations**:
under `2 < rho`, `0 < L₀₀ ≤ L₀Max`, `0 < L₁₀ ≤ L₁Max`, `L₀ ≤ L₀Max`, `L₁ ≤ L₁Max`, and
`IsLocalL0L1Smooth L₀ L₁ f` on convex `Q`,
`∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤ N * (3 + 4 * log (rho + 1) / log (rho - 1)) +
  2 / log (rho - 1) * log ((L₀Max * L₁Max) / (L₀₀ * L₁₀))`. -/
theorem sum_checks_le
    (htraj :
      IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (3 + 4 * Real.log (rho + 1) / Real.log (rho - 1)) +
        2 / Real.log (rho - 1) * Real.log ((L₀Max * L₁Max) / (L₀₀ * L₁₀)) :=
  sum_checks_le_of_quad_exp_bnd htraj hQ hf.nonneg_left hf.nonneg_right hL₀ hL₁ hrho
    hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max (hf.apply_le_add_inner_add_exp_mul_norm_sq) N

/-- **Repaired inner-check complexity bound over `0..N`** (`Finset.range (N + 1)`). -/
theorem sum_checks_le_succ
    (htraj :
      IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₀₀Max : L₀₀ ≤ L₀Max)
    (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (nChecks i : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * (3 + 4 * Real.log (rho + 1) / Real.log (rho - 1)) +
        2 / Real.log (rho - 1) * Real.log ((L₀Max * L₁Max) / (L₀₀ * L₁₀)) :=
  htraj.sum_checks_le hQ hf hL₀ hL₁ hrho hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max (N + 1)

/-- **Repaired inner-check complexity bound under `IsL0L1Smooth`**. -/
theorem sum_checks_le_of_isL0L1Smooth
    (htraj :
      IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsL0L1Smooth L₀ L₁ f) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hL₀ : L₀ ≤ L₀Max) (hL₁ : L₁ ≤ L₁Max) (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀)
    (hL₀₀Max : L₀₀ ≤ L₀Max) (hL₁₀ : 0 < L₁₀) (hL₁₀Max : L₁₀ ≤ L₁Max) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (3 + 4 * Real.log (rho + 1) / Real.log (rho - 1)) +
        2 / Real.log (rho - 1) * Real.log ((L₀Max * L₁Max) / (L₀₀ * L₁₀)) :=
  sum_checks_le_of_quad_exp_bnd htraj hQ hL₀_nn hL₁_nn hL₀ hL₁ hrho hL₀₀ hL₀₀Max hL₁₀ hL₁₀Max
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn) N

end IsAdaptL0L1FWTraj

end CheckHelpers

private lemma quad_closedBall_facts (n : ℕ) [NeZero n] {a L₁ : ℝ} (ha : 0 < a) (hL₁ : 0 ≤ L₁) :
    let E := EuclideanSpace ℝ (Fin n)
    let f : E → ℝ := fun x ↦ (a / 2) * ‖x‖ ^ 2
    let e₀ : E := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    ‖e₀‖ = 1 ∧ (∀ z : E, HasGradientAt f (a • z) z) ∧ ConvexOn ℝ univ f ∧
      IsLocalL0L1Smooth a L₁ f ∧ IsL0L1Smooth a L₁ f := by
  intro E f e₀
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, PiLp.single_apply]
  have hgrad : ∀ z : E, HasGradientAt f (a • z) z := fun z ↦ by
    simpa [f, add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add (E := E) a 0 z
  have hf_conv : ConvexOn ℝ univ f :=
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity)
  have hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ a * ‖u - v‖ := fun u v ↦ by
    rw [(hgrad u).gradient, (hgrad v).gradient, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  exact ⟨he₀, hgrad, hf_conv,
    IsLocalL0L1Smooth.of_lipschitz_grad ha.le hL₁ (fun z ↦ (hgrad z).differentiableAt) hlip,
    isL0L1Smooth_of_lipschitz_grad hf_conv (fun z ↦ (hgrad z).differentiableAt) hlip hL₁⟩

/-- **Counterexample to the claimed check-count bound.** On `EuclideanSpace ℝ (Fin 1)`, for
`Q = Metric.closedBall 0 1`, `f x = 5000 * ‖x‖ ^ 2`, `x₀ = (10⁻¹ ^ 4 : ℝ) • e₀`, `rho = 10`,
`L₀₀ = 1`, `L₁₀ = 1`, `L₀Max = 10 ^ 8`, `L₁Max = 10 ^ 8`, `L₀ = 10 ^ 4`, and `L₁ = 1`, `f` is
convex and locally `(L₀, L₁)`-smooth, an adaptive trajectory exists, and `nChecks 0` strictly
exceeds both the literal `N = 0` bound and the `1`-iteration form of the claimed check-count
bound. -/
theorem exists_adapt_checks_gt_claimed_bound :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ L₁ rho L₀Max L₁Max L₀₀ L₁₀ : ℝ)
      (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      Convex ℝ Q ∧ IsCompact Q ∧ 0 < L₀ ∧ 0 < L₁ ∧ 2 < rho ∧
        0 < L₀₀ ∧ L₀₀ ≤ L₀Max ∧ 0 < L₁₀ ∧ L₁₀ ≤ L₁Max ∧ L₀ ≤ L₀Max ∧ L₁ ≤ L₁Max ∧
        ConvexOn ℝ univ f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        IsAdaptL0L1FWTraj Q f rho L₀Max L₁Max L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        1 * (1 + Real.log (rho + 1) / Real.log (rho - 1)) +
          1 / Real.log (rho - 1) *
            Real.log ((min (rho * L₀) L₀Max + min (rho * L₁) L₁Max) / (L₀₀ + L₁₀)) <
          (nChecks 0 : ℝ) ∧
        0 * (1 + Real.log (rho + 1) / Real.log (rho - 1)) +
          1 / Real.log (rho - 1) *
            Real.log ((min (rho * L₀) L₀Max + min (rho * L₁) L₁Max) / (L₀₀ + L₁₀)) <
          (nChecks 0 : ℝ) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Q : Set E1 := Metric.closedBall 0 1
  let f : E1 → ℝ := fun x ↦ ((10 ^ 4 : ℝ) / 2) * ‖x‖ ^ 2
  let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : E1 := ((10⁻¹ : ℝ) ^ 4) • e₀
  obtain ⟨he₀', hgrad, hf_conv, hf_loc, hf_sm⟩ :=
    quad_closedBall_facts 1 (a := 10 ^ 4) (L₁ := 1) (by norm_num) zero_le_one
  have he₀ : ‖e₀‖ = 1 := he₀'
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx_eq, htraj⟩ :=
    exists_isAdaptL0L1FWTraj_of_isCompact (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (by rw [Metric.mem_closedBall, dist_zero_right, show ‖x₀‖ = 10⁻¹ ^ 4 by
            simp [x₀, he₀, norm_smul]]; norm_num)
      hf_loc (by norm_num : (10 ^ 4 : ℝ) ≤ 10 ^ 8) (by norm_num : (1 : ℝ) ≤ 10 ^ 8)
      (by norm_num : (2 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1) (by norm_num)
  have hgrad0 : gradient f (x 0) = e₀ := by
    rw [hx_eq, (hgrad x₀).gradient]
    simp [x₀, smul_smul]
  have hgnorm0 : ‖gradient f (x 0)‖ = 1 := by rw [hgrad0, he₀]
  obtain ⟨t, hnt, hpass, hfail, _⟩ := htraj.step_spec 0
  have hlmo0 := htraj.isLMO 0
  have hneg_pos : 0 < -⟪gradient f (x 0), s 0 - x 0⟫_ℝ := by
    have hle := hlmo0 (-e₀) (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀])
    rw [hgrad0, inner_neg_right, real_inner_self_eq_norm_sq, he₀] at hle
    rw [inner_sub_right, hgrad0, show ⟪e₀, x 0⟫_ℝ = 10⁻¹ ^ 4 by
      rw [hx_eq]; simp [x₀, inner_smul_right, he₀]]
    linarith
  have hd_ne : s 0 - x 0 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by
    rwa [sub_eq_zero.1 h0, sub_self, inner_zero_right, neg_zero] at hneg_pos)
  set trace := adaptInnerTrace 1 10 (10 ^ 8) (10 ^ 8) (2 / 21) (2 / 21) false
  rw [show adaptInnerTrace ‖gradient f (x 0)‖ 10 (10 ^ 8) (10 ^ 8)
      (adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ 10)
      (adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ 10) (togIn 0) = trace by
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgnorm0, htraj.togIn_zero, adaptDivL₀_def,
      adaptDivL₁_def]
    norm_num [trace]] at hpass hfail
  have htr_inv := adaptInnerTrace_inv (gnorm := 1) (rho := 10) (L₀Max := 10 ^ 8)
    (L₁Max := 10 ^ 8) (L₀d := 2 / 21) (L₁d := 2 / 21) false zero_le_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfail_of_le : ∀ j : ℕ, (trace j).1 + (trace j).2.1 ≤ 40000 / 21 →
      ¬ adaptCheckPasses f (x 0) (s 0) (trace j).1 (trace j).2.1 := fun j hsum hok ↦ by
    rw [adaptCheckPasses_iff] at hok
    dsimp only at hok
    rw [hgnorm0, mul_one] at hok
    set α := adaptStepSize f (trace j).1 (trace j).2.1 (x 0) (s 0)
    have hd_pos := sq_pos_of_pos (norm_pos_iff.2 hd_ne)
    have hα_pos : 0 < α := by
      rw [show α = adaptStepSize f (trace j).1 (trace j).2.1 (x 0) (s 0) from rfl,
        adaptStepSize_def, hgnorm0, mul_one]
      exact lt_min one_pos (div_pos hneg_pos
        (mul_pos (mul_pos (add_pos (htr_inv j).1 (htr_inv j).2.2.1) hd_pos) (Real.exp_pos 1)))
    have hexact : f (x 0 + α • (s 0 - x 0)) - f (x 0) - α * ⟪gradient f (x 0), s 0 - x 0⟫_ℝ =
        5000 * α ^ 2 * ‖s 0 - x 0‖ ^ 2 := by
      simp only [f]
      rw [(hgrad (x 0)).gradient, inner_smul_left, RCLike.conj_to_real,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα_pos.le, inner_smul_right]
      ring
    have hcoeff : 5000 ≤ ((trace j).1 + (trace j).2.1) * Real.exp 1 / 2 :=
      le_of_mul_le_mul_right (by linarith) (mul_pos (sq_pos_of_pos hα_pos) hd_pos)
    linarith [mul_le_mul hsum (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.72)
      (Real.exp_pos 1).le (by norm_num)]
  have hstep_bnds : ∀ m : ℕ, (trace (2 * m)).1 ≤ 10 ^ m * (2 / 21) ∧
      (trace (2 * m)).2.1 ≤ 10 ^ m * (2 / 21) ∧ (trace (2 * m)).2.2 = false := fun m ↦ by
    induction m with
    | zero => simp [trace]
    | succ k ih =>
      rcases htr0 : trace (2 * k) with ⟨a0, b0, c0⟩
      simp only [htr0] at ih
      rcases ih with ⟨hk1, hk2, rfl⟩
      have h0 := htr_inv (2 * k)
      change 0 < (trace (2 * k)).1 ∧ _ ∧ 0 < (trace (2 * k)).2.1 ∧ _ at h0
      rw [htr0] at h0
      have h1_eq : trace (2 * k + 1) =
          (min (a0 * (10 - a0 / (a0 + b0 * 1))) (10 ^ 8), b0, true) := by
        rw [show trace (2 * k + 1) = adaptInnerStep 1 10 (10 ^ 8) (10 ^ 8) (trace (2 * k)) from
          adaptInnerTrace_succ _ _ _ _ _ _ _ _, htr0, adaptInnerStep_false]
      have h1_pos := htr_inv (2 * k + 1)
      change 0 < (trace (2 * k + 1)).1 ∧ _ at h1_pos
      rw [h1_eq] at h1_pos
      have hp0 : 0 ≤ a0 / (a0 + b0 * 1) := div_nonneg h0.1.le (by linarith [h0.1, h0.2.2.1])
      have hp1 : 0 ≤ b0 * 1 / (min (a0 * (10 - a0 / (a0 + b0 * 1))) (10 ^ 8) + b0 * 1) :=
        div_nonneg (by linarith [h0.2.2.1]) (by linarith [h1_pos.1, h0.2.2.1])
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, show trace ((2 * k + 1) + 1) =
        adaptInnerStep 1 10 (10 ^ 8) (10 ^ 8) (trace (2 * k + 1)) from
          adaptInnerTrace_succ _ _ _ _ _ _ _ _, h1_eq,
        adaptInnerStep_true, pow_succ (10 : ℝ) k]
      exact ⟨(min_le_left _ _).trans (by nlinarith [h0.1]),
        (min_le_left _ _).trans (by nlinarith [h0.2.2.1]), rfl⟩
  have ht_ge9 : 9 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h4 := hstep_bnds 4
    change (trace 8).1 ≤ _ ∧ (trace 8).2.1 ≤ _ ∧ _ at h4
    have hmon := adaptInnerTrace_mono (gnorm := 1) (rho := 10) (L₀Max := 10 ^ 8) (L₁Max := 10 ^ 8)
      (L₀d := 2 / 21) (L₁d := 2 / 21) false zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by omega : t ≤ 8)
    change (trace t).1 ≤ (trace 8).1 ∧ (trace t).2.1 ≤ (trace 8).2.1 at hmon
    exact hfail_of_le t (by linarith [hmon.1, hmon.2, h4.1, h4.2.1]) hpass
  have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog_bnd : Real.log (10 + 1) / Real.log (10 - 1) + 1 / Real.log (10 - 1) *
      Real.log ((min (10 * 10 ^ 4) (10 ^ 8) + min (10 * 1) (10 ^ 8)) / (1 + 1)) < 7 := by
    rw [show (min ((10 : ℝ) * 10 ^ 4) (10 ^ 8) + min (10 * 1) (10 ^ 8)) / (1 + 1) = 50005 by
      norm_num, show (10 : ℝ) + 1 = 11 by norm_num, show (10 : ℝ) - 1 = 9 by norm_num, one_div,
      inv_mul_eq_div, ← add_div, ← Real.log_mul (by norm_num) (by norm_num),
      div_lt_iff₀ hlog9_pos]
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < 11 * 50005)
      (by norm_num : (11 * 50005 : ℝ) < (9 : ℝ) ^ 7)
  have hn10 : (10 : ℝ) ≤ (nChecks 0 : ℝ) := by
    rw [hnt]
    exact_mod_cast (by omega : 10 ≤ t + 1)
  have hnn : 0 ≤ Real.log (10 + 1) / Real.log (10 - 1) := by
    rw [show (10 : ℝ) + 1 = 11 by norm_num, show (10 : ℝ) - 1 = 9 by norm_num]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hlog9_pos.le
  refine ⟨Q, f, 10 ^ 4, 1, 10, 10 ^ 8, 10 ^ 8, 1, 1, x, s, L₀In, L₁In, L₀Out, L₁Out,
    nChecks, togIn, convex_closedBall 0 1, isCompact_closedBall 0 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hf_conv, hf_loc, hf_sm, htraj, by linarith, by linarith⟩

end CheckCountBound

end Papers.arxiv_2510_16468

end
