module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Harmonic-Logarithmic Series Bounds, Burn-In Horizon, and $\rho_c$ Properties

Proves the elementary series estimates, burn-in horizon inequality, cumulative stepsize lower
bounds, and algebraic/asymptotic properties of $\rho_c$ used in Lee and Orabona
(`arXiv:2506.01052v3`):
* $\sum_{k=u+1}^{t-1} \frac{1}{\log(k+3)\log(k-u+3)\sqrt{k+1}\sqrt{k-u+1}} \le \frac{2}{\log 3}$
  (`arxiv.tex`, App. E).
* $\sum_{k=u+1}^{t-1} \frac{1}{\log(k+3)\sqrt{k+1}\sqrt{t}} \le \frac{2}{\log(u+4)}$
  (`arxiv.tex`, App. E).
* $\sum_{k=0}^{t-1} \frac{1}{\log^2(k+3)(k+1)} \le \frac{1}{(\log 3)^2} + \frac{2}{\log 3} -
  \frac{2}{\log(t+2)} < \frac{8}{3} < 3$ (`arxiv.tex`, App. E).
* Burn-in horizon comparison $(u_t + 1)^{3/2} \le (\log T)^2$ and $T \ge 5 \ge 2$ when
  $\alpha \in [1/2, 1)$ and $\log T \ge 2 / \log^3(1/\alpha)$
  (`arxiv.tex`, App. E).
* Lower bounds $\sum_{i=0}^{T-1} \eta_i \ge \frac{2(\sqrt{T+1} - 1)}{c\phi_\infty^2 \log^2(T+3)}$
  (and $\frac{2(\sqrt{T} - 1)}{c\phi_\infty^2 \log^2(T+3)}$) on the cumulative projection-free
  TD(0) stepsize (`arxiv.tex`, §4 and App. A).
* Positivity, quadratic fixed-point inequality, strict monotonicity,
  $\lim_{c \to \infty} \rho_c = 2$, pole divergence $\lim_{c \to c_0^+} \rho_c = +\infty$, and
  $\rho_c = \mathcal{O}((c - c_0)^{-1})$ for $c > c_0 = 15 + 18\sqrt{2}$ (`arxiv.tex`, §4 and
  App. G, App. G Prop).

## Main declarations

* `sum_inv_log_sq_sqrt_le`: App. E.
* `sum_inv_log_sqrt_le`: App. E.
* `sum_inv_log_sq_mul_le`: App. E.
* `four_lt_log_of_isValidHorizon`, `one_le_log_of_isValidHorizon`, `five_le_of_isValidHorizon`,
  `two_le_of_isValidHorizon`, `rpow_three_halves_delayHorizon_le_log_sq`: App. E.
* `sum_tdStepsize_ge_succ`, `sum_tdStepsize_ge`: cumulative stepsize lower bounds
  (§4 and App. A).
* `rhoQuadDenom_pos_of_gt`, `rhoConst_gt_two_and_fixedPoint`, `tendsto_rhoConst_atTop`,
  `strictAntiOn_rhoConst`, `tendsto_rhoConst_nhdsGT`, `rhoConst_isBigO_inv_sub`:
  properties of $\rho_c$ for $c > 15 + 18\sqrt{2}$ (§4 and App. G, App. G Prop).

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* App. E: `sum_inv_log_sq_sqrt_le`.
* App. E: `sum_inv_log_sqrt_le`.
* App. E: `sum_inv_log_sq_mul_le`.
* App. E: `four_lt_log_of_isValidHorizon`,
  `one_le_log_of_isValidHorizon`, `five_le_of_isValidHorizon`, `two_le_of_isValidHorizon`,
  `rpow_three_halves_delayHorizon_le_log_sq`.
* §4 and App. A: `sum_tdStepsize_ge_succ`, `sum_tdStepsize_ge`.
* §4 and App. G (`\label{thm:stability}`, App. G Prop):
  `rhoQuadDenom_pos_of_gt`, `rhoConst_gt_two_and_fixedPoint`, `tendsto_rhoConst_atTop`,
  `strictAntiOn_rhoConst`, `tendsto_rhoConst_nhdsGT`, `rhoConst_isBigO_inv_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Topology
open Filter Finset

/-! ### 1. Mean-Value and Algebraic Telescoping Bounds -/

private lemma inv_log_sq_step_le {a : ℝ} (ha : 0 ≤ a) :
    2 / ((a + 4) * Real.log (a + 4) ^ 2) ≤ 2 / Real.log (a + 3) - 2 / Real.log (a + 4) := by
  let f : ℝ → ℝ := fun x ↦ -2 * (Real.log (x + 3))⁻¹
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun x hx ↦ ?_)
    · exact Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ ne_of_gt (by linarith [hx.1])
    · exact (Real.log_pos (by linarith [hx.1])).ne'
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1),
      HasDerivAt f (2 / ((x + 3) * Real.log (x + 3) ^ 2)) x := by
    intro x hx
    have hx3 : x + 3 ≠ 0 := by linarith [hx.1]
    have hlogx : Real.log (x + 3) ≠ 0 := (Real.log_pos (by linarith [hx.1])).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + 3)) (x + 3)⁻¹ x := by
      have hc := (Real.hasDerivAt_log hx3).comp x ((hasDerivAt_id x).add_const (3 : ℝ))
      rw [mul_one] at hc
      exact hc
    have h2 : HasDerivAt f (-2 * (-(x + 3)⁻¹ / Real.log (x + 3) ^ 2)) x :=
      (h1.inv hlogx).const_mul (-2 : ℝ)
    convert h2 using 1
    field_simp [hx3, hlogx]
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : a < a + 1) hcont hderiv
  have hslope : f (a + 1) - f a = 2 / Real.log (a + 3) - 2 / Real.log (a + 4) := by
    dsimp [f]
    have : a + 1 + 3 = a + 4 := by ring
    rw [this]
    ring
  have hξ_le : 2 / ((a + 4) * Real.log (a + 4) ^ 2) ≤ 2 / ((ξ + 3) * Real.log (ξ + 3) ^ 2) := by
    have hξ3_pos : 0 < ξ + 3 := by linarith [hξ_mem.1]
    have hξ_le4 : ξ + 3 ≤ a + 4 := by linarith [hξ_mem.2]
    have hlogξ_pos : 0 < Real.log (ξ + 3) := Real.log_pos (by linarith [hξ_mem.1])
    have hlog_le : Real.log (ξ + 3) ≤ Real.log (a + 4) := Real.log_le_log hξ3_pos hξ_le4
    have hden_le : (ξ + 3) * Real.log (ξ + 3) ^ 2 ≤ (a + 4) * Real.log (a + 4) ^ 2 :=
      mul_le_mul hξ_le4 (sq_le_sq' (by linarith) hlog_le) (sq_nonneg _) (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hξ3_pos (sq_pos_of_pos hlogξ_pos)) hden_le
  have hslope_eq : (f (a + 1) - f a) / (a + 1 - a) = 2 / ((ξ + 3) * Real.log (ξ + 3) ^ 2) :=
    hξ_eq.symm
  have hsub1 : a + 1 - a = 1 := by ring
  rw [hsub1, div_one, hslope] at hslope_eq
  linarith

private lemma sqrt_step_le_inv {a : ℝ} (ha : 0 < a) :
    2 * Real.sqrt (a + 1) - 2 * Real.sqrt a ≤ 1 / Real.sqrt a := by
  have ha1 : 0 < a + 1 := by linarith
  have hs1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hle : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff_id : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
    calc (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)
        = Real.sqrt (a + 1) ^ 2 - Real.sqrt a ^ 2 := by ring
      _ = (a + 1) - a := by rw [Real.sq_sqrt ha1.le, Real.sq_sqrt ha.le]
      _ = 1 := by ring
  rw [le_div_iff₀ hs0]
  nlinarith

/-- Telescoping harmonic-logarithmic sum (`arxiv.tex`): for $0 \le u < t$,
$\sum_{k=u+1}^{t-1} \frac{1}{\log(k+3)\log(k-u+3)\sqrt{k+1}\sqrt{k-u+1}} \le \frac{2}{\log 3}$. -/
theorem sum_inv_log_sq_sqrt_le {u t : ℕ} (hut : u < t) :
    ∑ k ∈ Ico (u + 1) t,
      1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - u : ℕ) + 3) *
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k - u : ℕ) + 1)) ≤
      2 / Real.log 3 := by
  have hreindex :
      ∑ k ∈ Ico (u + 1) t,
        1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - u : ℕ) + 3) *
          Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k - u : ℕ) + 1)) =
      ∑ j ∈ range (t - u - 1),
        1 / (Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
          Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1)) := by
    refine sum_nbij' (fun k ↦ k - u - 1) (fun j ↦ u + j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
    · intro k hk; rw [mem_Ico] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [mem_Ico] at hk
      have h1 : k - u - 1 + 1 = k - u := by omega
      have h2 : u + (k - u - 1) + 1 = k := by omega
      rw [h1, h2]
  rw [hreindex]
  have hterm_le : ∀ j ∈ range (t - u - 1),
      1 / (Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
        Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1)) ≤
      2 / Real.log ((j : ℝ) + 3) - 2 / Real.log ((j : ℝ) + 4) := by
    intro j _
    have hj_ge : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
    have hlogj_pos : 0 < Real.log ((j + 1 : ℕ) + 3) := Real.log_pos (by linarith)
    have hle_nat : ((j + 1 : ℕ) : ℝ) ≤ ((u + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show j + 1 ≤ u + j + 1 by omega)
    have hlog_mono : Real.log ((j + 1 : ℕ) + 3) ≤ Real.log ((u + j + 1 : ℕ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsqrt_pos : 0 < Real.sqrt ((j + 1 : ℕ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_mono : Real.sqrt ((j + 1 : ℕ) + 1) ≤ Real.sqrt ((u + j + 1 : ℕ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden1 : (((j + 1 : ℕ) : ℝ) + 1) * Real.log ((j + 1 : ℕ) + 3) ^ 2 ≤
        Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
          Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1) := by
      have hsq_s : Real.sqrt ((j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1) =
          ((j + 1 : ℕ) : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
      calc (((j + 1 : ℕ) : ℝ) + 1) * Real.log ((j + 1 : ℕ) + 3) ^ 2
          = (Real.log ((j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3)) *
              (Real.sqrt ((j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1)) := by
            rw [hsq_s]; ring
        _ ≤ (Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3)) *
              (Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlog_mono hlogj_pos.le)
              (mul_le_mul_of_nonneg_right hsqrt_mono hsqrt_pos.le)
              (mul_nonneg hsqrt_pos.le hsqrt_pos.le)
              (mul_nonneg (le_trans hlogj_pos.le hlog_mono) hlogj_pos.le)
        _ = Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
              Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1) := by ring
    have h1 : 1 / (Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
          Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1)) ≤
        1 / ((((j + 1 : ℕ) : ℝ) + 1) * Real.log ((j + 1 : ℕ) + 3) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one
        (mul_pos (by linarith) (sq_pos_of_pos hlogj_pos)) hden1
    have h2 : 1 / ((((j + 1 : ℕ) : ℝ) + 1) * Real.log ((j + 1 : ℕ) + 3) ^ 2) ≤
        2 / (((j : ℝ) + 4) * Real.log ((j : ℝ) + 4) ^ 2) := by
      have hj_cast : (((j + 1 : ℕ) : ℝ) + 3) = (j : ℝ) + 4 := by push_cast; ring
      have hj_half : (j : ℝ) + 4 ≤ 2 * (((j + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
      rw [hj_cast]
      have hpos_lhs : 0 < (((j + 1 : ℕ) : ℝ) + 1) * Real.log ((j : ℝ) + 4) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
      have hpos_rhs : 0 < ((j : ℝ) + 4) * Real.log ((j : ℝ) + 4) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
      rw [div_le_div_iff₀ hpos_lhs hpos_rhs]
      nlinarith [sq_pos_of_pos (Real.log_pos (by linarith : (1 : ℝ) < (j : ℝ) + 4))]
    exact h1.trans (h2.trans (inv_log_sq_step_le (Nat.cast_nonneg j)))
  have htele_rw :
      ∑ j ∈ range (t - u - 1), (2 / Real.log ((j : ℝ) + 3) - 2 / Real.log ((j : ℝ) + 4)) =
        ∑ j ∈ range (t - u - 1),
          (2 / Real.log ((j : ℝ) + 3) - 2 / Real.log (((j + 1 : ℕ) : ℝ) + 3)) := by
    refine sum_congr rfl fun j _ ↦ ?_
    have : (((j + 1 : ℕ) : ℝ) + 3) = (j : ℝ) + 4 := by push_cast; ring
    rw [this]
  calc ∑ j ∈ range (t - u - 1),
          1 / (Real.log ((u + j + 1 : ℕ) + 3) * Real.log ((j + 1 : ℕ) + 3) *
            Real.sqrt ((u + j + 1 : ℕ) + 1) * Real.sqrt ((j + 1 : ℕ) + 1))
      ≤ ∑ j ∈ range (t - u - 1), (2 / Real.log ((j : ℝ) + 3) - 2 / Real.log ((j : ℝ) + 4)) :=
        sum_le_sum hterm_le
    _ = ∑ j ∈ range (t - u - 1),
          (2 / Real.log ((j : ℝ) + 3) - 2 / Real.log (((j + 1 : ℕ) : ℝ) + 3)) := htele_rw
    _ = 2 / Real.log ((0 : ℕ) + 3) - 2 / Real.log (((t - u - 1 : ℕ) : ℝ) + 3) :=
        sum_range_sub' (fun m : ℕ ↦ 2 / Real.log ((m : ℝ) + 3)) (t - u - 1)
    _ ≤ 2 / Real.log 3 := by
        have harg : (1 : ℝ) ≤ ((t - u - 1 : ℕ) : ℝ) + 3 := by
          linarith [Nat.cast_nonneg (α := ℝ) (t - u - 1)]
        have hpos : 0 ≤ 2 / Real.log (((t - u - 1 : ℕ) : ℝ) + 3) :=
          div_nonneg (by norm_num) (Real.log_nonneg harg)
        simp only [Nat.cast_zero, zero_add]
        linarith

/-- Square-root telescoping sum (`arxiv.tex`): for $0 \le u < t$,
$\sum_{k=u+1}^{t-1} \frac{1}{\log(k+3)\sqrt{k+1}\sqrt{t}} \le \frac{2}{\log(u + 4)}$. -/
theorem sum_inv_log_sqrt_le {u t : ℕ} (hut : u < t) :
    ∑ k ∈ Ico (u + 1) t,
      1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ≤
      2 / Real.log ((u : ℝ) + 4) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hlogu_pos : 0 < Real.log ((u : ℝ) + 4) := Real.log_pos (by linarith)
  have hterm_le : ∀ k ∈ Ico (u + 1) t,
      1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ≤
      (1 / (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ))) *
        (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlog_le : Real.log ((u : ℝ) + 4) ≤ Real.log ((k : ℝ) + 3) := by
      refine Real.log_le_log (by linarith) ?_
      have : (u + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have h1 : 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ≤
        (1 / (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ))) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
      have hden_le : (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ)) * Real.sqrt ((k : ℝ) + 1) ≤
          Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ) := by
        calc (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ)) * Real.sqrt ((k : ℝ) + 1)
            = (Real.log ((u : ℝ) + 4) * Real.sqrt ((k : ℝ) + 1)) * Real.sqrt (t : ℝ) := by ring
          _ ≤ (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1)) * Real.sqrt (t : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlog_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      rw [one_div_mul_one_div]
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos (mul_pos hlogu_pos (Real.sqrt_pos.mpr ht_pos)) (Real.sqrt_pos.mpr (by linarith)))
        hden_le
    have h2 : 1 / Real.sqrt ((k : ℝ) + 1) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have ha1 : 0 < (k : ℝ) + 1 := by linarith
      have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr ha1
      have hdiff_id : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        calc (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
            = Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
          _ = ((k : ℝ) + 1) - (k : ℝ) := by rw [Real.sq_sqrt ha1.le, Real.sq_sqrt hk_nn]
          _ = 1 := by ring
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      push_cast
      rw [div_le_iff₀ hs1]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2
      (one_div_nonneg.mpr (mul_nonneg hlogu_pos.le (Real.sqrt_nonneg _))))
  calc ∑ k ∈ Ico (u + 1) t,
          1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ))
      ≤ ∑ k ∈ Ico (u + 1) t,
          (1 / (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ))) *
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) := sum_le_sum hterm_le
    _ = (1 / (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ))) *
          (2 * Real.sqrt (t : ℝ) - 2 * Real.sqrt ((u + 1 : ℕ) : ℝ)) := by
        rw [← mul_sum, sum_Ico_sub (fun m : ℕ ↦ 2 * Real.sqrt (m : ℝ)) (by omega : u + 1 ≤ t)]
    _ ≤ (1 / (Real.log ((u : ℝ) + 4) * Real.sqrt (t : ℝ))) * (2 * Real.sqrt (t : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_
          (one_div_nonneg.mpr (mul_nonneg hlogu_pos.le (Real.sqrt_nonneg _)))
        linarith [Real.sqrt_nonneg ((u + 1 : ℕ) : ℝ)]
    _ = 2 / Real.log ((u : ℝ) + 4) := by
        have hs : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp [hs]

/-! ### 2. Numerical Bound on $\log 3$ and Squared-Log Harmonic Sum -/

/-- Rational lower bound $\frac{1098}{1000} < \log 3$. -/
private lemma rat_lt_log_three : (1098 / 1000 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 27182818286 / 10000000000 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hb := Real.exp_bound (x := 98 / 1000) (n := 4) (by norm_num) (by norm_num)
  have habs := (abs_sub_le_iff.mp hb).1
  have hsum : (∑ m ∈ range 4, (98 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(98 / 1000 : ℝ)| ^ 4 * ((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * 4) <
      1103 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsplit : (1098 / 1000 : ℝ) = 1 + 98 / 1000 := by norm_num
  rw [hsplit, Real.exp_add]
  have he2 : Real.exp (98 / 1000) < 1103 / 1000 := by linarith
  have he2_nn : 0 ≤ Real.exp (98 / 1000) := (Real.exp_pos _).le
  nlinarith

/-- Squared-log harmonic sum bound (`arxiv.tex`): for every $t \ge 1$,
$\sum_{k=0}^{t-1} \frac{1}{\log^2(k+3)(k+1)} \le \frac{1}{(\log 3)^2} + \frac{2}{\log 3} -
\frac{2}{\log(t+2)} \le \frac{1}{(\log 3)^2} + \frac{2}{\log 3} < \frac{8}{3} < 3$. -/
theorem sum_inv_log_sq_mul_le {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) ≤
      1 / Real.log 3 ^ 2 + 2 / Real.log 3 - 2 / Real.log ((t : ℝ) + 2) ∧
    1 / Real.log 3 ^ 2 + 2 / Real.log 3 - 2 / Real.log ((t : ℝ) + 2) ≤
      1 / Real.log 3 ^ 2 + 2 / Real.log 3 ∧
    1 / Real.log 3 ^ 2 + 2 / Real.log 3 < 8 / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [sum_range_succ']
  have h0 : 1 / (Real.log ((0 : ℕ) + 3) ^ 2 * ((0 : ℕ) + 1)) = 1 / Real.log 3 ^ 2 := by
    simp
  have htail :
      ∑ k ∈ range m, 1 / (Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤
        2 / Real.log 3 - 2 / Real.log (((m + 1 : ℕ) : ℝ) + 2) := by
    have hterm : ∀ k ∈ range m,
        1 / (Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤
          2 / Real.log ((k : ℝ) + 3) - 2 / Real.log ((k : ℝ) + 4) := by
      intro k _
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 1 / (Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤
          2 / (((k : ℝ) + 4) * Real.log ((k : ℝ) + 4) ^ 2) := by
        have hc1 : (((k + 1 : ℕ) : ℝ) + 3) = (k : ℝ) + 4 := by push_cast; ring
        have hc2 : (k : ℝ) + 4 ≤ 2 * (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
        rw [hc1]
        have hlog_pos : 0 < Real.log ((k : ℝ) + 4) := Real.log_pos (by linarith)
        rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hlog_pos) (by push_cast; linarith))
          (mul_pos (by linarith) (sq_pos_of_pos hlog_pos))]
        nlinarith [sq_pos_of_pos hlog_pos]
      exact h1.trans (inv_log_sq_step_le hk_nn)
    have htele_rw :
        ∑ k ∈ range m, (2 / Real.log ((k : ℝ) + 3) - 2 / Real.log ((k : ℝ) + 4)) =
          ∑ k ∈ range m, (2 / Real.log ((k : ℝ) + 3) - 2 / Real.log (((k + 1 : ℕ) : ℝ) + 3)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have : (((k + 1 : ℕ) : ℝ) + 3) = (k : ℝ) + 4 := by push_cast; ring
      rw [this]
    have hend : 2 / Real.log ((m : ℝ) + 3) = 2 / Real.log (((m + 1 : ℕ) : ℝ) + 2) := by
      have : (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 := by push_cast; ring
      rw [this]
    calc ∑ k ∈ range m, 1 / (Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ ∑ k ∈ range m, (2 / Real.log ((k : ℝ) + 3) - 2 / Real.log ((k : ℝ) + 4)) :=
          sum_le_sum hterm
      _ = ∑ k ∈ range m,
            (2 / Real.log ((k : ℝ) + 3) - 2 / Real.log (((k + 1 : ℕ) : ℝ) + 3)) := htele_rw
      _ = 2 / Real.log ((0 : ℕ) + 3) - 2 / Real.log ((m : ℝ) + 3) :=
          sum_range_sub' (fun n : ℕ ↦ 2 / Real.log ((n : ℝ) + 3)) m
      _ = 2 / Real.log 3 - 2 / Real.log (((m + 1 : ℕ) : ℝ) + 2) := by
          simp only [Nat.cast_zero, zero_add, hend]
  have hlog3 := rat_lt_log_three
  have h1 : 1 / Real.log 3 ^ 2 ≤ 1 / (1098 / 1000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (sq_le_sq' (by linarith) hlog3.le)
  have h2 : 2 / Real.log 3 ≤ 2 / (1098 / 1000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog3.le
  have hm_arg : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 2 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnonneg_tail : 0 ≤ 2 / Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
    div_nonneg (by norm_num) (Real.log_nonneg hm_arg)
  have hnum_lt : (1 / (1098 / 1000 : ℝ) ^ 2 + 2 / (1098 / 1000 : ℝ)) < 8 / 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-! ### 3. Burn-In Horizon Bounds -/

/-- For $\alpha \in [1/2, 1)$ and a valid horizon $T$ with $\log T \ge 2 / \log^3(1/\alpha)$,
we have $4 < \log T$ (`arxiv.tex`). -/
theorem four_lt_log_of_isValidHorizon {T : ℕ} {α : ℝ}
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hT : IsValidHorizon T α) :
    4 < Real.log (T : ℝ) := by
  have hα_pos : 0 < α := by linarith
  have hinv_gt : 1 < 1 / α := one_lt_one_div hα_pos hα1
  have hinv_le : 1 / α ≤ 2 := by rw [div_le_iff₀ hα_pos]; linarith
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
  have hL_le : Real.log (1 / α) ≤ Real.log 2 := Real.log_le_log (by linarith) hinv_le
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hL_lt : Real.log (1 / α) < 3 / 4 := hL_le.trans_lt hlog2_lt
  have hL3_pos : 0 < Real.log (1 / α) ^ 3 := pow_pos hL_pos 3
  have hL3_lt : Real.log (1 / α) ^ 3 < (3 / 4 : ℝ) ^ 3 := by gcongr
  have hinv_lt : 2 / (3 / 4 : ℝ) ^ 3 < 2 / Real.log (1 / α) ^ 3 := by
    have h1 := one_div_lt_one_div_of_lt hL3_pos hL3_lt
    have h2a : (2 : ℝ) / (3 / 4 : ℝ) ^ 3 = 2 * (1 / (3 / 4 : ℝ) ^ 3) := by ring
    have h2b : (2 : ℝ) / Real.log (1 / α) ^ 3 = 2 * (1 / Real.log (1 / α) ^ 3) := by ring
    linarith
  have hlogT : 2 / Real.log (1 / α) ^ 3 ≤ Real.log (T : ℝ) :=
    (isValidHorizon_def T α ▸ hT).2
  linarith

/-- For $\alpha \in [1/2, 1)$ and a valid horizon $T$, we have $1 \le \log T$
(`arxiv.tex`). -/
theorem one_le_log_of_isValidHorizon {T : ℕ} {α : ℝ}
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hT : IsValidHorizon T α) :
    1 ≤ Real.log (T : ℝ) := by
  linarith [four_lt_log_of_isValidHorizon hα0 hα1 hT]

/-- Any valid horizon $T$ with $\alpha \in [1/2, 1)$ satisfies $5 \le T$
(`arxiv.tex`). -/
theorem five_le_of_isValidHorizon {T : ℕ} {α : ℝ}
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hT : IsValidHorizon T α) :
    5 ≤ T := by
  have hT1 : 1 ≤ T := (isValidHorizon_def T α ▸ hT).1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlog4 : Real.log 4 < 4 := by
    have h4 : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlt : Real.log 4 < Real.log (T : ℝ) :=
    hlog4.trans (four_lt_log_of_isValidHorizon hα0 hα1 hT)
  have h4T : (4 : ℝ) < (T : ℝ) := (Real.log_lt_log_iff (by norm_num) hT_pos).mp hlt
  have h4_nat : 4 < T := by exact_mod_cast h4T
  omega

/-- Any valid horizon $T$ with $\alpha \in [1/2, 1)$ satisfies $2 \le T$
(`arxiv.tex`). -/
theorem two_le_of_isValidHorizon {T : ℕ} {α : ℝ}
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hT : IsValidHorizon T α) :
    2 ≤ T :=
  (by omega : 5 ≤ T → 2 ≤ T) (five_le_of_isValidHorizon hα0 hα1 hT)

/-- Burn-in horizon comparison (`arxiv.tex`): for $\alpha \in [1/2, 1)$,
a valid horizon $T$, and $1 \le t \le T$, setting
$u_t = \lceil \max(0, \log(2\sqrt{t}) / \log(1/\alpha)) \rceil$ gives
$(u_t + 1)^{3/2} \le (\log T)^2$. -/
theorem rpow_three_halves_delayHorizon_le_log_sq {T t : ℕ} {α : ℝ}
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hT : IsValidHorizon T α)
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ((Nat.ceil (max 0 (Real.log (2 * Real.sqrt (t : ℝ)) / Real.log (1 / α))) : ℝ) + 1) ^
        (3 / 2 : ℝ) ≤
      Real.log (T : ℝ) ^ 2 := by
  have hα_pos : 0 < α := by linarith
  have hinv_gt : 1 < 1 / α := one_lt_one_div hα_pos hα1
  have hinv_le : 1 / α ≤ 2 := by rw [div_le_iff₀ hα_pos]; linarith
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
  have hL_le_log2 : Real.log (1 / α) ≤ Real.log 2 := Real.log_le_log (by linarith) hinv_le
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hL_lt : Real.log (1 / α) < 3 / 4 := hL_le_log2.trans_lt hlog2_lt
  have hT1 : 1 ≤ T := (isValidHorizon_def T α ▸ hT).1
  have hX_ge : 2 / Real.log (1 / α) ^ 3 ≤ Real.log (T : ℝ) :=
    (isValidHorizon_def T α ▸ hT).2
  have hX_pos : 0 < Real.log (T : ℝ) := by
    linarith [four_lt_log_of_isValidHorizon hα0 hα1 hT]
  let L : ℝ := Real.log (1 / α)
  let X : ℝ := Real.log (T : ℝ)
  let ut : ℕ := Nat.ceil (max 0 (Real.log (2 * Real.sqrt (t : ℝ)) / L))
  have hceil_lt : (ut : ℝ) < max 0 (Real.log (2 * Real.sqrt (t : ℝ)) / L) + 1 :=
    Nat.ceil_lt_add_one (le_max_left _ _)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht_ge1
  have hlog_num_nn : 0 ≤ Real.log (2 * Real.sqrt (t : ℝ)) := Real.log_nonneg (by linarith)
  have hratio_nn : 0 ≤ Real.log (2 * Real.sqrt (t : ℝ)) / L :=
    div_nonneg hlog_num_nn hL_pos.le
  rw [max_eq_right hratio_nn] at hceil_lt
  have htT_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hlog_mono : Real.log (2 * Real.sqrt (t : ℝ)) ≤ Real.log (2 * Real.sqrt (T : ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hlog_sqrtT : Real.log (Real.sqrt (T : ℝ)) = (1 / 2 : ℝ) * Real.log (T : ℝ) := by
    have hsq : Real.log (Real.sqrt (T : ℝ) ^ 2) = Real.log (T : ℝ) := by
      rw [Real.sq_sqrt hT_pos.le]
    rw [Real.log_pow] at hsq
    norm_num at hsq
    linarith
  have hlog_2sqrtT :
      Real.log (2 * Real.sqrt (T : ℝ)) = Real.log 2 + (1 / 2 : ℝ) * Real.log (T : ℝ) := by
    rw [Real.log_mul (by norm_num) hsqrtT_pos.ne', hlog_sqrtT]
  have hu_le_div : (ut : ℝ) + 1 ≤ (1 / 2 * X + Real.log 2) / L + 2 := by
    have hdiv : Real.log (2 * Real.sqrt (t : ℝ)) / L ≤ (1 / 2 * X + Real.log 2) / L :=
      div_le_div_of_nonneg_right (by linarith [hlog_mono, hlog_2sqrtT]) hL_pos.le
    linarith
  have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  have hL3_lt : L ^ 3 < (3 / 4 : ℝ) ^ 3 := by gcongr
  have hinvL3 : 64 / 27 < 1 / L ^ 3 := by
    have h1 : 1 / (3 / 4 : ℝ) ^ 3 < 1 / L ^ 3 := one_div_lt_one_div_of_lt hL3_pos hL3_lt
    linarith
  have h2L : 2 * (1 / L ^ 3) ≤ X := by
    have h2 : (2 : ℝ) / L ^ 3 = 2 * (1 / L ^ 3) := by ring
    dsimp [L, X] at h2 ⊢
    linarith
  have hhalfX : 9 / 4 < (1 / 2 : ℝ) * X := by linarith
  have hnum_le : 1 / 2 * X + Real.log 2 + 2 * L ≤ X := by linarith
  have hdiv_X : (1 / 2 * X + Real.log 2) / L + 2 ≤ X / L := by
    rw [← mul_le_mul_iff_left₀ hL_pos]
    calc ((1 / 2 * X + Real.log 2) / L + 2) * L
        = (1 / 2 * X + Real.log 2) / L * L + 2 * L := add_mul ..
      _ = 1 / 2 * X + Real.log 2 + 2 * L := by rw [div_mul_cancel₀ _ hL_pos.ne']
      _ ≤ X := hnum_le
      _ = (X / L) * L := (div_mul_cancel₀ _ hL_pos.ne').symm
  have hu_nn : (0 : ℝ) ≤ (ut : ℝ) + 1 := by positivity
  have hu_le_XL : (ut : ℝ) + 1 ≤ X / L := hu_le_div.trans hdiv_X
  have hcube : ((ut : ℝ) + 1) ^ 3 ≤ (X / L) ^ 3 := pow_le_pow_left₀ hu_nn hu_le_XL 3
  have hXL3 : (X / L) ^ 3 ≤ X ^ 4 := by
    have hid : (X / L) ^ 3 = X ^ 3 * (1 / L ^ 3) := by ring
    have hinv_pos : 0 ≤ 1 / L ^ 3 := one_div_nonneg.mpr hL3_pos.le
    have hinv_le_X : 1 / L ^ 3 ≤ X := by linarith
    rw [hid]
    calc X ^ 3 * (1 / L ^ 3)
        ≤ X ^ 3 * X := mul_le_mul_of_nonneg_left hinv_le_X (pow_nonneg hX_pos.le 3)
      _ = X ^ 4 := by ring
  have hcube_le : ((ut : ℝ) + 1) ^ 3 ≤ X ^ 4 := hcube.trans hXL3
  have hhalf : (((ut : ℝ) + 1) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) ≤ (X ^ (4 : ℕ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (pow_nonneg hu_nn 3) hcube_le (by norm_num)
  have hlhs : ((ut : ℝ) + 1) ^ (3 / 2 : ℝ) = (((ut : ℝ) + 1) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nn]
    norm_num
  have hrhs : (X ^ (4 : ℕ)) ^ (1 / 2 : ℝ) = X ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    norm_num
    rfl
  exact hlhs.trans_le (hhalf.trans_eq hrhs)

/-! ### 4. Cumulative Stepsize Lower Bounds -/

private lemma sum_inv_sqrt_range_ge (T : ℕ) :
    2 * (Real.sqrt ((T : ℝ) + 1) - 1) ≤ ∑ i ∈ range T, 1 / Real.sqrt ((i : ℝ) + 1) := by
  have hterm : ∀ i ∈ range T,
      2 * Real.sqrt (((i + 1 : ℕ) + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((i + 1 : ℕ) : ℝ) ≤
        1 / Real.sqrt ((i : ℝ) + 1) := by
    intro i _
    have hstep :=
      sqrt_step_le_inv (a := ((i + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos i))
    have hcast1 : (((i + 1 : ℕ) + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast1, ← hcast2]
    exact hstep
  have htele : ∑ i ∈ range T,
      (2 * Real.sqrt (((i + 1 : ℕ) + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((i + 1 : ℕ) : ℝ)) =
      2 * Real.sqrt ((T + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((1 : ℕ) : ℝ) :=
    sum_range_sub (fun m : ℕ ↦ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) T
  calc 2 * (Real.sqrt ((T : ℝ) + 1) - 1)
      = 2 * Real.sqrt ((T + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((1 : ℕ) : ℝ) := by
        push_cast; simp only [Real.sqrt_one]; ring
    _ = ∑ i ∈ range T,
          (2 * Real.sqrt (((i + 1 : ℕ) + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((i + 1 : ℕ) : ℝ)) :=
        htele.symm
    _ ≤ ∑ i ∈ range T, 1 / Real.sqrt ((i : ℝ) + 1) := sum_le_sum hterm

/-- Lower bound on the cumulative projection-free TD(0) stepsize (`arxiv.tex`):
$\sum_{i=0}^{T-1} \eta_i \ge \frac{2(\sqrt{T + 1} - 1)}{c \phi_\infty^2 \log T \log(T + 2)}$
and $\sum_{i=0}^{T-1} \eta_i \ge \frac{2(\sqrt{T + 1} - 1)}{c \phi_\infty^2 \log^2(T + 3)}$
for $T \ge 2$, $c > 0$, $\phi_\infty > 0$. -/
theorem sum_tdStepsize_ge_succ {c ϕInf : ℝ} (hc : 0 < c) (hϕ : 0 < ϕInf)
    {T : ℕ} (hT : 2 ≤ T) :
    2 * (Real.sqrt ((T : ℝ) + 1) - 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) ≤
      ∑ i ∈ range T, tdStepsize c ϕInf T i ∧
    2 * (Real.sqrt ((T : ℝ) + 1) - 1) / (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2) ≤
      ∑ i ∈ range T, tdStepsize c ϕInf T i := by
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hlogT2_pos : 0 < Real.log ((T : ℝ) + 2) := Real.log_pos (by linarith)
  have hlogT3_pos : 0 < Real.log ((T : ℝ) + 3) := Real.log_pos (by linarith)
  have hpref_pos : 0 < c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2) :=
    mul_pos (mul_pos (mul_pos hc (sq_pos_of_pos hϕ)) hlogT_pos) hlogT2_pos
  have hterm : ∀ i ∈ range T,
      (1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2))) *
        (1 / Real.sqrt ((i : ℝ) + 1)) ≤
      tdStepsize c ϕInf T i := by
    intro i hi
    rw [mem_range] at hi
    rw [tdStepsize_apply, one_div_mul_one_div]
    have hi_le : (i : ℝ) + 3 ≤ (T : ℝ) + 2 := by
      have : (i + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hi
      linarith
    have hlog_le : Real.log ((i : ℝ) + 3) ≤ Real.log ((T : ℝ) + 2) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) i]) hi_le
    refine div_le_div_of_nonneg_left zero_le_one
      (mul_pos (mul_pos (mul_pos (mul_pos hc (sq_pos_of_pos hϕ)) hlogT_pos)
        (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])))
        (Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]))) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le
        (mul_nonneg (mul_nonneg hc.le (sq_nonneg ϕInf)) hlogT_pos.le))
      (Real.sqrt_nonneg _)
  have hsum_ge :
      2 * (Real.sqrt ((T : ℝ) + 1) - 1) /
          (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) ≤
        ∑ i ∈ range T, tdStepsize c ϕInf T i := by
    calc 2 * (Real.sqrt ((T : ℝ) + 1) - 1) /
          (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2))
        = (1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2))) *
            (2 * (Real.sqrt ((T : ℝ) + 1) - 1)) := by ring
      _ ≤ (1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2))) *
            ∑ i ∈ range T, 1 / Real.sqrt ((i : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_range_ge T) (one_div_nonneg.mpr hpref_pos.le)
      _ = ∑ i ∈ range T,
            (1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2))) *
              (1 / Real.sqrt ((i : ℝ) + 1)) := mul_sum ..
      _ ≤ ∑ i ∈ range T, tdStepsize c ϕInf T i := sum_le_sum hterm
  have hnum_nn : 0 ≤ 2 * (Real.sqrt ((T : ℝ) + 1) - 1) := by
    have : (1 : ℝ) ≤ Real.sqrt ((T : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((T : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hden_le : c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2) ≤
      c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2 := by
    have h1 : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((T : ℝ) + 2) ≤ Real.log ((T : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    calc c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)
        = (c * ϕInf ^ 2) * (Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) := by ring
      _ ≤ (c * ϕInf ^ 2) * (Real.log ((T : ℝ) + 3) * Real.log ((T : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 hlogT2_pos.le hlogT3_pos.le)
            (mul_nonneg hc.le (sq_nonneg ϕInf))
      _ = c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2 := by ring
  exact ⟨hsum_ge, (div_le_div_of_nonneg_left hnum_nn hpref_pos hden_le).trans hsum_ge⟩

/-- Lower bound on the cumulative projection-free TD(0) stepsize (`arxiv.tex`):
$\sum_{i=0}^{T-1} \eta_i \ge \frac{2(\sqrt{T} - 1)}{c \phi_\infty^2 \log T \log(T + 2)}
\ge \frac{2(\sqrt{T} - 1)}{c \phi_\infty^2 \log^2(T + 3)}$
for $T \ge 2$, $c > 0$, $\phi_\infty > 0$. -/
theorem sum_tdStepsize_ge {c ϕInf : ℝ} (hc : 0 < c) (hϕ : 0 < ϕInf)
    {T : ℕ} (hT : 2 ≤ T) :
    2 * (Real.sqrt (T : ℝ) - 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) ≤
      ∑ i ∈ range T, tdStepsize c ϕInf T i ∧
    2 * (Real.sqrt (T : ℝ) - 1) / (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2) ≤
      2 * (Real.sqrt (T : ℝ) - 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) := by
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hlogT2_pos : 0 < Real.log ((T : ℝ) + 2) := Real.log_pos (by linarith)
  have hlogT3_pos : 0 < Real.log ((T : ℝ) + 3) := Real.log_pos (by linarith)
  have hpref_pos : 0 < c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2) :=
    mul_pos (mul_pos (mul_pos hc (sq_pos_of_pos hϕ)) hlogT_pos) hlogT2_pos
  have hsqrt_le : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hnum_le : 2 * (Real.sqrt (T : ℝ) - 1) ≤ 2 * (Real.sqrt ((T : ℝ) + 1) - 1) := by
    linarith
  have hfirst :
      2 * (Real.sqrt (T : ℝ) - 1) /
          (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) ≤
        ∑ i ∈ range T, tdStepsize c ϕInf T i :=
    (div_le_div_of_nonneg_right hnum_le hpref_pos.le).trans
      (sum_tdStepsize_ge_succ hc hϕ hT).1
  refine ⟨hfirst, ?_⟩
  have hnum_nn : 0 ≤ 2 * (Real.sqrt (T : ℝ) - 1) := by
    have : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hden_le : c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2) ≤
      c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2 := by
    have h1 : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((T : ℝ) + 2) ≤ Real.log ((T : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    calc c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)
        = (c * ϕInf ^ 2) * (Real.log (T : ℝ) * Real.log ((T : ℝ) + 2)) := by ring
      _ ≤ (c * ϕInf ^ 2) * (Real.log ((T : ℝ) + 3) * Real.log ((T : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 hlogT2_pos.le hlogT3_pos.le)
            (mul_nonneg hc.le (sq_nonneg ϕInf))
      _ = c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2 := by ring
  exact div_le_div_of_nonneg_left hnum_nn hpref_pos hden_le

/-! ### 5. Algebraic and Asymptotic Properties of $\rho_c$ -/

/-- Quadratic positivity $c^2 - 30c - 423 > 0$ when $c > 15 + 18\sqrt{2}$
(`arxiv.tex`). -/
theorem rhoQuadDenom_pos_of_gt {c : ℝ} (hc : 15 + 18 * Real.sqrt 2 < c) :
    0 < c ^ 2 - 30 * c - 423 := by
  have hsub : 18 * Real.sqrt 2 < c - 15 := by linarith
  have hsq : (18 * Real.sqrt 2) ^ 2 < (c - 15) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hsub
  have hrt : (18 * Real.sqrt 2) ^ 2 = 648 := by
    calc (18 * Real.sqrt 2) ^ 2 = 324 * Real.sqrt 2 ^ 2 := by ring
      _ = 324 * 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 648 := by norm_num
  linarith

private noncomputable def rhoQuadA (c : ℝ) : ℝ := c ^ 2 - 30 * c - 423
private noncomputable def rhoQuadB (c : ℝ) : ℝ := 2 * c ^ 2 + 36 * c + 434
private noncomputable def rhoQuadC (c : ℝ) : ℝ := 28 * c + 114

private lemma rhoConst_eq_quad_parts {c : ℝ} (hc : 15 + 18 * Real.sqrt 2 < c) :
    rhoConst c = rhoQuadB c / (2 * rhoQuadA c) +
      Real.sqrt ((rhoQuadB c / (2 * rhoQuadA c)) ^ 2 + rhoQuadC c / rhoQuadA c) := by
  have hA : rhoQuadA c ≠ 0 := (rhoQuadDenom_pos_of_gt hc).ne'
  rw [rhoConst_def]
  refine congrArg₂ (· + ·) rfl (congrArg Real.sqrt ?_)
  dsimp [rhoQuadA, rhoQuadB, rhoQuadC]
  field_simp [hA]
  ring

/-- For $c > 15 + 18\sqrt{2}$, $\rho_c > 2$ and $\rho_c$ solves the fixed-point
inequality $1 + \sqrt{1 + \frac{28 + 36\rho_c + 30\rho_c^2}{c} +
\frac{114 + 434\rho_c + 423\rho_c^2}{c^2}} \le \rho_c$
(`arxiv.tex`). -/
theorem rhoConst_gt_two_and_fixedPoint {c : ℝ} (hc : 15 + 18 * Real.sqrt 2 < c) :
    2 < rhoConst c ∧
    1 + Real.sqrt (1 + (28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
      (114 + 434 * rhoConst c + 423 * rhoConst c ^ 2) / c ^ 2) ≤ rhoConst c := by
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hq_pos : 0 < rhoQuadA c := rhoQuadDenom_pos_of_gt hc
  let A : ℝ := rhoQuadA c
  let B : ℝ := rhoQuadB c
  let C0 : ℝ := rhoQuadC c
  have hdisc_id :
      B ^ 2 + 4 * A * C0 = 4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532 := by
    dsimp [A, B, C0, rhoQuadA, rhoQuadB, rhoQuadC]
    ring
  have hdisc_pos : 0 < B ^ 2 + 4 * A * C0 := by
    have hB_pos : 0 < B := by dsimp [B, rhoQuadB]; positivity
    have hC_pos : 0 < C0 := by dsimp [C0, rhoQuadC]; positivity
    nlinarith
  have hden2_eq : 4 * (c ^ 2 - 30 * c - 423) ^ 2 = (2 * A) ^ 2 := by
    dsimp [A, rhoQuadA]
    ring
  have hρ_eq : rhoConst c = (B + Real.sqrt (B ^ 2 + 4 * A * C0)) / (2 * A) := by
    rw [rhoConst_def, ← hdisc_id, hden2_eq,
      Real.sqrt_div hdisc_pos.le, Real.sqrt_sq (by linarith [show 0 < A from hq_pos])]
    dsimp [A, B, rhoQuadA, rhoQuadB]
    ring
  have hgt2 : 2 < rhoConst c := by
    rw [hρ_eq, lt_div_iff₀ (by linarith [show 0 < A from hq_pos])]
    have hsq_lt : (4 * A - B) ^ 2 < B ^ 2 + 4 * A * C0 := by
      have hid : (B ^ 2 + 4 * A * C0) - (4 * A - B) ^ 2 = 4 * A * (220 * c + 2674) := by
        dsimp [A, B, C0, rhoQuadA, rhoQuadB, rhoQuadC]
        ring
      have hpos : 0 < 4 * A * (220 * c + 2674) :=
        mul_pos (by linarith [show 0 < A from hq_pos]) (by linarith)
      linarith
    have hrt : 4 * A - B < Real.sqrt (B ^ 2 + 4 * A * C0) := Real.lt_sqrt_of_sq_lt hsq_lt
    linarith
  have hquad_zero : A * rhoConst c ^ 2 - B * rhoConst c - C0 = 0 := by
    rw [hρ_eq]
    have hA_ne : A ≠ 0 := (show 0 < A from hq_pos).ne'
    have hsq : Real.sqrt (B ^ 2 + 4 * A * C0) ^ 2 = B ^ 2 + 4 * A * C0 :=
      Real.sq_sqrt hdisc_pos.le
    calc A * ((B + Real.sqrt (B ^ 2 + 4 * A * C0)) / (2 * A)) ^ 2 -
            B * ((B + Real.sqrt (B ^ 2 + 4 * A * C0)) / (2 * A)) - C0
        = (Real.sqrt (B ^ 2 + 4 * A * C0) ^ 2 - (B ^ 2 + 4 * A * C0)) / (4 * A) := by
          field_simp [hA_ne]; ring
      _ = 0 := by rw [hsq, sub_self, zero_div]
  have hrad_eq :
      1 + (28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (114 + 434 * rhoConst c + 423 * rhoConst c ^ 2) / c ^ 2 =
      (rhoConst c - 1) ^ 2 := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hq_exp : (c ^ 2 - 30 * c - 423) * rhoConst c ^ 2 -
        (2 * c ^ 2 + 36 * c + 434) * rhoConst c - (28 * c + 114) = 0 := hquad_zero
    field_simp [hc_ne]
    linarith
  refine ⟨hgt2, ?_⟩
  rw [hrad_eq, Real.sqrt_sq (by linarith)]
  linarith

/-- Limit $\lim_{c \to \infty} \rho_c = 2$
(`arxiv.tex`, lines 1641–1676). -/
theorem tendsto_rhoConst_atTop : Tendsto rhoConst atTop (𝓝 2) := by
  have invp (k : ℕ) (hk : k ≠ 0) : Tendsto (fun c : ℝ ↦ (c ^ k)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hk).comp tendsto_id).inv_tendsto_atTop
  have h1 : Tendsto (fun c : ℝ ↦ (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)))
      atTop (𝓝 1) := by
    have hev : ∀ᶠ c : ℝ in atTop,
        (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)) =
          (2 + 36 * c⁻¹ + 434 * (c ^ 2)⁻¹) / (2 * (1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
      have hc0 : c ≠ 0 := by linarith
      field_simp [hc0]
    rw [tendsto_congr' hev]
    have hnum : Tendsto (fun c : ℝ ↦ 2 + 36 * c⁻¹ + 434 * (c ^ 2)⁻¹) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add
        (tendsto_inv_atTop_zero.const_mul 36)).add ((invp 2 (by norm_num)).const_mul 434)
    have hden : Tendsto (fun c : ℝ ↦ 2 * (1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹)) atTop (𝓝 2) := by
      have hbase : Tendsto (fun c : ℝ ↦ 1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.const_mul 30)).sub ((invp 2 (by norm_num)).const_mul 423)
      simpa using hbase.const_mul (2 : ℝ)
    have hdiv := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hdiv
    exact hdiv
  have h2 : Tendsto (fun c : ℝ ↦
      Real.sqrt ((4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
        (4 * (c ^ 2 - 30 * c - 423) ^ 2))) atTop (𝓝 1) := by
    have hinner : Tendsto (fun c : ℝ ↦
        (4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
          (4 * (c ^ 2 - 30 * c - 423) ^ 2)) atTop (𝓝 1) := by
      have hev : ∀ᶠ c : ℝ in atTop,
          (4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
            (4 * (c ^ 2 - 30 * c - 423) ^ 2) =
          (4 + 256 * c⁻¹ + 128 * (c ^ 2)⁻¹ - 29808 * (c ^ 3)⁻¹ - 4532 * (c ^ 4)⁻¹) /
            (4 * (1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹) ^ 2) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
        have hc0 : c ≠ 0 := by linarith
        field_simp [hc0]
      rw [tendsto_congr' hev]
      have hnum : Tendsto (fun c : ℝ ↦
          4 + 256 * c⁻¹ + 128 * (c ^ 2)⁻¹ - 29808 * (c ^ 3)⁻¹ - 4532 * (c ^ 4)⁻¹)
          atTop (𝓝 4) := by
        simpa using ((((tendsto_const_nhds (x := (4 : ℝ))).add
          (tendsto_inv_atTop_zero.const_mul 256)).add
          ((invp 2 (by norm_num)).const_mul 128)).sub
          ((invp 3 (by norm_num)).const_mul 29808)).sub
          ((invp 4 (by norm_num)).const_mul 4532)
      have hden : Tendsto (fun c : ℝ ↦ 4 * (1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹) ^ 2)
          atTop (𝓝 4) := by
        have hbase : Tendsto (fun c : ℝ ↦ 1 - 30 * c⁻¹ - 423 * (c ^ 2)⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.const_mul 30)).sub
            ((invp 2 (by norm_num)).const_mul 423)
        simpa using (hbase.pow 2).const_mul (4 : ℝ)
      have hdiv := hnum.div hden (by norm_num : (4 : ℝ) ≠ 0)
      rw [div_self (by norm_num : (4 : ℝ) ≠ 0)] at hdiv
      exact hdiv
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hinner
    rw [Real.sqrt_one] at hcomp
    exact hcomp
  have hsum := h1.add h2
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hsum
  have hcongr : rhoConst = fun c : ℝ ↦
      (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)) +
        Real.sqrt ((4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
          (4 * (c ^ 2 - 30 * c - 423) ^ 2)) :=
    funext rhoConst_def
  rw [hcongr]
  exact hsum

/-- Strict monotonicity of $\rho_c$ on $(15 + 18\sqrt{2}, \infty)$
(`arxiv.tex`, lines 1641–1676). -/
theorem strictAntiOn_rhoConst : StrictAntiOn rhoConst (Set.Ioi (15 + 18 * Real.sqrt 2)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hA1 : 0 < rhoQuadA c₁ := rhoQuadDenom_pos_of_gt hc₁
  have hA2 : 0 < rhoQuadA c₂ := rhoQuadDenom_pos_of_gt hc₂
  have hc1_gt : 15 < c₁ := by linarith [Real.sqrt_nonneg 2, hc₁.out]
  have hc2_gt : 15 < c₂ := by linarith [Real.sqrt_nonneg 2, hc₂.out]
  have hB2 : 0 < rhoQuadB c₂ := by dsimp [rhoQuadB]; positivity
  have hBA : rhoQuadB c₂ / (2 * rhoQuadA c₂) < rhoQuadB c₁ / (2 * rhoQuadA c₁) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hid : rhoQuadB c₁ * (2 * rhoQuadA c₂) - rhoQuadB c₂ * (2 * rhoQuadA c₁) =
        2 * (c₂ - c₁) * (96 * c₁ * c₂ + 1280 * (c₁ + c₂) + 2208) := by
      dsimp [rhoQuadA, rhoQuadB]
      ring
    have hpos : 0 < 2 * (c₂ - c₁) * (96 * c₁ * c₂ + 1280 * (c₁ + c₂) + 2208) := by positivity
    linarith
  have hCA : rhoQuadC c₂ / rhoQuadA c₂ < rhoQuadC c₁ / rhoQuadA c₁ := by
    rw [div_lt_div_iff₀ hA2 hA1]
    have hid : rhoQuadC c₁ * rhoQuadA c₂ - rhoQuadC c₂ * rhoQuadA c₁ =
        (c₂ - c₁) * (28 * c₁ * c₂ + 114 * (c₁ + c₂) + 8424) := by
      dsimp [rhoQuadA, rhoQuadC]
      ring
    have hpos : 0 < (c₂ - c₁) * (28 * c₁ * c₂ + 114 * (c₁ + c₂) + 8424) := by positivity
    linarith
  have hB2_nn : 0 ≤ rhoQuadB c₂ / (2 * rhoQuadA c₂) := (div_pos hB2 (by linarith)).le
  have hC2_nn : 0 ≤ rhoQuadC c₂ / rhoQuadA c₂ :=
    (div_pos (by dsimp [rhoQuadC]; linarith) hA2).le
  have hrad_nn : 0 ≤ (rhoQuadB c₂ / (2 * rhoQuadA c₂)) ^ 2 + rhoQuadC c₂ / rhoQuadA c₂ :=
    add_nonneg (sq_nonneg _) hC2_nn
  have hsq := sq_lt_sq' (by linarith) hBA
  rw [rhoConst_eq_quad_parts hc₁, rhoConst_eq_quad_parts hc₂]
  exact add_lt_add hBA (Real.sqrt_lt_sqrt hrad_nn (by linarith))

private lemma tendsto_rhoConst_mul_sub_nhdsGT :
    ∃ L > 0, Tendsto (fun c : ℝ ↦ rhoConst c * (c - (15 + 18 * Real.sqrt 2)))
      (𝓝[>] (15 + 18 * Real.sqrt 2)) (𝓝 L) := by
  let c₀ : ℝ := 15 + 18 * Real.sqrt 2
  let c₁ : ℝ := 15 - 18 * Real.sqrt 2
  let D : ℝ → ℝ := fun c ↦ 4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532
  let g : ℝ → ℝ := fun c ↦
    (2 * c ^ 2 + 36 * c + 434) / (2 * (c - c₁)) + Real.sqrt (D c / (4 * (c - c₁) ^ 2))
  have hc1_diff : c₀ - c₁ = 36 * Real.sqrt 2 := by dsimp [c₀, c₁]; ring
  have hc0_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hg_pos : 0 < g c₀ := by
    have hnum_pos : 0 < 2 * c₀ ^ 2 + 36 * c₀ + 434 := by positivity
    have hden_pos : 0 < 2 * (c₀ - c₁) := by rw [hc1_diff]; positivity
    exact add_pos_of_pos_of_nonneg (div_pos hnum_pos hden_pos) (Real.sqrt_nonneg _)
  have hg_cont : ContinuousAt g c₀ := by
    have h2c1 : 2 * (c₀ - c₁) ≠ 0 := by rw [hc1_diff]; positivity
    have h4c1 : 4 * (c₀ - c₁) ^ 2 ≠ 0 := by rw [hc1_diff]; positivity
    have hsub : ContinuousAt (fun c : ℝ ↦ c - c₁) c₀ :=
      (continuous_id.sub continuous_const).continuousAt
    have hnum1 : ContinuousAt (fun c : ℝ ↦ 2 * c ^ 2 + 36 * c + 434) c₀ := by fun_prop
    have hden1 : ContinuousAt (fun c : ℝ ↦ 2 * (c - c₁)) c₀ := continuousAt_const.mul hsub
    have hnum2 : ContinuousAt D c₀ := by dsimp [D]; fun_prop
    have hden2 : ContinuousAt (fun c : ℝ ↦ 4 * (c - c₁) ^ 2) c₀ :=
      continuousAt_const.mul (hsub.pow 2)
    have h1 := hnum1.div hden1 h2c1
    have h2 : ContinuousAt (fun c : ℝ ↦ Real.sqrt (D c / (4 * (c - c₁) ^ 2))) c₀ :=
      Real.continuous_sqrt.continuousAt.comp (hnum2.div hden2 h4c1)
    exact h1.add h2
  have hev : ∀ᶠ c : ℝ in 𝓝[>] c₀, rhoConst c * (c - c₀) = g c := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc_gt : c₀ < c := hc
    have hsub0 : 0 < c - c₀ := sub_pos.mpr hc_gt
    have hsub1 : 0 < c - c₁ := by dsimp [c₀, c₁] at *; linarith [Real.sqrt_nonneg 2]
    have hquad_fac : c ^ 2 - 30 * c - 423 = (c - c₀) * (c - c₁) := by
      dsimp [c₀, c₁]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [hsq]
      ring
    have hD_nn : 0 ≤ D c := by
      have hA_pos : 0 < rhoQuadA c := rhoQuadDenom_pos_of_gt hc_gt
      have hc_pos : 0 < c := by linarith
      have hB_pos : 0 < rhoQuadB c := by dsimp [rhoQuadB]; positivity
      have hC_pos : 0 < rhoQuadC c := by dsimp [rhoQuadC]; positivity
      have hid : D c = rhoQuadB c ^ 2 + 4 * rhoQuadA c * rhoQuadC c := by
        dsimp [D, rhoQuadA, rhoQuadB, rhoQuadC]
        ring
      rw [hid]
      positivity
    have hden_pos : 0 < 4 * (c ^ 2 - 30 * c - 423) ^ 2 := by rw [hquad_fac]; positivity
    have ht1 : (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)) * (c - c₀) =
        (2 * c ^ 2 + 36 * c + 434) / (2 * (c - c₁)) := by
      rw [hquad_fac]
      field_simp [hsub0.ne', hsub1.ne']
    have ht2 : Real.sqrt (D c / (4 * (c ^ 2 - 30 * c - 423) ^ 2)) * (c - c₀) =
        Real.sqrt (D c / (4 * (c - c₁) ^ 2)) := by
      calc Real.sqrt (D c / (4 * (c ^ 2 - 30 * c - 423) ^ 2)) * (c - c₀)
          = Real.sqrt (D c / (4 * (c ^ 2 - 30 * c - 423) ^ 2)) * Real.sqrt ((c - c₀) ^ 2) := by
            rw [Real.sqrt_sq hsub0.le]
        _ = Real.sqrt ((D c / (4 * (c ^ 2 - 30 * c - 423) ^ 2)) * (c - c₀) ^ 2) :=
            (Real.sqrt_mul (div_nonneg hD_nn hden_pos.le) _).symm
        _ = Real.sqrt (D c / (4 * (c - c₁) ^ 2)) := by
            congr 1
            rw [hquad_fac]
            field_simp [hsub0.ne', hsub1.ne']
    rw [rhoConst_def, add_mul]
    dsimp [g, D] at ht1 ht2 ⊢
    rw [ht1, ht2]
  exact ⟨g c₀, hg_pos, (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hev.mono fun _ h ↦ h.symm)⟩

/-- Pole divergence $\lim_{c \to (15 + 18\sqrt{2})^+} \rho_c = +\infty$
(`arxiv.tex`, lines 1641–1676). -/
theorem tendsto_rhoConst_nhdsGT :
    Tendsto rhoConst (𝓝[>] (15 + 18 * Real.sqrt 2)) atTop := by
  let c₀ : ℝ := 15 + 18 * Real.sqrt 2
  obtain ⟨L, hL_pos, hL_lim⟩ := tendsto_rhoConst_mul_sub_nhdsGT
  have hsub : Tendsto (fun c : ℝ ↦ c - c₀) (𝓝[>] c₀) (𝓝[>] 0) := by
    have hct : Tendsto (fun c : ℝ ↦ c - c₀) (𝓝 c₀) (𝓝 0) := by
      simpa using ((continuous_sub_right c₀).tendsto c₀)
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hct.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hc ↦ sub_pos.mpr hc⟩
  have hprod : Tendsto (fun c : ℝ ↦ (rhoConst c * (c - c₀)) * (c - c₀)⁻¹) (𝓝[>] c₀) atTop :=
    hL_lim.pos_mul_atTop hL_pos hsub.inv_tendsto_nhdsGT_zero
  have hev : ∀ᶠ c : ℝ in 𝓝[>] c₀, (rhoConst c * (c - c₀)) * (c - c₀)⁻¹ = rhoConst c := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hne : c - c₀ ≠ 0 := (sub_pos.mpr hc).ne'
    field_simp [hne]
  exact hprod.congr' hev

/-- Asymptotic growth rate $\rho_c = \mathcal{O}((c - (15 + 18\sqrt{2}))^{-1})$ as
$c \downarrow 15 + 18\sqrt{2}$ (`arxiv.tex`, lines 474, 1641–1676). -/
theorem rhoConst_isBigO_inv_sub :
    rhoConst =O[𝓝[>] (15 + 18 * Real.sqrt 2)] fun c ↦ (c - (15 + 18 * Real.sqrt 2))⁻¹ := by
  let c₀ : ℝ := 15 + 18 * Real.sqrt 2
  obtain ⟨L, hL_pos, hL_lim⟩ := tendsto_rhoConst_mul_sub_nhdsGT
  rw [Asymptotics.isBigO_iff]
  refine ⟨L + 1, ?_⟩
  have hlt : ∀ᶠ c : ℝ in 𝓝[>] c₀, rhoConst c * (c - c₀) < L + 1 :=
    hL_lim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hlt] with c hc hmul
  have hc_sub_pos : 0 < c - c₀ := sub_pos.mpr hc
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  have hinv_pos : 0 < (c - c₀)⁻¹ := inv_pos.mpr hc_sub_pos
  rw [Real.norm_of_nonneg hρ_pos.le, Real.norm_of_nonneg hinv_pos.le]
  calc rhoConst c
      = (rhoConst c * (c - c₀)) * (c - c₀)⁻¹ := by
        have hne : c - c₀ ≠ 0 := hc_sub_pos.ne'
        field_simp [hne]
    _ ≤ (L + 1) * (c - c₀)⁻¹ := mul_le_mul_of_nonneg_right hmul.le hinv_pos.le

end Papers.arxiv_2506_01052
