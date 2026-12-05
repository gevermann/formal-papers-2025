/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2511_12665.BasicFacts
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.DeterministicFISTA
public import Papers.arxiv_2511_12665.ParametersAndPrep

import PaperLib.Analysis.Convex.BrondstedRockafellar
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Deterministic Inexact FISTA Variants and Remarks (Remarks 3.7–3.11)

This module formalizes Remarks 3.7–3.11 and the Appendix A relative-error convergence proof from
Section 3.3 of `arXiv:2511.12665v4`:

* `inexactFISTA_rpow_decay`, `inexactFISTA_zero_alpha_eq_proxGrad`,
  `inexactFISTA_converge_of_step_sandwich`: Remark 3.7, polynomial error
  decay `O(k^{-p})` (`p > 1 + α`), reduction to proximal gradient at `α = 0`, and step-size
  sandwich `\eqref{eq:20251112b}`.
* `inexactFISTA_critical_rate`: Remark 3.8, critical regime `α = 1` bound `2 / (γ (k + 1)^2)`.
* `inexactFISTA_epsSubdiff_converge`, `inexactFISTA_epsSubdiff_rpow_decay`: Remark 3.9,
  Villa–Salzo `e_k = 0` error criterion under `∑ t_k^2 δ_k^2 < ∞` (`p > 1/2 + α`).
* `aujolDossal_isNesterovWeightSeq`, `inexactFISTA_aujolDossal_converge`: Remark 3.10,
  admissibility and convergence for Aujol–Dossal weights
  `((k + a) / a)^d` (`0 < d ≤ 1`, `a > max 1 ((2 d)^{1/d})`) without coercivity.
* `inexactFISTA_relative_error_converge`: Remark 3.11 (`\label{rmk:relproxerror}`, proved in
  Appendix A lines 2084–2134), convergence rate `‖x_0 - x_*‖^2 / (2 γ t_{k-1}^2)` and weak
  convergence of `(x_k)` and `(y_k)` under Bello-Cruz–Gonçalves–Krislock relative proximal errors.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Remark 3.7 (`\label{rmk:errors}`, lines 1073–1091): `inexactFISTA_rpow_decay`,
  `inexactFISTA_zero_alpha_eq_proxGrad`, `inexactFISTA_converge_of_step_sandwich`.
* Remark 3.8 (lines 1093–1105): `inexactFISTA_critical_rate`.
* Remark 3.9 (lines 1107–1118): `inexactFISTA_epsSubdiff_converge`,
  `inexactFISTA_epsSubdiff_rpow_decay`.
* Remark 3.10 (`\label{rmk:comparisonAD}`, lines 1120–1172): `aujolDossal_isNesterovWeightSeq`,
  `inexactFISTA_aujolDossal_converge`.
* Remark 3.11 (`\label{rmk:relproxerror}`, lines 1174–1209, 2084–2134):
  `inexactFISTA_relative_error_converge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Finset Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_12665

section DeterministicRemarks

private lemma summable_rpow_of_bigO {w e : ℕ → ℝ} {α p c : ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw_le : ∀ k : ℕ, 1 ≤ k → w k ≤ c * (k : ℝ) ^ α)
    (he : e =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))) (hp : 1 + α < p) :
    Summable (fun k ↦ w k * ‖e k‖) := by
  obtain ⟨C, hC⟩ := he.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let M : ℝ := max C 0 * max c 0
  have hsum_tail : Summable (fun k : ℕ ↦ M * (k : ℝ) ^ (α - p)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left M
  refine (summable_nat_add_iff (max N 1)).mp ?_
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 _) (norm_nonneg _)) (fun k ↦ ?_)
    ((summable_nat_add_iff (max N 1)).mpr hsum_tail)
  have hk_N : N ≤ k + max N 1 := le_trans (le_max_left N 1) (Nat.le_add_left _ _)
  have hk_1 : 1 ≤ k + max N 1 := le_trans (le_max_right N 1) (Nat.le_add_left _ _)
  have hk_pos : (0 : ℝ) < (k + max N 1 : ℕ) := by exact_mod_cast hk_1
  have hw_k := hw_le (k + max N 1) hk_1
  have he_k := hN (k + max N 1) hk_N
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at he_k
  have hc_pos : 0 ≤ max c 0 := le_max_right _ _
  calc w (k + max N 1) * ‖e (k + max N 1)‖
      ≤ (max c 0 * ((k + max N 1 : ℕ) : ℝ) ^ α) *
          (max C 0 * ((k + max N 1 : ℕ) : ℝ) ^ (-p)) := by
        refine mul_le_mul (hw_k.trans ?_) (he_k.trans ?_) (norm_nonneg _)
          (mul_nonneg hc_pos (Real.rpow_nonneg hk_pos.le _))
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _)
    _ = M * (((k + max N 1 : ℕ) : ℝ) ^ α * ((k + max N 1 : ℕ) : ℝ) ^ (-p)) := by
        dsimp only [M]; ring
    _ = M * ((k + max N 1 : ℕ) : ℝ) ^ (α - p) := by
        rw [← Real.rpow_add hk_pos, sub_eq_add_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Polynomial error decay for deterministic inexact FISTA:** for `0 < α` and monotone
admissible weights satisfying `c₁ k^α ≤ t_k ≤ c₂ k^α` (`k ≥ 1`, `c₁, c₂ > 0`), if
`δ_k = O(k^{-p})` and `‖b_k‖ = O(k^{-p})` with `p > 1 + α`, then `(t_k δ_k)` and `(t_k ‖b_k‖)` are
summable, `1 - β_k = Θ(k^{-α})`, `F(x_k) - F_* = O(k^{-2 α})`, and both `(x_k)` and `(y_k)`
converge weakly to a minimizer in `optSet f g`. -/
theorem inexactFISTA_rpow_decay {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ t δ b x y) (hγL : γ ≤ 1 / L)
    (hmono : Monotone t) {α c₁ c₂ p : ℝ} (hα0 : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ht_sand : ∀ k : ℕ, 1 ≤ k → c₁ * (k : ℝ) ^ α ≤ t k ∧ t k ≤ c₂ * (k : ℝ) ^ α)
    (hp : 1 + α < p) (hδ_big : δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)))
    (hb_big : (fun k ↦ ‖b k‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))) :
    Summable (fun k ↦ t k * δ k) ∧ Summable (fun k ↦ t k * ‖b k‖) ∧
    (fun k : ℕ ↦ 1 - (t (k - 1) - 1) / t k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-α)) ∧
    (fun k : ℕ ↦ (k : ℝ) ^ (-α)) =O[atTop] (fun k : ℕ ↦ 1 - (t (k - 1) - 1) / t k) ∧
    (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 * α)) ∧
    ∃ xStar ∈ optSet f g,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hδ_sum_norm : Summable (fun k ↦ t k * ‖δ k‖) :=
    summable_rpow_of_bigO halg.weights.nonneg (fun k hk ↦ (ht_sand k hk).2) hδ_big hp
  have hδ_sum : Summable (fun k ↦ t k * δ k) := by
    refine hδ_sum_norm.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (halg.nonneg_delta k)]
  have hb_sum : Summable (fun k ↦ t k * ‖b k‖) := by
    have hnorm := summable_rpow_of_bigO halg.weights.nonneg (fun k hk ↦ (ht_sand k hk).2)
      hb_big hp
    refine hnorm.congr fun k ↦ ?_
    rw [norm_norm]
  have ht_top : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hα0).eventually_ge_atTop (B / c₁))
    refine ⟨max (Nat.ceil N) 1, fun k hk ↦ ?_⟩
    have hkN : N ≤ (k : ℝ) :=
      (Nat.le_ceil N).trans (by exact_mod_cast le_trans (le_max_left _ 1) hk)
    have hk1 : 1 ≤ k := le_trans (le_max_right _ 1) hk
    calc B = c₁ * (B / c₁) := by field_simp
      _ ≤ c₁ * (k : ℝ) ^ α := mul_le_mul_of_nonneg_left (hN (k : ℝ) hkN) hc₁.le
      _ ≤ t k := (ht_sand k hk1).1
  obtain ⟨_, hrate_t, xStar, hx_weak, hy_weak⟩ :=
    inexactFISTA_converge hF halg hγL ht_top hδ_sum hb_sum
  have hbeta_ub : (fun k : ℕ ↦ 1 - (t (k - 1) - 1) / t k) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-α)) := by
    refine IsBigO.of_bound (2 / c₁) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have htk : c₁ * (k : ℝ) ^ α ≤ t k := (ht_sand k hk).1
    have htk_pos : 0 < t k := halg.weights.pos k
    have hdiff_le : t k - t (k - 1) ≤ 1 := by
      cases k with
      | zero => exact absurd hk (by decide)
      | succ m =>
        rw [Nat.add_sub_cancel]
        linarith [isNesterovWeightSeq_succ_le_add_one halg.weights m]
    have hdiff_nonneg : 0 ≤ t k - t (k - 1) := sub_nonneg.mpr (hmono (Nat.sub_le k 1))
    have hid : 1 - (t (k - 1) - 1) / t k = (t k - t (k - 1) + 1) / t k := by
      have hne := htk_pos.ne'
      field_simp; ring
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hid, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    calc (t k - t (k - 1) + 1) / t k ≤ 2 / t k :=
          div_le_div_of_nonneg_right (by linarith) htk_pos.le
      _ ≤ 2 / (c₁ * (k : ℝ) ^ α) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos α)) htk
      _ = (2 / c₁) * (k : ℝ) ^ (-α) := by
          rw [Real.rpow_neg hk_pos.le α, div_eq_mul_inv]; ring
  have hbeta_lb : (fun k : ℕ ↦ (k : ℝ) ^ (-α)) =O[atTop]
      (fun k : ℕ ↦ 1 - (t (k - 1) - 1) / t k) := by
    refine IsBigO.of_bound c₂ ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have htk : t k ≤ c₂ * (k : ℝ) ^ α := (ht_sand k hk).2
    have htk_pos : 0 < t k := halg.weights.pos k
    have hdiff_nonneg : 0 ≤ t k - t (k - 1) := sub_nonneg.mpr (hmono (Nat.sub_le k 1))
    have hid : 1 - (t (k - 1) - 1) / t k = (t k - t (k - 1) + 1) / t k := by
      have hne := htk_pos.ne'
      field_simp; ring
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), hid,
      Real.norm_of_nonneg (by positivity)]
    have h1_le : (t k)⁻¹ ≤ (t k - t (k - 1) + 1) / t k := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) htk_pos.le
    calc (k : ℝ) ^ (-α) = ((k : ℝ) ^ α)⁻¹ := Real.rpow_neg hk_pos.le α
      _ = c₂ * (c₂ * (k : ℝ) ^ α)⁻¹ := by field_simp
      _ ≤ c₂ * (t k)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ htk_pos htk) hc₂.le
      _ ≤ c₂ * ((t k - t (k - 1) + 1) / t k) := mul_le_mul_of_nonneg_left h1_le hc₂.le
  have hrate_k : (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 * α)) := by
    have hpow : (fun k : ℕ ↦ (t (k - 1) ^ 2)⁻¹) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * α)) := by
      refine IsBigO.of_bound (4 ^ α / c₁ ^ 2) ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk1 : 1 ≤ k - 1 := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hhalf_le : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hrpow_le : (k : ℝ) ^ α / 2 ^ α ≤ ((k - 1 : ℕ) : ℝ) ^ α := by
        rw [← Real.div_rpow hk_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hhalf_le hα0.le
      have ht_km1 : c₁ * ((k : ℝ) ^ α / 2 ^ α) ≤ t (k - 1) :=
        (mul_le_mul_of_nonneg_left hrpow_le hc₁.le).trans (ht_sand (k - 1) hk1).1
      have ht_sq_pos : 0 < (c₁ * ((k : ℝ) ^ α / 2 ^ α)) ^ 2 := by positivity
      have ht_sq : (c₁ * ((k : ℝ) ^ α / 2 ^ α)) ^ 2 ≤ t (k - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_km1 2
      rw [Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
      calc (t (k - 1) ^ 2)⁻¹ ≤ ((c₁ * ((k : ℝ) ^ α / 2 ^ α)) ^ 2)⁻¹ := inv_anti₀ ht_sq_pos ht_sq
        _ = (2 ^ α) ^ 2 / c₁ ^ 2 * ((k : ℝ) ^ α) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (Real.rpow_nonneg hk_pos.le _), Real.rpow_two]
            simp only [mul_pow, div_pow, mul_inv, inv_div]
            ring
        _ = 4 ^ α / c₁ ^ 2 * (k : ℝ) ^ (-2 * α) := by
            have h4 : (2 ^ α) ^ 2 = (4 : ℝ) ^ α := by
              rw [← Real.rpow_natCast (2 ^ α) 2, ← Real.rpow_mul (by positivity),
                show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
              congr 1; ring
            have hpow_k : ((k : ℝ) ^ α) ^ (-2 : ℝ) = (k : ℝ) ^ (-2 * α) := by
              rw [← Real.rpow_mul hk_pos.le]; congr 1; ring
            rw [h4, hpow_k]
    exact hrate_t.trans hpow
  exact ⟨hδ_sum, hb_sum, hbeta_ub, hbeta_lb, hrate_k, xStar, hx_weak, hy_weak⟩

/-- When `t ≡ 1` (`α = 0`), the extrapolation ratio `(t k - 1) / t (k + 1)` vanishes and `y k = x k`
for all `k` (inexact FISTA reduces to the nonaccelerated inexact proximal gradient method). -/
theorem inexactFISTA_zero_alpha_eq_proxGrad {f : H → ℝ} {g : H → EReal} {γ : ℝ}
    {t δ : ℕ → ℝ} {b x y : ℕ → H} (halg : IsInexactFISTA f g γ t δ b x y)
    (ht1 : ∀ k, t k = 1) (k : ℕ) :
    (t k - 1) / t (k + 1) = 0 ∧ y k = x k := by
  refine ⟨by simp [ht1 k, ht1 (k + 1)], ?_⟩
  cases k with
  | zero => exact halg.y_zero
  | succ m =>
    rw [halg.y_succ m, ht1 m, ht1 (m + 1)]
    simp

/-- If `a ≥ 2` and `t` satisfies the step sandwich `t (k - 1) + 1 / a ≤ t k ≤ varphi (t (k - 1))`
for `k ≥ 1`, then `t k → +∞` automatically and `inexactFISTA_converge` yields weak iterate
convergence under summability of `(t_k δ_k)` and `(t_k ‖b_k‖)`. -/
theorem inexactFISTA_converge_of_step_sandwich {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ a : ℝ} (ha : 2 ≤ a) {t δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ t δ b x y) (hγL : γ ≤ 1 / L)
    (hstep : ∀ k : ℕ, 1 ≤ k → t (k - 1) + 1 / a ≤ t k ∧ t k ≤ varphi (t (k - 1)))
    (hδ_sum : Summable (fun k ↦ t k * δ k)) (hb_sum : Summable (fun k ↦ t k * ‖b k‖)) :
    (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k ↦ (t (k - 1) ^ 2)⁻¹) ∧
    ∃ xStar ∈ optSet f g,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have ht_top : Tendsto t atTop atTop :=
    (nesterovWeight_sandwich_of_step ha halg.weights.zero_eq hstep).2.2.2
  obtain ⟨_, hO, xStar, hx, hy⟩ := inexactFISTA_converge hF halg hγL ht_top hδ_sum hb_sum
  exact ⟨hO, xStar, hx, hy⟩

/-- **Critical `O(1 / (k + 1)^2)` rate for deterministic inexact FISTA:** whenever
`((k : ℝ) + 2) / 2 ≤ t k` (satisfied in particular by `(k + 2) / 2` and `TauCeti.nesterovWeight k`),
the prefactor in the nonasymptotic objective-value bound simplifies to `2 / (γ (k + 1)^2)`, and
under summability of `(t_k δ_k)` and `(t_k ‖b_k‖)` both `(x_k)` and `(y_k)` converge weakly to a
minimizer in `optSet f g`. -/
theorem inexactFISTA_critical_rate {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ t δ b x y) (hγL : γ ≤ 1 / L)
    (ht_crit : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k) :
    ∃ δ₁ δ₂ : ℕ → ℝ, (∀ k, 0 ≤ δ₁ k ∧ 0 ≤ δ₂ k ∧ δ₁ k ^ 2 + δ₂ k ^ 2 ≤ δ k ^ 2) ∧
      (∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
        TauCeti.compositeObj f g (x k) - optVal f g ≤
          (2 / (γ * ((k : ℝ) + 1) ^ 2)) *
            (‖x 0 - xStar‖ + 2 * ∑ i ∈ range k, t i * (δ₂ i + γ * ‖b i‖) +
              Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ₁ i ^ 2)) ^ 2) ∧
      (Summable (fun k ↦ t k * δ k) → Summable (fun k ↦ t k * ‖b k‖) →
        ∃ xStar ∈ optSet f g,
          Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  obtain ⟨δ₁, δ₂, hδ, hrate⟩ := inexactFISTA_rate hF halg hγL
  have hγ0 : 0 < γ := halg.pos_gamma
  refine ⟨δ₁, δ₂, hδ, fun xStar hxStar k hk ↦ ?_, fun hδ_sum hb_sum ↦ ?_⟩
  · have hstep_le := hrate xStar hxStar k hk
    have hlow : ((k : ℝ) + 1) / 2 ≤ t (k - 1) := by
      have hk1 : (((k - 1 : ℕ) : ℝ) + 2) / 2 ≤ t (k - 1) := ht_crit (k - 1)
      have hcast : (((k - 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
        ring
      rwa [hcast] at hk1
    have hsq : (((k : ℝ) + 1) / 2) ^ 2 ≤ t (k - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have hden_pos : 0 < 2 * γ * (((k : ℝ) + 1) / 2) ^ 2 := by positivity
    have hden_le : 2 * γ * (((k : ℝ) + 1) / 2) ^ 2 ≤ 2 * γ * t (k - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hinv_le : 1 / (2 * γ * t (k - 1) ^ 2) ≤ 1 / (2 * γ * (((k : ℝ) + 1) / 2) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_le
    have hconst : 1 / (2 * γ * (((k : ℝ) + 1) / 2) ^ 2) = 2 / (γ * ((k : ℝ) + 1) ^ 2) := by
      field_simp
    rw [hconst] at hinv_le
    exact hstep_le.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))
  · have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_mono ht_crit
        (((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).atTop_div_const
          (by positivity : (0 : ℝ) < 2))
    obtain ⟨_, _, xStar, hx, hy⟩ := inexactFISTA_converge hF halg hγL ht_top hδ_sum hb_sum
    exact ⟨xStar, hx, hy⟩

/-- **Villa–Salzo pure `ε`-subdifferential error regime (`e_k = 0`):** when the proximal residual is
purely of `ε`-subdifferential type (`e_k = 0`, `δ_{2,k} = 0`, `δ_{1,k} = δ_k`), the `∑ t_i δ_{2,i}`
term vanishes and weak convergence of `(x_k)` and `(y_k)` holds under the weaker square-summability
condition `Summable (fun k ↦ t k ^ 2 * δ k ^ 2)`. -/
theorem inexactFISTA_epsSubdiff_converge {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} (hγ : 0 < γ) (hγL : γ ≤ 1 / L)
    {t δ : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t) (hδ : ∀ k, 0 ≤ δ k)
    {b x y : ℕ → H} (hy0 : y 0 = x 0)
    (heps : ∀ k, γ⁻¹ • (y k - γ • (gradient f (y k) + b k) - x (k + 1)) ∈
      TauCeti.epsSubdifferential (innerₗ H) g (δ k ^ 2 / (2 * γ)) (x (k + 1)))
    (hy_rec : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) :
    (∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤
        (1 / (2 * γ * t (k - 1) ^ 2)) *
          (‖x 0 - xStar‖ + 2 * γ * ∑ i ∈ range k, t i * ‖b i‖ +
            Real.sqrt (∑ i ∈ range k, t i ^ 2 * δ i ^ 2)) ^ 2) ∧
    (Tendsto t atTop atTop → Summable (fun k ↦ t k ^ 2 * δ k ^ 2) →
      Summable (fun k ↦ t k * ‖b k‖) →
      ∃ xStar ∈ optSet f g,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hstep : ∀ k, 0 ≤ δ k ∧ 0 ≤ (0 : ℝ) ∧ ∃ e_k : H, ‖e_k‖ ≤ (0 : ℝ) ∧
      γ⁻¹ • (y k + e_k - x (k + 1)) - gradient f (y k) - b k ∈
        TauCeti.epsSubdifferential (innerₗ H) g (δ k ^ 2 / (2 * γ)) (x (k + 1)) := by
    intro k
    refine ⟨hδ k, le_rfl, 0, by simp, ?_⟩
    have hid : γ⁻¹ • (y k + (0 : H) - x (k + 1)) - gradient f (y k) - b k =
        γ⁻¹ • (y k - γ • (gradient f (y k) + b k) - x (k + 1)) := by
      simp only [add_zero, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
      abel
    rw [hid]
    exact heps k
  have hcore := inexactFISTA_epsSubdiff_core hF hγ hγL ht hy0 hy_rec hstep
  refine ⟨fun xStar hxStar k hk ↦ ?_, fun ht_top hδ_sq hb_sum ↦ ?_⟩
  · have h1 := hcore.1 xStar hxStar k hk
    have hsum_eq : 2 * ∑ i ∈ range k, t i * (0 + γ * ‖b i‖) =
        2 * γ * ∑ i ∈ range k, t i * ‖b i‖ := by
      simp only [zero_add]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ by ring
    simpa only [hsum_eq] using h1
  · have hb_scaled : Summable (fun k ↦ t k * (0 + γ * ‖b k‖)) := by
      simpa only [zero_add, mul_left_comm] using hb_sum.mul_left γ
    obtain ⟨_, xStar, hx, hy⟩ := hcore.2 ht_top hb_scaled hδ_sq
    exact ⟨xStar, hx, hy⟩

/-- If `0 ≤ t_k ≤ c₂ k^α` (`k ≥ 1`) and `δ_k = O(k^{-p})` with `p > 1 / 2 + α`, then
`∑ t_k^2 δ_k^2 < ∞`. -/
theorem inexactFISTA_epsSubdiff_rpow_decay {t δ : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    {α c₂ p : ℝ} (ht_ub : ∀ k : ℕ, 1 ≤ k → t k ≤ c₂ * (k : ℝ) ^ α) (hp : 1 / 2 + α < p)
    (hδ_big : δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))) :
    Summable (fun k ↦ t k ^ 2 * δ k ^ 2) := by
  have hsq_big : (fun k ↦ δ k ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * p))) := by
    obtain ⟨C, hC⟩ := hδ_big.bound
    refine IsBigO.of_bound (C ^ 2) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with k hk h1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hk ⊢
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq_norm : δ k ^ 2 = ‖δ k‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rw [← hsq_norm] at hpow
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-p)) 2, ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat,
      neg_mul, mul_comm p 2]
  have hsum := summable_rpow_of_bigO (fun k ↦ sq_nonneg (t k))
    (fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      refine (pow_le_pow_left₀ (ht0 k) (ht_ub k hk) 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ α) 2, ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat,
        mul_comm α 2])
    hsq_big (p := 2 * p) (α := 2 * α) (c := c₂ ^ 2) (by linarith)
  exact hsum.congr fun k ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]

/-- For `0 < d ≤ 1` and `max 1 ((2 * d) ^ (1 / d)) < a`, the Aujol–Dossal power sequence
`t k = ((k + a) / a) ^ d` is an admissible Nesterov weight sequence tending to `+∞`. -/
theorem aujolDossal_isNesterovWeightSeq {d a : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ha : max 1 ((2 * d) ^ (1 / d)) < a) :
    TauCeti.IsNesterovWeightSeq (fun k : ℕ ↦ (((k : ℝ) + a) / a) ^ d) ∧
      Tendsto (fun k : ℕ ↦ (((k : ℝ) + a) / a) ^ d) atTop atTop := by
  have ha1 : 1 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have had_lt : (2 * d) ^ (1 / d) < a := lt_of_le_of_lt (le_max_right _ _) ha
  have h2d_le_a : 2 * d ≤ a := by
    by_cases h2d : 2 * d ≤ 1
    · exact h2d.trans ha1.le
    · have h2d1 : 1 < 2 * d := lt_of_not_ge h2d
      have h1d : 1 ≤ 1 / d := one_le_one_div hd0 hd1
      have hle : 2 * d ≤ (2 * d) ^ (1 / d) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2d1.le h1d
      exact hle.trans had_lt.le
  rw [TauCeti.isNesterovWeightSeq_iff]
  refine ⟨⟨by simp [div_self ha0.ne'], fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · refine Real.one_le_rpow ?_ hd0.le
    rw [one_le_div ha0]
    linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  · let v : ℝ := ((k : ℝ) + a) / a
    let u : ℝ := (((k + 1 : ℕ) : ℝ) + a) / a
    have hv1 : 1 ≤ v := by
      dsimp only [v]; rw [one_le_div ha0]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have huv : v < u := by
      dsimp only [v, u]
      push_cast
      exact div_lt_div_of_pos_right (by linarith) ha0
    have huv_diff : u - v = 1 / a := by
      dsimp only [v, u]; push_cast; ring
    have hdiff_on : ContinuousOn (fun s : ℝ ↦ s ^ (2 * d)) (Icc v u) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by linarith [hv1, hs.1])
    have hderiv : ∀ s ∈ Ioo v u,
        HasDerivAt (fun s : ℝ ↦ s ^ (2 * d)) ((2 * d) * s ^ (2 * d - 1)) s := fun s hs ↦ by
      simpa using (Real.hasDerivAt_rpow_const (p := 2 * d) (Or.inl (by linarith [hv1, hs.1])))
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (2 * d))
      (fun s : ℝ ↦ (2 * d) * s ^ (2 * d - 1)) huv hdiff_on hderiv
    have hc1 : 1 ≤ c := hv1.trans hc.1.le
    have hcu : c ≤ u := hc.2.le
    have hu1 : 1 ≤ u := hv1.trans huv.le
    have hcpow : c ^ (2 * d - 1) ≤ u ^ d := by
      by_cases hexp : 2 * d - 1 ≤ 0
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hc1 hexp).trans (Real.one_le_rpow hu1 hd0.le)
      · have hexp0 : 0 ≤ 2 * d - 1 := le_of_not_ge hexp
        calc c ^ (2 * d - 1) ≤ u ^ (2 * d - 1) :=
              Real.rpow_le_rpow (by linarith) hcu hexp0
          _ ≤ u ^ d := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h2d_div : 2 * d * (u - v) ≤ 1 := by
      rw [huv_diff, mul_one_div, div_le_one ha0]
      exact h2d_le_a
    have hmvt : u ^ (2 * d) - v ^ (2 * d) = (2 * d) * c ^ (2 * d - 1) * (u - v) := by
      rw [eq_div_iff (sub_pos.mpr huv).ne'] at hc_eq
      linarith
    have hbound : u ^ (2 * d) - v ^ (2 * d) ≤ u ^ d := by
      calc u ^ (2 * d) - v ^ (2 * d) = (2 * d * (u - v)) * c ^ (2 * d - 1) := by linarith
        _ ≤ 1 * u ^ d := mul_le_mul h2d_div hcpow (Real.rpow_nonneg (by linarith) _) zero_le_one
        _ = u ^ d := one_mul _
    have hu2 : (u ^ d) ^ 2 = u ^ (2 * d) := by
      rw [← Real.rpow_natCast (u ^ d) 2, ← Real.rpow_mul (by linarith)]; congr 1; ring
    have hv2 : (v ^ d) ^ 2 = v ^ (2 * d) := by
      rw [← Real.rpow_natCast (v ^ d) 2, ← Real.rpow_mul (by linarith)]; congr 1; ring
    change (u ^ d) ^ 2 - u ^ d ≤ (v ^ d) ^ 2
    rw [hu2, hv2]
    linarith
  · have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / a) atTop atTop :=
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).atTop_div_const ha0
    exact (tendsto_rpow_atTop hd0).comp hlin

/-- **Deterministic inexact FISTA with Aujol–Dossal power weights:** for `0 < d ≤ 1` and
`max 1 ((2 * d) ^ (1 / d)) < a`, deterministic inexact FISTA with weights
`t k = ((k + a) / a) ^ d` achieves `F(x_k) - F_* = O((((k - 1 + a) / a)^d)^{-2})` and weak
convergence of `(x_k)` and `(y_k)` to a minimizer in `optSet f g` without coercivity of `f + g`. -/
theorem inexactFISTA_aujolDossal_converge {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ d a : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (ha : max 1 ((2 * d) ^ (1 / d)) < a) {δ : ℕ → ℝ} {b x y : ℕ → H}
    (halg : IsInexactFISTA f g γ (fun k : ℕ ↦ (((k : ℝ) + a) / a) ^ d) δ b x y)
    (hγL : γ ≤ 1 / L)
    (hδ_sum : Summable (fun k : ℕ ↦ (((k : ℝ) + a) / a) ^ d * δ k))
    (hb_sum : Summable (fun k : ℕ ↦ (((k : ℝ) + a) / a) ^ d * ‖b k‖)) :
    (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k : ℕ ↦ (((((k - 1 : ℕ) : ℝ) + a) / a) ^ d) ^ (-2 : ℝ)) ∧
    ∃ xStar ∈ optSet f g,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have ht_top := (aujolDossal_isNesterovWeightSeq hd0 hd1 ha).2
  obtain ⟨_, hO, xStar, hx, hy⟩ := inexactFISTA_converge hF halg hγL ht_top hδ_sum hb_sum
  have hO' : (fun k ↦ TauCeti.compositeObj f g (x k) - optVal f g) =O[atTop]
      (fun k : ℕ ↦ (((((k - 1 : ℕ) : ℝ) + a) / a) ^ d) ^ (-2 : ℝ)) := by
    refine hO.congr_right fun k ↦ ?_
    have ha1 : 1 < a := lt_of_le_of_lt (le_max_left _ _) ha
    have ha0 : 0 < a := lt_trans zero_lt_one ha1
    have hnonneg : 0 ≤ (((k - 1 : ℕ) : ℝ) + a) / a := by positivity
    rw [Real.rpow_neg (Real.rpow_nonneg hnonneg _), Real.rpow_two]
  exact ⟨hO', xStar, hx, hy⟩

/-- **Deterministic inexact FISTA under Bello-Cruz–Gonçalves–Krislock relative proximal errors:**
under `0 < γ`, `η ∈ [0, 1 - γ L]`, admissible weights `t`, the relative error bound
`δ₁_k^2 + ‖e_k‖^2 ≤ (1 - γ L - η) ‖x_{k+1} - y_k‖^2`, and the drift-adjusted extrapolation update,
the objective gap satisfies `F(x_k) - F_* ≤ ‖x_0 - x_*‖^2 / (2 γ t_{k-1}^2)` for all
`x_* ∈ optSet f g` and `k ≥ 1`; moreover, if `t k → +∞` and either `0 < η` or `∀ k, e k = 0`,
both `(x_k)` and `(y_k)` converge weakly to a common minimizer `x_* ∈ optSet f g`. -/
theorem inexactFISTA_relative_error_converge {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 - γ * L) {t δ₁ : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    {e x y : ℕ → H} (hy0 : y 0 = x 0)
    (heps : ∀ k, γ⁻¹ • (y k + e k - x (k + 1)) - gradient f (y k) ∈
      TauCeti.epsSubdifferential (innerₗ H) g (δ₁ k ^ 2 / (2 * γ)) (x (k + 1)))
    (hrel : ∀ k, δ₁ k ^ 2 + ‖e k‖ ^ 2 ≤ (1 - γ * L - η) * ‖x (k + 1) - y k‖ ^ 2)
    (hy_rec : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) -
      (t k / t (k + 1)) • e k) :
    (∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤ ‖x 0 - xStar‖ ^ 2 / (2 * γ * t (k - 1) ^ 2)) ∧
    (Tendsto t atTop atTop → (0 < η ∨ ∀ k, e k = 0) →
      ∃ xStar ∈ optSet f g,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hgx : ∀ k, g (x (k + 1)) ≠ ⊤ := fun k ↦
    TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) (heps k)
  let v : ℕ → H := fun
    | 0 => y 0
    | k + 1 => x k + t k • (x (k + 1) - x k) - t k • e k
  have hv0 : v 0 = x 0 := by simp [v, hy0]
  have hy_v : ∀ k, y k = (1 - (t k)⁻¹) • x k + (t k)⁻¹ • v k := by
    intro k
    cases k with
    | zero => simp [v, ht.zero_eq]
    | succ m =>
      rw [hy_rec m]
      dsimp only [v]
      simp only [smul_sub, smul_add, sub_smul, one_smul, smul_smul, div_eq_inv_mul]
      module
  let w : ℕ → H := fun
    | 0 => v 0
    | k + 1 => v (k + 1) + t k • e k
  have hw_rec : ∀ k, w (k + 1) = x (k + 1) + (t k - 1) • (x (k + 1) - x k) := by
    intro k
    dsimp only [w, v]
    rw [sub_smul, one_smul]
    abel
  let E : H → ℕ → ℝ := fun xStar ↦
    fun
      | 0 => ‖v 0 - xStar‖ ^ 2
      | m + 1 =>
          2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) +
            ‖v (m + 1) - xStar‖ ^ 2
  have hE_nonneg : ∀ xStar : H, ∀ k : ℕ, 0 ≤ E xStar k := fun xStar k ↦ by
    cases k with
    | zero => exact sq_nonneg _
    | succ m =>
      have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
        sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
      exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr) (sq_nonneg _)
  have hE_rec : ∀ xStar ∈ optSet f g, ∀ k : ℕ,
      E xStar (k + 1) + η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤ E xStar k := by
    intro xStar hxStar k
    have heps_k : γ⁻¹ • (y k + e k - x (k + 1)) - gradient f (y k) - 0 ∈
        TauCeti.epsSubdifferential (innerₗ H) g (δ₁ k ^ 2 / (2 * γ)) (x (k + 1)) := by
      simpa only [sub_zero] using heps k
    have hineq := (epsSubdiff_descent_ineq hF.convex_f hF.smooth_f hγ heps_k).2
    let z : H := (1 - (t k)⁻¹) • x k + (t k)⁻¹ • xStar
    have hgz : g z ≠ ⊤ := by
      cases k with
      | zero =>
        have hz0 : z = xStar := by simp [z, ht.zero_eq]
        rw [hz0]
        exact hF.g_ne_top_of_mem_optSet hxStar
      | succ m =>
        have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
        have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
        exact hF.convexOn_compositeObj.1 (hgx m) (hF.g_ne_top_of_mem_optSet hxStar) h0 h1
          (by ring)
    have hFz_sub : TauCeti.compositeObj f g z - optVal f g ≤
        (1 - (t k)⁻¹) * (TauCeti.compositeObj f g (x k) - optVal f g) := by
      cases k with
      | zero =>
        have hz0 : z = xStar := by simp [z, ht.zero_eq]
        rw [hz0, hF.compositeObj_eq_optVal_of_mem_optSet hxStar, ht.zero_eq]
        simp
      | succ m =>
        have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
        have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
        have hconv := hF.convexOn_compositeObj.2 (hgx m) (hF.g_ne_top_of_mem_optSet hxStar)
          h0 h1 (by ring)
        rw [smul_eq_mul, smul_eq_mul, hF.compositeObj_eq_optVal_of_mem_optSet hxStar] at hconv
        dsimp only [z]
        linarith
    have hyz : y k - z = (t k)⁻¹ • (v k - xStar) := by
      rw [hy_v k]; dsimp only [z]; simp only [smul_sub]; abel
    have hxz_e : x (k + 1) - e k - z = (t k)⁻¹ • (v (k + 1) - xStar) := by
      have ht_ne : t k ≠ 0 := ht.ne_zero k
      dsimp only [v, z]
      have h1 : (t k)⁻¹ * t k = 1 := inv_mul_cancel₀ ht_ne
      simp only [smul_sub, smul_add, sub_smul, one_smul, smul_smul, h1]
      module
    have hnorm_e_id : -‖x (k + 1) - z‖ ^ 2 + 2 * ⟪x (k + 1) - z, e k⟫ =
        -‖x (k + 1) - e k - z‖ ^ 2 + ‖e k‖ ^ 2 := by
      have hsq : ‖x (k + 1) - e k - z‖ ^ 2 =
          ‖x (k + 1) - z‖ ^ 2 - 2 * ⟪x (k + 1) - z, e k⟫ + ‖e k‖ ^ 2 := by
        rw [show x (k + 1) - e k - z = (x (k + 1) - z) - e k by abel,
          norm_sub_sq_real (x (k + 1) - z) (e k)]
      linarith
    have hdesc := hineq z hgz
    simp only [smul_zero, sub_zero] at hdesc
    rw [norm_sub_rev (y k) (x (k + 1))] at hdesc
    have hcomb : 2 * γ * ((TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
        (TauCeti.compositeObj f g z - optVal f g)) ≤
        ‖v k - xStar‖ ^ 2 / t k ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 -
          η * ‖x (k + 1) - y k‖ ^ 2 := by
      have hnorm_y : ‖y k - z‖ ^ 2 = ‖v k - xStar‖ ^ 2 / t k ^ 2 := by
        rw [hyz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht.nonneg k)), mul_pow, inv_pow,
          div_eq_inv_mul]
      have hnorm_x : ‖x (k + 1) - e k - z‖ ^ 2 = ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 := by
        rw [hxz_e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht.nonneg k)), mul_pow, inv_pow,
          div_eq_inv_mul]
      have hsub_eq : TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g z =
          (TauCeti.compositeObj f g (x (k + 1)) - optVal f g) -
            (TauCeti.compositeObj f g z - optVal f g) := by ring
      have hrel_k := hrel k
      have hlin : -(1 - γ * L) * ‖x (k + 1) - y k‖ ^ 2 + ‖e k‖ ^ 2 + δ₁ k ^ 2 ≤
          -η * ‖x (k + 1) - y k‖ ^ 2 := by linarith
      rw [← hsub_eq]
      linarith [hdesc, hnorm_e_id, hnorm_y, hnorm_x, hlin]
    have hmul_t := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (t k))
    have ht_ne : t k ≠ 0 := ht.ne_zero k
    have hR_eq : t k ^ 2 * (‖v k - xStar‖ ^ 2 / t k ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 / t k ^ 2 -
        η * ‖x (k + 1) - y k‖ ^ 2) =
        ‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 - η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      field_simp
    rw [hR_eq] at hmul_t
    have hFz_scaled := mul_le_mul_of_nonneg_left hFz_sub (by positivity : 0 ≤ 2 * γ * t k ^ 2)
    have hE_prev :
        2 * γ * (t k ^ 2 * (1 - (t k)⁻¹)) * (TauCeti.compositeObj f g (x k) - optVal f g) +
          ‖v k - xStar‖ ^ 2 ≤ E xStar k := by
      cases k with
      | zero => simp [E, ht.zero_eq]
      | succ m =>
        have hsq_le : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) ≤ t m ^ 2 := by
          have ht_ne' : t (m + 1) ≠ 0 := ht.ne_zero (m + 1)
          have hid : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) = t (m + 1) ^ 2 - t (m + 1) := by
            field_simp
          rw [hid]
          exact ht.sq_sub_le m
        have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
        dsimp only [E]
        gcongr
    dsimp only [E]
    linarith
  have hE_antitone : ∀ xStar ∈ optSet f g, Antitone (E xStar) := by
    intro xStar hxStar
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hpos : 0 ≤ η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by positivity
    linarith [hE_rec xStar hxStar k]
  have hpart1 : ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (x k) - optVal f g ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * γ * t (k - 1) ^ 2) := by
    intro xStar hxStar k hk
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hle0 : E xStar (m + 1) ≤ ‖x 0 - xStar‖ ^ 2 := by
        simpa [E, hv0] using hE_antitone xStar hxStar (Nat.zero_le (m + 1))
      have hr : 2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g) ≤
          E xStar (m + 1) := by
        dsimp only [E]; linarith [sq_nonneg ‖v (m + 1) - xStar‖]
      have hden : 0 < 2 * γ * t m ^ 2 := mul_pos (by positivity) (sq_pos_of_pos (ht.pos m))
      exact (mul_div_cancel_left₀ _ hden.ne').symm.trans_le
        (div_le_div_of_nonneg_right (hr.trans hle0) hden.le)
  refine ⟨hpart1, fun ht_top hcond ↦ ?_⟩
  obtain ⟨xStar₀, hxStar₀⟩ := hF.nonempty_optSet
  have hF_lim :
      Tendsto (fun k ↦ TauCeti.compositeObj f g (x (k + 1)) - optVal f g) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ ‖x 0 - xStar₀‖ ^ 2 / (2 * γ * t k ^ 2))
      (fun k ↦ sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx k))) ?_ ?_
    · intro k
      have hk := hpart1 xStar₀ hxStar₀ (k + 1) (Nat.succ_pos k)
      rwa [Nat.add_sub_cancel] at hk
    · have ht_sq : Tendsto (fun k ↦ 2 * γ * t k ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (two_ne_zero)).comp ht_top).const_mul_atTop (by positivity)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ‖x 0 - xStar₀‖ ^ 2)).div_atTop ht_sq
  have hte_zero : Tendsto (fun k ↦ t k • e k) atTop (𝓝 0) := by
    rcases hcond with hη_pos | he_zero
    · have hsum_rem : Summable (fun k ↦ η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2) := by
        refine summable_of_sum_range_le (c := E xStar₀ 0) (fun k ↦ by positivity) fun n ↦ ?_
        have htel : ∑ k ∈ range n, η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
            E xStar₀ 0 - E xStar₀ n := by
          have hsub : ∀ k, η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤ E xStar₀ k - E xStar₀ (k + 1) :=
            fun k ↦ by linarith [hE_rec xStar₀ hxStar₀ k]
          calc ∑ k ∈ range n, η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2
              ≤ ∑ k ∈ range n, (E xStar₀ k - E xStar₀ (k + 1)) := sum_le_sum fun k _ ↦ hsub k
            _ = E xStar₀ 0 - E xStar₀ n := by
                have := sum_range_sub' (E xStar₀) n
                linarith
        linarith [hE_nonneg xStar₀ n]
      have hterm_zero : Tendsto (fun k ↦ η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
        hsum_rem.tendsto_atTop_zero
      have hcoef_nonneg : 0 ≤ (1 - γ * L - η) / η :=
        div_nonneg (sub_nonneg.mpr hη1) hη_pos.le
      have hnorm_zero : Tendsto (fun k ↦ ‖t k • e k‖) atTop (𝓝 0) := by
        have hsqrt_rem :
            Tendsto (fun k ↦ Real.sqrt ((1 - γ * L - η) / η) *
              Real.sqrt (η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2)) atTop (𝓝 0) := by
          have hs := (Real.continuous_sqrt.tendsto 0).comp hterm_zero
          rw [Real.sqrt_zero] at hs
          simpa only [Function.comp_def, mul_zero] using
            hs.const_mul (Real.sqrt ((1 - γ * L - η) / η))
        refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_rem
        have hrel_k := hrel k
        have hek : ‖e k‖ ^ 2 ≤ (1 - γ * L - η) * ‖x (k + 1) - y k‖ ^ 2 := by
          linarith [sq_nonneg (δ₁ k)]
        have hsq_le : ‖t k • e k‖ ^ 2 ≤
            ((1 - γ * L - η) / η) * (η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (ht.nonneg k), mul_pow]
          calc t k ^ 2 * ‖e k‖ ^ 2
              ≤ t k ^ 2 * ((1 - γ * L - η) * ‖x (k + 1) - y k‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hek (sq_nonneg _)
            _ = ((1 - γ * L - η) / η) * (η * t k ^ 2 * ‖x (k + 1) - y k‖ ^ 2) := by field_simp
        rw [← Real.sqrt_sq (norm_nonneg (t k • e k))]
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_mul hcoef_nonneg _)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
    · simp_rw [he_zero, smul_zero]
      exact tendsto_const_nhds
  have hv_bdd : ∃ Mv : ℝ, ∀ k, ‖v k‖ ≤ Mv := by
    refine ⟨‖x 0 - xStar₀‖ + ‖xStar₀‖, fun k ↦ ?_⟩
    have hsq : ‖v k - xStar₀‖ ^ 2 ≤ ‖x 0 - xStar₀‖ ^ 2 := by
      have hle0 := hE_antitone xStar₀ hxStar₀ (Nat.zero_le k)
      cases k with
      | zero => simp [hv0]
      | succ m =>
        have hr : 0 ≤ TauCeti.compositeObj f g (x (m + 1)) - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj (hgx m))
        dsimp only [E] at hle0
        rw [hv0] at hle0
        linarith [show 0 ≤ 2 * γ * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - optVal f g)
          by positivity]
    have hnorm := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
    calc ‖v k‖ = ‖(v k - xStar₀) + xStar₀‖ := by congr 1; abel
      _ ≤ ‖v k - xStar₀‖ + ‖xStar₀‖ := norm_add_le _ _
      _ ≤ ‖x 0 - xStar₀‖ + ‖xStar₀‖ := by linarith
  have hw_bdd : ∃ Mw : ℝ, ∀ k, ‖w k‖ ≤ Mw := by
    obtain ⟨Mv, hMv⟩ := hv_bdd
    obtain ⟨Mte, hMte⟩ :=
      isBounded_iff_forall_norm_le.mp hte_zero.cauchySeq.isBounded_range
    refine ⟨Mv + max Mte 0, fun k ↦ ?_⟩
    cases k with
    | zero => exact (hMv 0).trans (le_add_of_nonneg_right (le_max_right _ _))
    | succ m =>
      dsimp only [w]
      calc ‖v (m + 1) + t m • e m‖ ≤ ‖v (m + 1)‖ + ‖t m • e m‖ := norm_add_le _ _
        _ ≤ Mv + max Mte 0 :=
            add_le_add (hMv (m + 1)) ((hMte _ (mem_range_self m)).trans (le_max_left _ _))
  have hw_inner : ∀ x₁ ∈ optSet f g, ∀ x₂ ∈ optSet f g,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪w k, x₂ - x₁⟫) atTop (𝓝 β) := by
    intro x₁ hx₁ x₂ hx₂
    have hE_conv : ∀ xStar ∈ optSet f g, ∃ l : ℝ, Tendsto (E xStar) atTop (𝓝 l) := by
      intro xStar hxStar
      exact ⟨⨅ k, E xStar k, tendsto_atTop_ciInf (hE_antitone xStar hxStar)
        ⟨0, by rintro _ ⟨k, rfl⟩; exact hE_nonneg xStar k⟩⟩
    obtain ⟨l₁, hl₁⟩ := hE_conv x₁ hx₁
    obtain ⟨l₂, hl₂⟩ := hE_conv x₂ hx₂
    refine ⟨(l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2, ?_⟩
    have hv_lim : Tendsto (fun k ↦ ⟪v k, x₂ - x₁⟫) atTop
        (𝓝 ((l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2)) := by
      have hdiff : ∀ k : ℕ, ⟪v k, x₂ - x₁⟫ =
          ((E x₁ k - E x₂ k) - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2 := by
        intro k
        have hpol : ‖v k - x₁‖ ^ 2 - ‖v k - x₂‖ ^ 2 =
            2 * ⟪v k, x₂ - x₁⟫ + ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
          ring
        have hE_eq : E x₁ k - E x₂ k = ‖v k - x₁‖ ^ 2 - ‖v k - x₂‖ ^ 2 := by
          cases k with
          | zero => rfl
          | succ m => dsimp only [E]; ring
        rw [hE_eq, hpol]
        ring
      simp_rw [hdiff]
      exact (((hl₁.sub hl₂).sub tendsto_const_nhds).div_const 2)
    have hshift : Tendsto (fun k ↦ ⟪w (k + 1), x₂ - x₁⟫) atTop
        (𝓝 ((l₁ - l₂ - (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) / 2)) := by
      have heq : (fun k ↦ ⟪w (k + 1), x₂ - x₁⟫) =
          fun k ↦ ⟪v (k + 1), x₂ - x₁⟫ + ⟪t k • e k, x₂ - x₁⟫ := by
        ext k; dsimp only [w]; rw [inner_add_left]
      rw [heq]
      have hzero : Tendsto (fun k ↦ ⟪t k • e k, x₂ - x₁⟫) atTop (𝓝 0) := by
        have hcont : Continuous (fun v : H ↦ ⟪v, x₂ - x₁⟫) :=
          continuous_id.inner continuous_const
        simpa only [Function.comp_def, inner_zero_left] using (hcont.tendsto 0).comp hte_zero
      simpa using (hv_lim.comp (tendsto_add_atTop_nat 1)).add hzero
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  exact weak_converge_of_energy_diff hF ht ht_top hgx hF_lim hy_v hw_rec hv_bdd hw_bdd hw_inner

end DeterministicRemarks

end Papers.arxiv_2511_12665

end
