module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.NonContextualClaims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Contextual Adaptive Design $\mathrm{ClipOGD}^{\mathrm{SC}}$ and Logarithmic Neyman Regret

This module formalizes Section 3.1 and Appendix A.1 of *Stronger Neyman Regret Guarantees for
Adaptive
Experimental Design* (`arXiv:2502.17427v1`), establishing Claim 6
and Theorem 1 for $\mathrm{ClipOGD}^{\mathrm{SC}}$ from the per-round
claims in `Papers.arxiv_2502_17427.NonContextualClaims` under standard Lean axioms.

## Main declarations

- `claim6_cumulative_regret_bound`: Claim 6, cumulative expected regret and $L_2$-tracking bound.
- `Papers.arxiv_2502_17427.clipOgdSC_regret_bound`: Theorem 1, anytime
  $O(h(T)^5 \log T + (h^{-1}(1 + C/c))^2)$ expected Neyman regret bound for
  $\mathrm{ClipOGD}^{\mathrm{SC}}$.

## Source correspondence

Corresponds to `arxiv_version.tex` (§3.1) and
`appendix.tex` (Appendix A.1): Claim 6 and Theorem 1. The auxiliary assumption
$h(1) \le 1 + C/c$ is unnecessary in both results because when $h(1) > 1 + C/c$, the optimal
propensity $p^*_T$ lies in every round's clipped interval so the boundary penalty vanishes.
See `Papers/arxiv_2502_17427/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2502_17427.ProbabilityConvergence` for the exponent note in Claim 5, Claim 6,
and `\label{lemma:l2deviation}`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section NonContextualRegret

private lemma harmonic_sum_le_log_add_one (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤ Real.log ((T : ℝ) + 1) + 1 := by
  have hstrong : ∀ m : ℕ, 0 < m →
      ∑ t ∈ Finset.range m, (1 / ((t : ℝ) + 1)) ≤ Real.log (m : ℝ) + 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ihk =>
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Finset.sum_range_succ]
          have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          have hst : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
            have hlog := Real.one_sub_inv_le_log_of_pos
              (by positivity : 0 < ((k : ℝ) + 1) / (k : ℝ))
            rw [Real.log_div (by positivity) (ne_of_gt hk_pos), inv_div] at hlog
            have hdiff : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
              field_simp [ne_of_gt hk_pos]; ring
            linarith
          have ih_val := ihk (Nat.pos_of_ne_zero hk)
          push_cast at hst ⊢
          linarith
  cases T with
  | zero => simp
  | succ n =>
      have h1 := hstrong (n + 1) (Nat.succ_pos n)
      have hlog_mono : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        apply Real.log_le_log (by positivity)
        push_cast; linarith
      linarith

/-- Adapted cumulative convergence bound for $\mathrm{ClipOGD}^{\mathrm{SC}}$ when potential
outcomes `y : Ω → ℕ → Bool → ℝ` are $\mathcal{F}_t$-measurable and roundwise bounded. -/
theorem claim6_cumulative_regret_bound_adapted {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Ω → ℕ → Bool → ℝ} (hy_meas : ∀ t b, StronglyMeasurable[ℱ t] (fun ω ↦ y ω t b))
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ ω t b, |y ω t b| ≤ C)
    (hy_sq : ∀ ω t, c ^ 2 ≤ y ω t true ^ 2 + y ω t false ^ 2)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC (y ω) c h (fun s ↦ Z s ω) t) Z)
    {pStar : ℝ} (hpStar_lo : 1 / (1 + C / c) ≤ pStar)
    (hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c)) {T : ℕ} (_hT : 0 < T) :
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC (y ω) c h (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∑ t ∈ Finset.range T,
        ∫ ω, (neymanObjective (y ω) t (p t ω) - neymanObjective (y ω) t pStar) ∂P ≤
      -(c ^ 2 * (T : ℝ)) * ∫ ω, (p T ω - pStar) ^ 2 ∂P +
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) ^ 2 * tStar +
        2 * c ^ 2 * tStar ^ 2 := by
  intro p tStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  set η : ℕ → ℝ := fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ))
  have hη_pos : ∀ s : ℕ, 0 < η (s + 1) := fun s ↦ by
    dsimp only [η]; push_cast; positivity
  have hD_it : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdIterates (y ω) η (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) t) Z := by
    simpa only [clipOgdSC_def] using hD
  have hstep : ∀ t ∈ Finset.range T,
      ∫ ω, (neymanObjective (y ω) t (p t ω) - neymanObjective (y ω) t pStar) ∂P ≤
        (c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
          c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) +
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((t : ℝ) + 1)) +
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * C ^ 2 * (1 + C / c) ^ 2 + 2 * c ^ 2 * tStar
        else 0) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hc5 : ∫ ω, (neymanObjective (y ω) t (p t ω) - neymanObjective (y ω) t pStar) ∂P ≤
        (1 / (2 * η (t + 2)) - c ^ 2) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
          (1 / (2 * η (t + 2))) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P +
          η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5 +
          (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
            2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)
          else 0) := by
      simpa only [p, η, clipOgdSC_def] using
        claim5_oneStep_regret_bound_adapted hy_meas hc hcC hy_bdd hy_sq hS hη_pos hZ hD_it
          hpStar_lo hpStar_hi t
    have hη_t2 : 1 / (2 * η (t + 2)) = c ^ 2 * ((t : ℝ) + 2) := by
      dsimp only [η]; push_cast; field_simp [ne_of_gt hc]
    have hquad_eq : (1 / (2 * η (t + 2)) - c ^ 2) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
        (1 / (2 * η (t + 2))) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P =
        c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
          c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P := by
      rw [hη_t2]; ring
    have hh_t1_le_T : h ((t : ℝ) + 1) ≤ h (T : ℝ) :=
      hS.h_strictMono.monotoneOn
        (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t]))
        (Nat.one_le_cast.mpr _hT) (by exact_mod_cast Nat.succ_le_of_lt ht_lt)
    have hh_t1_nn : 0 ≤ h ((t : ℝ) + 1) := by
      have := hS.h_gt_two ((t : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) t]); linarith
    have hgrad_term : η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5 ≤
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((t : ℝ) + 1)) := by
      have hη_le : η (t + 2) ≤ (1 / (2 * c ^ 2)) * (1 / ((t : ℝ) + 1)) := by
        dsimp only [η]; push_cast
        have h1 : (t : ℝ) + 1 ≤ (t : ℝ) + 2 := by linarith
        have h2 : 1 / (2 * c ^ 2 * ((t : ℝ) + 2)) ≤ 1 / (2 * c ^ 2 * ((t : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left h1 (by positivity))
        calc
          1 / (2 * c ^ 2 * ((t : ℝ) + 2))
            ≤ 1 / (2 * c ^ 2 * ((t : ℝ) + 1)) := h2
          _ = (1 / (2 * c ^ 2)) * (1 / ((t : ℝ) + 1)) := by field_simp [ne_of_gt hc]
      have hpow : h ((t : ℝ) + 1) ^ 5 ≤ h (T : ℝ) ^ 5 :=
        pow_le_pow_left₀ hh_t1_nn hh_t1_le_T 5
      calc
        η (t + 2) * C ^ 4 * h ((t : ℝ) + 1) ^ 5
          ≤ ((1 / (2 * c ^ 2)) * (1 / ((t : ℝ) + 1))) * C ^ 4 * h (T : ℝ) ^ 5 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hη_le (by positivity)) hpow
                (pow_nonneg hh_t1_nn 5) (by positivity)
        _ = (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((t : ℝ) + 1)) := by ring
    have hbdry_term :
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * (1 / (η (t + 2) * h ((t : ℝ) + 2)) + C ^ 2 * h ((t : ℝ) + 1) ^ 2)
        else 0) ≤
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * C ^ 2 * (1 + C / c) ^ 2 + 2 * c ^ 2 * tStar
        else 0) := by
      by_cases hle : h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar
      · simp only [hle, and_self, ↓reduceIte]
        have hh1_le_A : h ((t : ℝ) + 1) ≤ 1 + C / c := by
          have hmono : h ((t : ℝ) + 1) ≤ h tStar :=
            hS.h_strictMono.monotoneOn
              (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t]))
              (hS.hInv_ge_one (1 + C / c)) (by linarith [hle.2])
          rwa [hS.right_inv (1 + C / c) hle.1] at hmono
        have hh2_gt2 : 2 ≤ h ((t : ℝ) + 2) :=
          le_of_lt (hS.h_gt_two ((t : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) t]))
        have h1 : 1 / (η (t + 2) * h ((t : ℝ) + 2)) ≤ c ^ 2 * tStar := by
          have hinv_h : 1 / h ((t : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hh2_gt2
          have heq_η : 1 / η (t + 2) = 2 * c ^ 2 * ((t : ℝ) + 2) := by
            dsimp only [η]; push_cast; field_simp [ne_of_gt hc]
          calc
            1 / (η (t + 2) * h ((t : ℝ) + 2))
              = (1 / η (t + 2)) * (1 / h ((t : ℝ) + 2)) := by ring
            _ ≤ (2 * c ^ 2 * ((t : ℝ) + 2)) * (1 / 2) :=
                mul_le_mul (le_of_eq heq_η) hinv_h (by positivity) (by positivity)
            _ = c ^ 2 * ((t : ℝ) + 2) := by ring
            _ ≤ c ^ 2 * tStar := by nlinarith [hle.2]
        have h2 : C ^ 2 * h ((t : ℝ) + 1) ^ 2 ≤ C ^ 2 * (1 + C / c) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_t1_nn hh1_le_A 2) (sq_nonneg C)
        linarith
      · simp only [hle, ↓reduceIte, le_rfl]
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  have htele :
      ∑ t ∈ Finset.range T,
        (c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
          c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) =
      c ^ 2 * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P -
        c ^ 2 * ((T : ℝ) + 1) * ∫ ω, (p T ω - pStar) ^ 2 ∂P := by
    have hneg :
        ∑ t ∈ Finset.range T,
          (c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P -
            c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P) =
        c ^ 2 * ((T : ℝ) + 1) * ∫ ω, (p T ω - pStar) ^ 2 ∂P -
          c ^ 2 * ((0 : ℝ) + 1) * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P := by
      have hsr := Finset.sum_range_sub
        (fun t : ℕ ↦ c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P) T
      have hcast : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := fun t ↦ by
        push_cast; ring
      simpa only [Nat.cast_zero, hcast] using hsr
    have hsub_sum :
        ∑ t ∈ Finset.range T,
          (c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
            c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) =
        - ∑ t ∈ Finset.range T,
            (c ^ 2 * ((t : ℝ) + 2) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P -
              c ^ 2 * ((t : ℝ) + 1) * ∫ ω, (p t ω - pStar) ^ 2 ∂P) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsub_sum, hneg]
    ring
  have hp0_sq_le : ∫ ω, (p 0 ω - pStar) ^ 2 ∂P ≤ 1 := by
    have h1A_nn : (0 : ℝ) ≤ 1 / (1 + C / c) := by
      have : 0 ≤ C / c := div_nonneg (le_of_lt hC) (le_of_lt hc); positivity
    have hpt : ∀ ω, (p 0 ω - pStar) ^ 2 ≤ (1 : ℝ) := fun ω ↦ by
      have hp0_in := hD.prob_mem_Ioo 0 ω
      have h1 : |p 0 ω - pStar| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hp0_in.1, hp0_in.2, hpStar_lo, hpStar_hi]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc
      ∫ ω, (p 0 ω - pStar) ^ 2 ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
        integral_mono (hD.integrable_of_bounded
          (((hD.prob_stronglyMeasurable 0).sub stronglyMeasurable_const).pow 2) (B := 1)
          fun ω ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
          (integrable_const _) hpt
      _ = 1 := by simp
  have hpT_sq_nn : 0 ≤ ∫ ω, (p T ω - pStar) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have htele_le :
      c ^ 2 * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P -
        c ^ 2 * ((T : ℝ) + 1) * ∫ ω, (p T ω - pStar) ^ 2 ∂P ≤
      -(c ^ 2 * (T : ℝ)) * ∫ ω, (p T ω - pStar) ^ 2 ∂P + c ^ 2 := by
    have h1 : c ^ 2 * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P ≤ c ^ 2 := by nlinarith
    have h2 : c ^ 2 * ((T : ℝ) + 1) * ∫ ω, (p T ω - pStar) ^ 2 ∂P =
        c ^ 2 * (T : ℝ) * ∫ ω, (p T ω - pStar) ^ 2 ∂P +
          c ^ 2 * ∫ ω, (p T ω - pStar) ^ 2 ∂P := by ring
    nlinarith
  have hharm :
      ∑ t ∈ Finset.range T,
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((t : ℝ) + 1)) ≤
      (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) := by
    rw [← Finset.mul_sum]
    have hhT_nn : 0 ≤ h (T : ℝ) := by
      have := hS.h_gt_two (T : ℝ) (Nat.one_le_cast.mpr _hT); linarith
    exact mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one T) (by positivity)
  have hbdry_sum :
      ∑ t ∈ Finset.range T,
        (if h 1 ≤ 1 + C / c ∧ (t : ℝ) + 2 ≤ tStar then
          2 * C ^ 2 * (1 + C / c) ^ 2 + 2 * c ^ 2 * tStar
        else 0) ≤
      2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2 - c ^ 2 := by
    have htStar_ge : 1 ≤ tStar := hS.hInv_ge_one (1 + C / c)
    by_cases hh1 : h 1 ≤ 1 + C / c
    · simp only [hh1, true_and]
      set K := 2 * C ^ 2 * (1 + C / c) ^ 2 + 2 * c ^ 2 * tStar
      have hK_nn : 0 ≤ K := by positivity
      have hfilter :
          ∑ t ∈ Finset.range T, (if (t : ℝ) + 2 ≤ tStar then K else 0) =
            (((Finset.range T).filter fun t : ℕ ↦ (t : ℝ) + 2 ≤ tStar).card : ℝ) * K := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le :
          (((Finset.range T).filter fun t : ℕ ↦ (t : ℝ) + 2 ≤ tStar).card : ℝ) ≤
            tStar - 1 := by
        have hsub : ((Finset.range T).filter fun t : ℕ ↦ (t : ℝ) + 2 ≤ tStar) ⊆
            Finset.range (Nat.floor (tStar - 1)) := by
          intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_range]
          have hlt : (t : ℝ) < tStar - 1 := by linarith [ht.2]
          have hnat : t + 1 ≤ Nat.floor (tStar - 1) := by
            rw [Nat.le_floor_iff (by linarith)]; push_cast; linarith
          omega
        calc
          (((Finset.range T).filter fun t : ℕ ↦ (t : ℝ) + 2 ≤ tStar).card : ℝ)
            ≤ ((Finset.range (Nat.floor (tStar - 1))).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ = (Nat.floor (tStar - 1) : ℝ) := by simp
          _ ≤ tStar - 1 := Nat.floor_le (by linarith)
      rw [hfilter]
      have hmul := mul_le_mul_of_nonneg_right hcard_le hK_nn
      have hsub_le : (tStar - 1) * K ≤
          2 * C ^ 2 * (1 + C / c) ^ 2 * tStar + 2 * c ^ 2 * tStar ^ 2 - c ^ 2 := by
        dsimp only [K]; nlinarith [sq_nonneg C, sq_nonneg (1 + C / c), sq_nonneg c]
      linarith
    · simp only [hh1, false_and, ↓reduceIte, Finset.sum_const_zero]
      have htStar_nn : 0 ≤ tStar := by linarith
      have h1 : 0 ≤ 2 * C ^ 2 * (1 + C / c) ^ 2 * tStar := by positivity
      have ht2 : 1 ≤ 2 * tStar ^ 2 := by nlinarith
      have h2 : c ^ 2 ≤ 2 * c ^ 2 * tStar ^ 2 := by nlinarith [sq_nonneg c]
      linarith
  linarith

/-- Claim 6 (`\label{claim:summingterms}`, Cumulative Convergence Bound): for
$\mathrm{ClipOGD}^{\mathrm{SC}}$ with learning rate $\eta_s = \frac{1}{2 c^2 s}$ and clipping
rate $\delta_s = \frac{1}{h(s)}$, for every horizon $T \ge 1$ and comparator
$p^* \in [1/A, 1 - 1/A]$ ($A = 1 + C/c$), setting $t^* = h_{\mathrm{inv}}(A)$:
$$
  \sum_{t = 0}^{T - 1} \mathbb{E}[f_t(p_t) - f_t(p^*)]
  \le -c^2 T \, \mathbb{E}[(p_T - p^*)^2]
    + \frac{C^4}{2 c^2} h(T)^5 \bigl(\log(T + 1) + 1\bigr)
    + 2 C^2 \left(1 + \frac{C}{c}\right)^2 t^*
    + 2 c^2 (t^*)^2.
$$ -/
theorem claim6_cumulative_regret_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z)
    {pStar : ℝ} (hpStar_lo : 1 / (1 + C / c) ≤ pStar)
    (hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c)) {T : ℕ} (hT : 0 < T) :
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC y c h (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∑ t ∈ Finset.range T, ∫ ω, (neymanObjective y t (p t ω) - neymanObjective y t pStar) ∂P ≤
      -(c ^ 2 * (T : ℝ)) * ∫ ω, (p T ω - pStar) ^ 2 ∂P +
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) ^ 2 * tStar +
        2 * c ^ 2 * tStar ^ 2 :=
  claim6_cumulative_regret_bound_adapted (y := fun _ ↦ y) (fun _ _ ↦ stronglyMeasurable_const)
    hB.c_pos hB.c_le_C (fun _ t b ↦ hB.abs_le t b) (fun _ t ↦ hB.round_sq_ge t)
    hS hZ hD hpStar_lo hpStar_hi hT

/-- Theorem 1 (`\label{thm:regret}`, Stronger Neyman Regret Bound): under `OutcomeBounds y c C`
and `ClippingSchedule h hInv`, $\mathrm{ClipOGD}^{\mathrm{SC}}$ with
$\eta_s = \frac{1}{2 c^2 s}$ and $\delta_s = \frac{1}{h(s)}$ achieves the anytime expected
Neyman regret bound
$$
  \mathbb{E}[\mathrm{RegVar}_T]
  \le \frac{C^4}{2 c^2} h(T)^5 \bigl(\log(T + 1) + 1\bigr)
    + 2 C^2 \left(1 + \frac{C}{c}\right)^2 h_{\mathrm{inv}}\left(1 + \frac{C}{c}\right)
    + 2 c^2 \left(h_{\mathrm{inv}}\left(1 + \frac{C}{c}\right)\right)^2
$$
for every time horizon $T \ge 1$. -/
theorem clipOgdSC_regret_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {h hInv : ℝ → ℝ} (hS : ClippingSchedule h hInv)
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z)
    {T : ℕ} (hT : 0 < T) :
    let p : ℕ → Ω → ℝ := fun s ω ↦ clipOgdSC y c h (fun r ↦ Z r ω) s
    let tStar : ℝ := hInv (1 + C / c)
    ∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P ≤
      (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) ^ 2 * tStar +
        2 * c ^ 2 * tStar ^ 2 := by
  intro p tStar
  set A := 1 + C / c
  obtain ⟨hA2, hpStar_lo, hpStar_hi⟩ := claim1_optimalPropensity_bounds hB hT
  have hA_pos : 0 < A := by linarith
  have h1A_pos : 0 < 1 / (1 + C / c) := div_pos zero_lt_one hA_pos
  have hpStar_Ioo : optimalPropensity y T ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le h1A_pos hpStar_lo, lt_of_le_of_lt hpStar_hi (by linarith)⟩
  have hreg_eq : ∀ ω : Ω,
      neymanRegret y (fun t ↦ p t ω) T =
        ∑ t ∈ Finset.range T,
          (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) := by
    intro ω
    refine le_antisymm ?_ (neymanRegret_ge_sub_optimalPropensity y (fun t ↦ p t ω) T hpStar_Ioo)
    rw [neymanRegret_def]
    refine csSup_le ⟨_, ⟨optimalPropensity y T, hpStar_Ioo, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hmin := sum_neymanObjective_sub_min_sq y T hq
    have hopt := sum_neymanObjective_optimalPropensity y T (by
      have hc := hB.c_pos
      have hs1 : c ≤ Real.sqrt (secondRawMoment y true T) :=
        (Real.sqrt_sq hc.le).symm ▸ Real.sqrt_le_sqrt (hB.avg_sq_ge T true hT)
      linarith [Real.sqrt_nonneg (secondRawMoment y false T)])
    linarith
  have hc6 := claim6_cumulative_regret_bound hB hS hZ hD hpStar_lo hpStar_hi hT
  have hpT_nn : 0 ≤ c ^ 2 * (T : ℝ) * ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hclip : IsClippedDesign h p :=
    clipOgdSC_isClipped y c (fun s ↦ le_of_lt (hS.h_gt_two _
      (by linarith [Nat.cast_nonneg (α := ℝ) s]))) Z
  have hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1) := fun s ↦ by
    have := hS.h_gt_two ((s : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) s]); linarith
  have hint_t : ∀ t : ℕ,
      Integrable (fun ω ↦ neymanObjective y t (p t ω) -
        neymanObjective y t (optimalPropensity y T)) P := fun t ↦ by
    have hinv_t := hD.inv_le_of_clipped hclip hh_pos t
    have hney_meas : StronglyMeasurable[ℱ t] (fun ω ↦ neymanObjective y t (p t ω)) := by
      simp_rw [neymanObjective_def]
      exact (stronglyMeasurable_const.div (hD.prob_stronglyMeasurable t)).add
        (stronglyMeasurable_const.div
          (stronglyMeasurable_const.sub (hD.prob_stronglyMeasurable t)))
    have hney : Integrable (fun ω ↦ neymanObjective y t (p t ω)) P :=
      hD.integrable_of_bounded hney_meas
        (B := C ^ 2 * h ((t : ℝ) + 1) + C ^ 2 * h ((t : ℝ) + 1)) fun ω ↦ by
          rw [neymanObjective_def]
          have hpos1 := hD.prob_pos t ω
          have hpos0 := hD.one_sub_prob_pos t ω
          rw [abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hpos1.le)
              (div_nonneg (sq_nonneg _) hpos0.le)),
            div_eq_mul_inv (y t true ^ 2), div_eq_mul_inv (y t false ^ 2), ← one_div, ← one_div]
          exact add_le_add
            (mul_le_mul (hB.sq_le t true) (hinv_t ω).1
              (one_div_nonneg.mpr hpos1.le) (sq_nonneg C))
            (mul_le_mul (hB.sq_le t false) (hinv_t ω).2
              (one_div_nonneg.mpr hpos0.le) (sq_nonneg C))
    exact hney.sub (integrable_const _)
  have hint_swap :
      ∫ ω, ∑ t ∈ Finset.range T,
          (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) ∂P =
        ∑ t ∈ Finset.range T, ∫ ω,
          (neymanObjective y t (p t ω) - neymanObjective y t (optimalPropensity y T)) ∂P := by
    induction Finset.range T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum_int : Integrable (∑ x ∈ s, fun ω ↦ neymanObjective y x (p x ω) -
            neymanObjective y x (optimalPropensity y T)) P := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b u hb ih2 =>
              rw [Finset.sum_insert hb]
              exact (hint_t b).add ih2
        have hfun_eq : (fun ω ↦ ∑ x ∈ s, (neymanObjective y x (p x ω) -
            neymanObjective y x (optimalPropensity y T))) =
            ∑ x ∈ s, fun ω ↦ neymanObjective y x (p x ω) -
              neymanObjective y x (optimalPropensity y T) := by
          ext ω; simp
        rw [integral_add (hint_t a) (hfun_eq ▸ hsum_int), ih]
  simp_rw [hreg_eq]
  rw [hint_swap]
  linarith

end NonContextualRegret

end Papers.arxiv_2502_17427
