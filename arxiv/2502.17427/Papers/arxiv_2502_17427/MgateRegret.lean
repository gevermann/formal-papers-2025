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

public import Papers.arxiv_2502_17427.MgateDesign

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MGATE Groupwise and Multigroup Regret Bounds (Theorem 2)

This module formalizes the groupwise strongly-convex $\mathrm{ClipOGD}$ expected regret bound
and the full multigroup regret guarantee for MGATE (`\label{thm:multigroup}`, Theorem 2) of
*Stronger Neyman Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arxiv_version.tex`, Section 4 and Appendix C).

## Main declarations

- `Papers.arxiv_2502_17427.mgate_groupwise_regret_le`: per-group conditional Neyman regret
  bound for MGATE under strongly-convex clipping updates.
- `Papers.arxiv_2502_17427.mgate_regret_bound`: Theorem 2,
  establishing the $O(\sqrt{|\mathcal{G}|} \cdot h(T)^5 \cdot \sqrt{T})$ multigroup Neyman
  regret bound for MGATE.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 4, Theorem 3
`\label{thm:multigroup}`) and `appendix.tex` (Appendix C.4). See `Papers/arxiv_2502_17427/README.md`
(`## Formalization Notes`) for the per-group moment condition required for Theorem 3.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section MgateRegret

variable {𝒳 Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

private def groupPriorCount (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) : ℕ :=
  ∑ s ∈ Finset.range t, if a s i then 1 else 0

private lemma groupPriorCount_le (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) :
    groupPriorCount a t i ≤ t := by
  induction t with
  | zero => simp [groupPriorCount]
  | succ n ih => simp only [groupPriorCount, Finset.sum_range_succ] at ih ⊢; split_ifs <;> omega

private def mgateClip (δ x : ℝ) : ℝ := max δ (min (1 - δ) x)

private lemma mgateClip_mem {δ : ℝ} (hδ : δ ≤ 1 - δ) (x : ℝ) :
    mgateClip δ x ∈ Set.Icc δ (1 - δ) :=
  ⟨le_max_left δ _, max_le hδ (min_le_left (1 - δ) x)⟩

private lemma mgateClip_sub_sq_le {δ pStar p η g : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hs0 : 0 ≤ pStar) (hs1 : pStar ≤ 1) (hη : 0 ≤ η) :
    (mgateClip δ (p - η * g) - pStar) ^ 2 ≤
      (p - pStar) ^ 2 - 2 * η * g * (p - pStar) + η ^ 2 * g ^ 2 +
        (if pStar ∈ Set.Icc δ (1 - δ) then 0 else 2 * δ + 2 * η * |g|) := by
  set x := p - η * g
  have hexp : (x - pStar) ^ 2 =
      (p - pStar) ^ 2 - 2 * η * g * (p - pStar) + η ^ 2 * g ^ 2 := by dsimp [x]; ring
  have hδ_le : δ ≤ 1 - δ := by linarith
  have hbase : (mgateClip δ x - pStar) ^ 2 ≤
      (x - pStar) ^ 2 + (if pStar ∈ Set.Icc δ (1 - δ) then 0 else δ ^ 2) := by
    by_cases hx_lo : x < δ
    · have hc : mgateClip δ x = δ := by
        simp [mgateClip, min_eq_right (le_of_lt (lt_of_lt_of_le hx_lo hδ_le)), le_of_lt hx_lo]
      rw [hc]; by_cases hp_in : pStar ∈ Set.Icc δ (1 - δ)
      · simp only [hp_in, ↓reduceIte, add_zero]; nlinarith [hp_in.1]
      · simp only [hp_in, ↓reduceIte]; by_cases hp_lt : pStar < δ
        · nlinarith [sq_nonneg (x - pStar)]
        · push Not at hp_lt; nlinarith
    · push Not at hx_lo; by_cases hx_hi : 1 - δ < x
      · have hc : mgateClip δ x = 1 - δ := by
          simp [mgateClip, min_eq_left (le_of_lt hx_hi), hδ_le]
        rw [hc]; by_cases hp_in : pStar ∈ Set.Icc δ (1 - δ)
        · simp only [hp_in, ↓reduceIte, add_zero]; nlinarith [hp_in.2]
        · simp only [hp_in, ↓reduceIte]; by_cases hp_gt : 1 - δ < pStar
          · nlinarith [sq_nonneg (x - pStar)]
          · push Not at hp_gt; nlinarith
      · push Not at hx_hi
        have hc : mgateClip δ x = x := by
          simp [mgateClip, min_eq_right hx_hi, max_eq_right hx_lo]
        rw [hc]; split_ifs <;> nlinarith
  have hrem : (if pStar ∈ Set.Icc δ (1 - δ) then (0 : ℝ) else δ ^ 2) ≤
      if pStar ∈ Set.Icc δ (1 - δ) then 0 else 2 * δ + 2 * η * |g| := by
    split_ifs
    · exact le_rfl
    · have : 0 ≤ η * |g| := mul_nonneg hη (abs_nonneg g)
      nlinarith
  linarith

private lemma mgateWeights_prop (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    (∀ i, 0 ≤ mgateWeights G x y c h Z t i) ∧
    (∀ i, groupActiveIndicator G x t i = false → mgateWeights G x y c h Z t i = 0) ∧
    ((∃ i, groupActiveIndicator G x t i = true) →
      ∑ i : Fin d, mgateWeights G x y c h Z t i = 1) := by
  rw [mgateWeights_def]
  refine ⟨fun i ↦ oloToSleepingExpertsWeights_nonneg (fun j ↦ ?_) i,
    fun i hi ↦ oloToSleepingExpertsWeights_eq_zero_of_not_active _ hi,
    fun ha ↦ sum_oloToSleepingExpertsWeights_eq_one _ ha⟩
  rw [mgateFtrlWeights_def]; exact soloFtrlIterate_nonneg _ t j

private lemma mgateGroupProb_inv (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s)
    (Z : ℕ → Bool) (t : ℕ) (i : Fin d) :
    let n := groupPriorCount (groupActiveIndicator G x) t i
    (n = 0 ∧ mgateGroupProb G x y c h Z t i = 1 / 2) ∨
    (1 ≤ n ∧ 1 / h (n : ℝ) ≤ mgateGroupProb G x y c h Z t i ∧
      mgateGroupProb G x y c h Z t i ≤ 1 - 1 / h (n : ℝ)) := by
  induction t with
  | zero => left; simp [groupPriorCount, mgateGroupProb_zero]
  | succ k ih =>
      have hn_succ : groupPriorCount (groupActiveIndicator G x) (k + 1) i =
          groupPriorCount (groupActiveIndicator G x) k i +
            (if groupActiveIndicator G x k i then 1 else 0) := by
        simp only [groupPriorCount, Finset.sum_range_succ]
      by_cases hak : groupActiveIndicator G x k i = true
      · right
        have hm_eq : groupActiveCount (groupActiveIndicator G x) k i =
            groupPriorCount (groupActiveIndicator G x) (k + 1) i := by
          simp only [groupActiveCount_def, groupPriorCount, Finset.sum_range_succ]
        have hm_pos : 1 ≤ groupPriorCount (groupActiveIndicator G x) (k + 1) i := by
          rw [hn_succ, hak]; simp
        have hm_ge1 : (1 : ℝ) ≤ (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) :=
          Nat.one_le_cast.mpr hm_pos
        have hδ_le : 1 / h (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) ≤
            1 - 1 / h (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) := by
          have hle := one_div_le_one_div_of_le (by norm_num) (le_of_lt (hh_gt2 _ hm_ge1)); linarith
        have hmem := mgateClip_mem hδ_le (mgateGroupProb G x y c h Z k i -
          (1 / (2 * c ^ 2 * (groupActiveCount (groupActiveIndicator G x) k i : ℝ))) *
            multigroupEstimatedGrad y (mgateDesign G x y c h Z k)
              (mgateGroupProb G x y c h Z k i) (Z k) k)
        rw [mgateGroupProb_succ]; dsimp only; simp only [hak, ↓reduceIte, hm_eq] at hmem ⊢
        exact ⟨hm_pos, hmem.1, hmem.2⟩
      · have hak_f : groupActiveIndicator G x k i = false := Bool.eq_false_iff.mpr hak
        have hn_eq : groupPriorCount (groupActiveIndicator G x) (k + 1) i =
            groupPriorCount (groupActiveIndicator G x) k i := by rw [hn_succ, hak_f]; simp
        have hp_eq : mgateGroupProb G x y c h Z (k + 1) i = mgateGroupProb G x y c h Z k i := by
          rw [mgateGroupProb_succ]; simp [hak_f]
        rw [hn_eq, hp_eq]; exact ih

private lemma mgateGroupProb_clipped_at (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s)
    (hh_mono : StrictMonoOn h (Set.Ici 1)) (Z : ℕ → Bool) (t : ℕ) (i : Fin d)
    {M : ℝ} (hM_ge1 : 1 ≤ M)
    (hprior_le : (groupPriorCount (groupActiveIndicator G x) t i : ℝ) ≤ M) :
    1 / h M ≤ mgateGroupProb G x y c h Z t i ∧ mgateGroupProb G x y c h Z t i ≤ 1 - 1 / h M := by
  rcases mgateGroupProb_inv G x y c hh_gt2 Z t i with ⟨_, hp_half⟩ | ⟨hn1, hlo, hhi⟩
  · rw [hp_half]; have := one_div_le_one_div_of_le (by norm_num) (le_of_lt (hh_gt2 M hM_ge1))
    constructor <;> linarith
  · have hn_ge1 : (1 : ℝ) ≤ (groupPriorCount (groupActiveIndicator G x) t i : ℝ) :=
      Nat.one_le_cast.mpr hn1
    have hhn_pos : 0 < h (groupPriorCount (groupActiveIndicator G x) t i : ℝ) := by
      have := hh_gt2 _ hn_ge1; linarith
    have hinv_le := one_div_le_one_div_of_le hhn_pos (hh_mono.monotoneOn hn_ge1 hM_ge1 hprior_le)
    exact ⟨hinv_le.trans hlo, hhi.trans (by linarith)⟩

private lemma sq_le_of_abs_le {x C : ℝ} (h : |x| ≤ C) : x ^ 2 ≤ C ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma inv_le_of_clipped {p H : ℝ} (hp0 : 0 < p) (hp1 : 0 < 1 - p) (hH : 0 < H)
    (hlo : 1 / H ≤ p) (hhi : p ≤ 1 - 1 / H) : 1 / p ≤ H ∧ 1 / (1 - p) ≤ H :=
  ⟨(div_le_iff₀ hp0).mpr (by have := (div_le_iff₀ hH).mp hlo; linarith),
   (div_le_iff₀ hp1).mpr
     (by have := (div_le_iff₀ hH).mp (show 1 / H ≤ 1 - p by linarith); linarith)⟩

private lemma abs_neymanObjective_le {y : ℕ → Bool → ℝ} {t : ℕ} {p C H : ℝ}
    (hy1 : |y t true| ≤ C) (hy0 : |y t false| ≤ C) (hH : 0 < H)
    (hp0 : 0 < p) (hp1 : 0 < 1 - p) (hlo : 1 / H ≤ p) (hhi : p ≤ 1 - 1 / H) :
    |neymanObjective y t p| ≤ 2 * C ^ 2 * H := by
  have hg := inv_le_of_clipped hp0 hp1 hH hlo hhi
  rw [neymanObjective_def, abs_of_nonneg (by positivity)]
  have h1 := mul_le_mul (sq_le_of_abs_le hy1) hg.1 (by positivity) (sq_nonneg C)
  have h0 := mul_le_mul (sq_le_of_abs_le hy0) hg.2 (by positivity) (sq_nonneg C)
  rw [mul_one_div] at h1 h0; linarith

private lemma stronglyMeasurable_neymanObjective {m : MeasurableSpace Ω} (y : ℕ → Bool → ℝ)
    (t : ℕ) {q : Ω → ℝ} (hq : StronglyMeasurable[m] q) :
    StronglyMeasurable[m] (fun ω ↦ neymanObjective y t (q ω)) := by
  simp_rw [neymanObjective_def]
  exact (stronglyMeasurable_const.div hq).add
    (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hq))

private lemma integral_finset_sum_fun {ι : Type*} {P : Measure Ω} (S : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ x ∈ S, Integrable (f x) P) :
    ∫ ω, ∑ x ∈ S, f x ω ∂P = ∑ x ∈ S, ∫ ω, f x ω ∂P := by
  classical
  have hboth : Integrable (fun ω ↦ ∑ x ∈ S, f x ω) P ∧
      ∫ ω, ∑ x ∈ S, f x ω ∂P = ∑ x ∈ S, ∫ ω, f x ω ∂P := by
    induction S using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
        obtain ⟨hint, heq⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
        have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
        refine ⟨?_, ?_⟩
        · have hadd : Integrable (fun ω ↦ f a ω + ∑ x ∈ s, f x ω) P := by
            simpa [Pi.add_def] using ha_int.add hint
          simp_rw [Finset.sum_insert ha]
          exact hadd
        · simp_rw [Finset.sum_insert ha]
          rw [integral_add ha_int hint, heq]
  exact hboth.2

private lemma inv_quad_bdd {y C a b A B : ℝ} (hy : |y| ≤ C)
    (ha0 : 0 < a) (hb0 : 0 < b) (hA : 0 ≤ A) (ha : 1 / a ≤ A) (hb : 1 / b ≤ B) :
    |y ^ 2 / (a * b ^ 2)| ≤ C ^ 2 * A * B ^ 2 := by
  rw [abs_of_nonneg (by positivity),
    show y ^ 2 / (a * b ^ 2) = y ^ 2 * (1 / a) * (1 / b) ^ 2 by
      field_simp [ne_of_gt ha0, ne_of_gt hb0]]
  exact mul_le_mul (mul_le_mul (sq_le_of_abs_le hy) ha (by positivity) (sq_nonneg C))
    (pow_le_pow_left₀ (by positivity) hb 2) (by positivity) (by positivity)

private lemma active_sum_reparam (a : ℕ → Fin d → Bool) (i : Fin d) (f : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, if a t i then f (groupPriorCount a t i) else 0) =
      ∑ k ∈ Finset.range (groupPriorCount a T i), f k := by
  induction T with
  | zero => simp [groupPriorCount]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hn : groupPriorCount a (n + 1) i =
          groupPriorCount a n i + (if a n i then 1 else 0) := by
        simp only [groupPriorCount, Finset.sum_range_succ]
      by_cases han : a n i = true
      · simp [han, hn, Finset.sum_range_succ]
      · have han_f : a n i = false := Bool.eq_false_iff.mpr han; simp [han_f, hn]

private lemma harmonic_sum_le_log_add_one (T : ℕ) :
    ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 1) ≤ Real.log ((T : ℝ) + 1) + 1 := by
  cases T with
  | zero => simp
  | succ m =>
      have hmain : ∀ n : ℕ,
          ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) + 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
            rw [Real.log_div (ne_of_gt hk1) (ne_of_gt hk2)] at hlog
            have hid : 1 - ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by
              field_simp [ne_of_gt hk2]; ring
            have hcast : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
            rw [hcast]
            linarith
      have hle : Real.log ((m : ℝ) + 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      linarith [hmain m]

private lemma neymanObjective_sub_le_strong {y : ℕ → Bool → ℝ} {c : ℝ}
    (hy_sq : ∀ t, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2)
    (t : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    neymanObjective y t p - neymanObjective y t q ≤
      neymanObjectiveDeriv y t p * (p - q) - c ^ 2 * (p - q) ^ 2 := by
  have hp1' := sub_pos.mpr hp1; have hq1' := sub_pos.mpr hq1
  have h1 : 1 / p - 1 / q - (-(1 / p ^ 2)) * (p - q) = -((p - q) ^ 2 / (p ^ 2 * q)) := by
    field_simp [ne_of_gt hp0, ne_of_gt hq0]; ring
  have h0 : 1 / (1 - p) - 1 / (1 - q) - (1 / (1 - p) ^ 2) * (p - q) =
      -((p - q) ^ 2 / ((1 - p) ^ 2 * (1 - q))) := by
    field_simp [ne_of_gt hp1', ne_of_gt hq1']; ring
  have hb1 : (p - q) ^ 2 ≤ (p - q) ^ 2 / (p ^ 2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have hp2q : p ^ 2 * q ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (p - q)]
  have hb0 : (p - q) ^ 2 ≤ (p - q) ^ 2 / ((1 - p) ^ 2 * (1 - q)) := by
    rw [le_div_iff₀ (by positivity)]
    have hp2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hp2q : (1 - p) ^ 2 * (1 - q) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (p - q)]
  rw [neymanObjective_def, neymanObjective_def, neymanObjectiveDeriv_def]
  have hy1 := sq_nonneg (y t true); have hy0 := sq_nonneg (y t false)
  have h_alg : (y t true ^ 2 / p + y t false ^ 2 / (1 - p)) -
      (y t true ^ 2 / q + y t false ^ 2 / (1 - q)) -
      (-(y t true ^ 2 / p ^ 2) + y t false ^ 2 / (1 - p) ^ 2) * (p - q) =
      y t true ^ 2 * (1 / p - 1 / q - (-(1 / p ^ 2)) * (p - q)) +
        y t false ^ 2 * (1 / (1 - p) - 1 / (1 - q) - (1 / (1 - p) ^ 2) * (p - q)) := by ring
  rw [h1, h0] at h_alg
  have hbound : y t true ^ 2 * ((p - q) ^ 2 / (p ^ 2 * q)) +
      y t false ^ 2 * ((p - q) ^ 2 / ((1 - p) ^ 2 * (1 - q))) ≥
      c ^ 2 * (p - q) ^ 2 := by
    have ht1 : y t true ^ 2 * (p - q) ^ 2 ≤ y t true ^ 2 * ((p - q) ^ 2 / (p ^ 2 * q)) :=
      mul_le_mul_of_nonneg_left hb1 hy1
    have ht0 : y t false ^ 2 * (p - q) ^ 2 ≤
        y t false ^ 2 * ((p - q) ^ 2 / ((1 - p) ^ 2 * (1 - q))) :=
      mul_le_mul_of_nonneg_left hb0 hy0
    have hsum : c ^ 2 * (p - q) ^ 2 ≤ (y t true ^ 2 + y t false ^ 2) * (p - q) ^ 2 :=
      mul_le_mul_of_nonneg_right (hy_sq t) (sq_nonneg (p - q))
    linarith
  linarith

private lemma integrable_sleepingExpertsRegret {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero d] {pEff : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P pEff Z) (a : ℕ → Fin d → Bool) {ℓ w : ℕ → Ω → Fin d → ℝ}
    (hℓ_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ t ω i))
    (hw_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ w t ω i))
    {B : ℕ → ℝ} (hB_nn : ∀ t, 0 ≤ B t) (hℓ_bdd : ∀ t ω i, |ℓ t ω i| ≤ B t)
    (hw_nn : ∀ t ω i, 0 ≤ w t ω i) (hw_sum_le : ∀ t ω, ∑ i : Fin d, w t ω i ≤ 1) (T : ℕ) :
    Integrable (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) P := by
  have hmeas_i : ∀ i : Fin d, StronglyMeasurable[ℱ T] (fun ω ↦ ∑ t ∈ Finset.range T,
      if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0) := fun i ↦
    Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ by
      by_cases hai : a t i = true
      · simp only [hai, ↓reduceIte]; have ht_le : t + 1 ≤ T :=
        Nat.succ_le_of_lt (Finset.mem_range.mp ht)
        exact ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          ((hℓ_meas t j).mono (ℱ.mono ht_le)).mul
            ((hw_meas t j).mono (ℱ.mono (le_trans (Nat.le_succ t) ht_le))))).sub
          ((hℓ_meas t i).mono (ℱ.mono ht_le))
      · simp only [hai]; exact stronglyMeasurable_const
  have hmeas_sup : StronglyMeasurable[ℱ T]
      (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) := by
    have heq : (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) =
        fun ω ↦ ⨆ i : Fin d, ∑ t ∈ Finset.range T,
          if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0 := by
      ext ω; rw [sleepingExpertsRegret_def]
      let f : Fin d → ℝ := fun i ↦ ∑ t ∈ Finset.range T,
        if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0
      exact le_antisymm
        (csSup_le (Set.range_nonempty _)
          (by rintro _ ⟨i, rfl⟩; exact le_ciSup (Finite.bddAbove_range f) i))
        (ciSup_le fun i ↦ le_csSup (Set.Finite.bddAbove (Set.finite_range f)) ⟨i, rfl⟩)
    rw [heq]; exact Measurable.stronglyMeasurable (Measurable.iSup fun i ↦ (hmeas_i i).measurable)
  have hdot_bdd : ∀ t ω, |∑ j : Fin d, ℓ t ω j * w t ω j| ≤ B t := fun t ω ↦ calc
    |∑ j : Fin d, ℓ t ω j * w t ω j|
      ≤ ∑ j : Fin d, |ℓ t ω j| * w t ω j := by
          simpa [abs_mul, abs_of_nonneg (hw_nn t ω _)] using
            Finset.abs_sum_le_sum_abs (fun j ↦ ℓ t ω j * w t ω j) Finset.univ
    _ ≤ ∑ j : Fin d, B t * w t ω j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hℓ_bdd t ω j) (hw_nn t ω j)
    _ ≤ B t := by
          rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left (hw_sum_le t ω) (hB_nn t)
  refine hD.integrable_of_bounded hmeas_sup (B := ∑ t ∈ Finset.range T, (2 * B t)) fun ω ↦ ?_
  rw [abs_le]; refine ⟨?_, ?_⟩
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero ‹NeZero d›.out⟩
    let f : Fin d → ℝ := fun i ↦ ∑ t ∈ Finset.range T,
      if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0
    have hge : f i₀ ≤ sSup (Set.range f) :=
      le_csSup (Set.Finite.bddAbove (Set.finite_range f)) ⟨i₀, rfl⟩
    rw [← sleepingExpertsRegret_def] at hge
    have hlb : -(∑ t ∈ Finset.range T, (2 * B t)) ≤ ∑ t ∈ Finset.range T,
        if a t i₀ then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i₀) else 0 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
      · linarith [(abs_le.mp (hdot_bdd t ω)).1, (abs_le.mp (hℓ_bdd t ω i₀)).2]
      · linarith [hB_nn t]
    linarith
  · rw [sleepingExpertsRegret_le_iff]; intro i; refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
    · linarith [(abs_le.mp (hdot_bdd t ω)).2, (abs_le.mp (hℓ_bdd t ω i)).1]
    · linarith [hB_nn t]

private lemma mgate_groupwise_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ t b, |y t b| ≤ C) (hy_sq : ∀ t, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2)
    {h hInv : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    (hh_right : ∀ v : ℝ, h 1 ≤ v → h (hInv v) = v) (hhInv_ge : ∀ v : ℝ, 1 ≤ hInv v)
    {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z)
    (hgp_meas : ∀ t j,
      StronglyMeasurable[ℱ t] (fun ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t j))
    {T : ℕ} (hT : 0 < T) (i : Fin d) {pStar : ℝ}
    (hpStar_lo : 1 / (1 + C / c) ≤ pStar) (hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c))
    (hp_sq_int : ∀ t ≤
      T, Integrable (fun ω ↦ (mgateGroupProb G x y c h (fun s ↦ Z s ω) t i - pStar) ^ 2) P)
    (hstep_int : ∀ t < T, Integrable (fun ω ↦
      if groupActiveIndicator G x t i then
        neymanObjective y t (mgateGroupProb G x y c h (fun s ↦ Z s ω) t i) -
          neymanObjective y t pStar
      else 0) P)
    {t : ℕ} (ht : t < T) :
    let a := groupActiveIndicator G x
    let p := fun s ω ↦ mgateGroupProb G x y c h (fun r ↦ Z r ω) s i
    let tStar : ℝ := hInv (1 + C / c)
    (∫ ω, (if a t i then neymanObjective y t (p t ω) - neymanObjective y t pStar else 0) ∂P) ≤
      (c ^ 2 * (groupPriorCount a t i : ℝ) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
        c ^ 2 * (groupPriorCount a (t + 1) i : ℝ) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) +
      (if a t i then
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((groupPriorCount a t i : ℝ) + 1)) +
          (if ((groupPriorCount a t i : ℝ) + 1) < tStar then
            2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar else 0) else 0) := by
  intro a p tStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hhT_gt2 : 2 < h (T : ℝ) := hh_gt2 (T : ℝ) hT_ge1; have hhT_pos : 0 < h (T : ℝ) := by linarith
  have htStar_ge1 : 1 ≤ tStar := hhInv_ge (1 + C / c)
  have hA_pos : 0 < 1 + C / c := by positivity
  have hpStar_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr hA_pos) hpStar_lo,
      lt_of_le_of_lt hpStar_hi (by linarith [one_div_pos.mpr hA_pos])⟩
  have hn_succ : groupPriorCount a (t + 1) i =
      groupPriorCount a t i + (if a t i then 1 else 0) := by
    simp only [groupPriorCount, Finset.sum_range_succ]
  by_cases hai : a t i = true
  · simp only [hai, ↓reduceIte]
    have hai_raw : groupActiveIndicator G x t i = true := hai
    set m : ℝ := (groupPriorCount a t i : ℝ) + 1
    have hm_ge1 : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) (groupPriorCount a t i)]
    have hm_pos : 0 < m := by linarith
    have hm_le_T : m ≤ (T : ℝ) := by
      have : groupPriorCount a t i + 1 ≤ T :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (groupPriorCount_le _ t i) ht)
      dsimp only [m]; exact_mod_cast this
    have hn_next_cast : (groupPriorCount a (t + 1) i : ℝ) = m := by rw [hn_succ, hai]; simp [m]
    have hm_act : (groupActiveCount (groupActiveIndicator G x) t i : ℝ) = m := by
      simp only [groupActiveCount_def, groupPriorCount, Finset.sum_range_succ, hai_raw,
        ↓reduceIte, Nat.cast_add, Nat.cast_one, a, m]
    have hhm_gt2 : 2 < h m := hh_gt2 m hm_ge1; have hhm_pos : 0 < h m := by linarith
    have hhm_le_hT : h m ≤ h (T : ℝ) := hh_mono.monotoneOn hm_ge1 hT_ge1 hm_le_T
    have hp_clip_m : ∀ ω, 1 / h m ≤ p t ω ∧ p t ω ≤ 1 - 1 / h m := fun ω ↦
      mgateGroupProb_clipped_at G x y c hh_gt2 hh_mono (fun s ↦ Z s ω) t i hm_ge1 (by linarith)
    have heff_clip_T : ∀ ω, 1 / h (T : ℝ) ≤ mgateDesign G x y c h (fun s ↦ Z s ω) t ∧
        mgateDesign G x y c h (fun s ↦ Z s ω) t ≤ 1 - 1 / h (T : ℝ) := fun ω ↦ by
      have hc_t := mgate_isClipped G x y c hh_gt2 hh_mono Z; rw [isClippedDesign_def] at hc_t
      have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hht_pos : 0 < h ((t : ℝ) + 1) := by have := hh_gt2 _ ht1; linarith
      have hinv := one_div_le_one_div_of_le hht_pos
        (hh_mono.monotoneOn ht1 hT_ge1 (by exact_mod_cast Nat.succ_le_of_lt ht))
      exact ⟨hinv.trans (hc_t t ω).1, (hc_t t ω).2.trans (by linarith)⟩
    set η : ℝ := 1 / (2 * c ^ 2 * m); set δ : ℝ := 1 / h m
    have hη_pos : 0 < η := by positivity
    have hδ_pos : 0 < δ := one_div_pos.mpr hhm_pos
    have hδ_le_half : δ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (le_of_lt hhm_gt2)
    set g : Ω → ℝ := fun ω ↦
      multigroupEstimatedGrad y (mgateDesign G x y c h (fun s ↦ Z s ω) t) (p t ω) (Z t ω) t
    have hp_next_eq : ∀ ω, p (t + 1) ω = mgateClip δ (p t ω - η * g ω) := fun ω ↦ by
      dsimp only [p]; rw [mgateGroupProb_succ]; dsimp only
      simp only [hai_raw, ↓reduceIte, hm_act]; rfl
    have hinv_e : ∀ ω, 1 / mgateDesign G x y c h (fun s ↦ Z s ω) t ≤ h (T : ℝ) ∧
        1 / (1 - mgateDesign G x y c h (fun s ↦ Z s ω) t) ≤ h (T : ℝ) := fun ω ↦
      inv_le_of_clipped (hD.prob_pos t ω) (hD.one_sub_prob_pos t ω) hhT_pos
        (heff_clip_T ω).1 (heff_clip_T ω).2
    have hinv_g : ∀ ω, 1 / p t ω ≤ h m ∧ 1 / (1 - p t ω) ≤ h m := fun ω ↦
      inv_le_of_clipped (lt_of_lt_of_le hδ_pos (hp_clip_m ω).1) (by linarith [(hp_clip_m ω).2])
        hhm_pos (hp_clip_m ω).1 (hp_clip_m ω).2
    have heff_m := hD.prob_stronglyMeasurable t; have hpg_m := hgp_meas t i
    have ha_g_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ -(y t true ^ 2 / (mgateDesign G x y c h (fun s ↦ Z s ω) t * p t ω ^ 2))) :=
      (stronglyMeasurable_const.div (heff_m.mul (hpg_m.pow 2))).neg
    have hb_g_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ y t false ^ 2 /
          ((1 - mgateDesign G x y c h (fun s ↦ Z s ω) t) * (1 - p t ω) ^ 2)) :=
      stronglyMeasurable_const.div
        ((stronglyMeasurable_const.sub heff_m).mul ((stronglyMeasurable_const.sub hpg_m).pow 2))
    have ha_g_bdd : ∀ ω,
        |-(y t true ^ 2 / (mgateDesign G x y c h (fun s ↦ Z s ω) t * p t ω ^ 2))| ≤
        C ^ 2 * h (T : ℝ) * h m ^ 2 := fun ω ↦ by
      rw [abs_neg]; exact inv_quad_bdd (hy_bdd t true) (hD.prob_pos t ω)
        (lt_of_lt_of_le hδ_pos (hp_clip_m ω).1) (le_of_lt hhT_pos)
        (hinv_e ω).1 (hinv_g ω).1
    have hb_g_bdd : ∀ ω,
        |y t false ^ 2 / ((1 - mgateDesign G x y c h (fun s ↦ Z s ω) t) * (1 - p t ω) ^ 2)| ≤
        C ^ 2 * h (T : ℝ) * h m ^ 2 := fun ω ↦ inv_quad_bdd (hy_bdd t false)
      (hD.one_sub_prob_pos t ω) (by linarith [(hp_clip_m ω).2])
      (le_of_lt hhT_pos) (hinv_e ω).2 (hinv_g ω).2
    have hg_m : StronglyMeasurable[ℱ (t + 1)] g := by
      simp_rw [g, multigroupEstimatedGrad_def]
      exact StronglyMeasurable.ite (hD.treatment_measurable t (measurableSet_singleton true))
        (ha_g_m.mono (ℱ.mono (Nat.le_succ t))) (hb_g_m.mono (ℱ.mono (Nat.le_succ t)))
    have hg_bdd : ∀ ω, |g ω| ≤ C ^ 2 * h (T : ℝ) * h m ^ 2 := fun ω ↦ by
      dsimp only [g]; rw [multigroupEstimatedGrad_def]; split_ifs
      · exact ha_g_bdd ω
      · exact hb_g_bdd ω
    have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P :=
      hD.integrable_of_bounded (hg_m.pow 2) (B := (C ^ 2 * h (T : ℝ) * h m ^ 2) ^ 2) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd ω) 2
    have hg_abs_int : Integrable (fun ω ↦ |g ω|) P :=
      hD.integrable_of_bounded hg_m.norm (B := C ^ 2 * h (T : ℝ) * h m ^ 2) fun ω ↦ by
        simpa [abs_abs] using hg_bdd ω
    have hg_diff_int : Integrable (fun ω ↦ g ω * (p t ω - pStar)) P :=
      hD.integrable_of_bounded
        (hg_m.mul (((hgp_meas t i).sub stronglyMeasurable_const).mono (ℱ.mono (Nat.le_succ t))))
        (B := C ^ 2 * h (T : ℝ) * h m ^ 2) fun ω ↦ by
          rw [abs_mul]; have h1 : |p t ω - pStar| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hδ_pos, (hp_clip_m ω).1, (hp_clip_m ω).2,
              (Set.mem_Ioo.mp hpStar_Ioo).1, (Set.mem_Ioo.mp hpStar_Ioo).2]
          simpa using mul_le_mul (hg_bdd ω) h1 (abs_nonneg _) (by positivity)
    obtain ⟨hce_g, hce_abs, hce_sq⟩ := hD.condExp_multigroupEstimatedGrad_moments
      (le_of_lt hC) (hy_bdd t true) (hy_bdd t false) (t := t) (hgp_meas t i)
      (fun ω ↦ lt_of_lt_of_le hδ_pos (hp_clip_m ω).1) (fun ω ↦ by linarith [(hp_clip_m ω).2])
      hhm_pos hhT_pos hhm_le_hT heff_clip_T hp_clip_m
    have hg_unb : ∫ ω, g ω * (p t ω - pStar) ∂P =
        ∫ ω, neymanObjectiveDeriv y t (p t ω) * (p t ω - pStar) ∂P := by
      have hcomm : (fun ω ↦ g ω * (p t ω - pStar)) = (fun ω ↦ p t ω - pStar) * g := by
        ext ω; simp [mul_comm]
      rw [hcomm, ← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        ((hgp_meas t i).sub stronglyMeasurable_const) (hcomm ▸ hg_diff_int)
        (hD.integrable_of_bounded hg_m hg_bdd), hce_g] with ω h1 h2
      have h1' : P[(fun ω ↦ p t ω - pStar) * g | ℱ t] ω = (p t ω - pStar) * P[g | ℱ t] ω := h1
      dsimp only [p] at h1' ⊢; rw [h1', h2]; ring
    have hg_abs_le : ∫ ω, |g ω| ∂P ≤ 2 * C ^ 2 * h m * h (T : ℝ) := by
      rw [← integral_condExp (ℱ.le t)]
      exact (integral_mono_ae integrable_condExp (integrable_const _) hce_abs).trans
        (by rw [integral_const]; simp)
    have hg_sq_le : ∫ ω, g ω ^ 2 ∂P ≤ 2 * C ^ 4 * h m ^ 4 * h (T : ℝ) := by
      rw [← integral_condExp (ℱ.le t)]
      exact (integral_mono_ae integrable_condExp (integrable_const _) hce_sq).trans
        (by rw [integral_const]; simp)
    set tEff : ℝ := if 1 + C / c ≤ h 1 then 1 else tStar
    have htEff_ge1 : 1 ≤ tEff := by
      dsimp only [tEff]; split_ifs
      · exact le_rfl
      · exact htStar_ge1
    have htEff_le : tEff ≤ tStar := by
      dsimp only [tEff]; split_ifs
      · exact htStar_ge1
      · exact le_rfl
    have h_in_impl : m ≥ tEff → pStar ∈ Set.Icc δ (1 - δ) := fun hm_ge ↦ by
      have hh_ge : 1 + C / c ≤ h m := by
        dsimp only [tEff] at hm_ge; split_ifs at hm_ge with hA_h1
        · exact hA_h1.trans
            (hh_mono.monotoneOn (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) hm_ge1 hm_ge1)
        · push Not at hA_h1; rw [← hh_right (1 + C / c) (le_of_lt hA_h1)]
          exact hh_mono.monotoneOn htStar_ge1 hm_ge1 hm_ge
      have hinv_le := one_div_le_one_div_of_le hA_pos hh_ge
      exact ⟨hinv_le.trans hpStar_lo, hpStar_hi.trans (by linarith)⟩
    have hproj_pt : ∀ ω, c ^ 2 * m * (p (t + 1) ω - pStar) ^ 2 ≤
        c ^ 2 * m * (p t ω - pStar) ^ 2 - g ω * (p t ω - pStar) + (η / 2) * g ω ^ 2 +
          (if m < tEff then 2 * c ^ 2 * m * δ + |g ω| else 0) := fun ω ↦ by
      have hproj := mgateClip_sub_sq_le (p := p t ω) (g := g ω) (le_of_lt hδ_pos) hδ_le_half
        (le_of_lt (Set.mem_Ioo.mp hpStar_Ioo).1) (le_of_lt (Set.mem_Ioo.mp hpStar_Ioo).2)
        (le_of_lt hη_pos)
      rw [← hp_next_eq ω] at hproj
      have hbdry_pt :
          (if pStar ∈ Set.Icc δ (1 - δ) then (0 : ℝ) else 2 * δ + 2 * η * |g ω|) ≤
          if m < tEff then 2 * δ + 2 * η * |g ω| else 0 := by
        by_cases hmt : m < tEff
        · simp only [hmt, ↓reduceIte]; split_ifs
          · have := abs_nonneg (g ω); positivity
          · exact le_rfl
        · push Not at hmt; simp [not_lt.mpr hmt, h_in_impl hmt]
      have hproj' : (p (t + 1) ω - pStar) ^ 2 ≤
          (p t ω - pStar) ^ 2 - 2 * η * g ω * (p t ω - pStar) + η ^ 2 * g ω ^ 2 +
            (if m < tEff then 2 * δ + 2 * η * |g ω| else 0) := by linarith [hproj, hbdry_pt]
      have hmul := mul_le_mul_of_nonneg_left hproj' (show 0 ≤ c ^ 2 * m by positivity)
      have hid1 : c ^ 2 * m * (2 * η) = 1 := by
        dsimp only [η]; field_simp [ne_of_gt hc, ne_of_gt hm_pos]
      have hid2 : c ^ 2 * m * η ^ 2 = η / 2 := by
        dsimp only [η]; field_simp [ne_of_gt hc, ne_of_gt hm_pos]
      have hsplit_ite : c ^ 2 * m * (if m < tEff then 2 * δ + 2 * η * |g ω| else 0) =
          if m < tEff then 2 * c ^ 2 * m * δ + |g ω| else 0 := by
        by_cases hmt : m < tEff <;> simp only [hmt, ↓reduceIte, mul_zero]
        linear_combination |g ω| * hid1
      linear_combination hmul - (g ω * (p t ω - pStar)) * hid1 + g ω ^ 2 * hid2 + hsplit_ite
    have hsc_pt : ∀ ω, neymanObjective y t (p t ω) - neymanObjective y t pStar ≤
        neymanObjectiveDeriv y t (p t ω) * (p t ω - pStar) - c ^ 2 * (p t ω - pStar) ^ 2 :=
      fun ω ↦ neymanObjective_sub_le_strong hy_sq t
        (lt_of_lt_of_le hδ_pos (hp_clip_m ω).1) (by linarith [(hp_clip_m ω).2])
        (Set.mem_Ioo.mp hpStar_Ioo).1 (Set.mem_Ioo.mp hpStar_Ioo).2
    have hderiv_int :
        Integrable (fun ω ↦ neymanObjectiveDeriv y t (p t ω) * (p t ω - pStar)) P := by
      have hdm : StronglyMeasurable[ℱ t] (fun ω ↦ neymanObjectiveDeriv y t (p t ω)) := by
        simp_rw [neymanObjectiveDeriv_def]
        exact (stronglyMeasurable_const.div (hgp_meas t i |>.pow 2)).neg.add
          (stronglyMeasurable_const.div ((stronglyMeasurable_const.sub (hgp_meas t i)).pow 2))
      exact hD.integrable_of_bounded (hdm.mul ((hgp_meas t i).sub stronglyMeasurable_const))
        (B := 2 * C ^ 2 * h m ^ 2) fun ω ↦ by
          rw [abs_mul]; have h1 : |p t ω - pStar| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hδ_pos, (hp_clip_m ω).1, (hp_clip_m ω).2,
              (Set.mem_Ioo.mp hpStar_Ioo).1, (Set.mem_Ioo.mp hpStar_Ioo).2]
          have hdb : |neymanObjectiveDeriv y t (p t ω)| ≤ 2 * C ^ 2 * h m ^ 2 := by
            rw [neymanObjectiveDeriv_def]
            have hg0 := lt_of_lt_of_le hδ_pos (hp_clip_m ω).1
            have hg1 : 0 < 1 - p t ω := by linarith [(hp_clip_m ω).2]
            calc |-(y t true ^ 2 / p t ω ^ 2) + y t false ^ 2 / (1 - p t ω) ^ 2|
                ≤ |-(y t true ^ 2 / p t ω ^ 2)| + |y t false ^ 2 / (1 - p t ω) ^ 2| :=
                  abs_add_le _ _
              _ = y t true ^ 2 * (1 / p t ω) ^ 2 + y t false ^ 2 * (1 / (1 - p t ω)) ^ 2 := by
                  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                  field_simp [ne_of_gt hg0, ne_of_gt hg1]
              _ ≤ C ^ 2 * h m ^ 2 + C ^ 2 * h m ^ 2 := add_le_add
                  (mul_le_mul (sq_le_of_abs_le (hy_bdd t true))
                    (pow_le_pow_left₀ (by positivity) (hinv_g ω).1 2) (by positivity) (sq_nonneg C))
                  (mul_le_mul (sq_le_of_abs_le (hy_bdd t false))
                    (pow_le_pow_left₀ (by positivity) (hinv_g ω).2 2) (by positivity) (sq_nonneg C))
              _ = 2 * C ^ 2 * h m ^ 2 := by ring
          simpa using mul_le_mul hdb h1 (abs_nonneg _) (by positivity)
    have hbdry_int :
        Integrable (fun ω ↦ if m < tEff then 2 * c ^ 2 * m * δ + |g ω| else 0) P := by
      by_cases hmt : m < tEff
      · simp only [hmt, ↓reduceIte]; exact (integrable_const _).add hg_abs_int
      · simp only [hmt, ↓reduceIte]; exact integrable_zero _ _ _
    have hstep_obj := hstep_int t ht; simp only [hai_raw, ↓reduceIte] at hstep_obj
    have hint1 : Integrable (fun ω ↦ c ^ 2 * m * (p t ω - pStar) ^ 2 - g ω * (p t ω - pStar)) P :=
      ((hp_sq_int t (le_of_lt ht)).const_mul (c ^ 2 * m)).sub hg_diff_int
    have hint2 : Integrable (fun ω ↦
        (η / 2) * g ω ^ 2 + (if m < tEff then 2 * c ^ 2 * m * δ + |g ω| else 0)) P :=
      (hg_sq_int.const_mul (η / 2)).add hbdry_int
    have hint_proj := integral_mono
      ((hp_sq_int (t + 1) (Nat.succ_le_of_lt ht)).const_mul (c ^ 2 * m)) (hint1.add hint2)
      (fun ω ↦ by dsimp only [Pi.add_apply]; linarith [hproj_pt ω])
    have hint_sc := integral_mono hstep_obj
      (hderiv_int.sub ((hp_sq_int t (le_of_lt ht)).const_mul (c ^ 2)))
      (fun ω ↦ by dsimp only [Pi.sub_apply]; exact hsc_pt ω)
    simp only [Pi.add_apply, Pi.sub_apply] at hint_proj hint_sc
    rw [integral_const_mul, integral_add hint1 hint2,
      integral_sub ((hp_sq_int t (le_of_lt ht)).const_mul (c ^ 2 * m)) hg_diff_int,
      integral_add (hg_sq_int.const_mul (η / 2)) hbdry_int,
      integral_const_mul, integral_const_mul, hg_unb] at hint_proj
    rw [integral_sub hderiv_int ((hp_sq_int t (le_of_lt ht)).const_mul (c ^ 2)),
      integral_const_mul] at hint_sc
    have hquad_term :
        (η / 2) * ∫ ω, g ω ^ 2 ∂P ≤ (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / m) := by
      have hm4 : h m ^ 4 ≤ h (T : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hhm_pos) hhm_le_hT 4
      have h1 := mul_le_mul_of_nonneg_left hg_sq_le (by positivity : 0 ≤ η / 2)
      have h2 : (η / 2) * (2 * C ^ 4 * h m ^ 4 * h (T : ℝ)) ≤
          (η / 2) * (2 * C ^ 4 * h (T : ℝ) ^ 4 * h (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm4 (by positivity)) (le_of_lt hhT_pos)) (by positivity)
      have h3 : (η / 2) * (2 * C ^ 4 * h (T : ℝ) ^ 4 * h (T : ℝ)) =
          (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / m) := by
        dsimp only [η]; field_simp [ne_of_gt hc, ne_of_gt hm_pos]
      linarith
    have hbdry_term : (∫ ω, (if m < tEff then 2 * c ^ 2 * m * δ + |g ω| else 0) ∂P) ≤
        if m < tStar then 2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar else 0 := by
      by_cases hmt : m < tEff
      · have hmt_s : m < tStar := lt_of_lt_of_le hmt htEff_le
        simp only [hmt, hmt_s, ↓reduceIte]
        rw [integral_add (integrable_const _) hg_abs_int, integral_const]
        simp only [probReal_univ, one_smul]
        have hnot_A : ¬(1 + C / c ≤ h 1) := fun hA_h1 ↦ by
          dsimp only [tEff] at hmt; simp only [hA_h1, ↓reduceIte] at hmt; linarith
        push Not at hnot_A
        have hhm_le_A : h m ≤ 1 + C / c := by
          rw [← hh_right (1 + C / c) (le_of_lt hnot_A)]
          exact hh_mono.monotoneOn hm_ge1 htStar_ge1 (le_of_lt hmt_s)
        have hδ_term : 2 * c ^ 2 * m * δ ≤ 2 * c ^ 2 * tStar := by
          have hδ_le1 : δ ≤ 1 := (div_le_one hhm_pos).mpr (by linarith)
          have hmδ : m * δ ≤ tStar := by nlinarith
          have h2c : 0 ≤ 2 * c ^ 2 := by positivity
          calc 2 * c ^ 2 * m * δ = (2 * c ^ 2) * (m * δ) := by ring
            _ ≤ (2 * c ^ 2) * tStar := mul_le_mul_of_nonneg_left hmδ h2c
            _ = 2 * c ^ 2 * tStar := by ring
        have hg_term : 2 * C ^ 2 * h m * h (T : ℝ) ≤ 2 * C ^ 2 * (1 + C / c) * h (T : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhm_le_A (by positivity))
            (le_of_lt hhT_pos)
        linarith
      · simp only [hmt, ↓reduceIte, integral_zero]
        split_ifs
        · positivity
        · exact le_rfl
    rw [hn_next_cast]; have hpot_id : c ^ 2 * (groupPriorCount a t i : ℝ) *
        ∫ ω, (p t ω - pStar) ^ 2 ∂P =
        c ^ 2 * m * ∫ ω, (p t ω - pStar) ^ 2 ∂P - c ^ 2 * ∫ ω, (p t ω - pStar) ^ 2 ∂P := by
      dsimp only [m]; ring
    linarith
  · have hai_f : a t i = false := Bool.eq_false_iff.mpr hai
    have hai_raw : groupActiveIndicator G x t i = false := hai_f
    have hn_eq : groupPriorCount a (t + 1) i = groupPriorCount a t i := by
      rw [hn_succ, hai_f]; simp
    have hp_eq : ∀ ω, p (t + 1) ω = p t ω := fun ω ↦ by
      dsimp only [p]; rw [mgateGroupProb_succ]; simp [hai_raw]
    simp [hai_f, hn_eq, hp_eq]

/-- Groupwise $\mathrm{ClipOGD}^{\mathrm{SC}}$ expected regret bound inside MGATE. -/
theorem mgate_groupwise_regret_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ t b, |y t b| ≤ C) (hy_sq : ∀ t, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2)
    {h hInv : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    (hh_right : ∀ v : ℝ, h 1 ≤ v → h (hInv v) = v) (hhInv_ge : ∀ v : ℝ, 1 ≤ hInv v)
    {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z)
    (T : ℕ) (hT : 0 < T) (i : Fin d)
    (hgroup_avg : ∀ b : Bool,
      c ^ 2 * (∑ t ∈ Finset.range T, if groupActiveIndicator G x t i then (1 : ℝ) else 0) ≤
        ∑ t ∈ Finset.range T, if groupActiveIndicator G x t i then y t b ^ 2 else 0) :
    let tStar : ℝ := hInv (1 + C / c)
    groupConditionalNeymanRegret P (G i) x y
        (fun t ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i) T ≤
      (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
  classical
  intro tStar
  have hgp_meas : ∀ t j,
      StronglyMeasurable[ℱ t] (fun ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t j) :=
    mgateGroupProb_stronglyMeasurable G x y c h hD.treatment_measurable
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hhT_gt2 : 2 < h (T : ℝ) := hh_gt2 (T : ℝ) hT_ge1; have hhT_pos : 0 < h (T : ℝ) := by linarith
  have htStar_ge1 : 1 ≤ tStar := hhInv_ge (1 + C / c)
  have hA_pos : 0 < 1 + C / c := by positivity
  set a := groupActiveIndicator G x
  set p := fun t ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i
  set N := groupPriorCount a T i
  have hRHS_nn : 0 ≤ (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
      2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
    have : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith); positivity
  by_cases hN : N = 0
  · have hzero : ∀ ω, groupSubsequenceRegret (G i) x y (fun t ↦ p t ω) T = 0 := fun ω ↦ by
      have hsum0 : ∀ r : ℝ, (∑ t ∈ Finset.range T,
          (G i).indicator (fun _ ↦ neymanObjective y t (p t ω) - neymanObjective y t r) (x t)) =
          0 := fun r ↦ Finset.sum_eq_zero fun t ht ↦ by
        have hnot : x t ∉ G i := fun hx ↦ by
          have hat : a t i = true := (groupActiveIndicator_eq_true G x t i).mpr hx
          have hle := Finset.single_le_sum (f := fun s ↦ if a s i then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) ht
          have hN0 : ∑ s ∈ Finset.range T, (if a s i then 1 else 0) = 0 := hN
          rw [hN0] at hle; simp [hat] at hle
        exact Set.indicator_of_notMem hnot _
      have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
      rw [groupSubsequenceRegret_def]; simp_rw [hsum0]; simp [hne.image_const]
    rw [groupConditionalNeymanRegret_def]; simp [hzero, hRHS_nn]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_eq : (∑ t ∈ Finset.range T, if x t ∈ G i then (1 : ℝ) else 0) = (N : ℝ) := by
      simp only [N, groupPriorCount, a, groupActiveIndicator_def, decide_eq_true_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp
    have hga_eq : ∀ b : Bool,
        c ^ 2 * (∑ t ∈ Finset.range T, if x t ∈ G i then (1 : ℝ) else 0) ≤
          ∑ t ∈ Finset.range T, if x t ∈ G i then y t b ^ 2 else 0 := fun b ↦ by
      have h1 := hgroup_avg b
      have hl : (∑ t ∈ Finset.range T, if groupActiveIndicator G x t i then (1 : ℝ) else 0) =
          ∑ t ∈ Finset.range T, if x t ∈ G i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases hx : x t ∈ G i
          · simp [(groupActiveIndicator_eq_true G x t i).mpr hx, hx]
          · simp [(groupActiveIndicator_eq_false G x t i).mpr hx, hx]
      have hr : (∑ t ∈ Finset.range T, if groupActiveIndicator G x t i then y t b ^ 2 else 0) =
          ∑ t ∈ Finset.range T, if x t ∈ G i then y t b ^ 2 else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases hx : x t ∈ G i
          · simp [(groupActiveIndicator_eq_true G x t i).mpr hx, hx]
          · simp [(groupActiveIndicator_eq_false G x t i).mpr hx, hx]
      rw [← hl, ← hr]; exact h1
    set S1 := (1 / (N : ℝ)) * ∑ t ∈ Finset.range T, if x t ∈ G i then y t true ^ 2 else 0
    set S0 := (1 / (N : ℝ)) * ∑ t ∈ Finset.range T, if x t ∈ G i then y t false ^ 2 else 0
    have hS1_ge : c ^ 2 ≤ S1 := by
      have := hga_eq true; rw [hN_eq] at this; dsimp only [S1]
      rw [one_div_mul_eq_div, le_div_iff₀ hN_cast_pos]; linarith
    have hS0_ge : c ^ 2 ≤ S0 := by
      have := hga_eq false; rw [hN_eq] at this; dsimp only [S0]
      rw [one_div_mul_eq_div, le_div_iff₀ hN_cast_pos]; linarith
    have hS1_le : S1 ≤ C ^ 2 := by
      dsimp only [S1]; rw [one_div_mul_eq_div, div_le_iff₀ hN_cast_pos, ← hN_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs
      · simpa using sq_le_of_abs_le (hy_bdd t true)
      · simp
    have hS0_le : S0 ≤ C ^ 2 := by
      dsimp only [S0]; rw [one_div_mul_eq_div, div_le_iff₀ hN_cast_pos, ← hN_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs
      · simpa using sq_le_of_abs_le (hy_bdd t false)
      · simp
    set s1 := Real.sqrt S1; set s0 := Real.sqrt S0
    have hs1_ge : c ≤ s1 := (Real.sqrt_sq (le_of_lt hc)).symm ▸ Real.sqrt_le_sqrt hS1_ge
    have hs0_ge : c ≤ s0 := (Real.sqrt_sq (le_of_lt hc)).symm ▸ Real.sqrt_le_sqrt hS0_ge
    have hs1_le : s1 ≤ C := (Real.sqrt_le_sqrt hS1_le).trans (le_of_eq (Real.sqrt_sq (le_of_lt hC)))
    have hs0_le : s0 ≤ C := (Real.sqrt_le_sqrt hS0_le).trans (le_of_eq (Real.sqrt_sq (le_of_lt hC)))
    have hs_pos : 0 < s1 + s0 := by linarith
    set pStar := s1 / (s1 + s0)
    have hpStar_lo : 1 / (1 + C / c) ≤ pStar := by
      have hA_eq : 1 / (1 + C / c) = c / (c + C) := by field_simp [ne_of_gt hc]
      rw [hA_eq, div_le_div_iff₀ (by linarith) hs_pos]; nlinarith
    have hpStar_hi : pStar ≤ 1 - 1 / (1 + C / c) := by
      have h1A : 1 - 1 / (1 + C / c) = C / (c + C) := by field_simp [ne_of_gt hc]; ring
      have h1p : 1 - pStar = s0 / (s1 + s0) := by
        dsimp only [pStar]; field_simp [ne_of_gt hs_pos]; ring
      rw [h1A, div_le_div_iff₀ hs_pos (by linarith)]; nlinarith
    have hpStar_Ioo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (one_div_pos.mpr hA_pos) hpStar_lo,
        lt_of_le_of_lt hpStar_hi (by linarith [one_div_pos.mpr hA_pos])⟩
    have hopt_le : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t pStar else 0) ≤
          ∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t q else 0 := fun q hq ↦ by
      have hq0 := (Set.mem_Ioo.mp hq).1; have hq1 := sub_pos.mpr (Set.mem_Ioo.mp hq).2
      have hsum_q : ∀ r : ℝ, r ≠ 0 → 1 - r ≠ 0 →
          (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t r else 0) =
            (N : ℝ) * (s1 ^ 2 / r + s0 ^ 2 / (1 - r)) := fun r hr0 hr1 ↦ by
        rw [Real.sq_sqrt (le_trans (sq_nonneg c) hS1_ge),
          Real.sq_sqrt (le_trans (sq_nonneg c) hS0_ge)]
        simp_rw [neymanObjective_def]; simp only [S1, S0]
        have hsplit : (∑ t ∈ Finset.range T,
            if x t ∈ G i then y t true ^ 2 / r + y t false ^ 2 / (1 - r) else 0) =
            (∑ t ∈ Finset.range T, if x t ∈ G i then y t true ^ 2 else 0) / r +
              (∑ t ∈ Finset.range T, if x t ∈ G i then y t false ^ 2 else 0) / (1 - r) := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
        rw [hsplit, one_div_mul_eq_div, one_div_mul_eq_div]
        field_simp [ne_of_gt hN_cast_pos, hr0, hr1]
      have h1p : 1 - pStar = s0 / (s1 + s0) := by
        dsimp only [pStar]; field_simp [ne_of_gt hs_pos]; ring
      rw [hsum_q pStar (ne_of_gt (Set.mem_Ioo.mp hpStar_Ioo).1)
          (ne_of_gt (sub_pos.mpr (Set.mem_Ioo.mp hpStar_Ioo).2)),
        hsum_q q (ne_of_gt hq0) (ne_of_gt hq1)]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN_cast_pos)
      have heq_opt : s1 ^ 2 / pStar + s0 ^ 2 / (1 - pStar) = (s1 + s0) ^ 2 := by
        dsimp only [pStar]; rw [h1p]; field_simp [ne_of_gt hs_pos,
          ne_of_gt (lt_of_lt_of_le hc hs1_ge), ne_of_gt (lt_of_lt_of_le hc hs0_ge)]
      have hdiff : s1 ^ 2 / q + s0 ^ 2 / (1 - q) - (s1 + s0) ^ 2 =
          (s1 * (1 - q) - s0 * q) ^ 2 / (q * (1 - q)) := by
        field_simp [ne_of_gt hq0, ne_of_gt hq1]; ring
      have hnn : 0 ≤ (s1 * (1 - q) - s0 * q) ^ 2 / (q * (1 - q)) := by positivity
      linarith
    have hreg_eq : ∀ ω, groupSubsequenceRegret (G i) x y (fun t ↦ p t ω) T =
        ∑ t ∈ Finset.range T,
          if a t i then neymanObjective y t (p t ω) - neymanObjective y t pStar else 0 := fun ω ↦
      le_antisymm (groupSubsequenceRegret_le fun q hq ↦ by
        have hsub : ∀ r : ℝ, (∑ t ∈ Finset.range T,
            (G i).indicator (fun _ ↦ neymanObjective y t (p t ω) - neymanObjective y t r) (x t)) =
            (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t (p t ω) else 0) -
              (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t r else 0) := fun r ↦ by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hx : x t ∈ G i <;> simp [hx]
        have hsub2 : (∑ t ∈ Finset.range T,
            if a t i then neymanObjective y t (p t ω) - neymanObjective y t pStar else 0) =
            (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t (p t ω) else 0) -
              (∑ t ∈ Finset.range T, if x t ∈ G i then neymanObjective y t pStar else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hx : x t ∈ G i
          · simp [a, (groupActiveIndicator_eq_true G x t i).mpr hx, hx]
          · simp [a, (groupActiveIndicator_eq_false G x t i).mpr hx, hx]
        rw [hsub q, hsub2]; linarith [hopt_le q hq])
        (by
          have hle := le_groupSubsequenceRegret (G i) x y (fun t ↦ p t ω) T hpStar_Ioo
          have heq_ind : (∑ t ∈ Finset.range T,
              (G i).indicator
                (fun _ ↦ neymanObjective y t (p t ω) - neymanObjective y t pStar) (x t)) =
              ∑ t ∈ Finset.range T,
                if a t i then neymanObjective y t (p t ω) - neymanObjective y t pStar else 0 :=
            Finset.sum_congr rfl fun t _ ↦ by
              by_cases hx : x t ∈ G i
              · simp [a, (groupActiveIndicator_eq_true G x t i).mpr hx, hx]
              · simp [a, (groupActiveIndicator_eq_false G x t i).mpr hx, hx]
          linarith)
    have hclip_T_all : ∀ t ≤ T, ∀ ω,
        1 / h (T : ℝ) ≤ p t ω ∧ p t ω ≤ 1 - 1 / h (T : ℝ) := fun t ht ω ↦
      mgateGroupProb_clipped_at G x y c hh_gt2 hh_mono (fun s ↦ Z s ω) t i hT_ge1
        (le_trans (Nat.cast_le.mpr (groupPriorCount_le _ t i)) (Nat.cast_le.mpr ht))
    have hp_sq_int : ∀ t ≤ T, Integrable (fun ω ↦ (p t ω - pStar) ^ 2) P := fun t ht ↦
      hD.integrable_of_bounded (((hgp_meas t i).sub stronglyMeasurable_const).pow 2)
        (B := 1) fun ω ↦ by
          have hinv0 : 0 < 1 / h (T : ℝ) := one_div_pos.mpr hhT_pos
          have h1 : |p t ω - pStar| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hclip_T_all t ht ω).1, (hclip_T_all t ht ω).2,
              (Set.mem_Ioo.mp hpStar_Ioo).1, (Set.mem_Ioo.mp hpStar_Ioo).2]
          simpa [abs_pow] using sq_le_of_abs_le h1
    have hstep_int : ∀ t < T, Integrable (fun ω ↦
        if a t i then neymanObjective y t (p t ω) - neymanObjective y t pStar else 0) P :=
      fun t ht ↦ by
        by_cases hai : a t i = true
        · simp only [hai, ↓reduceIte]
          refine (hD.integrable_of_bounded (stronglyMeasurable_neymanObjective y t (hgp_meas t i))
            (B := 2 * C ^ 2 * h (T : ℝ)) fun ω ↦ ?_).sub (integrable_const _)
          have hinv0 : 0 < 1 / h (T : ℝ) := one_div_pos.mpr hhT_pos
          exact abs_neymanObjective_le (hy_bdd t true) (hy_bdd t false) hhT_pos
            (lt_of_lt_of_le hinv0 (hclip_T_all t (le_of_lt ht) ω).1)
            (by linarith [(hclip_T_all t (le_of_lt ht) ω).2])
            (hclip_T_all t (le_of_lt ht) ω).1 (hclip_T_all t (le_of_lt ht) ω).2
        · simp only [hai]; exact integrable_zero _ _ _
    have hsum_le := Finset.sum_le_sum fun t ht ↦
      mgate_groupwise_step_le hc hcC hy_bdd hy_sq hh_gt2 hh_mono hh_right hhInv_ge
        hD hgp_meas hT i hpStar_lo hpStar_hi hp_sq_int hstep_int (Finset.mem_range.mp ht)
    dsimp only at hsum_le
    rw [← integral_finset_sum_fun (Finset.range T) _ fun t ht ↦
        hstep_int t (Finset.mem_range.mp ht), Finset.sum_add_distrib] at hsum_le
    have htele : ∑ t ∈ Finset.range T,
        (c ^ 2 * (groupPriorCount a t i : ℝ) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
          c ^ 2 * (groupPriorCount a (t + 1) i : ℝ) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) ≤ 0 := by
      have hneg := Finset.sum_range_sub
        (fun t ↦ c ^ 2 * (groupPriorCount a t i : ℝ) * ∫ ω, (p t ω - pStar) ^ 2 ∂P) T
      have hsub : ∑ t ∈ Finset.range T,
          (c ^ 2 * (groupPriorCount a t i : ℝ) * ∫ ω, (p t ω - pStar) ^ 2 ∂P -
            c ^ 2 * (groupPriorCount a (t + 1) i : ℝ) * ∫ ω, (p (t + 1) ω - pStar) ^ 2 ∂P) =
          -(c ^ 2 * (groupPriorCount a T i : ℝ) * ∫ ω, (p T ω - pStar) ^ 2 ∂P -
            c ^ 2 * (groupPriorCount a 0 i : ℝ) * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P) := by
        rw [← hneg, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      have h0 : groupPriorCount a 0 i = 0 := by simp [groupPriorCount]
      rw [hsub, h0]; simp only [CharP.cast_eq_zero, mul_zero, zero_mul, sub_zero]
      have : 0 ≤ ∫ ω, (p T ω - pStar) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have : 0 ≤ c ^ 2 * (groupPriorCount a T i : ℝ) * ∫ ω, (p T ω - pStar) ^ 2 ∂P := by positivity
      linarith
    have hrem : ∑ t ∈ Finset.range T, (if a t i then
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (1 / ((groupPriorCount a t i : ℝ) + 1)) +
          (if ((groupPriorCount a t i : ℝ) + 1) < tStar then
            2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar else 0) else 0) ≤
        (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
          2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
      rw [active_sum_reparam a i (fun k ↦ (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 *
          (1 / ((k : ℝ) + 1)) +
        (if ((k : ℝ) + 1) < tStar then
          2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar else 0)) T,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hharm : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ≤ Real.log ((T : ℝ) + 1) + 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (groupPriorCount_le a T i))
          fun _ _ _ ↦ by positivity).trans (harmonic_sum_le_log_add_one T)
      have hbdry : ∑ k ∈ Finset.range N,
          (if ((k : ℝ) + 1) < tStar then
            2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar else 0) ≤
          2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
        set K := 2 * C ^ 2 * (1 + C / c) * h (T : ℝ) + 2 * c ^ 2 * tStar
        have hK_nn : 0 ≤ K := by positivity
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard :
            (((Finset.range N).filter fun k : ℕ ↦ ((k : ℝ) + 1) < tStar).card : ℝ) ≤ tStar := by
          have hsub : ((Finset.range N).filter fun k : ℕ ↦ ((k : ℝ) + 1) < tStar) ⊆
              Finset.range (Nat.floor tStar) := by
            intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_range]
            have : k + 1 ≤ Nat.floor tStar :=
              (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith [hk.2])
            omega
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
            (by simpa using Nat.floor_le (by linarith : 0 ≤ tStar))
        calc (((Finset.range N).filter fun k : ℕ ↦ ((k : ℝ) + 1) < tStar).card : ℝ) * K
              ≤ tStar * K := mul_le_mul_of_nonneg_right hcard hK_nn
          _ = 2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
              dsimp only [K]; ring
      have h1 := mul_le_mul_of_nonneg_left hharm
        (by positivity : 0 ≤ (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5)
      linarith
    simp_rw [groupConditionalNeymanRegret_def, hreg_eq]; linarith

/-- Theorem 3 (`\label{thm:multigroup}`, Multigroup Regret Guarantee for MGATE; also the
MGATE instantiation of Theorem 4): for any context space
$\mathcal{X}$, finite group family $\mathcal{G}$ of size $d \ge 1$, and strictly increasing
clipping function $h$, MGATE achieves expected multigroup Neyman regret
$$
  \mathrm{RegVarMG}_T(\mathcal{A}_{\mathrm{MGATE}}; \mathcal{G})
  = O\bigl(\sqrt{|\mathcal{G}|} \cdot h(T)^5 \cdot \sqrt{T}\bigr).
$$ -/
theorem mgate_regret_bound {P : Measure Ω} [IsProbabilityMeasure P] [NeZero d]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hy_bdd : ∀ t b, |y t b| ≤ C) (hy_sq : ∀ t, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2)
    {h hInv : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    (hh_right : ∀ v : ℝ, h 1 ≤ v → h (hInv v) = v) (hhInv_ge : ∀ v : ℝ, 1 ≤ hInv v)
    {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z)
    (T : ℕ) (hT : 0 < T)
    (hgroup_avg : ∀ (j : Fin d) (b : Bool),
      c ^ 2 * (∑ t ∈ Finset.range T, if groupActiveIndicator G x t j then (1 : ℝ) else 0) ≤
        ∑ t ∈ Finset.range T, if groupActiveIndicator G x t j then y t b ^ 2 else 0) :
    let tStar : ℝ := hInv (1 + C / c)
    multigroupNeymanRegret P G x y (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) T ≤
      (15 * C ^ 2 + 2 * C ^ 4 / c ^ 2 + 2 * C ^ 2 * (1 + C / c) * tStar + 2 * c ^ 2 * tStar ^ 2) *
        Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
  intro tStar
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hhT_gt2 : 2 < h (T : ℝ) := hh_gt2 (T : ℝ) hT_ge1; have hhT_ge1 : 1 ≤ h (T : ℝ) := by linarith
  have htStar_ge1 : 1 ≤ tStar := hhInv_ge (1 + C / c)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ‹NeZero d›.out)
  have hdecomp := mgate_regret_le_se_add_groupwise (le_of_lt hC) hy_bdd hh_gt2 hh_mono hD hT
  have hgrp_sup : sSup (Set.range fun i : Fin d ↦
      groupConditionalNeymanRegret P (G i) x y
        (fun t ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i) T) ≤
      (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
        2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2 := by
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨i, rfl⟩
    exact mgate_groupwise_regret_le hc hcC hy_bdd hy_sq hh_gt2 hh_mono hh_right hhInv_ge
      hD T hT i (hgroup_avg i)
  have hsqrt_d : 1 ≤ Real.sqrt (d : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hd_ge1
  have hsqrt_T : 1 ≤ Real.sqrt (T : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hT_ge1
  have hhT5_ge1 : 1 ≤ h (T : ℝ) ^ 5 := one_le_pow₀ hhT_ge1
  have hhT_le5 : h (T : ℝ) ≤ h (T : ℝ) ^ 5 := le_self_pow₀ hhT_ge1 (by omega)
  have hhT2_le5 : h (T : ℝ) ^ 2 ≤ h (T : ℝ) ^ 5 := pow_le_pow_right₀ hhT_ge1 (by omega)
  have hlog_le : Real.log ((T : ℝ) + 1) + 1 ≤ 4 * Real.sqrt (T : ℝ) := by
    have hsqrt_T1 : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt (T : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (T : ℝ)]
    have hlog2 : Real.log ((T : ℝ) + 1) = 2 * Real.log (Real.sqrt ((T : ℝ) + 1)) := by
      rw [show (2 : ℝ) * Real.log (Real.sqrt ((T : ℝ) + 1)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt ((T : ℝ) + 1)) by norm_num,
        ← Real.log_pow, Real.sq_sqrt (by positivity)]
    have hlog_lin :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (T : ℝ) + 1))
    linarith
  have hterm1 : 15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) ≤
      15 * C ^ 2 * Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhT2_le5 (Real.sqrt_nonneg (d : ℝ)))
      (Real.sqrt_nonneg (T : ℝ))
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 15 * C ^ 2); linarith
  have hterm2 : (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) ≤
      (2 * C ^ 4 / c ^ 2) * Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5)
    have h12 : (C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (4 * Real.sqrt (T : ℝ)) =
        ((2 * C ^ 4 / c ^ 2) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ)) * 1 := by ring
    have h2 := mul_le_mul_of_nonneg_left hsqrt_d
      (by positivity : 0 ≤ (2 * C ^ 4 / c ^ 2) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ)); linarith
  have hterm3 : 2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) ≤
      (2 * C ^ 2 * (1 + C / c) * tStar) *
        Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
    have hmul : h (T : ℝ) ≤ Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
      calc h (T : ℝ) = 1 * h (T : ℝ) * 1 := by ring
        _ ≤ Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) :=
              mul_le_mul (mul_le_mul hsqrt_d hhT_le5 (by positivity) (by positivity))
                hsqrt_T zero_le_one (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * C ^ 2 * (1 + C / c) * tStar)
    linarith
  have hterm4 : 2 * c ^ 2 * tStar ^ 2 ≤
      (2 * c ^ 2 * tStar ^ 2) * Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
    have hmul : (1 : ℝ) ≤ Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by
      simpa using mul_le_mul (mul_le_mul hsqrt_d hhT5_ge1 zero_le_one (by positivity))
        hsqrt_T zero_le_one (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * c ^ 2 * tStar ^ 2)
    linarith
  have hsum_rhs :
      15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) +
        ((C ^ 4 / (2 * c ^ 2)) * h (T : ℝ) ^ 5 * (Real.log ((T : ℝ) + 1) + 1) +
          2 * C ^ 2 * (1 + C / c) * tStar * h (T : ℝ) + 2 * c ^ 2 * tStar ^ 2) ≤
      (15 * C ^ 2 + 2 * C ^ 4 / c ^ 2 + 2 * C ^ 2 * (1 + C / c) * tStar + 2 * c ^ 2 * tStar ^ 2) *
        Real.sqrt (d : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) := by linarith
  linarith

end MgateRegret

end Papers.arxiv_2502_17427
