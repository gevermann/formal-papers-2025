module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.Defs
public import PaperLib.Statistics.Robust.TrimmedMean.Concentration
public import TauCeti.Probability.Moments.Bernstein
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Adversarial Reward-Filtering Bounds for `Robust Async-Q` (`arXiv:2509.08933v2`)

High-probability visitation concentration (`\label{lemma:good_event}`, `Lemma 8`), conditional
Huber trimmed-mean reward estimation and adaptive thresholding (`\label{lemma:robustrewardbnd}`,
`Lemma 1`), and the telescoping reciprocal square-root summation helper (`sum_Ico_inv_sqrt_le`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.prob_visitCount_goodEvent`: uniform lower tail bound on state-action
  visitation counts after burn-in time $\bar{T}$ (`\label{lemma:good_event}`, `Lemma 8`).
- `Papers.arxiv_2509_08933.prob_trimRewardEstimate_good`: joint high-probability bound on the
  trimmed-mean reward estimates after $\bar{T}$ (`\label{lemma:robustrewardbnd}`, `Lemma 1`).
- `Papers.arxiv_2509_08933.prob_robustRewardBnd_adaptiveThreshold`: specialization of
  `\label{lemma:robustrewardbnd}` (`Lemma 1`) showing no thresholding occurs and error stays
  controlled after $\bar{T}$ with probability at least $1 - \delta / 2$.
- `Papers.arxiv_2509_08933.sum_Ico_inv_sqrt_le`: telescoping upper bound
  $\sum_{k=a}^{b} k^{-1/2} \le 2\sqrt{b}$.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 3 (`\label{eqn:Gt}`, line 217; `\label{algo:algo3}`, lines 221–239) and Section 3.1
  (`\label{lemma:robustrewardbnd}`, `Lemma 1`, lines 314–318)
- Appendix C (`\label{lemma:good_event}`, `Lemma 8`, lines 828–846;
  `\label{lemma:noise_in_adversaries_part2}`, `Lemma 9` proof, lines 867–950 and 965–967).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

/-! ### 1. Visitation Count Good Event (`Lemma 8`) -/

section GoodEvent

private lemma prob_visitCount_single_lt_le
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr)
    {T : ℕ} (hT : 0 < T) {δ₁ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < T, Measurable (tr k))
    (hlaw_tr : ∀ k < T, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas)
    (sa : S × A) {t : ℕ}
    (ht_lo : burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁ ≤ t)
    (ht_hi : t < T) :
    Pmeas.real {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
      (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} ≤
      δ₁ / (4 * Fintype.card (S × A) * T) := by
  let lam := stateActionVisitProb P μ hIrr
  let lamMin := minVisitProb P μ hIrr
  have hlam_ge : lamMin ≤ lam sa := minVisitProb_le P μ hIrr sa
  have hlam_pos : 0 < lam sa := hlamMin.trans_le hlam_ge
  have hlam_le : lam sa ≤ 1 := stateActionVisitProb_le_one P μ hIrr sa
  let f : Fin (t + 1) → Fin T := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.isLt ht_hi⟩
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  let g : S × A → ℝ := fun x ↦ (if x = sa then (1 : ℝ) else 0) - lam sa
  have hg_meas : Measurable g :=
    (Measurable.ite (measurableSet_singleton sa) measurable_const measurable_const).sub_const _
  let X : Fin (t + 1) → Ω → ℝ := fun i ω ↦ g (tr i.1 ω)
  have hX_indep : iIndepFun X Pmeas :=
    (hIndep_tr.precomp hf_inj).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hX_meas : ∀ i : Fin (t + 1), Measurable (X i) :=
    fun i ↦ hg_meas.comp (htr i.1 (Nat.lt_of_lt_of_le i.isLt ht_hi))
  have hI_int : ∀ i : Fin (t + 1),
      Integrable (fun ω ↦ if tr i.1 ω = sa then (1 : ℝ) else 0) Pmeas := fun i ↦ by
    have hs : MeasurableSet {ω | tr i.1 ω = sa} :=
      (htr i.1 (Nat.lt_of_lt_of_le i.isLt ht_hi)) (measurableSet_singleton sa)
    have h_eq : (fun ω ↦ if tr i.1 ω = sa then (1 : ℝ) else 0) =
        Set.indicator {ω | tr i.1 ω = sa} 1 := by
      ext ω; simp [Set.indicator]
    rw [h_eq]; exact (integrable_const (μ := Pmeas) (1 : ℝ)).indicator hs
  have hI_mean : ∀ i : Fin (t + 1),
      ∫ ω, (if tr i.1 ω = sa then (1 : ℝ) else 0) ∂Pmeas = lam sa := fun i ↦ by
    have hs : MeasurableSet {ω | tr i.1 ω = sa} :=
      (htr i.1 (Nat.lt_of_lt_of_le i.isLt ht_hi)) (measurableSet_singleton sa)
    have h_eq : (fun ω ↦ if tr i.1 ω = sa then (1 : ℝ) else 0) =
        Set.indicator {ω | tr i.1 ω = sa} 1 := by
      ext ω; simp [Set.indicator]
    rw [h_eq, integral_indicator_one hs]
    exact hlaw_tr i.1 (Nat.lt_of_lt_of_le i.isLt ht_hi) sa
  have hX_mean : ∀ i ∈ Finset.univ, Pmeas[X i] = 0 := fun i _ ↦ by
    simp only [X, g, integral_sub (hI_int i) (integrable_const (lam sa)), hI_mean i,
      integral_const, smul_eq_mul, probReal_univ]
    ring
  have hX_bd : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂Pmeas, |X i ω| ≤ (1 : ℝ) := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X, g]; rw [abs_le]
      by_cases h : tr i.1 ω = sa <;> simp [h] <;> constructor <;> linarith
  have hX_sq : ∀ i : Fin (t + 1), ∫ ω, X i ω ^ 2 ∂Pmeas ≤ lam sa := fun i ↦ by
    have h_eq : (fun ω ↦ X i ω ^ 2) =
        fun ω ↦ (1 - 2 * lam sa) * (if tr i.1 ω = sa then (1 : ℝ) else 0) + lam sa ^ 2 := by
      ext ω; dsimp only [X, g]; by_cases h : tr i.1 ω = sa <;> simp [h]; ring
    rw [h_eq, integral_add ((hI_int i).const_mul _) (integrable_const _), integral_const_mul,
      hI_mean i, integral_const, smul_eq_mul, probReal_univ, one_mul]
    nlinarith
  have hv_le : ∑ i : Fin (t + 1), ∫ ω, X i ω ^ 2 ∂Pmeas ≤ (t + 1 : ℝ) * lam sa :=
    (Finset.sum_le_sum fun i _ ↦ hX_sq i).trans_eq (by simp [Nat.cast_add])
  let εdev : ℝ := (1 / 4 : ℝ) * lam sa * (t + 1)
  have hεdev_pos : 0 < εdev := by positivity
  have hbern := hX_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 1)
    (fun i _ ↦ (hX_meas i).aemeasurable) hX_mean hX_bd hεdev_pos.le
  let v := ∑ i : Fin (t + 1), ∫ ω, X i ω ^ 2 ∂Pmeas
  have _hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hden_pos : 0 < 2 * (v + 1 * εdev / 3) := by positivity
  have hden_le : 2 * (v + 1 * εdev / 3) ≤ (13 / 6 : ℝ) * lam sa * (t + 1) := by
    have : εdev = (1 / 4 : ℝ) * lam sa * (t + 1) := rfl; linarith
  have hexp_ge : (3 / 104 : ℝ) * lam sa * (t + 1) ≤ εdev ^ 2 / (2 * (v + 1 * εdev / 3)) := by
    have h1 : (3 / 104 : ℝ) * lam sa * (t + 1) =
        εdev ^ 2 / ((13 / 6 : ℝ) * lam sa * (t + 1)) := by
      have hlam_ne : lam sa ≠ 0 := hlam_pos.ne'
      have ht_ne : (t : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [εdev]; field_simp; ring
    rw [h1]
    exact div_le_div_of_nonneg_left (sq_nonneg εdev) hden_pos hden_le
  have hexp_le : 2 * Real.exp (-εdev ^ 2 / (2 * (v + 1 * εdev / 3))) ≤
      2 * Real.exp (-(3 / 104 : ℝ) * lam sa * (t + 1)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div, neg_mul, neg_mul]; exact neg_le_neg hexp_ge
  have hcard_ge : (1 : ℝ) ≤ Fintype.card (S × A) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (S × A))
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog_pos : 0 < Real.log (8 * Fintype.card (S × A) * T / δ₁) := by
    refine Real.log_pos ?_; rw [one_lt_div hδ₁0]; nlinarith
  have hburn_le : (104 / (3 * lamMin)) * Real.log (8 * Fintype.card (S × A) * T / δ₁) ≤
      (t + 1 : ℝ) := by
    have hceil : (104 / (3 * lamMin)) * Real.log (8 * Fintype.card (S × A) * T / δ₁) ≤
        (burnInTime (Fintype.card (S × A)) T lamMin δ₁ : ℝ) := by
      rw [burnInTime_def]; exact Nat.le_ceil _
    have ht_real : (burnInTime (Fintype.card (S × A)) T lamMin δ₁ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast ht_lo
    linarith
  have hlog_le : Real.log (8 * Fintype.card (S × A) * T / δ₁) ≤
      (3 / 104 : ℝ) * lam sa * (t + 1) := by
    have h1 : Real.log (8 * Fintype.card (S × A) * T / δ₁) ≤
        (3 / 104 : ℝ) * lamMin * (t + 1) := by
      have hmul : (3 / 104 : ℝ) * lamMin *
          ((104 / (3 * lamMin)) * Real.log (8 * Fintype.card (S × A) * T / δ₁)) =
          Real.log (8 * Fintype.card (S × A) * T / δ₁) := by
        have : lamMin ≠ 0 := hlamMin.ne'; field_simp
      rw [← hmul]; exact mul_le_mul_of_nonneg_left hburn_le (by positivity)
    exact h1.trans (by gcongr)
  have htail : 2 * Real.exp (-(3 / 104 : ℝ) * lam sa * (t + 1)) ≤
      δ₁ / (4 * Fintype.card (S × A) * T) := by
    have hexp : Real.exp (-(3 / 104 : ℝ) * lam sa * (t + 1)) ≤
        Real.exp (-Real.log (8 * Fintype.card (S × A) * T / δ₁)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_mul, neg_mul]; exact neg_le_neg hlog_le
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    calc 2 * Real.exp (-(3 / 104 : ℝ) * lam sa * (t + 1))
        ≤ 2 * (δ₁ / (8 * Fintype.card (S × A) * T)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = δ₁ / (4 * Fintype.card (S × A) * T) := by ring
  have hsub : {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
      (3 / 4 : ℝ) * lamMin * (t + 1)} ⊆ {ω | εdev ≤ |∑ i : Fin (t + 1), X i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hvc : (visitCount (fun j ↦ tr j ω) t sa : ℝ) =
        ∑ i : Fin (t + 1), if tr i.1 ω = sa then (1 : ℝ) else 0 := by
      rw [visitCount_eq_sum_ite, ← Fin.sum_univ_eq_sum_range]
    have hsumX : ∑ i : Fin (t + 1), X i ω =
        (visitCount (fun j ↦ tr j ω) t sa : ℝ) - (t + 1 : ℝ) * lam sa := by
      simp only [X, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hvc]
    have hlam_bound : (3 / 4 : ℝ) * lamMin * (t + 1) ≤ (3 / 4 : ℝ) * lam sa * (t + 1) := by
      gcongr
    have hneg : ∑ i : Fin (t + 1), X i ω ≤ -εdev := by dsimp only [εdev]; linarith
    exact (le_neg.mp hneg).trans (neg_le_abs _)
  exact (measureReal_mono hsub (measure_ne_top Pmeas _)).trans (hbern.trans (hexp_le.trans htail))

/-- High-probability uniform lower bound on state-action visitation counts after burn-in time
`burnInTime` (`Lemma 8`, `icml2026_final-v2.tex:828-846`). -/
theorem prob_visitCount_goodEvent
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    {T : ℕ} (hT : 0 < T) {δ₁ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < T, Measurable (tr k))
    (hlaw_tr : ∀ k < T, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas) :
    let Tbar := burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁
    Pmeas.real {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
      (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
        (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} ≤ δ₁ / 4 := by
  intro Tbar
  have hlam_nonneg : 0 ≤ minVisitProb P μ hIrr := by
    rw [minVisitProb_def, Finset.le_inf'_iff]; intro sa _; rw [stateActionVisitProb_def]
    exact mul_nonneg ((isProbDist_behaviorStationary P μ hIrr).nonneg sa.1) ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · have hempty : {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
        (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
          (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt, ← hlam0, mul_zero, zero_mul]
      intro _ _ _ _; exact Nat.cast_nonneg _
    rw [hempty, measureReal_empty]; positivity
  · have heq : {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
        (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
          (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} =
        ⋃ (sa : S × A) (t ∈ Finset.Ico Tbar T),
          {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
            (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
      exact ⟨fun ⟨sa, t, h1, h2, h3⟩ ↦ ⟨sa, t, ⟨h1, h2⟩, h3⟩,
        fun ⟨sa, t, ⟨h1, h2⟩, h3⟩ ↦ ⟨sa, t, h1, h2, h3⟩⟩
    rw [heq]
    have hsum1 : ∑ sa : S × A, Pmeas.real (⋃ t ∈ Finset.Ico Tbar T,
          {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
            (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)}) ≤
        ∑ sa : S × A, ∑ t ∈ Finset.Ico Tbar T,
          Pmeas.real {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
            (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} :=
      Finset.sum_le_sum fun sa _ ↦ measureReal_biUnion_finset_le _ _
    have hsum2 : ∑ sa : S × A, ∑ t ∈ Finset.Ico Tbar T,
        Pmeas.real {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
          (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} ≤
        ∑ _sa : S × A, ∑ _t ∈ Finset.Ico Tbar T,
          (δ₁ / (4 * Fintype.card (S × A) * T)) :=
      Finset.sum_le_sum fun sa _ ↦ Finset.sum_le_sum fun t ht ↦
        prob_visitCount_single_lt_le hIrr hlam_pos hT hδ₁0 hδ₁1 htr hlaw_tr hIndep_tr sa
          (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
    have hIco_le : ((Finset.Ico Tbar T).card : ℝ) ≤ T := by
      exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico Tbar T).card ≤ T)
    have hcard_ne : (Fintype.card (S × A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    calc Pmeas.real (⋃ (sa : S × A) (t ∈ Finset.Ico Tbar T),
            {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
              (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)})
        ≤ ∑ sa : S × A, Pmeas.real (⋃ t ∈ Finset.Ico Tbar T,
              {ω | (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
                (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ _ := hsum1
      _ ≤ _ := hsum2
      _ = (Fintype.card (S × A) : ℝ) * ((Finset.Ico Tbar T).card : ℝ) *
            (δ₁ / (4 * Fintype.card (S × A) * T)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (Fintype.card (S × A) : ℝ) * (T : ℝ) * (δ₁ / (4 * Fintype.card (S × A) * T)) := by
          gcongr
      _ = δ₁ / 4 := by field_simp

/-- Monotonicity of `prob_visitCount_goodEvent` to any threshold `Tbar` at least `burnInTime`. -/
theorem prob_visitCount_goodEvent_of_le
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    {T : ℕ} (hT : 0 < T) {δ₁ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < T, Measurable (tr k))
    (hlaw_tr : ∀ k < T, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas)
    {Tbar : ℕ} (hTbar : burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁ ≤ Tbar) :
    Pmeas.real {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
      (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
        (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} ≤ δ₁ / 4 := by
  have hsub : {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
      (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
        (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} ⊆
      {ω | ∃ (sa : S × A) (t : ℕ),
        burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁ ≤ t ∧ t < T ∧
        (visitCount (fun j ↦ tr j ω) t sa : ℝ) <
          (3 / 4 : ℝ) * minVisitProb P μ hIrr * (t + 1)} := by
    rintro ω ⟨sa, t, ht, htT, hlt⟩
    exact ⟨sa, t, hTbar.trans ht, htT, hlt⟩
  exact (measureReal_mono hsub (measure_ne_top Pmeas _)).trans
    (prob_visitCount_goodEvent hIrr hT hδ₁0 hδ₁1 htr hlaw_tr hIndep_tr)

/-- Guarded burn-in time ensuring both `burnInTime` visitation concentration and the
trimmed-mean concentration condition
`18 * ε + 320 * log(8/δ₁) / ((3/4) * lamMin * (Tbar + 1)) ≤ 1/4`. -/
def guardedBurnInTime (cardSA T : ℕ) (lamMin ε δ₁ : ℝ) : ℕ :=
  max (burnInTime cardSA T lamMin δ₁)
    (Nat.ceil (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))))

lemma guardedBurnInTime_def (cardSA T : ℕ) (lamMin ε δ₁ : ℝ) :
    guardedBurnInTime cardSA T lamMin ε δ₁ =
      max (burnInTime cardSA T lamMin δ₁)
        (Nat.ceil (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)))) := (rfl)

lemma burnInTime_le_guardedBurnInTime (cardSA T : ℕ) (lamMin ε δ₁ : ℝ) :
    burnInTime cardSA T lamMin δ₁ ≤ guardedBurnInTime cardSA T lamMin ε δ₁ :=
  le_max_left _ _

lemma guardedBurnInTime_guard {cardSA T : ℕ} {lamMin ε δ₁ : ℝ}
    (hlam : 0 < lamMin) (hε : 18 * ε < 1 / 4) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1) :
    18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * lamMin * ((guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1)) ≤ 1 / 4 := by
  have hlog : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by rw [one_le_div hδ₁0]; linarith)
  have hden_pos : 0 < (3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε) := by
    have _hdiff : 0 < 1 / 4 - 18 * ε := sub_pos.mpr hε
    positivity
  have hceil : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)) ≤
      ((guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1) := by
    have h1 :
        (Nat.ceil (320 * Real.log (8 / δ₁) /
          ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) : ℝ) ≤
          (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) := by
      exact_mod_cast le_max_right (burnInTime cardSA T lamMin δ₁) _
    linarith [Nat.le_ceil (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)))]
  rw [div_le_iff₀ hden_pos] at hceil
  have hdiv : 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * lamMin * ((guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1)) ≤
      1 / 4 - 18 * ε :=
    (div_le_iff₀ (by positivity)).mpr (hceil.trans_eq (by ring))
  linarith [hlog]

end GoodEvent

/-! ### 2. Conditional Robust Reward Estimation (`Lemma 1`) -/

section RobustRewardBound

private lemma visitIndex_congr_of_finset_eq
    {S A : Type*} [DecidableEq S] [DecidableEq A]
    {tr₁ tr₂ : ℕ → S × A} {t : ℕ} {sa₁ sa₂ : S × A}
    (hfs : visitFinset tr₁ t sa₁ = visitFinset tr₂ t sa₂)
    (hc : visitCount tr₁ t sa₁ = visitCount tr₂ t sa₂)
    (i : Fin (visitCount tr₁ t sa₁)) (j : Fin (visitCount tr₂ t sa₂))
    (hij : i.1 = j.1) :
    visitIndex tr₁ t sa₁ i = visitIndex tr₂ t sa₂ j := by
  have helper : ∀ (s₁ s₂ : Finset ℕ) (n₁ n₂ : ℕ) (_ : s₁ = s₂) (_ : n₁ = n₂)
      (h₁ : s₁.card = n₁) (h₂ : s₂.card = n₂) (a : Fin n₁) (b : Fin n₂),
      a.1 = b.1 → s₁.orderEmbOfFin h₁ a = s₂.orderEmbOfFin h₂ b := by
    intro s₁ s₂ n₁ n₂ hs hn h₁ h₂ a b hab
    subst hs; subst hn; congr 1; exact Fin.ext hab
  rw [visitIndex_def, visitIndex_def]
  exact helper (visitFinset tr₁ t sa₁) (visitFinset tr₂ t sa₂)
    (visitCount tr₁ t sa₁) (visitCount tr₂ t sa₂) hfs hc _ _ i j hij

private lemma trimmedMeanHuber_congr_of_eq {N₁ N₂ : ℕ} (hN : N₁ = N₂) {ε δ₁ : ℝ}
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    (hx : ∀ (i : Fin N₁) (j : Fin N₂), i.1 = j.1 → x₁ i = x₂ j) :
    trimmedMeanHuber ε δ₁ x₁ = trimmedMeanHuber ε δ₁ x₂ := by
  subst hN; congr 1; funext i; exact hx i i rfl

private lemma trimRewardEstimate_eq_huber_of_prefix
    {S A : Type*} [DecidableEq S] [DecidableEq A]
    {tr : ℕ → S × A} {y advR : ℕ → ℝ} {cleanR : ℕ → S × A → ℝ} {corr : ℕ → Bool}
    {k : ℕ} (trPrefix : Fin (k + 1) → S × A)
    (h_tr : ∀ i : Fin (k + 1), tr i.1 = trPrefix i)
    (h_y : ∀ j ≤ k, y j = if corr j then advR j else cleanR j (tr j))
    (ε δ₁ : ℝ) :
    let trDet : ℕ → S × A := fun j ↦
      if hj : j ≤ k then trPrefix ⟨j, Nat.lt_succ_of_le hj⟩
      else trPrefix ⟨k, Nat.lt_succ_self k⟩
    let sa₀ := trPrefix ⟨k, Nat.lt_succ_self k⟩
    let idx := visitIndex trDet k sa₀
    trimRewardEstimate tr y ε δ₁ k =
      trimmedMeanHuber ε δ₁
        (fun m ↦ if corr (idx m) then advR (idx m) else cleanR (idx m) sa₀) := by
  intro trDet sa₀ idx
  have htr_k : tr k = sa₀ := h_tr ⟨k, Nat.lt_succ_self k⟩
  have hfs_eq : visitFinset tr k (tr k) = visitFinset trDet k sa₀ := by
    rw [visitFinset_def, visitFinset_def, htr_k]
    refine Finset.filter_congr fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htd : trDet j = trPrefix ⟨j, Finset.mem_range.mp hj⟩ := by
      dsimp only [trDet]; split_ifs; rfl
    rw [h_tr ⟨j, Finset.mem_range.mp hj⟩, htd]
  have hvc_eq : visitCount tr k (tr k) = visitCount trDet k sa₀ := by
    rw [visitCount_def, visitCount_def, hfs_eq]
  rw [trimRewardEstimate_def]
  refine trimmedMeanHuber_congr_of_eq hvc_eq fun i m him ↦ ?_
  rw [rewardBuffer_apply, visitIndex_congr_of_finset_eq hfs_eq hvc_eq i m him]
  have hmem := mem_visitFinset.mp (visitIndex_mem trDet k sa₀ m)
  have hidx_le : idx m ≤ k := hmem.1
  have htr_m : tr (idx m) = sa₀ := by
    have h1 := h_tr ⟨idx m, Nat.lt_succ_of_le hidx_le⟩
    have h2 : trDet (idx m) = trPrefix ⟨idx m, Nat.lt_succ_of_le hidx_le⟩ := by
      simp [trDet, hidx_le]
    rw [h1, ← h2, hmem.2]
  rw [h_y (idx m) hidx_le, htr_m]

/-- Joint high-probability accuracy of the unthresholded trimmed-mean reward estimate
`trimRewardEstimate` after any burn-in time `Tbar` above `burnInTime` satisfying the trimmed-mean
concentration guard (`Lemma 1`, `icml2026_final-v2.tex:314-318`,
and `Lemma 9`, `icml2026_final-v2.tex:867-930`). -/
theorem prob_trimRewardEstimate_good
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {T Tbar : ℕ} (hT : 0 < T)
    {ε δ₁ σBar : ℝ} (hε0 : 0 ≤ ε)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1) (hσBar : 0 ≤ σBar)
    (hTbar_burn : burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < T, Measurable (tr k))
    (hlaw_tr : ∀ k < T, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas)
    {y advR : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
    (hy : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω)
    (hIndep_clean : ∀ sa : S × A, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas)
    (hident : ∀ k < T, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < T, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas)
    (hmean : ∀ k < T, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < T, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < T, Measurable (corr k))
    (hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas)
    (hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A,
      IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
        (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    Pmeas.real {ω | ¬ (∀ k, Tbar < k → k < T →
      |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k - R (tr k ω).1 (tr k ω).2| ≤
        trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
            Real.sqrt ε))} ≤
      2 * δ₁ * T := by
  classical
  let lamMin := minVisitProb P μ hIrr
  let badVisits : Set Ω := {ω | ∃ (sa : S × A) (t : ℕ), Tbar ≤ t ∧ t < T ∧
    (visitCount (fun j ↦ tr j ω) t sa : ℝ) < (3 / 4 : ℝ) * lamMin * (t + 1)}
  let goodVisits : Set Ω := badVisitsᶜ
  have hbadVisits : Pmeas.real badVisits ≤ δ₁ / 4 :=
    prob_visitCount_goodEvent_of_le hIrr hT hδ₁0 hδ₁1 htr hlaw_tr hIndep_tr hTbar_burn
  let badAt (k : ℕ) : Set Ω := {ω | trimmedMeanHuberConst * σBar *
    (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) <
      |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k - R (tr k ω).1 (tr k ω).2|}
  have hbadAt_le : ∀ k ∈ Finset.Ioo Tbar T, Pmeas.real (badAt k ∩ goodVisits) ≤ δ₁ := by
    intro k hk
    rcases Finset.mem_Ioo.mp hk with ⟨hk_lo, hk_hi⟩
    let cyl (p : Fin (k + 1) → S × A) : Set Ω := {ω | ∀ i : Fin (k + 1), tr i.1 ω = p i}
    have hcyl_meas : ∀ p, MeasurableSet (cyl p) := fun p ↦ by
      rw [show cyl p = ⋂ i : Fin (k + 1), (tr i.1) ⁻¹' {p i} by ext; simp [cyl]]
      exact MeasurableSet.iInter fun i ↦
        (htr i.1 (Nat.lt_of_lt_of_le i.isLt hk_hi)) (measurableSet_singleton (p i))
    have hcyl_disj : Pairwise (Function.onFun Disjoint cyl) := fun p₁ p₂ hne ↦
      Set.disjoint_left.2 fun ω h1 h2 ↦ hne (funext fun i ↦ (h1 i).symm.trans (h2 i))
    have hcyl_univ : ⋃ p : Fin (k + 1) → S × A, cyl p = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, cyl]
      exact ⟨fun i ↦ tr i.1 ω, fun _ ↦ rfl⟩
    have hcyl_sum : ∑ p : Fin (k + 1) → S × A, Pmeas.real (cyl p) = 1 := by
      rw [← measureReal_iUnion_fintype hcyl_disj hcyl_meas, hcyl_univ, probReal_univ]
    have hsub_union : badAt k ∩ goodVisits ⊆
        ⋃ p : Fin (k + 1) → S × A, (badAt k ∩ goodVisits ∩ cyl p) := fun ω hω ↦ by
      simp only [Set.mem_iUnion, Set.mem_inter_iff, cyl, Set.mem_ofPred_eq]
      exact ⟨fun i ↦ tr i.1 ω, ⟨hω.1, hω.2⟩, fun _ ↦ rfl⟩
    have hterm_le : ∀ p : Fin (k + 1) → S × A,
        Pmeas.real (badAt k ∩ goodVisits ∩ cyl p) ≤ Pmeas.real (cyl p) * δ₁ := by
      intro p
      let trDet : ℕ → S × A := fun j ↦
        if hj : j ≤ k then p ⟨j, Nat.lt_succ_of_le hj⟩ else p ⟨k, Nat.lt_succ_self k⟩
      let sa₀ : S × A := p ⟨k, Nat.lt_succ_self k⟩
      let M : ℕ := visitCount trDet k sa₀
      by_cases hM_lt : (M : ℝ) < (3 / 4 : ℝ) * lamMin * (k + 1)
      · have hempty : badAt k ∩ goodVisits ∩ cyl p = ∅ := by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff, not_and]
          intro ⟨_, hgood⟩ hcyl; apply hgood; refine ⟨sa₀, k, hk_lo.le, hk_hi, ?_⟩
          have hfs : visitFinset (fun j ↦ tr j ω) k sa₀ = visitFinset trDet k sa₀ := by
            rw [visitFinset_def, visitFinset_def]
            refine Finset.filter_congr fun j hj ↦ ?_
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have htd : trDet j = p ⟨j, Finset.mem_range.mp hj⟩ := by
              simp [trDet, hj_le]
            rw [hcyl ⟨j, Finset.mem_range.mp hj⟩, htd]
          have hvc : visitCount (fun j ↦ tr j ω) k sa₀ = M := by
            rw [visitCount_def, hfs, ← visitCount_def]
          simpa [hvc] using hM_lt
        rw [hempty, measureReal_empty]; exact mul_nonneg measureReal_nonneg hδ₁0.le
      · have hM_ge : (3 / 4 : ℝ) * lamMin * (k + 1) ≤ (M : ℝ) := not_lt.mp hM_lt
        have hM_pos : 0 < M := Nat.cast_pos.mp ((by positivity :
          (0 : ℝ) < (3 / 4 : ℝ) * lamMin * (k + 1)).trans_le hM_ge)
        let idx := visitIndex trDet k sa₀
        have hidx_le : ∀ m : Fin M, idx m ≤ k :=
          fun m ↦ (mem_visitFinset.mp (visitIndex_mem trDet k sa₀ m)).1
        have hidx_lt : ∀ m : Fin M, idx m < T := fun m ↦ Nat.lt_of_le_of_lt (hidx_le m) hk_hi
        have hidx_inj : Function.Injective (fun m : Fin M ↦ (⟨idx m, hidx_lt m⟩ : Fin T)) :=
          fun _ _ h ↦ idx.injective (by simpa using congrArg Fin.val h)
        let E_huber : Set Ω := {ω | (fun m : Fin M ↦ cleanR (idx m) sa₀ ω,
          fun m : Fin M ↦ corr (idx m) ω) ∉ trimHuberGoodSet M ε δ₁ (R sa₀.1 sa₀.2) σBar}
        have hsub_huber : badAt k ∩ goodVisits ∩ cyl p ⊆ cyl p ∩ E_huber := by
          intro ω ⟨⟨hbad, _⟩, hcyl⟩
          refine ⟨hcyl, fun hx_mem ↦ ?_⟩
          have h_inv := abs_trimmedMeanHuber_sub_le_of_mem_trimHuberGoodSet hx_mem
            (fun m ↦ advR (idx m) ω)
          have hest := @trimRewardEstimate_eq_huber_of_prefix S A _ _
            (fun j ↦ tr j ω) (fun j ↦ y j ω) (fun j ↦ advR j ω)
            (fun j sa ↦ cleanR j sa ω) (fun j ↦ corr j ω) k p hcyl
            (fun j hj ↦ hy j (by omega) ω) ε δ₁
          have htr_k : tr k ω = sa₀ := hcyl ⟨k, Nat.lt_succ_self k⟩
          have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by rw [one_le_div hδ₁0]; linarith)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have hM_ge_k : (3 / 4 : ℝ) * lamMin * k ≤ (M : ℝ) :=
            (show (3 / 4 : ℝ) * lamMin * k ≤ (3 / 4 : ℝ) * lamMin * (k + 1) by
              gcongr; linarith).trans hM_ge
          have hdiv_le : Real.log (8 / δ₁) / M ≤ 4 * Real.log (8 / δ₁) / (3 * lamMin * k) :=
            (div_le_div_of_nonneg_left hlog8 (by positivity) hM_ge_k).trans_eq (by ring)
          have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
          have hbd : |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k -
              R (tr k ω).1 (tr k ω).2| ≤ trimmedMeanHuberConst * σBar *
                (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) := by
            rw [hest, htr_k]
            calc |trimmedMeanHuber ε δ₁ (fun m ↦ if corr (idx m) ω then advR (idx m) ω
                    else cleanR (idx m) sa₀ ω) - R sa₀.1 sa₀.2|
                ≤ trimmedMeanHuberConst * σBar *
                    (Real.sqrt ε + Real.sqrt (Real.log (8 / δ₁) / M)) := h_inv
              _ = trimmedMeanHuberConst * σBar *
                    (Real.sqrt (Real.log (8 / δ₁) / M) + Real.sqrt ε) := by
                  rw [add_comm (Real.sqrt ε)]
              _ ≤ trimmedMeanHuberConst * σBar *
                    (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) :=
                  mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hdiv_le) le_rfl)
                    (mul_nonneg hC0 hσBar)
          exact hbad.not_ge hbd
        have hE_meas : Pmeas (cyl p ∩ E_huber) = Pmeas (cyl p) * Pmeas E_huber := by
          let S_cyl : Set (Fin T → S × A) :=
            {f | ∀ i : Fin (k + 1), f ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk_hi⟩ = p i}
          let proj : (Fin T → ℝ × Bool) → (Fin M → ℝ) × (Fin M → Bool) := fun g ↦
            (fun m ↦ (g ⟨idx m, hidx_lt m⟩).1, fun m ↦ (g ⟨idx m, hidx_lt m⟩).2)
          let S_hub : Set (Fin T → ℝ × Bool) :=
            proj ⁻¹' (trimHuberGoodSet M ε δ₁ (R sa₀.1 sa₀.2) σBar)ᶜ
          have hS_cyl : MeasurableSet S_cyl := by
            dsimp only [S_cyl]
            rw [show {f : Fin T → S × A | ∀ i : Fin (k + 1),
                f ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk_hi⟩ = p i} =
                ⋂ i : Fin (k + 1),
                  (fun f : Fin T → S × A ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk_hi⟩) ⁻¹'
                    {p i} by ext; simp]
            exact MeasurableSet.iInter fun i ↦
              (measurable_pi_apply (a := (⟨i.1, Nat.lt_of_lt_of_le i.isLt hk_hi⟩ : Fin T)))
                (measurableSet_singleton (p i))
          have hproj : Measurable proj := Measurable.prodMk
            (measurable_pi_iff.2 fun m ↦ measurable_fst.comp (measurable_pi_apply _))
            (measurable_pi_iff.2 fun m ↦ measurable_snd.comp (measurable_pi_apply _))
          have hS_hub : MeasurableSet S_hub :=
            (measurableSet_trimHuberGoodSet M ε δ₁ (R sa₀.1 sa₀.2) σBar).compl.preimage hproj
          have hcyl_eq : cyl p = (fun ω (j : Fin T) ↦ tr j.1 ω) ⁻¹' S_cyl := rfl
          have hhub_eq : E_huber =
              (fun ω (j : Fin T) ↦ (cleanR j.1 sa₀ ω, corr j.1 ω)) ⁻¹' S_hub := rfl
          rw [hcyl_eq, hhub_eq]
          exact (hIndep_traj_rw sa₀).measure_inter_preimage_eq_mul S_cyl S_hub hS_cyl hS_hub
        have hE_real : Pmeas.real (cyl p ∩ E_huber) = Pmeas.real (cyl p) * Pmeas.real E_huber := by
          simp only [measureReal_def, hE_meas, ENNReal.toReal_mul]
        have hguard_M : 18 * ε + 320 * Real.log (8 / δ₁) / M ≤ 1 / 4 := by
          have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by rw [one_le_div hδ₁0]; linarith)
          have hTbar_M : (3 / 4 : ℝ) * lamMin * (Tbar + 1) ≤ M := by
            have hk1 : (Tbar + 1 : ℝ) ≤ (k + 1 : ℝ) := by
              exact_mod_cast (by omega : Tbar + 1 ≤ k + 1)
            exact (by gcongr : (3 / 4 : ℝ) * lamMin * (Tbar + 1) ≤
              (3 / 4 : ℝ) * lamMin * (k + 1)).trans hM_ge
          linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 320 * Real.log (8 / δ₁))
            (by positivity) hTbar_M]
        have hE_bound : Pmeas.real E_huber ≤ δ₁ :=
          measureReal_not_mem_trimHuberGoodSet_le hM_pos hε0 hσBar hδ₁0 hδ₁1 hguard_M
            ((hIndep_clean sa₀).precomp hidx_inj)
            (fun m ↦ (hident (idx m) (hidx_lt m) sa₀).trans
              (hident (idx ⟨0, hM_pos⟩) (hidx_lt ⟨0, hM_pos⟩) sa₀).symm)
            (fun m ↦ hL2 (idx m) (hidx_lt m) sa₀)
            (fun m ↦ hmean (idx m) (hidx_lt m) sa₀)
            (fun m ↦ hvar (idx m) (hidx_lt m) sa₀)
            (hIndep_corr.precomp hidx_inj)
            (fun m ↦ hcorr_meas (idx m) (hidx_lt m))
            (fun m ↦ hcorr_prob (idx m) (hidx_lt m))
        calc Pmeas.real (badAt k ∩ goodVisits ∩ cyl p)
            ≤ Pmeas.real (cyl p ∩ E_huber) := measureReal_mono hsub_huber (measure_ne_top Pmeas _)
          _ = Pmeas.real (cyl p) * Pmeas.real E_huber := hE_real
          _ ≤ Pmeas.real (cyl p) * δ₁ := mul_le_mul_of_nonneg_left hE_bound measureReal_nonneg
    calc Pmeas.real (badAt k ∩ goodVisits)
        ≤ Pmeas.real (⋃ p : Fin (k + 1) → S × A, (badAt k ∩ goodVisits ∩ cyl p)) :=
          measureReal_mono hsub_union (measure_ne_top Pmeas _)
      _ ≤ ∑ p : Fin (k + 1) → S × A, Pmeas.real (badAt k ∩ goodVisits ∩ cyl p) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ p : Fin (k + 1) → S × A, Pmeas.real (cyl p) * δ₁ :=
          Finset.sum_le_sum fun p _ ↦ hterm_le p
      _ = (∑ p : Fin (k + 1) → S × A, Pmeas.real (cyl p)) * δ₁ := (Finset.sum_mul _ _ _).symm
      _ = δ₁ := by rw [hcyl_sum, one_mul]
  have hsub_all : {ω | ¬ (∀ k, Tbar < k → k < T →
      |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k - R (tr k ω).1 (tr k ω).2| ≤
        trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε))} ⊆
      badVisits ∪ ⋃ k ∈ Finset.Ioo Tbar T, (badAt k ∩ goodVisits) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le, Set.mem_union, Set.mem_iUnion,
      Finset.mem_Ioo, Set.mem_inter_iff] at hω ⊢
    rcases hω with ⟨k, hk1, hk2, hbad⟩
    by_cases hv : ω ∈ badVisits
    · exact Or.inl hv
    · exact Or.inr ⟨k, ⟨hk1, hk2⟩, hbad, hv⟩
  have hIoo_le : ((Finset.Ioo Tbar T).card : ℝ) ≤ T := by
    exact_mod_cast (by
      calc (Finset.Ioo Tbar T).card ≤ (Finset.range T).card :=
            Finset.card_le_card (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ioo.mp hk).2)
        _ = T := Finset.card_range T)
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  calc Pmeas.real {ω | ¬ (∀ k, Tbar < k → k < T →
        |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k - R (tr k ω).1 (tr k ω).2| ≤
          trimmedMeanHuberConst * σBar *
            (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε))}
      ≤ Pmeas.real (badVisits ∪ ⋃ k ∈ Finset.Ioo Tbar T, (badAt k ∩ goodVisits)) :=
        measureReal_mono hsub_all (measure_ne_top Pmeas _)
    _ ≤ Pmeas.real badVisits + Pmeas.real (⋃ k ∈ Finset.Ioo Tbar T, (badAt k ∩ goodVisits)) :=
        measureReal_union_le _ _
    _ ≤ δ₁ / 4 + ∑ k ∈ Finset.Ioo Tbar T, Pmeas.real (badAt k ∩ goodVisits) :=
        add_le_add hbadVisits (measureReal_biUnion_finset_le _ _)
    _ ≤ δ₁ / 4 + ∑ _k ∈ Finset.Ioo Tbar T, δ₁ :=
        add_le_add_right (Finset.sum_le_sum hbadAt_le) _
    _ = δ₁ / 4 + ((Finset.Ioo Tbar T).card : ℝ) * δ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ δ₁ / 4 + (T : ℝ) * δ₁ := by gcongr
    _ ≤ 2 * δ₁ * T := by nlinarith

/-- Specialization of `prob_trimRewardEstimate_good` to the adaptive threshold `adaptiveThreshold`
(`Lemma 1`, `icml2026_final-v2.tex:314-318`, `931-950`): with
failure probability at most `δ / 2`, no thresholding occurs after `Tbar` and every reward proxy
error stays within `𝒞 * σBar * (√(4 log(8/δ₁) / (3 λ_min k)) + √ε)`. -/
theorem prob_robustRewardBnd_adaptiveThreshold
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar)
    (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {T Tbar : ℕ} (hT : 0 < T) {ε δ δ₁ : ℝ} (hε0 : 0 ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₁0 : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ / (4 * T))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < T, Measurable (tr k))
    (hlaw_tr : ∀ k < T, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas)
    {y advR : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
    (hy : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω)
    (hIndep_clean : ∀ sa : S × A, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas)
    (hident : ∀ k < T, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < T, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas)
    (hmean : ∀ k < T, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < T, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < T, Measurable (corr k))
    (hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas)
    (hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A,
      IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
        (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    let σTilde := max Rbar σBar
    let G := adaptiveThreshold Tbar σBar σTilde (minVisitProb P μ hIrr) ε δ₁
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward G (rBar ω) k
    Pmeas.real {ω | ¬ (∀ k, Tbar < k → k < T →
      rTilde ω k = rBar ω k ∧
      |rTilde ω k - R (tr k ω).1 (tr k ω).2| ≤
        trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
            Real.sqrt ε))} ≤
      δ / 2 := by
  intro σTilde G rBar rTilde
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hδ₁1 : δ₁ < 1 := hδ₁_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have htrim := prob_trimRewardEstimate_good hIrr hlamMin hT hε0 hδ₁0 hδ₁1 hσBar
    hTbar_burn hguard htr hlaw_tr hIndep_tr hy hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  have hsub : {ω | ¬ (∀ k, Tbar < k → k < T →
      rTilde ω k = rBar ω k ∧
      |rTilde ω k - R (tr k ω).1 (tr k ω).2| ≤
        trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
            Real.sqrt ε))} ⊆
      {ω | ¬ (∀ k, Tbar < k → k < T →
        |rBar ω k - R (tr k ω).1 (tr k ω).2| ≤
          trimmedMeanHuberConst * σBar *
            (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
              Real.sqrt ε))} := by
    intro ω hω hgood
    apply hω
    intro k hk1 hk2
    have hk_bd := hgood k hk1 hk2
    have hR_le : |R (tr k ω).1 (tr k ω).2| ≤ σTilde :=
      (hR_bd _ _).trans (le_max_left Rbar σBar)
    have hbar_le_G : |rBar ω k| ≤ G k := by
      have htri : |rBar ω k| ≤ |rBar ω k - R (tr k ω).1 (tr k ω).2| +
          |R (tr k ω).1 (tr k ω).2| := by
        simpa [sub_add_cancel] using
          abs_add_le (rBar ω k - R (tr k ω).1 (tr k ω).2) (R (tr k ω).1 (tr k ω).2)
      calc |rBar ω k|
          ≤ |rBar ω k - R (tr k ω).1 (tr k ω).2| + |R (tr k ω).1 (tr k ω).2| := htri
        _ ≤ trimmedMeanHuberConst * σBar *
              (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
                Real.sqrt ε) + σTilde := add_le_add hk_bd hR_le
        _ = G k := (adaptiveThreshold_of_gt σBar σTilde (minVisitProb P μ hIrr) ε δ₁ hk1).symm
    have hr_eq : rTilde ω k = rBar ω k := thresholdedReward_eq_of_abs_le hbar_le_G
    exact ⟨hr_eq, by simpa [hr_eq] using hk_bd⟩
  have h2T_le : 2 * δ₁ * T ≤ δ / 2 := by
    have h1 : δ₁ * T ≤ δ / 4 := by
      have _hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      calc δ₁ * T ≤ (δ / (4 * T)) * T := mul_le_mul_of_nonneg_right hδ₁_le (Nat.cast_nonneg T)
        _ = δ / 4 := by field_simp
    linarith
  exact ((measureReal_mono hsub (measure_ne_top Pmeas _)).trans htrim).trans h2T_le

/-- Non-vacuity witness showing that on the concrete two-state MDP
`exists_nondegenerate_mdp_behavior_chain`, all assumptions of
`prob_robustRewardBnd_adaptiveThreshold` (with `Tbar := guardedBurnInTime ... < T` and
`δ₁ := δ / (4 * T)`) hold jointly. -/
theorem nonVacuity_prob_robustRewardBnd_adaptiveThreshold :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pmeas : Measure Ω) (_ : IsProbabilityMeasure Pmeas)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
      (tr : ℕ → Ω → Fin 2 × Fin 2) (y advR : ℕ → Ω → ℝ)
      (cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ) (corr : ℕ → Ω → Bool),
      let T : ℕ := 1000000; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2; let δ₁ : ℝ := δ / (4 * T)
      let Tbar :=
        guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) ε δ₁
      let G := adaptiveThreshold Tbar (1 : ℝ) (max (1 : ℝ) 1) (minVisitProb P μ hIrr) ε δ₁
      let rBar : Ω → ℕ → ℝ := fun ω k ↦
        trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
      let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward G (rBar ω) k
      (behaviorStateMatrix P μ).IsAperiodic ∧ (∀ s a, 0 < (μ s a).toReal) ∧
      0 < minVisitProb P μ hIrr ∧ (∀ s a, |R s a| ≤ (1 : ℝ)) ∧ δ₁ ≤ δ / (4 * T) ∧
      burnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) δ₁ ≤ Tbar ∧ Tbar < T ∧
      18 * ε + 320 * Real.log (8 / δ₁) /
        ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4 ∧
      (∀ k < T, Measurable (tr k)) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, Pmeas.real {ω | tr k ω = sa} =
        stateActionVisitProb P μ hIrr sa) ∧
      iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas ∧
      (∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω) ∧
      (∀ sa : Fin 2 × Fin 2, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR k sa) 2 Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2,
        ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2) ∧
      (∀ k < T, Measurable (corr k)) ∧
      iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas ∧
      (∀ k < T, Pmeas.real {ω | corr k ω = true} = ε) ∧
      (∀ sa : Fin 2 × Fin 2, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
        (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) ∧
      Pmeas.real {ω | ¬ (∀ k, Tbar < k → k < T → rTilde ω k = rBar ω k ∧
        |rTilde ω k - R (tr k ω).1 (tr k ω).2| ≤ trimmedMeanHuberConst * (1 : ℝ) *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
            Real.sqrt ε))} ≤ δ / 2 := by
  obtain ⟨P, μ, R, hIrr, _, hAp, hμ_pos, hR, hmin⟩ := exists_nondegenerate_mdp_behavior_chain
  let T : ℕ := 1000000; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2; let δ₁ : ℝ := δ / (4 * T)
  let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) ε δ₁
  have hlam : 0 < minVisitProb P μ hIrr := by rw [hmin]; norm_num
  have hexp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2e n
  have hlog26 : Real.log (8 / δ₁) ≤ 26 := (Real.log_exp 26).symm ▸
    Real.log_le_log (by norm_num [δ₁, δ, T]) (le_trans (by norm_num [δ₁, δ, T]) (hexp 26))
  have hlog48 : Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) ≤ 48 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Real.log_exp 48).symm ▸ Real.log_le_log (by norm_num [δ₁, δ, T])
      (le_trans (by norm_num [δ₁, δ, T]) (hexp 48))
  have hceil1 : Nat.ceil (320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (1 / 4 - 18 * ε))) < T := by
    have _hlog0 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg (by norm_num [δ₁, δ, T])
    rw [hmin]
    have h1 : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) ≤
        320 * 26 / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) := by gcongr
    have hlt : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε)) + 1 <
        (T : ℝ) := by norm_num [ε, T] at h1 ⊢; linarith
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).trans hlt
  have hceil2 : burnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) δ₁ < T := by
    rw [burnInTime_def, hmin]
    have hlog0 : 0 ≤ Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) := by
      rw [Fintype.card_prod, Fintype.card_fin]; exact Real.log_nonneg (by norm_num [δ₁, δ, T])
    have h1 : (104 / (3 * (1 / 4 : ℝ))) *
        Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) ≤
        (104 / (3 * (1 / 4 : ℝ))) * 48 := by gcongr
    have hlt : (104 / (3 * (1 / 4 : ℝ))) *
        Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) + 1 < (T : ℝ) := by
      norm_num [T] at h1 ⊢; linarith
    exact_mod_cast (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog0)).trans hlt
  have hTbar_lt : Tbar < T := max_lt hceil2 hceil1
  have hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4 :=
    guardedBurnInTime_guard hlam (by norm_num [ε]) (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
  have hnn : ∀ sa : Fin 2 × Fin 2, 0 ≤ stateActionVisitProb P μ hIrr sa := fun sa ↦
    (hlam.le.trans (minVisitProb_le P μ hIrr sa))
  let S₁ := Fin 2 × Fin 2; let S₂ := Bool × Bool
  let saPMF : PMF S₁ := PMF.ofFintype (fun sa ↦ ENNReal.ofReal (stateActionVisitProb P μ hIrr sa))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ hnn sa), sum_stateActionVisitProb,
          ENNReal.ofReal_one])
  let μ₁ : Measure S₁ := saPMF.toMeasure
  let fairCoin : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let bernCoin : Measure Bool :=
    ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false
  have : IsProbabilityMeasure fairCoin := ⟨by
    simp only [fairCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure bernCoin := ⟨by
    simp only [bernCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num [ε]) (by norm_num [ε]),
      show ε + (1 - ε) = 1 by ring, ENNReal.ofReal_one]⟩
  let μ₂ : Measure S₂ := fairCoin.prod bernCoin; let Ω := (Fin T → S₁) × (Fin T → S₂)
  let P₁ : Measure (Fin T → S₁) := Measure.pi (fun _ : Fin T ↦ μ₁)
  let P₂ : Measure (Fin T → S₂) := Measure.pi (fun _ : Fin T ↦ μ₂); let Pmeas := P₁.prod P₂
  have : IsProbabilityMeasure μ₁ := PMF.toMeasure.isProbabilityMeasure saPMF
  have hprob : IsProbabilityMeasure Pmeas := inferInstance
  let f_rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let tr : ℕ → Ω → S₁ := fun k ω ↦ if hk : k < T then ω.1 ⟨k, hk⟩ else (0, 0)
  let corr : ℕ → Ω → Bool := fun k ω ↦ if hk : k < T then (ω.2 ⟨k, hk⟩).2 else false
  let cleanR : ℕ → S₁ → Ω → ℝ := fun k sa ω ↦
    R sa.1 sa.2 + if hk : k < T then f_rad (ω.2 ⟨k, hk⟩).1 else 0
  let advR : ℕ → Ω → ℝ := fun k _ ↦ 1000 * (k : ℝ) + 1
  let y : ℕ → Ω → ℝ := fun k ω ↦ if corr k ω then advR k ω else cleanR k (tr k ω) ω
  have hmp1 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.1 k) Pmeas μ₁ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₁) k).comp measurePreserving_fst
  have hmp2 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.2 k) Pmeas μ₂ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₂) k).comp measurePreserving_snd
  have hpi1 : iIndepFun (fun (k : Fin T) (ω : Ω) ↦ ω.1 k) Pmeas := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).aemeasurable).mpr ?_
    change Measure.map Prod.fst (P₁.prod P₂) = Measure.pi fun k : Fin T ↦
      Measure.map (fun ω : Ω ↦ ω.1 k) (P₁.prod P₂)
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact congr_arg Measure.pi (funext fun k ↦ (hmp1 k).map_eq.symm)
  have hpi2 : iIndepFun (fun (k : Fin T) (ω : Ω) ↦ ω.2 k) Pmeas := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((measurable_pi_apply k).comp measurable_snd).aemeasurable).mpr ?_
    change Measure.map Prod.snd (P₁.prod P₂) = Measure.pi fun k : Fin T ↦
      Measure.map (fun ω : Ω ↦ ω.2 k) (P₁.prod P₂)
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact congr_arg Measure.pi (funext fun k ↦ (hmp2 k).map_eq.symm)
  have htr : ∀ k < T, Measurable (tr k) := fun k hk ↦ by
    rw [show tr k = fun ω : Ω ↦ ω.1 ⟨k, hk⟩ from funext fun ω ↦ by simp [tr, hk]]
    exact (hmp1 ⟨k, hk⟩).measurable
  have hlaw_tr : ∀ k < T, ∀ sa : S₁, Pmeas.real {ω | tr k ω = sa} =
      stateActionVisitProb P μ hIrr sa := fun k hk sa ↦ by
    rw [show {ω : Ω | tr k ω = sa} = (fun ω : Ω ↦ ω.1 ⟨k, hk⟩) ⁻¹' {sa} from by
      ext ω; simp [tr, hk], measureReal_def,
      (hmp1 ⟨k, hk⟩).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
    simp [μ₁, saPMF, ENNReal.toReal_ofReal (hnn sa)]
  have hIndep_tr : iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas := by
    convert hpi1 using 2 with k ω; simp [tr, k.isLt]
  have hy_eq : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω :=
    fun _ _ _ ↦ rfl
  have hIndep_clean : ∀ sa : S₁, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas := fun sa ↦ by
    convert hpi2.comp (fun _ (z : S₂) ↦ R sa.1 sa.2 + f_rad z.1)
      (fun _ ↦ measurable_of_finite _) using 2 with k ω; simp [cleanR, k.isLt]; rfl
  have hT_pos : 0 < T := by norm_num [T]
  have hident : ∀ k < T, ∀ sa : S₁, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas :=
    fun k hk sa ↦ by
      have hid : IdentDistrib (fun ω ↦ ω.2 ⟨k, hk⟩) (fun ω ↦ ω.2 ⟨0, hT_pos⟩) Pmeas Pmeas :=
        ⟨(hmp2 ⟨k, hk⟩).measurable.aemeasurable, (hmp2 ⟨0, hT_pos⟩).measurable.aemeasurable,
          (hmp2 ⟨k, hk⟩).map_eq.trans (hmp2 ⟨0, hT_pos⟩).map_eq.symm⟩
      convert hid.comp (measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1))
        using 1 <;> ext ω <;> simp [cleanR, hk, hT_pos]
  have hL2 : ∀ k < T, ∀ sa : S₁, MemLp (cleanR k sa) 2 Pmeas := fun k hk sa ↦
    MemLp.of_bound (((measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1)).comp
      (hmp2 ⟨k, hk⟩).measurable).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ by simp [cleanR, hk])) 2 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; have hfr : |f_rad (ω.2 ⟨k, hk⟩).1| ≤ 1 := by
          cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad]
        simpa [cleanR, hk] using ((abs_add_le _ _).trans (add_le_add (hR sa.1 sa.2) hfr)).trans
          (by norm_num))
  have hmean : ∀ k < T, ∀ sa : S₁, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2 := fun k hk sa ↦ by
    have hmp_f := measurePreserving_fst.comp (hmp2 ⟨k, hk⟩)
    have hint0 : ∫ ω, f_rad (ω.2 ⟨k, hk⟩).1 ∂Pmeas = 0 := by
      change ∫ ω, f_rad ((Prod.fst ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ω) ∂Pmeas = 0
      rw [← integral_map hmp_f.measurable.aemeasurable
        (measurable_of_finite f_rad).aestronglyMeasurable, hmp_f.map_eq,
        integral_fintype Integrable.of_finite]
      simp [fairCoin, measureReal_def, add_apply, smul_apply, f_rad]
    have hintg : Integrable (fun ω : Ω ↦ f_rad (ω.2 ⟨k, hk⟩).1) Pmeas := Integrable.of_bound
      ((measurable_of_finite f_rad).comp hmp_f.measurable).aestronglyMeasurable 1 (ae_of_all _
        fun ω ↦ by rw [Real.norm_eq_abs]; cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad])
    simp_rw [show ∀ ω, cleanR k sa ω = R sa.1 sa.2 + f_rad (ω.2 ⟨k, hk⟩).1 from fun ω ↦ by
      simp [cleanR, hk]]
    rw [integral_add (integrable_const _) hintg, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hint0, add_zero]
  have hvar : ∀ k < T, ∀ sa : S₁,
      ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2 := fun k hk sa ↦ by
    rw [show (fun ω ↦ (cleanR k sa ω - R sa.1 sa.2) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun ω ↦
      by simp [cleanR, f_rad, hk], integral_const, smul_eq_mul, probReal_univ, one_mul]; norm_num
  have hcorr_m : ∀ k < T, Measurable (corr k) := fun k hk ↦ by
    rw [show corr k = fun ω : Ω ↦ (ω.2 ⟨k, hk⟩).2 from funext fun ω ↦ by simp [corr, hk]]
    exact measurable_snd.comp (hmp2 ⟨k, hk⟩).measurable
  have hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas := by
    convert hpi2.comp (fun _ (z : S₂) ↦ z.2) (fun _ ↦ measurable_snd) using 2 with k ω
    simp [corr, k.isLt]; rfl
  have hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε := fun k hk ↦ by
    rw [show {ω : Ω | corr k ω = true} = (Prod.snd ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ⁻¹' {true} from by
      ext ω; simp [corr, hk], measureReal_def, (measurePreserving_snd.comp
        (hmp2 ⟨k, hk⟩)).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
    simp [bernCoin, add_apply, smul_apply, ENNReal.toReal_ofReal (by norm_num [ε] : 0 ≤ ε)]
  have hIndep_traj_rw : ∀ sa : S₁, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
      (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas := fun sa ↦ by
    convert (indepFun_prod (μ := P₁) (ν := P₂) measurable_id measurable_id).comp
      (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k)
      (measurable_pi_iff.2 fun k ↦ ((measurable_of_finite (fun z : S₂ ↦
        R sa.1 sa.2 + f_rad z.1)).comp (measurable_pi_apply k)).prodMk
          (measurable_snd.comp (measurable_pi_apply k))) using 1 <;>
      ext ω k <;> simp [tr, cleanR, corr, k.isLt]
  have hbound := prob_robustRewardBnd_adaptiveThreshold hIrr hlam (by norm_num : (0 : ℝ) ≤ 1) hR
    hT_pos (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ]) (by norm_num [δ₁, δ, T]) le_rfl
    (burnInTime_le_guardedBurnInTime _ _ _ _ _) hguard htr hlaw_tr hIndep_tr hy_eq hIndep_clean
    hident hL2 hmean hvar hcorr_m hIndep_corr hcorr_prob hIndep_traj_rw
  exact ⟨Ω, inferInstance, Pmeas, hprob, P, μ, R, hIrr, tr, y, advR, cleanR, corr, hAp, hμ_pos,
    hlam, hR, le_rfl, burnInTime_le_guardedBurnInTime _ _ _ _ _, hTbar_lt, hguard, htr, hlaw_tr,
    hIndep_tr, hy_eq, hIndep_clean, hident, hL2, hmean, hvar, hcorr_m, hIndep_corr, hcorr_prob,
    hIndep_traj_rw, hbound⟩

end RobustRewardBound

/-! ### 3. Telescoping Sum Helper -/

section CumulativeAdv

/-- Telescoping bound on $\sum_{k=a}^{b} k^{-1/2}$ (`Lemma 9`, `icml2026_final-v2.tex:965-967`):
$\sum_{k \in [a, b]} \mathbf{1}_{k > 0} k^{-1/2} \le 2\sqrt{b}$. -/
theorem sum_Ico_inv_sqrt_le (a b : ℕ) :
    ∑ k ∈ Finset.Ico a (b + 1), (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) ≤ 2 * Real.sqrt b := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / Real.sqrt k
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; split_ifs <;> [exact le_rfl; positivity]
  have hsub : Finset.Ico a (b + 1) \ {0} ⊆ Finset.Ico 1 (b + 1) := by
    intro k hk; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hk ⊢; omega
  have hsum_drop0 : ∑ k ∈ Finset.Ico a (b + 1), f k ≤
      ∑ k ∈ Finset.Ico 1 (b + 1), (1 / Real.sqrt k) := by
    have hsplit : ∑ k ∈ Finset.Ico a (b + 1), f k =
        ∑ k ∈ Finset.Ico a (b + 1) \ {0}, f k := by
      by_cases h0 : 0 ∈ Finset.Ico a (b + 1)
      · rw [← Finset.add_sum_erase (Finset.Ico a (b + 1)) f h0]; simp [f, Finset.erase_eq]
      · simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0]
    rw [hsplit]
    calc ∑ k ∈ Finset.Ico a (b + 1) \ {0}, f k
        ≤ ∑ k ∈ Finset.Ico 1 (b + 1), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nonneg k
      _ = ∑ k ∈ Finset.Ico 1 (b + 1), (1 / Real.sqrt k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; simp [f, show k ≠ 0 by omega]
  have hterm : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / Real.sqrt k ≤ 2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
    have hsq_diff :
        (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) = 1 := by
      have hsq1 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have hsq2 : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hk1
      nlinarith
    have hle_sqrt : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
    have hdiff_nonneg : 0 ≤ Real.sqrt k - Real.sqrt ((k : ℝ) - 1) := sub_nonneg.mpr hle_sqrt
    calc (1 : ℝ) / Real.sqrt k
        = ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) *
            (Real.sqrt k - Real.sqrt ((k : ℝ) - 1))) / Real.sqrt k := by rw [hsq_diff]
      _ ≤ ((2 * Real.sqrt k) * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1))) / Real.sqrt k :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hdiff_nonneg) hsqrt_pos.le
      _ = 2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) := by field_simp
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico 1 (n + 1), (2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1))) =
        2 * Real.sqrt n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
  calc ∑ k ∈ Finset.Ico a (b + 1), f k
      ≤ ∑ k ∈ Finset.Ico 1 (b + 1), (1 / Real.sqrt k) := hsum_drop0
    _ ≤ ∑ k ∈ Finset.Ico 1 (b + 1), (2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1))) :=
        Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_Ico.mp hk).1
    _ = 2 * Real.sqrt b := htele b

end CumulativeAdv

end Papers.arxiv_2509_08933

end
end
