module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20932.StreamDiscrepancy

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.HasLaw

/-!
# Online Two-Sample Discrepancy Thinning (Theorem 1)

Formalizes Section 1 (`\label{main}`, lines 121–168) of Smirnov and Vershynin, *Thinning to
improve two-sample discrepancy* (`arXiv:2506.20932`), under standard Lean axioms:
* Fair coin-flip stopping time and `L²` unprocessed-sample bound (`countTrue`, `countFalse`,
  `coinStopSteps`, `unprocessed_coinStopSteps_eq_abs_sum`, `integral_unprocessed_coinStopSteps_le`).
* Causal online two-sample thinning algorithm (`OnlineTwoSampleAlg`, `evalTwoSampleKeepX`,
  `evalTwoSampleKeepY`, Borel measurability, tail discard, and retained-history causality).
* Main Theorem 1 (`twoSampleDiscrepancyConst`, `exists_online_two_sample_discrepancy_thinning`)
  and active-regime non-vacuity witness (`exists_nontrivial_twoSampleMain_witness`).

## Source correspondence
* `main.tex` (`arXiv:2506.20932`), Section 1, Theorem 1
  `\label{main}`.
-/

public section

namespace Papers.arxiv_2506_20932

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Fair coin-flip prefix counts, stopping time, and `L²` unprocessed-tail bound -/

private def countBool {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k ∧ c t = b).card

/-- Number of `true` (`+1`, `X`-sample) outcomes among the first `k` coin flips. -/
def countTrue {n : ℕ} (c : Fin (2 * n) → Bool) (k : ℕ) : ℕ := countBool true c k
theorem countTrue_def {n : ℕ} (c : Fin (2 * n) → Bool) (k : ℕ) :
    countTrue c k = (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k ∧ c t = true).card := by
  rfl

/-- Number of `false` (`-1`, `Y`-sample) outcomes among the first `k` coin flips. -/
def countFalse {n : ℕ} (c : Fin (2 * n) → Bool) (k : ℕ) : ℕ := countBool false c k
theorem countFalse_def {n : ℕ} (c : Fin (2 * n) → Bool) (k : ℕ) :
    countFalse c k =
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k ∧ c t = false).card := by rfl

@[simp] theorem countTrue_zero {n : ℕ} (c : Fin (2 * n) → Bool) : countTrue c 0 = 0 := by
  simp [countTrue, countBool]
@[simp] theorem countFalse_zero {n : ℕ} (c : Fin (2 * n) → Bool) : countFalse c 0 = 0 := by
  simp [countFalse, countBool]

private lemma countBool_mono {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) {j k : ℕ} (hjk : j ≤ k) :
    countBool b c j ≤ countBool b c k := Finset.card_le_card fun _ ht ↦
  let ⟨hu, hlt, hb⟩ := Finset.mem_filter.mp ht; Finset.mem_filter.mpr ⟨hu, hlt.trans_le hjk, hb⟩

private lemma countBool_succ_of_lt {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) {k : ℕ}
    (hk : k < 2 * n) :
    countBool b c (k + 1) = countBool b c k + if c ⟨k, hk⟩ = b then 1 else 0 := by
  dsimp only [countBool]
  have hsub : (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k + 1 ∧ c t = b) =
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k ∧ c t = b) ∪
        if c ⟨k, hk⟩ = b then {⟨k, hk⟩} else ∅ := by
    ext t; split_ifs with hb <;> simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Finset.notMem_empty, or_false, Fin.ext_iff]
    · exact ⟨fun ⟨h, ht⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h ↦ Or.inl ⟨h, ht⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨h, ht⟩ ↦ ⟨Nat.lt_succ_of_lt h, ht⟩)
          fun h ↦ ⟨by omega, by subst h; exact hb⟩⟩
    · exact ⟨fun ⟨h, ht⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp h).elim id fun heq ↦
          (hb ((congrArg c (Fin.ext heq)).symm.trans ht)).elim, ht⟩,
        fun ⟨h, ht⟩ ↦ ⟨Nat.lt_succ_of_lt h, ht⟩⟩
  rw [hsub, Finset.card_union_of_disjoint (by split_ifs <;> simp [Finset.disjoint_singleton_right])]
  split_ifs <;> simp

private lemma countBool_lt_of_lt {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool)
    {t : Fin (2 * n)} {k : ℕ} (htk : (t : ℕ) < k) (hb : c t = b) :
    countBool b c (t : ℕ) < countBool b c k := by
  have h1 := countBool_succ_of_lt b c t.isLt
  have h2 := countBool_mono b c (show (t : ℕ) + 1 ≤ k from htk)
  have hb' : c ⟨(t : ℕ), t.isLt⟩ = b := hb; simp [hb'] at h1; omega

private lemma countBool_inj {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) {t₁ t₂ : Fin (2 * n)}
    (hb₁ : c t₁ = b) (hb₂ : c t₂ = b) (heq : countBool b c (t₁ : ℕ) = countBool b c (t₂ : ℕ)) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact (ne_of_lt (countBool_lt_of_lt b c h hb₁) heq).elim
  · exact h
  · exact (ne_of_gt (countBool_lt_of_lt b c h hb₂) heq).elim

private lemma exists_step_of_lt_countBool {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) {k m : ℕ}
    (hk : k ≤ 2 * n) (hm : m < countBool b c k) :
    ∃ t : Fin (2 * n), (t : ℕ) < k ∧ c t = b ∧ countBool b c (t : ℕ) = m := by
  induction k with
  | zero => simp [countBool] at hm
  | succ k ih =>
    have hlt : k < 2 * n := Nat.lt_of_succ_le hk; rw [countBool_succ_of_lt b c hlt] at hm
    by_cases hb : c ⟨k, hlt⟩ = b
    · simp only [hb, ↓reduceIte, Order.lt_add_one_iff] at hm
      rcases Nat.lt_or_eq_of_le hm with h | rfl
      · obtain ⟨t, htk, hct, hcnt⟩ := ih hlt.le h; exact ⟨t, Nat.lt_succ_of_lt htk, hct, hcnt⟩
      · exact ⟨⟨k, hlt⟩, Nat.lt_succ_self k, hb, rfl⟩
    · simp only [hb, ↓reduceIte, add_zero] at hm
      obtain ⟨t, htk, hct, hcnt⟩ := ih hlt.le hm; exact ⟨t, Nat.lt_succ_of_lt htk, hct, hcnt⟩

/-- Among the first `k ≤ 2 * n` flips, `countTrue c k + countFalse c k = k`. -/
theorem countTrue_add_countFalse {n : ℕ} (c : Fin (2 * n) → Bool) {k : ℕ} (hk : k ≤ 2 * n) :
    countTrue c k + countFalse c k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < 2 * n := Nat.lt_of_succ_le hk
    simp only [countTrue, countFalse, countBool_succ_of_lt _ c hlt] at ih ⊢
    have := ih hlt.le; cases c ⟨k, hlt⟩ <;> simp <;> omega

/-- Stopping time `τ ≤ 2 * n`: active steps before `countTrue` or `countFalse` reaches `n`. -/
def coinStopSteps {n : ℕ} (c : Fin (2 * n) → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (2 * n) ↦ countTrue c (t : ℕ) < n ∧ countFalse c (t : ℕ) < n).card
theorem coinStopSteps_def {n : ℕ} (c : Fin (2 * n) → Bool) :
    coinStopSteps c = (Finset.univ.filter
      fun t : Fin (2 * n) ↦ countTrue c (t : ℕ) < n ∧ countFalse c (t : ℕ) < n).card := by rfl

/-- `coinStopSteps c` never exceeds `2 * n`. -/
theorem coinStopSteps_le {n : ℕ} (c : Fin (2 * n) → Bool) : coinStopSteps c ≤ 2 * n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))

/-- Predictable characterization: `k < coinStopSteps c` iff both counts before `k` are `< n`. -/
theorem lt_coinStopSteps_iff {n : ℕ} (c : Fin (2 * n) → Bool) (k : ℕ) :
    k < coinStopSteps c ↔ countTrue c k < n ∧ countFalse c k < n := by
  let S := Finset.univ.filter
    fun t : Fin (2 * n) ↦ countTrue c (t : ℕ) < n ∧ countFalse c (t : ℕ) < n
  change k < S.card ↔ countTrue c k < n ∧ countFalse c k < n
  refine ⟨fun hk ↦ ?_, fun ⟨hT, hF⟩ ↦ ?_⟩
  · by_contra hnot; have hk_lt : k < 2 * n := lt_of_lt_of_le hk (coinStopSteps_le c)
    have hsub : S ⊆ Finset.Iio ⟨k, hk_lt⟩ := fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨_, hTt, hFt⟩
      exact Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (lt_of_not_ge fun hge ↦ hnot
        ⟨lt_of_le_of_lt (countBool_mono true c hge) hTt,
          lt_of_le_of_lt (countBool_mono false c hge) hFt⟩))
    have hcard : S.card ≤ k := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio _)
    omega
  · have hk_lt : k < 2 * n := lt_of_not_ge fun hge ↦ by
      have h1 := countBool_mono true c hge; have h2 := countBool_mono false c hge
      have hsum := countTrue_add_countFalse c (le_refl (2 * n))
      change countBool true c k < n at hT; change countBool false c k < n at hF
      change countBool true c (2 * n) + countBool false c (2 * n) = 2 * n at hsum; omega
    have hsub : Finset.Iic ⟨k, hk_lt⟩ ⊆ S := fun t ht ↦ by
      have htk : (t : ℕ) ≤ k := Fin.le_def.mp (Finset.mem_Iic.mp ht)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (countBool_mono true c htk) hT,
        lt_of_le_of_lt (countBool_mono false c htk) hF⟩
    have hcard : k + 1 ≤ S.card := (Fin.card_Iic _).symm.trans_le (Finset.card_le_card hsub)
    omega

/-- For `1 ≤ n`, at least one coin flip occurs before stopping (`1 ≤ coinStopSteps c`). -/
theorem one_le_coinStopSteps {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n) → Bool) :
    1 ≤ coinStopSteps c :=
  Nat.succ_le_of_lt ((lt_coinStopSteps_iff c 0).mpr ⟨by simp; omega, by simp; omega⟩)

private lemma countBool_coinStopSteps_le {n : ℕ} (b : Bool) (c : Fin (2 * n) → Bool) :
    countBool b c (coinStopSteps c) ≤ n := by
  rcases Nat.eq_zero_or_pos (coinStopSteps c) with h0 | hpos
  · simp [h0, countBool]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : k < 2 * n := Nat.lt_of_succ_le (hk ▸ coinStopSteps_le c)
    have hstop := (lt_coinStopSteps_iff c k).mp (by omega)
    rw [hk, countBool_succ_of_lt b c hlt]; cases b
    · have : countBool false c k < n := hstop.2; split_ifs <;> omega
    · have : countBool true c k < n := hstop.1; split_ifs <;> omega

/-- At `coinStopSteps c`, `countTrue` is at most `n`. -/
theorem countTrue_coinStopSteps_le {n : ℕ} (c : Fin (2 * n) → Bool) :
    countTrue c (coinStopSteps c) ≤ n := countBool_coinStopSteps_le true c
/-- At `coinStopSteps c`, `countFalse` is at most `n`. -/
theorem countFalse_coinStopSteps_le {n : ℕ} (c : Fin (2 * n) → Bool) :
    countFalse c (coinStopSteps c) ≤ n := countBool_coinStopSteps_le false c

/-- At `coinStopSteps c`, the larger of `countTrue` and `countFalse` equals `n`. -/
theorem max_count_coinStopSteps_eq {n : ℕ} (c : Fin (2 * n) → Bool) :
    max (countTrue c (coinStopSteps c)) (countFalse c (coinStopSteps c)) = n := by
  have hnot := mt (lt_coinStopSteps_iff c (coinStopSteps c)).mpr (Nat.lt_irrefl _)
  have h1 := countTrue_coinStopSteps_le c; have h2 := countFalse_coinStopSteps_le c; omega

private lemma sum_pm_one_before_eq_sub {n : ℕ} (c : Fin (2 * n) → Bool) {k : ℕ} (hk : k ≤ 2 * n) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ (t : ℕ) < k),
      if c t then (1 : ℝ) else -1) = (countTrue c k : ℝ) - (countFalse c k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < 2 * n := Nat.lt_of_succ_le hk
    have hset : (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter fun t : Fin (2 * n) ↦ (t : ℕ) < k) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    dsimp only [countTrue, countFalse] at ih ⊢
    rw [hset, Finset.sum_insert (by simp), ih hlt.le,
      countBool_succ_of_lt true c hlt, countBool_succ_of_lt false c hlt]
    cases c ⟨k, hlt⟩ <;> simp <;> ring

/-- **Deterministic unprocessed-sample identity.** The number `2 * n - coinStopSteps c` of unpulled
sample points equals `|∑_{t < coinStopSteps c} (±1)|`. -/
theorem unprocessed_coinStopSteps_eq_abs_sum {n : ℕ} (c : Fin (2 * n) → Bool) :
    ((2 * n - coinStopSteps c : ℕ) : ℝ) =
      |∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ (t : ℕ) < coinStopSteps c),
        if c t then (1 : ℝ) else -1| := by
  have hle := coinStopSteps_le c; have hmax := max_count_coinStopSteps_eq c
  have h1 := countTrue_coinStopSteps_le c; have h2 := countFalse_coinStopSteps_le c
  have hadd : (countTrue c (coinStopSteps c) : ℝ) + countFalse c (coinStopSteps c) =
      coinStopSteps c := by exact_mod_cast countTrue_add_countFalse c hle
  rw [sum_pm_one_before_eq_sub c hle, Nat.cast_sub hle]
  rcases le_total (countFalse c (coinStopSteps c)) (countTrue c (coinStopSteps c)) with hle' | hle'
  · have hT : (countTrue c (coinStopSteps c) : ℝ) = n := by exact_mod_cast (by omega : _ = n)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle'))]; push_cast; linarith
  · have hF : (countFalse c (coinStopSteps c) : ℝ) = n := by exact_mod_cast (by omega : _ = n)
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle'))]; push_cast; linarith

private lemma measurable_posBool : Measurable fun x : ℝ ↦ decide (0 < x) :=
  (show (fun x : ℝ ↦ decide (0 < x)) = fun x ↦ if 0 < x then true else false by
    ext x; by_cases h : 0 < x <;> simp [h]) ▸
    Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma integral_fairCoin_pm_zero :
    ∫ b : Bool, (if b then (1 : ℝ) else -1)
      ∂(Measure.map (fun x : ℝ ↦ decide (0 < x)) TauCeti.Probability.rademacherMeasure) = 0 := by
  rw [integral_map measurable_posBool.aemeasurable
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable]
  let g : ℝ → ℝ := fun x ↦ if decide (0 < x) then (1 : ℝ) else -1
  have hd (a : ℝ) : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := g) (by simp [eNorm_lt_top])).smul_measure ENNReal.coe_ne_top
  change ∫ x : ℝ, g x ∂TauCeti.Probability.rademacherMeasure = 0
  rw [TauCeti.Probability.rademacherMeasure_eq, integral_add_measure (hd _) (hd _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  norm_num [g]

/-- **Expected unprocessed-sample bound (`O(√n)`).** Under i.i.d. Rademacher coin flips `ε`, at most
`√(2n)` points are left uninspected after one sample reaches `n` draws. -/
theorem integral_unprocessed_coinStopSteps_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ε : Fin (2 * n) → Ω → ℝ}
    (hε_law : ∀ t, HasLaw (ε t) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) :
    ∫ ω, ((2 * n - coinStopSteps (fun t ↦ decide (0 < ε t ω)) : ℕ) : ℝ) ∂P ≤
      Real.sqrt (2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let μC := Measure.map (fun x : ℝ ↦ decide (0 < x)) TauCeti.Probability.rademacherMeasure
    let _ : IsProbabilityMeasure μC :=
      (Measure.isProbabilityMeasure_map_iff measurable_posBool.aemeasurable).mpr inferInstance
    let μB : Measure (Fin (2 * n) → Bool) := Measure.pi fun _ : Fin (2 * n) ↦ μC
    have hc_pi : HasLaw (fun ω t ↦ decide (0 < ε t ω)) μB P :=
      (hε_indep.comp (fun _ ↦ fun x : ℝ ↦ decide (0 < x)) fun _ ↦ measurable_posBool).hasLaw_pi
        fun t ↦ (hasLaw_map measurable_posBool.aemeasurable).fun_comp (hε_law t)
    rw [show (∫ ω, ((2 * n - coinStopSteps (fun t ↦ decide (0 < ε t ω)) : ℕ) : ℝ) ∂P) =
        ∫ c : Fin (2 * n) → Bool, ((2 * n - coinStopSteps c : ℕ) : ℝ) ∂μB from
      hc_pi.integral_comp (f := fun c : Fin (2 * n) → Bool ↦ ((2 * n - coinStopSteps c : ℕ) : ℝ))
        Measurable.of_discrete.aestronglyMeasurable]
    let pm : Bool → ℝ := fun b ↦ if b then 1 else -1
    let M : ℕ → (Fin (2 * n) → Bool) → ℝ := fun k c ↦
      ∑ t : Fin (2 * n), if (t : ℕ) < k ∧ (t : ℕ) < coinStopSteps c then pm (c t) else 0
    have hstep : ∀ k ≤ 2 * n, ∫ c, (M k c) ^ 2 ∂μB ≤ (k : ℝ) := by
      intro k hk; induction k with
      | zero => simp [M]
      | succ k ih =>
        have hlt : k < 2 * n := Nat.lt_of_succ_le hk; let t₀ : Fin (2 * n) := ⟨k, hlt⟩
        let π_pref : (Fin (2 * n) → Bool) → (Fin k → Bool) := fun c j ↦ c ⟨j.1, j.2.trans hlt⟩
        have hind : IndepFun π_pref (fun c : Fin (2 * n) → Bool ↦ c t₀) μB :=
          ((iIndepFun_pi (μ := fun _ : Fin (2 * n) ↦ μC) (X := fun _ ↦ id)
            fun _ ↦ aemeasurable_id).indepFun_set {s : Fin (2 * n) | (s : ℕ) < k} {t₀}
            (Set.disjoint_singleton_right.mpr (by simp [t₀])) fun s ↦ measurable_pi_apply s).comp
            (show Measurable fun f : {s : Fin (2 * n) // (s : ℕ) < k} → Bool ↦
                fun j : Fin k ↦ f ⟨⟨j.1, j.2.trans hlt⟩, j.2⟩ from Measurable.of_discrete)
            (show Measurable fun f : ({t₀} : Set (Fin (2 * n))) → Bool ↦ f ⟨t₀, rfl⟩ from
              Measurable.of_discrete)
        have hpair := hind.hasLaw_prod (hasLaw_map Measurable.of_discrete.aemeasurable)
          (measurePreserving_eval (fun _ : Fin (2 * n) ↦ μC) t₀).hasLaw
        let pad : (Fin k → Bool) → (Fin (2 * n) → Bool) :=
          fun u s ↦ if hs : (s : ℕ) < k then u ⟨s.1, hs⟩ else true
        have hstop_eq (c : Fin (2 * n) → Bool) {r : ℕ} (hr : r ≤ k) :
            (r < coinStopSteps c) ↔ (r < coinStopSteps (pad (π_pref c))) := by
          have hcnt (b : Bool) : countBool b c r = countBool b (pad (π_pref c)) r := by
            simp only [countBool]; congr 1; ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun hsr ↦ by simp [pad, hsr.trans_le hr, π_pref]
          rw [lt_coinStopSteps_iff, lt_coinStopSteps_iff, countTrue, countTrue, countFalse,
            countFalse, hcnt true, hcnt false]
        let gPref : (Fin k → Bool) → ℝ := fun u ↦
          M k (pad u) * (if k < coinStopSteps (pad u) then 1 else 0)
        have hgPref_eq (c : Fin (2 * n) → Bool) :
            gPref (π_pref c) = M k c * (if k < coinStopSteps c then 1 else 0) := by
          dsimp only [gPref, M]; congr 1
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases htk : (t : ℕ) < k
            · simp only [← hstop_eq c htk.le, htk, true_and, pad, ↓reduceDIte, π_pref]
            · simp [htk]
          · simp only [← hstop_eq c le_rfl]
        have hM_succ (c : Fin (2 * n) → Bool) : M (k + 1) c = M k c +
            (if k < coinStopSteps c then 1 else 0) * pm (c t₀) := by
          rw [← sub_eq_iff_eq_add', show M (k + 1) c - M k c = ∑ t : Fin (2 * n),
            ((if (t : ℕ) < k + 1 ∧ (t : ℕ) < coinStopSteps c then pm (c t) else 0) -
              if (t : ℕ) < k ∧ (t : ℕ) < coinStopSteps c then pm (c t) else 0) from
            (Finset.sum_sub_distrib _ _).symm, Finset.sum_eq_single t₀
            (fun t _ hne ↦ by
              have hne' : (t : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
              simp only [Nat.lt_succ_iff_lt_or_eq, hne', or_false, sub_self])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [t₀, lt_add_one, true_and, lt_self_iff_false, false_and, ↓reduceIte, sub_zero]
          split_ifs <;> ring
        have hcross_zero : ∫ c, 2 * (gPref (π_pref c) * pm (c t₀)) ∂μB = 0 := by
          rw [integral_const_mul,
            show (∫ a, gPref (π_pref a) * pm (a t₀) ∂μB) =
              ∫ a, ((fun q : (Fin k → Bool) × Bool ↦ gPref q.1 * pm q.2) ∘
                fun ω ↦ (π_pref ω, eval t₀ ω)) a ∂μB from rfl,
            hpair.integral_comp Measurable.of_discrete.aestronglyMeasurable, integral_prod_mul,
            integral_fairCoin_pm_zero, mul_zero, mul_zero]
        have hle_pt (c : Fin (2 * n) → Bool) :
            (M (k + 1) c) ^ 2 ≤ ((M k c) ^ 2 + 1) + 2 * (gPref (π_pref c) * pm (c t₀)) := by
          rw [hM_succ c, hgPref_eq c]
          have : (pm (c t₀)) ^ 2 = 1 := by cases c t₀ <;> norm_num [pm]
          split_ifs <;> nlinarith
        refine (integral_mono Integrable.of_finite Integrable.of_finite hle_pt).trans ?_
        rw [integral_add Integrable.of_finite Integrable.of_finite, hcross_zero, add_zero,
          integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
          one_smul, Nat.cast_add, Nat.cast_one]
        exact add_le_add (ih hlt.le) le_rfl
    let R := Real.sqrt (2 * (n : ℝ)); have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hpt (c : Fin (2 * n) → Bool) :
        ((2 * n - coinStopSteps c : ℕ) : ℝ) ≤ ((M (2 * n) c) ^ 2 + 2 * (n : ℝ)) / (2 * R) := by
      have heq : ((2 * n - coinStopSteps c : ℕ) : ℝ) = |M (2 * n) c| := by
        rw [unprocessed_coinStopSteps_eq_abs_sum, Finset.sum_filter]
        dsimp only [M, pm]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [t.isLt, true_and]
      rw [heq, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|M (2 * n) c| - R), sq_abs (M (2 * n) c)]
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans ?_
    rw [integral_div, integral_add Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have hstep2n : ∫ c, (M (2 * n) c) ^ 2 ∂μB ≤ 2 * (n : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hstep (2 * n) le_rfl
    refine (div_le_div_of_nonneg_right (add_le_add hstep2n le_rfl) (by positivity)).trans_eq ?_
    rw [← hR_sq, Real.sqrt_sq hR_pos.le]; have := hR_pos.ne'; field_simp; ring

/-! ### Causal online two-sample thinning algorithm (`OnlineTwoSampleAlg`) -/

private lemma measurable_of_finite_fiber {E α β : Type*} [MeasurableSpace E] [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] [MeasurableSpace β] {γ : E → α} (hγ : Measurable γ)
    {F : E → β} {G : α → E → β} (hG : ∀ a, Measurable (G a)) (hF : ∀ x, F x = G (γ x) x) :
    Measurable F := fun S hS ↦ by
  have hpre : F ⁻¹' S = ⋃ a : α, (γ ⁻¹' {a}) ∩ (G a ⁻¹' S) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨γ x, rfl, (hF x) ▸ hx⟩, fun ⟨a, ha, hx⟩ ↦ (hF x).symm ▸ (ha.symm ▸ hx)⟩
  have : Countable α := Finite.to_countable
  exact hpre ▸ MeasurableSet.iUnion fun a ↦
    ((measurableSet_singleton a).preimage hγ).inter (hG a hS)

/-- Causal randomized online two-sample thinning algorithm on `X, Y : Fin n → Fin d → ℝ`. -/
structure OnlineTwoSampleAlg.{u} (d n : ℕ) (Ξ : Type u) [MeasurableSpace Ξ] where
  /-- Coin-flip selector (`true` = next unseen `X`, `false` = next unseen `Y`). -/
  coin : Fin (2 * n) → Ξ → Bool
  /-- Measurability of each step's coin-flip selector. -/
  hCoinMeas : ∀ t, Measurable (coin t)
  /-- Retained-online stream thinning rule on tagged items `(point, ±1)`. -/
  keep : (t : Fin (2 * n)) → Ξ → (Fin ((t : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool
  /-- Retained-online causality and Borel measurability of `keep`. -/
  hOnline : IsRetainedOnlineStreamRule keep

/-- Tagged point `(x_t, ±1)` revealed at step `t < coinStopSteps c`. -/
def twoSamplePrefixItem {d n : ℕ} (c : Fin (2 * n) → Bool) (X Y : Fin n → Fin d → ℝ)
    (t : Fin (2 * n)) (ht : (t : ℕ) < coinStopSteps c) : (Fin d → ℝ) × ℝ :=
  if c t then (X ⟨countTrue c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).1⟩, 1)
  else (Y ⟨countFalse c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).2⟩, -1)
theorem twoSamplePrefixItem_def {d n : ℕ} (c : Fin (2 * n) → Bool) (X Y : Fin n → Fin d → ℝ)
    (t : Fin (2 * n)) (ht : (t : ℕ) < coinStopSteps c) :
    twoSamplePrefixItem c X Y t ht =
      if c t then (X ⟨countTrue c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).1⟩, 1)
      else (Y ⟨countFalse c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).2⟩, -1) := by rfl

/-- Step-`t` keep decision of `alg` (`false` once `coinStopSteps` is reached). -/
def evalTwoSampleStepKeep {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (t : Fin (2 * n)) : Bool :=
  if ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) then
    alg.keep t ξ (fun j ↦ twoSamplePrefixItem (fun s ↦ alg.coin s ξ) X Y
      ⟨j.1, Nat.lt_of_lt_of_le j.2 t.isLt⟩ (Nat.lt_of_lt_of_le j.2 ht))
  else false
theorem evalTwoSampleStepKeep_def {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (t : Fin (2 * n)) :
    evalTwoSampleStepKeep alg ξ X Y t =
      if ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) then
        alg.keep t ξ (fun j ↦ twoSamplePrefixItem (fun s ↦ alg.coin s ξ) X Y
          ⟨j.1, Nat.lt_of_lt_of_le j.2 t.isLt⟩ (Nat.lt_of_lt_of_le j.2 ht))
      else false := by rfl

private def evalTwoSampleKeepSide {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (b : Bool)
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (i : Fin n) : Bool :=
  decide (∃ t : Fin (2 * n), (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) ∧
    alg.coin t ξ = b ∧ countBool b (fun s ↦ alg.coin s ξ) (t : ℕ) = (i : ℕ) ∧
    evalTwoSampleStepKeep alg ξ X Y t = true)

/-- Keep indicator for `X i` under `alg`. -/
def evalTwoSampleKeepX {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (i : Fin n) : Bool :=
  evalTwoSampleKeepSide true alg ξ X Y i
theorem evalTwoSampleKeepX_def {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (i : Fin n) :
    evalTwoSampleKeepX alg ξ X Y i =
      decide (∃ t : Fin (2 * n), (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) ∧
        alg.coin t ξ = true ∧ countTrue (fun s ↦ alg.coin s ξ) (t : ℕ) = (i : ℕ) ∧
        evalTwoSampleStepKeep alg ξ X Y t = true) := by rfl
@[simp] theorem evalTwoSampleKeepX_eq_true_iff {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (i : Fin n) :
    evalTwoSampleKeepX alg ξ X Y i = true ↔
      ∃ t : Fin (2 * n), (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) ∧
        alg.coin t ξ = true ∧ countTrue (fun s ↦ alg.coin s ξ) (t : ℕ) = (i : ℕ) ∧
        evalTwoSampleStepKeep alg ξ X Y t = true := by
  rw [evalTwoSampleKeepX_def, decide_eq_true_eq]

/-- Keep indicator for `Y j` under `alg`. -/
def evalTwoSampleKeepY {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (j : Fin n) : Bool :=
  evalTwoSampleKeepSide false alg ξ X Y j
theorem evalTwoSampleKeepY_def {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (j : Fin n) :
    evalTwoSampleKeepY alg ξ X Y j =
      decide (∃ t : Fin (2 * n), (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) ∧
        alg.coin t ξ = false ∧ countFalse (fun s ↦ alg.coin s ξ) (t : ℕ) = (j : ℕ) ∧
        evalTwoSampleStepKeep alg ξ X Y t = true) := by rfl
@[simp] theorem evalTwoSampleKeepY_eq_true_iff {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) (j : Fin n) :
    evalTwoSampleKeepY alg ξ X Y j = true ↔
      ∃ t : Fin (2 * n), (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ) ∧
        alg.coin t ξ = false ∧ countFalse (fun s ↦ alg.coin s ξ) (t : ℕ) = (j : ℕ) ∧
        evalTwoSampleStepKeep alg ξ X Y t = true := by
  rw [evalTwoSampleKeepY_def, decide_eq_true_eq]

private lemma evalTwoSampleKeepSide_at_step {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (b : Bool)
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ)
    {t : Fin (2 * n)} (ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ))
    (hb : alg.coin t ξ = b) {i : Fin n}
    (hi : countBool b (fun s ↦ alg.coin s ξ) (t : ℕ) = (i : ℕ)) :
    evalTwoSampleKeepSide b alg ξ X Y i = evalTwoSampleStepKeep alg ξ X Y t := by
  apply Bool.eq_iff_iff.mpr; simp only [evalTwoSampleKeepSide, decide_eq_true_eq]
  exact ⟨fun ⟨t', _, hb', hi', hk'⟩ ↦
    countBool_inj b (fun s ↦ alg.coin s ξ) hb' hb (hi'.trans hi.symm) ▸ hk',
    fun hk ↦ ⟨t, ht, hb, hi, hk⟩⟩

private lemma evalTwoSampleKeepSide_eq_false_of_ge {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (b : Bool) (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) {i : Fin n}
    (hi : countBool b (fun s ↦ alg.coin s ξ) (coinStopSteps (fun s ↦ alg.coin s ξ)) ≤ (i : ℕ)) :
    evalTwoSampleKeepSide b alg ξ X Y i = false := by
  rw [Bool.eq_false_iff]; intro h; obtain ⟨t, ht, hb, hcnt, _⟩ := of_decide_eq_true h
  have := countBool_lt_of_lt b (fun s ↦ alg.coin s ξ) ht hb; omega

/-- Uninspected `X`-points (with index `≥ countTrue` at `coinStopSteps`) are discarded. -/
theorem evalTwoSampleKeepX_eq_false_of_ge {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) {i : Fin n}
    (hi : countTrue (fun s ↦ alg.coin s ξ) (coinStopSteps (fun s ↦ alg.coin s ξ)) ≤ (i : ℕ)) :
    evalTwoSampleKeepX alg ξ X Y i = false := evalTwoSampleKeepSide_eq_false_of_ge true alg ξ X Y hi

/-- Uninspected `Y`-points (with index `≥ countFalse` at `coinStopSteps`) are discarded. -/
theorem evalTwoSampleKeepY_eq_false_of_ge {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ) {j : Fin n}
    (hj : countFalse (fun s ↦ alg.coin s ξ) (coinStopSteps (fun s ↦ alg.coin s ξ)) ≤ (j : ℕ)) :
    evalTwoSampleKeepY alg ξ X Y j = false :=
  evalTwoSampleKeepSide_eq_false_of_ge false alg ξ X Y hj

private lemma measurable_evalTwoSampleKeepSide {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (b : Bool) (alg : OnlineTwoSampleAlg d n Ξ) :
    Measurable fun p : Ξ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      evalTwoSampleKeepSide b alg p.1 p.2.1 p.2.2 := by
  have hcoin : Measurable fun p : Ξ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      fun s ↦ alg.coin s p.1 := Measurable.of_eval fun s ↦ (alg.hCoinMeas s).comp measurable_fst
  have hstep (t : Fin (2 * n)) :
      Measurable fun p : Ξ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
        evalTwoSampleStepKeep alg p.1 p.2.1 p.2.2 t :=
    measurable_of_finite_fiber hcoin (G := fun c p ↦ if ht : (t : ℕ) < coinStopSteps c then
        alg.keep t p.1 (fun j ↦ twoSamplePrefixItem c p.2.1 p.2.2
          ⟨j.1, Nat.lt_of_lt_of_le j.2 t.isLt⟩ (Nat.lt_of_lt_of_le j.2 ht)) else false)
      (fun c ↦ by
        split_ifs with ht
        · exact ((isRetainedOnlineStreamRule_iff.mp alg.hOnline).1 t).comp
            (measurable_fst.prodMk (Measurable.of_eval fun j ↦ by
              cases c ⟨j.1, Nat.lt_of_lt_of_le j.2 t.isLt⟩
              · exact ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)).prodMk
                  measurable_const
              · exact ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
                  measurable_const))
        · exact measurable_const)
      (fun _ ↦ rfl)
  exact Measurable.of_eval fun i ↦ measurable_of_finite_fiber
    (hcoin.prodMk (Measurable.of_eval hstep)) (G := fun cq _ ↦ decide (∃ t : Fin (2 * n),
      (t : ℕ) < coinStopSteps cq.1 ∧ cq.1 t = b ∧ countBool b cq.1 (t : ℕ) = (i : ℕ) ∧
        cq.2 t = true))
    (fun _ ↦ measurable_const) (fun _ ↦ rfl)

/-- `evalTwoSampleKeepX alg` is jointly Borel measurable in `(ξ, X, Y)`. -/
@[fun_prop] theorem measurable_evalTwoSampleKeepX {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) :
    Measurable fun p : Ξ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      evalTwoSampleKeepX alg p.1 p.2.1 p.2.2 := measurable_evalTwoSampleKeepSide true alg

/-- `evalTwoSampleKeepY alg` is jointly Borel measurable in `(ξ, X, Y)`. -/
@[fun_prop] theorem measurable_evalTwoSampleKeepY {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) :
    Measurable fun p : Ξ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      evalTwoSampleKeepY alg p.1 p.2.1 p.2.2 := measurable_evalTwoSampleKeepSide false alg

private lemma evalTwoSampleStepKeep_eq_evalOnlineKeep {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ)
    {s : Fin (2 * n) → (Fin d → ℝ) × ℝ}
    (hs : ∀ (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps (fun u ↦ alg.coin u ξ)),
      s r = twoSamplePrefixItem (fun u ↦ alg.coin u ξ) X Y r hr)
    {t : Fin (2 * n)} (ht : (t : ℕ) < coinStopSteps (fun u ↦ alg.coin u ξ)) :
    evalTwoSampleStepKeep alg ξ X Y t = evalOnlineKeep alg.keep ξ s t := by
  rw [evalTwoSampleStepKeep_def, dite_eq_left_of_eq_true (eq_true ht), evalOnlineKeep_apply]
  congr 1; ext j <;> simp [streamPrefix_apply,
    (hs ⟨j.1, Nat.lt_of_lt_of_le j.2 t.isLt⟩ (Nat.lt_of_lt_of_le j.2 ht)).symm]

private lemma evalTwoSampleKeepSide_congr_of_retained {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (b : Bool) (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) {X₁ Y₁ X₂ Y₂ : Fin n → Fin d → ℝ}
    {t : Fin (2 * n)} (ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ))
    (hc : alg.coin t ξ = b) {k : Fin n}
    (hk : countBool b (fun s ↦ alg.coin s ξ) (t : ℕ) = (k : ℕ))
    (hcurSide : (if b then X₁ else Y₁) k = (if b then X₂ else Y₂) k)
    (hprevX : ∀ i' : Fin n, (i' : ℕ) < countTrue (fun s ↦ alg.coin s ξ) (t : ℕ) →
      evalTwoSampleKeepX alg ξ X₁ Y₁ i' = evalTwoSampleKeepX alg ξ X₂ Y₂ i' ∧
      (evalTwoSampleKeepX alg ξ X₁ Y₁ i' = true → X₁ i' = X₂ i'))
    (hprevY : ∀ j' : Fin n, (j' : ℕ) < countFalse (fun s ↦ alg.coin s ξ) (t : ℕ) →
      evalTwoSampleKeepY alg ξ X₁ Y₁ j' = evalTwoSampleKeepY alg ξ X₂ Y₂ j' ∧
      (evalTwoSampleKeepY alg ξ X₁ Y₁ j' = true → Y₁ j' = Y₂ j')) :
    evalTwoSampleKeepSide b alg ξ X₁ Y₁ k = evalTwoSampleKeepSide b alg ξ X₂ Y₂ k := by
  let c := fun s ↦ alg.coin s ξ
  let s₁ : Fin (2 * n) → (Fin d → ℝ) × ℝ := fun r ↦
    if hr : (r : ℕ) < coinStopSteps c then twoSamplePrefixItem c X₁ Y₁ r hr else (0, 0)
  let s₂ : Fin (2 * n) → (Fin d → ℝ) × ℝ := fun r ↦
    if hr : (r : ℕ) < coinStopSteps c then twoSamplePrefixItem c X₂ Y₂ r hr else (0, 0)
  have hs₁ (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps c) :
      s₁ r = twoSamplePrefixItem c X₁ Y₁ r hr := dite_eq_left_of_eq_true (eq_true hr)
  have hs₂ (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps c) :
      s₂ r = twoSamplePrefixItem c X₂ Y₂ r hr := dite_eq_left_of_eq_true (eq_true hr)
  rw [evalTwoSampleKeepSide_at_step b alg ξ X₁ Y₁ ht hc hk,
    evalTwoSampleKeepSide_at_step b alg ξ X₂ Y₂ ht hc hk,
    evalTwoSampleStepKeep_eq_evalOnlineKeep alg ξ X₁ Y₁ hs₁ ht,
    evalTwoSampleStepKeep_eq_evalOnlineKeep alg ξ X₂ Y₂ hs₂ ht]
  refine (isRetainedOnlineStreamRule_iff.mp alg.hOnline).2 ξ s₁ s₂ t ?_ fun r hr ↦ ?_
  · rw [hs₁ t ht, hs₂ t ht, twoSamplePrefixItem_def, twoSamplePrefixItem_def]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcurSide
      simp only [c, hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      simpa only [show (⟨countFalse (fun s ↦ alg.coin s ξ) (t : ℕ),
        ((lt_coinStopSteps_iff (fun s ↦ alg.coin s ξ) (t : ℕ)).mp ht).2⟩ : Fin n) = k from
        Fin.ext hk] using hcurSide
    · simp only [↓reduceIte] at hcurSide
      simp only [c, hc, ↓reduceIte, Prod.mk.injEq, and_true]
      simpa only [show (⟨countTrue (fun s ↦ alg.coin s ξ) (t : ℕ),
        ((lt_coinStopSteps_iff (fun s ↦ alg.coin s ξ) (t : ℕ)).mp ht).1⟩ : Fin n) = k from
        Fin.ext hk] using hcurSide
  · have hrt : (r : ℕ) < coinStopSteps c := hr.trans ht
    rw [← evalTwoSampleStepKeep_eq_evalOnlineKeep alg ξ X₁ Y₁ hs₁ hrt,
      ← evalTwoSampleStepKeep_eq_evalOnlineKeep alg ξ X₂ Y₂ hs₂ hrt]
    cases hcr : alg.coin r ξ
    · obtain ⟨hdec, hret⟩ :=
        hprevY ⟨countFalse c (r : ℕ), ((lt_coinStopSteps_iff c (r : ℕ)).mp hrt).2⟩
          (countBool_lt_of_lt false c hr hcr)
      change evalTwoSampleKeepSide false alg ξ X₁ Y₁ _ =
        evalTwoSampleKeepSide false alg ξ X₂ Y₂ _ at hdec
      change evalTwoSampleKeepSide false alg ξ X₁ Y₁ _ = true → _ at hret
      rw [evalTwoSampleKeepSide_at_step false alg ξ X₁ Y₁ hrt hcr rfl,
        evalTwoSampleKeepSide_at_step false alg ξ X₂ Y₂ hrt hcr rfl] at hdec
      rw [evalTwoSampleKeepSide_at_step false alg ξ X₁ Y₁ hrt hcr rfl] at hret
      exact ⟨hdec, fun hk' ↦ by
        rw [hs₁ r hrt, hs₂ r hrt]
        simp [twoSamplePrefixItem_def, show c r = false from hcr, hret hk']⟩
    · obtain ⟨hdec, hret⟩ :=
        hprevX ⟨countTrue c (r : ℕ), ((lt_coinStopSteps_iff c (r : ℕ)).mp hrt).1⟩
          (countBool_lt_of_lt true c hr hcr)
      change evalTwoSampleKeepSide true alg ξ X₁ Y₁ _ =
        evalTwoSampleKeepSide true alg ξ X₂ Y₂ _ at hdec
      change evalTwoSampleKeepSide true alg ξ X₁ Y₁ _ = true → _ at hret
      rw [evalTwoSampleKeepSide_at_step true alg ξ X₁ Y₁ hrt hcr rfl,
        evalTwoSampleKeepSide_at_step true alg ξ X₂ Y₂ hrt hcr rfl] at hdec
      rw [evalTwoSampleKeepSide_at_step true alg ξ X₁ Y₁ hrt hcr rfl] at hret
      exact ⟨hdec, fun hk' ↦ by
        rw [hs₁ r hrt, hs₂ r hrt]
        simp [twoSamplePrefixItem_def, show c r = true from hcr, hret hk']⟩

/-- **Online retained-history causality for `X`-points.** -/
theorem evalTwoSampleKeepX_congr_of_retained {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) {X₁ Y₁ X₂ Y₂ : Fin n → Fin d → ℝ}
    {t : Fin (2 * n)} (ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ))
    (hc : alg.coin t ξ = true) {i : Fin n}
    (hi : countTrue (fun s ↦ alg.coin s ξ) (t : ℕ) = (i : ℕ)) (hXi : X₁ i = X₂ i)
    (hprevX : ∀ i' : Fin n, (i' : ℕ) < (i : ℕ) →
      evalTwoSampleKeepX alg ξ X₁ Y₁ i' = evalTwoSampleKeepX alg ξ X₂ Y₂ i' ∧
      (evalTwoSampleKeepX alg ξ X₁ Y₁ i' = true → X₁ i' = X₂ i'))
    (hprevY : ∀ j' : Fin n, (j' : ℕ) < countFalse (fun s ↦ alg.coin s ξ) (t : ℕ) →
      evalTwoSampleKeepY alg ξ X₁ Y₁ j' = evalTwoSampleKeepY alg ξ X₂ Y₂ j' ∧
      (evalTwoSampleKeepY alg ξ X₁ Y₁ j' = true → Y₁ j' = Y₂ j')) :
    evalTwoSampleKeepX alg ξ X₁ Y₁ i = evalTwoSampleKeepX alg ξ X₂ Y₂ i :=
  evalTwoSampleKeepSide_congr_of_retained true alg ξ ht hc hi hXi
    (fun i' hi' ↦ hprevX i' (hi ▸ hi')) hprevY

/-- **Online retained-history causality for `Y`-points.** -/
theorem evalTwoSampleKeepY_congr_of_retained {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) {X₁ Y₁ X₂ Y₂ : Fin n → Fin d → ℝ}
    {t : Fin (2 * n)} (ht : (t : ℕ) < coinStopSteps (fun s ↦ alg.coin s ξ))
    (hc : alg.coin t ξ = false) {j : Fin n}
    (hj : countFalse (fun s ↦ alg.coin s ξ) (t : ℕ) = (j : ℕ)) (hYj : Y₁ j = Y₂ j)
    (hprevX : ∀ i' : Fin n, (i' : ℕ) < countTrue (fun s ↦ alg.coin s ξ) (t : ℕ) →
      evalTwoSampleKeepX alg ξ X₁ Y₁ i' = evalTwoSampleKeepX alg ξ X₂ Y₂ i' ∧
      (evalTwoSampleKeepX alg ξ X₁ Y₁ i' = true → X₁ i' = X₂ i'))
    (hprevY : ∀ j' : Fin n, (j' : ℕ) < (j : ℕ) →
      evalTwoSampleKeepY alg ξ X₁ Y₁ j' = evalTwoSampleKeepY alg ξ X₂ Y₂ j' ∧
      (evalTwoSampleKeepY alg ξ X₁ Y₁ j' = true → Y₁ j' = Y₂ j')) :
    evalTwoSampleKeepY alg ξ X₁ Y₁ j = evalTwoSampleKeepY alg ξ X₂ Y₂ j :=
  evalTwoSampleKeepSide_congr_of_retained false alg ξ ht hc hj hYj
    hprevX (fun j' hj' ↦ hprevY j' (hj ▸ hj'))

/-! ### Deterministic bridge, coupling, and Theorem 1 (`\label{main}`) -/

private lemma sum_retained_side_eq {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (b : Bool)
    (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ) (X Y : Fin n → Fin d → ℝ)
    {s : Fin (2 * n) → (Fin d → ℝ) × ℝ}
    (hs : ∀ (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps (fun u ↦ alg.coin u ξ)),
      s r = twoSamplePrefixItem (fun u ↦ alg.coin u ξ) X Y r hr) (g : (Fin d → ℝ) → ℝ) :
    (∑ i : Fin n, if evalTwoSampleKeepSide b alg ξ X Y i then g ((if b then X else Y) i) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦
          (t : ℕ) < coinStopSteps (fun u ↦ alg.coin u ξ) ∧ alg.coin t ξ = b),
        if evalOnlineKeep alg.keep ξ s t then g (s t).1 else 0 := by
  let c := fun u ↦ alg.coin u ξ; let τ := coinStopSteps c
  have hrestrict : (∑ i : Fin n,
        if evalTwoSampleKeepSide b alg ξ X Y i then g ((if b then X else Y) i) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < countBool b c τ),
        if evalTwoSampleKeepSide b alg ξ X Y i then g ((if b then X else Y) i) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < countBool b c τ
    · simp [hi]
    · rw [evalTwoSampleKeepSide_eq_false_of_ge b alg ξ X Y (Nat.le_of_not_lt hi)]; simp [hi]
  rw [hrestrict]; symm
  refine Finset.sum_bij (fun t ht ↦ ⟨countBool b c (t : ℕ), lt_of_lt_of_le
      (countBool_lt_of_lt b c (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2)
      (countBool_coinStopSteps_le b c)⟩)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      countBool_lt_of_lt b c (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2⟩)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ countBool_inj b c (Finset.mem_filter.mp ht₁).2.2
      (Finset.mem_filter.mp ht₂).2.2 (congrArg Fin.val heq))
    (fun i hi ↦ by
      obtain ⟨t, htτ, hcb, hcnt⟩ := exists_step_of_lt_countBool b c (coinStopSteps_le c)
        (Finset.mem_filter.mp hi).2
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htτ, hcb⟩, Fin.ext hcnt⟩)
    fun t ht ↦ ?_
  rcases Finset.mem_filter.mp ht with ⟨_, htτ, hcb⟩
  rw [evalTwoSampleKeepSide_at_step b alg ξ X Y htτ hcb rfl,
    evalTwoSampleStepKeep_eq_evalOnlineKeep alg ξ X Y hs htτ, hs t htτ, twoSamplePrefixItem_def]
  cases b <;> dsimp only [c] <;> simp [show alg.coin t ξ = _ from hcb, countTrue, countFalse]

private lemma twoSample_discards_and_discrepancy_le {d n : ℕ} (hn : 1 ≤ n)
    {Ξ : Type*} [MeasurableSpace Ξ] (alg : OnlineTwoSampleAlg d n Ξ) (ξ : Ξ)
    (X Y : Fin n → Fin d → ℝ) {s : Fin (2 * n) → (Fin d → ℝ) × ℝ}
    (hs : ∀ (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps (fun u ↦ alg.coin u ξ)),
      s r = twoSamplePrefixItem (fun u ↦ alg.coin u ξ) X Y r hr) :
    ((∑ i : Fin n, if evalTwoSampleKeepX alg ξ X Y i then (0 : ℝ) else 1) +
        (∑ j : Fin n, if evalTwoSampleKeepY alg ξ X Y j then (0 : ℝ) else 1) ≤
      ((2 * n - coinStopSteps (fun u ↦ alg.coin u ξ) : ℕ) : ℝ) +
        ∑ t : Fin (2 * n), if evalOnlineKeep alg.keep ξ s t then (0 : ℝ) else 1) ∧
    (thinnedTwoSampleDiscrepancy (evalTwoSampleKeepX alg ξ X Y)
        (evalTwoSampleKeepY alg ξ X Y) X Y ≤
      thinnedMaxSignDiscrepancy (evalOnlineKeep alg.keep ξ s)
        (fun t ↦ (s t).1) (fun t ↦ (s t).2)) := by
  let c := fun u ↦ alg.coin u ξ; let τ := coinStopSteps c; have hτ_le := coinStopSteps_le c
  let A := Finset.univ.filter (fun t : Fin (2 * n) ↦ (t : ℕ) < τ)
  have hAT : Finset.univ.filter (fun t : Fin (2 * n) ↦ (t : ℕ) < τ ∧ c t = true) =
      A.filter (fun t ↦ c t = true) := by ext t; simp [A]
  have hAF : Finset.univ.filter (fun t : Fin (2 * n) ↦ (t : ℕ) < τ ∧ c t = false) =
      A.filter (fun t ↦ ¬ c t = true) := by ext t; cases c t <;> simp [A]
  constructor
  · have hkd (k : Fin n → Bool) : (∑ i : Fin n, if k i then (0 : ℝ) else 1) =
        (n : ℝ) - ∑ i : Fin n, if k i then 1 else 0 := by
      have h : (∑ i : Fin n, (if k i then (0 : ℝ) else 1)) +
          ∑ i : Fin n, (if k i then (1 : ℝ) else 0) = n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
          (by cases k i <;> norm_num : _ = (1 : ℝ))]; simp
      linarith
    rw [hkd, hkd]
    have hX := sum_retained_side_eq true alg ξ X Y hs (fun _ ↦ (1 : ℝ))
    have hY := sum_retained_side_eq false alg ξ X Y hs (fun _ ↦ (1 : ℝ))
    change (n : ℝ) - (∑ i : Fin n, if evalTwoSampleKeepSide true alg ξ X Y i
        then (fun _ ↦ (1 : ℝ)) ((if true then X else Y) i) else 0) +
      ((n : ℝ) - ∑ j : Fin n, if evalTwoSampleKeepSide false alg ξ X Y j
        then (fun _ ↦ (1 : ℝ)) ((if false then X else Y) j) else 0) ≤ _
    rw [hX, hY, hAT, hAF]
    have hpart := Finset.sum_filter_add_sum_filter_not A (fun t ↦ c t = true)
      (fun t ↦ if evalOnlineKeep alg.keep ξ s t then (1 : ℝ) else 0)
    have hA_card : (A.card : ℝ) = τ := by
      rcases eq_or_lt_of_le hτ_le with hτ | hτ
      · have hA_eq : A = Finset.univ := by ext t; simp [A, τ, hτ]
        rw [hA_eq, Finset.card_univ, Fintype.card_fin, show τ = 2 * n from hτ]
      · have hA_eq : A = Finset.Iio ⟨τ, hτ⟩ := by ext t; simp [A, Fin.lt_def]
        rw [hA_eq, Fin.card_Iio]
    have hA_compl : (∑ t ∈ A, if evalOnlineKeep alg.keep ξ s t then (1 : ℝ) else 0) +
        (∑ t ∈ A, if evalOnlineKeep alg.keep ξ s t then (0 : ℝ) else 1) = τ := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦
        (by cases evalOnlineKeep alg.keep ξ s t <;> norm_num : _ = (1 : ℝ)),
        Finset.sum_const, nsmul_eq_mul, mul_one, hA_card]
    have hle_sum : (∑ t ∈ A, if evalOnlineKeep alg.keep ξ s t then (0 : ℝ) else 1) ≤
        ∑ t : Fin (2 * n), if evalOnlineKeep alg.keep ξ s t then (0 : ℝ) else 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ by
        split_ifs <;> norm_num
    rw [Nat.cast_sub hτ_le]; push_cast; linarith
  · rw [thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy, twoSampleDiscrepancy_le_iff]
    intro b_box; let g := (Set.Iic b_box).indicator (fun _ ↦ (1 : ℝ))
    have hsub (k : Fin n → Bool) (Z : Fin n → Fin d → ℝ) :
        (∑ i : {i : Fin n // k i = true}, g (Z i.1)) = ∑ i : Fin n, if k i then g (Z i) else 0 := by
      rw [← Finset.sum_filter,
        Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ k i = true)
          fun _ ↦ Finset.mem_filter_univ _]
    rw [sampleSetDiscrepancy_def, hsub, hsub]
    have hX := sum_retained_side_eq true alg ξ X Y hs g
    have hY := sum_retained_side_eq false alg ξ X Y hs g
    change |(∑ i : Fin n, if evalTwoSampleKeepSide true alg ξ X Y i
        then g ((if true then X else Y) i) else 0) -
      (∑ j : Fin n, if evalTwoSampleKeepSide false alg ξ X Y j
        then g ((if false then X else Y) j) else 0)| ≤ _
    rw [hX, hY, hAT, hAF]
    have hsgn (P : Fin (2 * n) → Prop) [DecidablePred P] (v : ℝ)
        (hv : ∀ t ∈ A.filter P, (s t).2 = v) :
        v * (∑ t ∈ A.filter P, if evalOnlineKeep alg.keep ξ s t then g (s t).1 else 0) =
          ∑ t ∈ A.filter P, (if evalOnlineKeep alg.keep ξ s t then (s t).2 else 0) * g (s t).1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hv t ht]; cases evalOnlineKeep alg.keep ξ s t <;> simp
    have h1 := hsgn (fun t ↦ c t = true) 1 fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨htA, hct⟩
      rw [hs t (Finset.mem_filter.mp htA).2, twoSamplePrefixItem_def]
      simp [show alg.coin t ξ = true from hct]
    have h2 := hsgn (fun t ↦ ¬ c t = true) (-1) fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨htA, hct⟩
      rw [hs t (Finset.mem_filter.mp htA).2, twoSamplePrefixItem_def]
      simp [show alg.coin t ξ = false from Bool.eq_false_iff.mpr hct]
    rw [sub_eq_add_neg, ← one_mul (∑ t ∈ A.filter _, _), h1, ← neg_one_mul, h2,
      Finset.sum_filter_add_sum_filter_not, thinnedMaxSignDiscrepancy_def, ← signDiscrepancyAt_def]
    exact signDiscrepancyAt_le_maxSignDiscrepancy (fun t ↦ (s t).1)
      (fun t ↦ if evalOnlineKeep alg.keep ξ s t then (s t).2 else 0)
      ⟨one_le_coinStopSteps hn c, hτ_le⟩ b_box

/-- Explicit absolute constant `C = 512` in Theorem 1 (`\label{main}`). -/
def twoSampleDiscrepancyConst : ℝ := 512
theorem twoSampleDiscrepancyConst_def : twoSampleDiscrepancyConst = 512 := by rfl

/-- `twoSampleDiscrepancyConst` is strictly positive. -/
theorem twoSampleDiscrepancyConst_pos : 0 < twoSampleDiscrepancyConst := by
  rw [twoSampleDiscrepancyConst_def]; norm_num

private abbrev PoolIdx (n : ℕ) : Type := (Fin n ⊕ Fin n) ⊕ Fin (2 * n)

private def poolSlot {n : ℕ} (c : Fin (2 * n) → Bool) (t : Fin (2 * n)) : PoolIdx n :=
  if ht : (t : ℕ) < coinStopSteps c then
    if c t then Sum.inl (Sum.inl ⟨countTrue c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).1⟩)
    else Sum.inl (Sum.inr ⟨countFalse c (t : ℕ), ((lt_coinStopSteps_iff c (t : ℕ)).mp ht).2⟩)
  else Sum.inr t

private lemma poolSlot_injective {n : ℕ} (c : Fin (2 * n) → Bool) :
    Function.Injective (poolSlot c) := by
  intro t₁ t₂ heq; dsimp only [poolSlot] at heq
  by_cases ht₁ : (t₁ : ℕ) < coinStopSteps c <;> by_cases ht₂ : (t₂ : ℕ) < coinStopSteps c
  · rw [dite_eq_left_of_eq_true (eq_true ht₁), dite_eq_left_of_eq_true (eq_true ht₂)] at heq
    cases hc₁ : c t₁ <;> cases hc₂ : c t₂ <;>
      simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte] at heq
    · exact countBool_inj false c hc₁ hc₂ (congrArg Fin.val (Sum.inr.inj (Sum.inl.inj heq)))
    · cases Sum.inl.inj heq
    · cases Sum.inl.inj heq
    · exact countBool_inj true c hc₁ hc₂ (congrArg Fin.val (Sum.inl.inj (Sum.inl.inj heq)))
  · rw [dite_eq_left_of_eq_true (eq_true ht₁), dite_eq_right_of_eq_false (eq_false ht₂)] at heq
    cases hc₁ : c t₁ <;> simp [hc₁] at heq
  · rw [dite_eq_right_of_eq_false (eq_false ht₁), dite_eq_left_of_eq_true (eq_true ht₂)] at heq
    cases hc₂ : c t₂ <;> simp [hc₂] at heq
  · rw [dite_eq_right_of_eq_false (eq_false ht₁), dite_eq_right_of_eq_false (eq_false ht₂)] at heq
    exact Sum.inr.inj heq

private lemma hasLaw_sum_pi {α β Z E : Type*} [Fintype α] [Fintype β] [MeasurableSpace Z]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (μ : Measure Z) [IsProbabilityMeasure μ] {f : E → α → Z} {g : E → β → Z}
    (hf : HasLaw f (Measure.pi fun _ : α ↦ μ) ν) (hg : HasLaw g (Measure.pi fun _ : β ↦ μ) ν)
    (hfg : IndepFun f g ν) :
    HasLaw (fun e (k : α ⊕ β) ↦ Sum.elim (f e) (g e) k) (Measure.pi fun _ : α ⊕ β ↦ μ) ν := by
  let μS := Measure.pi fun _ : α ⊕ β ↦ μ
  let Φ : (α ⊕ β → Z) ≃ᵐ (α → Z) × (β → Z) :=
    { toEquiv := Equiv.sumArrowEquivProdArrow α β Z
      measurable_toFun := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval fun k ↦ by
        cases k with
        | inl a => exact (measurable_pi_apply a).comp measurable_fst
        | inr b => exact (measurable_pi_apply b).comp measurable_snd }
  have hz := iIndepFun_pi (μ := fun _ : α ⊕ β ↦ μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hΦ : HasLaw Φ ((Measure.pi fun _ : α ↦ μ).prod (Measure.pi fun _ : β ↦ μ)) μS :=
    ((hz.indepFun_set (Set.range Sum.inl) (Set.range Sum.inr)
        (Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by cases h1.trans h2.symm)
        fun k ↦ measurable_pi_apply k).comp
        (show Measurable fun f : (Set.range (Sum.inl : α → α ⊕ β)) → Z ↦
            fun a : α ↦ f ⟨Sum.inl a, ⟨a, rfl⟩⟩ from
          Measurable.of_eval fun a ↦
            measurable_pi_apply (⟨Sum.inl a, ⟨a, rfl⟩⟩ : Set.range (Sum.inl : α → α ⊕ β)))
        (show Measurable fun f : (Set.range (Sum.inr : β → α ⊕ β)) → Z ↦
            fun b : β ↦ f ⟨Sum.inr b, ⟨b, rfl⟩⟩ from
          Measurable.of_eval fun b ↦
            measurable_pi_apply (⟨Sum.inr b, ⟨b, rfl⟩⟩ : Set.range (Sum.inr : β → α ⊕ β)))
      ).hasLaw_prod
      ((hz.precomp Sum.inl_injective).hasLaw_pi fun _ ↦
        (measurePreserving_eval (fun _ : α ⊕ β ↦ μ) _).hasLaw)
      ((hz.precomp Sum.inr_injective).hasLaw_pi fun _ ↦
        (measurePreserving_eval (fun _ : α ⊕ β ↦ μ) _).hasLaw)
  have hmp : MeasurePreserving Φ.symm
      ((Measure.pi fun _ : α ↦ μ).prod (Measure.pi fun _ : β ↦ μ)) μS :=
    ⟨Φ.symm.measurable, by rw [← hΦ.map_eq, Measure.map_map Φ.symm.measurable Φ.measurable,
      Φ.symm_comp_self, Measure.map_id]⟩
  exact hmp.hasLaw.fun_comp (hfg.hasLaw_prod hf hg)

private lemma hasLaw_fiberwise_prod {U R X : Type*} [MeasurableSpace U] [MeasurableSpace R]
    [MeasurableSpace X] (μU : Measure U) [IsProbabilityMeasure μU]
    (μR : Measure R) [IsProbabilityMeasure μR] (μX : Measure X) [IsProbabilityMeasure μX]
    {g : U → R → X} (hg : Measurable (Function.uncurry g))
    (hfiber : ∀ r : R, HasLaw (fun u ↦ g u r) μX μU) :
    HasLaw (fun p : U × R ↦ (g p.1 p.2, p.2)) (μX.prod μR) (μU.prod μR) := by
  have hmp : Measurable fun p : U × R ↦ (g p.1 p.2, p.2) := hg.prodMk measurable_snd
  refine ⟨hmp.aemeasurable, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hmp hS, Measure.prod_apply_symm (hmp hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun r ↦ ?_
  have hr := hS.preimage (measurable_id.prodMk (measurable_const (a := r)))
  simpa [Set.preimage] using
    (Measure.map_apply (hg.comp (measurable_id.prodMk measurable_const)) hr).symm.trans
      (congrArg (· {x : X | (x, r) ∈ S}) (hfiber r).map_eq)

private lemma active_discrepancy_arith {d n : ℕ} {T : ℝ} (hT : 256 < T)
    (hTn : T ≤ Real.sqrt (n : ℝ)) :
    Real.sqrt (2 * (n : ℝ)) + 2 * (n : ℝ) / (T / 2) ≤ twoSampleDiscrepancyConst * (n : ℝ) / T ∧
    (T / 2) * (logb 2 (n : ℝ)) ^ (2 * d) +
      (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ) ≤
      T * (logb 2 (n : ℝ)) ^ (2 * d) := by
  have hT_pos : 0 < T := by linarith
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_nn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / T :=
    (le_div_iff₀' hT_pos).mpr (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
  have hsqrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [show 2 * (n : ℝ) / (T / 2) = 4 * ((n : ℝ) / T) by field_simp; ring,
      twoSampleDiscrepancyConst_def, show (512 : ℝ) * (n : ℝ) / T = 512 * ((n : ℝ) / T) by ring]
    have : 0 ≤ (n : ℝ) / T := div_nonneg hn_nn hT_pos.le; linarith
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp; linarith
    · have hn_gt : (2 : ℝ) ^ 16 < (n : ℝ) := by
        have : (256 : ℝ) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
        rw [Real.sq_sqrt hn_nn] at this; norm_num at this ⊢; exact this
      have hlog2_pos : 0 < log 2 := Real.log_pos one_lt_two; set u := logb 2 (n : ℝ)
      have hu16 : 16 ≤ u := by
        rw [show u = log (n : ℝ) / log 2 from rfl, le_div_iff₀ hlog2_pos]
        have h := Real.log_le_log (by positivity) hn_gt.le; rwa [Real.log_pow] at h
      have hlog2_le : log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hlog_n : log (n : ℝ) ≤ u := by
        rw [show log (n : ℝ) = u * log 2 by dsimp [u]; rw [logb, div_mul_cancel₀ _ hlog2_pos.ne']]
        nlinarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hlog_dn : log ((d : ℝ) * (n : ℝ)) ≤ (d : ℝ) + u := by
        rw [Real.log_mul hd_pos.ne' (by positivity)]
        linarith [(Real.log_le_iff_le_exp hd_pos).mpr (by linarith [Real.add_one_le_exp (d : ℝ)])]
      have hd_le_ud : (d : ℝ) ≤ u ^ d :=
        (show (d : ℝ) ≤ (2 : ℝ) ^ d by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) d)
      have hu_le_ud : u ≤ u ^ d := (pow_one u).symm.trans_le (pow_le_pow_right₀ (by linarith) hd)
      have h1_le_ud : (1 : ℝ) ≤ u ^ d := one_le_pow₀ (by linarith)
      rw [streamDiscrepancyConst_def, show u ^ (2 * d) = u ^ d * u ^ d by rw [two_mul, pow_add]]
      nlinarith [mul_le_mul hd_le_ud (by linarith : (d : ℝ) + u + 66 ≤ u ^ d + u ^ d + 66 * u ^ d)
        (by positivity) (by positivity),
        mul_le_mul_of_nonneg_right (by linarith : 68 ≤ T / 2) (by positivity : 0 ≤ u ^ d * u ^ d)]

private lemma aemeasurable_comp_mp {E A B : Type*} [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace B] {ν : Measure E} {μ : Measure A} {f : A → B} (hf : AEMeasurable f μ)
    {g : E → A} (hg : MeasurePreserving g ν μ) : AEMeasurable (fun e ↦ f (g e)) ν :=
  hf.comp_quasiMeasurePreserving hg.quasiMeasurePreserving

private lemma aemeasurable_comp₂ {E A B C : Type*} [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {ν : Measure E}
    {F : A → B → C} (hF : Measurable fun p : A × B ↦ F p.1 p.2)
    {fa : E → A} (ha : AEMeasurable fa ν) {fb : E → B} (hb : AEMeasurable fb ν) :
    AEMeasurable (fun e ↦ F (fa e) (fb e)) ν := hF.comp_aemeasurable (ha.prodMk hb)

private lemma aemeasurable_comp₃ {E A B C D : Type*} [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] {ν : Measure E}
    {F : A → B → C → D} (hF : Measurable fun p : A × B × C ↦ F p.1 p.2.1 p.2.2)
    {fa : E → A} (ha : AEMeasurable fa ν) {fb : E → B} (hb : AEMeasurable fb ν)
    {fc : E → C} (hc : AEMeasurable fc ν) :
    AEMeasurable (fun e ↦ F (fa e) (fb e) (fc e)) ν :=
  hF.comp_aemeasurable (ha.prodMk (hb.prodMk hc))

private lemma integrable_add_apply {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {f g : E → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun e ↦ f e + g e) ν := hf.add hg

private lemma integrable_sum_bool_discards {m : ℕ} {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {kF : E → Fin m → Bool} (hk : AEMeasurable kF ν) :
    Integrable (fun e ↦ ∑ i : Fin m, if kF e i then (0 : ℝ) else 1) ν :=
  Integrable.of_mem_Icc 0 (m : ℝ)
    ((Measurable.of_discrete (f := fun v : Fin m → Bool ↦
      ∑ i : Fin m, if v i then (0 : ℝ) else 1)).comp_aemeasurable hk)
    (ae_of_all _ fun _ ↦ ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
      (Finset.sum_le_sum fun _ _ ↦ (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans_eq (by simp)⟩)

/-- **Theorem 1: Online two-sample discrepancy thinning (`\label{main}`).**
For any `1 ≤ T ≤ √n`, any Borel probability distribution `μ` on `Fin d → ℝ`, and independent i.i.d.
samples `X, Y : Fin n → Ω → Fin d → ℝ` with law `μ`, there exists a randomized causal online
two-sample thinning algorithm discarding at most `twoSampleDiscrepancyConst * n / T` points on
average and achieving `𝔼[D_{n,n}] ≤ T * (logb 2 n) ^ (2 * d)`. -/
theorem exists_online_two_sample_discrepancy_thinning.{u} {d n : ℕ} {T : ℝ}
    (hT_ge : 1 ≤ T) (hT_le : T ≤ Real.sqrt (n : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {X Y : Fin n → Ω → Fin d → ℝ}
    (hX_law : ∀ i, HasLaw (X i) μ P) (hX_indep : iIndepFun X P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ alg : OnlineTwoSampleAlg d n Ξ,
        (∫ z, ((∑ i : Fin n,
              if evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) i
              then (0 : ℝ) else 1) +
            (∑ j : Fin n,
              if evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) j
              then (0 : ℝ) else 1)) ∂(Q.prod P) ≤
          twoSampleDiscrepancyConst * (n : ℝ) / T) ∧
        (∫ z, thinnedTwoSampleDiscrepancy
            (evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
            (evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
            (fun i ↦ X i z.2) (fun j ↦ Y j z.2) ∂(Q.prod P) ≤
          T * (logb 2 (n : ℝ)) ^ (2 * d)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge
  have hn : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; simp at hT_le; linarith
  by_cases hT256 : T ≤ 256
  · let alg : OnlineTwoSampleAlg d n PUnit.{u + 1} :=
      { coin := fun _ _ ↦ true, hCoinMeas := fun _ ↦ measurable_const, keep := fun _ _ _ ↦ false
        hOnline := isRetainedOnlineStreamRule_iff.mpr
          ⟨fun _ ↦ measurable_const, fun _ _ _ _ _ _ ↦ by simp [evalOnlineKeep_apply]⟩ }
    have hkX (z : PUnit.{u + 1} × Ω) :
        evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) = fun _ ↦ false := by
      ext i; simp [evalTwoSampleKeepX_def, evalTwoSampleStepKeep_def, alg]
    have hkY (z : PUnit.{u + 1} × Ω) :
        evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) = fun _ ↦ false := by
      ext j; simp [evalTwoSampleKeepY_def, evalTwoSampleStepKeep_def, alg]
    refine ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance, alg, ?_, ?_⟩
    · simp_rw [hkX, hkY]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, integral_const, probReal_univ,
        one_smul]; rw [le_div_iff₀ hT_pos, twoSampleDiscrepancyConst_def]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have hzero (X' Y' : Fin n → Fin d → ℝ) :
          thinnedTwoSampleDiscrepancy (fun _ : Fin n ↦ false) (fun _ ↦ false) X' Y' = 0 :=
        le_antisymm (by
          rw [thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy, twoSampleDiscrepancy_le_iff]
          intro b
          have : IsEmpty {i : Fin n // (fun _ : Fin n ↦ false) i = true} :=
            ⟨fun i ↦ Bool.noConfusion i.2⟩
          simp)
          (thinnedTwoSampleDiscrepancy_nonneg _ _ _ _)
      simp_rw [hkX, hkY, hzero, integral_zero]
      rw [mul_comm 2 d, pow_mul]; exact mul_nonneg hT_pos.le (sq_nonneg _)
  · have hT_gt : 256 < T := lt_of_not_ge hT256
    let μR := TauCeti.Probability.rademacherMeasure
    let μW : Measure (Fin (2 * n) → Fin d → ℝ) := Measure.pi fun _ : Fin (2 * n) ↦ μ
    let Q_coin : Measure (Fin (2 * n) → ℝ) := Measure.pi fun _ : Fin (2 * n) ↦ μR
    let P_aug := (P.prod μW).prod Q_coin
    let lookup (u : Ω × (Fin (2 * n) → Fin d → ℝ)) : PoolIdx n → Fin d → ℝ :=
      Sum.elim (Sum.elim (fun i ↦ X i u.1) (fun j ↦ Y j u.1)) u.2
    have hXY := hasLaw_sum_pi P μ (hX_indep.hasLaw_pi hX_law) (hY_indep.hasLaw_pi hY_law) hXY_indep
    have hlookup_law := hasLaw_sum_pi (P.prod μW) μ
      (hXY.fun_comp (measurePreserving_fst (μ := P) (ν := μW)).hasLaw)
      (measurePreserving_snd (μ := P) (ν := μW)).hasLaw
      (indepFun_prod₀ hXY.aemeasurable aemeasurable_id)
    let g_sel (p : (PoolIdx n → Fin d → ℝ) × (Fin (2 * n) → ℝ)) (t : Fin (2 * n)) : Fin d → ℝ :=
      p.1 (poolSlot (fun s ↦ decide (0 < p.2 s)) t)
    have hg_sel_meas : Measurable g_sel := measurable_of_finite_fiber
      ((Measurable.of_eval fun s ↦ measurable_posBool.comp (measurable_pi_apply s)).comp
        measurable_snd)
      (G := fun c p t ↦ p.1 (poolSlot c t))
      (fun c ↦ Measurable.of_eval fun t ↦ (measurable_pi_apply (poolSlot c t)).comp measurable_fst)
      (fun _ ↦ rfl)
    have hfiber (r : Fin (2 * n) → ℝ) :
        HasLaw (fun v ↦ g_sel (v, r)) μW (Measure.pi fun _ : PoolIdx n ↦ μ) :=
      ((iIndepFun_pi (μ := fun _ : PoolIdx n ↦ μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
        ).precomp (poolSlot_injective fun s ↦ decide (0 < r s))).hasLaw_pi fun t ↦
          (measurePreserving_eval (fun _ : PoolIdx n ↦ μ)
            (poolSlot (fun s ↦ decide (0 < r s)) t)).hasLaw
    have hpool_coin : HasLaw (fun w : (Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ) ↦
        (lookup w.1, w.2)) ((Measure.pi fun _ : PoolIdx n ↦ μ).prod Q_coin) P_aug :=
      (indepFun_prod₀ hlookup_law.aemeasurable aemeasurable_id).hasLaw_prod
        (hlookup_law.fun_comp measurePreserving_fst.hasLaw) measurePreserving_snd.hasLaw
    let x_str (t : Fin (2 * n)) (w : (Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ)) :=
      g_sel (lookup w.1, w.2) t
    let ε_str (t : Fin (2 * n)) (w : (Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ)) := w.2 t
    have hXE_law : HasLaw (fun w ↦ (fun t ↦ x_str t w, fun t ↦ ε_str t w))
        (μW.prod Q_coin) P_aug :=
      (hasLaw_fiberwise_prod _ Q_coin _ hg_sel_meas hfiber).fun_comp hpool_coin
    have hx_pi : HasLaw (fun w t ↦ x_str t w) μW P_aug :=
      (measurePreserving_fst (μ := μW) (ν := Q_coin)).hasLaw.fun_comp hXE_law
    have hε_pi : HasLaw (fun w t ↦ ε_str t w) Q_coin P_aug :=
      (measurePreserving_snd (μ := μW) (ν := Q_coin)).hasLaw.fun_comp hXE_law
    have hx_law : ∀ t, HasLaw (x_str t) μ P_aug := fun t ↦
      (measurePreserving_eval (fun _ : Fin (2 * n) ↦ μ) t).hasLaw.fun_comp hx_pi
    have hε_law : ∀ t, HasLaw (ε_str t) μR P_aug := fun t ↦
      (measurePreserving_eval (fun _ : Fin (2 * n) ↦ μR) t).hasLaw.fun_comp hε_pi
    obtain ⟨Ξ_s, mΞ_s, Q_s, hQ_s, keep_s, hkeep_s, hdisc_s, hdiscrep_s⟩ :=
      exists_online_stream_sign_discrepancy (le_refl (2 * n)) (half_pos hT_pos) P_aug μ
        hx_law ((iIndepFun_iff_hasLaw_pi_pi hx_law).mpr hx_pi)
        hε_law ((iIndepFun_iff_hasLaw_pi_pi hε_law).mpr hε_pi)
        ((indepFun_iff_hasLaw_prodMk_prod hx_pi hε_pi).mpr hXE_law)
    let Ξ : Type u := Ξ_s × (Fin (2 * n) → ℝ); let Q : Measure Ξ := Q_s.prod Q_coin
    obtain ⟨hk_meas, hk_ret⟩ := isRetainedOnlineStreamRule_iff.mp hkeep_s
    let alg : OnlineTwoSampleAlg d n Ξ :=
      { coin := fun t ξ ↦ decide (0 < ξ.2 t)
        hCoinMeas := fun t ↦ measurable_posBool.comp ((measurable_pi_apply t).comp measurable_snd)
        keep := fun t ξ pref ↦ keep_s t ξ.1 pref
        hOnline := isRetainedOnlineStreamRule_iff.mpr
          ⟨fun t ↦ (hk_meas t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd),
            fun ξ s₁ s₂ t hst hprev ↦ by
              simpa only [evalOnlineKeep_apply] using hk_ret ξ.1 s₁ s₂ t hst fun j hj ↦ by
                simpa only [evalOnlineKeep_apply] using hprev j hj⟩ }
    have hπ_mp : MeasurePreserving
        (fun q : Ξ_s × ((Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ)) ↦
          ((q.1, q.2.2), q.2.1.1)) (Q_s.prod P_aug) (Q.prod P) :=
      (MeasureTheory.measurePreserving_prodAssoc Q_s Q_coin P).symm.comp
        ((MeasurePreserving.id Q_s).prod (Measure.measurePreserving_swap.comp
          ((measurePreserving_fst (μ := P) (ν := μW)).prod (MeasurePreserving.id Q_coin))))
    have hae_pm : ∀ᵐ q : Ξ_s × ((Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ))
        ∂(Q_s.prod P_aug), ∀ t : Fin (2 * n), q.2.2 t = 1 ∨ q.2.2 t = -1 :=
      eventually_all.mpr fun t ↦ (measurePreserving_snd (μ := Q_s) (ν := P_aug)
        ).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε_law t).map_eq)
    have hae_bridge := hae_pm.mono fun q hq ↦ by
      have hs (r : Fin (2 * n)) (hr : (r : ℕ) < coinStopSteps (fun u ↦ alg.coin u (q.1, q.2.2))) :
          (x_str r q.2, ε_str r q.2) = twoSamplePrefixItem (fun u ↦ alg.coin u (q.1, q.2.2))
            (fun k ↦ X k q.2.1.1) (fun k ↦ Y k q.2.1.1) r hr := by
        dsimp only [x_str, ε_str, g_sel, lookup, poolSlot, alg, twoSamplePrefixItem]
        rw [dite_eq_left_of_eq_true (eq_true hr)]; rcases hq r with hr1 | hr1 <;> norm_num [hr1]
      have heval : evalOnlineKeep alg.keep (q.1, q.2.2) (fun j ↦ (x_str j q.2, ε_str j q.2)) =
          evalOnlineKeep keep_s q.1 (fun j ↦ (x_str j q.2, ε_str j q.2)) := by
        ext t; simp [evalOnlineKeep_apply, alg]
      simpa only [heval] using twoSample_discards_and_discrepancy_le hn alg (q.1, q.2.2)
        (fun k ↦ X k q.2.1.1) (fun k ↦ Y k q.2.1.1) hs
    obtain ⟨harith_disc, harith_discrep⟩ := active_discrepancy_arith (d := d) hT_gt hT_le
    have hXz_ae (k : Fin n) := aemeasurable_comp_mp (hX_law k).aemeasurable
      (measurePreserving_snd (μ := Q) (ν := P))
    have hYz_ae (k : Fin n) := aemeasurable_comp_mp (hY_law k).aemeasurable
      (measurePreserving_snd (μ := Q) (ν := P))
    have hkXz := aemeasurable_comp₃ (measurable_evalTwoSampleKeepX alg)
      measurable_fst.aemeasurable (AEMeasurable.of_eval hXz_ae) (AEMeasurable.of_eval hYz_ae)
    have hkYz := aemeasurable_comp₃ (measurable_evalTwoSampleKeepY alg)
      measurable_fst.aemeasurable (AEMeasurable.of_eval hXz_ae) (AEMeasurable.of_eval hYz_ae)
    have hmp_snd := measurePreserving_snd (μ := Q_s) (ν := P_aug)
    have hproj_Ω := (measurePreserving_fst (μ := P) (ν := μW)).comp
      ((measurePreserving_fst (μ := P.prod μW) (ν := Q_coin)).comp hmp_snd)
    have hX_ae (k : Fin n) := aemeasurable_comp_mp (hX_law k).aemeasurable hproj_Ω
    have hY_ae (k : Fin n) := aemeasurable_comp_mp (hY_law k).aemeasurable hproj_Ω
    have hξq_ae : AEMeasurable
        (fun q : Ξ_s × ((Ω × (Fin (2 * n) → Fin d → ℝ)) × (Fin (2 * n) → ℝ)) ↦ (q.1, q.2.2))
        (Q_s.prod P_aug) :=
      measurable_fst.aemeasurable.prodMk (measurable_snd.comp measurable_snd).aemeasurable
    have hkXq := aemeasurable_comp₃ (measurable_evalTwoSampleKeepX alg)
      hξq_ae (AEMeasurable.of_eval hX_ae) (AEMeasurable.of_eval hY_ae)
    have hkYq := aemeasurable_comp₃ (measurable_evalTwoSampleKeepY alg)
      hξq_ae (AEMeasurable.of_eval hX_ae) (AEMeasurable.of_eval hY_ae)
    have hx_ae (t : Fin (2 * n)) := aemeasurable_comp_mp (hx_law t).aemeasurable hmp_snd
    have hε_ae (t : Fin (2 * n)) := aemeasurable_comp_mp (hε_law t).aemeasurable hmp_snd
    have hkS_ae := aemeasurable_comp₂ (F := evalOnlineKeep keep_s)
      (measurable_evalOnlineKeep hkeep_s) measurable_fst.aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hx_ae j).prodMk (hε_ae j))
    refine ⟨Ξ, inferInstance, Q, inferInstance, alg, ?_, ?_⟩
    · rw [← hπ_mp.hasLaw.integral_comp (integrable_add_apply (integrable_sum_bool_discards hkXz)
        (integrable_sum_bool_discards hkYz)).aestronglyMeasurable]
      have hU_int : Integrable (fun q ↦ ((2 * n - coinStopSteps
          (fun t ↦ decide (0 < ε_str t q.2)) : ℕ) : ℝ)) (Q_s.prod P_aug) :=
        Integrable.of_mem_Icc 0 (2 * (n : ℝ)) ((measurable_of_finite_fiber
          (Measurable.of_eval fun s ↦ measurable_posBool.comp (measurable_pi_apply s))
          (G := fun c _ ↦ ((2 * n - coinStopSteps c : ℕ) : ℝ)) (fun _ ↦ measurable_const)
          (fun _ ↦ rfl)).comp (measurable_snd.comp measurable_snd)).aemeasurable
          (ae_of_all _ fun _ ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le (2 * n) _⟩)
      have hS_int := integrable_sum_bool_discards hkS_ae
      have hU_le := integral_unprocessed_coinStopSteps_le (Q_s.prod P_aug)
        (fun t ↦ (hε_law t).fun_comp hmp_snd.hasLaw)
        ((iIndepFun_iff_hasLaw_pi_pi (fun t ↦ (hε_law t).fun_comp hmp_snd.hasLaw)).mpr
          (hε_pi.fun_comp hmp_snd.hasLaw))
      exact (integral_mono_ae
        (integrable_add_apply (integrable_sum_bool_discards hkXq)
          (integrable_sum_bool_discards hkYq))
        (integrable_add_apply hU_int hS_int) (hae_bridge.mono fun _ h ↦ h.1)).trans
        ((integral_add hU_int hS_int).trans_le ((add_le_add hU_le hdisc_s).trans harith_disc))
    · rw [← hπ_mp.hasLaw.integral_comp
        (integrable_thinnedTwoSampleDiscrepancy hkXz hkYz hXz_ae hYz_ae).aestronglyMeasurable]
      exact (integral_mono_ae (integrable_thinnedTwoSampleDiscrepancy hkXq hkYq hX_ae hY_ae)
        (integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hkS_ae hx_ae hε_ae fun t ↦
          hae_pm.mono fun q hq ↦ by rcases hq t with h | h <;> simp [ε_str, h])
        (hae_bridge.mono fun _ h ↦ h.2)).trans (hdiscrep_s.trans harith_discrep)

/-! ### Active-regime intended-domain non-vacuity witness (`d = 2, n = 2 ^ 20, T = 300`) -/

/-- **Active-regime intended-domain non-vacuity witness (`d = 2, n = 2 ^ 20, T = 300`).** -/
theorem exists_nontrivial_twoSampleMain_witness :
    ∃ (n : ℕ) (T : ℝ) (μ : Measure (Fin 2 → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      1 ≤ T ∧ T ≤ Real.sqrt (n : ℝ) ∧ twoSampleDiscrepancyConst * (n : ℝ) / T < 2 * (n : ℝ) ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ μ {0} ≠ 0 ∧
      ∃ X Y : Fin n → Ω → Fin 2 → ℝ,
        (∀ i, HasLaw (X i) μ P) ∧ iIndepFun X P ∧ (∀ j, HasLaw (Y j) μ P) ∧ iIndepFun Y P ∧
        IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P ∧
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
          ∃ alg : OnlineTwoSampleAlg 2 n Ξ,
            (∫ z, ((∑ i : Fin n,
                  if evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) i
                  then (0 : ℝ) else 1) +
                (∑ j : Fin n,
                  if evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) j
                  then (0 : ℝ) else 1)) ∂(Q.prod P) ≤
              twoSampleDiscrepancyConst * (n : ℝ) / T) ∧
            (∫ z, thinnedTwoSampleDiscrepancy
                (evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
                (evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
                (fun i ↦ X i z.2) (fun j ↦ Y j z.2) ∂(Q.prod P) ≤
              T * (logb 2 (n : ℝ)) ^ 4) := by
  let n : ℕ := 2 ^ 20; let T : ℝ := 300
  have hT_le : T ≤ Real.sqrt (n : ℝ) := by
    rw [show (n : ℝ) = (1024 : ℝ) ^ 2 by norm_num [n], Real.sqrt_sq (by norm_num)]; norm_num [T]
  let μ : Measure (Fin 2 → ℝ) := gaussianMixturePerturb (Measure.dirac 0) (1 / 2)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gaussianMixturePerturb (Measure.dirac 0) (by norm_num) (by norm_num)
  have hatom : μ {0} ≠ 0 := fun hzero ↦ by
    rw [show μ = gaussianMixturePerturb (Measure.dirac 0) (1 / 2) from rfl,
      gaussianMixturePerturb_def, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0)] at hzero
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 0 := by simpa using (add_eq_zero.mp hzero).1
    norm_num at hhalf
  let μN := Measure.pi fun _ : Fin n ↦ μ; let P := μN.prod μN
  let X : Fin n → ((Fin n → Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ)) → Fin 2 → ℝ := fun i ω ↦ ω.1 i
  let Y : Fin n → ((Fin n → Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ)) → Fin 2 → ℝ := fun j ω ↦ ω.2 j
  have hX_law : ∀ i : Fin n, HasLaw (X i) μ P := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).fun_comp_hasLaw measurePreserving_fst.hasLaw
  have hY_law : ∀ j : Fin n, HasLaw (Y j) μ P := fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) j).fun_comp_hasLaw measurePreserving_snd.hasLaw
  have hX_indep := (iIndepFun_iff_hasLaw_pi_pi hX_law).mpr measurePreserving_fst.hasLaw
  have hY_indep := (iIndepFun_iff_hasLaw_pi_pi hY_law).mpr measurePreserving_snd.hasLaw
  obtain ⟨Ξ, mΞ, Q, hQ, alg, hdisc, hdiscrep⟩ :=
    exists_online_two_sample_discrepancy_thinning (d := 2) (n := n) (T := T) (by norm_num [T])
      hT_le P μ hX_law hX_indep hY_law hY_indep (indepFun_prod measurable_id measurable_id)
  exact ⟨n, T, μ, _, inferInstance, P, by norm_num [T], hT_le,
    by rw [twoSampleDiscrepancyConst_def]; norm_num [n, T], inferInstance, inferInstance, hatom,
    X, Y, hX_law, hX_indep, hY_law, hY_indep, indepFun_prod measurable_id measurable_id,
    Ξ, mΞ, Q, hQ, alg, hdisc, hdiscrep⟩

end Papers.arxiv_2506_20932
