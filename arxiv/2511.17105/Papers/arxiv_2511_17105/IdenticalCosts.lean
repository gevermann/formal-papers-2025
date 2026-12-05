module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17105.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identical Costs and College Selection Problem Equivalence

This module formalizes Section 3.1 of `arXiv:2511.17105`:

* Bidirectional equivalence between the College Selection Problem (CSP, Chade & Smith 2006,
  Eq. `eq:college`) and UJSSP (`CSPInstance`, `cspToUJSSP`, `ujsspToCSP`).
* Optimality of the greedy algorithm (Algorithm 1) for fixed-cardinality UJSSP (Stadje 1995) and
  identical-cost UJSSP (Chade & Smith 2006), proved unconditionally under standard Lean axioms via
  first-choice job contraction (`fixed_card_greedy_optimal`, `greedy_optimal_of_equal_costs`).
-/

public section

namespace Papers.arxiv_2511_17105

open Finset Cslib.Algorithms.Lean.Submodular

/-! ## College Selection Problem (CSP) Equivalence (Eq. `eq:college`) -/

/-- An instance of the College Selection Problem (CSP, Chade & Smith 2006, Eq. `eq:college`),
indexed in non-increasing order of college utilities `w₁ ≥ ⋯ ≥ wₙ ≥ 0`. -/
@[ext]
structure CSPInstance (n : ℕ) where
  /-- Utility `w_j ≥ 0` of attending college `j`. -/
  utility : Fin n → ℝ
  /-- Acceptance probability `α_j ∈ [0, 1]` of college `j`. -/
  acceptProb : Fin n → ℝ
  /-- Application cost `c'_j ≥ 0` of college `j`. -/
  appCost : Fin n → ℝ
  /-- Utilities are non-negative. -/
  utility_nonneg : ∀ j, 0 ≤ utility j
  /-- Utilities are ordered non-increasingly. -/
  utility_anti : Antitone utility
  /-- Acceptance probabilities are non-negative. -/
  acceptProb_nonneg : ∀ j, 0 ≤ acceptProb j
  /-- Acceptance probabilities are at most `1`. -/
  acceptProb_le_one : ∀ j, acceptProb j ≤ 1
  /-- Application costs are non-negative. -/
  appCost_nonneg : ∀ j, 0 ≤ appCost j

/-- Expected net utility of applying to subset `S` in CSP (Eq. `eq:college`). -/
def cspObjective {n : ℕ} (inst : CSPInstance n) (S : Finset (Fin n)) : ℝ :=
  (∑ j ∈ S, inst.utility j * inst.acceptProb j *
    ∏ i ∈ S.filter (· < j), (1 - inst.acceptProb i)) - ∑ j ∈ S, inst.appCost j

/-- Transform a CSP instance with `α_j < 1` into an equivalent UJSSP instance by setting
`π_j = 1 - α_j`, `r_j = w_j α_j / (1 - α_j)`, and `c_j = c'_j` (Section 3.1). -/
noncomputable def cspToUJSSP {n : ℕ} (inst : CSPInstance n) : UJSSPInstance n where
  prob j := 1 - inst.acceptProb j
  reward j := inst.utility j * inst.acceptProb j / (1 - inst.acceptProb j)
  cost j := inst.appCost j
  prob_nonneg j := sub_nonneg.mpr (inst.acceptProb_le_one j)
  prob_le_one j := by linarith [inst.acceptProb_nonneg j]
  reward_nonneg j :=
    div_nonneg (mul_nonneg (inst.utility_nonneg j) (inst.acceptProb_nonneg j))
      (sub_nonneg.mpr (inst.acceptProb_le_one j))
  cost_nonneg j := inst.appCost_nonneg j

/-- Under `cspToUJSSP`, the `Z`-ratio equals the college utility `w_j` whenever
`0 < α_j < 1`. -/
theorem cspToUJSSP_zRatio {n : ℕ} (inst : CSPInstance n) {j : Fin n}
    (hpos : 0 < inst.acceptProb j) (hlt : inst.acceptProb j < 1) :
    (cspToUJSSP inst).zRatio j = inst.utility j := by
  have h1 : 1 - inst.acceptProb j ≠ 0 := (sub_pos.mpr hlt).ne'
  have h2 : inst.acceptProb j ≠ 0 := hpos.ne'
  rw [UJSSPInstance.zRatio_eq]
  simp only [cspToUJSSP, sub_sub_cancel]
  field_simp [h1, h2]

/-- `cspToUJSSP` preserves the non-increasing utility order as `IsZOrdered` whenever `α_j < 1`. -/
theorem cspToUJSSP_isZOrdered {n : ℕ} (inst : CSPInstance n)
    (hlt : ∀ j, inst.acceptProb j < 1) :
    (cspToUJSSP inst).IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j hij
  have hi : 1 - inst.acceptProb i ≠ 0 := (sub_pos.mpr (hlt i)).ne'
  have hj : 1 - inst.acceptProb j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp only [cspToUJSSP, sub_sub_cancel]
  rw [mul_div_cancel₀ _ hi, mul_div_cancel₀ _ hj]
  have hw := inst.utility_anti hij
  have hai := inst.acceptProb_nonneg i
  have haj := inst.acceptProb_nonneg j
  have hmul : 0 ≤ inst.acceptProb i * inst.acceptProb j := mul_nonneg hai haj
  nlinarith

/-- Objective equivalence `CSP → UJSSP`: `z(S)` under `cspToUJSSP` equals
`cspObjective inst S`. -/
theorem cspToUJSSP_netProfit_eq {n : ℕ} (inst : CSPInstance n)
    (hlt : ∀ j, inst.acceptProb j < 1) (S : Finset (Fin n)) :
    subsetNetProfit (cspToUJSSP inst) S = cspObjective inst S := by
  rw [subsetNetProfit_eq, subsetReward_eq_sum_lt, subsetCost_eq_sum, cspObjective]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 1 - inst.acceptProb j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp only [cspToUJSSP]
  rw [mul_div_cancel₀ _ hj]

/-- Transform a `Z`-ordered UJSSP instance with `π_j < 1` into an equivalent CSP instance by
setting `w_j = Z_j`, `α_j = 1 - π_j`, and `c'_j = c_j` (Section 3.1). -/
noncomputable def ujsspToCSP {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) : CSPInstance n where
  utility j := inst.zRatio j
  acceptProb j := 1 - inst.prob j
  appCost j := inst.cost j
  utility_nonneg j := inst.zRatio_nonneg j
  utility_anti := (inst.isZOrdered_iff_antitone_zRatio hlt).mp hz
  acceptProb_nonneg j := inst.one_sub_prob_nonneg j
  acceptProb_le_one j := by linarith [inst.prob_nonneg j]
  appCost_nonneg j := inst.cost_nonneg j

/-- Objective equivalence `UJSSP → CSP`: `cspObjective` equals `subsetNetProfit inst S`. -/
theorem ujsspToCSP_objective_eq {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) (S : Finset (Fin n)) :
    cspObjective (ujsspToCSP inst hlt hz) S = subsetNetProfit inst S := by
  rw [cspObjective, subsetNetProfit_eq, subsetReward_eq_sum_lt, subsetCost_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 1 - inst.prob j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp only [ujsspToCSP, UJSSPInstance.zRatio_eq, sub_sub_cancel]
  rw [div_mul_cancel₀ _ hj]

/-! ## Identical Costs — Optimality of Algorithm 1 (Stadje 1995 / Chade & Smith 2006) -/

section EqualCosts

/-- **First-choice exchange lemma**: if `j₁` maximizes `π_j r_j`, then any nonempty subset `T`
admits a subset `T'` of the same cardinality containing `j₁` with `R(T) ≤ R(T')`. -/
private theorem exists_card_mem_ge_of_argmax_singleton {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {j₁ : Fin n}
    (hmax : ∀ j, inst.prob j * inst.reward j ≤ inst.prob j₁ * inst.reward j₁)
    {T : Finset (Fin n)} (hT : T.Nonempty) :
    ∃ T' : Finset (Fin n), T'.card = T.card ∧ j₁ ∈ T' ∧
      subsetReward inst T ≤ subsetReward inst T' := by
  have hz' := inst.isZOrdered_iff.mp hz
  by_cases hmem : j₁ ∈ T
  · exact ⟨T, rfl, hmem, le_rfl⟩
  · let A := T.filter (· < j₁)
    let B := T.filter (j₁ < ·)
    have hAB_union : T = A ∪ B := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy x j₁ with hlt | rfl | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact absurd hx hmem
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hAB_lt : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb =>
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2
    by_cases hB : B.Nonempty
    · -- Replace `t = min B` with `j₁`.
      let t := B.min' hB
      have htB : t ∈ B := B.min'_mem hB
      have htT : t ∈ T := (Finset.mem_filter.mp htB).1
      have hj₁t : j₁ < t := (Finset.mem_filter.mp htB).2
      let B' := B.erase t
      have hB'_gt : ∀ b ∈ B', t < b := fun b hb =>
        lt_of_le_of_ne (B.min'_le b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm
      let T' := insert j₁ (T.erase t)
      have hj₁_not : j₁ ∉ T.erase t := fun h => hmem (Finset.mem_of_mem_erase h)
      have hcard : T'.card = T.card := by
        rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_erase_of_mem htT]
        have hpos : 0 < T.card := Finset.card_pos.mpr hT
        omega
      have hT'_union : T' = A ∪ insert j₁ B' := by
        ext x
        simp only [T', A, B, B', Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
          Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hxt, hxT⟩)
          · exact Or.inr (Or.inl rfl)
          · rcases lt_trichotomy x j₁ with hlt | rfl | hgt
            · exact Or.inl ⟨hxT, hlt⟩
            · exact absurd hxT hmem
            · exact Or.inr (Or.inr ⟨hxt, hxT, hgt⟩)
        · rintro (⟨hxT, hxj⟩ | rfl | ⟨hxt, hxT, _⟩)
          · exact Or.inr ⟨(hxj.trans hj₁t).ne, hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxt, hxT⟩
      refine ⟨T', hcard, Finset.mem_insert_self j₁ _, ?_⟩
      rw [hAB_union, hT'_union,
        subsetReward_union_of_lt inst hAB_lt,
        subsetReward_union_of_lt inst (fun a ha b hb => by
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (Finset.mem_filter.mp ha).2
          · exact (Finset.mem_filter.mp ha).2.trans (hj₁t.trans (hB'_gt b hb')))]
      have hB_eq : B = insert t B' := (Finset.insert_erase htB).symm
      rw [hB_eq, subsetReward_insert_lt inst hB'_gt,
        subsetReward_insert_lt inst (fun b hb => hj₁t.trans (hB'_gt b hb))]
      suffices hcmp :
          inst.prob t * (inst.reward t + subsetReward inst B') ≤
            inst.prob j₁ * (inst.reward j₁ + subsetReward inst B') by
        have hpA := subsetProd_nonneg inst A
        nlinarith
      have hmax_t := hmax t
      have hrewB' := subsetReward_nonneg inst B'
      by_cases hpt : inst.prob t ≤ inst.prob j₁
      · nlinarith
      · have hpt_gt : inst.prob j₁ < inst.prob t := lt_of_not_ge hpt
        have hlt1 : inst.prob j₁ < 1 := hpt_gt.trans_le (inst.prob_le_one t)
        have hprodB' := subsetProd_nonneg inst B'
        have hz_j₁t := hz' hj₁t.le
        by_cases ht1 : inst.prob t = 1
        · have hrt0 : inst.reward t = 0 := by
            rw [ht1] at hz_j₁t
            have h1j : 0 < 1 - inst.prob j₁ := sub_pos.mpr hlt1
            nlinarith [inst.reward_nonneg t]
          have hbd1 := one_sub_prob_mul_subsetReward_le inst hz
            (j := j₁) (S := B') (fun b hb => hj₁t.trans (hB'_gt b hb))
          rw [ht1, hrt0]
          nlinarith [inst.prob_mul_reward_nonneg j₁]
        · have h1t_pos : 0 < 1 - inst.prob t :=
            sub_pos.mpr (lt_of_le_of_ne (inst.prob_le_one t) ht1)
          have hbd := one_sub_prob_mul_subsetReward_le inst hz hB'_gt
          have hrew_le :
              (1 - inst.prob t) * subsetReward inst B' ≤ inst.prob t * inst.reward t := by
            nlinarith [inst.prob_mul_reward_nonneg t]
          nlinarith
    · -- `B = ∅`, so every job in `T` precedes `j₁`; replace `a = max T` with `j₁`.
      have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hT_lt : ∀ a ∈ T, a < j₁ := fun a ha => by
        rw [hAB_union, hB_empty, Finset.union_empty] at ha
        exact (Finset.mem_filter.mp ha).2
      let a := T.max' hT
      have haT : a ∈ T := T.max'_mem hT
      let T0 := T.erase a
      have hT0_lt_a : ∀ x ∈ T0, x < a := fun x hx =>
        lt_of_le_of_ne (T.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hT0_lt_j₁ : ∀ x ∈ T0, x < j₁ := fun x hx => hT_lt x (Finset.mem_of_mem_erase hx)
      let T' := insert j₁ T0
      have hj₁_not : j₁ ∉ T0 := fun h => hmem (Finset.mem_of_mem_erase h)
      have hcard : T'.card = T.card := by
        rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_erase_of_mem haT]
        have hpos : 0 < T.card := Finset.card_pos.mpr hT
        omega
      refine ⟨T', hcard, Finset.mem_insert_self j₁ _, ?_⟩
      have hT_eq : T = insert a T0 := (Finset.insert_erase haT).symm
      rw [hT_eq, subsetReward_insert_gt inst hT0_lt_a, subsetReward_insert_gt inst hT0_lt_j₁]
      have hprod := subsetProd_nonneg inst T0
      have hma := hmax a
      nlinarith

/-- One-job marginal expected reward of `j` after fixing job `j₁` in the selection. -/
private def contractWeight {n : ℕ} (inst : UJSSPInstance (n + 1)) (j₁ : Fin (n + 1))
    (k : Fin n) : ℝ :=
  let j := j₁.succAbove k
  if j < j₁ then
    inst.prob j * inst.reward j - (1 - inst.prob j) * (inst.prob j₁ * inst.reward j₁)
  else
    inst.prob j₁ * (inst.prob j * inst.reward j)

private theorem contractWeight_nonneg {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) (j₁ : Fin (n + 1)) (k : Fin n) :
    0 ≤ contractWeight inst j₁ k := by
  have hz' := inst.isZOrdered_iff.mp hz
  simp only [contractWeight]
  split_ifs with hlt
  · have hz'' := hz' hlt.le
    have hp1 := inst.prob_nonneg j₁
    have hw := inst.prob_mul_reward_nonneg (j₁.succAbove k)
    nlinarith
  · exact mul_nonneg (inst.prob_nonneg j₁) (inst.prob_mul_reward_nonneg _)

/-- Contracting job `j₁` out of a `Z`-ordered instance produces a smaller `Z`-ordered UJSSP
instance on `Fin n` whose expected reward equals `R(S ∪ {j₁}) - R({j₁})`. -/
private noncomputable def contractJob {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) (j₁ : Fin (n + 1)) : UJSSPInstance n where
  prob k := inst.prob (j₁.succAbove k)
  reward k :=
    if inst.prob (j₁.succAbove k) = 0 then 0
    else contractWeight inst j₁ k / inst.prob (j₁.succAbove k)
  cost k := inst.cost (j₁.succAbove k)
  prob_nonneg k := inst.prob_nonneg _
  prob_le_one k := inst.prob_le_one _
  reward_nonneg k := by
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (contractWeight_nonneg inst hz j₁ k) (inst.prob_nonneg _)
  cost_nonneg k := inst.cost_nonneg _

private theorem contractJob_prob_mul_reward {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) (j₁ : Fin (n + 1)) (k : Fin n) :
    (contractJob inst hz j₁).prob k * (contractJob inst hz j₁).reward k =
      contractWeight inst j₁ k := by
  have hz' := inst.isZOrdered_iff.mp hz
  simp only [contractJob]
  split_ifs with h0
  · simp only [h0, zero_mul, contractWeight]
    split_ifs with hlt
    · have hz'' := hz' hlt.le
      rw [h0] at hz''
      have hw1 := inst.prob_mul_reward_nonneg j₁
      nlinarith
    · simp
  · exact mul_div_cancel₀ _ h0

private theorem contractJob_isZOrdered {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) {j₁ : Fin (n + 1)}
    (hmax : ∀ j, inst.prob j * inst.reward j ≤ inst.prob j₁ * inst.reward j₁) :
    (contractJob inst hz j₁).IsZOrdered := by
  have hz' := inst.isZOrdered_iff.mp hz
  rw [UJSSPInstance.isZOrdered_iff]
  intro a b hab
  rw [contractJob_prob_mul_reward, contractJob_prob_mul_reward]
  simp only [contractJob, contractWeight]
  have hjab : j₁.succAbove a ≤ j₁.succAbove b := j₁.succAbove_le_succAbove_iff.mpr hab
  have hne_b : j₁.succAbove b ≠ j₁ := j₁.succAbove_ne b
  by_cases ha : j₁.succAbove a < j₁ <;> by_cases hb : j₁.succAbove b < j₁ <;>
    simp only [ha, hb, ↓reduceIte]
  · have hkey := hz' hjab
    linarith
  · have hjb : j₁ < j₁.succAbove b := lt_of_le_of_ne (not_lt.mp hb) hne_b.symm
    have hza := hz' ha.le
    have hzb := hz' hjb.le
    by_cases hp1 : inst.prob j₁ = 1
    · rw [hp1] at hza hzb ⊢
      have hzero : (1 - inst.prob (j₁.succAbove a)) * (1 * inst.reward j₁) = 0 := by
        nlinarith [inst.one_sub_prob_nonneg (j₁.succAbove a), inst.reward_nonneg j₁]
      rcases mul_eq_zero.mp hzero with hpa1 | hr1
      · have hpa : inst.prob (j₁.succAbove a) = 1 := by linarith
        rw [hpa]
        nlinarith [inst.prob_mul_reward_nonneg (j₁.succAbove a),
          inst.one_sub_prob_nonneg (j₁.succAbove b)]
      · have hw0 : inst.prob j₁ * inst.reward j₁ = 0 := by rw [hp1]; linarith
        have hwb0 : inst.prob (j₁.succAbove b) * inst.reward (j₁.succAbove b) = 0 :=
          le_antisymm (by linarith [hmax (j₁.succAbove b)])
            (inst.prob_mul_reward_nonneg (j₁.succAbove b))
        have hwa0 : inst.prob (j₁.succAbove a) * inst.reward (j₁.succAbove a) = 0 :=
          le_antisymm (by linarith [hmax (j₁.succAbove a)])
            (inst.prob_mul_reward_nonneg (j₁.succAbove a))
        rw [hwa0, hwb0, show inst.reward j₁ = 0 by linarith]
        ring_nf
        exact le_rfl
    · have h1p1 : 0 < 1 - inst.prob j₁ :=
        sub_pos.mpr (lt_of_le_of_ne (inst.prob_le_one j₁) hp1)
      have hp1_nn := inst.prob_nonneg j₁
      have h1a := inst.one_sub_prob_nonneg (j₁.succAbove a)
      have h1b := inst.one_sub_prob_nonneg (j₁.succAbove b)
      have h1 : 0 ≤ inst.prob (j₁.succAbove a) * inst.reward (j₁.succAbove a) *
          (1 - inst.prob j₁) - inst.prob j₁ * inst.reward j₁ *
          (1 - inst.prob (j₁.succAbove a)) := sub_nonneg.mpr hza
      have h2 : 0 ≤ inst.prob j₁ * inst.reward j₁ * (1 - inst.prob (j₁.succAbove b)) -
          inst.prob (j₁.succAbove b) * inst.reward (j₁.succAbove b) *
          (1 - inst.prob j₁) := sub_nonneg.mpr hzb
      have h1' := mul_nonneg h1 h1b
      have h2' := mul_nonneg (mul_nonneg hp1_nn h1a) h2
      nlinarith
  · exact absurd (hjab.trans_lt hb) ha
  · have hkey := hz' hjab
    have hp1 := inst.prob_nonneg j₁
    nlinarith

/-- Telescoping identity: `1 - ∏_{j ∈ A} π_j = ∑_{j ∈ A} (1 - π_j) ∏_{i ∈ A, i < j} π_i`. -/
private theorem one_sub_subsetProd_eq_sum {n : ℕ} (inst : UJSSPInstance n)
    (A : Finset (Fin n)) :
    1 - subsetProd inst A =
      ∑ j ∈ A, (1 - inst.prob j) * ∏ i ∈ A.filter (· < j), inst.prob i := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hA : A.Nonempty
    · let m := A.min' hA
      have hm : m ∈ A := A.min'_mem hA
      let A' := A.erase m
      have hlt : ∀ s ∈ A', m < s := fun s hs =>
        lt_of_le_of_ne (A.min'_le s (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs).symm
      have hA_eq : A = insert m A' := (Finset.insert_erase hm).symm
      rw [hA_eq, subsetProd_insert inst (Finset.notMem_erase m A),
        Finset.sum_insert (Finset.notMem_erase m A)]
      have hfilt_m : (insert m A').filter (· < m) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and,
          not_lt]
        rintro (rfl | hx)
        · exact le_rfl
        · exact (hlt x hx).le
      rw [hfilt_m, Finset.prod_empty, mul_one]
      have hsum :
          (∑ s ∈ A', (1 - inst.prob s) * ∏ i ∈ (insert m A').filter (· < s), inst.prob i) =
            inst.prob m *
              ∑ s ∈ A', (1 - inst.prob s) * ∏ i ∈ A'.filter (· < s), inst.prob i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hfilt_s : (insert m A').filter (· < s) = insert m (A'.filter (· < s)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxs⟩
          · rintro (rfl | ⟨hx, hxs⟩)
            · exact ⟨Or.inl rfl, hlt s hs⟩
            · exact ⟨Or.inr hx, hxs⟩
        rw [hfilt_s, Finset.prod_insert (by simp [A'])]
        ring
      rw [hsum, ← ih A' (Finset.erase_ssubset hm)]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

private theorem subsetReward_contractJob {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) (j₁ : Fin (n + 1)) (S : Finset (Fin n)) :
    subsetReward (contractJob inst hz j₁) S =
      subsetReward inst (insert j₁ (S.map j₁.succAboveEmb)) - subsetReward inst {j₁} := by
  let S' := S.map j₁.succAboveEmb
  have hj₁S' : j₁ ∉ S' := by
    simp only [S', Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
    intro k _ hk
    exact j₁.succAbove_ne k hk
  let A := S.filter (fun k => j₁.succAbove k < j₁)
  let B := S.filter (fun k => j₁ < j₁.succAbove k)
  have hS_eq : S = A ∪ B := by
    ext k
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy (j₁.succAbove k) j₁ with hlt | heq | hgt
      · exact Or.inl ⟨hk, hlt⟩
      · exact absurd heq (j₁.succAbove_ne k)
      · exact Or.inr ⟨hk, hgt⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hAB_lt : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb =>
    j₁.succAbove_lt_succAbove_iff.mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2)
  have hA_map : A.map j₁.succAboveEmb = S'.filter (· < j₁) := by
    ext x
    simp only [A, S', Finset.mem_map, Finset.mem_filter, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨k, ⟨hk, hlt⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hlt⟩
    · rintro ⟨⟨k, hk, rfl⟩, hlt⟩
      exact ⟨k, ⟨hk, hlt⟩, rfl⟩
  have hB_map : B.map j₁.succAboveEmb = S'.filter (j₁ < ·) := by
    ext x
    simp only [B, S', Finset.mem_map, Finset.mem_filter, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨k, ⟨hk, hgt⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hgt⟩
    · rintro ⟨⟨k, hk, rfl⟩, hgt⟩
      exact ⟨k, ⟨hk, hgt⟩, rfl⟩
  have hprodA : subsetProd (contractJob inst hz j₁) A = subsetProd inst (S'.filter (· < j₁)) := by
    rw [← hA_map, subsetProd_eq_prod, subsetProd_eq_prod, Finset.prod_map]
    rfl
  have hrewA :
      subsetReward (contractJob inst hz j₁) A =
        subsetReward inst (S'.filter (· < j₁)) -
          (1 - subsetProd inst (S'.filter (· < j₁))) * (inst.prob j₁ * inst.reward j₁) := by
    rw [subsetReward_eq_sum_lt, subsetReward_eq_sum_lt, one_sub_subsetProd_eq_sum,
      ← hA_map, Finset.sum_map, Finset.sum_map, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : j₁.succAbove k < j₁ := (Finset.mem_filter.mp hk).2
    rw [contractJob_prob_mul_reward]
    simp only [contractWeight, hlt, ↓reduceIte, Fin.succAboveEmb_apply]
    have hfilt :
        (A.map j₁.succAboveEmb).filter (· < j₁.succAbove k) =
          (A.filter (· < k)).map j₁.succAboveEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hik⟩
        exact ⟨i, ⟨hi, j₁.succAbove_lt_succAbove_iff.mp hik⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hik⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, j₁.succAbove_lt_succAbove_iff.mpr hik⟩
    rw [hfilt, Finset.prod_map]
    change _ * ∏ i ∈ A.filter (· < k), inst.prob (j₁.succAbove i) = _
    simp only [Fin.succAboveEmb_apply]
    ring
  have hrewB :
      subsetReward (contractJob inst hz j₁) B =
        inst.prob j₁ * subsetReward inst (S'.filter (j₁ < ·)) := by
    rw [subsetReward_eq_sum_lt, subsetReward_eq_sum_lt, ← hB_map, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hgt : j₁ < j₁.succAbove k := (Finset.mem_filter.mp hk).2
    rw [contractJob_prob_mul_reward]
    simp only [contractWeight, not_lt.mpr hgt.le, ↓reduceIte, Fin.succAboveEmb_apply]
    have hfilt :
        (B.map j₁.succAboveEmb).filter (· < j₁.succAbove k) =
          (B.filter (· < k)).map j₁.succAboveEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hik⟩
        exact ⟨i, ⟨hi, j₁.succAbove_lt_succAbove_iff.mp hik⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hik⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, j₁.succAbove_lt_succAbove_iff.mpr hik⟩
    rw [hfilt, Finset.prod_map]
    change _ * ∏ i ∈ B.filter (· < k), inst.prob (j₁.succAbove i) = _
    simp only [Fin.succAboveEmb_apply]
    ring
  have hsplit := subsetReward_insert_split inst hj₁S'
  conv_lhs => rw [hS_eq]
  rw [subsetReward_union_of_lt _ hAB_lt, hrewA, hprodA, hrewB, subsetReward_singleton]
  change _ = subsetReward inst (insert j₁ S') - inst.prob j₁ * inst.reward j₁
  rw [hsplit]
  ring

/-- A (possibly non-strict) greedy trace for maximizing `subsetReward` at fixed cardinality
(Stadje 1995 / Chade & Smith 2006 Marginal Improvement Algorithm). -/
inductive IsRewardGreedyTrace {n : ℕ} (inst : UJSSPInstance n) : Finset (Fin n) → Prop
  | empty : IsRewardGreedyTrace inst ∅
  | step {S : Finset (Fin n)} {k : Fin n} :
      IsRewardGreedyTrace inst S → k ∉ S →
      (∀ j ∉ S, subsetReward inst (insert j S) ≤ subsetReward inst (insert k S)) →
      IsRewardGreedyTrace inst (insert k S)

private theorem isRewardGreedyTrace_contract {n : ℕ} (inst : UJSSPInstance (n + 1))
    (hz : inst.IsZOrdered) {S : Finset (Fin (n + 1))} (htr : IsRewardGreedyTrace inst S)
    (hS : S.Nonempty) :
    ∃ (j₁ : Fin (n + 1)) (S₀ : Finset (Fin n)),
      S = insert j₁ (S₀.map j₁.succAboveEmb) ∧
      (∀ j, inst.prob j * inst.reward j ≤ inst.prob j₁ * inst.reward j₁) ∧
      IsRewardGreedyTrace (contractJob inst hz j₁) S₀ := by
  induction htr with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @step U k hU hk hmax ih =>
    by_cases hUne : U.Nonempty
    · obtain ⟨j₁, U₀, hUeq, hmax₁, htr₀⟩ := ih hUne
      have hkj₁ : k ≠ j₁ := fun heq => hk (by rw [hUeq, heq]; exact Finset.mem_insert_self j₁ _)
      obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hkj₁
      have hk₀ : k₀ ∉ U₀ := fun hm =>
        hk (hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem j₁.succAboveEmb hm))
      refine ⟨j₁, insert k₀ U₀, ?_, hmax₁, IsRewardGreedyTrace.step htr₀ hk₀ ?_⟩
      · rw [hUeq, Finset.map_insert, Finset.insert_comm]
        rfl
      · intro j₀ hj₀
        rw [subsetReward_contractJob, subsetReward_contractJob]
        have hjnot : j₁.succAbove j₀ ∉ U := by
          rw [hUeq, Finset.mem_insert, Finset.mem_map]
          push Not
          refine ⟨j₁.succAbove_ne j₀, fun x hx hEq => hj₀ ?_⟩
          exact (j₁.succAbove_right_injective hEq) ▸ hx
        have hle := hmax (j₁.succAbove j₀) hjnot
        have h1 : insert j₁ ((insert j₀ U₀).map j₁.succAboveEmb) = insert (j₁.succAbove j₀) U := by
          rw [hUeq, Finset.map_insert, Finset.insert_comm]
          rfl
        have h2 : insert j₁ ((insert k₀ U₀).map j₁.succAboveEmb) = insert (j₁.succAbove k₀) U := by
          rw [hUeq, Finset.map_insert, Finset.insert_comm]
          rfl
        rw [h1, h2]
        linarith
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      subst hU0
      refine ⟨k, ∅, by simp, fun j => ?_, IsRewardGreedyTrace.empty⟩
      have h := hmax j (Finset.notMem_empty j)
      simpa only [show insert j (∅ : Finset (Fin (n + 1))) = {j} from rfl,
        show insert k (∅ : Finset (Fin (n + 1))) = {k} from rfl, subsetReward_singleton] using h

/-- **Fixed-cardinality greedy optimality (Stadje 1995 / Chade & Smith 2006)**:
every reward-greedy subset `S` maximizes `subsetReward inst` over all subsets of cardinality
`S.card`. -/
theorem fixed_card_greedy_optimal :
    ∀ {n : ℕ} (inst : UJSSPInstance n), inst.IsZOrdered →
      ∀ {S : Finset (Fin n)}, IsRewardGreedyTrace inst S →
        ∀ T : Finset (Fin n), T.card = S.card → subsetReward inst T ≤ subsetReward inst S := by
  intro n
  induction n with
  | zero =>
    intro inst _ S _ T _
    have hT : T = S := Subsingleton.elim T S
    rw [hT]
  | succ n ih =>
    intro inst hz S htr T hcard
    by_cases hSne : S.Nonempty
    · obtain ⟨j₁, S₀, rfl, hmax₁, htr₀⟩ := isRewardGreedyTrace_contract inst hz htr hSne
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Finset.card_pos.mpr hSne)
      obtain ⟨T', hT'card, hj₁T', hTT'⟩ :=
        exists_card_mem_ge_of_argmax_singleton inst hz hmax₁ hTne
      let T₀ : Finset (Fin n) := Finset.univ.filter fun k => j₁.succAbove k ∈ T'
      have hT'_eq : T' = insert j₁ (T₀.map j₁.succAboveEmb) := by
        ext x
        simp only [T₀, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.succAboveEmb_apply]
        constructor
        · intro hx
          by_cases hxj : x = j₁
          · exact Or.inl hxj
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxj
            exact Or.inr ⟨k, hx, rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact hj₁T'
          · exact hk
      have hj₁_not_S₀ : j₁ ∉ S₀.map j₁.succAboveEmb := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
        intro k _ hk; exact j₁.succAbove_ne k hk
      have hj₁_not_T₀ : j₁ ∉ T₀.map j₁.succAboveEmb := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
        intro k _ hk; exact j₁.succAbove_ne k hk
      have hcard₀ : T₀.card = S₀.card := by
        have h1 : T'.card = T₀.card + 1 := by
          rw [hT'_eq, Finset.card_insert_of_notMem hj₁_not_T₀, Finset.card_map]
        have h2 : (insert j₁ (S₀.map j₁.succAboveEmb)).card = S₀.card + 1 := by
          rw [Finset.card_insert_of_notMem hj₁_not_S₀, Finset.card_map]
        omega
      have hih := ih (contractJob inst hz j₁) (contractJob_isZOrdered inst hz hmax₁) htr₀ T₀ hcard₀
      rw [subsetReward_contractJob, subsetReward_contractJob, ← hT'_eq] at hih
      linarith
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hS0, Finset.card_empty])
      rw [hS0, hT0]

private theorem equal_costs_greedy_prefix_bound {n : ℕ} (inst : UJSSPInstance n)
    {c : ℝ} (hc : ∀ j, inst.cost j = c) {S : Finset (Fin n)}
    (hreach : IsGreedyReachable (subsetNetProfit inst) S) :
    IsRewardGreedyTrace inst S ∧
      ∀ k ≤ S.card, ∃ U : Finset (Fin n),
        U.card = k ∧ IsRewardGreedyTrace inst U ∧
          subsetNetProfit inst U ≤ subsetNetProfit inst S := by
  have hcost_card : ∀ A : Finset (Fin n), subsetCost inst A = A.card * c := fun A => by
    rw [subsetCost_eq_sum]
    simp [hc]
  induction hreach with
  | empty =>
    refine ⟨IsRewardGreedyTrace.empty, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    exact ⟨∅, hk0.symm, IsRewardGreedyTrace.empty, le_rfl⟩
  | @step U k hU hstep ih =>
    obtain ⟨htrU, hprefU⟩ := ih
    obtain ⟨hkU, hklt, hkmax⟩ := isGreedyStep_iff.mp hstep
    have hrmax : ∀ j ∉ U, subsetReward inst (insert j U) ≤ subsetReward inst (insert k U) := by
      intro j hj
      have h := hkmax j hj
      simp only [subsetNetProfit_eq, hcost_card, Finset.card_insert_of_notMem hj,
        Finset.card_insert_of_notMem hkU] at h
      linarith
    have htr' := IsRewardGreedyTrace.step htrU hkU hrmax
    refine ⟨htr', fun m hm => ?_⟩
    rw [Finset.card_insert_of_notMem hkU] at hm
    by_cases hmeq : m = U.card + 1
    · exact ⟨insert k U, by rw [Finset.card_insert_of_notMem hkU, hmeq], htr', le_rfl⟩
    · obtain ⟨W, hWcard, hWtr, hWle⟩ := hprefU m (by omega)
      exact ⟨W, hWcard, hWtr, hWle.trans hklt.le⟩

/-- **Identical costs optimality (Section 3.1, Stadje 1995 / Chade & Smith 2006)**:
if all jobs have the same cost `c_j = c`, then every output of Algorithm 1 (`alg:ga`) is an
optimal UJSSP solution. -/
theorem greedy_optimal_of_equal_costs {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {c : ℝ} (hc : ∀ j, inst.cost j = c)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (subsetNetProfit inst) S) :
    IsOptimalSubset inst S := by
  have hcost_card : ∀ A : Finset (Fin n), subsetCost inst A = A.card * c := fun A => by
    rw [subsetCost_eq_sum]
    simp [hc]
  obtain ⟨hreach, hterm⟩ := isGreedyOutput_iff.mp hgreedy
  have hterm' := isGreedyTerminal_iff.mp hterm
  obtain ⟨htrS, hprefS⟩ := equal_costs_greedy_prefix_bound inst hc hreach
  rw [isOptimalSubset_iff]
  intro T
  by_cases hcard : T.card ≤ S.card
  · obtain ⟨U, hUcard, hUtr, hUle⟩ := hprefS T.card hcard
    have hrew := fixed_card_greedy_optimal inst hz hUtr T hUcard.symm
    have hzTU : subsetNetProfit inst T ≤ subsetNetProfit inst U := by
      simp only [subsetNetProfit_eq, hcost_card, hUcard]
      linarith
    exact hzTU.trans hUle
  · have hsub := subsetReward_isSubmodular inst hz
    have hext : ∀ d : ℕ, S.card + d ≤ n →
        ∃ U : Finset (Fin n),
          S ⊆ U ∧ U.card = S.card + d ∧ IsRewardGreedyTrace inst U ∧
            subsetNetProfit inst U ≤ subsetNetProfit inst S := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨S, Finset.Subset.refl S, by simp, htrS, le_rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨U, hSU, hUcard, hUtr, hUle⟩ := ih (by omega)
        have hrem : (Finset.univ \ U).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub_u : Finset.univ ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hcard_u : n ≤ U.card := by
            simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub_u
          omega
        obtain ⟨k, hkmem, hkmax⟩ :=
          Finset.exists_max_image (Finset.univ \ U) (fun j => subsetReward inst (insert j U)) hrem
        have hkU : k ∉ U := (Finset.mem_sdiff.mp hkmem).2
        have hkS : k ∉ S := fun h => hkU (hSU h)
        have hstep_le : subsetNetProfit inst (insert k U) ≤ subsetNetProfit inst U := by
          have hdm := (isSubmodular_iff_marginalGain_le.mp hsub) k hSU hkU
          have hts := hterm' k hkS
          simp only [marginalGain, subsetNetProfit_eq, hcost_card,
            Finset.card_insert_of_notMem hkU, Finset.card_insert_of_notMem hkS,
            Nat.cast_add, Nat.cast_one] at hdm hts ⊢
          linarith
        refine ⟨insert k U, hSU.trans (Finset.subset_insert k U), ?_, ?_, hstep_le.trans hUle⟩
        · rw [Finset.card_insert_of_notMem hkU, hUcard]
          omega
        · exact IsRewardGreedyTrace.step hUtr hkU fun j hj =>
            hkmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    have hTle : T.card ≤ n := T.card_le_univ.trans_eq (Fintype.card_fin n)
    obtain ⟨U, _, hUcard, hUtr, hUle⟩ := hext (T.card - S.card) (by omega)
    have hUcard' : U.card = T.card := by omega
    have hrew := fixed_card_greedy_optimal inst hz hUtr T hUcard'.symm
    have hzTU : subsetNetProfit inst T ≤ subsetNetProfit inst U := by
      simp only [subsetNetProfit_eq, hcost_card, hUcard']
      linarith
    exact hzTU.trans hUle

end EqualCosts

end Papers.arxiv_2511_17105
