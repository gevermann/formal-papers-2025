module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.RepMatch

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for RepMatch (Section 4.2)

Formalization of Section 4.2 (`main.tex:361-450`) of *Fair metric distortion for matching with
preferences* (`arXiv:2510.05460`): under worst-case tie-breaking, Algorithm 1 (`alg:rep-match`)
can output a matching with worst-case top-`k` distortion `Ω(k n)`, max-distortion `Ω(n)`, and
sum-distortion `Ω(n^2)`.

## Main results

* `Papers.arxiv_2510_05460.repMatchLB_common_favorite` (`clm:mod-rep-match-lb-common-favorite`,
  `main.tex:427-429`): for every `0 ≤ t ≤ ℓ - 1`, item `b_{t+1}` is among agent `a_t`'s
  favorite `∑_{r=0}^t |A_r| = 2 ^ t` items.
* `Papers.arxiv_2510_05460.repMatchLB_can_return_any_matching` (Claim at `main.tex:437-448`):
  on the constructed `2 ^ ℓ`-agent instance, every perfect matching `M` is a valid output of
  Algorithm 1 under worst-case tie-breaking.
* `Papers.arxiv_2510_05460.repMatch_topKDistortion_lower_bound` (`thm:mod-rep-match-lb-topk`,
  `main.tex:367-369`): for every `ℓ ≥ 1` (`n = 2 ^ ℓ`) and `1 ≤ k ≤ n`, Algorithm 1 can produce
  a matching with worst-case top-`k` distortion at least `min(k, n/2) * (n/2) ≥ (1/4) * k * n`.
* `Papers.arxiv_2510_05460.repMatch_max_and_sum_lower_bound` (`cor:mod-rep-match-lb-max-sum`,
  `main.tex:372-374`): Algorithm 1 can produce a matching with worst-case max-distortion at
  least `n / 2` (`Ω(n)`) and worst-case sum-distortion at least `n ^ 2 / 4` (`Ω(n^2)`).
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-! ### Group indexing and metric construction (`main.tex:380-425`) -/

/-- Group index `t ∈ {0, 1, ..., ℓ}` of an index `m < 2 ^ ℓ`:
`0 ↦ 0` (`A_0, B_0`), and `m ∈ [2^(t-1), 2^t) ↦ t` (`A_t, B_t`). -/
def repMatchLBGroup (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log 2 m + 1

private theorem repMatchLBGroup_zero : repMatchLBGroup 0 = 0 := rfl

private theorem repMatchLBGroup_eq_zero_iff (m : ℕ) : repMatchLBGroup m = 0 ↔ m = 0 := by
  unfold repMatchLBGroup
  split_ifs with hm
  · simp [hm]
  · simp [hm]

private theorem repMatchLBGroup_pos_iff {m t : ℕ} (ht : 1 ≤ t) :
    repMatchLBGroup m = t ↔ 2 ^ (t - 1) ≤ m ∧ m < 2 ^ t := by
  unfold repMatchLBGroup
  split_ifs with hm
  · subst hm
    have hpow : 0 < 2 ^ (t - 1) := by positivity
    omega
  · constructor
    · intro h
      have hlog : Nat.log 2 m = t - 1 := by omega
      refine ⟨(Nat.le_log_iff_pow_le (by norm_num) hm).mp (le_of_eq hlog.symm), ?_⟩
      have hlt : Nat.log 2 m < t := by omega
      exact (Nat.log_lt_iff_lt_pow (by norm_num) hm).mp hlt
    · rintro ⟨h1, h2⟩
      have hge : t - 1 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by norm_num) hm).mpr h1
      have hlt : Nat.log 2 m < t := (Nat.log_lt_iff_lt_pow (by norm_num) hm).mpr h2
      omega

private theorem repMatchLBGroup_le {ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    repMatchLBGroup i.val ≤ ℓ := by
  unfold repMatchLBGroup
  split_ifs with h0
  · exact Nat.zero_le ℓ
  · have hlt : Nat.log 2 i.val < ℓ := Nat.log_lt_of_lt_pow h0 i.isLt
    omega

/-- Agent subset `A_t` for `0 ≤ t ≤ ℓ`. -/
def repMatchLBGroupSet (ℓ t : ℕ) : Finset (Fin (2 ^ ℓ)) :=
  Finset.univ.filter (fun i : Fin (2 ^ ℓ) ↦ repMatchLBGroup i.val = t)

/-- Prefix agent set `⋃_{r ≤ t} A_r = {i | i.val < 2 ^ t}`. -/
def repMatchLBPrefixSet (ℓ t : ℕ) : Finset (Fin (2 ^ ℓ)) :=
  Finset.univ.filter (fun i : Fin (2 ^ ℓ) ↦ i.val < 2 ^ t)

/-- Distinguished agent `a_t ∈ A_t` (also the index of distinguished item `b_t ∈ B_t`). -/
def repMatchLBRep (ℓ t : ℕ) (ht : t ≤ ℓ) : Fin (2 ^ ℓ) :=
  if h0 : t = 0 then ⟨0, by positivity⟩
  else ⟨2 ^ (t - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

private theorem repMatchLBRep_mem_groupSet {ℓ t : ℕ} (ht : t ≤ ℓ) :
    repMatchLBRep ℓ t ht ∈ repMatchLBGroupSet ℓ t := by
  simp only [repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ, true_and, repMatchLBRep]
  split_ifs with h0
  · subst h0; rfl
  · rw [repMatchLBGroup_pos_iff (by omega)]
    exact ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

private theorem card_repMatchLBPrefixSet {ℓ t : ℕ} (ht : t ≤ ℓ) :
    (repMatchLBPrefixSet ℓ t).card = 2 ^ t := by
  have hle : 2 ^ t ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) ht
  have hbij : (repMatchLBPrefixSet ℓ t).card = (Finset.range (2 ^ t)).card := by
    refine Finset.card_nbij (fun i : Fin (2 ^ ℓ) ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, repMatchLBPrefixSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_range] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hle⟩, by simp [repMatchLBPrefixSet, hm], rfl⟩
  rw [hbij, Finset.card_range]

private theorem card_repMatchLBGroupSet_zero (ℓ : ℕ) :
    (repMatchLBGroupSet ℓ 0).card = 1 := by
  have heq : repMatchLBGroupSet ℓ 0 = {⟨0, by positivity⟩} := by
    ext i
    simp only [repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, repMatchLBGroup_eq_zero_iff]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  rw [heq, Finset.card_singleton]

private theorem card_repMatchLBGroupSet_pos {ℓ t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ ℓ) :
    (repMatchLBGroupSet ℓ t).card = 2 ^ (t - 1) := by
  have hsplit : repMatchLBPrefixSet ℓ t =
      repMatchLBPrefixSet ℓ (t - 1) ∪ repMatchLBGroupSet ℓ t := by
    ext i
    simp only [repMatchLBPrefixSet, repMatchLBGroupSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, repMatchLBGroup_pos_iff ht1]
    have hlt : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hdisj : Disjoint (repMatchLBPrefixSet ℓ (t - 1)) (repMatchLBGroupSet ℓ t) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [repMatchLBPrefixSet, repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ,
      true_and, repMatchLBGroup_pos_iff ht1] at h1 h2
    omega
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, card_repMatchLBPrefixSet ht,
    card_repMatchLBPrefixSet (by omega : t - 1 ≤ ℓ)] at hcard
  have h2pow : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
    have : t = (t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  omega

/-- The cumulative size `∑_{r=0}^t |A_r|` equals `2 ^ t`. -/
theorem sum_card_repMatchLBGroupSet {ℓ t : ℕ} (ht : t ≤ ℓ) :
    ∑ r ∈ Finset.range (t + 1), (repMatchLBGroupSet ℓ r).card = 2 ^ t := by
  induction t with
  | zero =>
    simp [card_repMatchLBGroupSet_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (by omega), card_repMatchLBGroupSet_pos (by omega) ht]
    simp only [add_tsub_cancel_right]
    rw [pow_succ]
    omega

/-- Real-line position of agent `i` in the RepMatch lower-bound instance (`main.tex:387-389`). -/
def repMatchLBAgentPos {ℓ : ℕ} (i : Fin (2 ^ ℓ)) : ℝ :=
  if i.val = 0 then 0 else ((2 ^ repMatchLBGroup i.val : ℕ) : ℝ) - 1

/-- Real-line position of item `j` in the RepMatch lower-bound instance (`main.tex:382-385`). -/
def repMatchLBItemPos {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : ℝ :=
  if j.val = 0 then -1 else ((2 ^ repMatchLBGroup j.val : ℕ) : ℝ) - 1

/-- The real-line pseudometric `d` for the RepMatch lower-bound construction. -/
@[instance_reducible]
def repMatchLBMetric (ℓ : ℕ) : PseudoMetricSpace (Fin (2 ^ ℓ) ⊕ Fin (2 ^ ℓ)) :=
  linePseudoMetric (Sum.elim repMatchLBAgentPos repMatchLBItemPos)

/-- Lexicographic ranking key `(dist, -itemPos, itemIndex)` implementing the paper's tie-breaking
rule (`main.tex:425`): break ties in favor of items further to the right and in favor of smaller
index (making `b_t` the favorite in `B_t`). -/
private def repMatchLBKey {ℓ : ℕ} (i j : Fin (2 ^ ℓ)) : ℝ ×ₗ ℝ ×ₗ ℕ :=
  toLex (|repMatchLBAgentPos i - repMatchLBItemPos j|, toLex (-repMatchLBItemPos j, j.val))

private theorem repMatchLBKey_injective {ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    Function.Injective (repMatchLBKey i) := by
  intro j₁ j₂ h
  have h1 := congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  exact Fin.ext h1

/-- Ordinal preference profile `σ` for the RepMatch lower-bound construction
(`main.tex:423-425`). -/
noncomputable def repMatchLBProfile (ℓ : ℕ) : Profile (2 ^ ℓ) :=
  fun i ↦ Tuple.sort (repMatchLBKey i)

/-- The line metric `repMatchLBMetric ℓ` is consistent with `repMatchLBProfile ℓ`. -/
theorem isConsistent_repMatchLBMetric (ℓ : ℕ) :
    IsConsistent (repMatchLBMetric ℓ) (repMatchLBProfile ℓ) := by
  rw [isConsistent_iff_monotone]
  intro a r₁ r₂ hr
  have hmono := Tuple.monotone_sort (repMatchLBKey a) hr
  have hfst : (ofLex (repMatchLBKey a (repMatchLBProfile ℓ a r₁))).1 ≤
      (ofLex (repMatchLBKey a (repMatchLBProfile ℓ a r₂))).1 := by
    rcases eq_or_lt_of_le hmono with heq | hlt
    · exact le_of_eq (congrArg (fun x ↦ (ofLex x).1) heq)
    · rw [Prod.Lex.lt_iff] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact le_of_eq h1
  simpa [repMatchLBMetric, repMatchLBKey] using hfst

/-- Rank of `j` under `Tuple.sort key` for an injective key equals the number of items with
strictly smaller key. -/
private theorem rank_tupleSort_eq_card_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {key : Fin n → α} (hinj : Function.Injective key) (j : Fin n) :
    ((Tuple.sort key).symm j).val =
      (Finset.univ.filter (fun x : Fin n ↦ key x < key j)).card := by
  let π : Equiv.Perm (Fin n) := Tuple.sort key
  have hstrict : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hinj.comp π.injective)
  have hbij : (Finset.univ.filter (fun x : Fin n ↦ key x < key j)).card =
      (Finset.range ((π.symm j).val)).card := by
    refine Finset.card_nbij (fun x : Fin n ↦ (π.symm x).val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hx ⊢
      have hx' : (key ∘ π) (π.symm x) < (key ∘ π) (π.symm j) := by simpa using hx
      exact hstrict.lt_iff_lt.mp hx'
    · intro x₁ _ x₂ _ h
      exact π.symm.injective (Fin.ext h)
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      have hmn : m < n := lt_trans hm (π.symm j).isLt
      refine ⟨π ⟨m, hmn⟩, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : (⟨m, hmn⟩ : Fin n) < π.symm j := hm
      simpa using hstrict hlt
  rw [hbij, Finset.card_range]

/-- **Claim 4.6 (`clm:mod-rep-match-lb-common-favorite`, `main.tex:427-429`)**:
for every `0 ≤ t ≤ ℓ - 1`, item `b_{t+1}` is one of agent `a_t`'s favorite
`∑_{r=0}^t |A_r| = 2 ^ t` items. -/
theorem repMatchLB_common_favorite {ℓ t : ℕ} (ht : t + 1 ≤ ℓ) :
    repMatchLBRep ℓ (t + 1) ht ∈
      topItems (repMatchLBProfile ℓ) (repMatchLBRep ℓ t (by omega))
        (∑ r ∈ Finset.range (t + 1), (repMatchLBGroupSet ℓ r).card) := by
  rw [sum_card_repMatchLBGroupSet (by omega : t ≤ ℓ), mem_topItems_iff]
  let a := repMatchLBRep ℓ t (by omega)
  let b := repMatchLBRep ℓ (t + 1) ht
  change ((Tuple.sort (repMatchLBKey a)).symm b).val < 2 ^ t
  rw [rank_tupleSort_eq_card_lt (repMatchLBKey_injective a) b]
  have hb_val : b.val = 2 ^ t := by simp [b, repMatchLBRep]
  have hb_grp : repMatchLBGroup b.val = t + 1 := by
    have := repMatchLBRep_mem_groupSet ht
    simpa [b, repMatchLBGroupSet] using this
  have hb_pos : repMatchLBItemPos b = ((2 ^ (t + 1) : ℕ) : ℝ) - 1 := by
    have hne : b.val ≠ 0 := by rw [hb_val]; positivity
    simp [repMatchLBItemPos, hne, hb_grp]
  have hab_dist : |repMatchLBAgentPos a - repMatchLBItemPos b| = (2 ^ t : ℝ) := by
    rw [hb_pos]
    by_cases ht0 : t = 0
    · subst ht0
      have ha0 : a.val = 0 := by simp [a, repMatchLBRep]
      simp [repMatchLBAgentPos, ha0]
      norm_num
    · have ha_ne : a.val ≠ 0 := by simp [a, repMatchLBRep, ht0]
      have ha_grp : repMatchLBGroup a.val = t := by
        have := repMatchLBRep_mem_groupSet (show t ≤ ℓ by omega)
        simpa [a, repMatchLBGroupSet] using this
      simp only [repMatchLBAgentPos, ha_ne, ↓reduceIte, ha_grp]
      have hpow : ((2 ^ (t + 1) : ℕ) : ℝ) = 2 * ((2 ^ t : ℕ) : ℝ) := by push_cast [pow_succ]; ring
      rw [hpow]
      have hsub : ((2 ^ t : ℕ) : ℝ) - 1 - (2 * ((2 ^ t : ℕ) : ℝ) - 1) = -((2 ^ t : ℕ) : ℝ) := by
        ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      norm_cast
  -- Every item `x` strictly preferred by `a` over `b` must have `1 ≤ x.val < 2 ^ t`.
  let S : Finset (Fin (2 ^ ℓ)) :=
    Finset.univ.filter (fun x : Fin (2 ^ ℓ) ↦ 1 ≤ x.val ∧ x.val < 2 ^ t)
  have hsub :
      Finset.univ.filter (fun x : Fin (2 ^ ℓ) ↦ repMatchLBKey a x < repMatchLBKey a b) ⊆ S := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    rw [repMatchLBKey, repMatchLBKey, Prod.Lex.toLex_lt_toLex] at hx
    simp only [hab_dist] at hx
    have hx_ne0 : x.val ≠ 0 := by
      intro hx0
      have hxpos : repMatchLBItemPos x = -1 := by simp [repMatchLBItemPos, hx0]
      have hdx : |repMatchLBAgentPos a - repMatchLBItemPos x| = (2 ^ t : ℝ) := by
        rw [hxpos]
        by_cases ht0 : t = 0
        · subst ht0
          have ha0 : a.val = 0 := by simp [a, repMatchLBRep]
          simp [repMatchLBAgentPos, ha0]
        · have ha_ne : a.val ≠ 0 := by simp [a, repMatchLBRep, ht0]
          have ha_grp : repMatchLBGroup a.val = t := by
            have := repMatchLBRep_mem_groupSet (show t ≤ ℓ by omega)
            simpa [a, repMatchLBGroupSet] using this
          simp only [repMatchLBAgentPos, ha_ne, ↓reduceIte, ha_grp]
          have hsub : ((2 ^ t : ℕ) : ℝ) - 1 - -1 = ((2 ^ t : ℕ) : ℝ) := by ring
          rw [hsub, abs_of_nonneg (by positivity)]
          norm_cast
      rw [hdx] at hx
      rcases hx with hlt | ⟨_, hlex2⟩
      · exact lt_irrefl _ hlt
      · rw [Prod.Lex.toLex_lt_toLex, hxpos, hb_pos] at hlex2
        have h2pow : (2 : ℝ) ≤ ((2 ^ (t + 1) : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ (t + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        rcases hlex2 with hlt | ⟨heq, _⟩ <;> linarith
    refine ⟨Nat.pos_of_ne_zero hx_ne0, ?_⟩
    by_contra hge
    push Not at hge
    have hgx_ge : t + 1 ≤ repMatchLBGroup x.val := by
      unfold repMatchLBGroup
      simp only [hx_ne0, ↓reduceIte]
      have hlog : t ≤ Nat.log 2 x.val := (Nat.le_log_iff_pow_le (by norm_num) hx_ne0).mpr hge
      omega
    have hxpos : repMatchLBItemPos x = ((2 ^ repMatchLBGroup x.val : ℕ) : ℝ) - 1 := by
      simp [repMatchLBItemPos, hx_ne0]
    rcases eq_or_lt_of_le hgx_ge with heqg | hltg
    · -- `x ∈ B_{t+1}`: same distance and position, but `x.val ≥ 2^t = b.val`.
      have hxpos' : repMatchLBItemPos x = repMatchLBItemPos b := by rw [hxpos, ← heqg, hb_pos]
      rw [hxpos'] at hx
      rcases hx with hlt | ⟨_, hlex2⟩
      · rw [hab_dist] at hlt; exact lt_irrefl _ hlt
      · rw [Prod.Lex.toLex_lt_toLex] at hlex2
        rcases hlex2 with hlt | ⟨_, hltv⟩
        · exact lt_irrefl _ hlt
        · rw [hb_val] at hltv; omega
    · -- `groupOf x ≥ t + 2`: strictly farther from `a` than `2^t`.
      have hpow_ge : 2 * 2 ^ (t + 1) ≤ 2 ^ repMatchLBGroup x.val := by
        calc
          2 * 2 ^ (t + 1) = 2 ^ (t + 2) := (pow_succ' 2 (t + 1)).symm
          _ ≤ 2 ^ repMatchLBGroup x.val := Nat.pow_le_pow_right (by norm_num) hltg
      have hpow_ge_r : (4 : ℝ) * (2 ^ t : ℝ) ≤ ((2 ^ repMatchLBGroup x.val : ℕ) : ℝ) := by
        have : 4 * 2 ^ t ≤ 2 ^ repMatchLBGroup x.val := by
          calc 4 * 2 ^ t = 2 * 2 ^ (t + 1) := by rw [pow_succ']; ring
            _ ≤ 2 ^ repMatchLBGroup x.val := hpow_ge
        exact_mod_cast this
      have ha_le : repMatchLBAgentPos a ≤ (2 ^ t : ℝ) := by
        by_cases ht0 : t = 0
        · subst ht0
          have ha0 : a.val = 0 := by simp [a, repMatchLBRep]
          simp [repMatchLBAgentPos, ha0]
        · have ha_ne : a.val ≠ 0 := by simp [a, repMatchLBRep, ht0]
          have ha_grp : repMatchLBGroup a.val = t := by
            have := repMatchLBRep_mem_groupSet (show t ≤ ℓ by omega)
            simpa [a, repMatchLBGroupSet] using this
          simp only [repMatchLBAgentPos, ha_ne, ↓reduceIte, ha_grp]
          have : ((2 ^ t : ℕ) : ℝ) = (2 ^ t : ℝ) := by norm_cast
          linarith
      have hdist_gt : (2 ^ t : ℝ) < |repMatchLBAgentPos a - repMatchLBItemPos x| := by
        rw [hxpos]
        have h2t : (1 : ℝ) ≤ (2 ^ t : ℝ) := one_le_pow₀ (by norm_num)
        have hneg : repMatchLBAgentPos a - (((2 ^ repMatchLBGroup x.val : ℕ) : ℝ) - 1) <
            -(2 ^ t : ℝ) := by linarith
        rw [abs_of_neg (by linarith)]
        linarith
      rcases hx with hlt | ⟨heq, _⟩ <;> linarith
  have hS_lt : S.card < 2 ^ t := by
    have hsubP : S ⊆ (repMatchLBPrefixSet ℓ t).erase ⟨0, by positivity⟩ := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.mpr ⟨?_, by simp [repMatchLBPrefixSet, hx.2]⟩
      intro h0
      have : x.val = 0 := congrArg Fin.val h0
      omega
    have h0mem : (⟨0, by positivity⟩ : Fin (2 ^ ℓ)) ∈ repMatchLBPrefixSet ℓ t := by
      simp [repMatchLBPrefixSet]
    have hle := Finset.card_le_card hsubP
    rw [Finset.card_erase_of_mem h0mem, card_repMatchLBPrefixSet (by omega : t ≤ ℓ)] at hle
    have hpos : 0 < 2 ^ t := by positivity
    omega
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hS_lt

/-- For every `1 ≤ t ≤ ℓ` and every agent `a ∈ A_t`, item `b_t` is agent `a`'s #1 favorite item. -/
private theorem repMatchLB_group_top_one {ℓ t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ ℓ)
    {a : Fin (2 ^ ℓ)} (ha : a ∈ repMatchLBGroupSet ℓ t) :
    repMatchLBRep ℓ t ht ∈ topItems (repMatchLBProfile ℓ) a 1 := by
  rw [mem_topItems_iff]
  let b := repMatchLBRep ℓ t ht
  change ((Tuple.sort (repMatchLBKey a)).symm b).val < 1
  rw [rank_tupleSort_eq_card_lt (repMatchLBKey_injective a) b]
  have ha_grp : repMatchLBGroup a.val = t := by
    simpa [repMatchLBGroupSet] using ha
  have ha_ne : a.val ≠ 0 := by
    intro h0; rw [h0, repMatchLBGroup_zero] at ha_grp; omega
  have hb_val : b.val = 2 ^ (t - 1) := by
    have ht0 : t ≠ 0 := by omega
    simp [b, repMatchLBRep, ht0]
  have hb_grp : repMatchLBGroup b.val = t := by
    have := repMatchLBRep_mem_groupSet ht
    simpa [b, repMatchLBGroupSet] using this
  have hb_ne : b.val ≠ 0 := by rw [hb_val]; positivity
  have hab_dist : |repMatchLBAgentPos a - repMatchLBItemPos b| = 0 := by
    simp [repMatchLBAgentPos, repMatchLBItemPos, ha_ne, hb_ne, ha_grp, hb_grp]
  have hemp :
      Finset.univ.filter (fun x : Fin (2 ^ ℓ) ↦ repMatchLBKey a x < repMatchLBKey a b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hlt
    rw [repMatchLBKey, repMatchLBKey, Prod.Lex.toLex_lt_toLex] at hlt
    simp only [hab_dist] at hlt
    rcases hlt with hdlt | ⟨hdeq, hlex2⟩
    · exact absurd hdlt (not_lt.mpr (abs_nonneg _))
    · have hxeq : repMatchLBItemPos x = repMatchLBAgentPos a := by
        have := abs_eq_zero.mp hdeq
        linarith
      have hbeq : repMatchLBItemPos b = repMatchLBAgentPos a := by
        simp [repMatchLBAgentPos, repMatchLBItemPos, ha_ne, hb_ne, ha_grp, hb_grp]
      rw [hxeq, ← hbeq, Prod.Lex.toLex_lt_toLex] at hlex2
      rcases hlex2 with h1 | ⟨_, hltv⟩
      · exact lt_irrefl _ h1
      · have hx_ne : x.val ≠ 0 := by
          intro hx0
          simp only [repMatchLBItemPos, hx0, ↓reduceIte, repMatchLBAgentPos, ha_ne, ha_grp] at hxeq
          have : (2 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
            have : 2 ≤ 2 ^ t := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
            exact_mod_cast this
          linarith
        have hx_grp : repMatchLBGroup x.val = t := by
          simp only [repMatchLBItemPos, hx_ne, ↓reduceIte, repMatchLBAgentPos, ha_ne,
            ha_grp] at hxeq
          have hpow_eq : (2 ^ repMatchLBGroup x.val : ℕ) = 2 ^ t := by
            have : ((2 ^ repMatchLBGroup x.val : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          exact Nat.pow_right_injective (by norm_num) hpow_eq
        have hx_ge : 2 ^ (t - 1) ≤ x.val := ((repMatchLBGroup_pos_iff ht1).mp hx_grp).1
        rw [hb_val] at hltv
        omega
  rw [hemp, Finset.card_empty]
  norm_num

/-! ### Phase 1 and Phase 2 merges (Claim 4.7, `main.tex:437-448`) -/

/-- Helper: absorb a finite set `T` of singleton clusters into an existing cluster `c`,
when `c.rep` and every `a ∈ T` share a common favorite item `b` (at threshold `1` for `a` and
at threshold `|c.agents|` for `c.rep`). -/
private theorem absorb_singletons {n : ℕ} {σ : Profile n}
    (R : Finset (RepCluster n)) (c : RepCluster n) (T : Finset (Fin n)) (b : Fin n)
    (hdisj_cT : Disjoint c.agents T)
    (hdisj_Rc : ∀ x ∈ R, Disjoint x.agents c.agents)
    (hdisj_RT : ∀ x ∈ R, Disjoint x.agents T)
    (hb_c : b ∈ topItems σ c.rep c.agents.card)
    (hb_T : ∀ a ∈ T, b ∈ topItems σ a 1) :
    Relation.ReflTransGen (RepMatchStep σ)
      (insert c
        (R ∪ T.image (fun a : Fin n ↦ (⟨{a}, a, Finset.mem_singleton_self a⟩ : RepCluster n))))
      (insert ⟨c.agents ∪ T, c.rep, Finset.mem_union_left T c.rep_mem⟩ R) := by
  induction T using Finset.induction_on generalizing c with
  | empty =>
    simp only [Finset.image_empty, Finset.union_empty]
    exact Relation.ReflTransGen.refl
  | insert a T haT ih =>
    have ha_not_c : a ∉ c.agents :=
      Finset.disjoint_right.mp hdisj_cT (Finset.mem_insert_self a T)
    have hdisj_cT' : Disjoint c.agents T :=
      hdisj_cT.mono_right (Finset.subset_insert a T)
    let sa : RepCluster n := ⟨{a}, a, Finset.mem_singleton_self a⟩
    let imgT : Finset (RepCluster n) :=
      T.image (fun x : Fin n ↦ (⟨{x}, x, Finset.mem_singleton_self x⟩ : RepCluster n))
    let C₀ : Finset (RepCluster n) := insert c (R ∪ insert sa imgT)
    have hC₀_eq : insert c (R ∪ (insert a T).image
        (fun x : Fin n ↦ (⟨{x}, x, Finset.mem_singleton_self x⟩ : RepCluster n))) = C₀ := by
      simp [C₀, sa, imgT]
    rw [hC₀_eq]
    have hc_mem : c ∈ C₀ := Finset.mem_insert_self c _
    have hsa_mem : sa ∈ C₀ :=
      Finset.mem_insert_of_mem (Finset.mem_union_right R (Finset.mem_insert_self sa imgT))
    have hne : c ≠ sa := by
      intro heq
      have : a ∈ c.agents := heq ▸ Finset.mem_singleton_self a
      exact ha_not_c this
    have hcard : sa.agents.card ≤ c.agents.card := by
      simpa [sa] using Finset.card_pos.mpr ⟨c.rep, c.rep_mem⟩
    have hba : b ∈ topItems σ sa.rep sa.agents.card := by
      simpa [sa] using hb_T a (Finset.mem_insert_self a T)
    let c' : RepCluster n := mergeCluster c sa
    have hstep : RepMatchStep σ C₀ (insert c' ((C₀.erase c).erase sa)) := by
      rw [repMatchStep_iff]
      exact ⟨c, hc_mem, sa, hsa_mem, hne, hcard, ⟨b, hb_c, hba⟩, rfl⟩
    have hc_not_R : c ∉ R := fun h ↦
      Finset.disjoint_left.mp (hdisj_Rc c h) c.rep_mem c.rep_mem
    have hc_not_img : c ∉ insert sa imgT := by
      intro h
      rw [Finset.mem_insert] at h
      rcases h with rfl | himg
      · exact hne rfl
      · rcases Finset.mem_image.mp himg with ⟨x, hxT, hxc⟩
        have : x ∈ c.agents := hxc ▸ Finset.mem_singleton_self x
        exact Finset.disjoint_left.mp hdisj_cT' this hxT
    have hsa_not_R : sa ∉ R := fun h ↦
      Finset.disjoint_left.mp (hdisj_RT sa h) (Finset.mem_singleton_self a)
        (Finset.mem_insert_self a T)
    have hsa_not_imgT : sa ∉ imgT := by
      intro h
      rcases Finset.mem_image.mp h with ⟨x, hxT, hxs⟩
      have hxa : x = a := by
        have := congrArg RepCluster.rep hxs
        simpa [sa] using this
      exact haT (hxa ▸ hxT)
    have herase : (C₀.erase c).erase sa = R ∪ imgT := by
      ext x
      simp only [C₀, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hxs, hxc, rfl | hxR | rfl | hxI⟩
        · exact absurd rfl hxc
        · exact Or.inl hxR
        · exact absurd rfl hxs
        · exact Or.inr hxI
      · rintro (hxR | hxI)
        · refine ⟨fun h ↦ hsa_not_R (h ▸ hxR), fun h ↦ hc_not_R (h ▸ hxR), Or.inr (Or.inl hxR)⟩
        · refine ⟨fun h ↦ hsa_not_imgT (h ▸ hxI),
            fun h ↦ hc_not_img (Finset.mem_insert_of_mem (h ▸ hxI)),
            Or.inr (Or.inr (Or.inr hxI))⟩
    rw [herase] at hstep
    have hdisj_c'T : Disjoint c'.agents T := by
      rw [mergeCluster_agents, Finset.disjoint_union_left]
      exact ⟨hdisj_cT', Finset.disjoint_singleton_left.mpr haT⟩
    have hdisj_Rc' : ∀ x ∈ R, Disjoint x.agents c'.agents := by
      intro x hx
      rw [mergeCluster_agents, Finset.disjoint_union_right]
      exact ⟨hdisj_Rc x hx,
        Finset.disjoint_singleton_right.mpr
          (Finset.disjoint_right.mp (hdisj_RT x hx) (Finset.mem_insert_self a T))⟩
    have hdisj_RT' : ∀ x ∈ R, Disjoint x.agents T :=
      fun x hx ↦ (hdisj_RT x hx).mono_right (Finset.subset_insert a T)
    have hb_c' : b ∈ topItems σ c'.rep c'.agents.card := by
      rw [mergeCluster_rep, mergeCluster_agents]
      exact topItems_mono σ c.rep (Finset.card_le_card Finset.subset_union_left) hb_c
    have hrest := ih c' hdisj_c'T hdisj_Rc' hdisj_RT' hb_c'
      (fun x hx ↦ hb_T x (Finset.mem_insert_of_mem hx))
    have hfinal :
        (⟨c'.agents ∪ T, c'.rep, Finset.mem_union_left T c'.rep_mem⟩ : RepCluster n) =
        ⟨c.agents ∪ insert a T, c.rep, Finset.mem_union_left (insert a T) c.rep_mem⟩ := by
      ext x
      · simp [c', sa, Finset.union_insert]
      · simp [c']
    rw [hfinal] at hrest
    exact Relation.ReflTransGen.head hstep hrest

/-- Cluster `⟨A_t, a_t⟩` for `0 ≤ t ≤ ℓ`. -/
private def groupCluster (ℓ t : ℕ) (ht : t ≤ ℓ) : RepCluster (2 ^ ℓ) :=
  ⟨repMatchLBGroupSet ℓ t, repMatchLBRep ℓ t ht, repMatchLBRep_mem_groupSet ht⟩

/-- Prefix cluster `⟨⋃_{r ≤ t} A_r, a_t⟩` for `0 ≤ t ≤ ℓ`. -/
private def prefixCluster (ℓ t : ℕ) (ht : t ≤ ℓ) : RepCluster (2 ^ ℓ) :=
  ⟨repMatchLBPrefixSet ℓ t, repMatchLBRep ℓ t ht, by
    simp only [repMatchLBPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, repMatchLBRep]
    split_ifs with h0
    · positivity
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

/-- Phase 1 intermediate state: groups `≤ m` are merged into `groupCluster`, while agents in
groups `> m` remain singletons. -/
private def phase1State (ℓ m : ℕ) : Finset (RepCluster (2 ^ ℓ)) :=
  (Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ t.val ≤ m)).image
    (fun t : Fin (ℓ + 1) ↦ groupCluster ℓ t.val (by omega)) ∪
  (Finset.univ.filter (fun a : Fin (2 ^ ℓ) ↦ m < repMatchLBGroup a.val)).image
    (fun a : Fin (2 ^ ℓ) ↦ (⟨{a}, a, Finset.mem_singleton_self a⟩ : RepCluster (2 ^ ℓ)))

private theorem phase1State_zero (ℓ : ℕ) :
    phase1State ℓ 0 = repMatchInit (2 ^ ℓ) := by
  ext c
  simp only [phase1State, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_repMatchInit_iff]
  constructor
  · rintro (⟨t, ht0, rfl⟩ | ⟨a, _, rfl⟩)
    · have ht : t.val = 0 := Nat.eq_zero_of_le_zero ht0
      refine ⟨⟨0, by positivity⟩, ?_⟩
      ext x
      · simp only [groupCluster, repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, ht, repMatchLBGroup_eq_zero_iff]
        exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      · simp [groupCluster, repMatchLBRep, ht]
    · exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a.val = 0
    · left
      refine ⟨⟨0, by omega⟩, le_rfl, ?_⟩
      ext x
      · simp only [groupCluster, repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, repMatchLBGroup_eq_zero_iff]
        exact ⟨fun h ↦ Fin.ext (h.trans ha0.symm), fun h ↦ (congrArg Fin.val h).trans ha0⟩
      · simp [groupCluster, repMatchLBRep, ha0]
    · right
      refine ⟨a, ?_, rfl⟩
      simp only [repMatchLBGroup, ha0, ↓reduceIte]
      omega

private theorem phase1_reach (ℓ m : ℕ) (hm : m ≤ ℓ) :
    Relation.ReflTransGen (RepMatchStep (repMatchLBProfile ℓ))
      (repMatchInit (2 ^ ℓ)) (phase1State ℓ m) := by
  induction m with
  | zero =>
    rw [phase1State_zero]
  | succ m ih =>
    refine Relation.ReflTransGen.trans (ih (by omega)) ?_
    let r : Fin (2 ^ ℓ) := repMatchLBRep ℓ (m + 1) hm
    let c₀ : RepCluster (2 ^ ℓ) := ⟨{r}, r, Finset.mem_singleton_self r⟩
    let T : Finset (Fin (2 ^ ℓ)) := (repMatchLBGroupSet ℓ (m + 1)).erase r
    let R : Finset (RepCluster (2 ^ ℓ)) :=
      (Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ t.val ≤ m)).image
        (fun t : Fin (ℓ + 1) ↦ groupCluster ℓ t.val (by omega)) ∪
      (Finset.univ.filter (fun a : Fin (2 ^ ℓ) ↦ m + 1 < repMatchLBGroup a.val)).image
        (fun a : Fin (2 ^ ℓ) ↦ (⟨{a}, a, Finset.mem_singleton_self a⟩ : RepCluster (2 ^ ℓ)))
    have hr_grp : repMatchLBGroup r.val = m + 1 := by
      have := repMatchLBRep_mem_groupSet hm
      simpa [r, repMatchLBGroupSet] using this
    have hsrc : phase1State ℓ m =
        insert c₀ (R ∪ T.image
          (fun a : Fin (2 ^ ℓ) ↦
            (⟨{a}, a, Finset.mem_singleton_self a⟩ : RepCluster (2 ^ ℓ)))) := by
      ext c
      simp only [phase1State, R, T, c₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, repMatchLBGroupSet]
      constructor
      · rintro (h | ⟨a, ha_gt, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl h))
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha_gt) with hgt | heq
          · exact Or.inr (Or.inl (Or.inr ⟨a, hgt, rfl⟩))
          · by_cases har : a = r
            · left; subst har; rfl
            · exact Or.inr (Or.inr ⟨a, ⟨har, heq.symm⟩, rfl⟩)
      · rintro (rfl | (h | ⟨a, hgt, rfl⟩) | ⟨a, ⟨_, hga⟩, rfl⟩)
        · exact Or.inr ⟨r, by omega, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, by omega, rfl⟩
        · exact Or.inr ⟨a, by omega, rfl⟩
    have hdst : phase1State ℓ (m + 1) =
        insert ⟨c₀.agents ∪ T, c₀.rep, Finset.mem_union_left T c₀.rep_mem⟩ R := by
      have hcluster_eq :
          (⟨c₀.agents ∪ T, c₀.rep, Finset.mem_union_left T c₀.rep_mem⟩ : RepCluster (2 ^ ℓ)) =
          groupCluster ℓ (m + 1) hm := by
        ext x
        · simp only [c₀, T, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
            groupCluster]
          have hr_mem : r ∈ repMatchLBGroupSet ℓ (m + 1) := repMatchLBRep_mem_groupSet hm
          by_cases hxr : x = r
          · subst hxr; simp [hr_mem]
          · simp [hxr]
        · rfl
      rw [hcluster_eq]
      ext c
      simp only [phase1State, R, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨t, ht, rfl⟩ | h)
        · rcases lt_or_eq_of_le ht with hlt | heq
          · exact Or.inr (Or.inl ⟨t, Nat.le_of_lt_succ hlt, rfl⟩)
          · left; simp [groupCluster, heq]
        · exact Or.inr (Or.inr h)
      · rintro (rfl | ⟨t, ht, rfl⟩ | h)
        · exact Or.inl ⟨⟨m + 1, by omega⟩, le_rfl, rfl⟩
        · exact Or.inl ⟨t, by omega, rfl⟩
        · exact Or.inr h
    rw [hsrc, hdst]
    refine absorb_singletons R c₀ T r ?_ ?_ ?_ ?_ ?_
    · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r _)
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨t, ht, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.disjoint_singleton_right]
        intro hmem
        simp only [groupCluster, repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        omega
      · rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Finset.disjoint_singleton]
        intro har
        rw [har, hr_grp] at ha
        omega
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨t, ht, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [groupCluster, repMatchLBGroupSet, T, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and] at ha1 ha2
        omega
      · rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Finset.disjoint_singleton_left]
        intro hmem
        simp only [T, repMatchLBGroupSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        omega
    · simpa [c₀] using repMatchLB_group_top_one (by omega) hm (repMatchLBRep_mem_groupSet hm)
    · intro a ha
      exact repMatchLB_group_top_one (by omega) hm (Finset.mem_of_mem_erase ha)

/-- Phase 2 intermediate state: groups `0..t` are merged into `prefixCluster ℓ t`, while groups
`t+1..ℓ` remain as `groupCluster`. -/
private def phase2State (ℓ t : ℕ) (ht : t ≤ ℓ) : Finset (RepCluster (2 ^ ℓ)) :=
  insert (prefixCluster ℓ t ht)
    ((Finset.univ.filter (fun s : Fin (ℓ + 1) ↦ t < s.val)).image
      (fun s : Fin (ℓ + 1) ↦ groupCluster ℓ s.val (by omega)))

private theorem phase2State_zero (ℓ : ℕ) :
    phase2State ℓ 0 (Nat.zero_le ℓ) = phase1State ℓ ℓ := by
  ext c
  simp only [phase2State, phase1State, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hnone : ∀ a : Fin (2 ^ ℓ), ¬ (ℓ < repMatchLBGroup a.val) :=
    fun a ↦ not_lt.mpr (repMatchLBGroup_le a)
  have hp0 : prefixCluster ℓ 0 (Nat.zero_le ℓ) = groupCluster ℓ 0 (Nat.zero_le ℓ) := by
    ext x
    · simp [prefixCluster, groupCluster, repMatchLBPrefixSet, repMatchLBGroupSet,
        repMatchLBGroup_eq_zero_iff]
    · rfl
  constructor
  · rintro (rfl | ⟨s, _, rfl⟩)
    · exact Or.inl ⟨⟨0, by omega⟩, Nat.zero_le ℓ, hp0.symm⟩
    · exact Or.inl ⟨s, by omega, rfl⟩
  · rintro (⟨s, _, rfl⟩ | ⟨a, ha, _⟩)
    · rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
      · left; simp [hp0, groupCluster, hs0]
      · right; exact ⟨s, hspos, rfl⟩
    · exact absurd ha (hnone a)

private theorem phase2_reach (ℓ t : ℕ) (ht : t ≤ ℓ) :
    Relation.ReflTransGen (RepMatchStep (repMatchLBProfile ℓ))
      (phase1State ℓ ℓ) (phase2State ℓ t ht) := by
  induction t with
  | zero =>
    rw [phase2State_zero]
  | succ t ih =>
    refine Relation.ReflTransGen.trans (ih (by omega)) ?_
    let c₁ : RepCluster (2 ^ ℓ) := groupCluster ℓ (t + 1) ht
    let c₂ : RepCluster (2 ^ ℓ) := prefixCluster ℓ t (by omega)
    let S_tail : Finset (RepCluster (2 ^ ℓ)) :=
      (Finset.univ.filter (fun s : Fin (ℓ + 1) ↦ t + 1 < s.val)).image
        (fun s : Fin (ℓ + 1) ↦ groupCluster ℓ s.val (by omega))
    have hc₁_mem : c₁ ∈ phase2State ℓ t (by omega) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨t + 1, by omega⟩, by simp, rfl⟩)
    have hc₂_mem : c₂ ∈ phase2State ℓ t (by omega) := Finset.mem_insert_self _ _
    have hne : c₁ ≠ c₂ := by
      intro heq
      have hr_mem : c₁.rep ∈ c₂.agents := heq ▸ c₁.rep_mem
      simp only [c₁, c₂, groupCluster, prefixCluster, repMatchLBPrefixSet, Finset.mem_filter,
        Finset.mem_univ, true_and, repMatchLBRep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, add_tsub_cancel_right] at hr_mem
      exact lt_irrefl (2 ^ t) hr_mem
    have hcard : c₂.agents.card ≤ c₁.agents.card := by
      change (repMatchLBPrefixSet ℓ t).card ≤ (repMatchLBGroupSet ℓ (t + 1)).card
      rw [card_repMatchLBPrefixSet (by omega), card_repMatchLBGroupSet_pos (by omega) ht]
      simp
    have hb₁ : repMatchLBRep ℓ (t + 1) ht ∈
        topItems (repMatchLBProfile ℓ) c₁.rep c₁.agents.card := by
      have h1 := repMatchLB_group_top_one (by omega) ht (repMatchLBRep_mem_groupSet ht)
      have hcard_pos : 1 ≤ c₁.agents.card := Finset.card_pos.mpr ⟨c₁.rep, c₁.rep_mem⟩
      exact topItems_mono _ _ hcard_pos h1
    have hb₂ : repMatchLBRep ℓ (t + 1) ht ∈
        topItems (repMatchLBProfile ℓ) c₂.rep c₂.agents.card := by
      have hcf := repMatchLB_common_favorite ht
      rw [sum_card_repMatchLBGroupSet (by omega)] at hcf
      have hc2_card : c₂.agents.card = 2 ^ t := card_repMatchLBPrefixSet (by omega)
      rw [hc2_card]
      exact hcf
    have hmerge_eq : mergeCluster c₁ c₂ = prefixCluster ℓ (t + 1) ht := by
      ext x
      · simp only [mergeCluster_agents, c₁, c₂, groupCluster, prefixCluster,
          repMatchLBGroupSet, repMatchLBPrefixSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, repMatchLBGroup_pos_iff (show 1 ≤ t + 1 by omega),
          add_tsub_cancel_right]
        have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      · simp [c₁, groupCluster, prefixCluster]
    have herase : ((phase2State ℓ t (by omega)).erase c₁).erase c₂ = S_tail := by
      ext x
      simp only [phase2State, S_tail, Finset.mem_erase, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx2, hx1, rfl | ⟨s, hs, rfl⟩⟩
        · exact absurd rfl hx2
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs) with hgt | heq
          · exact ⟨s, hgt, rfl⟩
          · exact absurd (by simp [c₁, groupCluster, heq.symm]) hx1
      · rintro ⟨s, hs, rfl⟩
        refine ⟨?_, ?_, Or.inr ⟨s, by omega, rfl⟩⟩
        · intro heq
          have hr_mem : (groupCluster ℓ s.val (by omega)).rep ∈ c₂.agents :=
            heq ▸ (groupCluster ℓ s.val (by omega)).rep_mem
          simp only [c₂, groupCluster, prefixCluster, repMatchLBPrefixSet, Finset.mem_filter,
            Finset.mem_univ, true_and, repMatchLBRep] at hr_mem
          split_ifs at hr_mem with hs0
          · omega
          · have hpow : 2 ^ t ≤ 2 ^ (s.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hlt : 2 ^ (s.val - 1) < 2 ^ t := hr_mem
            omega
        · intro heq
          have hr_mem : (groupCluster ℓ s.val (by omega)).rep ∈ c₁.agents :=
            heq ▸ (groupCluster ℓ s.val (by omega)).rep_mem
          have hs_mem := repMatchLBRep_mem_groupSet (show s.val ≤ ℓ by omega)
          simp only [c₁, groupCluster, repMatchLBGroupSet, Finset.mem_filter, Finset.mem_univ,
            true_and] at hr_mem hs_mem
          omega
    have hstep : RepMatchStep (repMatchLBProfile ℓ) (phase2State ℓ t (by omega))
        (phase2State ℓ (t + 1) ht) := by
      rw [repMatchStep_iff]
      refine ⟨c₁, hc₁_mem, c₂, hc₂_mem, hne, hcard, ⟨repMatchLBRep ℓ (t + 1) ht, hb₁, hb₂⟩, ?_⟩
      rw [hmerge_eq, herase]
      rfl
    exact Relation.ReflTransGen.single hstep

/-- **Claim 4.7 (`main.tex:437-448`)**:
on the constructed `2 ^ ℓ`-agent instance `repMatchLBProfile ℓ`, every perfect matching `M`
can be produced by a valid worst-case execution of Algorithm 1. -/
theorem repMatchLB_can_return_any_matching (ℓ : ℕ) (M : Equiv.Perm (Fin (2 ^ ℓ))) :
    RepMatchOutput (repMatchLBProfile ℓ) M := by
  have hreach := Relation.ReflTransGen.trans (phase1_reach ℓ ℓ le_rfl) (phase2_reach ℓ ℓ le_rfl)
  have hsingle : phase2State ℓ ℓ le_rfl = {prefixCluster ℓ ℓ le_rfl} := by
    ext c
    simp only [phase2State, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨s, hs, _⟩)
      · rfl
      · omega
    · intro h; exact Or.inl h
  rw [hsingle] at hreach
  rw [repMatchOutput_iff]
  refine ⟨{prefixCluster ℓ ℓ le_rfl}, hreach, isRepMatchTerminal_singleton _ _, ?_⟩
  intro c hc a _
  rw [Finset.mem_singleton] at hc
  subst hc
  have hcard : (prefixCluster ℓ ℓ le_rfl).agents.card = 2 ^ ℓ :=
    card_repMatchLBPrefixSet le_rfl
  rw [hcard, topItems_eq_univ_of_le _ _ le_rfl]
  exact Finset.mem_univ _

/-! ### Theorem 4.4 and Corollary 4.5 (`main.tex:367-374`) -/

/-- Involution swapping the upper half `A_ℓ` (`[2^(ℓ-1), 2^ℓ)`) with the lower half
`[0, 2^(ℓ-1))`. -/
private def halfShiftPerm (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Equiv.Perm (Fin (2 ^ ℓ)) where
  toFun i := ⟨(i.val + 2 ^ (ℓ - 1)) % 2 ^ ℓ, Nat.mod_lt _ (by positivity)⟩
  invFun i := ⟨(i.val + 2 ^ (ℓ - 1)) % 2 ^ ℓ, Nat.mod_lt _ (by positivity)⟩
  left_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    have h2 : 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) = 2 ^ ℓ := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega
    rw [add_assoc, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    have h2 : 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) = 2 ^ ℓ := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega
    rw [add_assoc, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem repMatchLB_halfShift_distortion_ge {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hkn : k ≤ 2 ^ ℓ) :
    ENNReal.ofReal ((min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ)) ≤
      worstCaseTopKDistortion k (halfShiftPerm ℓ hℓ) (repMatchLBProfile ℓ) ∧
    ENNReal.ofReal ((1 / 4 : ℝ) * (k : ℝ) * (2 ^ ℓ : ℝ)) ≤
      worstCaseTopKDistortion k (halfShiftPerm ℓ hℓ) (repMatchLBProfile ℓ) := by
  let σ := repMatchLBProfile ℓ
  let d := repMatchLBMetric ℓ
  let M := halfShiftPerm ℓ hℓ
  have hd : IsConsistent d σ := isConsistent_repMatchLBMetric ℓ
  -- Step 1: Under the identity matching, cost is 1 at agent 0 and 0 elsewhere, so opt_k ≤ 1.
  have hopt_le : optTopKCost k d ≤ 1 := by
    refine (optTopKCost_le k d 1).trans ?_
    rw [topKCost_eq, topKCostOfVec_le_iff]
    intro S _
    have hpt : ∀ a : Fin (2 ^ ℓ), costVec d 1 a = if a.val = 0 then 1 else 0 := by
      intro a
      rw [costVec_apply, Equiv.Perm.coe_one, id_eq]
      dsimp only [d, repMatchLBMetric]
      rw [agentDist_linePseudoMetric]
      simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases ha0 : a.val = 0
      · simp [repMatchLBAgentPos, repMatchLBItemPos, ha0]
      · simp [repMatchLBAgentPos, repMatchLBItemPos, ha0]
    let z0 : Fin (2 ^ ℓ) := ⟨0, by positivity⟩
    calc
      ∑ a ∈ S, costVec d 1 a ≤ ∑ a : Fin (2 ^ ℓ), costVec d 1 a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun a _ _ ↦ costVec_nonneg d 1 a)
      _ = ∑ a : Fin (2 ^ ℓ), (if a = z0 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        rw [hpt a]
        by_cases ha0 : a.val = 0
        · have haz : a = z0 := Fin.ext ha0
          simp only [ha0, ↓reduceIte]
          simp [haz]
        · have haz : a ≠ z0 := fun h ↦ ha0 (congrArg Fin.val h)
          simp only [ha0, ↓reduceIte]
          simp [haz]
      _ = 1 := by simp [Finset.sum_ite_eq']
  -- Step 2: Every agent in A_ℓ incurs cost ≥ 2^(ℓ - 1) under M.
  have hAl_dist : ∀ a ∈ repMatchLBGroupSet ℓ ℓ, (2 ^ (ℓ - 1) : ℝ) ≤ agentDist d a (M a) := by
    intro a ha
    have ha_grp : repMatchLBGroup a.val = ℓ := by simpa [repMatchLBGroupSet] using ha
    have ha_bounds := (repMatchLBGroup_pos_iff hℓ).mp ha_grp
    have ha_ne : a.val ≠ 0 := by
      have hpos : 0 < 2 ^ (ℓ - 1) := by positivity
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos ha_bounds.1)
    have h2 : 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) = 2 ^ ℓ := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega
    have hMa_lt : (M a).val < 2 ^ (ℓ - 1) := by
      change (a.val + 2 ^ (ℓ - 1)) % 2 ^ ℓ < 2 ^ (ℓ - 1)
      have heq : a.val + 2 ^ (ℓ - 1) = (a.val - 2 ^ (ℓ - 1)) + 2 ^ ℓ := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hapos : repMatchLBAgentPos a = ((2 ^ ℓ : ℕ) : ℝ) - 1 := by
      simp [repMatchLBAgentPos, ha_ne, ha_grp]
    have hMb_le : repMatchLBItemPos (M a) ≤ ((2 ^ (ℓ - 1) : ℕ) : ℝ) - 1 := by
      unfold repMatchLBItemPos
      split_ifs with hm0
      · have : (1 : ℝ) ≤ ((2 ^ (ℓ - 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.one_le_pow (ℓ - 1) 2 (by norm_num))
        linarith
      · have hlog_lt : Nat.log 2 (M a).val < ℓ - 1 := Nat.log_lt_of_lt_pow hm0 hMa_lt
        have hg_le : repMatchLBGroup (M a).val ≤ ℓ - 1 := by
          simp only [repMatchLBGroup, hm0, ↓reduceIte]; omega
        have hpow_le : (2 ^ repMatchLBGroup (M a).val : ℕ) ≤ 2 ^ (ℓ - 1) :=
          Nat.pow_le_pow_right (by norm_num) hg_le
        have hpow_le_r : ((2 ^ repMatchLBGroup (M a).val : ℕ) : ℝ) ≤ ((2 ^ (ℓ - 1) : ℕ) : ℝ) := by
          exact_mod_cast hpow_le
        linarith
    rw [show d = repMatchLBMetric ℓ from rfl, repMatchLBMetric, agentDist_linePseudoMetric]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hapos]
    have h2r : ((2 ^ ℓ : ℕ) : ℝ) = 2 * ((2 ^ (ℓ - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2.symm.trans (by ring)
    have hcast : ((2 ^ (ℓ - 1) : ℕ) : ℝ) = (2 ^ (ℓ - 1) : ℝ) := by norm_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- Step 3: Pick a subset S ⊆ A_ℓ of cardinality min(k, 2^(ℓ - 1)).
  have hAl_card : (repMatchLBGroupSet ℓ ℓ).card = 2 ^ (ℓ - 1) :=
    card_repMatchLBGroupSet_pos hℓ le_rfl
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
    (show min k (2 ^ (ℓ - 1)) ≤ (repMatchLBGroupSet ℓ ℓ).card by
      rw [hAl_card]; exact min_le_right _ _)
  have hcost_ge : (min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ) ≤ topKCost k d M := by
    calc
      (min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ)
          = ∑ _a ∈ S, (2 ^ (ℓ - 1) : ℝ) := by simp [hS_card]
      _ ≤ ∑ a ∈ S, agentDist d a (M a) :=
          Finset.sum_le_sum (fun a ha ↦ hAl_dist a (hS_sub ha))
      _ ≤ topKCost k d M :=
          sum_agentDist_le_topKCost d M (hS_card.le.trans (min_le_left _ _))
  have hdist_ge :
      ENNReal.ofReal ((min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ)) ≤
        worstCaseTopKDistortion k M σ := by
    refine le_trans ?_ (le_worstCaseTopKDistortion hd)
    simpa [div_one] using ofReal_div_le_topKDistortion (k := k) (M := M) (d := d)
      zero_lt_one hcost_ge hopt_le
  have hquarter : (1 / 4 : ℝ) * (k : ℝ) * (2 ^ ℓ : ℝ) ≤
      (min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ) := by
    have h2r : (2 ^ ℓ : ℝ) = 2 * (2 ^ (ℓ - 1) : ℝ) := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [h2r]
    rcases le_total k (2 ^ (ℓ - 1)) with hle | hle
    · rw [min_eq_left hle]
      have hnn : 0 ≤ (k : ℝ) * (2 ^ (ℓ - 1) : ℝ) := by positivity
      linarith
    · rw [min_eq_right hle]
      have hk_le : (k : ℝ) ≤ 2 * (2 ^ (ℓ - 1) : ℝ) := by
        have hk' : (k : ℝ) ≤ (2 ^ ℓ : ℝ) := by exact_mod_cast hkn
        linarith
      push_cast
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ℓ - 1)]
  exact ⟨hdist_ge, (ENNReal.ofReal_le_ofReal hquarter).trans hdist_ge⟩

/-- **Theorem 4.4 (`thm:mod-rep-match-lb-topk`, `main.tex:367-369`)**:
for every `ℓ ≥ 1` (`n = 2 ^ ℓ`) and every `1 ≤ k ≤ n`, Algorithm 1 (with worst-case
tie-breaking) can produce a matching `M` on `σ = repMatchLBProfile ℓ` whose worst-case
top-`k` distortion is at least `min(k, n / 2) * (n / 2)` (and in particular at least
`(1 / 4) * k * n`, i.e., `Ω(k n)`). -/
theorem repMatch_topKDistortion_lower_bound {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hkn : k ≤ 2 ^ ℓ) :
    ∃ (σ : Profile (2 ^ ℓ)) (M : Equiv.Perm (Fin (2 ^ ℓ))),
      RepMatchOutput σ M ∧
      ENNReal.ofReal ((min k (2 ^ (ℓ - 1)) : ℕ) * (2 ^ (ℓ - 1) : ℝ)) ≤
        worstCaseTopKDistortion k M σ ∧
      ENNReal.ofReal ((1 / 4 : ℝ) * (k : ℝ) * (2 ^ ℓ : ℝ)) ≤
        worstCaseTopKDistortion k M σ :=
  ⟨repMatchLBProfile ℓ, halfShiftPerm ℓ hℓ, repMatchLB_can_return_any_matching ℓ _,
    repMatchLB_halfShift_distortion_ge hℓ hkn⟩

/-- **Corollary 4.5 (`cor:mod-rep-match-lb-max-sum`, `main.tex:372-374`)**:
for every `ℓ ≥ 1` (`n = 2 ^ ℓ`), Algorithm 1 (with worst-case tie-breaking) can produce a
single matching `M` whose worst-case max-distortion is at least `n / 2` (`Ω(n)`) and whose
worst-case sum-distortion is at least `n ^ 2 / 4` (`Ω(n^2)`). -/
theorem repMatch_max_and_sum_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (σ : Profile (2 ^ ℓ)) (M : Equiv.Perm (Fin (2 ^ ℓ))),
      RepMatchOutput σ M ∧
      ENNReal.ofReal ((2 ^ ℓ : ℝ) / 2) ≤ worstCaseTopKDistortion 1 M σ ∧
      ENNReal.ofReal ((2 ^ ℓ : ℝ) ^ 2 / 4) ≤ worstCaseTopKDistortion (2 ^ ℓ) M σ := by
  have h1le : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
  have h1half : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow (ℓ - 1) 2 (by norm_num)
  have h1 := (repMatchLB_halfShift_distortion_ge hℓ h1le).1
  have hsum := (repMatchLB_halfShift_distortion_ge hℓ le_rfl).2
  have h2r : (2 ^ ℓ : ℝ) / 2 = (2 ^ (ℓ - 1) : ℝ) := by
    have : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hsq : (2 ^ ℓ : ℝ) ^ 2 / 4 = (1 / 4 : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) * (2 ^ ℓ : ℝ) := by
    push_cast; ring
  refine ⟨repMatchLBProfile ℓ, halfShiftPerm ℓ hℓ, repMatchLB_can_return_any_matching ℓ _, ?_, ?_⟩
  · rw [h2r]
    simpa [min_eq_left h1half] using h1
  · rw [hsq]
    exact hsum

end Papers.arxiv_2510_05460
