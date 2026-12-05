module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.ApproximationRatio
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Phase 1 Algorithms, Adaptive Prediction Refinement, and IP/LP Formulations

Formalization of Section 5 (`approximation.tex`, `approximationappend.tex`) and Section 6.1
(`Extension.tex`, `extensionappend.tex`) of Wang, Ye, and Zhou (`arXiv:2508.06133v5`):
Exact DP (`alg:exact_dp`), its full `Phase 1` schedule (`Instance.exactDPSchedule`) achieving the
factor-$40$ approximation guarantee (`Instance.exactDPSchedule_thm_cr`), the static-vs-dynamic
gap (`exactDP_vs_dynamic_gap`, illustrating the conservative inner-approximation tradeoff
explicitly described in Section 5, `approximation.tex:9-36`), Local Swap Search (`alg:local_swap`)
with rank-sum swap bound (`localSwap_rankSum_bound`), Quantile Greedy Selection
(`alg:quantile_greedy`), `Sorted-F + A_min` (`approximation.tex:113-132`,
`\label{subsec:prediction}`), conservative $\mathcal{A}_{\max}$ (`PredictionBounds.upperInstance`),
Lemma 5 on sufficient completion horizons (`extensionappend.tex:5-7`), `Optimal-IP`, `Relaxed-LP`,
consistency memory-time area lower bound (`schedule_tel_ge_area_bound`), `Sorted-LP`, and `LP-Swap`.

## Main declarations

- `dpTableOn`, `exactDPTableOn_spec`, `dpTable`, `dpTable_spec`, `dpCandidatesOn`, `dpCandidates`,
  `Instance.exactDPBatchOn`, `Instance.exactDPBatchOn_spec`,
  `Instance.exactDPBatchOn_isOptimalStatic`, `Instance.exactDPBatch`, `Instance.exactDPBatch_spec`,
  `Instance.exactDPBatch_isOptimalStatic`, `Instance.exactDPPhase1`, `Instance.exactDPOrder`,
  `Instance.exactDPSchedule`, `Instance.exactDPPhase1_isPhase1Decomp`,
  `Instance.exactDPSchedule_isFeasible`, `Instance.exactDPSchedule_thm_cr`,
  `exactDP_vs_dynamic_gap`.
- `Instance.localSwapInit`, `IsImprovingSwap`, `isImprovingSwap_iff_o_lt`, `isImprovingSwap_iff`,
  `Instance.localSwapSearchOn`, `Instance.localSwapSearch`, `Instance.localSwapSearch_spec`,
  `localSwap_rankSum_bound`, `localSwap_numSwaps_le`, `Instance.quantileGreedySelect`,
  `Instance.quantileGreedySelect_isPeakSumFeasible`, `Instance.quantileGreedySelect_nonempty`.
- `PredictionBounds`, `PredictionBounds.gamma`, `PredictionBounds.lowerInstance`,
  `PredictionBounds.upperInstance`, `PredictionBounds.upperInstance_isValid`,
  `PredictionBounds.upperInstance_schedule_isFeasible`, `runningEstUpdate`, `projectedMemAt`,
  `projectedPeakMem`, `orderedEvictStep`, `orderedEvictStep_terminates_feasible`,
  `orderedEvictStep_exact_when_l_eq_o`.
- `Instance.allowedStarts`, `Instance.mem_allowedStarts_iff`, `mem_constraint_index_iff`,
  `LPSolution`, `IPSolution`, `ipSolution_iff_schedule`, `optSchedule_completionTime_le_sum_o`,
  `exists_optSchedule_completionTime_le_sum_o`, `Instance.optimalIPOpt`,
  `Instance.optimalIP_eq_optTel`, `Instance.relaxedLPOpt`, `Instance.relaxedLP_le_optimalIP`,
  `Instance.relaxedLP_le_tel`, `Instance.relaxedLP_le_optTel`, `schedule_tel_ge_area_bound`,
  `Instance.sortedLPSchedule`, `Instance.sortedLPSchedule_isFeasible`, `Instance.lpSwapSchedule`,
  `Instance.lpSwapSchedule_isFeasible`, `algorithms_and_lp_nonvacuity_witness`.

## Source correspondence

- `approximation.tex` (`\label{sec:approximation}`, Table 1,
  `\label{subsec:prediction}`) and `approximationappend.tex` (`\label{alg:exact_dp}`,
  `\label{alg:local_swap}`, `\label{alg:quantile_greedy}`, lines 4–115).
- `Extension.tex` (lines 5–38) and `extensionappend.tex` (Lemma 5,
  lines 5–33; Algorithms `algorithm_sortLP` and `algorithm_LPswap`, lines 35–64; consistency area
  bound, lines 162–175).
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Key-Sorted Ordering, Sum Comparison, and Peak-Sum Greedy Packing Helpers -/

/-- Total order on `Fin n` induced by a key function `f : Fin n → α` with index tie-breaking. -/
def keyLe {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) (a b : Fin n) : Prop :=
  f a < f b ∨ (f a = f b ∧ a ≤ b)

/-- Decidability of `keyLe`. -/
instance instDecidableRelKeyLe {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    DecidableRel (keyLe f) :=
  fun a b ↦ inferInstanceAs (Decidable (f a < f b ∨ (f a = f b ∧ a ≤ b)))

/-- Totality of `keyLe`. -/
instance instStdTotalKeyLe {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Std.Total (keyLe f) where
  total a b := (lt_trichotomy (f a) (f b)).elim (Or.inl ∘ Or.inl) fun h ↦ h.elim
    (fun heq ↦ (le_total a b).elim (fun hle ↦ Or.inl (Or.inr ⟨heq, hle⟩))
      fun hle ↦ Or.inr (Or.inr ⟨heq.symm, hle⟩)) (Or.inr ∘ Or.inl)

/-- Transitivity of `keyLe`. -/
instance instIsTransKeyLe {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    IsTrans (Fin n) (keyLe f) where
  trans _ _ _ := by
    rintro (h1 | ⟨h1, a1⟩) (h2 | ⟨h2, a2⟩) <;> [exact Or.inl (h1.trans h2);
      exact Or.inl (h2 ▸ h1); exact Or.inl (h1.symm ▸ h2); exact Or.inr ⟨h1.trans h2, a1.trans a2⟩]

/-- Antisymmetry of `keyLe`. -/
instance instStdAntisymmKeyLe {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Std.Antisymm (keyLe f) where
  antisymm _ _ := by
    rintro (h1 | ⟨h1, a1⟩) (h2 | ⟨h2, a2⟩) <;> [exact absurd (h1.trans h2) (lt_irrefl _);
      exact absurd h2 (ne_of_gt h1); exact absurd h1 (ne_of_gt h2); exact le_antisymm a1 a2]

/-- Sort a `Finset (Fin n)` by nondecreasing key `f` (breaking ties by index). -/
def sortByKey {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) (X : Finset (Fin n)) :
    List (Fin n) := X.sort (keyLe f)

/-- `sortByKey` contains the exact elements of `X`. -/
@[simp] lemma mem_sortByKey {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α)
    (X : Finset (Fin n)) (i : Fin n) : i ∈ sortByKey f X ↔ i ∈ X := Finset.mem_sort (keyLe f)

/-- `sortByKey` has no duplicate elements. -/
lemma sortByKey_nodup {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α)
    (X : Finset (Fin n)) : (sortByKey f X).Nodup := Finset.sort_nodup X (keyLe f)

/-- `sortByKey` is ordered in nondecreasing order of the key `f`. -/
lemma sortByKey_pairwise {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α)
    (X : Finset (Fin n)) : (sortByKey f X).Pairwise (fun a b ↦ f a ≤ f b) :=
  (Finset.pairwise_sort X (keyLe f)).imp fun hab ↦ hab.elim LT.lt.le fun h ↦ h.1.le

private lemma sum_le_sum_of_card_eq_of_le {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℕ) (m : ℕ) (hcard : A.card = B.card)
    (hA : ∀ a ∈ A \ B, f a ≤ m) (hB : ∀ b ∈ B \ A, m ≤ f b) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, f b := by
  have h1 : ∑ a ∈ A \ B, f a ≤ (B \ A).card * m := (Finset.sum_le_sum hA).trans
    (by simp [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard])
  have h2 : (B \ A).card * m ≤ ∑ b ∈ B \ A, f b :=
    (by simp [Finset.sum_const, smul_eq_mul] : (B \ A).card * m ≤ ∑ _ ∈ B \ A, m).trans
      (Finset.sum_le_sum hB)
  have hsA := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)) (f := f)
  have hsB := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := A)) (f := f)
  rw [Finset.sdiff_inter_self_left] at hsA hsB; rw [Finset.inter_comm] at hsB; omega

private def batchSeqAux {n : ℕ} (step : Finset (Fin n) → Finset (Fin n))
    (R : Finset (Fin n)) : List (Finset (Fin n)) :=
  if _h : (step R).Nonempty ∧ step R ⊆ R then step R :: batchSeqAux step (R \ step R) else []
termination_by R.card
decreasing_by
  have := Finset.card_sdiff_add_card_eq_card _h.2; have := _h.1.card_pos; omega

private lemma batchSeqAux_spec {n : ℕ} (step : Finset (Fin n) → Finset (Fin n))
    (hstep : ∀ {R : Finset (Fin n)}, R.Nonempty → (step R).Nonempty ∧ step R ⊆ R)
    (R : Finset (Fin n)) :
    (batchSeqAux step R).foldr (· ∪ ·) ∅ = R ∧ (batchSeqAux step R).Pairwise Disjoint ∧
    ∀ k (hk : k < (batchSeqAux step R).length),
      (batchSuffixUnion (batchSeqAux step R) k).Nonempty ∧
      (batchSeqAux step R)[k]'hk = step (batchSuffixUnion (batchSeqAux step R) k) := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨hne, hsub⟩ := hstep hR
      obtain ⟨hrecU, hrecD, hrecK⟩ := ih _ (by
        have := Finset.card_sdiff_add_card_eq_card hsub; have :=
          hne.card_pos; omega) (R \ step R) rfl
      rw [batchSeqAux, dite_eq_left_of_eq_true (eq_true ⟨hne, hsub⟩)]
      have hfold : (step R :: batchSeqAux step (R \ step R)).foldr (· ∪ ·) ∅ = R := by
        rw [List.foldr_cons, hrecU]; exact Finset.union_sdiff_of_subset hsub
      refine ⟨hfold, List.pairwise_cons.mpr ⟨fun Y hY ↦ Finset.disjoint_left.mpr fun x hxX hxY ↦ ?_,
        hrecD⟩, fun k hk ↦ ?_⟩
      · have hm := (mem_batchSuffixUnion_iff _ 0 x).mpr ⟨Y, by simpa using hY, hxY⟩
        rw [batchSuffixUnion_def, List.drop_zero, hrecU] at hm; exact (Finset.mem_sdiff.mp hm).2 hxX
      · cases k with
        | zero => rw [show batchSuffixUnion (step R :: batchSeqAux step (R \ step R)) 0 = R by
            simpa [batchSuffixUnion_def] using hfold]; exact ⟨hR, rfl⟩
        | succ k' =>
          simp only [batchSuffixUnion_def, List.drop_succ_cons, List.getElem_cons_succ] at hk ⊢
          simpa [batchSuffixUnion_def] using hrecK k' (Nat.lt_of_succ_lt_succ hk)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, batchSeqAux,
        dite_eq_right_of_eq_false (eq_false fun ⟨⟨x, hx⟩, hs⟩ ↦ Finset.notMem_empty x (hs hx))]
      exact ⟨rfl, List.Pairwise.nil, fun k hk ↦ by simp at hk⟩

/-- Greedy peak-sum packing: scan `L`, inserting `r ∉ X` if peak-sum stays `≤ I.M`. -/
def greedyPeakSumPackAux (I : Instance) (X : Finset (Fin I.n)) :
    List (Fin I.n) → Finset (Fin I.n)
  | [] => X
  | r :: rest =>
      if r ∉ X ∧ ∑ j ∈ X, ((I.req j).s + (I.req j).o) + ((I.req r).s + (I.req r).o) ≤ I.M then
        greedyPeakSumPackAux I (insert r X) rest
      else greedyPeakSumPackAux I X rest

private lemma subset_greedyPeakSumPackAux (I : Instance) (X : Finset (Fin I.n))
    (L : List (Fin I.n)) : X ⊆ greedyPeakSumPackAux I X L := by
  induction L generalizing X with | nil => exact Finset.Subset.rfl | cons r _ ih =>
    simp only [greedyPeakSumPackAux]; split_ifs
    exacts [(Finset.subset_insert r X).trans (ih (insert r X)), ih X]

private lemma greedyPeakSumPackAux_subset (I : Instance) {R X : Finset (Fin I.n)}
    (hXR : X ⊆ R) {L : List (Fin I.n)} (hLR : ∀ r ∈ L, r ∈ R) :
    greedyPeakSumPackAux I X L ⊆ R := by
  induction L generalizing X with | nil => exact hXR | cons r _ ih =>
    simp only [greedyPeakSumPackAux]; split_ifs
    exacts [ih (Finset.insert_subset (hLR r List.mem_cons_self) hXR) fun x hx ↦
      hLR x (List.mem_cons_of_mem _ hx), ih hXR fun x hx ↦ hLR x (List.mem_cons_of_mem _ hx)]

private lemma greedyPeakSumPackAux_isPeakSumFeasible (I : Instance) {X : Finset (Fin I.n)}
    (hX : I.IsPeakSumFeasible X) (L : List (Fin I.n)) :
    I.IsPeakSumFeasible (greedyPeakSumPackAux I X L) := by
  induction L generalizing X with | nil => exact hX | cons _ _ ih =>
    simp only [greedyPeakSumPackAux]; split_ifs with hcond
    · apply ih; rw [Instance.isPeakSumFeasible_iff, Finset.sum_insert hcond.1]; linarith [hcond.2]
    · exact ih hX

private lemma greedyPeakSumPackAux_empty_nonempty {I : Instance} (hI : I.IsValid)
    {L : List (Fin I.n)} (hL : L ≠ []) : (greedyPeakSumPackAux I ∅ L).Nonempty := by
  cases L with | nil => exact absurd rfl hL | cons r rest =>
    simp only [greedyPeakSumPackAux, Finset.notMem_empty, not_false_eq_true, Finset.sum_empty,
      zero_add, true_and, hI.peak_le r, ↓reduceIte]
    exact ⟨r, subset_greedyPeakSumPackAux I {r} rest (Finset.mem_singleton_self r)⟩

/-! ### Section 5.1: Exact Dynamic Programming for Peak-Sum Phase 1 Subproblem -/

/-- Prefix subset of the first `i` requests `{r : Fin I.n | r.1 < i}`. -/
def prefixSet (I : Instance) (i : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun r : Fin I.n ↦ r.1 < i

/-- Option-min transition matching Algorithm `alg:exact_dp`: prefer the strictly smaller value. -/
def dpOptMin {n : ℕ} (a b : Option (ℕ × Finset (Fin n))) : Option (ℕ × Finset (Fin n)) :=
  match a, b with
  | none, b => b | a, none => a
  | some (v₁, X₁), some (v₂, X₂) => if v₂ < v₁ then some (v₂, X₂) else some (v₁, X₁)

/-- Exact DP table `dpTableOn I R i k m`: after processing the first `i` requests, stores minimal
`(sumOutput X, X)` over subsets `X ⊆ prefixSet I i ∩ R` with `|X| = k` and static peak-sum
`m ≤ I.M`, or `none` if infeasible. -/
def dpTableOn (I : Instance) (R : Finset (Fin I.n)) :
    ℕ → ℕ → ℕ → Option (ℕ × Finset (Fin I.n))
  | 0, 0, 0 => some (0, ∅)
  | 0, _, _ => none
  | i + 1, k, m =>
      if hi : i < I.n then
        let r : Fin I.n := ⟨i, hi⟩
        let mr := (I.req r).s + (I.req r).o
        let withR := if r ∈ R ∧ m ≤ I.M ∧ 1 ≤ k ∧ mr ≤ m then
            (dpTableOn I R i (k - 1) (m - mr)).map fun p ↦ (p.1 + (I.req r).o, insert r p.2)
          else none
        dpOptMin (dpTableOn I R i k m) withR
      else dpTableOn I R i k m

/-- Exact DP table `dpTable I i k m` over all requests `Finset.univ`. -/
def dpTable (I : Instance) : ℕ → ℕ → ℕ → Option (ℕ × Finset (Fin I.n)) := dpTableOn I Finset.univ

private lemma dpOptMin_cases {n : ℕ} {a b : Option (ℕ × Finset (Fin n))} {p : ℕ × Finset (Fin n)}
    (h : dpOptMin a b = some p) : a = some p ∨ b = some p := by
  cases a with | none => exact Or.inr h | some _ => cases b with
    | none => exact Or.inl h | some _ => simp only [dpOptMin] at h; split_ifs at h <;> simp [h]

private lemma dpOptMin_le_left {n : ℕ} {v₁ : ℕ} {X₁ : Finset (Fin n)}
    (b : Option (ℕ × Finset (Fin n))) :
    ∃ v X, dpOptMin (some (v₁, X₁)) b = some (v, X) ∧ v ≤ v₁ := by
  cases b with | none => exact ⟨v₁, X₁, rfl, le_rfl⟩ | some p₂ =>
    simp only [dpOptMin]; split_ifs with h; exacts [⟨p₂.1, p₂.2, rfl, h.le⟩, ⟨v₁, X₁, rfl, le_rfl⟩]

private lemma dpOptMin_le_right {n : ℕ} (a : Option (ℕ × Finset (Fin n)))
    {v₂ : ℕ} {X₂ : Finset (Fin n)} : ∃ v X, dpOptMin a (some (v₂, X₂)) = some (v, X) ∧ v ≤ v₂ := by
  cases a with | none => exact ⟨v₂, X₂, rfl, le_rfl⟩ | some p₁ =>
    simp only [dpOptMin]; split_ifs with h
    exacts [⟨v₂, X₂, rfl, le_rfl⟩, ⟨p₁.1, p₁.2, rfl, not_lt.mp h⟩]

/-- Exact soundness and optimality invariant of `dpTableOn` (Algorithm `alg:exact_dp`). -/
theorem exactDPTableOn_spec (I : Instance) (R : Finset (Fin I.n)) (i : ℕ) (hi : i ≤ I.n) :
    (∀ k m v X, dpTableOn I R i k m = some (v, X) →
      X ⊆ prefixSet I i ∩ R ∧ X.card = k ∧
      ∑ r ∈ X, ((I.req r).s + (I.req r).o) = m ∧ I.sumOutput X = v ∧ m ≤ I.M) ∧
    (∀ k m, m ≤ I.M → ∀ X : Finset (Fin I.n),
      X ⊆ prefixSet I i ∩ R → X.card = k → ∑ r ∈ X, ((I.req r).s + (I.req r).o) = m →
      ∃ v Xstar, dpTableOn I R i k m = some (v, Xstar) ∧ v ≤ I.sumOutput X) := by
  induction i with
  | zero =>
    have h0 : prefixSet I 0 ∩ R = ∅ := by ext r; simp [prefixSet]
    refine ⟨fun k m v X h ↦ ?_, fun k m _ X hsub hk hm ↦ ?_⟩
    · cases k <;> cases m <;> simp only [dpTableOn] at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩
        exact ⟨Finset.empty_subset _, rfl, rfl, by simp [Instance.sumOutput_def], Nat.zero_le _⟩
      all_goals contradiction
    · rw [h0, Finset.subset_empty] at hsub; subst hsub
      simp only [Finset.card_empty, Finset.sum_empty] at hk hm; subst hk; subst hm
      exact ⟨0, ∅, rfl, Nat.zero_le _⟩
  | succ i ih =>
    have hlt : i < I.n := Nat.lt_of_succ_le hi; obtain ⟨hsound, hopt⟩ := ih hlt.le
    have hsubp : prefixSet I i ∩ R ⊆ prefixSet I (i + 1) ∩ R := fun x hx ↦ Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp
        (Finset.mem_inter.mp hx).1).2⟩, (Finset.mem_inter.mp hx).2⟩
    refine ⟨fun k m v X h ↦ ?_, fun k m hmM X hsub hk hm ↦ ?_⟩
    · simp only [dpTableOn, hlt, ↓reduceDIte] at h; rcases dpOptMin_cases h with hwo | hw
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsound k m v X hwo; exact ⟨h1.trans hsubp, h2, h3, h4, h5⟩
      · split_ifs at hw with hcond
        obtain ⟨⟨v', X'⟩, hdp', rfl, rfl⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨hsub', hcard', hsum', hout', _⟩ := hsound (k - 1) _ v' X' hdp'
        have hrX' : (⟨i, hlt⟩ : Fin I.n) ∉ X' := fun hm ↦ by
          have : i < i := (Finset.mem_filter.mp (Finset.mem_inter.mp (hsub' hm)).1).2; omega
        refine ⟨Finset.insert_subset (Finset.mem_inter.mpr ⟨by simp [prefixSet], hcond.1⟩)
            (hsub'.trans hsubp), by rw [Finset.card_insert_of_notMem hrX', hcard']; omega,
          by rw [Finset.sum_insert hrX', hsum']; omega, by
            rw [Instance.sumOutput_def, Finset.sum_insert hrX', ← Instance.sumOutput_def, hout']
            omega, hcond.2.1⟩
    · simp only [dpTableOn, hlt, ↓reduceDIte]; let r : Fin I.n := ⟨i, hlt⟩
      have hdrop : ∀ Y ⊆ prefixSet I (i + 1) ∩ R, r ∉ Y → Y ⊆ prefixSet I i ∩ R :=
        fun Y hYR hrY x hx ↦ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (hYR hx)).1).2
          have : x.1 ≠ i := fun he ↦ hrY ((show r = x from Fin.ext he.symm) ▸ hx); omega⟩,
          (Finset.mem_inter.mp (hYR hx)).2⟩
      by_cases hrX : r ∈ X
      · have hs := Finset.add_sum_erase X (fun j ↦ (I.req j).s + (I.req j).o) hrX
        obtain ⟨v', X'star, hdp', hv'⟩ := hopt (k - 1) (m - ((I.req r).s + (I.req r).o))
          (by omega) (X.erase r) (hdrop _ ((Finset.erase_subset r X).trans hsub)
            (Finset.notMem_erase r X)) (by rw [Finset.card_erase_of_mem hrX, hk]) (by omega)
        have hc : r ∈ R ∧ m ≤ I.M ∧ 1 ≤ k ∧ (I.req r).s + (I.req r).o ≤ m :=
          ⟨(Finset.mem_inter.mp (hsub hrX)).2, hmM, hk ▸ Finset.card_pos.mpr ⟨r, hrX⟩, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hdp', Option.map_some]
        obtain ⟨v, Xstar, hres, hvle⟩ := dpOptMin_le_right (dpTableOn I R i k m)
          (v₂ := v' + (I.req r).o) (X₂ := insert r X'star)
        have ho := Finset.add_sum_erase X (fun j ↦ (I.req j).o) hrX
        rw [← Instance.sumOutput_def, ← Instance.sumOutput_def] at ho
        exact ⟨v, Xstar, hres, by omega⟩
      · obtain ⟨v₁, X₁, hdp₁, hv₁⟩ := hopt k m hmM X (hdrop X hsub hrX) hk hm; rw [hdp₁]
        obtain ⟨v, Xstar, hres, hvle⟩ := dpOptMin_le_left (v₁ := v₁) (X₁ := X₁) _
        exact ⟨v, Xstar, hres, hvle.trans hv₁⟩

/-- Exact soundness and optimality invariant of `dpTable` (Algorithm `alg:exact_dp`). -/
theorem dpTable_spec (I : Instance) (i : ℕ) (hi : i ≤ I.n) :
    (∀ k m v X, dpTable I i k m = some (v, X) → X ⊆ prefixSet I i ∧ X.card = k ∧
      ∑ r ∈ X, ((I.req r).s + (I.req r).o) = m ∧ I.sumOutput X = v ∧ m ≤ I.M) ∧
    (∀ k m, m ≤ I.M → ∀ X : Finset (Fin I.n),
      X ⊆ prefixSet I i → X.card = k → ∑ r ∈ X, ((I.req r).s + (I.req r).o) = m →
      ∃ v Xstar, dpTable I i k m = some (v, Xstar) ∧ v ≤ I.sumOutput X) := by
  simpa only [dpTable, Finset.inter_univ] using exactDPTableOn_spec I Finset.univ i hi

/-- All candidate batches in `dpTableOn I R I.n k m` (`1 ≤ k ≤ R.card`, `m ≤ I.M`). -/
def dpCandidatesOn (I : Instance) (R : Finset (Fin I.n)) : List (Finset (Fin I.n)) :=
  (List.range' 1 R.card).flatMap fun k ↦
    (List.range (I.M + 1)).filterMap fun m ↦ (dpTableOn I R I.n k m).map Prod.snd

/-- All candidate batches in `dpTable I I.n k m` (`1 ≤ k ≤ I.n`, `m ≤ I.M`). -/
def dpCandidates (I : Instance) : List (Finset (Fin I.n)) := dpCandidatesOn I Finset.univ

/-- Best batch selector from a nonempty candidate list under `batchBetter`. -/
def dpBestBatch (I : Instance) : Finset (Fin I.n) → List (Finset (Fin I.n)) → Finset (Fin I.n)
  | cur, [] => cur
  | cur, Y :: rest => if batchBetter I Y cur then dpBestBatch I Y rest else dpBestBatch I cur rest

/-- Restricted exact DP batch selector on residual set `R` (Algorithm `alg:exact_dp`). -/
def Instance.exactDPBatchOn (I : Instance) (R : Finset (Fin I.n)) : Finset (Fin I.n) :=
  match dpCandidatesOn I R with | [] => ∅ | X :: rest => dpBestBatch I X rest

/-- Exact DP batch selector (Algorithm `alg:exact_dp`) over `Finset.univ`. -/
def Instance.exactDPBatch (I : Instance) : Finset (Fin I.n) := I.exactDPBatchOn Finset.univ

private lemma dpBestBatch_spec {I : Instance} (cur : Finset (Fin I.n))
    (L : List (Finset (Fin I.n))) (hne : ∀ Z ∈ cur :: L, Z.Nonempty) :
    dpBestBatch I cur L ∈ cur :: L ∧
    ∀ Z ∈ cur :: L, I.fMetric (dpBestBatch I cur L) < I.fMetric Z ∨
      (I.fMetric (dpBestBatch I cur L) = I.fMetric Z ∧ Z.card ≤ (dpBestBatch I cur L).card) := by
  let lex : Finset (Fin I.n) → Finset (Fin I.n) → Prop := fun A B ↦
    I.fMetric A < I.fMetric B ∨ (I.fMetric A = I.fMetric B ∧ B.card ≤ A.card)
  have htrans : ∀ {A B C}, lex A B → lex B C → lex A C := by
    rintro A B C (h1 | ⟨h1, c1⟩) (h2 | ⟨h2, c2⟩)
    exacts [Or.inl (h1.trans h2), Or.inl (h2 ▸ h1), Or.inl (h1.symm ▸ h2),
      Or.inr ⟨h1.trans h2, c2.trans c1⟩]
  have hdec : ∀ {A B : Finset (Fin I.n)}, A.Nonempty → B.Nonempty →
      (batchBetter I A B = true → lex A B) ∧ (batchBetter I A B = false → lex B A) := fun hA hB ↦ by
    simp only [batchBetter_def, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and, not_lt,
      ← I.fMetric_lt_iff hA hB, ← I.fMetric_eq_iff hA hB]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨e, c⟩ ↦ Or.inr ⟨e, c.le⟩,
      fun ⟨hle, hge⟩ ↦ (lt_or_eq_of_le hle).elim Or.inl fun e ↦ Or.inr ⟨e, hge e.symm⟩⟩
  induction L generalizing cur with
  | nil => exact ⟨List.mem_cons_self, fun Z hZ ↦ (List.mem_singleton.mp hZ) ▸ Or.inr ⟨rfl, le_rfl⟩⟩
  | cons Y rest ih =>
    have hcur := hne cur List.mem_cons_self; have hY := hne Y (by simp)
    simp only [dpBestBatch]; split_ifs with hb
    · obtain ⟨hm, hopt⟩ := ih Y fun Z hZ ↦ hne Z (List.mem_cons_of_mem _ hZ)
      exact ⟨List.mem_cons_of_mem _ hm, fun Z hZ ↦ (List.mem_cons.mp hZ).elim
        (fun heq ↦ heq ▸ htrans (hopt Y List.mem_cons_self) ((hdec hY hcur).1 hb)) (hopt Z)⟩
    · obtain ⟨hm, hopt⟩ := ih cur fun Z hZ ↦ (List.mem_cons.mp hZ).elim (· ▸ hcur)
        fun h ↦ hne Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have hbf : batchBetter I Y cur = false := Bool.eq_false_iff.mpr (by simpa using hb)
      refine ⟨(List.mem_cons.mp hm).elim (fun h ↦ h.symm ▸ List.mem_cons_self)
          fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun Z hZ ↦ ?_⟩
      rcases List.mem_cons.mp hZ with rfl | hZ'; · exact hopt _ List.mem_cons_self
      rcases List.mem_cons.mp hZ' with rfl | hZ''
      exacts [htrans (hopt _ List.mem_cons_self) ((hdec hY hcur).2 hbf),
        hopt _ (List.mem_cons_of_mem _ hZ'')]

/-- Exactness of `Instance.exactDPBatchOn` over all nonempty static peak-sum-feasible subsets of
`R` (minimizing `(F(X), -|X|)` lexicographically). -/
theorem Instance.exactDPBatchOn_spec {I : Instance} (hI : I.IsValid) {R : Finset (Fin I.n)}
    (hR : R.Nonempty) :
    (I.exactDPBatchOn R).Nonempty ∧ I.exactDPBatchOn R ⊆ R ∧
    I.IsPeakSumFeasible (I.exactDPBatchOn R) ∧ I.IsBatchFeasible (I.exactDPBatchOn R) ∧
    ∀ Y : Finset (Fin I.n), Y ⊆ R → Y.Nonempty → I.IsPeakSumFeasible Y →
      I.fMetric (I.exactDPBatchOn R) ≤ I.fMetric Y ∧
      (I.fMetric (I.exactDPBatchOn R) < I.fMetric Y ∨
        (I.fMetric (I.exactDPBatchOn R) = I.fMetric Y ∧ Y.card ≤ (I.exactDPBatchOn R).card)) := by
  obtain ⟨hsound, hopt⟩ := exactDPTableOn_spec I R I.n le_rfl
  have hprefN : prefixSet I I.n ∩ R = R := by ext r; simp [prefixSet]
  have hcand_props :
      ∀ Z ∈ dpCandidatesOn I R, Z.Nonempty ∧ Z ⊆ R ∧ I.IsPeakSumFeasible Z := fun Z hZ ↦ by
    rw [dpCandidatesOn, List.mem_flatMap] at hZ; obtain ⟨k, hk, hZ'⟩ := hZ
    rw [List.mem_filterMap] at hZ'; obtain ⟨m, _, hmap⟩ := hZ'
    obtain ⟨⟨v, Z'⟩, hdp, rfl⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨hsub, hcard, hsum, _, hmM⟩ := hsound k m v Z' hdp
    have hkpos : 0 < k := by rcases List.mem_range'.mp hk with ⟨i, _, rfl⟩; omega
    exact ⟨Finset.card_pos.mp (hcard ▸ hkpos),
      hsub.trans Finset.inter_subset_right, (Instance.isPeakSumFeasible_iff).mpr (hsum ▸ hmM)⟩
  have hmem_of_dp : ∀ k m v Z, 1 ≤ k → k ≤ R.card → m ≤ I.M →
      dpTableOn I R I.n k m = some (v, Z) → Z ∈ dpCandidatesOn I R := fun k m v Z h1 hR' hM h ↦
    List.mem_flatMap.mpr ⟨k, List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩,
      List.mem_filterMap.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hM), by simp [h]⟩⟩
  have hcand_ne : dpCandidatesOn I R ≠ [] := fun heq ↦ by
    obtain ⟨i₀, hi₀⟩ := hR
    obtain ⟨v₀, Z₀, hdp₀, _⟩ := hopt 1 ((I.req i₀).s + (I.req i₀).o) (hI.peak_le i₀) {i₀}
      (hprefN.symm ▸ Finset.singleton_subset_iff.mpr hi₀) (Finset.card_singleton i₀) (by simp)
    exact List.not_mem_nil (heq ▸ hmem_of_dp 1 _ v₀ Z₀ le_rfl (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
      (hI.peak_le i₀) hdp₀)
  rw [Instance.exactDPBatchOn]; cases hc : dpCandidatesOn I R with
  | nil => exact absurd hc hcand_ne
  | cons X₀ rest =>
    obtain ⟨hmem, hbest⟩ := dpBestBatch_spec X₀ rest fun W hW ↦ (hcand_props W (hc ▸ hW)).1
    obtain ⟨hne, hsub, hpeak⟩ := hcand_props _ (hc ▸ hmem)
    refine ⟨hne, hsub, hpeak, hpeak.isBatchFeasible, fun Y hYR hYne hYpeak ↦ ?_⟩
    obtain ⟨v, Z, hdpZ, hvle⟩ := hopt Y.card _ ((Instance.isPeakSumFeasible_iff).mp hYpeak) Y
      (hprefN.symm ▸ hYR) rfl rfl
    obtain ⟨_, hZcard, _, hZout, _⟩ := hsound Y.card _ v Z hdpZ
    have hFZY : I.fMetric Z ≤ I.fMetric Y := by
      rw [I.fMetric_le_iff (Finset.card_pos.mp (hZcard ▸ hYne.card_pos)) hYne, hZcard, hZout]
      exact Nat.mul_le_mul_right _ hvle
    have hbestZ := hbest Z (hc ▸ hmem_of_dp Y.card _ v Z hYne.card_pos (Finset.card_le_card hYR)
      ((Instance.isPeakSumFeasible_iff).mp hYpeak) hdpZ)
    have hfin : I.fMetric (dpBestBatch I X₀ rest) < I.fMetric Y ∨
        (I.fMetric (dpBestBatch I X₀ rest) = I.fMetric Y ∧
          Y.card ≤ (dpBestBatch I X₀ rest).card) := by
      rcases hbestZ with h | ⟨e, c⟩
      · exact Or.inl (lt_of_lt_of_le h hFZY)
      · rcases lt_or_eq_of_le hFZY with h | h
        · exact Or.inl (e ▸ h)
        · exact Or.inr ⟨e.trans h, hZcard ▸ c⟩
    exact ⟨hfin.elim LT.lt.le fun h ↦ h.1.le, hfin⟩

/-- `I.exactDPBatchOn R` is static Phase 1 optimal over any nonempty residual set `R`. -/
theorem Instance.exactDPBatchOn_isOptimalStatic {I : Instance} (hI : I.IsValid)
    {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    I.IsOptimalStaticBatch R (I.exactDPBatchOn R) := by
  rw [Instance.isOptimalStaticBatch_def, Instance.isOptimalBatchFor_def]
  obtain ⟨hne, hsub, hpeak, _, hopt⟩ := I.exactDPBatchOn_spec hI hR
  exact ⟨hne, hsub, hpeak, fun Y hYR hYne hYpeak ↦ (hopt Y hYR hYne hYpeak).2⟩

/-- Exactness of `Instance.exactDPBatch` over all nonempty static peak-sum-feasible subsets
(minimizing `(F(X), -|X|)` lexicographically, and hence minimizing `F(X)`). -/
theorem Instance.exactDPBatch_spec {I : Instance} (hI : I.IsValid) (hn : 0 < I.n) :
    I.exactDPBatch.Nonempty ∧ I.IsPeakSumFeasible I.exactDPBatch ∧
    I.IsBatchFeasible I.exactDPBatch ∧
    ∀ Y : Finset (Fin I.n), Y.Nonempty → I.IsPeakSumFeasible Y →
      I.fMetric I.exactDPBatch ≤ I.fMetric Y ∧
      (I.fMetric I.exactDPBatch < I.fMetric Y ∨
        (I.fMetric I.exactDPBatch = I.fMetric Y ∧ Y.card ≤ I.exactDPBatch.card)) :=
  let h := I.exactDPBatchOn_spec hI ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  ⟨h.1, h.2.2.1, h.2.2.2.1, fun Y hYne hYpeak ↦ h.2.2.2.2 Y (Finset.subset_univ Y) hYne hYpeak⟩

/-- `I.exactDPBatch` is static Phase 1 optimal over `Finset.univ`. -/
theorem Instance.exactDPBatch_isOptimalStatic {I : Instance} (hI : I.IsValid) (hn : 0 < I.n) :
    I.IsOptimalStaticBatch Finset.univ I.exactDPBatch :=
  I.exactDPBatchOn_isOptimalStatic hI ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Witness separating static peak-sum feasibility (`alg:exact_dp`) from dynamic batch feasibility
(`algorithm_1`): on `M = 6`, `r₀ = (1, 2)`, `r₁ = (1, 3)`, `{0, 1}` is dynamically feasible with
$F(\{0, 1\}) = 5/4$, strictly beating every peak-sum-feasible batch (and `I.exactDPBatch`). -/
theorem exactDP_vs_dynamic_gap :
    let I : Instance := ⟨2, ![⟨1, 2⟩, ⟨1, 3⟩], 6⟩
    I.IsValid ∧ 0 < I.n ∧ let X : Finset (Fin I.n) := Finset.univ
    I.IsBatchFeasible X ∧ ¬ I.IsPeakSumFeasible X ∧
    (∀ Y : Finset (Fin I.n), Y.Nonempty → I.IsPeakSumFeasible Y → I.fMetric X < I.fMetric Y) ∧
    I.fMetric X < I.fMetric I.exactDPBatch := by
  let I : Instance := ⟨2, ![⟨1, 2⟩, ⟨1, 3⟩], 6⟩
  have hI : I.IsValid :=
    (Instance.isValid_iff).mpr ⟨by simp [I], fun i ↦ by fin_cases i <;> simp [I]⟩
  let X : Finset (Fin I.n) := Finset.univ
  have hXdyn : I.IsBatchFeasible X := (I.isBatchFeasible_iff_forall_mem X).mpr fun j _ ↦ by
    fin_cases j <;> simp [I, X, Instance.batchMem_def, Fin.sum_univ_two]
  have hXnotpeak : ¬ I.IsPeakSumFeasible X := by
    simp [I, X, Instance.isPeakSumFeasible_iff, Fin.sum_univ_two]
  have hXlt : ∀ Y : Finset (Fin I.n), Y.Nonempty → I.IsPeakSumFeasible Y →
      I.fMetric X < I.fMetric Y := fun Y hYne hYpeak ↦ by
    rw [I.fMetric_lt_iff ⟨⟨0, Nat.zero_lt_two⟩, Finset.mem_univ _⟩ hYne, show I.sumOutput X = 5 by
      simp [I, X, Instance.sumOutput_def, Fin.sum_univ_two], show X.card = 2 by simp [X, I]]
    have hYcard1 : Y.card = 1 := by
      have : Y.card ≤ 2 := by simpa [I] using Finset.card_le_univ Y
      have : Y.card ≠ 2 := fun hc ↦ hXnotpeak <| by
        have hYU : Y = X := Finset.eq_univ_of_card Y (by simpa [I] using hc)
        exact hYU ▸ hYpeak
      have := hYne.card_pos; omega
    obtain ⟨a, rfl⟩ :=
      Finset.card_eq_one.mp hYcard1; fin_cases a <;> simp [I, Instance.sumOutput_def]
  have hdp := I.exactDPBatch_spec hI Nat.zero_lt_two
  exact ⟨hI, Nat.zero_lt_two, hXdyn, hXnotpeak, hXlt, hXlt I.exactDPBatch hdp.1 hdp.2.1⟩

/-- Complete Phase 1 batch decomposition constructed by repeatedly calling `Instance.exactDPBatchOn`
(`alg:exact_dp`). -/
def Instance.exactDPPhase1 (I : Instance) : List (Finset (Fin I.n)) :=
  batchSeqAux I.exactDPBatchOn Finset.univ

/-- Request priority order from `exactDPPhase1` (batches sorted by nondecreasing $o_i$). -/
def Instance.exactDPOrder (I : Instance) : List (Fin I.n) :=
  I.exactDPPhase1.flatMap I.sortBatchByOutput

/-- Complete `Sorted-F` schedule using exact static DP in Phase 1 and Phase 2 admission. -/
def Instance.exactDPSchedule (I : Instance) : Schedule I := I.phase2Schedule I.exactDPOrder

private lemma exactDPSchedule_eq (I : Instance) :
    I.exactDPSchedule = I.phase2BatchSchedule I.exactDPPhase1 := by
  rw [Instance.exactDPSchedule, Instance.exactDPOrder, Instance.phase2BatchSchedule_def]

/-- For any valid instance, `I.exactDPPhase1` is a valid static peak-sum Phase 1 decomposition. -/
theorem Instance.exactDPPhase1_isPhase1Decomp {I : Instance} (hI : I.IsValid) :
    I.IsPhase1Decomp I.IsPeakSumFeasible I.exactDPPhase1 := by
  rw [Instance.isPhase1Decomp_def]
  obtain ⟨hfold, hdisj, hget⟩ := batchSeqAux_spec I.exactDPBatchOn (fun hR ↦
    let h := I.exactDPBatchOn_spec hI hR; ⟨h.1, h.2.1⟩) Finset.univ
  refine ⟨hdisj, by simpa [Instance.exactDPPhase1, batchSuffixUnion_def] using hfold, fun k hk ↦ ?_⟩
  obtain ⟨hRk, heq⟩ := hget k hk; rw [← Instance.isOptimalStaticBatch_def]
  rw [show I.exactDPPhase1[k]'hk = I.exactDPBatchOn (batchSuffixUnion I.exactDPPhase1 k) from heq]
  exact I.exactDPBatchOn_isOptimalStatic hI hRk

/-- Exact static DP + Phase 2 always produces a feasible schedule on any valid instance. -/
theorem Instance.exactDPSchedule_isFeasible {I : Instance} (hI : I.IsValid) :
    I.exactDPSchedule.IsFeasible := by
  rw [exactDPSchedule_eq]
  exact I.phase2BatchSchedule_isFeasible hI (I.exactDPPhase1_isPhase1Decomp hI)

/-- Theorem `thm:cr` for exact static DP (`approximation.tex`, Table 1): the worst-case
approximation ratio of `Instance.exactDPSchedule` is at most $40$. -/
theorem Instance.exactDPSchedule_thm_cr :
    approxRatio (fun I ↦ I.exactDPSchedule) ≤ 40 :=
  approxRatio_le_of_forall fun I hI _ ↦ by
    rw [exactDPSchedule_eq]
    exact thm_cr_tel_of_decomp hI (I.exactDPPhase1_isPhase1Decomp hI)
      (fun _ h ↦ h.isBatchFeasible) (fun hB _ hAB ↦ hB.subset hAB) (fun _ h ↦ h)

/-! ### Section 5.2: Local Swap Search -/

/-- Initial batch of Local Swap Search (`alg:local_swap`): sort requests by ascending $s_i + o_i$
and pack greedily under static peak-sum feasibility. -/
def Instance.localSwapInit (I : Instance) : Finset (Fin I.n) :=
  greedyPeakSumPackAux I ∅ (sortByKey (fun i : Fin I.n ↦ (I.req i).s + (I.req i).o) Finset.univ)

/-- `I.localSwapInit` is always peak-sum feasible. -/
lemma Instance.localSwapInit_isPeakSumFeasible (I : Instance) :
    I.IsPeakSumFeasible I.localSwapInit :=
  greedyPeakSumPackAux_isPeakSumFeasible I (by simp [Instance.isPeakSumFeasible_iff]) _

/-- For a valid nonempty instance, `I.localSwapInit` is nonempty. -/
lemma Instance.localSwapInit_nonempty {I : Instance} (hI : I.IsValid) (hn : 0 < I.n) :
    I.localSwapInit.Nonempty :=
  greedyPeakSumPackAux_empty_nonempty hI fun hnil ↦
    List.not_mem_nil (hnil ▸ (mem_sortByKey _ _ (⟨0, hn⟩ : Fin I.n)).mpr (Finset.mem_univ _))

/-- Single improving pairwise swap `(r_out, r_in)` for batch `X`: removing `r_out ∈ X` and
inserting `r_in ∉ X` preserves peak-sum feasibility and strictly decreases $F(\mathcal{X})$. -/
def IsImprovingSwap (I : Instance) (X : Finset (Fin I.n)) (r_out r_in : Fin I.n) : Prop :=
  r_out ∈ X ∧ r_in ∉ X ∧ I.IsPeakSumFeasible (insert r_in (X.erase r_out)) ∧
  I.fMetric (insert r_in (X.erase r_out)) < I.fMetric X

private lemma swap_card_eq {n : ℕ} {X : Finset (Fin n)} {r_out r_in : Fin n}
    (hout : r_out ∈ X) (hin : r_in ∉ X) : (insert r_in (X.erase r_out)).card = X.card := by
  rw [Finset.card_insert_of_notMem fun h ↦ hin (Finset.mem_of_mem_erase h),
    Finset.card_erase_of_mem hout]; have hpos := Finset.card_pos.mpr ⟨r_out, hout⟩; omega

private lemma swap_sumOutput_add (I : Instance) {X : Finset (Fin I.n)} {r_out r_in : Fin I.n}
    (hout : r_out ∈ X) (hin : r_in ∉ X) :
    I.sumOutput (insert r_in (X.erase r_out)) + (I.req r_out).o =
      I.sumOutput X + (I.req r_in).o := by
  rw [Instance.sumOutput_def, Finset.sum_insert fun h ↦ hin (Finset.mem_of_mem_erase h),
    Instance.sumOutput_def]; have := Finset.add_sum_erase X (fun j ↦ (I.req j).o) hout; omega

/-- Because a pairwise swap preserves cardinality $|X'| = |X|$, improving $F$ is equivalent to
strictly decreasing decode length $o_{in} < o_{out}$. -/
theorem isImprovingSwap_iff_o_lt {I : Instance} {X : Finset (Fin I.n)} {r_out r_in : Fin I.n}
    (hout : r_out ∈ X) (hin : r_in ∉ X)
    (hfeas : I.IsPeakSumFeasible (insert r_in (X.erase r_out))) :
    IsImprovingSwap I X r_out r_in ↔ (I.req r_in).o < (I.req r_out).o := by
  have hsum := swap_sumOutput_add I hout hin
  rw [IsImprovingSwap, I.fMetric_lt_iff ⟨r_in, Finset.mem_insert_self _ _⟩ ⟨r_out, hout⟩,
    swap_card_eq hout hin, mul_lt_mul_iff_left₀ (pow_pos (Finset.card_pos.mpr ⟨r_out, hout⟩) 2)]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨hout, hin, hfeas, by omega⟩⟩

/-- Full decidable characterization of `IsImprovingSwap`. -/
theorem isImprovingSwap_iff {I : Instance} {X : Finset (Fin I.n)} {r_out r_in : Fin I.n} :
    IsImprovingSwap I X r_out r_in ↔ r_out ∈ X ∧ r_in ∉ X ∧
      I.IsPeakSumFeasible (insert r_in (X.erase r_out)) ∧ (I.req r_in).o < (I.req r_out).o :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, (isImprovingSwap_iff_o_lt h.1 h.2.1 h.2.2.1).mp h⟩,
   fun ⟨hout, hin, hfeas, hlt⟩ ↦ (isImprovingSwap_iff_o_lt hout hin hfeas).mpr hlt⟩

/-- Deterministic scan for the first improving swap `(r_out, r_in)` with `r_out ∈ X` and
`r_in ∈ R \ X`. -/
def findImprovingSwap (I : Instance) (R X : Finset (Fin I.n)) : Option (Fin I.n × Fin I.n) :=
  (X.sort (· ≤ ·)).findSome? fun r_out ↦ (((R \ X).sort (· ≤ ·)).find? fun r_in ↦
    decide ((∑ j ∈ insert r_in (X.erase r_out), ((I.req j).s + (I.req j).o) ≤ I.M) ∧
      (I.req r_in).o < (I.req r_out).o)).map fun r_in ↦ (r_out, r_in)

private lemma findImprovingSwap_some {I : Instance} {R X : Finset (Fin I.n)}
    {r_out r_in : Fin I.n} (h : findImprovingSwap I R X = some (r_out, r_in)) :
    r_out ∈ X ∧ r_in ∈ R ∧ r_in ∉ X ∧
    I.IsPeakSumFeasible (insert r_in (X.erase r_out)) ∧ (I.req r_in).o < (I.req r_out).o := by
  rw [findImprovingSwap, List.findSome?_eq_some_iff] at h
  obtain ⟨_, r₁, _, hs, hmap, _⟩ := h; obtain ⟨r₂, hf, hp⟩ := Option.map_eq_some_iff.mp hmap
  simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  have hm := Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hf))
  have hp := decide_eq_true_eq.mp (List.find?_eq_some_iff_append.mp hf).1
  exact ⟨(Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_append_right _ List.mem_cons_self),
    hm.1, hm.2, (Instance.isPeakSumFeasible_iff).mpr hp.1, hp.2⟩

private lemma findImprovingSwap_none {I : Instance} {R X : Finset (Fin I.n)}
    (h : findImprovingSwap I R X = none) :
    ∀ r_out r_in, r_in ∈ R → ¬ IsImprovingSwap I X r_out r_in := fun r_out r_in hrR hsw ↦ by
  obtain ⟨hout, hin, hfeas, hlt⟩ := isImprovingSwap_iff.mp hsw
  have hn := (List.findSome?_eq_none_iff.mp h) r_out ((Finset.mem_sort (· ≤ ·)).mpr hout)
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
  exact hn r_in ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hrR, hin⟩))
    (decide_eq_true ⟨(Instance.isPeakSumFeasible_iff).mp hfeas, hlt⟩)

/-- Local swap refinement within `R` from `X`: repeats improving swaps until local minimum. -/
def Instance.localSwapSearchOn (I : Instance) (R X : Finset (Fin I.n)) : Finset (Fin I.n) :=
  match _h : findImprovingSwap I R X with
  | none => X | some (r_out, r_in) => I.localSwapSearchOn R (insert r_in (X.erase r_out))
termination_by I.sumOutput X
decreasing_by
  have hs := findImprovingSwap_some _h; have hsum := swap_sumOutput_add I hs.1 hs.2.2.1
  have _hlt := hs.2.2.2.2; omega

/-- Local Swap Search (Algorithm `alg:local_swap`) starting from `I.localSwapInit`. -/
def Instance.localSwapSearch (I : Instance) : Finset (Fin I.n) :=
  I.localSwapSearchOn Finset.univ I.localSwapInit

/-- Full specification of `Instance.localSwapSearchOn`: preserves pool membership, cardinality,
peak-sum feasibility, does not increase `sumOutput` or `fMetric`, and terminates at a local
minimum with respect to swaps from `R`. -/
theorem Instance.localSwapSearchOn_spec (I : Instance) (R X : Finset (Fin I.n))
    (hXR : X ⊆ R) (hfeas : I.IsPeakSumFeasible X) :
    let X' := I.localSwapSearchOn R X
    X' ⊆ R ∧ X'.card = X.card ∧ I.IsPeakSumFeasible X' ∧
    I.sumOutput X' ≤ I.sumOutput X ∧ I.fMetric X' ≤ I.fMetric X ∧
    ∀ r_out r_in, r_in ∈ R → ¬ IsImprovingSwap I X' r_out r_in := by
  induction hv : I.sumOutput X using Nat.strong_induction_on generalizing X with | ind v ih =>
    rw [Instance.localSwapSearchOn]; cases h : findImprovingSwap I R X with
    | none => exact ⟨hXR, rfl, hfeas, by rw [hv], le_rfl, findImprovingSwap_none h⟩
    | some p =>
      rcases p with ⟨r_out, r_in⟩; obtain ⟨hout, hrR, hin, hf', _⟩ := findImprovingSwap_some h
      have hc₁ := swap_card_eq hout hin
      have hs₁ : I.sumOutput (insert r_in (X.erase r_out)) < I.sumOutput X := by
        have := swap_sumOutput_add I hout hin; omega
      obtain ⟨hsub, hcard, hf, hsum, _, hloc⟩ := ih _ (hv ▸ hs₁) (insert r_in (X.erase r_out))
        (Finset.insert_subset hrR ((Finset.erase_subset r_out X).trans hXR)) hf' rfl
      refine ⟨hsub, hcard.trans hc₁, hf, hv ▸ hsum.trans hs₁.le, ?_, hloc⟩
      have hXne : X.Nonempty := ⟨r_out, hout⟩
      rw [I.fMetric_le_iff (Finset.card_pos.mp (by rw [hcard, hc₁]; exact hXne.card_pos)) hXne,
        hcard, hc₁]
      exact Nat.mul_le_mul_right _ (hsum.trans hs₁.le)

/-- Specification of Local Swap Search (`alg:local_swap`): for any valid nonempty instance,
`I.localSwapSearch` is nonempty, peak-sum feasible, improves upon `I.localSwapInit`, and admits
no improving pairwise swap. -/
theorem Instance.localSwapSearch_spec {I : Instance} (hI : I.IsValid) (hn : 0 < I.n) :
    let X := I.localSwapSearch
    X.Nonempty ∧ I.IsPeakSumFeasible X ∧ I.IsBatchFeasible X ∧
    I.fMetric X ≤ I.fMetric I.localSwapInit ∧ ∀ r_out r_in, ¬ IsImprovingSwap I X r_out r_in := by
  have hs := I.localSwapSearchOn_spec Finset.univ I.localSwapInit (Finset.subset_univ _)
    I.localSwapInit_isPeakSumFeasible
  exact ⟨Finset.card_pos.mp (hs.2.1 ▸ (I.localSwapInit_nonempty hI hn).card_pos), hs.2.2.1,
    hs.2.2.1.isBatchFeasible, hs.2.2.2.2.1, fun a b ↦ hs.2.2.2.2.2 a b (Finset.mem_univ _)⟩

/-- Rank-sum termination potential for Local Swap Search (`approximationappend.tex:75-83`):
ranking `R` by `I.sortBatchByOutput R` (`rank x := (I.sortBatchByOutput R).idxOf x`), every
improving swap `(r_out, r_in)` (`r_in ∈ R`) strictly decreases `∑ x ∈ X, rank x` by at least 1,
and any two equal-sized subsets `X, Y ⊆ R` differ in rank sum by at most `|X| * (|R| - |X|)`. -/
theorem localSwap_rankSum_bound (I : Instance) (R : Finset (Fin I.n)) :
    let rank : Fin I.n → ℕ := fun x ↦ (I.sortBatchByOutput R).idxOf x
    (∀ {X : Finset (Fin I.n)} {r_out r_in : Fin I.n},
      X ⊆ R → r_in ∈ R → IsImprovingSwap I X r_out r_in →
      ∑ x ∈ insert r_in (X.erase r_out), rank x + 1 ≤ ∑ x ∈ X, rank x) ∧
    (∀ {X Y : Finset (Fin I.n)}, X ⊆ R → Y ⊆ R → X.card = Y.card →
      ∑ x ∈ X, rank x ≤ ∑ y ∈ Y, rank y + X.card * (R.card - X.card)) := by
  intro rank
  have hLlen : (I.sortBatchByOutput R).length = R.card := I.length_sortBatchByOutput R
  have hLpw := List.pairwise_iff_getElem.mp (I.sortBatchByOutput_pairwise R)
  have hlt : ∀ {x}, x ∈ R → rank x < (I.sortBatchByOutput R).length :=
    fun {x} hx ↦ List.idxOf_lt_length_of_mem ((I.mem_sortBatchByOutput R x).mpr hx)
  have hget : ∀ {x} (hx : x ∈ R), (I.sortBatchByOutput R)[rank x]'(hlt hx) = x :=
    fun hx ↦ List.getElem_idxOf (hlt hx)
  refine ⟨fun {X r_out r_in} hXR hinR hswap ↦ ?_, fun {X Y} hXR hYR hcard ↦ ?_⟩
  · obtain ⟨hout, hin, _, hlt_o⟩ := isImprovingSwap_iff.mp hswap
    have hlt_r : rank r_in < rank r_out := by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt'
      · have heqr : r_in = r_out := by rw [← hget hinR, ← hget (hXR hout)]; simp only [heq]
        subst heqr; exact absurd hlt_o (lt_irrefl _)
      · have hle_o := hLpw (rank r_out) (rank r_in) (hlt (hXR hout)) (hlt hinR) hlt'
        rw [hget (hXR hout), hget hinR] at hle_o; exact absurd hlt_o (not_lt.mpr hle_o)
    have := Finset.sum_insert (s := X.erase r_out) (f := rank) fun h ↦
      hin (Finset.mem_of_mem_erase h)
    have := Finset.add_sum_erase X rank hout; omega
  · set b := X.card; set r := R.card; have hbr : b ≤ r := Finset.card_le_card hXR
    have hinj : Set.InjOn rank R :=
      fun x hx y hy hxy ↦ by rw [← hget hx, ← hget hy]; simp only [hxy]
    have himg : ∀ {Z : Finset (Fin I.n)}, Z ⊆ R → Z.card = b → (Z.image rank).card = b ∧
        Z.image rank ⊆ Finset.range r ∧ ∑ a ∈ Z.image rank, a = ∑ z ∈ Z, rank z := fun {Z} hZR hZc ↦
      ⟨(Finset.card_image_of_injOn (hinj.mono hZR)).trans hZc, Finset.image_subset_iff.mpr fun z
        hz ↦ Finset.mem_range.mpr (hLlen ▸ hlt (hZR hz)),
        Finset.sum_image fun _ ha _ hb hab ↦ hinj (hZR ha) (hZR hb) hab⟩
    obtain ⟨hXc, hXr, hXs⟩ := himg hXR rfl; obtain ⟨hYc, _, hYs⟩ := himg hYR hcard.symm
    have hlo : ∑ k ∈ Finset.range b, k ≤ ∑ a ∈ Y.image rank, a := sum_le_sum_of_card_eq_of_le
      (Finset.range b) (Y.image rank) id b (by rw [Finset.card_range, hYc])
      (fun k hk ↦ (Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1).le)
      (fun a ha ↦ by simpa [Finset.mem_range, not_lt] using (Finset.mem_sdiff.mp ha).2)
    have hhi : ∑ a ∈ X.image rank, a ≤ ∑ u ∈ Finset.Ico (r - b) r, u := sum_le_sum_of_card_eq_of_le
      (X.image rank) (Finset.Ico (r - b) r) id (r - b) (by rw [hXc, Nat.card_Ico]; omega)
      (fun a ha ↦ by have := Finset.mem_range.mp (hXr (Finset.mem_sdiff.mp ha).1); have h2 :=
        (Finset.mem_sdiff.mp ha).2; rw [Finset.mem_Ico] at h2; dsimp only [id]; omega)
      (fun u hu ↦ (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hu).1).1)
    have hIco : ∑ u ∈ Finset.Ico (r - b) r, u = (∑ k ∈ Finset.range b, k) + b * (r - b) := by
      rw [Finset.sum_Ico_eq_sum_range, show r - (r - b) = b by omega, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    omega

/-- Any chain of `m` improving swaps within `R` starting at `X₀ ⊆ R` satisfies
`m ≤ X₀.card * (R.card - X₀.card)` (`approximationappend.tex:80-81`). -/
theorem localSwap_numSwaps_le {I : Instance} {R : Finset (Fin I.n)} {m : ℕ}
    (seq : Fin (m + 1) → Finset (Fin I.n)) (hsub : seq 0 ⊆ R)
    (hstep : ∀ k : Fin m, ∃ r_out r_in, r_in ∈ R ∧
      IsImprovingSwap I (seq k.castSucc) r_out r_in ∧
      seq k.succ = insert r_in ((seq k.castSucc).erase r_out)) :
    m ≤ (seq 0).card * (R.card - (seq 0).card) := by
  let rank : Fin I.n → ℕ := fun x ↦ (I.sortBatchByOutput R).idxOf x
  have hinv : ∀ k (hk : k ≤ m), seq ⟨k, Nat.lt_succ_of_le hk⟩ ⊆ R ∧
      (seq ⟨k, Nat.lt_succ_of_le hk⟩).card = (seq 0).card ∧
      ∑ x ∈ seq ⟨k, Nat.lt_succ_of_le hk⟩, rank x + k ≤ ∑ x ∈ seq 0, rank x := by
    intro k; induction k with
    | zero => intro _; exact ⟨hsub, rfl, by simp⟩
    | succ j ih =>
      intro hj; obtain ⟨hj_sub, hj_card, hj_sum⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨r_out, r_in, hrR, hswap, heq⟩ := hstep ⟨j, hj⟩
      have hsw := isImprovingSwap_iff.mp hswap; have hdec := (localSwap_rankSum_bound I R).1
        hj_sub hrR hswap
      rw [show seq ⟨j + 1, Nat.lt_succ_of_le hj⟩ =
        insert r_in ((seq ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩).erase r_out) from heq]
      refine ⟨Finset.insert_subset hrR ((Finset.erase_subset r_out _).trans hj_sub),
        (swap_card_eq hsw.1 hsw.2.1).trans hj_card, ?_⟩
      dsimp only [rank] at hdec hj_sum ⊢; omega
  obtain ⟨hm_sub, hm_card, hm_sum⟩ := hinv m le_rfl
  have hdiff := (localSwap_rankSum_bound I R).2 hsub hm_sub hm_card.symm
  dsimp only [rank] at hdiff hm_sum; omega

/-! ### Section 5.3: Quantile Greedy Selection -/

/-- Phase 1 (Core Selection) of Quantile Greedy Selection (`alg:quantile_greedy`). -/
def coreSelectAux (I : Instance) (Qp Qo : ℕ) (X : Finset (Fin I.n)) :
    List (Fin I.n) → Finset (Fin I.n)
  | [] => X
  | r :: rest =>
      if r ∉ X ∧ (I.req r).s + (I.req r).o ≤ Qp ∧ (I.req r).o ≤ Qo ∧
          ∑ j ∈ X, ((I.req j).s + (I.req j).o) + ((I.req r).s + (I.req r).o) ≤ I.M then
        coreSelectAux I Qp Qo (insert r X) rest
      else coreSelectAux I Qp Qo X rest

private lemma coreSelectAux_isPeakSumFeasible (I : Instance) (Qp Qo : ℕ) {X : Finset (Fin I.n)}
    (hX : I.IsPeakSumFeasible X) (L : List (Fin I.n)) :
    I.IsPeakSumFeasible (coreSelectAux I Qp Qo X L) := by
  induction L generalizing X with | nil => exact hX | cons _ _ ih =>
    simp only [coreSelectAux]; split_ifs with hcond
    · apply ih; rw [Instance.isPeakSumFeasible_iff, Finset.sum_insert hcond.1]
      linarith [hcond.2.2.2]
    · exact ih hX

/-- Two-phase Quantile Greedy Selection (`alg:quantile_greedy`) with thresholds `(Qp, Qo)`. -/
def Instance.quantileGreedySelect (I : Instance) (Qp Qo : ℕ) : Finset (Fin I.n) :=
  let core := coreSelectAux I Qp Qo ∅ (I.sortBatchByOutput Finset.univ)
  greedyPeakSumPackAux I core
    (sortByKey (fun i : Fin I.n ↦ ((I.req i).o : ℚ) / (((I.req i).s + (I.req i).o : ℕ) : ℚ))
      (Finset.univ \ core))

/-- Quantile Greedy Selection always returns a static peak-sum-feasible batch. -/
theorem Instance.quantileGreedySelect_isPeakSumFeasible (I : Instance) (Qp Qo : ℕ) :
    I.IsPeakSumFeasible (I.quantileGreedySelect Qp Qo) :=
  greedyPeakSumPackAux_isPeakSumFeasible I
    (coreSelectAux_isPeakSumFeasible I Qp Qo (by simp [Instance.isPeakSumFeasible_iff]) _) _

/-- Quantile Greedy Selection returns a nonempty batch on any valid nonempty instance. -/
theorem Instance.quantileGreedySelect_nonempty {I : Instance} (hI : I.IsValid) (hn : 0 < I.n)
    (Qp Qo : ℕ) : (I.quantileGreedySelect Qp Qo).Nonempty := by
  unfold Instance.quantileGreedySelect; dsimp only
  set core := coreSelectAux I Qp Qo ∅ (I.sortBatchByOutput Finset.univ)
  by_cases hcore : core.Nonempty
  · exact hcore.mono (subset_greedyPeakSumPackAux I core _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hcore, Finset.sdiff_empty]
    exact greedyPeakSumPackAux_empty_nonempty hI fun hnil ↦
      List.not_mem_nil (hnil ▸ (mem_sortByKey _ _ (⟨0, hn⟩ : Fin I.n)).mpr (Finset.mem_univ _))

/-! ### Section 5.5: Adaptive Output Length Refinement (`Sorted-F + A_min`) -/

/-- Interval prediction bounds $[\ell_i, u_i]$ for decode lengths of an instance `I`. -/
structure PredictionBounds (I : Instance) where
  /-- Lower bound $\ell_i$ on true decode length $o_i$. -/
  l : Fin I.n → ℕ
  /-- Upper bound $u_i$ on true decode length $o_i$. -/
  u : Fin I.n → ℕ
  /-- Positivity $\ell_i \ge 1$. -/
  l_pos : ∀ i, 1 ≤ l i
  /-- Lower validity $\ell_i \le o_i$. -/
  l_le_o : ∀ i, l i ≤ (I.req i).o
  /-- Upper validity $o_i \le u_i$. -/
  o_le_u : ∀ i, (I.req i).o ≤ u i
  /-- Upper-bound per-request memory feasibility $s_i + u_i \le M$. -/
  upper_peak_le : ∀ i, (I.req i).s + u i ≤ I.M

/-- Prediction confidence parameter $\gamma = \inf_i \ell_i / u_i \in (0, 1]$ (defaulting to `1`
when $n = 0$). -/
noncomputable def PredictionBounds.gamma {I : Instance} (P : PredictionBounds I) : ℝ :=
  if h : (Finset.univ : Finset (Fin I.n)).Nonempty then
    Finset.univ.inf' h fun i ↦ (P.l i : ℝ) / (P.u i : ℝ)
  else 1

/-- The prediction confidence parameter satisfies $\gamma \in (0, 1]$. -/
theorem PredictionBounds.gamma_pos_le_one {I : Instance} (P : PredictionBounds I) :
    0 < P.gamma ∧ P.gamma ≤ 1 := by
  unfold PredictionBounds.gamma; split_ifs with h
  · have hu : ∀ i, (0 : ℝ) < P.u i :=
      fun i ↦ Nat.cast_pos.mpr ((P.l_pos i).trans ((P.l_le_o i).trans (P.o_le_u i)))
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ (P.l i : ℝ) / (P.u i : ℝ)) h
    have hge : (P.l j : ℝ) / (P.u j : ℝ) ≤
        Finset.univ.inf' h fun i ↦ (P.l i : ℝ) / (P.u i : ℝ) :=
      Finset.le_inf' h _ fun i _ ↦ hj i (Finset.mem_univ i)
    refine ⟨lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (P.l_pos j)) (hu j)) hge,
      let ⟨i₀, hi₀⟩ := h; (Finset.inf'_le (f := fun i ↦ (P.l i : ℝ) / (P.u i : ℝ)) hi₀).trans ?_⟩
    rw [div_le_one (hu i₀)]; exact_mod_cast (P.l_le_o i₀).trans (P.o_le_u i₀)
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Optimistic lower-bound instance replacing $o_i$ with $\ell_i$ for Phase 1 of
`Sorted-F + A_min`. -/
def PredictionBounds.lowerInstance {I : Instance} (P : PredictionBounds I) : Instance :=
  ⟨I.n, fun i ↦ ⟨(I.req i).s, P.l i⟩, I.M⟩

/-- The optimistic lower-bound instance is valid whenever `I` is valid. -/
theorem PredictionBounds.lowerInstance_isValid {I : Instance} (hI : I.IsValid)
    (P : PredictionBounds I) : P.lowerInstance.IsValid :=
  (Instance.isValid_iff).mpr ⟨((Instance.isValid_iff).mp hI).1, fun i ↦
    ⟨hI.s_pos i, P.l_pos i, (Nat.add_le_add_left (P.l_le_o i) _).trans (hI.peak_le i)⟩⟩

/-- Conservative upper-bound instance replacing $o_i$ with $u_i$ for $\mathcal{A}_{\max}$
(`approximation.tex:120-121`). -/
@[expose] def PredictionBounds.upperInstance {I : Instance} (P : PredictionBounds I) : Instance :=
  ⟨I.n, fun i ↦ ⟨(I.req i).s, P.u i⟩, I.M⟩

/-- The conservative upper-bound instance is valid whenever `I` is valid. -/
theorem PredictionBounds.upperInstance_isValid {I : Instance} (hI : I.IsValid)
    (P : PredictionBounds I) : P.upperInstance.IsValid :=
  (Instance.isValid_iff).mpr ⟨((Instance.isValid_iff).mp hI).1, fun i ↦
    ⟨hI.s_pos i, (P.l_pos i).trans ((P.l_le_o i).trans (P.o_le_u i)), P.upper_peak_le i⟩⟩

/-- Conservative safety of $\mathcal{A}_{\max}$ (`approximation.tex:120-121`): any feasible
schedule for `P.upperInstance` yields a feasible schedule for `I`, since $o_i \le u_i$. -/
theorem PredictionBounds.upperInstance_schedule_isFeasible {I : Instance} (P : PredictionBounds I)
    (sched : Schedule P.upperInstance) (hfeas : sched.IsFeasible) :
    (⟨sched.start⟩ : Schedule I).IsFeasible := by
  rw [Schedule.isFeasible_iff] at hfeas ⊢; intro t
  have ht := hfeas t; rw [Schedule.memAt_def] at ht ⊢
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ht
  by_cases h1 : sched.start i < t ∧ t ≤ sched.start i + (I.req i).o
  · have h2 : sched.start i < t ∧ t ≤ sched.start i + (P.upperInstance.req i).o :=
      ⟨h1.1, h1.2.trans (Nat.add_le_add_left (P.o_le_u i) _)⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
    exact Nat.add_le_add_right (by rfl) _
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]; exact Nat.zero_le _

/-- Running decode-length estimate update $\tilde{o}_i \gets \max\{\tilde{o}_i, t - p_i\}$
(`approximation.tex:123-128`, `\label{subsec:prediction}`). -/
def runningEstUpdate (est elapsed : ℕ) : ℕ := max est elapsed

/-- Projected KV-cache memory at step `t'` for active requests `S` with start times `start` and
running decode-length estimates `est`. -/
def projectedMemAt (I : Instance) (S : Finset (Fin I.n))
    (start est : Fin I.n → ℕ) (t' : ℕ) : ℕ :=
  ∑ i ∈ S, if start i < t' ∧ t' ≤ start i + est i then (I.req i).s + (t' - start i) else 0

/-- Peak projected KV-cache memory of active set `S` over all completion breakpoints
`start j + est j` (`j ∈ S`). -/
def projectedPeakMem (I : Instance) (S : Finset (Fin I.n)) (start est : Fin I.n → ℕ) : ℕ :=
  S.sup fun j ↦ projectedMemAt I S start est (start j + est j)

/-- `projectedPeakMem` equals the maximum of `projectedMemAt` over all discrete steps `t' : ℕ`. -/
theorem projectedMemAt_le_projectedPeakMem (I : Instance) (S : Finset (Fin I.n))
    (start est : Fin I.n → ℕ) (t' : ℕ) :
    projectedMemAt I S start est t' ≤ projectedPeakMem I S start est := by
  set A := S.filter fun i ↦ start i < t' ∧ t' ≤ start i + est i
  by_cases hA : A.Nonempty
  · obtain ⟨j₀, hj₀A, hj₀min⟩ := Finset.exists_min_image A (fun j ↦ start j + est j) hA
    have hj₀ := Finset.mem_filter.mp hj₀A
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.le_sup (f := fun j ↦ projectedMemAt I S start est (start j + est j)) hj₀.1)
    split_ifs with h1 h2; · omega
    · exfalso; have hmin := hj₀min i (Finset.mem_filter.mpr ⟨hi, h1⟩); omega
    exacts [Nat.zero_le _, le_rfl]
  · rw [show projectedMemAt I S start est t' = 0 from Finset.sum_eq_zero fun i hi ↦
      ite_eq_right_iff.mpr fun h1 ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩⟩ hA]
    exact Nat.zero_le _

/-- Ordered eviction loop (`approximation.tex:123-128`, `\label{subsec:prediction}`): while
projected peak memory exceeds `I.M`, repeatedly evict the active request with smallest running
estimate `est`, returning `(keptActive, evicted)`. -/
def orderedEvictStep (I : Instance) (start est : Fin I.n → ℕ)
    (S : Finset (Fin I.n)) : Finset (Fin I.n) × Finset (Fin I.n) :=
  if _h : I.M < projectedPeakMem I S start est then
    match _hS : sortByKey est S with
    | [] => (S, ∅)
    | r :: _ => let res := orderedEvictStep I start est (S.erase r); (res.1, insert r res.2)
  else (S, ∅)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem ((mem_sortByKey est S r).mp (_hS ▸ List.mem_cons_self))

/-- Ordered eviction always restores projected memory feasibility (`≤ I.M` at all steps),
partitions `S` into `(kept, evicted)`, and keeps `kept` nonempty whenever `S` is nonempty and
every individual request fits under its running estimate. -/
theorem orderedEvictStep_terminates_feasible (I : Instance) (start est : Fin I.n → ℕ)
    (S : Finset (Fin I.n)) :
    let res := orderedEvictStep I start est S
    (∀ t' : ℕ, projectedMemAt I res.1 start est t' ≤ I.M) ∧ res.1 ∪ res.2 = S ∧
    Disjoint res.1 res.2 ∧
    (S.Nonempty → (∀ i ∈ S, (I.req i).s + est i ≤ I.M) → res.1.Nonempty) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with | ind m ih =>
    rw [orderedEvictStep]; split_ifs with hgt
    · cases hS : sortByKey est S with
      | nil =>
        have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun x hx ↦ List.not_mem_nil (hS ▸ (mem_sortByKey est S x).mpr hx)
        subst hSe; simp [projectedPeakMem] at hgt
      | cons r _ =>
        have hr : r ∈ S := (mem_sortByKey est S r).mp (hS ▸ List.mem_cons_self)
        obtain ⟨hfeas, hunion, hdisj, hne_rec⟩ :=
          ih (S.erase r).card (hcard ▸ Finset.card_erase_lt_of_mem hr) (S.erase r) rfl
        refine ⟨hfeas, by rw [Finset.union_insert, hunion, Finset.insert_erase hr],
          Finset.disjoint_insert_right.mpr ⟨fun h ↦ (Finset.notMem_erase r S)
            (Finset.subset_union_left.trans hunion.le h), hdisj⟩, fun _ hfit ↦ hne_rec (by
              by_contra hmt; have hpk : projectedPeakMem I S start est ≤ I.M := by
                rw [show S = {r} from (Finset.insert_erase hr).symm.trans (congrArg (insert r)
                  (Finset.not_nonempty_iff_eq_empty.mp hmt)), projectedPeakMem,
                  Finset.sup_singleton, projectedMemAt, Finset.sum_singleton]
                split_ifs; exacts [by have := hfit r hr; omega, Nat.zero_le _]
              omega) fun i hi ↦ hfit i (Finset.mem_of_mem_erase hi)⟩
    · exact ⟨fun t' ↦ (projectedMemAt_le_projectedPeakMem I S start est t').trans (not_lt.mp hgt),
        Finset.union_empty S, Finset.disjoint_empty_right S, fun hSne _ ↦ hSne⟩

/-- When lower-bound predictions are exact ($\ell_i = o_i$ for all $i$), `P.lowerInstance = I`,
no overflow occurs for any active subset `S` under Phase 2 admission (`I.sortedFSchedule`), and
`orderedEvictStep` performs zero evictions. -/
theorem orderedEvictStep_exact_when_l_eq_o {I : Instance} (hI : I.IsValid)
    (P : PredictionBounds I) (hexact : ∀ i : Fin I.n, P.l i = (I.req i).o)
    (S : Finset (Fin I.n)) :
    P.lowerInstance = I ∧ orderedEvictStep I I.sortedFSchedule.start P.l S = (S, ∅) := by
  have hInst : P.lowerInstance = I := by cases I with | mk n req M =>
    rw [PredictionBounds.lowerInstance]; congr 1; funext i; ext; exacts [rfl, hexact i]
  have hfeas := (Schedule.isFeasible_iff).mp (I.sortedFSchedule_isFeasible hI)
  have hpk : projectedPeakMem I S I.sortedFSchedule.start P.l ≤ I.M := Finset.sup_le fun j _ ↦
    le_trans (by
      rw [projectedMemAt, Schedule.memAt_def]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [hexact i]).le.trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ S)))
      (hfeas (I.sortedFSchedule.start j + P.l j))
  exact ⟨hInst, by rw [orderedEvictStep, dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hpk)]⟩

/-! ### Section 6.1: `Optimal-IP`, `Relaxed-LP`, `Sorted-LP`, and `LP-Swap` -/

/-- Allowable start boundaries $\mathcal{T}_i = \{0, \dots, \bar{T} - o_i\}$ for request `i`
within completion horizon `Tbar` (`Extension.tex:9`). -/
def Instance.allowedStarts (I : Instance) (Tbar : ℕ) (i : Fin I.n) : Finset ℕ :=
  (Finset.range (Tbar + 1)).filter fun t ↦ t + (I.req i).o ≤ Tbar

/-- A start time `t` belongs to `I.allowedStarts Tbar i` iff `t + (I.req i).o ≤ Tbar`. -/
@[simp]
lemma Instance.mem_allowedStarts_iff (I : Instance) (Tbar : ℕ) (i : Fin I.n) (t : ℕ) :
    t ∈ I.allowedStarts Tbar i ↔ t + (I.req i).o ≤ Tbar := by
  simp only [Instance.allowedStarts, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Equivalence between the active-window condition and the `Optimal-IP` / `Relaxed-LP` index
bounds $\max\{0, \tau - o_i\} \le t \le \tau - 1$ (`Extension.tex:16`). -/
lemma mem_constraint_index_iff (I : Instance) {Tbar τ : ℕ} (hτ : τ ∈ Finset.Icc 1 Tbar)
    (i : Fin I.n) (t : I.allowedStarts Tbar i) :
    t.1 < τ ∧ τ ≤ t.1 + (I.req i).o ↔ max 0 (τ - (I.req i).o) ≤ t.1 ∧ t.1 ≤ τ - 1 := by
  have h1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1; omega

/-- Feasible fractional solution to `Relaxed-LP` over allowable start boundaries
$\mathcal{T}_i = \{0, \dots, \bar{T} - o_i\}$ (`Extension.tex:22-28`). -/
structure LPSolution (I : Instance) (Tbar : ℕ) where
  /-- Fractional start-time assignment $x_{i,t} \ge 0$ for $t \in \mathcal{T}_i$. -/
  x : ∀ i : Fin I.n, I.allowedStarts Tbar i → ℝ
  /-- Nonnegativity $x_{i,t} \ge 0$. -/
  nonneg : ∀ i t, 0 ≤ x i t
  /-- Unit assignment $\sum_{t \in \mathcal{T}_i} x_{i,t} = 1$. -/
  sum_one : ∀ i, ∑ t : I.allowedStarts Tbar i, x i t = 1
  /-- Memory constraint at each $\tau \in \{1, \dots, \bar{T}\}$. -/
  mem_le : ∀ t ∈ Finset.Icc 1 Tbar,
    ∑ i : Fin I.n, ∑ k : I.allowedStarts Tbar i,
      (if k.1 < t ∧ t ≤ k.1 + (I.req i).o then
        (((I.req i).s + (t - k.1) : ℕ) : ℝ) * x i k else 0) ≤ (I.M : ℝ)

/-- Feasible binary integer solution to `Optimal-IP` over allowable start boundaries
$\mathcal{T}_i$ (`Extension.tex:12-18`). -/
structure IPSolution (I : Instance) (Tbar : ℕ) extends LPSolution I Tbar where
  /-- Integrality $x_{i,t} \in \{0, 1\}$. -/
  binary : ∀ i t, x i t = 0 ∨ x i t = 1

/-- LP-induced average expected start time $y_i = \sum_{t \in \mathcal{T}_i} t \cdot x_{i,t}$. -/
def LPSolution.avgStart {I : Instance} {Tbar : ℕ} (sol : LPSolution I Tbar) (i : Fin I.n) : ℝ :=
  ∑ t : I.allowedStarts Tbar i, (t.1 : ℝ) * sol.x i t

/-- Objective value $\sum_i (\sum_{t \in \mathcal{T}_i} t \cdot x_{i,t} + o_i)$ of an LP
solution. -/
def LPSolution.obj {I : Instance} {Tbar : ℕ} (sol : LPSolution I Tbar) : ℝ :=
  ∑ i : Fin I.n, (sol.avgStart i + ((I.req i).o : ℝ))

/-- Every LP solution has objective value at least $\sum_i o_i \ge 0$. -/
lemma LPSolution.sum_o_le_obj {I : Instance} {Tbar : ℕ} (sol : LPSolution I Tbar) :
    (∑ i : Fin I.n, ((I.req i).o : ℝ)) ≤ sol.obj :=
  Finset.sum_le_sum fun i _ ↦ by
    have := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦
      mul_nonneg (Nat.cast_nonneg t.1) (sol.nonneg i t)
    linarith [show sol.avgStart i = ∑ t : I.allowedStarts Tbar i, (t.1 : ℝ) * sol.x i t from rfl]

/-- Each request in an `IPSolution` has a unique start time `t ∈ I.allowedStarts Tbar i` with
`x i t = 1`. -/
lemma IPSolution.existsUnique_start {I : Instance} {Tbar : ℕ}
    (sol : IPSolution I Tbar) (i : Fin I.n) :
    ∃! t : I.allowedStarts Tbar i, sol.x i t = 1 := by
  have hex : ∃ t : I.allowedStarts Tbar i, sol.x i t = 1 := by
    by_contra hno; push Not at hno
    have := Finset.sum_eq_zero fun t (_ : t ∈ Finset.univ) ↦ (sol.binary i t).resolve_right (hno t)
    linarith [sol.sum_one i]
  obtain ⟨t₀, ht₀⟩ := hex; refine ⟨t₀, ht₀, fun t₁ ht₁ ↦ ?_⟩; by_contra hne
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({t₀, t₁} : Finset (I.allowedStarts Tbar i))) (fun t _ _ ↦ sol.nonneg i t)
  rw [Finset.sum_pair (Ne.symm hne)] at hle; linarith [sol.sum_one i]

private def allowedStartOf {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) (i : Fin I.n) :
    I.allowedStarts Tbar i :=
  ⟨sched.start i, (I.mem_allowedStarts_iff Tbar i _).mpr
    (by simpa [Schedule.completionTime_apply] using hcomp i)⟩

private lemma sum_allowedStarts_eq_single {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) (i : Fin I.n)
    (g : I.allowedStarts Tbar i → ℝ) (hg : ∀ k, k.1 ≠ sched.start i → g k = 0) :
    ∑ k : I.allowedStarts Tbar i, g k = g (allowedStartOf sched hcomp i) :=
  Finset.sum_eq_single (allowedStartOf sched hcomp i)
    (fun k _ hne ↦ hg k fun h ↦ hne (Subtype.ext h)) fun h ↦ absurd (Finset.mem_univ _) h

private lemma lpSum_eq_memAt_of_eq {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar)
    (x : ∀ i : Fin I.n, I.allowedStarts Tbar i → ℝ)
    (hx : ∀ i (t : I.allowedStarts Tbar i), x i t = if t.1 = sched.start i then 1 else 0)
    (t : ℕ) : (∑ i : Fin I.n, ∑ k : I.allowedStarts Tbar i, if k.1 < t ∧ t ≤ k.1 + (I.req i).o
      then (((I.req i).s + (t - k.1) : ℕ) : ℝ) * x i k else 0) = (sched.memAt t : ℝ) := by
  rw [Schedule.memAt_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_allowedStarts_eq_single sched hcomp i _ fun k hk ↦ by rw [hx]; simp [hk], hx]
  simp only [allowedStartOf, ↓reduceIte, mul_one]; split_ifs <;> simp

private lemma avgStart_eq_start_of_eq {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) (sol : LPSolution I Tbar)
    (hx : ∀ i (t : I.allowedStarts Tbar i), sol.x i t = if t.1 = sched.start i then 1 else 0) :
    sol.obj = (sched.tel : ℝ) := by
  rw [LPSolution.obj, Schedule.tel_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LPSolution.avgStart, Schedule.completionTime_apply, Nat.cast_add,
    sum_allowedStarts_eq_single sched hcomp i _ fun k hk ↦ by rw [hx]; simp [hk], hx]
  simp [allowedStartOf]

/-- Convert a feasible schedule completing by `Tbar` into an `IPSolution I Tbar`. -/
def Schedule.toIPSolution {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hfeas : sched.IsFeasible) (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) :
    IPSolution I Tbar where
  x i t := if t.1 = sched.start i then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one i := by
    rw [sum_allowedStarts_eq_single sched hcomp i _ fun k hk ↦ by simp [hk]]; simp [allowedStartOf]
  mem_le t _ := by
    rw [lpSum_eq_memAt_of_eq sched hcomp _ (fun _ _ ↦ rfl) t]
    exact_mod_cast (Schedule.isFeasible_iff).mp hfeas t
  binary _ _ := by split_ifs <;> simp

/-- `Schedule.toIPSolution` preserves the TEL objective exactly. -/
theorem Schedule.toIPSolution_obj {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hfeas : sched.IsFeasible) (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) :
    (sched.toIPSolution hfeas hcomp).obj = (sched.tel : ℝ) :=
  avgStart_eq_start_of_eq sched hcomp _ (fun _ _ ↦ rfl)

/-- Convert an `IPSolution I Tbar` into its underlying discrete `Schedule I`. -/
noncomputable def IPSolution.toSchedule {I : Instance} {Tbar : ℕ}
    (sol : IPSolution I Tbar) : Schedule I := ⟨fun i ↦ (sol.existsUnique_start i).choose.1⟩

private lemma ipSolution_x_eq_ite {I : Instance} {Tbar : ℕ} (sol : IPSolution I Tbar)
    (i : Fin I.n) (t : I.allowedStarts Tbar i) :
    sol.x i t = if t.1 = sol.toSchedule.start i then 1 else 0 := by
  have hspec := (sol.existsUnique_start i).choose_spec; rw [IPSolution.toSchedule]; dsimp only
  split_ifs with heq
  · rw [Subtype.ext heq]; exact hspec.1
  · exact (sol.binary i t).resolve_right fun h1 ↦ heq (congrArg Subtype.val (hspec.2 t h1))

/-- `IPSolution.toSchedule` completes within horizon `Tbar`, preserves the objective exactly, and
is unconditionally memory feasible. -/
theorem IPSolution.toSchedule_spec {I : Instance} {Tbar : ℕ} (sol : IPSolution I Tbar) :
    (∀ i : Fin I.n, sol.toSchedule.completionTime i ≤ Tbar) ∧
    (sol.toSchedule.tel : ℝ) = sol.obj ∧ sol.toSchedule.IsFeasible := by
  have hcomp : ∀ i : Fin I.n, sol.toSchedule.completionTime i ≤ Tbar := fun i ↦ by
    rw [Schedule.completionTime_apply, IPSolution.toSchedule]
    exact (I.mem_allowedStarts_iff Tbar i _).mp (sol.existsUnique_start i).choose.2
  refine ⟨hcomp, (avgStart_eq_start_of_eq sol.toSchedule hcomp sol.toLPSolution
      (ipSolution_x_eq_ite sol)).symm, (Schedule.isFeasible_iff).mpr fun t ↦ ?_⟩
  by_cases ht0 : t = 0; · subst ht0; simp
  by_cases ht : t ≤ Tbar
  · have hmem := sol.mem_le t (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ht0, ht⟩)
    rw [lpSum_eq_memAt_of_eq sol.toSchedule hcomp sol.x (ipSolution_x_eq_ite sol) t] at hmem
    exact_mod_cast hmem
  · rw [Schedule.memAt_def, Finset.sum_eq_zero fun i _ ↦ ?_]; · exact Nat.zero_le _
    have hc := hcomp i; rw [Schedule.completionTime_apply] at hc
    simp [show ¬ (sol.toSchedule.start i < t ∧ t ≤ sol.toSchedule.start i + (I.req i).o) by omega]

/-- Exact equivalence between `Optimal-IP` solutions (`IPSolution I Tbar`) and feasible schedules
completing within horizon `Tbar`. -/
theorem ipSolution_iff_schedule (I : Instance) (Tbar : ℕ) (v : ℝ) :
    (∃ sol : IPSolution I Tbar, sol.obj = v) ↔
    (∃ sched : Schedule I, sched.IsFeasible ∧
      (∀ i : Fin I.n, sched.completionTime i ≤ Tbar) ∧ (sched.tel : ℝ) = v) :=
  ⟨fun ⟨sol, h⟩ ↦ let s := sol.toSchedule_spec; ⟨sol.toSchedule, s.2.2, s.1, h ▸ s.2.1⟩,
   fun ⟨sched, hfeas, hcomp, h⟩ ↦ ⟨sched.toIPSolution hfeas hcomp,
     h ▸ sched.toIPSolution_obj hfeas hcomp⟩⟩

/-- Left-shift optimality bound: every optimal feasible schedule has no idle gaps before any
request completes, so every completion time is at most $\sum_j o_j$. -/
theorem optSchedule_completionTime_le_sum_o {I : Instance} {sched : Schedule I}
    (hfeas : sched.IsFeasible) (hopt : sched.tel = I.optTel) (i : Fin I.n) :
    sched.completionTime i ≤ ∑ j : Fin I.n, (I.req j).o := by
  have hfeas' := (Schedule.isFeasible_iff).mp hfeas; simp only [Schedule.memAt_def] at hfeas'
  have hno_idle : ∀ t ∈ Finset.Icc 1 (sched.completionTime i),
      ∃ j : Fin I.n, sched.start j < t ∧ t ≤ sched.start j + (I.req j).o := fun t ht ↦ by
    rw [Finset.mem_Icc, Schedule.completionTime_apply] at ht
    by_cases hsi : sched.start i < t; · exact ⟨i, hsi, ht.2⟩
    by_contra hidle; push Not at hidle
    let s' : Schedule I := ⟨fun j ↦ if t ≤ sched.start j then sched.start j - 1 else sched.start j⟩
    have hfn : s'.IsFeasible := (Schedule.isFeasible_iff).mpr fun u ↦ by
      rw [Schedule.memAt_def]; by_cases hu : u < t
      · exact (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [s']; split_ifs <;> omega)).trans (hfeas' u)
      · exact (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [s']; by_cases h1 : t ≤ sched.start j
          · split_ifs <;> omega
          · have hdone := hidle j (not_le.mp h1); split_ifs <;> omega)).trans (hfeas' (u + 1))
    have hlt : s'.tel < sched.tel := by
      rw [Schedule.tel_def, Schedule.tel_def]
      exact Finset.sum_lt_sum (fun j _ ↦ by
        simp only [Schedule.completionTime_apply, s']; split_ifs <;> omega)
        ⟨i, Finset.mem_univ i, by
          simp only [Schedule.completionTime_apply, s']; split_ifs <;> omega⟩
    have := I.optTel_le_tel s' hfn; omega
  have hsub : Finset.Icc 1 (sched.completionTime i) ⊆ Finset.univ.biUnion fun j : Fin I.n ↦
      Finset.Icc (sched.start j + 1) (sched.start j + (I.req j).o) := fun t ht ↦ by
    obtain ⟨j, hj1, hj2⟩ := hno_idle t ht
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_Icc.mpr ⟨by omega, hj2⟩⟩
  calc sched.completionTime i
      = (Finset.Icc 1 (sched.completionTime i)).card := by simp [Nat.card_Icc]
    _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ j : Fin I.n, (I.req j).o := Finset.sum_congr rfl fun _ _ ↦ by simp [Nat.card_Icc]

/-- Lemma 5 (`extensionappend.tex:5-7`, Sufficient completion horizon): every valid instance admits
an optimal feasible schedule whose makespan is at most $\sum_{i=1}^n o_i$. -/
theorem exists_optSchedule_completionTime_le_sum_o {I : Instance} (hI : I.IsValid) :
    ∃ sched : Schedule I, sched.IsFeasible ∧ sched.tel = I.optTel ∧
      ∀ i : Fin I.n, sched.completionTime i ≤ ∑ j : Fin I.n, (I.req j).o :=
  let ⟨sched, hfeas, hopt⟩ := I.exists_optSchedule hI
  ⟨sched, hfeas, hopt, optSchedule_completionTime_le_sum_o hfeas hopt⟩

/-- Optimal value of `Optimal-IP` as the infimum of `sol.obj` over all `IPSolution I Tbar`. -/
noncomputable def Instance.optimalIPOpt (I : Instance) (Tbar : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ sol : IPSolution I Tbar, sol.obj = v}

/-- Optimal value of `Relaxed-LP` as the infimum of `sol.obj` over all feasible
`LPSolution I Tbar`. -/
noncomputable def Instance.relaxedLPOpt (I : Instance) (Tbar : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ sol : LPSolution I Tbar, sol.obj = v}

private lemma bddBelow_lpObj (I : Instance) (Tbar : ℕ) :
    BddBelow {v : ℝ | ∃ sol : LPSolution I Tbar, sol.obj = v} :=
  ⟨0, fun _ ⟨sol, h⟩ ↦ h ▸ le_trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    sol.sum_o_le_obj⟩

/-- Lemma 5 (`extensionappend.tex:5-7`, `Extension.tex:30`): for any valid instance `I` and
horizon `Tbar ≥ ∑ i, o_i`, `Optimal-IP` attains `I.optTel` and `I.optimalIPOpt Tbar = I.optTel`.
-/
theorem Instance.optimalIP_eq_optTel {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (hT : ∑ i : Fin I.n, (I.req i).o ≤ Tbar) :
    (∃ sol : IPSolution I Tbar, sol.obj = (I.optTel : ℝ)) ∧
    I.optimalIPOpt Tbar = (I.optTel : ℝ) := by
  obtain ⟨sched, hfeas, htel, hcomp⟩ := exists_optSchedule_completionTime_le_sum_o hI
  have hcompT : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar := fun i ↦ (hcomp i).trans hT
  have hsol : ∃ sol : IPSolution I Tbar, sol.obj = (I.optTel : ℝ) :=
    ⟨sched.toIPSolution hfeas hcompT, by rw [sched.toIPSolution_obj hfeas hcompT, htel]⟩
  have hsub : {v : ℝ | ∃ sol : IPSolution I Tbar, sol.obj = v} ⊆
      {v : ℝ | ∃ sol : LPSolution I Tbar, sol.obj = v} := fun _ ⟨sol, h⟩ ↦ ⟨sol.toLPSolution, h⟩
  refine ⟨hsol, le_antisymm (csInf_le ((bddBelow_lpObj I Tbar).mono hsub) hsol)
    (le_csInf ⟨(I.optTel : ℝ), hsol⟩ fun v ⟨sol, hv⟩ ↦ ?_)⟩
  obtain ⟨_, hobj, hfeas'⟩ := sol.toSchedule_spec
  rw [← hv, ← hobj]; exact_mod_cast I.optTel_le_tel sol.toSchedule hfeas'

/-- LP relaxation inequality (`Extension.tex:30`): for `Tbar ≥ ∑ i, o_i`,
`I.relaxedLPOpt Tbar ≤ I.optimalIPOpt Tbar`. -/
theorem Instance.relaxedLP_le_optimalIP {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (hT : ∑ i : Fin I.n, (I.req i).o ≤ Tbar) :
    I.relaxedLPOpt Tbar ≤ I.optimalIPOpt Tbar :=
  csInf_le_csInf (bddBelow_lpObj I Tbar) ⟨(I.optTel : ℝ), (I.optimalIP_eq_optTel hI hT).1⟩
    fun _ ⟨sol, h⟩ ↦ ⟨sol.toLPSolution, h⟩

/-- `Relaxed-LP` is a valid lower bound on the TEL of any feasible schedule completing by `Tbar`. -/
theorem Instance.relaxedLP_le_tel {I : Instance} {Tbar : ℕ} (sched : Schedule I)
    (hfeas : sched.IsFeasible) (hcomp : ∀ i : Fin I.n, sched.completionTime i ≤ Tbar) :
    I.relaxedLPOpt Tbar ≤ (sched.tel : ℝ) :=
  csInf_le (bddBelow_lpObj I Tbar)
    ⟨(sched.toIPSolution hfeas hcomp).toLPSolution, sched.toIPSolution_obj hfeas hcomp⟩

/-- Relaxation lower bound: for any valid instance `I` and time horizon `Tbar ≥ ∑ i, o_i`, the
optimal `Relaxed-LP` value is a valid lower bound on `I.optTel`. -/
theorem Instance.relaxedLP_le_optTel {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (hT : ∑ i : Fin I.n, (I.req i).o ≤ Tbar) : I.relaxedLPOpt Tbar ≤ (I.optTel : ℝ) := by
  rw [← (I.optimalIP_eq_optTel hI hT).2]; exact I.relaxedLP_le_optimalIP hI hT

/-- Consistency memory-time area bound (`extensionappend.tex:162-175`): for any feasible schedule
and duplicate-free list `L` of all `Fin I.n` sorted by nondecreasing `reqWork (I.req ·)`,
`((∑ j, (n - j) * v_(j)) / M) ≤ sched.tel`. -/
theorem schedule_tel_ge_area_bound {I : Instance} (hI : I.IsValid) {sched : Schedule I}
    (hfeas : sched.IsFeasible) {L : List (Fin I.n)} (hnd : L.Nodup)
    (hcov : ∀ i : Fin I.n, i ∈ L)
    (hsort : L.Pairwise (fun a b ↦ reqWork (I.req a) ≤ reqWork (I.req b))) :
    (∑ j : Fin L.length,
      ((I.n - j.1 : ℕ) : ℝ) * (reqWork (I.req (L[j.1]'j.2)) : ℝ)) / (I.M : ℝ) ≤
      (sched.tel : ℝ) := by
  have hMpos : (0 : ℝ) < I.M := Nat.cast_pos.mpr (Instance.isValid_iff.mp hI).1
  set C := sortByKey sched.completionTime Finset.univ; have hCnd : C.Nodup := sortByKey_nodup _ _
  have hCperm : C.Perm (Finset.univ : Finset (Fin I.n)).toList :=
    (List.perm_ext_iff_of_nodup hCnd (Finset.nodup_toList _)).mpr fun i ↦ by simp [C]
  have hLlen : L.length = I.n := by simpa using ((List.perm_ext_iff_of_nodup hnd
    (Finset.nodup_toList (Finset.univ : Finset (Fin I.n)))).mpr fun i ↦ by simp [hcov i]).length_eq
  have hClen : C.length = I.n := by simpa using hCperm.length_eq
  have hLpw := List.pairwise_iff_getElem.mp hsort
  have hCpw := List.pairwise_iff_getElem.mp (sortByKey_pairwise sched.completionTime Finset.univ)
  have htake : ∀ (X : List (Fin I.n)) (k : ℕ), k < X.length → ∀ x ∈ (X.take (k + 1)).toFinset,
      ∃ j ≤ k, ∃ hj : j < X.length, X[j]'hj = x := fun X k hk x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    have : j < k + 1 := by simpa [List.length_take_of_le (by omega : k + 1 ≤ X.length)] using hj
    exact ⟨j, Nat.lt_succ_iff.mp this, by omega, by rw [List.getElem_take]⟩
  let v : ℕ → ℕ := fun j ↦ if h : j < L.length then reqWork (I.req (L[j]'h)) else 0
  have hstep : ∀ k (hk : k < I.n),
      ∑ j ∈ Finset.range (k + 1), v j ≤ I.M * sched.completionTime (C[k]'(hClen.symm ▸ hk)) := by
    intro k hk; have hkL : k < L.length := hLlen.symm ▸ hk; have hkC : k < C.length :=
      hClen.symm ▸ hk
    let B := (L.take (k + 1)).toFinset; let A := (C.take (k + 1)).toFinset
    have hBA : ∑ b ∈ B, reqWork (I.req b) ≤ ∑ a ∈ A, reqWork (I.req a) :=
      sum_le_sum_of_card_eq_of_le B A (fun i ↦ reqWork (I.req i)) (reqWork (I.req (L[k]'hkL)))
        (by rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd),
          List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hCnd),
          List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
        (fun b hb ↦ by
          obtain ⟨j, hj, hjL, rfl⟩ := htake L k hkL b (Finset.mem_sdiff.mp hb).1
          exact hj.eq_or_lt.elim (· ▸ le_rfl) (hLpw j k hjL hkL))
        (fun a ha ↦ by
          have haB : a ∉ L.take (k + 1) :=
            fun h ↦ (Finset.mem_sdiff.mp ha).2 (List.mem_toFinset.mpr h)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((List.mem_append.mp
            (List.take_append_drop (k + 1) L ▸ hcov a)).resolve_left haB)
          rw [List.getElem_drop]; rw [List.length_drop] at hj
          exact hLpw k (k + 1 + j) hkL (by omega) (by omega))
    have hA_le : ∑ a ∈ A, reqWork (I.req a) ≤ I.M * sched.completionTime (C[k]'hkC) :=
      sum_reqWork_le_M_mul_of_completion_le hfeas fun a ha ↦ by
        obtain ⟨j, hj, hjC, rfl⟩ := htake C k hkC a ha
        exact hj.eq_or_lt.elim (· ▸ le_rfl) (hCpw j k hjC hkC)
    have hB_eq : ∑ b ∈ B, reqWork (I.req b) = ∑ j ∈ Finset.range (k + 1), v j := by
      rw [List.sum_toFinset _ ((List.take_sublist _ _).nodup hnd),
        ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
      congr 1; exact List.ext_getElem (by rw [List.length_map, List.length_take_of_le (by omega),
        List.length_ofFn]) fun j hj _ ↦ by
          rw [List.length_map, List.length_take_of_le (by omega)] at hj
          rw [List.getElem_map, List.getElem_take, List.getElem_ofFn]; dsimp only [v]
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hB_eq ▸ hBA.trans hA_le
  have hsum_nat :
      ∑ j : Fin L.length, (I.n - j.1) * reqWork (I.req (L[j.1]'j.2)) ≤ I.M * sched.tel := by
    have hLsum : ∑ k ∈ Finset.range I.n, ∑ j ∈ Finset.range (k + 1), v j =
        ∑ j : Fin L.length, (I.n - j.1) * reqWork (I.req (L[j.1]'j.2)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ (by
        have := Finset.mem_range.mp hk; rw [← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range]; omega :
        ∑ j ∈ Finset.range (k + 1), v j = ∑ j ∈ Finset.range I.n, if j ≤ k then v j else 0),
        Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ (by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, show (Finset.range I.n).filter
            (j ≤ ·) = Finset.Ico j I.n from by ext k; simp only [Finset.mem_filter,
              Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico] :
          ∑ k ∈ Finset.range I.n, (if j ≤ k then v j else 0) = (I.n - j) * v j),
        congrArg Finset.range hLlen.symm, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2]
    have hRsum : (∑ k ∈ Finset.range I.n,
        I.M * if h : k < C.length then sched.completionTime (C[k]'h) else 0) = I.M * sched.tel := by
      rw [← Finset.mul_sum]; congr 1
      rw [show (∑ k ∈ Finset.range I.n, if h : k < C.length then sched.completionTime (C[k]'h)
          else 0) = (C.map sched.completionTime).sum from by
        rw [congrArg Finset.range hClen.symm, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
        congr 1; exact List.ext_getElem (by rw [List.length_ofFn, List.length_map]) fun k hk _ ↦ by
          rw [List.length_ofFn] at hk
          rw [List.getElem_ofFn, List.getElem_map, dite_eq_left_of_eq_true (eq_true hk)],
        (hCperm.map sched.completionTime).sum_eq,
        ← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset (Fin I.n)))]
      simp [Schedule.tel_def]
    rw [← hLsum, ← hRsum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k < I.n := Finset.mem_range.mp hk
    have hkc : k < C.length := hClen.symm ▸ hkm
    simpa [hkc] using hstep k hkm
  rw [div_le_iff₀ hMpos]; exact_mod_cast (by simpa [mul_comm] using hsum_nat :
    ∑ j : Fin L.length, (I.n - j.1) * reqWork (I.req (L[j.1]'j.2)) ≤ sched.tel * I.M)

/-- Priority ordering of `Sorted-LP` (`algorithm_sortLP`): sort requests by nondecreasing $y_i$. -/
noncomputable def Instance.sortedLPOrder (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : List (Fin I.n) := sortByKey sol.avgStart Finset.univ

/-- `Sorted-LP` schedule (`algorithm_sortLP`): Phase 2 execution along `I.sortedLPOrder sol`. -/
noncomputable def Instance.sortedLPSchedule (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : Schedule I := I.phase2Schedule (I.sortedLPOrder sol)

/-- `Sorted-LP` always produces a feasible schedule on any valid instance. -/
theorem Instance.sortedLPSchedule_isFeasible {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : (I.sortedLPSchedule sol).IsFeasible :=
  I.phase2Schedule_isFeasible hI (sortByKey_nodup _ _)
    fun i ↦ (mem_sortByKey _ _ i).mpr (Finset.mem_univ i)

/-- Greedy initial peak-sum batch from `R` in ascending `sol.avgStart` order. -/
noncomputable def Instance.lpSwapInitBatch (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) (R : Finset (Fin I.n)) : Finset (Fin I.n) :=
  greedyPeakSumPackAux I ∅ (sortByKey sol.avgStart R)

/-- Single batch formed by `LP-Swap` (`extensionappend.tex:53-57`, `\label{algorithm_LPswap}`). -/
noncomputable def Instance.lpSwapNextBatch (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) (R : Finset (Fin I.n)) : Finset (Fin I.n) :=
  I.localSwapSearchOn R (I.lpSwapInitBatch sol R)

private lemma lpSwapNextBatch_props {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (sol : LPSolution I Tbar) {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    (I.lpSwapNextBatch sol R).Nonempty ∧ I.lpSwapNextBatch sol R ⊆ R ∧
    I.IsPeakSumFeasible (I.lpSwapNextBatch sol R) := by
  have hsub : I.lpSwapInitBatch sol R ⊆ R := greedyPeakSumPackAux_subset I
    (Finset.empty_subset R) fun r hr ↦ (mem_sortByKey sol.avgStart R r).mp hr
  have hfeas : I.IsPeakSumFeasible (I.lpSwapInitBatch sol R) :=
    greedyPeakSumPackAux_isPeakSumFeasible I (by simp [Instance.isPeakSumFeasible_iff]) _
  have hne : (I.lpSwapInitBatch sol R).Nonempty := greedyPeakSumPackAux_empty_nonempty hI
    fun hnil ↦ let ⟨r, hr⟩ := hR; List.not_mem_nil (hnil ▸ (mem_sortByKey sol.avgStart R r).mpr hr)
  have hsp := I.localSwapSearchOn_spec R (I.lpSwapInitBatch sol R) hsub hfeas
  exact ⟨Finset.card_pos.mp (hsp.2.1 ▸ hne.card_pos), hsp.1, hsp.2.2.1⟩

/-- Recursive Phase 1 batch decomposition of `LP-Swap` (`extensionappend.tex:51-61`,
`\label{algorithm_LPswap}`). -/
noncomputable def Instance.lpSwapPhase1Aux (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) (R : Finset (Fin I.n)) : List (Finset (Fin I.n)) :=
  batchSeqAux (I.lpSwapNextBatch sol) R

/-- Complete Phase 1 batch sequence of `LP-Swap`. -/
noncomputable def Instance.lpSwapPhase1 (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : List (Finset (Fin I.n)) := I.lpSwapPhase1Aux sol Finset.univ

/-- Request ordering produced by `LP-Swap` (each batch sorted by nondecreasing $o_i$). -/
noncomputable def Instance.lpSwapOrder (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : List (Fin I.n) := (I.lpSwapPhase1 sol).flatMap I.sortBatchByOutput

/-- Complete `LP-Swap` schedule (`algorithm_LPswap`): Phase 2 along `I.lpSwapOrder sol`. -/
noncomputable def Instance.lpSwapSchedule (I : Instance) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : Schedule I := I.phase2Schedule (I.lpSwapOrder sol)

/-- `LP-Swap` always produces a feasible schedule on any valid instance. -/
theorem Instance.lpSwapSchedule_isFeasible {I : Instance} (hI : I.IsValid) {Tbar : ℕ}
    (sol : LPSolution I Tbar) : (I.lpSwapSchedule sol).IsFeasible := by
  obtain ⟨hU, hD, _⟩ := batchSeqAux_spec (I.lpSwapNextBatch sol)
    (fun hR ↦ let h := lpSwapNextBatch_props hI sol hR; ⟨h.1, h.2.1⟩) Finset.univ
  refine I.phase2Schedule_isFeasible hI (List.nodup_flatMap.mpr ⟨fun X _ ↦
    I.sortBatchByOutput_nodup X, hD.imp fun {X Y} hd a ha hb ↦ Finset.disjoint_left.mp hd
      ((I.mem_sortBatchByOutput X a).mp ha) ((I.mem_sortBatchByOutput Y a).mp hb)⟩) fun i ↦ ?_
  obtain ⟨X, hX, hiX⟩ := (mem_batchSuffixUnion_iff _ 0 i).mp (show i ∈
    batchSuffixUnion (I.lpSwapPhase1Aux sol Finset.univ) 0 by
      rw [batchSuffixUnion_def, List.drop_zero, Instance.lpSwapPhase1Aux, hU]
      exact Finset.mem_univ i)
  exact List.mem_flatMap.mpr
    ⟨X, by simpa [Instance.lpSwapPhase1] using hX, (I.mem_sortBatchByOutput X i).mpr hiX⟩

/-! ### Non-Vacuity Intended-Domain Witness -/

/-- Concrete 3-request intended-domain witness jointly instantiating `Instance.IsValid`,
`exactDPBatch`, `localSwapSearch`, `quantileGreedySelect`, `PredictionBounds` with
$0 < \gamma < 1$, a genuinely fractional `LPSolution` (`0 < x < 1`), `relaxedLP_le_optTel`,
`sortedLPSchedule`, and `lpSwapSchedule`. -/
theorem algorithms_and_lp_nonvacuity_witness :
    let I : Instance := ⟨3, ![⟨1, 2⟩, ⟨2, 3⟩, ⟨4, 1⟩], 7⟩
    I.IsValid ∧ 0 < I.n ∧
    I.exactDPBatch.Nonempty ∧ I.IsPeakSumFeasible I.exactDPBatch ∧
    I.localSwapSearch.Nonempty ∧ I.IsPeakSumFeasible I.localSwapSearch ∧
    (I.quantileGreedySelect 5 2).Nonempty ∧ I.IsPeakSumFeasible (I.quantileGreedySelect 5 2) ∧
    (∃ P : PredictionBounds I, 0 < P.gamma ∧ P.gamma < 1 ∧
      P.lowerInstance.IsValid ∧ P.upperInstance.IsValid) ∧
    (∃ sol : LPSolution I 6, (∃ i t, 0 < sol.x i t ∧ sol.x i t < 1) ∧
      (I.sortedLPSchedule sol).IsFeasible ∧ (I.lpSwapSchedule sol).IsFeasible ∧
      I.relaxedLPOpt 6 ≤ (I.optTel : ℝ)) := by
  let I : Instance := ⟨3, ![⟨1, 2⟩, ⟨2, 3⟩, ⟨4, 1⟩], 7⟩
  have hI : I.IsValid :=
    (Instance.isValid_iff).mpr ⟨by simp [I], fun i ↦ by fin_cases i <;> simp [I]⟩
  have hn : 0 < I.n := Nat.zero_lt_succ 2
  have hdp := I.exactDPBatch_spec hI hn; have hls := I.localSwapSearch_spec hI hn
  let P : PredictionBounds I :=
    { l := ![1, 2, 1], u := ![3, 4, 2], l_pos := fun i ↦ by fin_cases i <;> simp
      l_le_o := fun i ↦ by fin_cases i <;> simp [I], o_le_u := fun i ↦ by fin_cases i <;> simp [I]
      upper_peak_le := fun i ↦ by fin_cases i <;> simp [I] }
  have hPgam_lt : P.gamma < 1 := by
    rw [PredictionBounds.gamma, dite_eq_left_of_eq_true (eq_true ⟨⟨0, hn⟩, Finset.mem_univ _⟩)]
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun i ↦ (P.l i : ℝ) / (P.u i : ℝ))
      (Finset.mem_univ (⟨0, hn⟩ : Fin I.n))) (by simp [P]; norm_num)
  have hsum_o : ∑ i : Fin I.n, (I.req i).o ≤ 6 := by simp [I, Fin.sum_univ_three]
  have hle : ∀ {Q : Prop} [Decidable Q] {a b : ℕ}, (Q → a ≤ b) → (if Q then a else 0) ≤ b :=
    fun {Q} _ _ _ h ↦ by
      by_cases q : Q
      · exact (le_of_eq (ite_eq_left_iff.mpr fun c ↦ absurd q c)).trans (h q)
      · exact (le_of_eq (ite_eq_right_iff.mpr fun c ↦ absurd c q)).trans (Nat.zero_le _)
  have h3 : ∀ {P₁ P₂ P₃ : Prop} [Decidable P₁] [Decidable P₂] [Decidable P₃]
      {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}, (P₁ → a₁ ≤ b₁) → (P₂ → a₂ ≤ b₂) → (P₃ → a₃ ≤ b₃) →
      b₁ + b₂ + b₃ ≤ 7 →
      (if P₁ then a₁ else 0) + (if P₂ then a₂ else 0) + (if P₃ then a₃ else 0) ≤ 7 :=
    fun h1 h2 h3 hb ↦ (add_le_add (add_le_add (hle h1) (hle h2)) (hle h3)).trans hb
  let sA : Schedule I := ⟨![0, 2, 5]⟩; let sB : Schedule I := ⟨![0, 3, 2]⟩
  have hsA : sA.IsFeasible := (Schedule.isFeasible_iff).mpr fun t ↦ by
    simp only [sA, I, Schedule.memAt_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rcases (by omega : t ≤ 2 ∨ (2 < t ∧ t ≤ 5) ∨ 5 < t) with ht | ht | ht
    · exact h3 (b₁ := 3) (b₂ := 0) (b₃ := 0) (by omega) (by omega) (by omega) (by decide)
    · exact h3 (b₁ := 0) (b₂ := 5) (b₃ := 0) (by omega) (by omega) (by omega) (by decide)
    · exact h3 (b₁ := 0) (b₂ := 0) (b₃ := 5) (by omega) (by omega) (by omega) (by decide)
  have hsB : sB.IsFeasible := (Schedule.isFeasible_iff).mpr fun t ↦ by
    simp only [sB, I, Schedule.memAt_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rcases (by omega : t ≤ 2 ∨ t = 3 ∨ 3 < t) with ht | ht | ht
    · exact h3 (b₁ := 3) (b₂ := 0) (b₃ := 0) (by omega) (by omega) (by omega) (by decide)
    · exact h3 (b₁ := 0) (b₂ := 0) (b₃ := 5) (by omega) (by omega) (by omega) (by decide)
    · exact h3 (b₁ := 0) (b₂ := 5) (b₃ := 0) (by omega) (by omega) (by omega) (by decide)
  let ipA : IPSolution I 6 := sA.toIPSolution hsA
    (fun i ↦ by fin_cases i <;> simp [Schedule.completionTime_def, sA, I])
  let ipB : IPSolution I 6 := sB.toIPSolution hsB
    (fun i ↦ by fin_cases i <;> simp [Schedule.completionTime_def, sB, I])
  let sol : LPSolution I 6 :=
    { x := fun i t ↦ (1 / 2 : ℝ) * ipA.x i t + (1 / 2 : ℝ) * ipB.x i t
      nonneg := fun i t ↦ by have := ipA.nonneg i t; have := ipB.nonneg i t; linarith
      sum_one := fun i ↦ by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ipA.sum_one, ipB.sum_one]
        norm_num
      mem_le := fun t ht ↦ by
        let w : (∀ i : Fin I.n, I.allowedStarts 6 i → ℝ) → ∀ i, I.allowedStarts 6 i → ℝ :=
          fun x i k ↦ if k.1 < t ∧ t ≤ k.1 + (I.req i).o then
            (((I.req i).s + (t - k.1) : ℕ) : ℝ) * x i k else 0
        have hlin : (∑ i, ∑ k, w (fun i t ↦ (1 / 2 : ℝ) * ipA.x i t + (1 / 2 : ℝ) * ipB.x i t)
            i k) = (1 / 2 : ℝ) * (∑ i, ∑ k, w ipA.x i k) +
              (1 / 2 : ℝ) * (∑ i, ∑ k, w ipB.x i k) := by
          simp_rw [w, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        dsimp only [w] at hlin; rw [hlin]
        exact (add_le_add (mul_le_mul_of_nonneg_left (ipA.mem_le t ht) (by norm_num))
          (mul_le_mul_of_nonneg_left (ipB.mem_le t ht) (by norm_num))).trans (by norm_num) }
  let i1 : Fin I.n := (1 : Fin 3)
  have hmem2 : (2 : ℕ) ∈ I.allowedStarts 6 i1 := (I.mem_allowedStarts_iff 6 i1 2).mpr
    (by simp only [I, i1, Matrix.cons_val_one, Matrix.cons_val_zero]; decide)
  have hfrac : 0 < sol.x i1 ⟨2, hmem2⟩ ∧ sol.x i1 ⟨2, hmem2⟩ < 1 := by
    rw [show sol.x i1 ⟨2, hmem2⟩ = 1 / 2 from by simp only [sol, ipA, ipB, sA, sB,
      Schedule.toIPSolution, i1, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]; norm_num]
    norm_num
  exact ⟨hI, hn, hdp.1, hdp.2.1, hls.1, hls.2.1,
    I.quantileGreedySelect_nonempty hI hn 5 2, I.quantileGreedySelect_isPeakSumFeasible 5 2,
    ⟨P, P.gamma_pos_le_one.1, hPgam_lt, P.lowerInstance_isValid hI, P.upperInstance_isValid hI⟩,
    ⟨sol, ⟨i1, ⟨2, hmem2⟩, hfrac⟩, I.sortedLPSchedule_isFeasible hI sol,
      I.lpSwapSchedule_isFeasible hI sol, I.relaxedLP_le_optTel hI hsum_o⟩⟩

end Papers.arxiv_2508_06133
