module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10698.Reductions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Moving Knife Algorithm and 20-WMMS Theorem (`arXiv:2510.10698`, Section 4)

This module formalizes the Layered Moving Knife algorithm and its analysis from Section 4
(`sec:constant`) of `arXiv:2510.10698`:

* **Lemma `lemma:3` (`lemma_chore_cost_bound`)**: if `m - s ≥ (∑_{j > minp} w_j) / w_{minp}`, then
  every remaining chore `b_r` (`r < s`) costs at most `w_{minp}` to every agent.
* **Lemma `lemma:4` (`lemma_half_removal`)**: after `c / 2` removals from the copy multiset `P'`,
  either all chores are assigned or every remaining chore costs at most `w_{minp'}` to every agent
  still present in `P'`. Moreover, if the remaining queue weight below `minp` is strictly smaller
  than `∑_{j ≥ minp} w_j`, all chores are assigned by the `c / 2`-th removal.
* **Algorithm `algorithm:layered` (`layeredMovingKnife`)**: the full multi-round Layered Moving
  Knife algorithm, proved to yield a complete `10`-`WMMS` assignment on normalized sorted
  entitlement-divisible instances.
* **Theorem `theorem:main` (`theorem_main`)**: every instance of the asymmetric indivisible chore
  division problem admits a `20`-`WMMS` assignment. Consequently `bestApprox w ≤ 20` and
  `bestApprox w` is unconditionally attained (`exists_bestApprox_wmms`).
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Helper ranges on chores and agents -/

/-- Half-open range of chores `{ g : Fin m | l ≤ g.val ∧ g.val < r }`. -/
def choreRange (m l r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g : Fin m ↦ l ≤ g.val ∧ g.val < r

theorem mem_choreRange {m l r : ℕ} {g : Fin m} :
    g ∈ choreRange m l r ↔ l ≤ g.val ∧ g.val < r := by
  simp [choreRange]

theorem choreRange_empty_of_le {m l r : ℕ} (h : r ≤ l) : choreRange m l r = ∅ := by
  ext g
  simp only [mem_choreRange, Finset.notMem_empty, iff_false]
  omega

theorem choreRange_singleton {m s : ℕ} (hs0 : 0 < s) (hsm : s ≤ m) :
    choreRange m (s - 1) s = {⟨s - 1, by omega⟩} := by
  ext g
  simp only [mem_choreRange, Finset.mem_singleton, Fin.ext_iff]
  omega

theorem choreRange_union {m a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    choreRange m a b ∪ choreRange m b c = choreRange m a c := by
  ext g
  simp only [Finset.mem_union, mem_choreRange]
  omega

theorem choreRange_disjoint {m a b c d : ℕ} (hbc : b ≤ c) :
    Disjoint (choreRange m a b) (choreRange m c d) := by
  refine Finset.disjoint_left.2 fun g hg1 hg2 ↦ ?_
  rw [mem_choreRange] at hg1 hg2
  omega

theorem choreRange_card {m l r : ℕ} (hlr : l ≤ r) (hrm : r ≤ m) :
    (choreRange m l r).card = r - l := by
  have heq : choreRange m l r =
      (Finset.range (r - l)).attach.image
        (fun x ↦ (⟨l + x.1, by have := Finset.mem_range.1 x.2; omega⟩ : Fin m)) := by
    ext g
    simp only [mem_choreRange, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨g.val - l, Finset.mem_range.2 (by omega), Fin.ext (by dsimp; omega)⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := Finset.mem_range.1 hx
      dsimp
      omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Subtype.ext (by
      have := congrArg Fin.val hxy
      dsimp at this
      omega)

/-- Agents strictly above `k : Fin n`. -/
def agentsAbove {n : ℕ} (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ k < j

/-- Agents in the half-open index interval `[lo, hi)`. -/
def agentsIco (n lo hi : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ lo ≤ j.val ∧ j.val < hi

theorem mem_agentsAbove {n : ℕ} {k j : Fin n} : j ∈ agentsAbove k ↔ k < j := by
  simp [agentsAbove]

theorem mem_agentsIco {n lo hi : ℕ} {j : Fin n} :
    j ∈ agentsIco n lo hi ↔ lo ≤ j.val ∧ j.val < hi := by
  simp [agentsIco]

/-! ### Lemma `lemma:3`: Bound on remaining chore costs from Safety Measure 2 -/

/-- **Lemma `lemma:3`** (`arXiv:2510.10698`): under sorted entitlements, sorted chores, and
`WMMS_i = w_i` for all `i`, if `m - s ≥ (∑_{j > minp} w_j) / w_{minp}` with `1 ≤ s ≤ m`, then
every agent `i` has cost at most `w_{minp}` for the `s`-th chore (index `s - 1` in `Fin m`), and
hence for all remaining chores `g` with `g.val < s`. -/
theorem lemma_chore_cost_bound {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i)
    (minp : Fin n) {s : ℕ} (hs0 : 0 < s) (hsm : s ≤ m)
    (hsafe2 : (∑ j ∈ agentsAbove minp, w.val j) / w.val minp ≤ (m - s : ℝ))
    (i : Fin n) :
    V.weight i ⟨s - 1, by omega⟩ ≤ w.val minp := by
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hAcomp, hAb⟩ := exists_isComplete_bundleVal_le_wmms w V i
  have hAle : ∀ j : Fin n, V.bundleVal i (A.bundle j) ≤ w.val j := by
    intro j
    have h := hAb j
    rw [hwmms i] at h
    have hcancel : w.val i * (w.val j / w.val i) = w.val j := mul_div_cancel₀ _ (w.ne_zero i)
    rwa [hcancel] at h
  -- Every chore `g` with `s - 1 ≤ g.val` has `V.weight i g > w.val minp`.
  have hheavy : ∀ g ∈ choreRange m (s - 1) m, w.val minp < V.weight i g := by
    intro g hg
    rw [mem_choreRange] at hg
    exact lt_of_lt_of_le hgt ((isSortedChores_iff.1 hV_sort) i hg.1)
  -- None of these chores can belong to `A.bundle j` for `j ≤ minp`, so they all lie in
  -- `⋃_{j > minp} A.bundle j`.
  have hsub : choreRange m (s - 1) m ⊆ (agentsAbove minp).biUnion A.bundle := by
    intro g hg
    obtain ⟨j, hj⟩ := hAcomp g
    refine Finset.mem_biUnion.2 ⟨j, ?_, hj⟩
    rw [mem_agentsAbove]
    by_contra hnotlt
    have hle : j ≤ minp := le_of_not_gt hnotlt
    have hwj : w.val j ≤ w.val minp := (Entitlements.isSorted_iff.1 hw_sort) hle
    have h1 : V.weight i g ≤ V.bundleVal i (A.bundle j) := by
      rw [← V.bundleVal_singleton i g]
      exact bundleVal_mono V i (Finset.singleton_subset_iff.2 hj)
    have h2 : w.val minp < V.weight i g := hheavy g hg
    have h3 : V.bundleVal i (A.bundle j) ≤ w.val j := hAle j
    linarith
  -- Compare total cost of `choreRange m (s - 1) m` against `∑_{j > minp} w.val j`.
  have hcard : (choreRange m (s - 1) m).card = m - s + 1 := by
    rw [choreRange_card (by omega) le_rfl]
    omega
  have hne : (choreRange m (s - 1) m).Nonempty :=
    Finset.card_pos.1 (by omega)
  have hsum_gt : ((m - s + 1 : ℕ) : ℝ) * w.val minp <
      V.bundleVal i (choreRange m (s - 1) m) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne hheavy
    simpa [AdditiveValuation.bundleVal, hcard] using hlt
  have hsum_le : V.bundleVal i (choreRange m (s - 1) m) ≤ ∑ j ∈ agentsAbove minp, w.val j := by
    calc
      V.bundleVal i (choreRange m (s - 1) m)
          ≤ V.bundleVal i ((agentsAbove minp).biUnion A.bundle) := bundleVal_mono V i hsub
      _ = ∑ j ∈ agentsAbove minp, V.bundleVal i (A.bundle j) :=
          bundleVal_biUnion V i _ _ (fun a _ b _ hab ↦ A.pairwiseDisjoint hab)
      _ ≤ ∑ j ∈ agentsAbove minp, w.val j := Finset.sum_le_sum fun j _ ↦ hAle j
  have hsafe2' : ∑ j ∈ agentsAbove minp, w.val j ≤ (m - s : ℝ) * w.val minp :=
    (div_le_iff₀ (w.pos minp)).1 hsafe2
  have hcast : ((m - s + 1 : ℕ) : ℝ) = (m - s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsm, Nat.cast_one]
  rw [hcast, add_mul, one_mul] at hsum_gt
  have hpos : 0 < w.val minp := w.pos minp
  linarith

/-- Corollary of Lemma `lemma:3`: every remaining chore `g` (`g.val < s`) costs at most
`w_{minp}` to every agent `i`. -/
theorem lemma_chore_cost_bound_all {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i)
    (minp : Fin n) {s : ℕ} (hsm : s ≤ m)
    (hsafe2 : (∑ j ∈ agentsAbove minp, w.val j) / w.val minp ≤ (m - s : ℝ))
    (i : Fin n) {g : Fin m} (hg : g.val < s) :
    V.weight i g ≤ w.val minp := by
  have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hg
  have hle := lemma_chore_cost_bound hw_sort hV_sort hwmms minp hs0 hsm hsafe2 i
  have hgle : g ≤ ⟨s - 1, by omega⟩ := Nat.le_sub_one_of_lt hg
  exact ((isSortedChores_iff.1 hV_sort) i hgle).trans hle

/-! ### Next-round boundary `minp'` -/

/-- Candidate indices `i < minp` such that `∑_{i ≤ j < minp} w_j ≥ ∑_{j ≥ minp} w_j`. -/
noncomputable def nextMinpCandidates {n : ℕ} (w : Entitlements n) (minp : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    i < minp ∧ ∑ j ∈ agentsIco n minp.val n, w.val j ≤ ∑ j ∈ agentsIco n i.val minp.val, w.val j

/-- Next-round lower boundary `minp'` of the active agent block `P`: the largest `i < minp` with
`∑_{i ≤ j < minp} w_j ≥ ∑_{j ≥ minp} w_j`, or `0` (final round) if no such `i` exists. -/
noncomputable def nextMinp {n : ℕ} (w : Entitlements n) (minp : Fin n) : Fin n := by
  classical
  exact if h : (nextMinpCandidates w minp).Nonempty then
    (nextMinpCandidates w minp).max' h
  else
    ⟨0, w.n_pos⟩

/-- In the non-final case (when `nextMinpCandidates` is nonempty), `minp' < minp` and the new
active block `[minp', minp)` has total weight at least `∑_{j ≥ minp} w_j`. -/
theorem nextMinp_spec_of_nonempty {n : ℕ} (w : Entitlements n) (minp : Fin n)
    (h : (nextMinpCandidates w minp).Nonempty) :
    nextMinp w minp < minp ∧
      ∑ j ∈ agentsIco n minp.val n, w.val j ≤
        ∑ j ∈ agentsIco n (nextMinp w minp).val minp.val, w.val j := by
  classical
  have hmem : nextMinp w minp ∈ nextMinpCandidates w minp := by
    simp only [nextMinp, dite_eq_left h]
    exact Finset.max'_mem _ h
  simp only [nextMinpCandidates, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

/-- In the final-round case (when `nextMinpCandidates` is empty), the total weight of all agents
strictly below `minp` is strictly less than `∑_{j ≥ minp} w_j`, hence
`1 = ∑_j w_j < 2 * ∑_{j ≥ minp} w_j`. -/
theorem total_lt_two_mul_ge_of_empty {n : ℕ} (w : Entitlements n) (minp : Fin n)
    (h : ¬ (nextMinpCandidates w minp).Nonempty) :
    (1 : ℝ) < 2 * ∑ j ∈ agentsIco n minp.val n, w.val j := by
  classical
  have hlt : ∑ j ∈ agentsIco n 0 minp.val, w.val j < ∑ j ∈ agentsIco n minp.val n, w.val j := by
    by_cases hm0 : minp.val = 0
    · have hemp : agentsIco n 0 minp.val = ∅ := by
        ext j
        simp [mem_agentsIco, hm0]
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_pos (fun j _ ↦ w.pos j)
        ⟨minp, mem_agentsIco.2 ⟨le_rfl, minp.isLt⟩⟩
    · have h0lt : (⟨0, w.n_pos⟩ : Fin n) < minp := Nat.pos_of_ne_zero hm0
      have hnotmem : (⟨0, w.n_pos⟩ : Fin n) ∉ nextMinpCandidates w minp :=
        fun hm ↦ h ⟨_, hm⟩
      simp only [nextMinpCandidates, Finset.mem_filter, Finset.mem_univ, true_and, h0lt,
        not_le] at hnotmem
      exact hnotmem
  have hsplit : ∑ j ∈ agentsIco n 0 minp.val, w.val j +
      ∑ j ∈ agentsIco n minp.val n, w.val j = 1 := by
    rw [← Finset.sum_union]
    · have huniv : agentsIco n 0 minp.val ∪ agentsIco n minp.val n = Finset.univ := by
        ext j
        simp only [Finset.mem_union, mem_agentsIco, Finset.mem_univ, iff_true]
        omega
      rw [huniv, w.sum_eq_one]
    · refine Finset.disjoint_left.2 fun j hj1 hj2 ↦ ?_
      rw [mem_agentsIco] at hj1 hj2
      omega
  linarith

/-- Key inequality on `nextMinp`: for every `minp`,
`∑_{j > nextMinp w minp} w_j < 2 * ∑_{j ≥ minp} w_j`. -/
theorem sum_agentsAbove_nextMinp_lt {n : ℕ} (w : Entitlements n) (minp : Fin n) :
    ∑ j ∈ agentsAbove (nextMinp w minp), w.val j <
      2 * ∑ j ∈ agentsIco n minp.val n, w.val j := by
  classical
  by_cases hne : (nextMinpCandidates w minp).Nonempty
  · obtain ⟨hlt, _⟩ := nextMinp_spec_of_nonempty w minp hne
    have hdisj : Disjoint (agentsIco n ((nextMinp w minp).val + 1) minp.val)
        (agentsIco n minp.val n) := by
      refine Finset.disjoint_left.2 fun j hj1 hj2 ↦ ?_
      rw [mem_agentsIco] at hj1 hj2
      omega
    have hunion : agentsAbove (nextMinp w minp) =
        agentsIco n ((nextMinp w minp).val + 1) minp.val ∪ agentsIco n minp.val n := by
      ext j
      simp only [mem_agentsAbove, Finset.mem_union, mem_agentsIco, Fin.lt_def]
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hmid : ∑ j ∈ agentsIco n ((nextMinp w minp).val + 1) minp.val, w.val j <
        ∑ j ∈ agentsIco n minp.val n, w.val j := by
      by_cases hsucc : (nextMinp w minp).val + 1 < minp.val
      · let i₁ : Fin n := ⟨(nextMinp w minp).val + 1, lt_trans hsucc minp.isLt⟩
        have hi₁_lt : i₁ < minp := hsucc
        have hi₁_not : i₁ ∉ nextMinpCandidates w minp := by
          intro hmem
          have hle : i₁ ≤ (nextMinpCandidates w minp).max' hne := Finset.le_max' _ _ hmem
          have hmax_eq : (nextMinpCandidates w minp).max' hne = nextMinp w minp := by
            simp [nextMinp, dite_eq_left hne]
          rw [hmax_eq] at hle
          have : (nextMinp w minp).val + 1 ≤ (nextMinp w minp).val := hle
          omega
        simp only [nextMinpCandidates, Finset.mem_filter, Finset.mem_univ, true_and, hi₁_lt,
          not_le] at hi₁_not
        exact hi₁_not
      · have hemp : agentsIco n ((nextMinp w minp).val + 1) minp.val = ∅ := by
          ext j
          simp only [mem_agentsIco, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty]
        exact Finset.sum_pos (fun j _ ↦ w.pos j)
          ⟨minp, mem_agentsIco.2 ⟨le_rfl, minp.isLt⟩⟩
    linarith
  · have htot := total_lt_two_mul_ge_of_empty w minp hne
    have hle : ∑ j ∈ agentsAbove (nextMinp w minp), w.val j ≤ 1 := by
      calc
        ∑ j ∈ agentsAbove (nextMinp w minp), w.val j ≤ ∑ j : Fin n, w.val j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ w.nonneg j
        _ = 1 := w.sum_eq_one
    linarith

/-! ### Moving-knife single round (multiset `P'` and Lemma `lemma:4`) -/

/-- Exact integer ratio `k_j = w_j / w_{minp}` for `minp ≤ j` under sorted divisible entitlements.
-/
noncomputable def copyRatio {n : ℕ} {w : Entitlements n} (hw_sort : w.IsSorted)
    (hw_div : w.IsDivisible) (minp j : Fin n) : ℕ :=
  if h : minp ≤ j then
    Classical.choose (Entitlements.exists_nat_ratio_of_sorted_divisible hw_sort hw_div h)
  else 0

private theorem copyRatio_spec {n : ℕ} {w : Entitlements n} (hw_sort : w.IsSorted)
    (hw_div : w.IsDivisible) {minp j : Fin n} (h : minp ≤ j) :
    0 < copyRatio hw_sort hw_div minp j ∧
      (copyRatio hw_sort hw_div minp j : ℝ) * w.val minp = w.val j := by
  have hspec :=
    Classical.choose_spec (Entitlements.exists_nat_ratio_of_sorted_divisible hw_sort hw_div h)
  have heq : copyRatio hw_sort hw_div minp j =
      Classical.choose (Entitlements.exists_nat_ratio_of_sorted_divisible hw_sort hw_div h) :=
    dite_eq_left h
  rw [heq]
  refine ⟨hspec.1, ?_⟩
  exact ((div_eq_iff (w.ne_zero minp)).1 hspec.2).symm

/-- State of the moving-knife inner loop during one round for active block `P = [minp, hi)`. -/
structure RoundState (n m : ℕ) where
  /-- Remaining unassigned chore prefix count `s` (`0 ≤ s ≤ m`). -/
  rem : ℕ
  /-- Remaining copies of each agent in `P'`. -/
  mult : Fin n → ℕ
  /-- Bundles assigned to agents so far within this round (subsets of `[rem, s_init)`). -/
  bundle : Fin n → Finset (Fin m)

/-- One moving-knife removal step inside a round: when `0 < st.rem` and `∃ i, 0 < st.mult i`,
decrease `l` from `st.rem - 1` down to the smallest `l < st.rem` for which some agent `i` in `P'`
values `choreRange m l st.rem` at most `5 * w_{minp}`, assign that interval to `i`, and decrement
`st.mult i`. -/
noncomputable def knifeStep {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (minp : Fin n) (st : RoundState n m) : RoundState n m := by
  classical
  exact
    if hcond : 0 < st.rem ∧
        ∃ l : ℕ, l < st.rem ∧
          ∃ i : Fin n, 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp
    then
      let l := Nat.find hcond.2
      have hl_spec := Nat.find_spec hcond.2
      let i := Classical.choose hl_spec.2
      { rem := l
        mult := Function.update st.mult i (st.mult i - 1)
        bundle := Function.update st.bundle i (st.bundle i ∪ choreRange m l st.rem) }
    else
      st

/-- Result of running `t` moving-knife steps from an initial round state. -/
noncomputable def knifeRun {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (minp : Fin n) (st₀ : RoundState n m) : ℕ → RoundState n m
  | 0 => st₀
  | t + 1 => knifeStep w V minp (knifeRun w V minp st₀ t)

/-- Properties of a single active `knifeStep` when `0 < st.rem`, some agent remains in `P'`, and
every remaining chore costs at most `w_{minp}` to every agent. -/
private theorem knifeStep_spec {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    {minp : Fin n} {st : RoundState n m}
    (hs0 : 0 < st.rem) (hsm : st.rem ≤ m)
    (hne : ∃ i : Fin n, 0 < st.mult i)
    (hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < st.rem → V.weight i g ≤ w.val minp) :
    let st' := knifeStep w V minp st
    ∃ i : Fin n,
      st'.rem < st.rem ∧
      0 < st.mult i ∧
      st'.mult = Function.update st.mult i (st.mult i - 1) ∧
      st'.bundle = Function.update st.bundle i (st.bundle i ∪ choreRange m st'.rem st.rem) ∧
      V.bundleVal i (choreRange m st'.rem st.rem) ≤ 5 * w.val minp ∧
      (0 < st'.rem → ∀ k : Fin n, 0 < st.mult k →
        4 * w.val minp < V.bundleVal k (choreRange m st'.rem st.rem)) := by
  classical
  have hex : ∃ l : ℕ, l < st.rem ∧
      ∃ i : Fin n, 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp := by
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨st.rem - 1, Nat.sub_lt hs0 Nat.one_pos, i₀, hi₀, ?_⟩
    rw [choreRange_singleton hs0 hsm, V.bundleVal_singleton]
    have h1 := hcost i₀ ⟨st.rem - 1, by omega⟩ (by dsimp; omega)
    have hpos : 0 < w.val minp := w.pos minp
    linarith
  have hcond : 0 < st.rem ∧
      ∃ l : ℕ, l < st.rem ∧
        ∃ i : Fin n, 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp :=
    ⟨hs0, hex⟩
  let l := Nat.find hex
  have hl_spec : l < st.rem ∧
      ∃ i : Fin n, 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp :=
    Nat.find_spec hex
  let i := Classical.choose hl_spec.2
  have hi_spec : 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp :=
    Classical.choose_spec hl_spec.2
  have hstep_eq : knifeStep w V minp st =
      { rem := l
        mult := Function.update st.mult i (st.mult i - 1)
        bundle := Function.update st.bundle i (st.bundle i ∪ choreRange m l st.rem) } := by
    simp only [knifeStep, dite_eq_left hcond]
    rfl
  refine ⟨i, ?_, hi_spec.1, ?_, ?_, ?_, ?_⟩
  · simpa only [hstep_eq] using hl_spec.1
  · simp only [hstep_eq]
  · simp only [hstep_eq]
  · simpa only [hstep_eq] using hi_spec.2
  · intro hlpos k hk
    have hlpos' : 0 < l := by simpa only [hstep_eq] using hlpos
    have hmin := Nat.find_min hex (Nat.sub_lt hlpos' Nat.one_pos)
    push Not at hmin
    have hgt5 : 5 * w.val minp < V.bundleVal k (choreRange m (l - 1) st.rem) :=
      hmin (by omega) k hk
    have hunion : choreRange m (l - 1) st.rem =
        choreRange m (l - 1) l ∪ choreRange m l st.rem :=
      (choreRange_union (by omega) hl_spec.1.le).symm
    have hdisj : Disjoint (choreRange m (l - 1) l) (choreRange m l st.rem) :=
      choreRange_disjoint le_rfl
    rw [hunion, bundleVal_union_of_disjoint V k hdisj,
      choreRange_singleton hlpos' (by omega), V.bundleVal_singleton] at hgt5
    have hitem : V.weight k ⟨l - 1, by omega⟩ ≤ w.val minp :=
      hcost k ⟨l - 1, by omega⟩ (by dsimp; omega)
    have hgt4 : 4 * w.val minp < V.bundleVal k (choreRange m l st.rem) := by linarith
    simpa only [hstep_eq] using hgt4

/-- When `st.rem = 0`, `knifeStep` leaves `st` unchanged. -/
private theorem knifeStep_of_rem_zero {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (minp : Fin n) {st : RoundState n m} (h0 : st.rem = 0) :
    knifeStep w V minp st = st := by
  classical
  have hnot : ¬ (0 < st.rem ∧
      ∃ l : ℕ, l < st.rem ∧
        ∃ i : Fin n, 0 < st.mult i ∧ V.bundleVal i (choreRange m l st.rem) ≤ 5 * w.val minp) := by
    omega
  simp [knifeStep, dite_eq_right hnot]

/-- Initial round state for active block `P = [minp, hi)` starting at chore prefix `s₀`. -/
noncomputable def initRoundState {n m : ℕ} {w : Entitlements n} (hw_sort : w.IsSorted)
    (hw_div : w.IsDivisible) (minp : Fin n) (hi s₀ : ℕ) : RoundState n m where
  rem := s₀
  mult i := if i ∈ agentsIco n minp.val hi then 2 * copyRatio hw_sort hw_div minp i else 0
  bundle _ := ∅

/-- Half of the initial size `c` of `P'`: `halfC = ∑_{i ∈ P} w_i / w_{minp}`. -/
noncomputable def roundHalfC {n : ℕ} {w : Entitlements n} (hw_sort : w.IsSorted)
    (hw_div : w.IsDivisible) (minp : Fin n) (hi : ℕ) : ℕ :=
  ∑ i ∈ agentsIco n minp.val hi, copyRatio hw_sort hw_div minp i

private theorem roundHalfC_mul_minp {n : ℕ} {w : Entitlements n} (hw_sort : w.IsSorted)
    (hw_div : w.IsDivisible) (minp : Fin n) (hi : ℕ) :
    (roundHalfC hw_sort hw_div minp hi : ℝ) * w.val minp =
      ∑ i ∈ agentsIco n minp.val hi, w.val i := by
  simp only [roundHalfC, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hiP ↦ ?_
  have hle : minp ≤ i := (mem_agentsIco.1 hiP).1
  exact (copyRatio_spec hw_sort hw_div hle).2

/-- Basic step-by-step invariants preserved by `knifeRun` for all `t ≤ 2 * halfC`. -/
private theorem knifeRun_invariants {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible)
    (minp : Fin n) {hi s₀ : ℕ} (hs₀m : s₀ ≤ m)
    (hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < s₀ → V.weight i g ≤ w.val minp) :
    let st₀ := initRoundState hw_sort hw_div minp hi s₀
    let halfC := roundHalfC hw_sort hw_div minp hi
    ∀ t ≤ 2 * halfC,
      let st := knifeRun w V minp st₀ t
      st.rem ≤ s₀ ∧
      (∀ i : Fin n, st.mult i ≤ st₀.mult i) ∧
      (0 < st.rem → ∑ i : Fin n, st.mult i = 2 * halfC - t) ∧
      (∀ i j : Fin n, i ≠ j → Disjoint (st.bundle i) (st.bundle j)) ∧
      (Finset.univ.biUnion st.bundle = choreRange m st.rem s₀) ∧
      (∀ i : Fin n, i ∉ agentsIco n minp.val hi → st.bundle i = ∅) ∧
      (∀ i : Fin n, V.bundleVal i (st.bundle i) ≤
        ((st₀.mult i - st.mult i : ℕ) : ℝ) * (5 * w.val minp)) := by
  intro st₀ halfC t ht
  induction t with
  | zero =>
    have hsum0 : ∑ i : Fin n, st₀.mult i = 2 * halfC := by
      simp only [st₀, initRoundState, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← Finset.mul_sum]
      rfl
    simp only [knifeRun]
    refine ⟨le_rfl, fun _ ↦ le_rfl, fun _ ↦ by simpa using hsum0,
      fun _ _ _ ↦ Finset.disjoint_empty_left _, ?_, fun _ _ ↦ rfl, fun i ↦ ?_⟩
    · ext g
      simp [st₀, initRoundState, choreRange_empty_of_le le_rfl]
    · simp [st₀, initRoundState]
  | succ t ih =>
    obtain ⟨hrem_le, hmult_le, hsum_mult, hdisj, hunion, hzero_out, hcost_bun⟩ :=
      ih (Nat.le_of_succ_le ht)
    let st := knifeRun w V minp st₀ t
    change st.rem ≤ s₀ at hrem_le
    change ∀ i, st.mult i ≤ st₀.mult i at hmult_le
    change 0 < st.rem → ∑ i, st.mult i = 2 * halfC - t at hsum_mult
    change ∀ i j, i ≠ j → Disjoint (st.bundle i) (st.bundle j) at hdisj
    change Finset.univ.biUnion st.bundle = choreRange m st.rem s₀ at hunion
    change ∀ i, i ∉ agentsIco n minp.val hi → st.bundle i = ∅ at hzero_out
    change ∀ i, V.bundleVal i (st.bundle i) ≤
      ((st₀.mult i - st.mult i : ℕ) : ℝ) * (5 * w.val minp) at hcost_bun
    by_cases hrem0 : st.rem = 0
    · have hst' : knifeRun w V minp st₀ (t + 1) = st := by
        change knifeStep w V minp st = st
        exact knifeStep_of_rem_zero w V minp hrem0
      rw [hst']
      exact ⟨hrem_le, hmult_le, fun hpos ↦ by omega, hdisj, hunion, hzero_out, hcost_bun⟩
    · have hspos : 0 < st.rem := Nat.pos_of_ne_zero hrem0
      have hsum_pos : 0 < ∑ i : Fin n, st.mult i := by
        rw [hsum_mult hspos]
        omega
      have hne : ∃ i : Fin n, 0 < st.mult i := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin n, st.mult i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
        omega
      have hcost_st : ∀ i : Fin n, ∀ g : Fin m, g.val < st.rem → V.weight i g ≤ w.val minp :=
        fun i g hg ↦ hcost i g (lt_of_lt_of_le hg hrem_le)
      obtain ⟨i₀, hlt, hi₀_pos, hmult_eq, hbun_eq, hbun_cost, _⟩ :=
        knifeStep_spec hspos (hrem_le.trans hs₀m) hne hcost_st
      let st' := knifeStep w V minp st
      change st'.rem < st.rem at hlt
      change st'.mult = Function.update st.mult i₀ (st.mult i₀ - 1) at hmult_eq
      change st'.bundle = Function.update st.bundle i₀ (st.bundle i₀ ∪ choreRange m st'.rem st.rem)
        at hbun_eq
      change V.bundleVal i₀ (choreRange m st'.rem st.rem) ≤ 5 * w.val minp at hbun_cost
      have hdisj_new : ∀ j : Fin n, Disjoint (st.bundle j) (choreRange m st'.rem st.rem) := by
        intro j
        have hsub : st.bundle j ⊆ choreRange m st.rem s₀ := by
          rw [← hunion]
          exact Finset.subset_biUnion_of_mem st.bundle (Finset.mem_univ j)
        exact (choreRange_disjoint le_rfl).symm.mono_left hsub
      change st'.rem ≤ s₀ ∧
        (∀ i : Fin n, st'.mult i ≤ st₀.mult i) ∧
        (0 < st'.rem → ∑ i : Fin n, st'.mult i = 2 * halfC - (t + 1)) ∧
        (∀ i j : Fin n, i ≠ j → Disjoint (st'.bundle i) (st'.bundle j)) ∧
        (Finset.univ.biUnion st'.bundle = choreRange m st'.rem s₀) ∧
        (∀ i : Fin n, i ∉ agentsIco n minp.val hi → st'.bundle i = ∅) ∧
        (∀ i : Fin n, V.bundleVal i (st'.bundle i) ≤
          ((st₀.mult i - st'.mult i : ℕ) : ℝ) * (5 * w.val minp))
      refine ⟨hlt.le.trans hrem_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hmult_eq]
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          exact (Nat.sub_le _ _).trans (hmult_le i)
        · simp only [Function.update_of_ne hi]
          exact hmult_le i
      · intro _
        have hsum_upd : ∑ i : Fin n, st'.mult i + 1 = ∑ i : Fin n, st.mult i := by
          rw [hmult_eq]
          have h1 := Finset.add_sum_erase Finset.univ (Function.update st.mult i₀ (st.mult i₀ - 1))
            (Finset.mem_univ i₀)
          have h2 := Finset.add_sum_erase Finset.univ st.mult (Finset.mem_univ i₀)
          have hrest : ∑ x ∈ Finset.univ.erase i₀,
              Function.update st.mult i₀ (st.mult i₀ - 1) x =
              ∑ x ∈ Finset.univ.erase i₀, st.mult x :=
            Finset.sum_congr rfl fun x hx ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [Function.update_self, hrest] at h1
          omega
        have hprev := hsum_mult hspos
        omega
      · intro a b hab
        rw [hbun_eq]
        by_cases ha : a = i₀ <;> by_cases hb : b = i₀
        · exact (hab (ha.trans hb.symm)).elim
        · subst ha
          simp only [Function.update_self, Function.update_of_ne hb]
          exact Finset.disjoint_union_left.2 ⟨hdisj a b hab, (hdisj_new b).symm⟩
        · subst hb
          simp only [Function.update_of_ne ha, Function.update_self]
          exact Finset.disjoint_union_right.2 ⟨hdisj a b hab, hdisj_new a⟩
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
          exact hdisj a b hab
      · ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_choreRange]
        constructor
        · rintro ⟨j, hj⟩
          rw [hbun_eq] at hj
          by_cases hj0 : j = i₀
          · subst hj0
            simp only [Function.update_self, Finset.mem_union, mem_choreRange] at hj
            rcases hj with hjold | hjnew
            · have hgmem : g ∈ choreRange m st.rem s₀ := by
                rw [← hunion]
                exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hjold⟩
              rw [mem_choreRange] at hgmem
              omega
            · omega
          · simp only [Function.update_of_ne hj0] at hj
            have hgmem : g ∈ choreRange m st.rem s₀ := by
              rw [← hunion]
              exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hj⟩
            rw [mem_choreRange] at hgmem
            omega
        · intro ⟨h1, h2⟩
          by_cases hlt_rem : g.val < st.rem
          · refine ⟨i₀, ?_⟩
            rw [hbun_eq]
            simp only [Function.update_self, Finset.mem_union, mem_choreRange]
            exact Or.inr ⟨h1, hlt_rem⟩
          · have hgmem : g ∈ Finset.univ.biUnion st.bundle := by
              rw [hunion, mem_choreRange]
              omega
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hgmem
            refine ⟨j, ?_⟩
            rw [hbun_eq]
            by_cases hj0 : j = i₀
            · subst hj0
              simp only [Function.update_self, Finset.mem_union]
              exact Or.inl hj
            · simp only [Function.update_of_ne hj0]
              exact hj
      · intro i hi_not
        rw [hbun_eq]
        have hi_ne : i ≠ i₀ := by
          intro heq
          subst heq
          have hle0 := hmult_le i
          have h0 : st₀.mult i = 0 := by
            simp [st₀, initRoundState, ite_eq_right hi_not]
          omega
        simp only [Function.update_of_ne hi_ne]
        exact hzero_out i hi_not
      · intro i
        rw [hbun_eq, hmult_eq]
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          rw [bundleVal_union_of_disjoint V i (hdisj_new i)]
          have hdiff : ((st₀.mult i - (st.mult i - 1) : ℕ) : ℝ) =
              ((st₀.mult i - st.mult i : ℕ) : ℝ) + 1 := by
            have hle := hmult_le i
            have : st₀.mult i - (st.mult i - 1) = st₀.mult i - st.mult i + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [hdiff]
          have hprev := hcost_bun i
          linarith
        · simp only [Function.update_of_ne hi]
          exact hcost_bun i

/-- Helper: during the first `t` steps (`t ≤ 2 * halfC`), if `0 < (knifeRun ... t).rem`, then
every agent `k` still in `P'` after `t` steps assigns total cost strictly greater than
`t * (4 * w_{minp})` to the chores removed in those `t` steps `choreRange m st_t.rem s₀`. -/
private theorem removed_cost_gt_of_active {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible)
    (minp : Fin n) {hi s₀ : ℕ} (hs₀m : s₀ ≤ m)
    (hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < s₀ → V.weight i g ≤ w.val minp)
    {t : ℕ} (ht : t ≤ 2 * roundHalfC hw_sort hw_div minp hi)
    (hrem_pos : 0 < (knifeRun w V minp (initRoundState hw_sort hw_div minp hi s₀) t).rem)
    {k : Fin n}
    (hk : 0 < (knifeRun w V minp (initRoundState hw_sort hw_div minp hi s₀) t).mult k) :
    (t : ℝ) * (4 * w.val minp) ≤
      V.bundleVal k (choreRange m
        (knifeRun w V minp (initRoundState hw_sort hw_div minp hi s₀) t).rem s₀) ∧
    (0 < t → (t : ℝ) * (4 * w.val minp) <
      V.bundleVal k (choreRange m
        (knifeRun w V minp (initRoundState hw_sort hw_div minp hi s₀) t).rem s₀)) := by
  let st₀ : RoundState n m := initRoundState hw_sort hw_div minp hi s₀
  induction t with
  | zero =>
    simp [knifeRun, initRoundState, choreRange_empty_of_le le_rfl]
  | succ t ih =>
    have hinv_t := knifeRun_invariants hw_sort hw_div minp hs₀m hcost t (Nat.le_of_succ_le ht)
    let st := knifeRun w V minp st₀ t
    have hspos : 0 < st.rem := by
      by_contra h0
      have hz : st.rem = 0 := Nat.eq_zero_of_not_pos h0
      have hst' : knifeRun w V minp st₀ (t + 1) = st := knifeStep_of_rem_zero w V minp hz
      rw [hst'] at hrem_pos
      omega
    have hsum_pos : 0 < ∑ i : Fin n, st.mult i := by
      rw [hinv_t.2.2.1 hspos]
      omega
    have hne : ∃ i : Fin n, 0 < st.mult i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, st.mult i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    have hcost_st : ∀ i : Fin n, ∀ g : Fin m, g.val < st.rem → V.weight i g ≤ w.val minp :=
      fun i g hg ↦ hcost i g (lt_of_lt_of_le hg hinv_t.1)
    obtain ⟨i₀, hlt, _, hmult_eq, _, _, hgt4⟩ :=
      knifeStep_spec hspos (hinv_t.1.trans hs₀m) hne hcost_st
    have hk_prev : 0 < st.mult k := by
      have : (knifeStep w V minp st).mult k ≤ st.mult k := by
        rw [hmult_eq]
        by_cases hki : k = i₀
        · subst hki; simp
        · simp [Function.update_of_ne hki]
      exact lt_of_lt_of_le hk this
    have hstep_gt : 4 * w.val minp < V.bundleVal k
        (choreRange m (knifeStep w V minp st).rem st.rem) :=
      hgt4 hrem_pos k hk_prev
    have hunion : choreRange m (knifeStep w V minp st).rem s₀ =
        choreRange m (knifeStep w V minp st).rem st.rem ∪ choreRange m st.rem s₀ :=
      (choreRange_union hlt.le hinv_t.1).symm
    have hdisj : Disjoint (choreRange m (knifeStep w V minp st).rem st.rem)
        (choreRange m st.rem s₀) :=
      choreRange_disjoint le_rfl
    have hprev := (ih (Nat.le_of_succ_le ht) hspos hk_prev).1
    have hval : V.bundleVal k (choreRange m (knifeStep w V minp st).rem s₀) =
        V.bundleVal k (choreRange m (knifeStep w V minp st).rem st.rem) +
        V.bundleVal k (choreRange m st.rem s₀) := by
      rw [hunion, bundleVal_union_of_disjoint V k hdisj]
    have hstrict : ((t + 1 : ℕ) : ℝ) * (4 * w.val minp) <
        V.bundleVal k (choreRange m (knifeStep w V minp st).rem s₀) := by
      rw [hval, Nat.cast_add, Nat.cast_one]
      linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- **Lemma `lemma:4`** (`arXiv:2510.10698`): after removing `c / 2` agent copies from `P'` in a
round satisfying Safety Measures 1 and 2, either all chores are assigned (`s_mid = 0`) or every
remaining chore costs at most `w_{minp'}` to every agent still present in `P'`. Moreover, if the
queue below `minp` has total weight strictly smaller than `∑_{j ≥ minp} w_j` (the final round),
then all chores are assigned by the `c / 2`-th removal (`s_mid = 0`). -/
theorem lemma_half_removal {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i)
    (minp : Fin n) {hi s₀ : ℕ} (hminp_hi : minp.val < hi) (hs₀m : s₀ ≤ m)
    (hsafe1 : ∑ j ∈ agentsIco n hi n, w.val j ≤ ∑ j ∈ agentsIco n minp.val hi, w.val j)
    (hsafe2 : (∑ j ∈ agentsAbove minp, w.val j) / w.val minp ≤ (m - s₀ : ℝ)) :
    let st₀ := initRoundState hw_sort hw_div minp hi s₀
    let halfC := roundHalfC hw_sort hw_div minp hi
    let stMid := knifeRun w V minp st₀ halfC
    (¬ (nextMinpCandidates w minp).Nonempty → stMid.rem = 0) ∧
    (0 < stMid.rem → ∀ i : Fin n, 0 < stMid.mult i → ∀ g : Fin m, g.val < stMid.rem →
      V.weight i g ≤ w.val (nextMinp w minp)) := by
  intro st₀ halfC stMid
  have hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < s₀ → V.weight i g ≤ w.val minp :=
    fun i g hg ↦ lemma_chore_cost_bound_all hw_sort hV_sort hwmms minp hs₀m hsafe2 i hg
  have hhalf_pos : 0 < halfC := by
    have hmem : minp ∈ agentsIco n minp.val hi := mem_agentsIco.2 ⟨le_rfl, hminp_hi⟩
    have hpos_m : 0 < copyRatio hw_sort hw_div minp minp :=
      (copyRatio_spec hw_sort hw_div le_rfl).1
    exact lt_of_lt_of_le hpos_m
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) hmem)
  have hhalf_le : halfC ≤ 2 * halfC := by omega
  have hP_union_D : ∑ j ∈ agentsIco n minp.val n, w.val j =
      ∑ j ∈ agentsIco n minp.val hi, w.val j + ∑ j ∈ agentsIco n hi n, w.val j := by
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, mem_agentsIco]
      omega
    · refine Finset.disjoint_left.2 fun j hj1 hj2 ↦ ?_
      rw [mem_agentsIco] at hj1 hj2
      omega
  have h4P_ge : 2 * ∑ j ∈ agentsIco n minp.val n, w.val j ≤
      (halfC : ℝ) * (4 * w.val minp) := by
    have hmul := roundHalfC_mul_minp hw_sort hw_div minp hi
    linarith
  have hmid_cost : ∀ (hpos : 0 < stMid.rem) (i : Fin n) (hi_mult : 0 < stMid.mult i),
      2 * ∑ j ∈ agentsIco n minp.val n, w.val j <
        V.bundleVal i (choreRange m stMid.rem s₀) := by
    intro hpos i hi_mult
    have hgt := (removed_cost_gt_of_active hw_sort hw_div minp hs₀m hcost hhalf_le hpos hi_mult).2
      hhalf_pos
    exact lt_of_le_of_lt h4P_ge hgt
  constructor
  · intro hempty
    by_contra hrem_ne
    have hpos : 0 < stMid.rem := Nat.pos_of_ne_zero hrem_ne
    have hinv := knifeRun_invariants hw_sort hw_div minp hs₀m hcost halfC hhalf_le
    have hsum_pos : 0 < ∑ i : Fin n, stMid.mult i := by
      rw [hinv.2.2.1 hpos]
      omega
    have ⟨i, hi_mult⟩ : ∃ i : Fin n, 0 < stMid.mult i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, stMid.mult i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    have h1 := hmid_cost hpos i hi_mult
    have h2 := total_lt_two_mul_ge_of_empty w minp hempty
    have h3 : V.bundleVal i (choreRange m stMid.rem s₀) ≤ V.bundleVal i Finset.univ :=
      bundleVal_mono V i (Finset.subset_univ _)
    have h4 : V.bundleVal i Finset.univ ≤ 1 := bundleVal_univ_le_one_of_wmms_eq (hwmms i)
    linarith
  · intro hpos i hi_mult g hg
    have h1 := hmid_cost hpos i hi_mult
    have h2 := sum_agentsAbove_nextMinp_lt w minp
    have hgt_above : ∑ j ∈ agentsAbove (nextMinp w minp), w.val j <
        V.bundleVal i (choreRange m stMid.rem s₀) := lt_trans h2 h1
    obtain ⟨A, hAcomp, hAb⟩ := exists_isComplete_bundleVal_le_wmms w V i
    have hAle : ∀ j : Fin n, V.bundleVal i (A.bundle j) ≤ w.val j := by
      intro j
      have h := hAb j
      rw [hwmms i] at h
      have hcancel : w.val i * (w.val j / w.val i) = w.val j := mul_div_cancel₀ _ (w.ne_zero i)
      rwa [hcancel] at h
    -- Not all removed chores in `choreRange m stMid.rem s₀` can lie in `⋃_{j > minp'} A.bundle j`.
    have hex : ∃ c ∈ choreRange m stMid.rem s₀,
        ∃ j : Fin n, j ≤ nextMinp w minp ∧ c ∈ A.bundle j := by
      by_contra hall
      push Not at hall
      have hsub : choreRange m stMid.rem s₀ ⊆ (agentsAbove (nextMinp w minp)).biUnion A.bundle := by
        intro c hc
        obtain ⟨j, hj⟩ := hAcomp c
        refine Finset.mem_biUnion.2 ⟨j, ?_, hj⟩
        rw [mem_agentsAbove]
        by_contra hle
        exact hall c hc j (le_of_not_gt hle) hj
      have hle_sum : V.bundleVal i (choreRange m stMid.rem s₀) ≤
          ∑ j ∈ agentsAbove (nextMinp w minp), w.val j := by
        calc
          V.bundleVal i (choreRange m stMid.rem s₀)
              ≤ V.bundleVal i ((agentsAbove (nextMinp w minp)).biUnion A.bundle) :=
                bundleVal_mono V i hsub
          _ = ∑ j ∈ agentsAbove (nextMinp w minp), V.bundleVal i (A.bundle j) :=
              bundleVal_biUnion V i _ _ (fun a _ b _ hab ↦ A.pairwiseDisjoint hab)
          _ ≤ ∑ j ∈ agentsAbove (nextMinp w minp), w.val j :=
              Finset.sum_le_sum fun j _ ↦ hAle j
      linarith
    obtain ⟨c, hc, j, hjle, hcA⟩ := hex
    have hgc : g ≤ c := le_of_lt (Fin.lt_def.2 (lt_of_lt_of_le hg (mem_choreRange.1 hc).1))
    calc
      V.weight i g ≤ V.weight i c := (isSortedChores_iff.1 hV_sort) i hgc
      _ = V.bundleVal i {c} := (V.bundleVal_singleton i c).symm
      _ ≤ V.bundleVal i (A.bundle j) := bundleVal_mono V i (Finset.singleton_subset_iff.2 hcA)
      _ ≤ w.val j := hAle j
      _ ≤ w.val (nextMinp w minp) := (Entitlements.isSorted_iff.1 hw_sort) hjle

/-- Second-half chore count bound (lines 338–344 of `main.tex`): after running the full `2 * halfC`
steps of a round, either all chores are assigned (`s_end = 0`) or Safety Measure 2 holds for
`nextMinp w minp` at `s_end`. -/
private theorem round_end_safe2 {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i)
    (minp : Fin n) {hi s₀ : ℕ} (hminp_hi : minp.val < hi) (hs₀m : s₀ ≤ m)
    (hsafe1 : ∑ j ∈ agentsIco n hi n, w.val j ≤ ∑ j ∈ agentsIco n minp.val hi, w.val j)
    (hsafe2 : (∑ j ∈ agentsAbove minp, w.val j) / w.val minp ≤ (m - s₀ : ℝ)) :
    let st₀ := initRoundState hw_sort hw_div minp hi s₀
    let halfC := roundHalfC hw_sort hw_div minp hi
    let stEnd := knifeRun w V minp st₀ (2 * halfC)
    stEnd.rem = 0 ∨
      ((nextMinpCandidates w minp).Nonempty ∧
        (∑ j ∈ agentsAbove (nextMinp w minp), w.val j) / w.val (nextMinp w minp) ≤
          (m - stEnd.rem : ℝ)) := by
  intro st₀ halfC stEnd
  by_cases hend0 : stEnd.rem = 0
  · exact Or.inl hend0
  · right
    have hend_pos : 0 < stEnd.rem := Nat.pos_of_ne_zero hend0
    have hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < s₀ → V.weight i g ≤ w.val minp :=
      fun i g hg ↦ lemma_chore_cost_bound_all hw_sort hV_sort hwmms minp hs₀m hsafe2 i hg
    have hlemma4 := lemma_half_removal hw_sort hw_div hV_sort hwmms minp hminp_hi hs₀m
      hsafe1 hsafe2
    -- Monotonicity of `rem` and `mult` across steps in the second half.
    have hrem_mono : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → t₂ ≤ 2 * halfC →
        (knifeRun w V minp st₀ t₂).rem ≤ (knifeRun w V minp st₀ t₁).rem := by
      intro t₁ t₂ h12 h2
      induction h12 with
      | refl => exact le_rfl
      | @step k h1k ih =>
        have hinv_k := knifeRun_invariants hw_sort hw_div minp hs₀m hcost k (Nat.le_of_succ_le h2)
        let st := knifeRun w V minp st₀ k
        by_cases hk0 : st.rem = 0
        · have hst' : knifeRun w V minp st₀ (k + 1) = st := knifeStep_of_rem_zero w V minp hk0
          rw [hst']
          exact ih (Nat.le_of_succ_le h2)
        · have hspos : 0 < st.rem := Nat.pos_of_ne_zero hk0
          have hsum_pos : 0 < ∑ i : Fin n, st.mult i := by
            rw [hinv_k.2.2.1 hspos]; omega
          have ⟨i₀, hi₀⟩ : ∃ i : Fin n, 0 < st.mult i := by
            by_contra hall; push Not at hall
            have : ∑ i : Fin n, st.mult i = 0 :=
              Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
            omega
          obtain ⟨_, hlt, _, _, _, _, _⟩ := knifeStep_spec hspos (hinv_k.1.trans hs₀m) ⟨i₀, hi₀⟩
            (fun i g hg ↦ hcost i g (lt_of_lt_of_le hg hinv_k.1))
          exact hlt.le.trans (ih (Nat.le_of_succ_le h2))
    have hmult_mono : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → t₂ ≤ 2 * halfC →
        ∀ i : Fin n, (knifeRun w V minp st₀ t₂).mult i ≤ (knifeRun w V minp st₀ t₁).mult i := by
      intro t₁ t₂ h12 h2 i
      induction h12 with
      | refl => exact le_rfl
      | @step k h1k ih =>
        have hinv_k := knifeRun_invariants hw_sort hw_div minp hs₀m hcost k (Nat.le_of_succ_le h2)
        let st := knifeRun w V minp st₀ k
        by_cases hk0 : st.rem = 0
        · have hst' : knifeRun w V minp st₀ (k + 1) = st := knifeStep_of_rem_zero w V minp hk0
          rw [hst']
          exact ih (Nat.le_of_succ_le h2)
        · have hspos : 0 < st.rem := Nat.pos_of_ne_zero hk0
          have hsum_pos : 0 < ∑ j : Fin n, st.mult j := by
            rw [hinv_k.2.2.1 hspos]; omega
          have ⟨i₀, hi₀⟩ : ∃ j : Fin n, 0 < st.mult j := by
            by_contra hall; push Not at hall
            have : ∑ j : Fin n, st.mult j = 0 :=
              Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
            omega
          obtain ⟨i₁, _, _, hmult_eq, _, _, _⟩ := knifeStep_spec hspos (hinv_k.1.trans hs₀m)
            ⟨i₀, hi₀⟩ (fun j g hg ↦ hcost j g (lt_of_lt_of_le hg hinv_k.1))
          have hdec : (knifeStep w V minp st).mult i ≤ st.mult i := by
            rw [hmult_eq]
            by_cases hi1 : i = i₁
            · subst hi1; simp
            · simp [Function.update_of_ne hi1]
          exact hdec.trans (ih (Nat.le_of_succ_le h2))
    have hmid_pos : 0 < (knifeRun w V minp st₀ halfC).rem :=
      lt_of_lt_of_le hend_pos (hrem_mono halfC (2 * halfC) (by omega) le_rfl)
    have hcand_ne : (nextMinpCandidates w minp).Nonempty := by
      by_contra hempty
      have hrem0 : (knifeRun w V minp st₀ halfC).rem = 0 := hlemma4.1 hempty
      omega
    refine ⟨hcand_ne, ?_⟩
    -- Prove by induction on `d ≤ halfC` that the number of chores removed in steps `halfC..halfC+d`
    -- is at least `d * (4 * w_{minp} / w_{minp'})`.
    have hcount : ∀ d ≤ halfC,
        (d : ℝ) * (4 * w.val minp / w.val (nextMinp w minp)) ≤
          (((knifeRun w V minp st₀ halfC).rem -
            (knifeRun w V minp st₀ (halfC + d)).rem : ℕ) : ℝ) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_le : halfC + d + 1 ≤ 2 * halfC := by omega
        have hinv_k := knifeRun_invariants hw_sort hw_div minp (hi := hi) hs₀m hcost (halfC + d)
          (by change halfC + d ≤ 2 * halfC; omega)
        let st := knifeRun w V minp st₀ (halfC + d)
        let st' := knifeRun w V minp st₀ (halfC + d + 1)
        have hrem'_pos : 0 < st'.rem :=
          lt_of_lt_of_le hend_pos (hrem_mono (halfC + d + 1) (2 * halfC) hd_le le_rfl)
        have hrem_pos : 0 < st.rem :=
          lt_of_lt_of_le hend_pos (hrem_mono (halfC + d) (2 * halfC) (by omega) le_rfl)
        have hsum_pos : 0 < ∑ j : Fin n, st.mult j := by
          rw [hinv_k.2.2.1 hrem_pos]; omega
        have ⟨j₀, hj₀⟩ : ∃ j : Fin n, 0 < st.mult j := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin n, st.mult j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
          omega
        obtain ⟨i, hlt, hi_pos, _, _, _, hgt4⟩ := knifeStep_spec hrem_pos (hinv_k.1.trans hs₀m)
          ⟨j₀, hj₀⟩ (fun j g hg ↦ hcost j g (lt_of_lt_of_le hg hinv_k.1))
        have hi_mid_pos : 0 < (knifeRun w V minp st₀ halfC).mult i :=
          lt_of_lt_of_le hi_pos (hmult_mono halfC (halfC + d) (by omega) (by omega) i)
        have hst_le_mid : st.rem ≤ (knifeRun w V minp st₀ halfC).rem :=
          hrem_mono halfC (halfC + d) (by omega) (by omega)
        have hbundle_gt : 4 * w.val minp < V.bundleVal i (choreRange m st'.rem st.rem) :=
          hgt4 hrem'_pos i hi_pos
        have hbundle_le : V.bundleVal i (choreRange m st'.rem st.rem) ≤
            ((choreRange m st'.rem st.rem).card : ℝ) * w.val (nextMinp w minp) := by
          refine bundleVal_le_card_mul V i _ fun g hg ↦ ?_
          exact hlemma4.2 hmid_pos i hi_mid_pos g
            (lt_of_lt_of_le (mem_choreRange.1 hg).2 hst_le_mid)
        have hcard_eq : (choreRange m st'.rem st.rem).card = st.rem - st'.rem :=
          choreRange_card hlt.le (hinv_k.1.trans hs₀m)
        rw [hcard_eq] at hbundle_le
        have hstep_card : 4 * w.val minp / w.val (nextMinp w minp) ≤
            ((st.rem - st'.rem : ℕ) : ℝ) :=
          (div_le_iff₀ (w.pos (nextMinp w minp))).2
            (le_of_lt (lt_of_lt_of_le hbundle_gt hbundle_le))
        have hprev := ih (Nat.le_of_succ_le hd)
        have hsub_add : (knifeRun w V minp st₀ halfC).rem - st'.rem =
            ((knifeRun w V minp st₀ halfC).rem - st.rem) + (st.rem - st'.rem) := by
          have hlt' : st'.rem ≤ st.rem := hlt.le
          have hmid' : st.rem ≤ (knifeRun w V minp st₀ halfC).rem := hst_le_mid
          omega
        have hst'_eq : knifeRun w V minp st₀ (halfC + (d + 1)) = st' := by
          simp only [st', Nat.add_assoc]
        rw [hst'_eq, hsub_add, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
    have hfull := hcount halfC le_rfl
    have h2eq : halfC + halfC = 2 * halfC := by omega
    rw [h2eq] at hfull
    have hinv_mid := knifeRun_invariants hw_sort hw_div minp (hi := hi) hs₀m hcost halfC
      (by change halfC ≤ 2 * halfC; omega)
    have hinv_end := knifeRun_invariants hw_sort hw_div minp (hi := hi) hs₀m hcost (2 * halfC)
      le_rfl
    have hrem_end_le_mid : stEnd.rem ≤ (knifeRun w V minp st₀ halfC).rem :=
      hrem_mono halfC (2 * halfC) (by omega) le_rfl
    have hrem_le_m : ((knifeRun w V minp st₀ halfC).rem - stEnd.rem : ℕ) ≤ m - stEnd.rem := by
      have h1 : (knifeRun w V minp st₀ halfC).rem ≤ s₀ := hinv_mid.1
      omega
    have hP_union_D : ∑ j ∈ agentsIco n minp.val n, w.val j =
        ∑ j ∈ agentsIco n minp.val hi, w.val j + ∑ j ∈ agentsIco n hi n, w.val j := by
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, mem_agentsIco]
        omega
      · refine Finset.disjoint_left.2 fun j hj1 hj2 ↦ ?_
        rw [mem_agentsIco] at hj1 hj2
        omega
    have hnum_le : ∑ j ∈ agentsAbove (nextMinp w minp), w.val j ≤
        (halfC : ℝ) * (4 * w.val minp) := by
      have h1 := sum_agentsAbove_nextMinp_lt w minp
      have h2 := roundHalfC_mul_minp hw_sort hw_div minp hi
      linarith
    calc
      (∑ j ∈ agentsAbove (nextMinp w minp), w.val j) / w.val (nextMinp w minp)
          ≤ ((halfC : ℝ) * (4 * w.val minp)) / w.val (nextMinp w minp) :=
            div_le_div_of_nonneg_right hnum_le (w.nonneg _)
      _ = (halfC : ℝ) * (4 * w.val minp / w.val (nextMinp w minp)) := by ring
      _ ≤ (((knifeRun w V minp st₀ halfC).rem - stEnd.rem : ℕ) : ℝ) := hfull
      _ ≤ ((m - stEnd.rem : ℕ) : ℝ) := by exact_mod_cast hrem_le_m
      _ = (m - stEnd.rem : ℝ) := Nat.cast_sub (hinv_end.1.trans hs₀m)

/-! ### Algorithm `algorithm:layered` and Theorem `theorem:main` (20-WMMS) -/

/-- Recursive multi-round execution of Algorithm `algorithm:layered` (Layered Moving Knife),
starting from active block `[minp, hi)` and remaining chores `0..s-1`. -/
private theorem layeredMovingKnife_rec {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i) :
    ∀ (k : ℕ) (minp : Fin n) (hi s : ℕ),
      minp.val = k → minp.val < hi → hi ≤ n → s ≤ m →
      (∑ j ∈ agentsIco n hi n, w.val j ≤ ∑ j ∈ agentsIco n minp.val hi, w.val j) →
      ((∑ j ∈ agentsAbove minp, w.val j) / w.val minp ≤ (m - s : ℝ)) →
      ∃ B : Fin n → Finset (Fin m),
        (∀ i j : Fin n, i ≠ j → Disjoint (B i) (B j)) ∧
        (Finset.univ.biUnion B = choreRange m 0 s) ∧
        (∀ i : Fin n, hi ≤ i.val → B i = ∅) ∧
        (∀ i : Fin n, V.bundleVal i (B i) ≤ 10 * w.val i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro minp hi s hk hminp_hi hhi_n hsm hsafe1 hsafe2
    let st₀ : RoundState n m := initRoundState hw_sort hw_div minp hi s
    let halfC := roundHalfC hw_sort hw_div minp hi
    let stEnd := knifeRun w V minp st₀ (2 * halfC)
    have hcost : ∀ i : Fin n, ∀ g : Fin m, g.val < s → V.weight i g ≤ w.val minp :=
      fun i g hg ↦ lemma_chore_cost_bound_all hw_sort hV_sort hwmms minp hsm hsafe2 i hg
    have hinv := knifeRun_invariants hw_sort hw_div minp hsm hcost (2 * halfC) le_rfl
    have hround_cost : ∀ i : Fin n, V.bundleVal i (stEnd.bundle i) ≤ 10 * w.val i := by
      intro i
      by_cases hiP : i ∈ agentsIco n minp.val hi
      · have h1 := hinv.2.2.2.2.2.2 i
        have hle_init : st₀.mult i - stEnd.mult i ≤ st₀.mult i := Nat.sub_le _ _
        have h2 : ((st₀.mult i - stEnd.mult i : ℕ) : ℝ) ≤ (st₀.mult i : ℝ) := by
          exact_mod_cast hle_init
        have hmul : (st₀.mult i : ℝ) * (5 * w.val minp) = 10 * w.val i := by
          have hinit : st₀.mult i = 2 * copyRatio hw_sort hw_div minp i := by
            simp [st₀, initRoundState, ite_eq_left hiP]
          rw [hinit, Nat.cast_mul, Nat.cast_ofNat]
          have hr := (copyRatio_spec hw_sort hw_div (mem_agentsIco.1 hiP).1).2
          linarith
        calc
          V.bundleVal i (stEnd.bundle i)
              ≤ ((st₀.mult i - stEnd.mult i : ℕ) : ℝ) * (5 * w.val minp) := h1
          _ ≤ (st₀.mult i : ℝ) * (5 * w.val minp) :=
              mul_le_mul_of_nonneg_right h2 (by linarith [w.pos minp])
          _ = 10 * w.val i := hmul
      · rw [hinv.2.2.2.2.2.1 i hiP, V.bundleVal_empty]
        linarith [w.pos i]
    rcases round_end_safe2 hw_sort hw_div hV_sort hwmms minp hminp_hi hsm hsafe1 hsafe2
      with hend0 | ⟨hcand_ne, hsafe2'⟩
    · refine ⟨stEnd.bundle, hinv.2.2.2.1, ?_, ?_, hround_cost⟩
      · rw [hinv.2.2.2.2.1, hend0]
      · intro i hi_ge
        exact hinv.2.2.2.2.2.1 i (fun hmem ↦ by have := (mem_agentsIco.1 hmem).2; omega)
    · obtain ⟨hminp'_lt, hsafe1'⟩ := nextMinp_spec_of_nonempty w minp hcand_ne
      have hk' : (nextMinp w minp).val < k := by rw [← hk]; exact hminp'_lt
      have hrem_le_s : stEnd.rem ≤ s := hinv.1
      obtain ⟨B', hdisj', hunion', hzero', hcost'⟩ :=
        ih (nextMinp w minp).val hk' (nextMinp w minp) minp.val stEnd.rem rfl
          hminp'_lt minp.isLt.le (hrem_le_s.trans hsm) hsafe1' hsafe2'
      -- Combine round bundles `stEnd.bundle` (supported on `[minp, hi)`) with recursive bundles
      -- `B'` (supported on `[0, minp)`).
      refine ⟨fun i ↦ stEnd.bundle i ∪ B' i, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        have hdisj_cross : ∀ x y : Fin n, Disjoint (stEnd.bundle x) (B' y) := by
          intro x y
          have hx : stEnd.bundle x ⊆ choreRange m stEnd.rem s := by
            rw [← hinv.2.2.2.2.1]
            exact Finset.subset_biUnion_of_mem stEnd.bundle (Finset.mem_univ x)
          have hy : B' y ⊆ choreRange m 0 stEnd.rem := by
            rw [← hunion']
            exact Finset.subset_biUnion_of_mem B' (Finset.mem_univ y)
          exact (choreRange_disjoint le_rfl).symm.mono hx hy
        exact Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_right.2 ⟨hinv.2.2.2.1 a b hab, hdisj_cross a b⟩,
           Finset.disjoint_union_right.2 ⟨(hdisj_cross b a).symm, hdisj' a b hab⟩⟩
      · ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi_end | hi_rec⟩
          · have hg : g ∈ choreRange m stEnd.rem s := by
              rw [← hinv.2.2.2.2.1]
              exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi_end⟩
            rw [mem_choreRange] at hg ⊢
            omega
          · have hg : g ∈ choreRange m 0 stEnd.rem := by
              rw [← hunion']
              exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi_rec⟩
            rw [mem_choreRange] at hg ⊢
            omega
        · intro hg
          rw [mem_choreRange] at hg
          by_cases hlt : g.val < stEnd.rem
          · have hg' : g ∈ Finset.univ.biUnion B' := by
              rw [hunion', mem_choreRange]; omega
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hg'
            exact ⟨i, Or.inr hi⟩
          · have hg' : g ∈ Finset.univ.biUnion stEnd.bundle := by
              have hu : Finset.univ.biUnion stEnd.bundle = choreRange m stEnd.rem s :=
                hinv.2.2.2.2.1
              rw [hu, mem_choreRange]
              omega
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hg'
            exact ⟨i, Or.inl hi⟩
      · intro i hi_ge
        have h1 : stEnd.bundle i = ∅ :=
          hinv.2.2.2.2.2.1 i (fun hmem ↦ by have := (mem_agentsIco.1 hmem).2; omega)
        have h2 : B' i = ∅ := hzero' i (by omega)
        simp [h1, h2]
      · intro i
        dsimp only
        by_cases hi_ge : minp.val ≤ i.val
        · rw [hzero' i hi_ge, Finset.union_empty]
          exact hround_cost i
        · have h1 : stEnd.bundle i = ∅ :=
            hinv.2.2.2.2.2.1 i (fun hmem ↦ by have := (mem_agentsIco.1 hmem).1; omega)
          rw [h1, Finset.empty_union]
          exact hcost' i

/-- **Algorithm `algorithm:layered`** (Layered Moving Knife): on every normalized sorted,
entitlement-divisible instance (`WMMS_i = w_i`), produces a complete `10`-`WMMS` assignment. -/
theorem layeredMovingKnife_isTenWMMS {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ}
    (hw_sort : w.IsSorted) (hw_div : w.IsDivisible) (hV_sort : IsSortedChores V)
    (hwmms : ∀ i : Fin n, wmms w V i = w.val i) :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V 10 A := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt w.n_pos Nat.one_pos⟩
  have hsafe1 : ∑ j ∈ agentsIco n n n, w.val j ≤ ∑ j ∈ agentsIco n last.val n, w.val j := by
    have hemp : agentsIco n n n = ∅ := by
      ext j; simp only [mem_agentsIco, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun j _ ↦ w.nonneg j
  have hsafe2 : (∑ j ∈ agentsAbove last, w.val j) / w.val last ≤ (m - m : ℝ) := by
    have hemp : agentsAbove last = ∅ := by
      ext j
      simp only [mem_agentsAbove, Finset.notMem_empty, iff_false, Fin.lt_def]
      have := j.isLt
      dsimp [last]
      omega
    rw [hemp, Finset.sum_empty, zero_div, sub_self]
  obtain ⟨B, hdisj, hunion, _, hcost⟩ :=
    layeredMovingKnife_rec hw_sort hw_div hV_sort hwmms (n - 1) last n m rfl
      (by have := w.n_pos; dsimp [last]; omega) le_rfl le_rfl hsafe1 hsafe2
  let A : BundleAllocation n m :=
    { bundle := B
      pairwiseDisjoint := fun i j hij ↦ hdisj i j hij }
  refine ⟨A, isAlphaWMMS_iff.2 ⟨?_, fun i ↦ ?_⟩⟩
  · rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    change Finset.univ.biUnion B = Finset.univ
    rw [hunion]
    ext g
    simp [mem_choreRange, g.isLt]
  · rw [hwmms i]
    exact hcost i

/-- **Theorem `theorem:main`** (`arXiv:2510.10698`): the asymmetric indivisible chore division
problem admits a `20`-`WMMS` assignment for every number of agents `n`, every number of chores `m`,
every positive entitlement vector `w`, and every nonnegative additive cost profile `V`. -/
theorem theorem_main {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ) :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V 20 A := by
  have h20 : (20 : ℝ) = 2 * 10 := by norm_num
  rw [h20]
  exact exists_two_mul_isAlphaWMMS_of_normalized (α := 10) (by norm_num)
    (fun w' V' hws hwd hVs hwmms ↦ layeredMovingKnife_isTenWMMS hws hwd hVs hwmms) w V

/-- For every entitlement vector `w`, `20 ∈ AchievableFactors w`, hence `1 ≤ bestApprox w ≤ 20`. -/
theorem achievableFactors_nonempty {n : ℕ} (w : Entitlements n) :
    (AchievableFactors w).Nonempty :=
  ⟨20, mem_achievableFactors_iff.2 fun _ V ↦ theorem_main w V⟩

/-- `bestApprox w ≤ 20` unconditionally for every entitlement vector `w`. -/
theorem bestApprox_le_twenty {n : ℕ} (w : Entitlements n) : bestApprox w ≤ 20 :=
  bestApprox_le (mem_achievableFactors_iff.2 fun _ V ↦ theorem_main w V)

/-- `1 ≤ bestApprox w` unconditionally for every entitlement vector `w`. -/
theorem one_le_bestApprox_uncond {n : ℕ} (w : Entitlements n) : 1 ≤ bestApprox w :=
  one_le_bestApprox (achievableFactors_nonempty w)

/-- Unconditional attainment of `bestApprox w`: for every instance `(w, V)`, there exists a
`bestApprox w`-`WMMS` assignment. -/
theorem exists_bestApprox_wmms {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ) :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V (bestApprox w) A :=
  (mem_achievableFactors_iff.1 (bestApprox_mem_achievableFactors (achievableFactors_nonempty w)))
    m V

end Papers.arxiv_2510_10698
