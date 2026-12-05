module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Siebert, "Simple in-place yet
   comparison-optimal Mergesort", arXiv:2509.24540, https://arxiv.org/abs/2509.24540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24540.Defs
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Co-Ranking Algorithm (Section 2.2)

Formalization of Section 2.2 (`sec:co-ranking`, `main.tex`, lines 448–665) of
Christian Siebert, *Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`):

## Main definitions

* `IsCoRankFn`, `IsCoRank`: the two co-ranking lemma conditions (Siebert–Träff Lemma 2.1,
  `main.tex`, lines 493, 638–650) characterizing the unique stable co-ranks `(j, k)` of rank `i`.
* `CoRankOutput`: output indices `(j, k)` together with exact element-comparison and
  iteration counts.
* `coRankFn`, `coRank`, `coRankSlice`: faithful implementation of Algorithm 2
  (`alg:coranking`, `main.tex`, lines 622–654) for indexable sequences, standalone arrays, and
  zero-copy contiguous array slices.
* `selectMerged`: logarithmic-time `i`-th element selection in two sorted arrays via co-ranking
  (`main.tex`, lines 656–662).
* `coRankFnQ`: `Cslib.Query.FreeM (LEQuery α)` query-model implementation of Algorithm 2.

## Main results

* `isCoRankFn_unique`: uniqueness of co-ranks for sorted sequences (`main.tex`, line 486).
* `list_merge_eq_append_of_isCoRankFn`: exact decomposition of stable `List.merge` at `(j, k)`
  (`main.tex`, lines 480–495).
* `coRank_first_iter_kLow_safe`: proof of the comment at `main.tex`, line 634 that `k_low` is
  never read before being initialized in the first iteration.
* `coRankFn_spec`, `coRank_spec`: Algorithm 2 finds the unique co-ranks `(j, k)`.
* `coRankFn_comps_le_log_min`, `coRank_comps_isBigO`: exact logarithmic bound
  `comps ≤ 2 * Nat.log 2 (min nA nB) + 5` (and `0` when either input is empty), yielding
  `O(log n)` comparisons (`main.tex`, lines 487, 626).
* `selectMerged_eq_getElem_merge`: correctness of co-rank selection (`main.tex`, lines 656–662).
* `coRank_figure1_example`: verification of the 18- and 24-element Figure 1 example
  (`fig:co-ranking`, `main.tex`, lines 496–597) at `i = 22 ↦ (12, 10)`.
-/

open Filter Asymptotics Cslib Cslib.Query
open scoped List

public section

namespace Papers.arxiv_2509_24540

universe u

/-! ### Co-Rank Specification (Siebert–Träff Lemma 2.1, `main.tex:493, 638–650`) -/

/-- A sequence `f : Fin n → α` is sorted with respect to `le`. -/
@[expose] def IsSortedFn {α : Type u} (le : α → α → Bool) {n : ℕ} (f : Fin n → α) : Prop :=
  ∀ (p q : Fin n), p.val ≤ q.val → le (f p) (f q) = true

/-- An array `A` is sorted with respect to `le`. -/
@[expose] def IsSortedArray {α : Type u} (le : α → α → Bool) (A : Array α) : Prop :=
  A.toList.Pairwise (fun a b ↦ le a b = true)

/-- `IsSortedFn` is equivalent to `List.Pairwise` on `List.ofFn f` under a total preorder. -/
theorem isSortedFn_iff_pairwise_ofFn {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {n : ℕ} (f : Fin n → α) :
    IsSortedFn le f ↔ (List.ofFn f).Pairwise (fun a b ↦ le a b = true) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro hf p q hp hq hpq
    simp only [List.length_ofFn] at hp hq
    simp only [List.getElem_ofFn]
    exact hf ⟨p, hp⟩ ⟨q, hq⟩ (le_of_lt hpq)
  · intro hpw p q hpq
    rcases eq_or_lt_of_le hpq with heq | hlt
    · have : p = q := Fin.ext heq
      subst this
      exact hle.refl _
    · have h := hpw p.val q.val (by simp) (by simp) hlt
      simpa using h

/-- The two co-ranking lemma conditions (Siebert–Träff Lemma 2.1; `main.tex`, lines 493,
638–650) for indexable sequences `getA : Fin nA → α` and `getB : Fin nB → α` at rank `i`. -/
structure IsCoRankFn {α : Type u} (le : α → α → Bool) {nA nB : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α) (i j k : ℕ) : Prop where
  /-- `j` is a valid split index in `A`. -/
  hj_le : j ≤ nA
  /-- `k` is a valid split index in `B`. -/
  hk_le : k ≤ nB
  /-- Co-rank invariant `j + k = i`. -/
  hsum : j + k = i
  /-- First lemma condition: if `j > 0` and `k < nB`, then `A[j - 1] ⪯ B[k]`. -/
  hcond1 : ∀ (hj : 0 < j) (hk : k < nB), le (getA ⟨j - 1, by omega⟩) (getB ⟨k, hk⟩) = true
  /-- Second lemma condition: if `k > 0` and `j < nA`, then `B[k - 1] ≺ A[j]`. -/
  hcond2 : ∀ (hk : 0 < k) (hj : j < nA), le (getA ⟨j, hj⟩) (getB ⟨k - 1, by omega⟩) = false

/-- The co-ranking specification specialized to two arrays `A` and `B`. -/
@[expose] def IsCoRank {α : Type u} (le : α → α → Bool) (A B : Array α) (i j k : ℕ) : Prop :=
  IsCoRankFn le (fun t : Fin A.size ↦ A[t.1]) (fun t : Fin B.size ↦ B[t.1]) i j k

/-- Uniqueness of co-ranks (`main.tex`, line 486): for sorted sequences under a total preorder,
the co-ranks `(j, k)` of any rank `i` are uniquely determined. -/
theorem isCoRankFn_unique {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i j₁ k₁ j₂ k₂ : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB)
    (h₁ : IsCoRankFn le getA getB i j₁ k₁) (h₂ : IsCoRankFn le getA getB i j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hle_j : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      IsCoRankFn le getA getB i a₁ b₁ → IsCoRankFn le getA getB i a₂ b₂ → a₁ ≤ a₂ := by
    intro a₁ b₁ a₂ b₂ hc₁ hc₂
    by_contra hgt
    have ha1_le := hc₁.hj_le
    have hb2_le := hc₂.hk_le
    have hs1 := hc₁.hsum
    have hs2 := hc₂.hsum
    have hc1 := hc₁.hcond1 (by omega) (by omega)
    have hc2 := hc₂.hcond2 (by omega) (by omega)
    have hA_le : le (getA ⟨a₂, by omega⟩) (getA ⟨a₁ - 1, by omega⟩) = true :=
      hA ⟨a₂, by omega⟩ ⟨a₁ - 1, by omega⟩ (by dsimp; omega)
    have hB_le : le (getB ⟨b₁, by omega⟩) (getB ⟨b₂ - 1, by omega⟩) = true :=
      hB ⟨b₁, by omega⟩ ⟨b₂ - 1, by omega⟩ (by dsimp; omega)
    have hcontr : le (getA ⟨a₂, by omega⟩) (getB ⟨b₂ - 1, by omega⟩) = true :=
      hle.trans _ _ _ (hle.trans _ _ _ hA_le hc1) hB_le
    rw [hc2] at hcontr
    exact Bool.noConfusion hcontr
  have hj : j₁ = j₂ := Nat.le_antisymm (hle_j h₁ h₂) (hle_j h₂ h₁)
  have hs1 := h₁.hsum
  have hs2 := h₂.hsum
  exact ⟨hj, by omega⟩

/-- Exact stable-merge splitting at co-ranks `(j, k)` (`main.tex`, lines 480–495, 765–771):
`List.merge (List.ofFn getA) (List.ofFn getB) le` splits at index `i = j + k` into
`List.merge (A.take j) (B.take k) le ++ List.merge (A.drop j) (B.drop k) le`. -/
theorem list_merge_eq_append_of_isCoRankFn {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i j k : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB)
    (hcr : IsCoRankFn le getA getB i j k) :
    let la := List.ofFn getA
    let lb := List.ofFn getB
    List.merge la lb le =
      List.merge (la.take j) (lb.take k) le ++ List.merge (la.drop j) (lb.drop k) le := by
  set la := List.ofFn getA
  set lb := List.ofFn getB
  have hla_pw : la.Pairwise (fun a b ↦ le a b = true) :=
    (isSortedFn_iff_pairwise_ofFn hle getA).mp hA
  have hlb_pw : lb.Pairwise (fun a b ↦ le a b = true) :=
    (isSortedFn_iff_pairwise_ofFn hle getB).mp hB
  have hla_split : la.take j ++ la.drop j = la := List.take_append_drop j la
  have hlb_split : lb.take k ++ lb.drop k = lb := List.take_append_drop k lb
  have hla_pw' : (la.take j ++ la.drop j).Pairwise (fun a b ↦ le a b = true) := by
    rwa [hla_split]
  have hlb_pw' : (lb.take k ++ lb.drop k).Pairwise (fun a b ↦ le a b = true) := by
    rwa [hlb_split]
  have hpw_a1 : (la.take j).Pairwise (fun a b ↦ le a b = true) :=
    (List.pairwise_append.mp hla_pw').1
  have hpw_a2 : (la.drop j).Pairwise (fun a b ↦ le a b = true) :=
    (List.pairwise_append.mp hla_pw').2.1
  have hpw_b1 : (lb.take k).Pairwise (fun a b ↦ le a b = true) :=
    (List.pairwise_append.mp hlb_pw').1
  have hpw_b2 : (lb.drop k).Pairwise (fun a b ↦ le a b = true) :=
    (List.pairwise_append.mp hlb_pw').2.1
  have hst_lhs : IsStableSort le (la ++ lb) (List.merge la lb le) :=
    hle.isStableSort_merge hla_pw hlb_pw
  set mL := List.merge (la.take j) (lb.take k) le
  set mR := List.merge (la.drop j) (lb.drop k) le
  have hstL : IsStableSort le (la.take j ++ lb.take k) mL :=
    hle.isStableSort_merge hpw_a1 hpw_b1
  have hstR : IsStableSort le (la.drop j ++ lb.drop k) mR :=
    hle.isStableSort_merge hpw_a2 hpw_b2
  have hperm : (mL ++ mR).Perm (la ++ lb) := by
    have h1 : (mL ++ mR).Perm ((la.take j ++ lb.take k) ++ (la.drop j ++ lb.drop k)) :=
      hstL.1.append hstR.1
    have h2 : ((la.take j ++ lb.take k) ++ (la.drop j ++ lb.drop k)).Perm
        ((la.take j ++ la.drop j) ++ (lb.take k ++ lb.drop k)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc (lb.take k), ← List.append_assoc (la.drop j)]
      exact List.perm_append_comm.append_right _
    rw [hla_split, hlb_split] at h2
    exact h1.trans h2
  have ha1_le_a2 : ∀ a ∈ la.take j, ∀ a' ∈ la.drop j, le a a' = true :=
    (List.pairwise_append.mp hla_pw').2.2
  have hb1_le_b2 : ∀ b ∈ lb.take k, ∀ b' ∈ lb.drop k, le b b' = true :=
    (List.pairwise_append.mp hlb_pw').2.2
  have ha1_le_b2 : ∀ a ∈ la.take j, ∀ b' ∈ lb.drop k, le a b' = true := by
    intro a ha b' hb'
    rw [List.mem_iff_getElem] at ha hb'
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb'
    have hj_le := hcr.hj_le
    have hp_lt : p < j := by simp only [List.length_take, List.length_ofFn, la] at hp; omega
    have hq_lt : k + q < nB := by simp only [List.length_drop, List.length_ofFn, lb] at hq; omega
    have hj_pos : 0 < j := by omega
    have hk_lt : k < nB := by omega
    have h1 : le (getA ⟨p, by omega⟩) (getA ⟨j - 1, by omega⟩) = true :=
      hA ⟨p, by omega⟩ ⟨j - 1, by omega⟩ (by dsimp; omega)
    have h2 : le (getA ⟨j - 1, by omega⟩) (getB ⟨k, hk_lt⟩) = true :=
      hcr.hcond1 hj_pos hk_lt
    have h3 : le (getB ⟨k, hk_lt⟩) (getB ⟨k + q, hq_lt⟩) = true :=
      hB ⟨k, hk_lt⟩ ⟨k + q, hq_lt⟩ (by dsimp; omega)
    simpa [la, lb, List.getElem_take, List.getElem_drop, List.getElem_ofFn] using
      hle.trans _ _ _ (hle.trans _ _ _ h1 h2) h3
  have hb1_lt_a2 : ∀ b ∈ lb.take k, ∀ a' ∈ la.drop j, le a' b = false := by
    intro b hb a' ha'
    rw [List.mem_iff_getElem] at hb ha'
    obtain ⟨p, hp, rfl⟩ := hb
    obtain ⟨q, hq, rfl⟩ := ha'
    have hk_le := hcr.hk_le
    have hp_lt : p < k := by simp only [List.length_take, List.length_ofFn, lb] at hp; omega
    have hq_lt : j + q < nA := by simp only [List.length_drop, List.length_ofFn, la] at hq; omega
    have hk_pos : 0 < k := by omega
    have hj_lt : j < nA := by omega
    have h1 : le (getB ⟨p, by omega⟩) (getB ⟨k - 1, by omega⟩) = true :=
      hB ⟨p, by omega⟩ ⟨k - 1, by omega⟩ (by dsimp; omega)
    have h2 : le (getA ⟨j, hj_lt⟩) (getB ⟨k - 1, by omega⟩) = false :=
      hcr.hcond2 hk_pos hj_lt
    have h3 : le (getA ⟨j, hj_lt⟩) (getA ⟨j + q, hq_lt⟩) = true :=
      hA ⟨j, hj_lt⟩ ⟨j + q, hq_lt⟩ (by dsimp; omega)
    have h2' : le (getA ⟨j + q, hq_lt⟩) (getB ⟨k - 1, by omega⟩) = false :=
      hle.lt_trans_le h2 h3
    have hres : le (getA ⟨j + q, hq_lt⟩) (getB ⟨p, by omega⟩) = false :=
      hle.le_trans_lt h1 h2'
    simpa [la, lb, List.getElem_take, List.getElem_drop, List.getElem_ofFn] using hres
  have hsorted : (mL ++ mR).Pairwise (fun a b ↦ le a b = true) := by
    rw [List.pairwise_append]
    refine ⟨hstL.2.1, hstR.2.1, ?_⟩
    intro u hu v hv
    have hu' : u ∈ la.take j ∨ u ∈ lb.take k := by
      simpa [List.mem_append] using hstL.1.subset hu
    have hv' : v ∈ la.drop j ∨ v ∈ lb.drop k := by
      simpa [List.mem_append] using hstR.1.subset hv
    rcases hu' with huA | huB <;> rcases hv' with hvA | hvB
    · exact ha1_le_a2 u huA v hvA
    · exact ha1_le_b2 u huA v hvB
    · exact hle.of_eq_false (hb1_lt_a2 u huB v hvA)
    · exact hb1_le_b2 u huB v hvB
  have hstable : PreservesEqualKeys le (la ++ lb) (mL ++ mR) := by
    intro x
    rw [List.filter_append, hstL.2.2 x, hstR.2.2 x,
      List.filter_append, List.filter_append, List.filter_append]
    have hcomm : (lb.take k).filter (keyEquiv le x) ++ (la.drop j).filter (keyEquiv le x) =
        (la.drop j).filter (keyEquiv le x) ++ (lb.take k).filter (keyEquiv le x) := by
      by_cases h1 : (lb.take k).filter (keyEquiv le x) = []
      · simp [h1]
      · have h2 : (la.drop j).filter (keyEquiv le x) = [] := by
          obtain ⟨b, hb_mem⟩ := List.exists_mem_of_ne_nil _ h1
          rw [List.mem_filter] at hb_mem
          have hxb : le x b = true ∧ le b x = true := keyEquiv_eq_true_iff.mp hb_mem.2
          rw [List.filter_eq_nil_iff]
          intro a' ha'
          cases hxa' : keyEquiv le x a' with
          | false => simp
          | true =>
            have hxa'_and : le x a' = true ∧ le a' x = true := keyEquiv_eq_true_iff.mp hxa'
            have ha'b : le a' b = true := hle.trans a' x b hxa'_and.2 hxb.1
            have hfalse := hb1_lt_a2 b hb_mem.1 a' ha'
            rw [hfalse] at ha'b
            exact Bool.noConfusion ha'b
        simp [h2]
    calc (la.take j).filter (keyEquiv le x) ++ (lb.take k).filter (keyEquiv le x) ++
          ((la.drop j).filter (keyEquiv le x) ++ (lb.drop k).filter (keyEquiv le x))
        = (la.take j).filter (keyEquiv le x) ++
            (((lb.take k).filter (keyEquiv le x) ++ (la.drop j).filter (keyEquiv le x)) ++
              (lb.drop k).filter (keyEquiv le x)) := by simp only [List.append_assoc]
      _ = (la.take j).filter (keyEquiv le x) ++
            (((la.drop j).filter (keyEquiv le x) ++ (lb.take k).filter (keyEquiv le x)) ++
              (lb.drop k).filter (keyEquiv le x)) := by rw [hcomm]
      _ = ((la.take j).filter (keyEquiv le x) ++ (la.drop j).filter (keyEquiv le x)) ++
            ((lb.take k).filter (keyEquiv le x) ++ (lb.drop k).filter (keyEquiv le x)) := by
          simp only [List.append_assoc]
      _ = la.filter (keyEquiv le x) ++ lb.filter (keyEquiv le x) := by
          rw [← List.filter_append, ← List.filter_append, hla_split, hlb_split]
  exact hle.isStableSort_unique hst_lhs ⟨hperm, hsorted, hstable⟩

/-- Taking the first `i` elements of `List.merge A B le` equals merging `A.take j` and `B.take k`,
and dropping the first `i` equals merging `A.drop j` and `B.drop k`. -/
theorem list_merge_take_drop_of_isCoRankFn {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i j k : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB)
    (hcr : IsCoRankFn le getA getB i j k) :
    let la := List.ofFn getA
    let lb := List.ofFn getB
    (List.merge la lb le).take i = List.merge (la.take j) (lb.take k) le ∧
    (List.merge la lb le).drop i = List.merge (la.drop j) (lb.drop k) le := by
  have hsplit := list_merge_eq_append_of_isCoRankFn hle hA hB hcr
  have hlen : (List.merge ((List.ofFn getA).take j) ((List.ofFn getB).take k) le).length = i := by
    have hperm := List.merge_perm_append le (xs := (List.ofFn getA).take j)
      (ys := (List.ofFn getB).take k)
    rw [hperm.length_eq, List.length_append, List.length_take, List.length_take,
      List.length_ofFn, List.length_ofFn]
    have hj := hcr.hj_le
    have hk := hcr.hk_le
    have hjk := hcr.hsum
    omega
  constructor
  · rw [hsplit, List.take_append_of_le_length (le_of_eq hlen.symm),
      List.take_of_length_le (le_of_eq hlen)]
  · rw [hsplit, List.drop_append_of_le_length (le_of_eq hlen.symm),
      List.drop_of_length_le (le_of_eq hlen), List.nil_append]

/-! ### Algorithm 2: `Co_rank(i, A, B)` (`alg:coranking`, `main.tex`, lines 622–654) -/

/-- Output of Algorithm 2 (`Co_rank`): co-rank pair `(j, k)` together with exact element
comparison count `comps` and loop iteration count `iters`. -/
@[ext] structure CoRankOutput where
  /-- Co-rank in the first sorted sequence `A`. -/
  j : ℕ
  /-- Co-rank in the second sorted sequence `B`. -/
  k : ℕ
  /-- Exact number of element comparisons performed. -/
  comps : ℕ
  /-- Exact number of `repeat`-loop iterations executed. -/
  iters : ℕ

/-- Proof of the comment at `main.tex`, line 634: on the initial state `j = min i nA`,
`k = i - j`, the second branch guard `k > 0 ∧ j < nA` is always false, so `k_low` is never
read before being initialized in the first iteration. -/
theorem coRank_first_iter_kLow_safe (nA i : ℕ) :
    let j := min i nA
    let k := i - j
    ¬ (0 < k ∧ j < nA) := by
  dsimp only
  omega

/-- Subsequent iterations (`iter ≥ 2`) of the `repeat ... until found` loop of Algorithm 2
(`main.tex`, lines 636–652) once `kLow` has been initialized. -/
def coRankLoopAux {α : Type u} (le : α → α → Bool) {nA nB : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α)
    (j k jLow kLow comps iters : ℕ) : CoRankOutput :=
  if h1 : 0 < j ∧ j ≤ nA ∧ k < nB then
    if le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2.2⟩) = false then
      if _hprog : 0 < j - jLow ∧ 0 < k - kLow then
        let δ := (j - jLow + 1) / 2
        coRankLoopAux le getA getB (j - δ) (k + δ) jLow k (comps + 1) (iters + 1)
      else
        ⟨j, k, comps + 1, iters + 1⟩
    else if h2 : 0 < k ∧ k ≤ nB ∧ j < nA then
      if le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) = true then
        if _hprog : 0 < j - jLow ∧ 1 < k - kLow then
          let δ := (k - kLow + 1) / 2
          coRankLoopAux le getA getB (j + δ) (k - δ) j kLow (comps + 2) (iters + 1)
        else
          ⟨j, k, comps + 2, iters + 1⟩
      else
        ⟨j, k, comps + 2, iters + 1⟩
    else
      ⟨j, k, comps + 1, iters + 1⟩
  else if h2 : 0 < k ∧ k ≤ nB ∧ j < nA then
    if le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) = true then
      if _hprog : 0 < j - jLow ∧ 1 < k - kLow then
        let δ := (k - kLow + 1) / 2
        coRankLoopAux le getA getB (j + δ) (k - δ) j kLow (comps + 1) (iters + 1)
      else
        ⟨j, k, comps + 1, iters + 1⟩
    else
      ⟨j, k, comps + 1, iters + 1⟩
  else
    ⟨j, k, comps, iters + 1⟩
termination_by (j - jLow) + (k - kLow)
decreasing_by
  · omega
  · omega
  · omega

/-- Algorithm 2 (`alg:coranking`, `main.tex`, lines 622–654) on indexable sequences
`getA : Fin nA → α` and `getB : Fin nB → α` for target rank `i`. -/
def coRankFn {α : Type u} (le : α → α → Bool) {nA nB : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α) (i : ℕ) : CoRankOutput :=
  let j := min i nA
  let k := i - j
  let jLow := i - nB
  if h1 : 0 < j ∧ k < nB then
    if le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2⟩) = false then
      let δ := (j - jLow + 1) / 2
      coRankLoopAux le getA getB (j - δ) (k + δ) jLow k 1 1
    else
      ⟨j, k, 1, 1⟩
  else
    ⟨j, k, 0, 1⟩

/-- Algorithm 2 (`alg:coranking`) on two arrays `A` and `B`. -/
def coRank {α : Type u} (le : α → α → Bool) (i : ℕ) (A B : Array α) : CoRankOutput :=
  coRankFn le (fun t : Fin A.size ↦ A[t.1]) (fun t : Fin B.size ↦ B[t.1]) i

/-- Zero-copy slice version of Algorithm 2 (`alg:coranking`) operating directly on
subarrays `A[lo₁ .. lo₁ + n₁ - 1]` and `A[lo₂ .. lo₂ + n₂ - 1]` inside `A`. -/
@[expose] def coRankSlice {α : Type u} (le : α → α → Bool) (A : Array α)
    (lo₁ n₁ lo₂ n₂ i : ℕ) (h₁ : lo₁ + n₁ ≤ A.size) (h₂ : lo₂ + n₂ ≤ A.size) : CoRankOutput :=
  coRankFn le
    (fun t : Fin n₁ ↦ A[lo₁ + t.1]'(by omega))
    (fun t : Fin n₂ ↦ A[lo₂ + t.1]'(by omega)) i

/-- Semantic characterization equating `coRankSlice` with `coRankFn` on the indexed slices. -/
theorem coRankSlice_eq_coRankFn {α : Type u} (le : α → α → Bool) (A : Array α)
    (lo₁ n₁ lo₂ n₂ i : ℕ) (h₁ : lo₁ + n₁ ≤ A.size) (h₂ : lo₂ + n₂ ≤ A.size) :
    coRankSlice le A lo₁ n₁ lo₂ n₂ i h₁ h₂ =
      coRankFn le
        (fun t : Fin n₁ ↦ A[lo₁ + t.1]'(by omega))
        (fun t : Fin n₂ ↦ A[lo₂ + t.1]'(by omega)) i :=
  rfl

/-! ### Correctness and Exact Logarithmic Comparison Bound of Algorithm 2 -/

/-- Existence of a co-rank pair `(j*, k*)` for any sorted sequences `getA, getB` and
`i ≤ nA + nB`. -/
theorem exists_isCoRankFn {α : Type u} {le : α → α → Bool}
    {nA nB i : ℕ} (getA : Fin nA → α) (getB : Fin nB → α) (hi : i ≤ nA + nB) :
    ∃ j k, IsCoRankFn le getA getB i j k := by
  suffices h : ∀ d, d ≤ min i nA - (i - nB) →
      (∀ t, min i nA - d < t → t ≤ min i nA →
        ∃ (ht1 : 0 < t) (ht_le : t ≤ nA) (ht2 : i - t < nB),
          le (getA ⟨t - 1, by omega⟩) (getB ⟨i - t, ht2⟩) = false) →
      ∃ j k, IsCoRankFn le getA getB i j k by
    exact h 0 (Nat.zero_le _) (fun t ht1 ht2 ↦ by omega)
  intro d hd hviol
  induction hrem : min i nA - (i - nB) - d generalizing d with
  | zero =>
    set j := min i nA - d
    set k := i - j
    refine ⟨j, k, ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
    · intro hj0 hk_lt
      omega
    · intro hk0 hj_lt
      have ht_le : j + 1 ≤ min i nA := by omega
      obtain ⟨_, _, ht2, hfalse⟩ := hviol (j + 1) (by omega) ht_le
      have hidx : i - (j + 1) = k - 1 := by omega
      simpa [hidx] using hfalse
  | succ rem' ih =>
    set j := min i nA - d
    set k := i - j
    by_cases hcond1 : 0 < j ∧ k < nB
    · cases hcmp : le (getA ⟨j - 1, by omega⟩) (getB ⟨k, hcond1.2⟩) with
      | true =>
        refine ⟨j, k, ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
        · intro _ _
          exact hcmp
        · intro hk0 hj_lt
          have ht_le : j + 1 ≤ min i nA := by omega
          obtain ⟨_, _, ht2, hfalse⟩ := hviol (j + 1) (by omega) ht_le
          have hidx : i - (j + 1) = k - 1 := by omega
          simpa [hidx] using hfalse
      | false =>
        refine ih (d + 1) (by omega) ?_ (by omega)
        intro t ht1 ht2
        rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp ht1) with hteq | htlt
        · have ht_eq : t = j := by omega
          subst ht_eq
          exact ⟨hcond1.1, by omega, hcond1.2, hcmp⟩
        · exact hviol t (by omega) ht2
    · refine ⟨j, k, ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
      · intro hj0 hk_lt
        exact absurd ⟨hj0, hk_lt⟩ hcond1
      · intro hk0 hj_lt
        have ht_le : j + 1 ≤ min i nA := by omega
        obtain ⟨_, _, ht2, hfalse⟩ := hviol (j + 1) (by omega) ht_le
        have hidx : i - (j + 1) = k - 1 := by omega
        simpa [hidx] using hfalse

private theorem coRankLoopAux_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i jStar kStar : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB)
    (hstar : IsCoRankFn le getA getB i jStar kStar) :
    ∀ (D : ℕ) (j k jLow kLow comps iters : ℕ),
      (j - jLow) + (k - kLow) = D →
      j ≤ nA → k ≤ nB → j + k = i →
      i ≤ jLow + nB → i ≤ kLow + nA →
      jLow ≤ j → kLow < k →
      jLow ≤ jStar → kLow < kStar →
      (j - jLow) ≤ (k - kLow) + 1 → (k - kLow) ≤ (j - jLow) + 1 →
      let res := coRankLoopAux le getA getB j k jLow kLow comps iters
      res.j = jStar ∧ res.k = kStar ∧
      res.comps ≤ comps + 2 * (Nat.clog 2 D + 1) := by
  have hjStar_le := hstar.hj_le
  have hkStar_le := hstar.hk_le
  have hstar_sum := hstar.hsum
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro j k jLow kLow comps iters hD hj_le hk_le hjk hi_jLow hi_kLow hjLow_le hkLow_lt
      hjStar_ge hkStar_gt hLR hRL
    have hD_pos : 1 ≤ D := by omega
    have hcond1_implies : ∀ (hj0 : 0 < j) (hk_lt : k < nB),
        le (getA ⟨j - 1, by omega⟩) (getB ⟨k, hk_lt⟩) = false → jStar < j := by
      intro hj0 hk_lt hfalse
      by_contra hge
      have h1 : le (getA ⟨j - 1, by omega⟩) (getA ⟨jStar - 1, by omega⟩) = true :=
        hA ⟨j - 1, by omega⟩ ⟨jStar - 1, by omega⟩ (by dsimp; omega)
      have h2 : le (getA ⟨jStar - 1, by omega⟩) (getB ⟨kStar, by omega⟩) = true :=
        hstar.hcond1 (by omega) (by omega)
      have h3 : le (getB ⟨kStar, by omega⟩) (getB ⟨k, hk_lt⟩) = true :=
        hB ⟨kStar, by omega⟩ ⟨k, hk_lt⟩ (by dsimp; omega)
      have htr := hle.trans _ _ _ (hle.trans _ _ _ h1 h2) h3
      rw [hfalse] at htr
      exact Bool.noConfusion htr
    have hcond2_implies : ∀ (hk0 : 0 < k) (hj_lt : j < nA),
        le (getA ⟨j, hj_lt⟩) (getB ⟨k - 1, by omega⟩) = true → j < jStar := by
      intro hk0 hj_lt htrue
      by_contra hge
      have h1 : le (getA ⟨jStar, by omega⟩) (getA ⟨j, hj_lt⟩) = true :=
        hA ⟨jStar, by omega⟩ ⟨j, hj_lt⟩ (by dsimp; omega)
      have h2 : le (getB ⟨k - 1, by omega⟩) (getB ⟨kStar - 1, by omega⟩) = true :=
        hB ⟨k - 1, by omega⟩ ⟨kStar - 1, by omega⟩ (by dsimp; omega)
      have htr := hle.trans _ _ _ (hle.trans _ _ _ h1 htrue) h2
      have hfalse := hstar.hcond2 (by omega) (by omega)
      rw [hfalse] at htr
      exact Bool.noConfusion htr
    have hD_le_clog : ∀ D' : ℕ, 1 ≤ D' → D' ≤ (D + 1) / 2 → 2 ≤ D →
        Nat.clog 2 D' + 1 ≤ Nat.clog 2 D := by
      intro D' _ hD' hD2
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 hD') 1).trans
        (nat_clog2_ceil_half_add_one_le hD2)
    dsimp only
    unfold coRankLoopAux
    by_cases h1 : 0 < j ∧ j ≤ nA ∧ k < nB
    · rw [dite_eq_left h1]
      cases hcmp1 : le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2.2⟩) with
      | false =>
        simp only [↓reduceIte]
        have hjStar_lt : jStar < j := hcond1_implies h1.1 h1.2.2 hcmp1
        have hprog : 0 < j - jLow ∧ 0 < k - kLow := by omega
        rw [dite_eq_left hprog]
        set δ := (j - jLow + 1) / 2
        set D' := j - jLow
        have hD'_lt : D' < D := by omega
        have hD2 : 2 ≤ D := by omega
        have hD'_half : D' ≤ (D + 1) / 2 := by omega
        have hrec := ih D' hD'_lt (j - δ) (k + δ) jLow k (comps + 1) (iters + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hjStar_ge (by omega) (by omega) (by omega)
        have hclog := hD_le_clog D' (by omega) hD'_half hD2
        dsimp only at hrec
        exact ⟨hrec.1, hrec.2.1, by omega⟩
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
        · rw [dite_eq_left h2]
          cases hcmp2 : le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) with
          | true =>
            simp only [↓reduceIte]
            have hjStar_gt : j < jStar := hcond2_implies h2.1 h2.2.2 hcmp2
            have hprog : 0 < j - jLow ∧ 1 < k - kLow := by omega
            rw [dite_eq_left hprog]
            set δ := (k - kLow + 1) / 2
            set D' := k - kLow
            have hD'_lt : D' < D := by omega
            have hD2 : 2 ≤ D := by omega
            have hD'_half : D' ≤ (D + 1) / 2 := by omega
            have hrec := ih D' hD'_lt (j + δ) (k - δ) j kLow (comps + 2) (iters + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hclog := hD_le_clog D' (by omega) hD'_half hD2
            dsimp only at hrec
            exact ⟨hrec.1, hrec.2.1, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hcr : IsCoRankFn le getA getB i j k :=
              ⟨hj_le, hk_le, hjk, fun _ _ ↦ hcmp1, fun _ _ ↦ hcmp2⟩
            have heq := isCoRankFn_unique hle hA hB hcr hstar
            exact ⟨heq.1, heq.2, by omega⟩
        · rw [dite_eq_right h2]
          have hcr : IsCoRankFn le getA getB i j k :=
            ⟨hj_le, hk_le, hjk, fun _ _ ↦ hcmp1, fun hk0 hj_lt ↦ absurd ⟨hk0, hk_le, hj_lt⟩ h2⟩
          have heq := isCoRankFn_unique hle hA hB hcr hstar
          exact ⟨heq.1, heq.2, by dsimp; omega⟩
    · rw [dite_eq_right h1]
      by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
      · rw [dite_eq_left h2]
        cases hcmp2 : le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) with
        | true =>
          simp only [↓reduceIte]
          have hjStar_gt : j < jStar := hcond2_implies h2.1 h2.2.2 hcmp2
          have hprog : 0 < j - jLow ∧ 1 < k - kLow := by omega
          rw [dite_eq_left hprog]
          set δ := (k - kLow + 1) / 2
          set D' := k - kLow
          have hD'_lt : D' < D := by omega
          have hD2 : 2 ≤ D := by omega
          have hD'_half : D' ≤ (D + 1) / 2 := by omega
          have hrec := ih D' hD'_lt (j + δ) (k - δ) j kLow (comps + 1) (iters + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hclog := hD_le_clog D' (by omega) hD'_half hD2
          dsimp only at hrec
          exact ⟨hrec.1, hrec.2.1, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcr : IsCoRankFn le getA getB i j k :=
            ⟨hj_le, hk_le, hjk, fun hj0 hk_lt ↦ absurd ⟨hj0, hj_le, hk_lt⟩ h1, fun _ _ ↦ hcmp2⟩
          have heq := isCoRankFn_unique hle hA hB hcr hstar
          exact ⟨heq.1, heq.2, by omega⟩
      · rw [dite_eq_right h2]
        have hcr : IsCoRankFn le getA getB i j k :=
          ⟨hj_le, hk_le, hjk, fun hj0 hk_lt ↦ absurd ⟨hj0, hj_le, hk_lt⟩ h1,
            fun hk0 hj_lt ↦ absurd ⟨hk0, hk_le, hj_lt⟩ h2⟩
        have heq := isCoRankFn_unique hle hA hB hcr hstar
        exact ⟨heq.1, heq.2, by dsimp; omega⟩

/-- Main correctness and comparison-count theorem for Algorithm 2 (`alg:coranking`,
`main.tex`, lines 485–495, 622–654): for sorted sequences `getA, getB` and `i ≤ nA + nB`,
`coRankFn` computes the unique co-rank `(j, k)` using at most
`2 * Nat.clog 2 (min i nA - (i - nB)) + 3` comparisons (and `0` if `nA = 0` or `nB = 0`). -/
theorem coRankFn_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB) (hi : i ≤ nA + nB) :
    let res := coRankFn le getA getB i
    IsCoRankFn le getA getB i res.j res.k ∧
    res.comps ≤ 2 * Nat.clog 2 (min i nA - (i - nB)) + 3 ∧
    (nA = 0 ∨ nB = 0 → res.comps = 0) := by
  obtain ⟨jStar, kStar, hstar⟩ := exists_isCoRankFn (le := le) getA getB hi
  have hjStar_le := hstar.hj_le
  have hkStar_le := hstar.hk_le
  have hstar_sum := hstar.hsum
  set j := min i nA
  set k := i - j
  set jLow := i - nB
  have hno_else : ¬ (0 < k ∧ j < nA) := coRank_first_iter_kLow_safe nA i
  dsimp only
  unfold coRankFn
  dsimp only
  by_cases h1 : 0 < j ∧ k < nB
  · rw [dite_eq_left h1]
    cases hcmp1 : le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2⟩) with
    | false =>
      simp only [↓reduceIte]
      have hjStar_lt : jStar < j := by
        by_contra hge
        have hj_eq : jStar = j := by omega
        have hk_eq : kStar = k := by omega
        have h1' := hstar.hcond1 (by omega) (by omega)
        simp only [hj_eq, hk_eq] at h1'
        rw [hcmp1] at h1'
        exact Bool.noConfusion h1'
      set δ := (j - jLow + 1) / 2
      have haux := coRankLoopAux_spec hle hA hB hstar (j - jLow)
        (j - δ) (k + δ) jLow k 1 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at haux
      have hcomps : (coRankLoopAux le getA getB (min i nA - δ) (i - min i nA + δ)
          (i - nB) (i - min i nA) 1 1).comps ≤ 2 * Nat.clog 2 (min i nA - (i - nB)) + 3 := by
        change (coRankLoopAux le getA getB (j - δ) (k + δ) jLow k 1 1).comps ≤
          2 * Nat.clog 2 (j - jLow) + 3
        have h2 := haux.2.2
        omega
      refine ⟨?_, hcomps, fun h0 ↦ by omega⟩
      rw [haux.1, haux.2.1]
      exact hstar
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨⟨by omega, by omega, by omega, fun _ _ ↦ hcmp1,
        fun hk0 hj_lt ↦ absurd ⟨hk0, hj_lt⟩ hno_else⟩, by omega, fun h0 ↦ by omega⟩
  · rw [dite_eq_right h1]
    dsimp only
    refine ⟨⟨by omega, by omega, by omega, fun hj0 hk_lt ↦ absurd ⟨hj0, hk_lt⟩ h1,
      fun hk0 hj_lt ↦ absurd ⟨hk0, hj_lt⟩ hno_else⟩, by omega, fun _ ↦ rfl⟩

/-- Comparison upper bound for `coRankFn` in terms of `Nat.log 2 (min nA nB)`:
at most `2 * Nat.log 2 (min nA nB) + 5` comparisons. -/
theorem coRankFn_comps_le_log_min {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {nA nB i : ℕ}
    {getA : Fin nA → α} {getB : Fin nB → α}
    (hA : IsSortedFn le getA) (hB : IsSortedFn le getB) (hi : i ≤ nA + nB) :
    (coRankFn le getA getB i).comps ≤ 2 * Nat.log 2 (min nA nB) + 5 := by
  have hspec := coRankFn_spec hle hA hB hi
  have hspan : min i nA - (i - nB) ≤ min nA nB := by omega
  have hclog_mono : Nat.clog 2 (min i nA - (i - nB)) ≤ Nat.clog 2 (min nA nB) :=
    Nat.clog_mono_right 2 hspan
  have hclog_log : Nat.clog 2 (min nA nB) ≤ Nat.log 2 (min nA nB) + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (min nA nB))
  omega

/-- Array-level specification of Algorithm 2 (`coRank`). -/
theorem coRank_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {A B : Array α} {i : ℕ}
    (hA : IsSortedArray le A) (hB : IsSortedArray le B) (hi : i ≤ A.size + B.size) :
    let res := coRank le i A B
    IsCoRank le A B i res.j res.k ∧
    res.comps ≤ 2 * Nat.log 2 (min A.size B.size) + 5 ∧
    (A.size = 0 ∨ B.size = 0 → res.comps = 0) := by
  have hA' : IsSortedFn le (fun t : Fin A.size ↦ A[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle]
    have hof : List.ofFn (fun t : Fin A.size ↦ A[t.1]) = A.toList := by
      apply List.ext_getElem <;> simp
    rwa [hof]
  have hB' : IsSortedFn le (fun t : Fin B.size ↦ B[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle]
    have hof : List.ofFn (fun t : Fin B.size ↦ B[t.1]) = B.toList := by
      apply List.ext_getElem <;> simp
    rwa [hof]
  have h1 := coRankFn_spec hle hA' hB' hi
  have h2 := coRankFn_comps_le_log_min hle hA' hB' hi
  exact ⟨h1.1, h2, h1.2.2⟩

/-- Asymptotic `O(log n)` comparison complexity of Algorithm 2 (`main.tex`, lines 487, 626). -/
theorem coRank_comps_isBigO :
    (fun n : ℕ ↦ ((2 * Nat.log 2 n + 5 : ℕ) : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hlog := isBigO_nat_log2_real_log
  rw [Asymptotics.isBigO_iff] at hlog ⊢
  obtain ⟨K, hK⟩ := hlog
  refine ⟨2 * max K 0 + 5, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hKn hn
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil (Real.exp 1)
      have hn' : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg] at hKn ⊢
  push_cast
  have hKm : K ≤ max K 0 := le_max_left K 0
  nlinarith

/-! ### Selection Side Note (`main.tex`, lines 656–662) -/

/-- Logarithmic-time selection of the `i`-th element (`0 ≤ i < A.size + B.size`) of the
merged sorted array using `coRank` (`main.tex`, lines 656–662). -/
def selectMerged {α : Type u} (le : α → α → Bool) (i : ℕ) (A B : Array α) : Option α :=
  let res := coRank le i A B
  match A[res.j]?, B[res.k]? with
  | some a, some b => some (if le a b then a else b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- Correctness of co-rank selection (`main.tex`, lines 656–662): for sorted `A, B` and
`i < A.size + B.size`, `selectMerged le i A B` returns `(List.merge A.toList B.toList le)[i]`. -/
theorem selectMerged_eq_getElem_merge {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {A B : Array α} {i : ℕ}
    (hA : IsSortedArray le A) (hB : IsSortedArray le B) (hi : i < A.size + B.size) :
    selectMerged le i A B = (List.merge A.toList B.toList le)[i]? := by
  have hofA : List.ofFn (fun t : Fin A.size ↦ A[t.1]) = A.toList := by
    apply List.ext_getElem <;> simp
  have hofB : List.ofFn (fun t : Fin B.size ↦ B[t.1]) = B.toList := by
    apply List.ext_getElem <;> simp
  have hA' : IsSortedFn le (fun t : Fin A.size ↦ A[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle, hofA]
    exact hA
  have hB' : IsSortedFn le (fun t : Fin B.size ↦ B[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle, hofB]
    exact hB
  set res := coRank le i A B
  have hcr : IsCoRank le A B i res.j res.k := (coRank_spec hle hA hB (le_of_lt hi)).1
  have hdrop := (list_merge_take_drop_of_isCoRankFn hle hA' hB' hcr).2
  rw [hofA, hofB] at hdrop
  have hhead : (List.merge A.toList B.toList le)[i]? =
      ((List.merge A.toList B.toList le).drop i).head? := by
    rw [List.head?_drop]
  rw [hhead, hdrop]
  unfold selectMerged
  dsimp only
  have hj_le : res.j ≤ A.size := hcr.hj_le
  have hk_le : res.k ≤ B.size := hcr.hk_le
  have hjk : res.j + res.k = i := hcr.hsum
  by_cases hj : res.j < A.size <;> by_cases hk : res.k < B.size
  · have hA_drop : A.toList.drop res.j = A[res.j]'hj :: A.toList.drop (res.j + 1) :=
      List.drop_eq_getElem_cons (by simpa using hj)
    have hB_drop : B.toList.drop res.k = B[res.k]'hk :: B.toList.drop (res.k + 1) :=
      List.drop_eq_getElem_cons (by simpa using hk)
    rw [getElem?_pos A res.j hj, getElem?_pos B res.k hk, hA_drop, hB_drop, List.cons_merge_cons]
    split_ifs with hcmp <;> simp [hcmp]
  · have hk_eq : res.k = B.size := by omega
    have hA_drop : A.toList.drop res.j = A[res.j]'hj :: A.toList.drop (res.j + 1) :=
      List.drop_eq_getElem_cons (by simpa using hj)
    have hB_drop : B.toList.drop res.k = [] := List.drop_eq_nil_of_le (by simp [hk_eq])
    rw [getElem?_pos A res.j hj, getElem?_neg B res.k (by omega), hA_drop, hB_drop]
    simp
  · have hj_eq : res.j = A.size := by omega
    have hA_drop : A.toList.drop res.j = [] := List.drop_eq_nil_of_le (by simp [hj_eq])
    have hB_drop : B.toList.drop res.k = B[res.k]'hk :: B.toList.drop (res.k + 1) :=
      List.drop_eq_getElem_cons (by simpa using hk)
    rw [getElem?_neg A res.j (by omega), getElem?_pos B res.k hk, hA_drop, hB_drop]
    simp
  · omega

/-! ### Figure 1 Concrete Co-Ranking Witness (`fig:co-ranking`, `main.tex:496–597`) -/

/-- Exact 18-element array `A` (scaled by `100`) from Figure 1 (`fig:co-ranking`,
`main.tex`, lines 510–519). -/
@[expose] def fig1A : Array ℕ :=
  #[5, 10, 15, 15, 20, 30, 40, 40, 40, 50, 60, 60, 65, 70, 75, 80, 95, 95]

/-- Exact 24-element array `B` (scaled by `100`) from Figure 1 (`fig:co-ranking`,
`main.tex`, lines 533–541). -/
@[expose] def fig1B : Array ℕ :=
  #[10, 15, 20, 20, 30, 40, 40, 50, 50, 50, 60, 65, 65, 65, 65, 65, 70, 75, 75, 80, 85, 85, 90, 95]

/-- Figure 1 verification (`fig:co-ranking`, `main.tex`, lines 496–597): for `n_A = 18`,
`n_B = 24`, and target rank `i = 22`, Algorithm 2 returns `(j, k) = (12, 10)`. -/
theorem coRank_figure1_example :
    let res := coRank (fun a b : ℕ ↦ decide (a ≤ b)) 22 fig1A fig1B
    res.j = 12 ∧ res.k = 10 := by
  have hle : IsTotalPreorder (fun a b : ℕ ↦ decide (a ≤ b)) := isTotalPreorder_of_linearOrder
  have hA : IsSortedArray (fun a b : ℕ ↦ decide (a ≤ b)) fig1A := by
    unfold IsSortedArray; decide
  have hB : IsSortedArray (fun a b : ℕ ↦ decide (a ≤ b)) fig1B := by
    unfold IsSortedArray; decide
  have hcr1 := (coRank_spec hle hA hB (by decide : 22 ≤ fig1A.size + fig1B.size)).1
  have hcr2 : IsCoRank (fun a b : ℕ ↦ decide (a ≤ b)) fig1A fig1B 22 12 10 :=
    ⟨by decide, by decide, by decide,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hA' : IsSortedFn (fun a b : ℕ ↦ decide (a ≤ b)) (fun t : Fin fig1A.size ↦ fig1A[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle]
    have hof : List.ofFn (fun t : Fin fig1A.size ↦ fig1A[t.1]) = fig1A.toList := by
      apply List.ext_getElem <;> simp
    rwa [hof]
  have hB' : IsSortedFn (fun a b : ℕ ↦ decide (a ≤ b)) (fun t : Fin fig1B.size ↦ fig1B[t.1]) := by
    rw [isSortedFn_iff_pairwise_ofFn hle]
    have hof : List.ofFn (fun t : Fin fig1B.size ↦ fig1B[t.1]) = fig1B.toList := by
      apply List.ext_getElem <;> simp
    rwa [hof]
  exact isCoRankFn_unique hle hA' hB' hcr1 hcr2

/-! ### Query-Model Co-Ranking (`Cslib.Query.FreeM (LEQuery α)`) -/

/-- Query-model inner loop of Algorithm 2 over `Cslib.Query.FreeM (LEQuery α)`. -/
def coRankLoopAuxQ {α : Type} {nA nB : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α)
    (j k jLow kLow : ℕ) : FreeM (LEQuery α) (ℕ × ℕ) :=
  if h1 : 0 < j ∧ j ≤ nA ∧ k < nB then do
    if !(← LEQuery.ask (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2.2⟩)) then
      if _hprog : 0 < j - jLow ∧ 0 < k - kLow then
        let δ := (j - jLow + 1) / 2
        coRankLoopAuxQ getA getB (j - δ) (k + δ) jLow k
      else
        pure (j, k)
    else if h2 : 0 < k ∧ k ≤ nB ∧ j < nA then do
      if ← LEQuery.ask (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) then
        if _hprog : 0 < j - jLow ∧ 1 < k - kLow then
          let δ := (k - kLow + 1) / 2
          coRankLoopAuxQ getA getB (j + δ) (k - δ) j kLow
        else
          pure (j, k)
      else
        pure (j, k)
    else
      pure (j, k)
  else if h2 : 0 < k ∧ k ≤ nB ∧ j < nA then do
    if ← LEQuery.ask (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) then
      if _hprog : 0 < j - jLow ∧ 1 < k - kLow then
        let δ := (k - kLow + 1) / 2
        coRankLoopAuxQ getA getB (j + δ) (k - δ) j kLow
      else
        pure (j, k)
    else
      pure (j, k)
  else
    pure (j, k)
termination_by (j - jLow) + (k - kLow)
decreasing_by
  · omega
  · omega
  · omega

/-- Query-model Algorithm 2 (`Co_rank`) over `Cslib.Query.FreeM (LEQuery α)`. -/
def coRankFnQ {α : Type} {nA nB : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α) (i : ℕ) : FreeM (LEQuery α) (ℕ × ℕ) :=
  let j := min i nA
  let k := i - j
  let jLow := i - nB
  if h1 : 0 < j ∧ k < nB then do
    if !(← LEQuery.ask (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2⟩)) then
      let δ := (j - jLow + 1) / 2
      coRankLoopAuxQ getA getB (j - δ) (k + δ) jLow k
    else
      pure (j, k)
  else
    pure (j, k)

private theorem coRankLoopAuxQ_eval_and_count {α : Type} {nA nB : ℕ}
    (oracle : {ι : Type} → LEQuery α ι → ι)
    (getA : Fin nA → α) (getB : Fin nB → α)
    (j k jLow kLow comps iters : ℕ) :
    let le : α → α → Bool := fun a b ↦ oracle (.le a b)
    let res := coRankLoopAux le getA getB j k jLow kLow comps iters
    (coRankLoopAuxQ getA getB j k jLow kLow).eval oracle = (res.j, res.k) ∧
    (coRankLoopAuxQ getA getB j k jLow kLow).countQueries oracle + comps = res.comps := by
  dsimp only
  unfold coRankLoopAuxQ coRankLoopAux
  by_cases h1 : 0 < j ∧ j ≤ nA ∧ k < nB
  · rw [dite_eq_left h1, dite_eq_left h1]
    simp only [FreeM.eval_liftBind, FreeM.countQueries_liftBind]
    rcases Bool.eq_false_or_eq_true (oracle (.le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2.2⟩)))
      with hcmp1 | hcmp1
    · simp only [hcmp1, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
      · rw [dite_eq_left h2, dite_eq_left h2]
        simp only [FreeM.eval_liftBind, FreeM.countQueries_liftBind]
        rcases Bool.eq_false_or_eq_true (oracle (.le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩)))
          with hcmp2 | hcmp2
        · simp only [hcmp2, ↓reduceIte]
          by_cases hprog : 0 < j - jLow ∧ 1 < k - kLow
          · rw [dite_eq_left hprog, dite_eq_left hprog]
            have hih := coRankLoopAuxQ_eval_and_count oracle getA getB
              (j + (k - kLow + 1) / 2) (k - (k - kLow + 1) / 2) j kLow (comps + 2) (iters + 1)
            exact ⟨hih.1, by omega⟩
          · rw [dite_eq_right hprog, dite_eq_right hprog]
            exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
        · simp only [hcmp2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
      · rw [dite_eq_right h2, dite_eq_right h2]
        exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
    · simp only [hcmp1, Bool.not_false, ↓reduceIte]
      by_cases hprog : 0 < j - jLow ∧ 0 < k - kLow
      · rw [dite_eq_left hprog, dite_eq_left hprog]
        have hih := coRankLoopAuxQ_eval_and_count oracle getA getB
          (j - (j - jLow + 1) / 2) (k + (j - jLow + 1) / 2) jLow k (comps + 1) (iters + 1)
        exact ⟨hih.1, by omega⟩
      · rw [dite_eq_right hprog, dite_eq_right hprog]
        exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
    · rw [dite_eq_left h2, dite_eq_left h2]
      simp only [FreeM.eval_liftBind, FreeM.countQueries_liftBind]
      rcases Bool.eq_false_or_eq_true (oracle (.le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩)))
        with hcmp2 | hcmp2
      · simp only [hcmp2, ↓reduceIte]
        by_cases hprog : 0 < j - jLow ∧ 1 < k - kLow
        · rw [dite_eq_left hprog, dite_eq_left hprog]
          have hih := coRankLoopAuxQ_eval_and_count oracle getA getB
            (j + (k - kLow + 1) / 2) (k - (k - kLow + 1) / 2) j kLow (comps + 1) (iters + 1)
          exact ⟨hih.1, by omega⟩
        · rw [dite_eq_right hprog, dite_eq_right hprog]
          exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
      · simp only [hcmp2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, by simp [FreeM.countQueries_pure]; omega⟩
    · rw [dite_eq_right h2, dite_eq_right h2]
      exact ⟨rfl, by simp [FreeM.countQueries_pure]⟩
termination_by (j - jLow) + (k - kLow)
decreasing_by
  · omega
  · omega
  · omega

/-- Query-model `coRankFnQ` agrees identically with `coRankFn` in both output `(j, k)` and
exact number of comparison queries. -/
theorem coRankFnQ_eval_and_count {α : Type} {nA nB : ℕ}
    (oracle : {ι : Type} → LEQuery α ι → ι)
    (getA : Fin nA → α) (getB : Fin nB → α) (i : ℕ) :
    let le : α → α → Bool := fun a b ↦ oracle (.le a b)
    let res := coRankFn le getA getB i
    (coRankFnQ getA getB i).eval oracle = (res.j, res.k) ∧
    (coRankFnQ getA getB i).countQueries oracle = res.comps := by
  dsimp only
  unfold coRankFnQ coRankFn
  dsimp only
  by_cases h1 : 0 < min i nA ∧ i - min i nA < nB
  · rw [dite_eq_left h1, dite_eq_left h1]
    simp only [FreeM.eval_liftBind, FreeM.countQueries_liftBind]
    rcases Bool.eq_false_or_eq_true
        (oracle (.le (getA ⟨min i nA - 1, by omega⟩) (getB ⟨i - min i nA, h1.2⟩)))
      with hcmp1 | hcmp1
    · simp only [hcmp1, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      exact ⟨rfl, by simp [FreeM.countQueries_pure]⟩
    · simp only [hcmp1, Bool.not_false, ↓reduceIte]
      have haux := coRankLoopAuxQ_eval_and_count oracle getA getB
        (min i nA - (min i nA - (i - nB) + 1) / 2)
        (i - min i nA + (min i nA - (i - nB) + 1) / 2)
        (i - nB) (i - min i nA) 1 1
      exact ⟨haux.1, by omega⟩
  · rw [dite_eq_right h1, dite_eq_right h1]
    exact ⟨rfl, by simp [FreeM.countQueries_pure]⟩

private theorem coRankLoopAux_unconditional {α : Type u} (le : α → α → Bool) {nA nB i : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α) :
    ∀ (D : ℕ) (j k jLow kLow comps iters : ℕ),
      (j - jLow) + (k - kLow) = D →
      jLow ≤ j → kLow ≤ k →
      j - jLow ≤ (k - kLow) + 1 → k - kLow ≤ (j - jLow) + 1 →
      j + k = i → i ≤ jLow + nB → i ≤ kLow + nA →
      let res := coRankLoopAux le getA getB j k jLow kLow comps iters
      res.j ≤ nA ∧ res.k ≤ nB ∧ res.j + res.k = i ∧
      res.comps ≤ comps + 2 * Nat.clog 2 D + 2 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro j k jLow kLow comps iters hD hjLow hkLow hbal1 hbal2 hsum hiB hiA
    have hD_le_clog : ∀ D' : ℕ, 1 ≤ D' → D' ≤ (D + 1) / 2 → 2 ≤ D →
        Nat.clog 2 D' + 1 ≤ Nat.clog 2 D := by
      intro D' _ hD' hD2
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 hD') 1).trans
        (nat_clog2_ceil_half_add_one_le hD2)
    dsimp only
    unfold coRankLoopAux
    by_cases h1 : 0 < j ∧ j ≤ nA ∧ k < nB
    · rw [dite_eq_left h1]
      cases le (getA ⟨j - 1, by omega⟩) (getB ⟨k, h1.2.2⟩) with
      | false =>
        simp only [↓reduceIte]
        by_cases hprog : 0 < j - jLow ∧ 0 < k - kLow
        · rw [dite_eq_left hprog]
          set δ := (j - jLow + 1) / 2
          set D' := j - jLow
          have hrec := ih D' (by omega) (j - δ) (k + δ) jLow k (comps + 1) (iters + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          have hclog := hD_le_clog D' (by omega) (by omega) (by omega)
          dsimp only at hrec
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega⟩
        · rw [dite_eq_right hprog]
          dsimp only
          exact ⟨by omega, by omega, hsum, by omega⟩
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
        · rw [dite_eq_left h2]
          cases le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) with
          | true =>
            simp only [↓reduceIte]
            by_cases hprog : 0 < j - jLow ∧ 1 < k - kLow
            · rw [dite_eq_left hprog]
              set δ := (k - kLow + 1) / 2
              set D' := k - kLow
              have hrec := ih D' (by omega) (j + δ) (k - δ) j kLow (comps + 2) (iters + 1)
                (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega)
              have hclog := hD_le_clog D' (by omega) (by omega) (by omega)
              dsimp only at hrec
              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega⟩
            · rw [dite_eq_right hprog]
              dsimp only
              exact ⟨by omega, by omega, hsum, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, hsum, by omega⟩
        · rw [dite_eq_right h2]
          dsimp only
          exact ⟨by omega, by omega, hsum, by omega⟩
    · rw [dite_eq_right h1]
      by_cases h2 : 0 < k ∧ k ≤ nB ∧ j < nA
      · rw [dite_eq_left h2]
        cases le (getA ⟨j, h2.2.2⟩) (getB ⟨k - 1, by omega⟩) with
        | true =>
          simp only [↓reduceIte]
          by_cases hprog : 0 < j - jLow ∧ 1 < k - kLow
          · rw [dite_eq_left hprog]
            set δ := (k - kLow + 1) / 2
            set D' := k - kLow
            have hrec := ih D' (by omega) (j + δ) (k - δ) j kLow (comps + 1) (iters + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            have hclog := hD_le_clog D' (by omega) (by omega) (by omega)
            dsimp only at hrec
            exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega⟩
          · rw [dite_eq_right hprog]
            dsimp only
            exact ⟨by omega, by omega, hsum, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega, hsum, by omega⟩
      · rw [dite_eq_right h2]
        dsimp only
        exact ⟨by omega, by omega, hsum, by omega⟩

/-- Unconditional structural and logarithmic comparison-count guarantee of Algorithm 2
(`coRankFn`) for **any** boolean comparator `le` (without requiring `le` to be a total preorder
or the inputs to be sorted). Used for `Cslib.Query.UpperBound` over arbitrary oracles. -/
theorem coRankFn_unconditional {α : Type u} (le : α → α → Bool) {nA nB i : ℕ}
    (getA : Fin nA → α) (getB : Fin nB → α) (hi : i ≤ nA + nB) :
    let res := coRankFn le getA getB i
    res.j ≤ nA ∧ res.k ≤ nB ∧ res.j + res.k = i ∧
    res.comps ≤ 2 * Nat.log 2 (min nA nB) + 5 := by
  dsimp only
  unfold coRankFn
  dsimp only
  have hspan_le : min i nA - (i - nB) ≤ min nA nB := by omega
  have hclog_log : Nat.clog 2 (min nA nB) ≤ Nat.log 2 (min nA nB) + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) _)
  have hclog_le : Nat.clog 2 (min i nA - (i - nB)) ≤ Nat.log 2 (min nA nB) + 1 :=
    (Nat.clog_mono_right 2 hspan_le).trans hclog_log
  by_cases h1 : 0 < min i nA ∧ i - min i nA < nB
  · rw [dite_eq_left h1]
    cases le (getA ⟨min i nA - 1, by omega⟩) (getB ⟨i - min i nA, h1.2⟩) with
    | false =>
      simp only [↓reduceIte]
      set j0 := min i nA
      set k0 := i - j0
      set jLow0 := i - nB
      set D0 := j0 - jLow0
      set δ := (D0 + 1) / 2
      have haux := coRankLoopAux_unconditional le (i := i) getA getB D0
        (j0 - δ) (k0 + δ) jLow0 k0 1 1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      dsimp only at haux
      exact ⟨haux.1, haux.2.1, haux.2.2.1, by omega⟩
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [dite_eq_right h1]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Unconditional bounds for `coRankSlice` under any boolean comparator `le`. -/
theorem coRankSlice_unconditional {α : Type u} (le : α → α → Bool) (A : Array α)
    (lo₁ n₁ lo₂ n₂ i : ℕ) (h₁ : lo₁ + n₁ ≤ A.size) (h₂ : lo₂ + n₂ ≤ A.size)
    (hi : i ≤ n₁ + n₂) :
    let res := coRankSlice le A lo₁ n₁ lo₂ n₂ i h₁ h₂
    res.j ≤ n₁ ∧ res.k ≤ n₂ ∧ res.j + res.k = i ∧
    res.comps ≤ 2 * Nat.log 2 (min n₁ n₂) + 5 :=
  coRankFn_unconditional le
    (fun t : Fin n₁ ↦ A[lo₁ + t.1]'(by omega))
    (fun t : Fin n₂ ↦ A[lo₂ + t.1]'(by omega)) hi

end Papers.arxiv_2509_24540
