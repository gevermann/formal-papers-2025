module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2511_16812.LinkTypes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Bar States, State-Count Bounds (Lemma 4), and Dependent-Index Extraction

Provides the per-bar and per-bag state spaces for Section 5 of `arXiv:2511.16812`:

- `BarState`, `extractBarState`, `enumFinFn`, `enumBarStates`: dependent-block placement states and
  exact duplicate-free enumerators.
- `LinkedBarChart.semDepLeftIdxs`, `LinkedBarChart.semDepRightIdxs`, `LinkedBarChart.BarStateAt`,
  `LinkedBarChart.BagState`: bar and bag state types indexed by dependent links.
- **Lemma 4** (`card_barStateAt_le`, `card_bagState_le`):
  `|BarStateAt v| ≤ Δ ^ δ` and `|BagState bag| ≤ Δ ^ (3 * δ)` for `|bag| ≤ 3`, where
  `Δ = G.maxDegree` and `δ = G.maxDepDegree`.
- `LinkedBarChart.buildDepIdxs`: computes sorted dependent-block index lists `depL`, `depR` for
  all bars in `n + 2 m` ticks (`O(n + m)`) from an `AugmentedChart G`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Bar States, Enumerators, and Lemma 4 -/

/-- A placement state for the `dL` leftward and `dR` rightward dependent blocks of a bar with `a`
leftward and `b` rightward blocks. -/
abbrev BarState (a b dL dR : ℕ) : Type :=
  (Fin dL → Fin (b + 1)) × (Fin dR → Fin (a + 1))

/-- Extracts the dependent-block placement state from a full bar stacking `s : BarStacking a b`. -/
def extractBarState {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (s : BarStacking a b) : BarState a b depL.length depR.length :=
  (fun i => s.posL (depL[i.val]'i.isLt), fun j => s.posR (depR[j.val]'j.isLt))

/-- Left component of `extractBarState`. -/
lemma extractBarState_fst {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (s : BarStacking a b) (i : Fin depL.length) :
    (extractBarState depL depR s).1 i = s.posL (depL[i.val]'i.isLt) := by
  unfold extractBarState; rfl

/-- Right component of `extractBarState`. -/
lemma extractBarState_snd {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (s : BarStacking a b) (j : Fin depR.length) :
    (extractBarState depL depR s).2 j = s.posR (depR[j.val]'j.isLt) := by
  unfold extractBarState; rfl

/-- Exact list enumerating all functions `Fin k → Fin m` (`length = m ^ k`). -/
def enumFinFn : (k m : ℕ) → List (Fin k → Fin m)
  | 0, _ => [Fin.elim0]
  | k + 1, m =>
    (List.finRange m).flatMap fun val =>
      (enumFinFn k m).map fun rest => Fin.cons val rest

/-- Length of `enumFinFn k m` is `m ^ k`. -/
lemma length_enumFinFn (k m : ℕ) : (enumFinFn k m).length = m ^ k := by
  induction k with
  | zero => simp [enumFinFn]
  | succ k ih =>
    simp only [enumFinFn, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_finRange, smul_eq_mul, pow_succ']

/-- Every function `f : Fin k → Fin m` appears in `enumFinFn k m`. -/
lemma mem_enumFinFn {k m : ℕ} (f : Fin k → Fin m) : f ∈ enumFinFn k m := by
  induction k with
  | zero =>
    simp only [enumFinFn, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [enumFinFn, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, List.mem_finRange _, fun i => f i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- `enumFinFn k m` has no duplicate entries. -/
lemma nodup_enumFinFn (k m : ℕ) : (enumFinFn k m).Nodup := by
  induction k with
  | zero => simp [enumFinFn]
  | succ k ih =>
    unfold enumFinFn
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => ih.map (fun f g h => ?_), ?_⟩
    · funext i
      have := congrFun h i.succ
      simpa using this
    · refine (List.nodup_finRange m).imp_of_mem fun {v₁ v₂} _ _ hne f hf₁ hf₂ => ?_
      obtain ⟨g₁, _, rfl⟩ := List.mem_map.1 hf₁
      obtain ⟨g₂, _, h2⟩ := List.mem_map.1 hf₂
      have h0 := congrFun h2 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

/-- Explicit duplicate-free enumeration of all `BarState a b dL dR`. -/
def enumBarStates (a b dL dR : ℕ) : List (BarState a b dL dR) :=
  (enumFinFn dL (b + 1)).flatMap fun fL =>
    (enumFinFn dR (a + 1)).map fun fR => (fL, fR)

/-- Exact length of `enumBarStates`: `(b + 1) ^ dL * (a + 1) ^ dR`. -/
lemma length_enumBarStates (a b dL dR : ℕ) :
    (enumBarStates a b dL dR).length = (b + 1) ^ dL * (a + 1) ^ dR := by
  simp only [enumBarStates, List.length_flatMap, List.length_map, length_enumFinFn,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- Every `S : BarState a b dL dR` occurs in `enumBarStates a b dL dR`. -/
lemma mem_enumBarStates {a b dL dR : ℕ} (S : BarState a b dL dR) :
    S ∈ enumBarStates a b dL dR := by
  simp only [enumBarStates, List.mem_flatMap, List.mem_map]
  exact ⟨S.1, mem_enumFinFn S.1, S.2, mem_enumFinFn S.2, rfl⟩

/-- `enumBarStates a b dL dR` has no duplicate entries. -/
lemma nodup_enumBarStates (a b dL dR : ℕ) : (enumBarStates a b dL dR).Nodup := by
  unfold enumBarStates
  rw [List.nodup_flatMap]
  refine ⟨fun fL _ => (nodup_enumFinFn dR (a + 1)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (nodup_enumFinFn dL (b + 1)).imp_of_mem fun {f₁ f₂} _ _ hne x hx₁ hx₂ => ?_
  obtain ⟨g₁, _, rfl⟩ := List.mem_map.1 hx₁
  obtain ⟨g₂, _, h2⟩ := List.mem_map.1 hx₂
  exact hne (Prod.mk.inj h2).1.symm

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Sorted list of indices of dependent leftward blocks on bar `v`. -/
noncomputable def semDepLeftIdxs [DecidableRel G.graph.Adj] (v : Fin n) :
    List (Fin (G.leftNeighbors v).length) :=
  (List.finRange (G.leftNeighbors v).length).filter fun p =>
    @decide (G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v) (Classical.propDecidable _)

/-- Sorted list of indices of dependent rightward blocks on bar `v`. -/
noncomputable def semDepRightIdxs [DecidableRel G.graph.Adj] (v : Fin n) :
    List (Fin (G.rightNeighbors v).length) :=
  (List.finRange (G.rightNeighbors v).length).filter fun q =>
    @decide (G.dependentGraph.Adj v (G.rightNeighbors v)[q.val]) (Classical.propDecidable _)

/-- `semDepLeftIdxs v` is strictly increasing. -/
lemma pairwise_lt_semDepLeftIdxs [DecidableRel G.graph.Adj] (v : Fin n) :
    (G.semDepLeftIdxs v).Pairwise (· < ·) := by
  unfold semDepLeftIdxs
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange _)

/-- `semDepRightIdxs v` is strictly increasing. -/
lemma pairwise_lt_semDepRightIdxs [DecidableRel G.graph.Adj] (v : Fin n) :
    (G.semDepRightIdxs v).Pairwise (· < ·) := by
  unfold semDepRightIdxs
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange _)

/-- Membership characterization of `semDepLeftIdxs v`. -/
lemma mem_semDepLeftIdxs [DecidableRel G.graph.Adj] (v : Fin n)
    (p : Fin (G.leftNeighbors v).length) :
    p ∈ G.semDepLeftIdxs v ↔ G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v := by
  simp [semDepLeftIdxs]

/-- Membership characterization of `semDepRightIdxs v`. -/
lemma mem_semDepRightIdxs [DecidableRel G.graph.Adj] (v : Fin n)
    (q : Fin (G.rightNeighbors v).length) :
    q ∈ G.semDepRightIdxs v ↔ G.dependentGraph.Adj v (G.rightNeighbors v)[q.val] := by
  simp [semDepRightIdxs]

/-- The total number of dependent left and right blocks on bar `v` equals `G.depDegree v`. -/
lemma length_semDepLeft_add_right [DecidableRel G.graph.Adj] (v : Fin n) :
    (G.semDepLeftIdxs v).length + (G.semDepRightIdxs v).length = G.depDegree v := by
  let _ : DecidablePred (G.dependentGraph.Adj v) := fun _ => Classical.propDecidable _
  rw [G.depDegree_eq_card_filter v]
  let S := @Finset.filter (Fin n) (fun u => G.dependentGraph.Adj v u)
    (fun _ => Classical.propDecidable _) Finset.univ
  let SL := S.filter fun u => u < v
  let SR := S.filter fun u => ¬ u < v
  have hsplit : S.card = SL.card + SR.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hL_eq : (G.semDepLeftIdxs v).length = SL.card := by
    rw [← List.toFinset_card_of_nodup ((G.pairwise_lt_semDepLeftIdxs v).imp ne_of_lt)]
    refine Finset.card_bij (fun p _ => (G.leftNeighbors v)[p.val]) ?_ ?_ ?_
    · intro p hp
      have hdep := (G.mem_semDepLeftIdxs v p).1 (List.mem_toFinset.1 hp)
      exact Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hdep.symm⟩,
          (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1⟩
    · intro p₁ _ p₂ _ h
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors v)) h
    · intro u hu
      obtain ⟨hmem, huv⟩ := Finset.mem_filter.1 hu
      have hdep : G.dependentGraph.Adj u v := (Finset.mem_filter.1 hmem).2.symm
      have hadj : G.graph.Adj u v := G.dependentGraph_le hdep
      refine ⟨G.leftIdx u v huv hadj, List.mem_toFinset.2 ((G.mem_semDepLeftIdxs v _).2 ?_),
        G.getElem_leftIdx u v huv hadj⟩
      simpa [G.getElem_leftIdx] using hdep
  have hR_eq : (G.semDepRightIdxs v).length = SR.card := by
    rw [← List.toFinset_card_of_nodup ((G.pairwise_lt_semDepRightIdxs v).imp ne_of_lt)]
    refine Finset.card_bij (fun q _ => (G.rightNeighbors v)[q.val]) ?_ ?_ ?_
    · intro q hq
      have hdep := (G.mem_semDepRightIdxs v q).1 (List.mem_toFinset.1 hq)
      exact Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hdep⟩,
          lt_asymm (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1⟩
    · intro q₁ _ q₂ _ h
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors v)) h
    · intro w hw
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.1 hw
      have hdep : G.dependentGraph.Adj v w := (Finset.mem_filter.1 hmem).2
      have hadj : G.graph.Adj v w := G.dependentGraph_le hdep
      have hvw : v < w := lt_of_le_of_ne (not_lt.1 hnot) (G.graph.ne_of_adj hadj)
      refine ⟨G.rightIdx v w hvw hadj, List.mem_toFinset.2 ((G.mem_semDepRightIdxs v _).2 ?_),
        G.getElem_rightIdx v w hvw hadj⟩
      simpa [G.getElem_rightIdx] using hdep
  rw [hsplit, hL_eq, hR_eq]

/-- Bar state space for bar `v`: positions of all dependent blocks incident to `v`. -/
noncomputable abbrev BarStateAt [DecidableRel G.graph.Adj] (v : Fin n) : Type :=
  BarState (G.leftNeighbors v).length (G.rightNeighbors v).length
    (G.semDepLeftIdxs v).length (G.semDepRightIdxs v).length

/-- Joint state space of all bars in a bag `bag : Finset (Fin n)`. -/
noncomputable abbrev BagState [DecidableRel G.graph.Adj] (bag : Finset (Fin n)) : Type :=
  ∀ v : bag, G.BarStateAt v.val

/-- Exact cardinality of `BarStateAt v`. -/
lemma card_barStateAt_eq [DecidableRel G.graph.Adj] (v : Fin n) :
    Fintype.card (G.BarStateAt v) =
      ((G.rightNeighbors v).length + 1) ^ (G.semDepLeftIdxs v).length *
      ((G.leftNeighbors v).length + 1) ^ (G.semDepRightIdxs v).length := by
  simp only [BarStateAt, BarState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Exact cardinality of `BagState bag` as the product over bars in `bag`. -/
lemma card_bagState_eq [DecidableRel G.graph.Adj] (bag : Finset (Fin n)) :
    Fintype.card (G.BagState bag) = ∏ v ∈ bag, Fintype.card (G.BarStateAt v) := by
  simp only [BagState, Fintype.card_pi]
  exact Finset.prod_coe_sort bag (fun v => Fintype.card (G.BarStateAt v))

/-- **Lemma 4 (`\label{lem:generalCaseEntryReadTime}`, Per-Bar Bound)**: Each bar `v` has at most
`Δ ^ δ` states (`|BarStateAt v| ≤ G.maxDegree ^ G.maxDepDegree`). -/
theorem card_barStateAt_le [DecidableRel G.graph.Adj] (v : Fin n) :
    Fintype.card (G.BarStateAt v) ≤ G.maxDegree ^ G.maxDepDegree := by
  simp only [BarStateAt, BarState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hdeg_v : (G.leftNeighbors v).length + (G.rightNeighbors v).length ≤ G.maxDegree := by
    rw [G.length_left_add_right v]; exact G.degree_le_maxDegree v
  have hL_le : ((G.rightNeighbors v).length + 1) ^ (G.semDepLeftIdxs v).length ≤
      G.maxDegree ^ (G.semDepLeftIdxs v).length := by
    cases h : (G.semDepLeftIdxs v).length with
    | zero => simp
    | succ k =>
      have hp : 0 < (G.leftNeighbors v).length :=
        lt_of_le_of_lt (Nat.zero_le _) ((G.semDepLeftIdxs v)[0]'(by omega)).isLt
      exact Nat.pow_le_pow_left (by omega) _
  have hR_le : ((G.leftNeighbors v).length + 1) ^ (G.semDepRightIdxs v).length ≤
      G.maxDegree ^ (G.semDepRightIdxs v).length := by
    cases h : (G.semDepRightIdxs v).length with
    | zero => simp
    | succ k =>
      have hq : 0 < (G.rightNeighbors v).length :=
        lt_of_le_of_lt (Nat.zero_le _) ((G.semDepRightIdxs v)[0]'(by omega)).isLt
      exact Nat.pow_le_pow_left (by omega) _
  calc
    ((G.rightNeighbors v).length + 1) ^ (G.semDepLeftIdxs v).length *
        ((G.leftNeighbors v).length + 1) ^ (G.semDepRightIdxs v).length
        ≤ G.maxDegree ^ (G.semDepLeftIdxs v).length *
          G.maxDegree ^ (G.semDepRightIdxs v).length := Nat.mul_le_mul hL_le hR_le
    _ = G.maxDegree ^ ((G.semDepLeftIdxs v).length + (G.semDepRightIdxs v).length) :=
      (pow_add _ _ _).symm
    _ = G.maxDegree ^ G.depDegree v := by rw [G.length_semDepLeft_add_right v]
    _ ≤ G.maxDegree ^ G.maxDepDegree := by
      by_cases hM : G.maxDegree = 0
      · have hδ0 : G.maxDepDegree = 0 := by have := G.maxDepDegree_le_maxDegree; omega
        have hv0 : G.depDegree v = 0 := by have := G.depDegree_le_maxDepDegree v; omega
        simp [hM, hδ0, hv0]
      · exact Nat.pow_le_pow_right (by omega) (G.depDegree_le_maxDepDegree v)

/-- **Lemma 4**: Any node of the width-2 nice tree
decomposition (having `|bag| ≤ 3`) has at most `Δ ^ (3 * δ)` states. -/
theorem card_bagState_le [DecidableRel G.graph.Adj] {bag : Finset (Fin n)}
    (hcard : bag.card ≤ 3) :
    Fintype.card (G.BagState bag) ≤ G.maxDegree ^ (3 * G.maxDepDegree) := by
  simp only [BagState, Fintype.card_pi]
  calc
    ∏ v : bag, Fintype.card (G.BarStateAt v.val)
        ≤ ∏ _v : bag, G.maxDegree ^ G.maxDepDegree :=
      Finset.prod_le_prod fun v _ => G.card_barStateAt_le v.val
    _ = (G.maxDegree ^ G.maxDepDegree) ^ bag.card := by simp [Finset.prod_const]
    _ = G.maxDegree ^ (G.maxDepDegree * bag.card) := (pow_mul _ _ _).symm
    _ ≤ G.maxDegree ^ (3 * G.maxDepDegree) := by
      by_cases hM : G.maxDegree = 0
      · have hδ0 : G.maxDepDegree = 0 := by have := G.maxDepDegree_le_maxDegree; omega
        simp [hM, hδ0]
      · exact Nat.pow_le_pow_right (by omega) (by nlinarith)

/-! ### 2. `O(n + m)` Extraction of Dependent Index Lists from `AugmentedChart` -/

private def filterDepLeftIdxs [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (v : Fin n) :
    (l : List (Fin (G.leftNeighbors v).length)) →
      TimeM ℕ (List (Fin (G.leftNeighbors v).length))
  | [] => pure []
  | p :: rest => do
    let isInd ← G.lookupLinkType aug (G.leftNeighbors v)[p.val] v
    let tl ← filterDepLeftIdxs aug v rest
    if !isInd then pure (p :: tl) else pure tl

private def filterDepRightIdxs [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (v : Fin n) :
    (l : List (Fin (G.rightNeighbors v).length)) →
      TimeM ℕ (List (Fin (G.rightNeighbors v).length))
  | [] => pure []
  | q :: rest => do
    let isInd ← G.lookupLinkType aug v (G.rightNeighbors v)[q.val]
    let tl ← filterDepRightIdxs aug v rest
    if !isInd then pure (q :: tl) else pure tl

private lemma filterDepLeftIdxs_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (v : Fin n) (l : List (Fin (G.leftNeighbors v).length)) :
    (G.filterDepLeftIdxs aug v l).time = l.length := by
  induction l with
  | nil => simp [filterDepLeftIdxs]
  | cons p rest ih =>
    simp only [filterDepLeftIdxs, TimeM.time_bind, G.lookupLinkType_time, ih, List.length_cons]
    split_ifs <;> simp <;> omega

private lemma filterDepRightIdxs_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (v : Fin n) (l : List (Fin (G.rightNeighbors v).length)) :
    (G.filterDepRightIdxs aug v l).time = l.length := by
  induction l with
  | nil => simp [filterDepRightIdxs]
  | cons q rest ih =>
    simp only [filterDepRightIdxs, TimeM.time_bind, G.lookupLinkType_time, ih, List.length_cons]
    split_ifs <;> simp <;> omega

private lemma filterDepLeftIdxs_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (v : Fin n) (l : List (Fin (G.leftNeighbors v).length)) :
    (G.filterDepLeftIdxs aug v l).ret =
      l.filter fun p =>
        @decide (G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v)
          (Classical.propDecidable _) := by
  induction l with
  | nil => simp [filterDepLeftIdxs]
  | cons p rest ih =>
    simp only [filterDepLeftIdxs, TimeM.ret_bind, ih, List.filter_cons]
    have hmem := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
    have hlk := ((G.lookup_correct_and_const_time hc).1 _ v hmem.1 hmem.2).1
    have hdep_iff : (!(G.lookupLinkType aug (G.leftNeighbors v)[p.val] v).ret) = true ↔
        G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v := by
      rw [G.dependentGraph_adj_iff_not_indep hmem.1]
      constructor
      · intro h
        refine ⟨hmem.2, fun hind => ?_⟩
        rw [hlk.2 hind] at h; simp at h
      · rintro ⟨_, hni⟩
        cases hb : (G.lookupLinkType aug (G.leftNeighbors v)[p.val] v).ret
        · rfl
        · exact (hni (hlk.1 hb)).elim
    by_cases h : G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v
    · rw [ite_eq_left (hdep_iff.2 h), TimeM.ret_pure]
      simp [h]
    · rw [ite_eq_right (fun ht => h (hdep_iff.1 ht)), TimeM.ret_pure]
      simp [h]

private lemma filterDepRightIdxs_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (v : Fin n) (l : List (Fin (G.rightNeighbors v).length)) :
    (G.filterDepRightIdxs aug v l).ret =
      l.filter fun q =>
        @decide (G.dependentGraph.Adj v (G.rightNeighbors v)[q.val])
          (Classical.propDecidable _) := by
  induction l with
  | nil => simp [filterDepRightIdxs]
  | cons q rest ih =>
    simp only [filterDepRightIdxs, TimeM.ret_bind, ih, List.filter_cons]
    have hmem := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
    have hlk := ((G.lookup_correct_and_const_time hc).1 v _ hmem.1 hmem.2).1
    have hdep_iff : (!(G.lookupLinkType aug v (G.rightNeighbors v)[q.val]).ret) = true ↔
        G.dependentGraph.Adj v (G.rightNeighbors v)[q.val] := by
      rw [G.dependentGraph_adj_iff_not_indep hmem.1]
      constructor
      · intro h
        refine ⟨hmem.2, fun hind => ?_⟩
        rw [hlk.2 hind] at h; simp at h
      · rintro ⟨_, hni⟩
        cases hb : (G.lookupLinkType aug v (G.rightNeighbors v)[q.val]).ret
        · rfl
        · exact (hni (hlk.1 hb)).elim
    by_cases h : G.dependentGraph.Adj v (G.rightNeighbors v)[q.val]
    · rw [ite_eq_left (hdep_iff.2 h), TimeM.ret_pure]
      simp [h]
    · rw [ite_eq_right (fun ht => h (hdep_iff.1 ht)), TimeM.ret_pure]
      simp [h]

private def buildDepIdxsLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (k : ℕ) → k ≤ n →
    TimeM ℕ ((∀ v : Fin n, List (Fin (G.leftNeighbors v).length)) ×
      (∀ v : Fin n, List (Fin (G.rightNeighbors v).length)))
  | 0, _ => pure (fun _ => [], fun _ => [])
  | k + 1, hk => do
    let (dL, dR) ← buildDepIdxsLoop aug k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    let v : Fin n := ⟨k, hk⟩
    let lV ← G.filterDepLeftIdxs aug v (List.finRange _)
    let rV ← G.filterDepRightIdxs aug v (List.finRange _)
    pure (fun u => if h : u = v then h ▸ lV else dL u,
      fun u => if h : u = v then h ▸ rV else dR u)

/-- Extracts the sorted dependent-block index lists `(depL, depR)` for all bars in `n + 2 m` ticks.
-/
def buildDepIdxs [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    TimeM ℕ ((∀ v : Fin n, List (Fin (G.leftNeighbors v).length)) ×
      (∀ v : Fin n, List (Fin (G.rightNeighbors v).length))) :=
  G.buildDepIdxsLoop aug n le_rfl

/-- Exact time of `buildDepIdxs`: `n + 2 * G.numEdges` ticks. -/
lemma buildDepIdxs_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (G.buildDepIdxs aug).time = n + 2 * G.numEdges := by
  have haux : ∀ k hk, (G.buildDepIdxsLoop aug k hk).time =
      k + ∑ j : Fin k, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [buildDepIdxsLoop]
    | succ k ih =>
      intro hk
      simp only [buildDepIdxsLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        G.filterDepLeftIdxs_time, G.filterDepRightIdxs_time, List.length_finRange,
        ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have hdeg := G.length_left_add_right ⟨k, hk⟩
      omega
  unfold buildDepIdxs
  rw [haux n le_rfl]
  have hsum : ∑ j : Fin n, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩ =
      2 * G.numEdges := by
    simpa only [Fin.eta] using G.sum_degrees_eq_two_mul_numEdges
  omega

/-- Exact correctness of `buildDepIdxs` against `(G.semDepLeftIdxs, G.semDepRightIdxs)`. -/
lemma buildDepIdxs_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G} (hc : aug.Correct) :
    (G.buildDepIdxs aug).ret = (G.semDepLeftIdxs, G.semDepRightIdxs) := by
  have haux : ∀ k hk (u : Fin n), u.val < k →
      (G.buildDepIdxsLoop aug k hk).ret.1 u = G.semDepLeftIdxs u ∧
      (G.buildDepIdxsLoop aug k hk).ret.2 u = G.semDepRightIdxs u := by
    intro k
    induction k with
    | zero => intro _ _ hu; omega
    | succ k ih =>
      intro hk u hu
      simp only [buildDepIdxsLoop, TimeM.ret_bind, TimeM.ret_pure]
      by_cases huk : u = ⟨k, hk⟩
      · subst huk
        rw [dite_eq_left rfl, dite_eq_left rfl]
        exact ⟨G.filterDepLeftIdxs_ret hc _ _, G.filterDepRightIdxs_ret hc _ _⟩
      · rw [dite_eq_right huk, dite_eq_right huk]
        have hu' : u.val < k := by
          have : u.val ≠ k := fun h => huk (Fin.ext h); omega
        exact ih (Nat.le_of_succ_le hk) u hu'
  unfold buildDepIdxs
  ext1
  · funext u; exact (haux n le_rfl u u.isLt).1
  · funext u; exact (haux n le_rfl u u.isLt).2

end LinkedBarChart

end Papers.arxiv_2511_16812
