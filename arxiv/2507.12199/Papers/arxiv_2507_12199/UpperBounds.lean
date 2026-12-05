module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2507_12199.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-!
# Token Meeting Problem: DFS Tree Swap Algorithm and Quadratic Upper Bounds

This module formalizes the constructive DFS tree swap algorithm, quadratic swap and step upper
bounds for general connected Token Meeting Problem (TMP) instances, and exact step and swap counts
for star hardware graphs against complete algorithm graphs from `arXiv:2507.12199v1`.

Given any finite tree `H : SimpleGraph V` on `n` vertices and any initial bijection `f₁ : Q ≃ V`,
we construct a sequential single-swap-per-step solution `dfsSwapSolution H hT f₁` to `(H, ⊤)`
using at most `(n - 2) ^ 2` swaps (and the same number of steps). Combining spanning-tree
extraction on connected hardware graphs with spanning-subgraph monotonicity yields universal
`(n - 2) ^ 2` and `O(n ^ 2)` upper bounds on `minSwaps` and `minSteps` for all connected TMP
instances. Finally, we establish the exact identities `MT(K_{1,n-1}, K_n) = n - 2` and
`MS(K_{1,n-1}, K_n) = n - 2` for `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2507_12199.dfsSwapSolution`: sequential DFS swap solution on a finite tree `H`
  against the complete algorithm graph `⊤`.
- `Papers.arxiv_2507_12199.dfsSwapSolution_numSwaps_le`: swap bound
  `(dfsSwapSolution H hT f₁).numSwaps ≤ (Fintype.card V - 2) ^ 2`.
- `Papers.arxiv_2507_12199.dfsSwapSolution_numSteps_eq_numSwaps`: sequentiality identity
  `(dfsSwapSolution H hT f₁).numSteps = (dfsSwapSolution H hT f₁).numSwaps`.
- `Papers.arxiv_2507_12199.minSwaps_tree_complete_le` and `minSteps_tree_complete_le`:
  `(n - 2) ^ 2` upper bounds for trees against complete graphs.
- `Papers.arxiv_2507_12199.exists_solution_quad_upper_bound`: every finite TMP instance `(H, A)`
  with `H` connected and `|Q| = |V|` admits a solution with at most `(|V| - 2) ^ 2` swaps and at
  most `(|V| - 2) ^ 2` steps.
- `Papers.arxiv_2507_12199.minSwaps_le_sq_of_connected`, `minSteps_le_sq_of_connected`,
  `minSwaps_isBigO_sq`, `minSteps_isBigO_sq`, `exists_solution_family_isBigO_sq`: quadratic and
  asymptotic `O(n ^ 2)` swap and step upper bounds.
- `Papers.arxiv_2507_12199.starSwapSolution`, `minSteps_starGraph_complete`,
  `minSwaps_starGraph_complete`, `minSteps_starGraph_fin`, `minSwaps_starGraph_fin`: exact `n - 2`
  step and swap counts on star graphs.

## Source correspondence

- `alg:swap_algorithm` (`content.tex` lines 389–411): `dfsSwapSolution`.
- `thm:alg_swap_count` (`content.tex` lines 412–426) and sequentiality remark (`content.tex`
  line 442): `dfsSwapSolution_numSwaps_le`, `dfsSwapSolution_numSteps_eq_numSwaps`,
  `minSwaps_tree_complete_le`.
- `result:quad_upper_bound` (`content.tex` lines 438–440): `exists_solution_quad_upper_bound`,
  `minSwaps_le_sq_of_connected`, `minSteps_le_sq_of_connected`, `minSwaps_isBigO_sq`,
  `minSteps_isBigO_sq`, `exists_solution_family_isBigO_sq`.
- Star graph exact step/swap remark (`content.tex` line 558): `starSwapSolution`,
  `minSteps_starGraph_complete`, `minSwaps_starGraph_complete`, `minSteps_starGraph_fin`,
  `minSwaps_starGraph_fin`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Asymptotics Filter Function SimpleGraph

/-! ### Single-Swap Walk Execution Primitives -/

section WalkSwaps

variable {V Q : Type*} {H : SimpleGraph V}

/-- Convert a graph walk `W : H.Walk u w` into the sequence of singleton swap matchings executing
each traversed edge sequentially. -/
private def walkMatchings : ∀ {u w : V}, H.Walk u w → List (Finset (Sym2 V))
  | _, _, .nil => []
  | u, _, .cons (v := v) _ W' => ({s(u, v)} : Finset (Sym2 V)) :: walkMatchings W'

private theorem walkMatchings_length {u w : V} (W : H.Walk u w) :
    (walkMatchings W).length = W.length := by
  induction W with
  | nil => rfl
  | cons _ W' ih => simp [walkMatchings, ih]

private theorem walkMatchings_isMatching {u w : V} (W : H.Walk u w) :
    ∀ M ∈ walkMatchings W, IsMatchingSet H M := by
  induction W with
  | nil => intro _ h; simp [walkMatchings] at h
  | cons h W' ih =>
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM'
    · exact isMatchingSet_singleton.mpr h
    · exact ih M hM'

private theorem walkMatchings_card_eq_one {u w : V} (W : H.Walk u w) :
    ∀ M ∈ walkMatchings W, M.card = 1 := by
  induction W with
  | nil => intro _ h; simp [walkMatchings] at h
  | cons _ W' ih =>
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM'
    · simp
    · exact ih M hM'

/-- Moving token `q` from `u = f₁ q` along `W : H.Walk u w` places `q` at `w` at the end of `W`. -/
private theorem stepBijection_walkMatchings_end (f₁ : Q ≃ V) {q : Q} {u w : V}
    (W : H.Walk u w) (hq : f₁ q = u) :
    stepBijection f₁ (walkMatchings W) (walkMatchings W).length q = w := by
  induction W generalizing f₁ with
  | nil => simpa [walkMatchings] using hq
  | @cons u v w _ W' ih =>
    simp only [walkMatchings, List.length_cons, stepBijection_cons_succ]
    refine ih (f₁.trans (matchingPerm {s(u, v)})) ?_
    simp [hq]

/-- Token `q` starting at `u = f₁ q` visits every vertex of `W.support` during `walkMatchings W`. -/
private theorem exists_step_walkMatchings_eq_of_mem_support (f₁ : Q ≃ V) {q : Q} {u w y : V}
    (W : H.Walk u w) (hq : f₁ q = u) (hy : y ∈ W.support) :
    ∃ t ≤ (walkMatchings W).length, stepBijection f₁ (walkMatchings W) t q = y := by
  induction W generalizing f₁ with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨0, le_rfl, by simpa [walkMatchings] using hq⟩
  | @cons u v w _ W' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact ⟨0, Nat.zero_le _, by simpa [walkMatchings] using hq⟩
    · obtain ⟨t', ht', heq⟩ :=
        ih (f₁.trans (matchingPerm {s(u, v)})) (by simp [hq]) hy'
      exact ⟨t' + 1, by simpa [walkMatchings] using Nat.succ_le_succ ht',
        by simpa [walkMatchings] using heq⟩

/-- Any token initially outside `W.support` remains fixed throughout `walkMatchings W`. -/
private theorem stepBijection_walkMatchings_of_not_mem_support (f₁ : Q ≃ V) {r : Q} {u w : V}
    (W : H.Walk u w) (hr : f₁ r ∉ W.support) (t : ℕ) :
    stepBijection f₁ (walkMatchings W) t r = f₁ r := by
  induction W generalizing f₁ t with
  | nil => simp [walkMatchings]
  | @cons u v w _ W' ih =>
    cases t with
    | zero => simp [walkMatchings]
    | succ t' =>
      simp only [Walk.support_cons, List.mem_cons, not_or] at hr
      have hrv : f₁ r ≠ v := fun hEq ↦ hr.2 (hEq ▸ Walk.start_mem_support W')
      have hf₂ : (f₁.trans (matchingPerm {s(u, v)})) r = f₁ r := by
        simp [edgeSwap_apply_of_ne_of_ne hr.1 hrv]
      simp only [walkMatchings, stepBijection_cons_succ]
      rw [ih (f₁.trans (matchingPerm {s(u, v)})) (hf₂.symm ▸ hr.2) t', hf₂]

/-- First-move adjacency invariant: if `q` starts at `u = f₁ q` and `r ≠ q` starts inside
`W.support`, then `q` and `r` are adjacent in `H` at some step `t ≤ (walkMatchings W).length`. -/
private theorem exists_adj_walkMatchings_of_mem_support (f₁ : Q ≃ V) {q r : Q} {u w : V}
    (W : H.Walk u w) (hq : f₁ q = u) (hrq : r ≠ q) (hr : f₁ r ∈ W.support) :
    ∃ t ≤ (walkMatchings W).length,
      H.Adj (stepBijection f₁ (walkMatchings W) t q) (stepBijection f₁ (walkMatchings W) t r) := by
  induction W generalizing f₁ with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hr
    exact absurd (f₁.injective (hr.trans hq.symm)) hrq
  | @cons u v w h W' ih =>
    by_cases hrv : f₁ r = v
    · exact ⟨0, Nat.zero_le _, by simp [walkMatchings, hq, hrv, h]⟩
    · have hru : f₁ r ≠ u := fun hEq ↦ hrq (f₁.injective (hEq.trans hq.symm))
      simp only [Walk.support_cons, List.mem_cons] at hr
      have hr' : f₁ r ∈ W'.support := hr.resolve_left hru
      let f₂ := f₁.trans (matchingPerm {s(u, v)})
      have hf₂q : f₂ q = v := by simp [f₂, hq]
      have hf₂r : f₂ r = f₁ r := by simp [f₂, edgeSwap_apply_of_ne_of_ne hru hrv]
      obtain ⟨t', ht', hadj⟩ := ih f₂ hf₂q (hf₂r.symm ▸ hr')
      exact ⟨t' + 1, by simpa [walkMatchings] using Nat.succ_le_succ ht',
        by simpa [walkMatchings, f₂] using hadj⟩

end WalkSwaps

/-! ### Spanning Walks on Finite Trees and DFS Leaf-to-Leaf Phases -/

section TreeWalks

private theorem card_subtype_ne {W : Type*} [Fintype W] [DecidableEq W] (u : W) :
    Fintype.card {x : W // x ≠ u} = Fintype.card W - 1 := by
  have hfilt : Finset.univ.filter (· ≠ u) = Finset.univ.erase u := by
    ext x; simp [and_comm]
  rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private theorem adj_of_walk_support_length_le_two {V : Type*} {H : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (P : H.Walk u v) (hlen : P.support.length ≤ 2) :
    H.Adj u v := by
  cases P with
  | nil => exact absurd rfl hne
  | @cons _ c _ hadj P' =>
    cases P' with
    | nil => exact hadj
    | cons _ P'' =>
      simp only [Walk.support_cons, List.length_cons] at hlen
      have hpos := List.length_pos_of_mem (Walk.start_mem_support P'')
      omega

/-- Splice a two-step detour `w → u → w` into a walk `P` at an occurrence of `w ∈ P.support`. -/
private noncomputable def spliceDetour {W_type : Type*} {T : SimpleGraph W_type} {u w : W_type}
    (hwu : T.Adj w u) : ∀ {a b : W_type} (P : T.Walk a b), w ∈ P.support → T.Walk a b
  | a, _, .nil, hw =>
    have hwa : w = a := by simpa using hw
    (Walk.cons hwu (Walk.cons hwu.symm .nil)).copy hwa hwa
  | a, _, .cons hac P', hw =>
    @dite _ (w = a) (Classical.propDecidable _)
      (fun hwa ↦
        (Walk.cons hwu (Walk.cons hwu.symm ((Walk.cons hac P').copy hwa.symm rfl))).copy hwa rfl)
      (fun hwa ↦
        have hw' : w ∈ P'.support := (List.mem_cons.mp hw).resolve_left hwa
        Walk.cons hac (spliceDetour hwu P' hw'))

private theorem spliceDetour_length {W_type : Type*} {T : SimpleGraph W_type} {u w : W_type}
    (hwu : T.Adj w u) {a b : W_type} (P : T.Walk a b) (hw : w ∈ P.support) :
    (spliceDetour hwu P hw).length = P.length + 2 := by
  induction P with
  | nil => simp [spliceDetour]
  | @cons a c b hac P' ih =>
    simp only [spliceDetour]
    split_ifs with hwa
    · simp
    · simp [ih]

private theorem mem_support_spliceDetour {W_type : Type*} {T : SimpleGraph W_type} {u w : W_type}
    (hwu : T.Adj w u) {a b x : W_type} (P : T.Walk a b) (hw : w ∈ P.support)
    (hx : x = u ∨ x ∈ P.support) : x ∈ (spliceDetour hwu P hw).support := by
  induction P with
  | @nil a =>
    have hwa : w = a := by simpa using hw
    simp only [spliceDetour, Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hwa.symm
  | @cons a c b hac P' ih =>
    simp only [spliceDetour]
    split_ifs with hwa
    · simp only [Walk.support_copy, Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hwa.symm
      · exact Or.inr (Or.inr (Or.inr hx'))
    · simp only [Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx'
      · exact Or.inr (ih _ (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (ih _ (Or.inr hx'))

/-- Push a walk in `T.induce S` forward to a walk in `T` of the same length. -/
private def liftInduceWalk {V : Type*} {T : SimpleGraph V} {S : Set V} :
    ∀ {a b : S}, (T.induce S).Walk a b → T.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h P' => Walk.cons (SimpleGraph.induce_adj.mp h) (liftInduceWalk P')

private theorem liftInduceWalk_length {V : Type*} {T : SimpleGraph V} {S : Set V}
    {a b : S} (P : (T.induce S).Walk a b) : (liftInduceWalk P).length = P.length := by
  induction P with
  | nil => rfl
  | cons _ P' ih => rw [liftInduceWalk, Walk.length_cons, Walk.length_cons, ih]

private theorem mem_support_liftInduceWalk {V : Type*} {T : SimpleGraph V} {S : Set V}
    {a b x : S} (P : (T.induce S).Walk a b) (hx : x ∈ P.support) :
    x.1 ∈ (liftInduceWalk P).support := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx; simp [liftInduceWalk]
  | cons _ P' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · simp [liftInduceWalk]
    · exact List.mem_cons_of_mem _ (ih hx')

/-- Restrict a walk in `T` whose support lies in `S` to a walk in `T.induce S`. -/
private def restrictWalkInduce {V : Type*} {T : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (P : T.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ x ∈ P.support, x ∈ S) → (T.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, _, .cons (v := c) hac P', ha, hb, hS =>
    have hc : c ∈ S := hS c (List.mem_cons_of_mem _ (Walk.start_mem_support P'))
    Walk.cons (show (T.induce S).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac)
      (restrictWalkInduce P' hc hb fun x hx ↦ hS x (List.mem_cons_of_mem _ hx))

/-- Every finite tree `T` admits a walk between any two vertices `a` and `b` visiting all vertices
of `T` in at most `2 * (|V(T)| - 1)` steps. -/
private theorem exists_spanning_walk_of_isTree :
    ∀ (m : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W},
      Fintype.card W = m → T.IsTree → ∀ a b : W,
        ∃ Wk : T.Walk a b, (∀ x : W, x ∈ Wk.support) ∧ Wk.length ≤ 2 * (m - 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ T hm hT a b
    classical
    by_cases hm1 : m ≤ 1
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hm ▸ hm1)
      cases Subsingleton.elim a b
      exact ⟨.nil, fun x ↦ by cases Subsingleton.elim x a; simp, by simp⟩
    · have hm2 : 2 ≤ m := by omega
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      by_cases hleaf : ∃ u : W, T.degree u = 1 ∧ u ≠ a ∧ u ≠ b
      · obtain ⟨u, hu_deg, hua, hub⟩ := hleaf
        have hpos : 0 < (T.neighborFinset u).card := by
          rw [T.card_neighborFinset_eq_degree, hu_deg]; omega
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hpos
        have hwu : T.Adj w u := (T.mem_neighborFinset u w).mp hw_mem |>.symm
        have hw_ne : w ≠ u := hwu.ne
        let S : Set W := {x : W | x ≠ u}
        have hconn' : (T.induce S).Connected :=
          hT.connected.induce_compl_singleton_of_degree_eq_one hu_deg
        have hT' : (T.induce S).IsTree := ⟨hconn', hT.isAcyclic.induce S⟩
        have hcard' : Fintype.card S = m - 1 := by
          have hc := card_subtype_ne u
          convert hc using 1
          exact hm.symm ▸ rfl
        obtain ⟨P', hP'_supp, hP'_len⟩ :=
          ih (m - 1) (by omega) hcard' hT' ⟨a, hua.symm⟩ ⟨b, hub.symm⟩
        let P := liftInduceWalk P'
        have hw_supp : w ∈ P.support :=
          mem_support_liftInduceWalk P' (hP'_supp ⟨w, hw_ne⟩)
        refine ⟨spliceDetour hwu P hw_supp, fun x ↦ ?_, ?_⟩
        · by_cases hxu : x = u
          · exact mem_support_spliceDetour hwu P hw_supp (Or.inl hxu)
          · exact mem_support_spliceDetour hwu P hw_supp
              (Or.inr (mem_support_liftInduceWalk P' (hP'_supp ⟨x, hxu⟩)))
        · rw [spliceDetour_length, liftInduceWalk_length]
          omega
      · obtain ⟨u₁, u₂, hu_ne, hu₁_deg, hu₂_deg⟩ := hT.exists_ne_and_degree_eq_one
        push Not at hleaf
        have hu₁_ab : u₁ = a ∨ u₁ = b := by
          by_contra h
          push Not at h
          exact h.2 (hleaf u₁ hu₁_deg h.1)
        have hu₂_ab : u₂ = a ∨ u₂ = b := by
          by_contra h
          push Not at h
          exact h.2 (hleaf u₂ hu₂_deg h.1)
        have hb_deg_and_ne : T.degree b = 1 ∧ a ≠ b := by
          rcases hu₁_ab with rfl | rfl
          · rcases hu₂_ab with rfl | rfl
            · exact absurd rfl hu_ne
            · exact ⟨hu₂_deg, hu_ne⟩
          · rcases hu₂_ab with rfl | rfl
            · exact ⟨hu₁_deg, hu_ne.symm⟩
            · exact absurd rfl hu_ne
        obtain ⟨hb_deg, hab⟩ := hb_deg_and_ne
        have hpos : 0 < (T.neighborFinset b).card := by
          rw [T.card_neighborFinset_eq_degree, hb_deg]; omega
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hpos
        have hwb : T.Adj w b := (T.mem_neighborFinset b w).mp hw_mem |>.symm
        have hw_ne : w ≠ b := hwb.ne
        let S : Set W := {x : W | x ≠ b}
        have hconn' : (T.induce S).Connected :=
          hT.connected.induce_compl_singleton_of_degree_eq_one hb_deg
        have hT' : (T.induce S).IsTree := ⟨hconn', hT.isAcyclic.induce S⟩
        have hcard' : Fintype.card S = m - 1 := by
          have hc := card_subtype_ne b
          convert hc using 1
          exact hm.symm ▸ rfl
        obtain ⟨P', hP'_supp, hP'_len⟩ :=
          ih (m - 1) (by omega) hcard' hT' ⟨a, hab⟩ ⟨w, hw_ne⟩
        let P := liftInduceWalk P'
        refine ⟨P.append (.cons hwb .nil), fun x ↦ ?_, ?_⟩
        · rw [Walk.support_append]
          by_cases hxb : x = b
          · subst hxb; simp
          · exact List.mem_append_left _ (mem_support_liftInduceWalk P' (hP'_supp ⟨x, hxb⟩))
        · rw [Walk.length_append, liftInduceWalk_length]
          simp only [Walk.length_cons, Walk.length_nil]
          omega

/-- In a connected graph on at least `3` vertices, no leaf is adjacent to another leaf. -/
private theorem degree_ne_one_of_adj_leaf {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hn : 3 ≤ Fintype.card V) {x y : V} (hxy : H.Adj x y) (hx : H.degree x = 1) :
    H.degree y ≠ 1 := by
  classical
  intro hy
  have hnx : H.neighborFinset x = {y} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hcard1 : (H.neighborFinset x).card = 1 := by
        rwa [H.card_neighborFinset_eq_degree]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hy_mem : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
      rw [hw] at hz hy_mem
      rw [Finset.mem_singleton.mp hz, ← Finset.mem_singleton.mp hy_mem]
      exact Finset.mem_singleton_self y
    · simp [H.card_neighborFinset_eq_degree, hx]
  have hny : H.neighborFinset y = {x} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hcard1 : (H.neighborFinset y).card = 1 := by
        rwa [H.card_neighborFinset_eq_degree]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hx_mem : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hxy.symm
      rw [hw] at hz hx_mem
      rw [Finset.mem_singleton.mp hz, ← Finset.mem_singleton.mp hx_mem]
      exact Finset.mem_singleton_self x
    · simp [H.card_neighborFinset_eq_degree, hy]
  have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ]
    omega
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨P⟩ := hconn x z
  have hclosed : ∀ {u w : V}, H.Walk u w → (u = x ∨ u = y) → (w = x ∨ w = y) := by
    intro u w Q hu
    induction Q with
    | nil => exact hu
    | @cons u c w huc _ ihQ =>
      apply ihQ
      rcases hu with rfl | rfl
      · have hc : c ∈ H.neighborFinset u := (H.mem_neighborFinset u c).mpr huc
        rw [hnx] at hc
        exact Or.inr (Finset.mem_singleton.mp hc)
      · have hc : c ∈ H.neighborFinset u := (H.mem_neighborFinset u c).mpr huc
        rw [hny] at hc
        exact Or.inl (Finset.mem_singleton.mp hc)
  rcases hclosed P (Or.inl rfl) with rfl | rfl <;> simp at hz_not

/-- Every internal vertex of a simple path has degree at least `2` (hence not equal to `1`). -/
private theorem degree_ne_one_of_internal_isPath {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {a b x : V} {P : H.Walk a b}
    (hP : P.IsPath) (hx : x ∈ P.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    H.degree x ≠ 1 := by
  classical
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hxa
  | @cons a c b hac P' ih =>
    have hnodup := hP.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnodup
    have hP' : P'.IsPath := hP.of_cons
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hx' : x ∈ P'.support := hx.resolve_left hxa
    by_cases hxc : x = c
    · subst hxc
      cases P' with
      | nil => exact absurd rfl hxb
      | @cons _ d _ hxd P'' =>
        have hd_supp : d ∈ (Walk.cons hxd P'').support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support P'')
        have had : a ≠ d := fun hEq ↦ hnodup.1 (hEq ▸ hd_supp)
        have hsub : ({a, d} : Finset V) ⊆ H.neighborFinset x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [H.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hac.symm
          · exact hxd
        have hcard2 : 2 ≤ H.degree x := by
          rw [← H.card_neighborFinset_eq_degree]
          calc 2 = ({a, d} : Finset V).card := (Finset.card_pair had).symm
            _ ≤ (H.neighborFinset x).card := Finset.card_le_card hsub
        omega
    · exact ih hP' hx' hxc hxb

/-- Phase-1 walk lemma for a finite tree `H` on `n ≥ 3` vertices: there exist a starting vertex
`v`, a leaf `z`, and a walk `W : H.Walk v z` of length at most `2 * n - 5` visiting every non-leaf
vertex of `H`. -/
private theorem exists_leaf_phase_walk {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hT : H.IsTree) (hn : 3 ≤ Fintype.card V) :
    ∃ (v z : V) (W : H.Walk v z),
      H.degree z = 1 ∧
      (∀ w : V, H.degree w ≠ 1 → w ∈ W.support) ∧
      W.length ≤ 2 * Fintype.card V - 5 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, z, hlz, hl_deg, hz_deg⟩ := hT.exists_ne_and_degree_eq_one
  have hl_pos : 0 < (H.neighborFinset l).card := by
    rw [H.card_neighborFinset_eq_degree, hl_deg]; omega
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hl_pos
  have hlv : H.Adj l v := (H.mem_neighborFinset l v).mp hv_mem
  have hz_pos : 0 < (H.neighborFinset z).card := by
    rw [H.card_neighborFinset_eq_degree, hz_deg]; omega
  obtain ⟨pz, hpz_mem⟩ := Finset.card_pos.mp hz_pos
  have hpzz : H.Adj pz z := (H.mem_neighborFinset z pz).mp hpz_mem |>.symm
  have hv_int : H.degree v ≠ 1 := degree_ne_one_of_adj_leaf hT.connected hn hlv hl_deg
  have hpz_int : H.degree pz ≠ 1 := degree_ne_one_of_adj_leaf hT.connected hn hpzz.symm hz_deg
  let S : Set V := {w : V | H.degree w ≠ 1}
  have : Nonempty S := ⟨⟨v, hv_int⟩⟩
  have hconnS : (H.induce S).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨Q₀⟩ := hT.connected a.1 b.1
    let P := Q₀.toPath
    have hP_supp : ∀ x ∈ (P : H.Walk a.1 b.1).support, x ∈ S := by
      intro x hx
      by_cases hxa : x = a.1
      · exact hxa ▸ a.2
      · by_cases hxb : x = b.1
        · exact hxb ▸ b.2
        · exact degree_ne_one_of_internal_isPath P.2 hx hxa hxb
    exact ⟨restrictWalkInduce P.1 a.2 b.2 hP_supp⟩
  have hTS : (H.induce S).IsTree := ⟨hconnS, hT.isAcyclic.induce S⟩
  have hcardS : Fintype.card S + 2 ≤ Fintype.card V := by
    let F_int := Finset.univ.filter (fun w : V ↦ H.degree w ≠ 1)
    have hdisj : Disjoint F_int ({l, z} : Finset V) := by
      rw [Finset.disjoint_left]
      intro w hw hmem
      simp only [F_int, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hw hl_deg
      · exact hw hz_deg
    have hunion : (F_int ∪ {l, z}).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hlz] at hunion
    have heqS : Fintype.card S = F_int.card := by
      change Fintype.card {w : V // H.degree w ≠ 1} = F_int.card
      rw [Fintype.card_subtype]
    omega
  obtain ⟨Wk, hWk_supp, hWk_len⟩ :=
    exists_spanning_walk_of_isTree (Fintype.card S) rfl hTS ⟨v, hv_int⟩ ⟨pz, hpz_int⟩
  let Wk_H := liftInduceWalk Wk
  let W := Wk_H.append (.cons hpzz .nil)
  refine ⟨v, z, W, hz_deg, fun w hw ↦ ?_, ?_⟩
  · rw [Walk.support_append]
    exact List.mem_append_left _ (mem_support_liftInduceWalk Wk (hWk_supp ⟨w, hw⟩))
  · have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos
    rw [Walk.length_append, liftInduceWalk_length]
    simp only [Walk.length_cons, Walk.length_nil]
    omega

/-- Given a walk `W : H.Walk v z` visiting every non-leaf vertex of a connected graph `H` on
`n ≥ 3` vertices, token `q` starting at `v = f₁ q` meets every other token `r ≠ q` during
`walkMatchings W`. -/
private theorem exists_adj_walkMatchings_of_nonleaves {V Q : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected) (hn : 3 ≤ Fintype.card V)
    (f₁ : Q ≃ V) {q r : Q} {v z : V} (W : H.Walk v z) (hq : f₁ q = v) (hrq : r ≠ q)
    (hsupp : ∀ w : V, H.degree w ≠ 1 → w ∈ W.support) :
    ∃ t ≤ (walkMatchings W).length,
      H.Adj (stepBijection f₁ (walkMatchings W) t q) (stepBijection f₁ (walkMatchings W) t r) := by
  classical
  by_cases hr_mem : f₁ r ∈ W.support
  · exact exists_adj_walkMatchings_of_mem_support f₁ W hq hrq hr_mem
  · have hr_deg : H.degree (f₁ r) = 1 := by
      by_contra hne
      exact hr_mem (hsupp (f₁ r) hne)
    have hpos : 0 < (H.neighborFinset (f₁ r)).card := by
      rw [H.card_neighborFinset_eq_degree, hr_deg]; omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hpos
    have hyr : H.Adj y (f₁ r) := (H.mem_neighborFinset (f₁ r) y).mp hy_mem |>.symm
    have hy_deg : H.degree y ≠ 1 := degree_ne_one_of_adj_leaf hconn hn hyr.symm hr_deg
    obtain ⟨t, ht, hqt⟩ :=
      exists_step_walkMatchings_eq_of_mem_support f₁ W hq (hsupp y hy_deg)
    have hrt : stepBijection f₁ (walkMatchings W) t r = f₁ r :=
      stepBijection_walkMatchings_of_not_mem_support f₁ W hr_mem t
    exact ⟨t, ht, hqt.symm ▸ hrt.symm ▸ hyr⟩

/-- Lift a matching on an induced subgraph `H.induce P` to `H`. -/
private theorem isMatchingSet_map_subtype {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {M' : Finset (Sym2 {x : V // P x})} (hM' : IsMatchingSet (H.induce {x : V | P x}) M') :
    IsMatchingSet H (M'.map (Embedding.subtype P).sym2Map) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b => exact (H.mem_edgeSet).mpr (hM'.adj_of_mem he')
  · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
    simp only [Embedding.sym2Map_apply, Sym2.mem_map, Embedding.coe_subtype] at hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := hv₁
    obtain ⟨u₂, hu₂, hu_eq⟩ := hv₂
    exact hM'.disjoint_of_ne ha₁ ha₂ (fun h ↦ hne (congrArg _ h)) hu₁ (Subtype.ext hu_eq ▸ hu₂)

/-- Action of a lifted subtype matching on vertices inside the subtype. -/
private theorem matchingPerm_map_subtype_apply {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {M' : Finset (Sym2 {x : V // P x})} (hM' : IsMatchingSet (H.induce {x : V | P x}) M')
    (x : {x : V // P x}) :
    matchingPerm (M'.map (Embedding.subtype P).sym2Map) x.1 = (matchingPerm M' x).1 := by
  have hM : IsMatchingSet H (M'.map (Embedding.subtype P).sym2Map) :=
    isMatchingSet_map_subtype hM'
  by_cases hex : ∃ y : {x : V // P x}, s(x, y) ∈ M'
  · obtain ⟨y, hxy⟩ := hex
    have hxy_map : s(x.1, y.1) ∈ M'.map (Embedding.subtype P).sym2Map := by
      have hsym : (Embedding.subtype P).sym2Map s(x, y) = s(x.1, y.1) := by
        simp [Embedding.sym2Map]
      exact hsym ▸ Finset.mem_map_of_mem _ hxy
    rw [matchingPerm_apply_of_mem hM hxy_map, matchingPerm_apply_of_mem hM' hxy]
  · push Not at hex
    have hnot_map : ∀ w : V, s(x.1, w) ∉ M'.map (Embedding.subtype P).sym2Map := by
      intro w hmem
      rcases Finset.mem_map.mp hmem with ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hpair : (Embedding.subtype P).sym2Map s(a, b) = s(a.1, b.1) := by
          simp [Embedding.sym2Map]
        rw [hpair, Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hex b (Subtype.ext ha.symm ▸ he')
        · exact hex a (Subtype.ext hb.symm ▸ Sym2.eq_swap ▸ he')
    rw [matchingPerm_apply_of_not_mem hM hnot_map, matchingPerm_apply_of_not_mem hM' hex]

private def restrictEquivNe {V Q : Type*} (f₂ : Q ≃ V) {q : Q} {z : V} (hf₂q : f₂ q = z) :
    {r : Q // r ≠ q} ≃ {x : V // x ≠ z} where
  toFun u := ⟨f₂ u.1, fun h ↦ u.2 (f₂.injective (h.trans hf₂q.symm))⟩
  invFun x := ⟨f₂.symm x.1,
    fun h ↦ x.2 ((f₂.apply_symm_apply x.1).symm.trans ((congrArg f₂ h).trans hf₂q))⟩
  left_inv u := Subtype.ext (f₂.symm_apply_apply u.1)
  right_inv x := Subtype.ext (f₂.apply_symm_apply x.1)

/-- Equivariance of `stepBijection` when lifting matchings from `{x : V // x ≠ z}` to `V`. -/
private theorem stepBijection_map_subtype {V Q : Type*} {H : SimpleGraph V} {z : V} {q : Q}
    (f₂ : Q ≃ V) (hf₂q : f₂ q = z)
    (S' : List (Finset (Sym2 {x : V // x ≠ z})))
    (hS' : ∀ M' ∈ S', IsMatchingSet (H.induce {x : V | x ≠ z}) M')
    (t : ℕ) (r : {r : Q // r ≠ q}) :
    stepBijection f₂ (S'.map (Finset.map (Embedding.subtype (· ≠ z)).sym2Map)) t r.1 =
      (stepBijection (restrictEquivNe f₂ hf₂q) S' t r).1 := by
  induction S' generalizing f₂ t with
  | nil => simp [restrictEquivNe]
  | cons M' L' ih =>
    cases t with
    | zero => simp [restrictEquivNe]
    | succ t' =>
      have hM' : IsMatchingSet (H.induce {x : V | x ≠ z}) M' := hS' M' List.mem_cons_self
      have hM : IsMatchingSet H (M'.map (Embedding.subtype (· ≠ z)).sym2Map) :=
        isMatchingSet_map_subtype hM'
      have hz_fix : matchingPerm (M'.map (Embedding.subtype (· ≠ z)).sym2Map) z = z := by
        refine matchingPerm_apply_of_not_mem hM fun w hmem ↦ ?_
        rcases Finset.mem_map.mp hmem with ⟨e', _, heq⟩
        have hz_mem : z ∈ (Embedding.subtype (· ≠ z)).sym2Map e' :=
          heq ▸ Sym2.mem_mk_left z w
        simp only [Embedding.sym2Map_apply, Sym2.mem_map, Embedding.coe_subtype] at hz_mem
        obtain ⟨u, _, huz⟩ := hz_mem
        exact u.2 huz
      let f₃ := f₂.trans (matchingPerm (M'.map (Embedding.subtype (· ≠ z)).sym2Map))
      have hf₃q : f₃ q = z := by simp [f₃, hf₂q, hz_fix]
      simp only [List.map_cons, stepBijection_cons_succ]
      rw [ih f₃ hf₃q (fun N hN ↦ hS' N (List.mem_cons_of_mem _ hN)) t']
      have hequiv : restrictEquivNe f₃ hf₃q =
          (restrictEquivNe f₂ hf₂q).trans (matchingPerm M') := by
        ext u
        exact matchingPerm_map_subtype_apply hM'
          ⟨f₂ u.1, fun h ↦ u.2 (f₂.injective (h.trans hf₂q.symm))⟩
      rw [hequiv]

/-- Recursive construction of the sequential DFS swap matching sequence on a finite tree `H`. -/
private noncomputable def dfsMatchingsAux :
    ∀ (m : ℕ) {V Q : Type*} [Fintype V] (H : SimpleGraph V),
      Fintype.card V = m → H.IsTree → (Q ≃ V) → List (Finset (Sym2 V))
  | m, V, Q, _, H, hm, hT, f₁ => by
    classical
    exact
      if hm2 : m ≤ 2 then []
      else
        have hn : 3 ≤ Fintype.card V := by omega
        have hex := exists_leaf_phase_walk hT hn
        let v := Classical.choose hex
        let z := Classical.choose (Classical.choose_spec hex)
        let W := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        have hW := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        let q : Q := f₁.symm v
        let S₁ := walkMatchings W
        let f₂ := stepBijection f₁ S₁ S₁.length
        have hf₂q : f₂ q = z := stepBijection_walkMatchings_end f₁ W (f₁.apply_symm_apply v)
        let f₂' := restrictEquivNe f₂ hf₂q
        have hconn' : (H.induce {x : V | x ≠ z}).Connected :=
          hT.connected.induce_compl_singleton_of_degree_eq_one hW.1
        have hT' : (H.induce {x : V | x ≠ z}).IsTree := ⟨hconn', hT.isAcyclic.induce _⟩
        have hcard' : Fintype.card {x : V | x ≠ z} = m - 1 := by
          have hc := card_subtype_ne z
          convert hc using 1
          exact hm.symm ▸ rfl
        let S₂' := dfsMatchingsAux (m - 1) (H.induce {x : V | x ≠ z}) hcard' hT' f₂'
        S₁ ++ S₂'.map (Finset.map (Embedding.subtype (· ≠ z)).sym2Map)
termination_by m => m

private theorem dfsMatchingsAux_spec :
    ∀ (m : ℕ) {V Q : Type*} [Fintype V] (H : SimpleGraph V) (hm : Fintype.card V = m)
      (hT : H.IsTree) (f₁ : Q ≃ V),
      let S := dfsMatchingsAux m H hm hT f₁
      (∀ M ∈ S, IsMatchingSet H M) ∧
      (∀ M ∈ S, M.card = 1) ∧
      S.length ≤ (m - 2) ^ 2 ∧
      (∀ ⦃p₁ p₂ : Q⦄, p₁ ≠ p₂ →
        ∃ t ≤ S.length, H.Adj (stepBijection f₁ S t p₁) (stepBijection f₁ S t p₂)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V Q _ H hm hT f₁
    classical
    dsimp only
    by_cases hm2 : m ≤ 2
    · have hEqS : dfsMatchingsAux m H hm hT f₁ = [] := by
        rw [dfsMatchingsAux]; simp [hm2]
      rw [hEqS]
      refine ⟨by simp, by simp, by simp, fun p₁ p₂ hp ↦ ⟨0, le_rfl, ?_⟩⟩
      simp only [stepBijection_zero]
      obtain ⟨Q₀⟩ := hT.connected (f₁ p₁) (f₁ p₂)
      let P := Q₀.toPath
      exact adj_of_walk_support_length_le_two (f₁.injective.ne hp) P.1
        ((P.2.support_nodup.length_le_card).trans (hm ▸ hm2))
    · have hn : 3 ≤ Fintype.card V := by omega
      have hex := exists_leaf_phase_walk hT hn
      let v := Classical.choose hex
      let z := Classical.choose (Classical.choose_spec hex)
      let W := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      have hW := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      let q : Q := f₁.symm v
      let S₁ := walkMatchings W
      let f₂ := stepBijection f₁ S₁ S₁.length
      have hf₂q : f₂ q = z := stepBijection_walkMatchings_end f₁ W (f₁.apply_symm_apply v)
      let f₂' := restrictEquivNe f₂ hf₂q
      have hconn' : (H.induce {x : V | x ≠ z}).Connected :=
        hT.connected.induce_compl_singleton_of_degree_eq_one hW.1
      have hT' : (H.induce {x : V | x ≠ z}).IsTree := ⟨hconn', hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card {x : V | x ≠ z} = m - 1 := by
        have hc := card_subtype_ne z
        convert hc using 1
        exact hm.symm ▸ rfl
      let S₂' := dfsMatchingsAux (m - 1) (H.induce {x : V | x ≠ z}) hcard' hT' f₂'
      let S₂ := S₂'.map (Finset.map (Embedding.subtype (· ≠ z)).sym2Map)
      have hEqS : dfsMatchingsAux m H hm hT f₁ = S₁ ++ S₂ := by
        rw [dfsMatchingsAux]; simp only [hm2, ↓reduceDIte]; rfl
      rw [hEqS]
      obtain ⟨hS₂_match, hS₂_card, hS₂_len, hS₂_adj⟩ :=
        ih (m - 1) (by omega) (H.induce {x : V | x ≠ z}) hcard' hT' f₂'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro M hM
        rcases List.mem_append.mp hM with hM₁ | hM₂
        · exact walkMatchings_isMatching W M hM₁
        · rcases List.mem_map.mp hM₂ with ⟨M', hM', rfl⟩
          exact isMatchingSet_map_subtype (hS₂_match M' hM')
      · intro M hM
        rcases List.mem_append.mp hM with hM₁ | hM₂
        · exact walkMatchings_card_eq_one W M hM₁
        · rcases List.mem_map.mp hM₂ with ⟨M', hM', rfl⟩
          rw [Finset.card_map, hS₂_card M' hM']
      · have hS₁_len : S₁.length = W.length := walkMatchings_length W
        have hS₂_map_len : S₂.length = S₂'.length := List.length_map _
        have hW_len : W.length ≤ 2 * m - 5 := hm ▸ hW.2.2
        have hS₂_bound : S₂'.length ≤ (m - 1 - 2) ^ 2 := hS₂_len
        rw [List.length_append, hS₁_len, hS₂_map_len]
        have hsq : (2 * m - 5) + (m - 1 - 2) ^ 2 = (m - 2) ^ 2 := by
          have h1 : 2 * m - 5 = 2 * (m - 3) + 1 := by omega
          have h2 : m - 1 - 2 = m - 3 := by omega
          have h3 : m - 2 = (m - 3) + 1 := by omega
          rw [h1, h2, h3]; ring
        omega
      · intro p₁ p₂ hp₁₂
        by_cases hp₁q : p₁ = q
        · subst hp₁q
          obtain ⟨t, ht, hadj⟩ := exists_adj_walkMatchings_of_nonleaves hT.connected hn f₁ W
            (f₁.apply_symm_apply v) hp₁₂.symm hW.2.1
          refine ⟨t, Nat.le_trans ht (by rw [List.length_append]; exact Nat.le_add_right _ _), ?_⟩
          rwa [stepBijection_append_of_le f₁ S₁ S₂ ht]
        · by_cases hp₂q : p₂ = q
          · subst hp₂q
            obtain ⟨t, ht, hadj⟩ := exists_adj_walkMatchings_of_nonleaves hT.connected hn f₁ W
              (f₁.apply_symm_apply v) hp₁₂ hW.2.1
            refine ⟨t, Nat.le_trans ht (by rw [List.length_append]; exact Nat.le_add_right _ _), ?_⟩
            rw [stepBijection_append_of_le f₁ S₁ S₂ ht]
            exact hadj.symm
          · have hsub_ne : (⟨p₁, hp₁q⟩ : {r : Q // r ≠ q}) ≠ ⟨p₂, hp₂q⟩ :=
              fun h ↦ hp₁₂ (congrArg Subtype.val h)
            obtain ⟨t', ht', hadj'⟩ := hS₂_adj hsub_ne
            refine ⟨S₁.length + t', ?_, ?_⟩
            · have hS₂_map_len : S₂.length = S₂'.length := List.length_map _
              have ht'_bound : t' ≤ S₂'.length := ht'
              rw [List.length_append, hS₂_map_len]
              omega
            · rw [stepBijection_append_add f₁ S₁ S₂ t']
              have heq₁ := stepBijection_map_subtype f₂ hf₂q S₂' hS₂_match t' ⟨p₁, hp₁q⟩
              have heq₂ := stepBijection_map_subtype f₂ hf₂q S₂' hS₂_match t' ⟨p₂, hp₂q⟩
              change H.Adj (stepBijection f₂ S₂ t' p₁) (stepBijection f₂ S₂ t' p₂)
              rw [heq₁, heq₂]
              exact hadj'

end TreeWalks

/-! ### DFS Tree Swap Algorithm and Tree Swap/Step Bounds -/

section DFSSwapAlgorithm

variable {V Q : Type*}

/-- Constructive sequential DFS swap solution to `(H, ⊤)` for any finite tree `H` and initial
bijection `f₁ : Q ≃ V`, executing one edge swap per step along leaf-to-leaf DFS tree phases. -/
noncomputable def dfsSwapSolution [Fintype V] (H : SimpleGraph V) (hT : H.IsTree) (f₁ : Q ≃ V) :
    Solution H (⊤ : SimpleGraph Q) where
  init := f₁
  matchings := dfsMatchingsAux (Fintype.card V) H rfl hT f₁
  isMatching := (dfsMatchingsAux_spec (Fintype.card V) H rfl hT f₁).1
  adj_cond _ _ hpq := (dfsMatchingsAux_spec (Fintype.card V) H rfl hT f₁).2.2.2 hpq

@[simp, grind =]
theorem dfsSwapSolution_init [Fintype V] (H : SimpleGraph V) (hT : H.IsTree) (f₁ : Q ≃ V) :
    (dfsSwapSolution H hT f₁).init = f₁ := by rfl

/-- Every matching in `dfsSwapSolution H hT f₁` is a single-edge swap (`card = 1`). -/
theorem dfsSwapSolution_card_eq_one [Fintype V] (H : SimpleGraph V) (hT : H.IsTree) (f₁ : Q ≃ V)
    {M : Finset (Sym2 V)} (hM : M ∈ (dfsSwapSolution H hT f₁).matchings) : M.card = 1 :=
  (dfsMatchingsAux_spec (Fintype.card V) H rfl hT f₁).2.1 M hM

private theorem sum_card_eq_length_of_forall_one {α : Type*} {L : List (Finset α)}
    (h1 : ∀ M ∈ L, M.card = 1) : (L.map Finset.card).sum = L.length := by
  induction L with
  | nil => rfl
  | cons M L' ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      h1 M List.mem_cons_self, ih fun M' hM' ↦ h1 M' (List.mem_cons_of_mem _ hM')]
    omega

/-- Sequentiality of `dfsSwapSolution`: because each step executes exactly one swap, the number of
steps equals the number of swaps. -/
@[simp, grind =]
theorem dfsSwapSolution_numSteps_eq_numSwaps [Fintype V] (H : SimpleGraph V) (hT : H.IsTree)
    (f₁ : Q ≃ V) :
    (dfsSwapSolution H hT f₁).numSteps = (dfsSwapSolution H hT f₁).numSwaps := by
  rw [Solution.numSteps_def, Solution.numSwaps_def,
    sum_card_eq_length_of_forall_one fun M hM ↦ dfsSwapSolution_card_eq_one H hT f₁ hM]

/-- For any finite tree `H` on `n` vertices, `dfsSwapSolution H hT f₁` uses at most `(n - 2) ^ 2`
swaps. -/
theorem dfsSwapSolution_numSwaps_le [Fintype V] (H : SimpleGraph V) (hT : H.IsTree) (f₁ : Q ≃ V) :
    (dfsSwapSolution H hT f₁).numSwaps ≤ (Fintype.card V - 2) ^ 2 := by
  rw [← dfsSwapSolution_numSteps_eq_numSwaps, Solution.numSteps_def]
  exact (dfsMatchingsAux_spec (Fintype.card V) H rfl hT f₁).2.2.1

/-- For any finite tree `H` on `n` vertices, `dfsSwapSolution H hT f₁` uses at most `(n - 2) ^ 2`
steps. -/
theorem dfsSwapSolution_numSteps_le [Fintype V] (H : SimpleGraph V) (hT : H.IsTree) (f₁ : Q ≃ V) :
    (dfsSwapSolution H hT f₁).numSteps ≤ (Fintype.card V - 2) ^ 2 := by
  rw [dfsSwapSolution_numSteps_eq_numSwaps]
  exact dfsSwapSolution_numSwaps_le H hT f₁

/-- On any finite tree `H` and complete algorithm graph `⊤` with `|Q| = |V|`, the minimum number
of swaps satisfies `MS(H, ⊤) ≤ (|V| - 2) ^ 2`. -/
theorem minSwaps_tree_complete_le [Fintype V] [Fintype Q] (H : SimpleGraph V) (hT : H.IsTree)
    (hcard : Fintype.card Q = Fintype.card V) :
    minSwaps H (⊤ : SimpleGraph Q) ≤ (((Fintype.card V - 2) ^ 2 : ℕ) : ℕ∞) := by
  let S := dfsSwapSolution H hT (Fintype.equivOfCardEq hcard)
  exact S.minSwaps_le.trans (Nat.cast_le.mpr (dfsSwapSolution_numSwaps_le H hT _))

/-- On any finite tree `H` and complete algorithm graph `⊤` with `|Q| = |V|`, the minimum number
of steps satisfies `MT(H, ⊤) ≤ (|V| - 2) ^ 2`. -/
theorem minSteps_tree_complete_le [Fintype V] [Fintype Q] (H : SimpleGraph V) (hT : H.IsTree)
    (hcard : Fintype.card Q = Fintype.card V) :
    minSteps H (⊤ : SimpleGraph Q) ≤ (((Fintype.card V - 2) ^ 2 : ℕ) : ℕ∞) :=
  (minSteps_le_minSwaps H _).trans (minSwaps_tree_complete_le H hT hcard)

end DFSSwapAlgorithm

/-! ### Quadratic Swap and Step Upper Bounds for Connected TMP Instances -/

section QuadraticUpperBounds

variable {V Q : Type*}

/-- Every finite TMP instance `(H, A)` with `H` connected and `|Q| = |V|` admits a solution with
at most `(|V| - 2) ^ 2` swaps and at most `(|V| - 2) ^ 2` steps. -/
theorem exists_solution_quad_upper_bound [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hH : H.Connected)
    (hcard : Fintype.card Q = Fintype.card V) :
    ∃ S : Solution H A,
      S.numSwaps ≤ (Fintype.card V - 2) ^ 2 ∧ S.numSteps ≤ (Fintype.card V - 2) ^ 2 := by
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  let S₀ := dfsSwapSolution T hT (Fintype.equivOfCardEq hcard)
  refine ⟨S₀.mono hTH le_top, ?_, ?_⟩
  · rw [Solution.numSwaps_mono]
    exact dfsSwapSolution_numSwaps_le T hT _
  · rw [Solution.numSteps_mono]
    exact dfsSwapSolution_numSteps_le T hT _

/-- Quadratic swap upper bound `MS(H, A) ≤ (|V| - 2) ^ 2` for any connected hardware graph `H` and
algorithm graph `A` with `|Q| = |V|`. -/
theorem minSwaps_le_sq_of_connected [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hH : H.Connected)
    (hcard : Fintype.card Q = Fintype.card V) :
    minSwaps H A ≤ (((Fintype.card V - 2) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨S, hSwaps, _⟩ := exists_solution_quad_upper_bound H A hH hcard
  exact S.minSwaps_le.trans (Nat.cast_le.mpr hSwaps)

/-- Quadratic step upper bound `MT(H, A) ≤ (|V| - 2) ^ 2` for any connected hardware graph `H` and
algorithm graph `A` with `|Q| = |V|`. -/
theorem minSteps_le_sq_of_connected [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hH : H.Connected)
    (hcard : Fintype.card Q = Fintype.card V) :
    minSteps H A ≤ (((Fintype.card V - 2) ^ 2 : ℕ) : ℕ∞) :=
  (minSteps_le_minSwaps H A).trans (minSwaps_le_sq_of_connected H A hH hcard)

private theorem norm_nat_le_norm_sq_of_le_sub_two_sq {m n : ℕ} (hm : m ≤ (n - 2) ^ 2) :
    ‖(m : ℝ)‖ ≤ ‖(n : ℝ) ^ 2‖ := by
  have hmn : m ≤ n ^ 2 := hm.trans (Nat.pow_le_pow_left (Nat.sub_le n 2) 2)
  rw [Real.norm_natCast, ← Nat.cast_pow, Real.norm_natCast]
  exact Nat.cast_le.mpr hmn

/-- Every `n`-node family of TMP instances `(H n, A n)` whose hardware graphs are connected for
`n ≥ 1` admits a family of solutions `S n` whose swap and step counts are both `O(n ^ 2)`. -/
theorem exists_solution_family_isBigO_sq {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) (A : ∀ n, SimpleGraph (Q n))
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hH : ∀ n, 1 ≤ n → (H n).Connected) :
    ∃ S : ∀ n, Solution (H n) (A n),
      ((fun n : ℕ ↦ ((S n).numSwaps : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      ((fun n : ℕ ↦ ((S n).numSteps : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) := by
  have hex : ∀ n : ℕ, ∃ S : Solution (H n) (A n),
      S.numSwaps ≤ (n - 2) ^ 2 ∧ S.numSteps ≤ (n - 2) ^ 2 := by
    intro n
    cases n with
    | zero =>
      have hsub : Subsingleton (Q 0) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [hQ 0]; omega)
      refine ⟨{ init := Fintype.equivOfCardEq ((hQ 0).trans (hV 0).symm)
                matchings := []
                isMatching := by simp
                adj_cond := fun p q hpq ↦
                  False.elim ((A 0).ne_of_adj hpq (Subsingleton.elim p q)) },
        by simp, by simp⟩
    | succ k =>
      simpa [hV (k + 1)] using exists_solution_quad_upper_bound (H (k + 1)) (A (k + 1))
        (hH (k + 1) (Nat.succ_pos k)) ((hQ (k + 1)).trans (hV (k + 1)).symm)
  choose S hS using hex
  refine ⟨S, ?_, ?_⟩
  · exact Asymptotics.IsBigO.of_bound'
      (Filter.Eventually.of_forall fun n ↦ norm_nat_le_norm_sq_of_le_sub_two_sq (hS n).1)
  · exact Asymptotics.IsBigO.of_bound'
      (Filter.Eventually.of_forall fun n ↦ norm_nat_le_norm_sq_of_le_sub_two_sq (hS n).2)

/-- Asymptotic `O(n ^ 2)` bound on the minimum number of swaps `MS(H n, A n)` across any `n`-node
family of connected TMP instances, paired with finiteness `MS(H n, A n) ≠ ⊤`. -/
theorem minSwaps_isBigO_sq {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) (A : ∀ n, SimpleGraph (Q n))
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hH : ∀ n, 1 ≤ n → (H n).Connected) :
    (∀ n, 1 ≤ n → minSwaps (H n) (A n) ≠ ⊤) ∧
      ((fun n : ℕ ↦ ((minSwaps (H n) (A n)).toNat : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2)) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (minSwaps_le_sq_of_connected (H n) (A n) (hH n hn) ((hQ n).trans (hV n).symm))
  · refine Asymptotics.IsBigO.of_bound' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hle := minSwaps_le_sq_of_connected (H n) (A n) (hH n hn) ((hQ n).trans (hV n).symm)
    rw [hV n] at hle
    have hnat : (minSwaps (H n) (A n)).toNat ≤ (n - 2) ^ 2 := by
      have hle' := ENat.toNat_le_toNat hle (ENat.natCast_ne_top ((n - 2) ^ 2))
      rwa [ENat.toNat_natCast] at hle'
    exact norm_nat_le_norm_sq_of_le_sub_two_sq hnat

/-- Asymptotic `O(n ^ 2)` bound on the minimum number of steps `MT(H n, A n)` across any `n`-node
family of connected TMP instances, paired with finiteness `MT(H n, A n) ≠ ⊤`. -/
theorem minSteps_isBigO_sq {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) (A : ∀ n, SimpleGraph (Q n))
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hH : ∀ n, 1 ≤ n → (H n).Connected) :
    (∀ n, 1 ≤ n → minSteps (H n) (A n) ≠ ⊤) ∧
      ((fun n : ℕ ↦ ((minSteps (H n) (A n)).toNat : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2)) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (minSteps_le_sq_of_connected (H n) (A n) (hH n hn) ((hQ n).trans (hV n).symm))
  · refine Asymptotics.IsBigO.of_bound' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hle := minSteps_le_sq_of_connected (H n) (A n) (hH n hn) ((hQ n).trans (hV n).symm)
    rw [hV n] at hle
    have hnat : (minSteps (H n) (A n)).toNat ≤ (n - 2) ^ 2 := by
      have hle' := ENat.toNat_le_toNat hle (ENat.natCast_ne_top ((n - 2) ^ 2))
      rwa [ENat.toNat_natCast] at hle'
    exact norm_nat_le_norm_sq_of_le_sub_two_sq hnat

end QuadraticUpperBounds

/-! ### Exact Step and Swap Counts on Star Hardware Graphs -/

section StarGraphBounds

variable {V Q : Type*}

private def starCenterSwaps (r : V) (L : List V) : List (Finset (Sym2 V)) :=
  L.map fun v ↦ ({s(r, v)} : Finset (Sym2 V))

private theorem starCenterSwaps_isMatching {r : V} {L : List V} (hr : ∀ v ∈ L, v ≠ r) :
    ∀ M ∈ starCenterSwaps r L, IsMatchingSet (SimpleGraph.starGraph r) M := by
  intro M hM
  rcases List.mem_map.mp hM with ⟨v, hv, rfl⟩
  exact isMatchingSet_singleton.mpr (SimpleGraph.starGraph_center_adj (hr v hv).symm)

private theorem exists_center_visit_starCenterSwaps (f₁ : Q ≃ V) {r : V} {L : List V}
    (hnd : L.Nodup) (hr : ∀ v ∈ L, v ≠ r) {p : Q} (hp : f₁ p = r ∨ f₁ p ∈ L) :
    ∃ t ≤ (starCenterSwaps r L).length, stepBijection f₁ (starCenterSwaps r L) t p = r := by
  induction L generalizing f₁ with
  | nil =>
    simp only [List.not_mem_nil, or_false] at hp
    exact ⟨0, le_rfl, by simpa [starCenterSwaps] using hp⟩
  | cons v L' ih =>
    simp only [List.nodup_cons] at hnd
    rcases hp with hpr | hpL
    · exact ⟨0, Nat.zero_le _, by simpa [starCenterSwaps] using hpr⟩
    · rcases List.mem_cons.mp hpL with hpv | hpL'
      · refine ⟨1, by simp [starCenterSwaps], ?_⟩
        simp [starCenterSwaps, hpv]
      · by_cases hpr : f₁ p = r
        · exact ⟨0, Nat.zero_le _, by simpa [starCenterSwaps] using hpr⟩
        · have hpv : f₁ p ≠ v := fun hEq ↦ hnd.1 (hEq ▸ hpL')
          let f₂ := f₁.trans (matchingPerm ({s(r, v)} : Finset (Sym2 V)))
          have hf₂p : f₂ p = f₁ p := by simp [f₂, edgeSwap_apply_of_ne_of_ne hpr hpv]
          obtain ⟨t', ht', heq⟩ := ih f₂ hnd.2 (fun w hw ↦ hr w (List.mem_cons_of_mem _ hw))
            (Or.inr (hf₂p.symm ▸ hpL'))
          refine ⟨t' + 1, ?_, ?_⟩
          · simp only [starCenterSwaps, List.map_cons, List.length_cons]
            exact Nat.succ_le_succ ht'
          · simpa [starCenterSwaps, f₂] using heq

private noncomputable def starLeafTargets [Fintype V] (r : V) : List V := by
  classical exact ((Finset.univ.erase r).toList).tail

private theorem starLeafTargets_spec [Fintype V] (r : V) (hV : 2 ≤ Fintype.card V) :
    (starLeafTargets r).Nodup ∧
      (∀ v ∈ starLeafTargets r, v ≠ r) ∧
      (starLeafTargets r).length = Fintype.card V - 2 ∧
      ∃ w : V, ∀ x : V, x = r ∨ x = w ∨ x ∈ starLeafTargets r := by
  classical
  let others := (Finset.univ.erase r).toList
  have htail : starLeafTargets r = others.tail := by rw [starLeafTargets]
  have hlen : others.length = Fintype.card V - 1 := by
    simp [others, Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hnd : others.Nodup := Finset.nodup_toList _
  have hmem : ∀ x : V, x ∈ others ↔ x ≠ r := by simp [others]
  cases hcons : others with
  | nil => rw [hcons, List.length_nil] at hlen; omega
  | cons w L =>
    have hEq : starLeafTargets r = L := by rw [htail, hcons]; rfl
    rw [hEq]
    rw [hcons, List.nodup_cons] at hnd
    rw [hcons, List.length_cons] at hlen
    refine ⟨hnd.2, fun v hv ↦ (hmem v).mp (hcons ▸ List.mem_cons_of_mem w hv), by omega, w,
      fun x ↦ ?_⟩
    by_cases hxr : x = r
    · exact Or.inl hxr
    · have hx_in : x ∈ w :: L := hcons ▸ (hmem x).mpr hxr
      rcases List.mem_cons.mp hx_in with rfl | hxL
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hxL)

/-- Optimal `(|V| - 2)`-swap, `(|V| - 2)`-step solution on `SimpleGraph.starGraph r` against the
complete algorithm graph `⊤` for `|V| ≥ 2`. -/
noncomputable def starSwapSolution [Fintype V] (r : V) (hV : 2 ≤ Fintype.card V) (f₁ : Q ≃ V) :
    Solution (SimpleGraph.starGraph r) (⊤ : SimpleGraph Q) where
  init := f₁
  matchings := starCenterSwaps r (starLeafTargets r)
  isMatching := starCenterSwaps_isMatching (starLeafTargets_spec r hV).2.1
  adj_cond p q hpq := by
    obtain ⟨hnd, hr, _, w, hcov⟩ := starLeafTargets_spec r hV
    have hne : f₁ p ≠ f₁ q := f₁.injective.ne hpq
    have hp_or_hq : (f₁ p = r ∨ f₁ p ∈ starLeafTargets r) ∨
        (f₁ q = r ∨ f₁ q ∈ starLeafTargets r) := by
      rcases hcov (f₁ p) with hpr | hpw | hpL
      · exact Or.inl (Or.inl hpr)
      · rcases hcov (f₁ q) with hqr | hqw | hqL
        · exact Or.inr (Or.inl hqr)
        · exact absurd (hpw.trans hqw.symm) hne
        · exact Or.inr (Or.inr hqL)
      · exact Or.inl (Or.inr hpL)
    rcases hp_or_hq with hp' | hq'
    · obtain ⟨t, ht, hpt⟩ := exists_center_visit_starCenterSwaps f₁ hnd hr hp'
      have hqt : stepBijection f₁ _ t q ≠ r := fun h ↦
        hpq ((stepBijection f₁ _ t).injective (hpt.trans h.symm))
      exact ⟨t, ht, hpt.symm ▸ SimpleGraph.starGraph_center_adj hqt.symm⟩
    · obtain ⟨t, ht, hqt⟩ := exists_center_visit_starCenterSwaps f₁ hnd hr hq'
      have hpt : stepBijection f₁ _ t p ≠ r := fun h ↦
        hpq ((stepBijection f₁ _ t).injective (h.trans hqt.symm))
      exact ⟨t, ht, hqt.symm ▸ SimpleGraph.starGraph_center_adj' hpt.symm⟩

@[simp, grind =]
theorem starSwapSolution_init [Fintype V] (r : V) (hV : 2 ≤ Fintype.card V) (f₁ : Q ≃ V) :
    (starSwapSolution r hV f₁).init = f₁ := by rfl

@[simp, grind =]
theorem starSwapSolution_numSteps [Fintype V] (r : V) (hV : 2 ≤ Fintype.card V) (f₁ : Q ≃ V) :
    (starSwapSolution r hV f₁).numSteps = Fintype.card V - 2 := by
  rw [Solution.numSteps_def]
  change (starCenterSwaps r (starLeafTargets r)).length = Fintype.card V - 2
  rw [starCenterSwaps, List.length_map, (starLeafTargets_spec r hV).2.2.1]

@[simp, grind =]
theorem starSwapSolution_numSwaps [Fintype V] (r : V) (hV : 2 ≤ Fintype.card V) (f₁ : Q ≃ V) :
    (starSwapSolution r hV f₁).numSwaps = Fintype.card V - 2 := by
  have h1 : ∀ M ∈ (starSwapSolution r hV f₁).matchings, M.card = 1 := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨v, _, rfl⟩
    simp
  rw [Solution.numSwaps_def, sum_card_eq_length_of_forall_one h1, ← Solution.numSteps_def,
    starSwapSolution_numSteps]

/-- Every TMP solution on `SimpleGraph.starGraph r` against `⊤ : SimpleGraph Q` with `|Q| = |V|`
and `|V| ≥ 2` requires at least `|V| - 2` steps. -/
theorem card_sub_two_le_numSteps_starGraph [Fintype V] [Fintype Q] (r : V)
    (hV : 2 ≤ Fintype.card V) (hcard : Fintype.card Q = Fintype.card V)
    (S : Solution (SimpleGraph.starGraph r) (⊤ : SimpleGraph Q)) :
    Fintype.card V - 2 ≤ S.numSteps := by
  classical
  by_contra hlt
  let centerTok : ℕ → Q := fun t ↦ (stepBijection S.init S.matchings t).symm r
  let visited : Finset Q := (Finset.range (S.numSteps + 1)).image centerTok
  have hvis_card : visited.card ≤ S.numSteps + 1 :=
    Finset.card_image_le.trans (by simp)
  have hunvis_card : 1 < (Finset.univ \ visited).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ visited), Finset.card_univ, hcard]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hunvis_card
  obtain ⟨t, ht, hadj⟩ := S.adj_cond hpq
  have ht_mem : t ∈ Finset.range (S.numSteps + 1) := by
    rw [Finset.mem_range, Solution.numSteps_def]; omega
  rcases (SimpleGraph.starGraph_adj.mp hadj).2 with hpr | hqr
  · have hp_vis : p ∈ visited := Finset.mem_image.mpr
      ⟨t, ht_mem, by simp [centerTok, ← hpr]⟩
    exact (Finset.mem_sdiff.mp hp).2 hp_vis
  · have hq_vis : q ∈ visited := Finset.mem_image.mpr
      ⟨t, ht_mem, by simp [centerTok, ← hqr]⟩
    exact (Finset.mem_sdiff.mp hq).2 hq_vis

/-- Exact minimum step count `MT(K_{1,n-1}, K_n) = n - 2` on any finite star graph of order
`n = |V| ≥ 2` against a complete graph with `|Q| = |V|`. -/
theorem minSteps_starGraph_complete [Fintype V] [Fintype Q] (r : V)
    (hV : 2 ≤ Fintype.card V) (hcard : Fintype.card Q = Fintype.card V) :
    minSteps (SimpleGraph.starGraph r) (⊤ : SimpleGraph Q) = ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
  rw [minSteps_eq_natCast_iff]
  exact ⟨⟨starSwapSolution r hV (Fintype.equivOfCardEq hcard), starSwapSolution_numSteps r hV _⟩,
    card_sub_two_le_numSteps_starGraph r hV hcard⟩

/-- Exact minimum swap count `MS(K_{1,n-1}, K_n) = n - 2` on any finite star graph of order
`n = |V| ≥ 2` against a complete graph with `|Q| = |V|`. -/
theorem minSwaps_starGraph_complete [Fintype V] [Fintype Q] (r : V)
    (hV : 2 ≤ Fintype.card V) (hcard : Fintype.card Q = Fintype.card V) :
    minSwaps (SimpleGraph.starGraph r) (⊤ : SimpleGraph Q) = ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · let S := starSwapSolution r hV (Fintype.equivOfCardEq hcard)
    simpa [S] using S.minSwaps_le
  · rw [← minSteps_starGraph_complete r hV hcard]
    exact minSteps_le_minSwaps _ _

/-- Exact minimum step count `MT(K_{1,n-1}, K_n) = n - 2` on `Fin n` (`2 ≤ n`) centered at `0`. -/
theorem minSteps_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    minSteps (SimpleGraph.starGraph (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n)) (⊤ : SimpleGraph (Fin n)) =
      ((n - 2 : ℕ) : ℕ∞) := by
  simpa using minSteps_starGraph_complete (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n)
    (by simp [hn]) (by simp)

/-- Exact minimum swap count `MS(K_{1,n-1}, K_n) = n - 2` on `Fin n` (`2 ≤ n`) centered at `0`. -/
theorem minSwaps_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    minSwaps (SimpleGraph.starGraph (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n)) (⊤ : SimpleGraph (Fin n)) =
      ((n - 2 : ℕ) : ℕ∞) := by
  simpa using minSwaps_starGraph_complete (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n)
    (by simp [hn]) (by simp)

end StarGraphBounds

end Papers.arxiv_2507_12199
