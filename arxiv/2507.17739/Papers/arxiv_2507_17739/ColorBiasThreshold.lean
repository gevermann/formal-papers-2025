module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_17739.MainResults
import Papers.arxiv_2507_17739.PosaPathForest

/-!
# Color-Biased Hamilton Cycle Minimum-Degree Threshold

This module proves the full color-biased Hamilton cycle minimum-degree threshold theorem of
Freschi–Hyde–Lada–Treglown and Gishboliner–Krivelevich–Michaeli cited as Theorem 1.1 in Lean
with standard axioms:

For `2 ≤ r`, `0 ≤ m ≤ n / (28 r²)`, and any `n`-vertex `r`-edge-colored graph `(G, χ)` with
minimum degree `δ(G) ≥ (r + 1) n / (2 r) + m`, `G` contains a Hamilton cycle `H` with color-bias
`d_χ(H) ≥ 2 m`.

## Proof overview

1. The `m = 0` base case reduces directly to `exists_isHamiltonCycle_colorBias_ge_zero`.
2. For `m ≥ 1`, set `L = ⌈n / r + 2 m⌉` and `k = n - L`, and for each color `c : Fin r` form the
   join `augGraph (χ.labelGraph c) k` on `V ⊕ Fin k` with a clique `K_k` complete to `V`.
3. If some `augGraph (χ.labelGraph c) k` is Hamiltonian, rotating a Hamilton cycle to a vertex of
   `Fin k` and deleting `Fin k` decomposes `V` into at most `k` vertex-disjoint monochromatic
   paths of total length at least `L`. Trimming to `L` edges and applying Pósa's path-forest lemma
   (`include_path_forest_nat`) produces a Hamilton cycle of `G` with at least `L` edges of color
   `c`, giving `d_χ(H) ≥ L - n / r ≥ 2 m`.
4. Otherwise, applying the contrapositive of Chvátal's theorem
   (`SimpleGraph.isHamiltonian_of_chvatal`) in each color `c` and summing degrees over the
   complement of the high-color-degree vertex sets yields a quadratic contradiction for all
   `r ≥ 2`.

## Main declarations

- `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge`
- `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge_nat`
- `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge_of_nonempty`
- `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge_of_eq`

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 1, Theorem 1.1
(`\label{thm:2021SIDMA}`, lines 180–184).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function SimpleGraph

/-! ### 1. Clique-Join Auxiliary Graph `augGraph` and Color-Degree Sum -/

section AugGraph

private def augGraph {V : Type*} (Gc : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj a b := match a, b with
    | .inl u, .inl v => Gc.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := ⟨fun a b h ↦ match a, b with
    | .inl _, .inl _ => h.symm
    | .inl _, .inr _ => trivial
    | .inr _, .inl _ => trivial
    | .inr _, .inr _ => h.symm⟩
  loopless := ⟨fun a h ↦ match a with
    | .inl _ => Gc.loopless.irrefl _ h
    | .inr _ => h rfl⟩

private instance instDecidableRelAugGraph {V : Type*} (Gc : SimpleGraph V) [DecidableRel Gc.Adj]
    (k : ℕ) : DecidableRel (augGraph Gc k).Adj := fun a b ↦
  match a, b with
  | .inl u, .inl v => inferInstanceAs (Decidable (Gc.Adj u v))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))

private lemma augGraph_degree_inl {V : Type*} [Fintype V]
    (Gc : SimpleGraph V) [DecidableRel Gc.Adj] (k : ℕ) (v : V) :
    (augGraph Gc k).degree (.inl v) = Gc.degree v + k := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Gc.card_neighborFinset_eq_degree]
  let S₁ : Finset (V ⊕ Fin k) := (Gc.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (V ⊕ Fin k) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hset : (augGraph Gc k).neighborFinset (.inl v) = S₁ ∪ S₂ := by
    ext x
    rw [mem_neighborFinset, Finset.mem_union]
    cases x with
    | inl w =>
      simp only [S₁, S₂, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        mem_neighborFinset, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      rfl
    | inr j =>
      refine ⟨fun _ ↦ Or.inr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩), fun _ ↦ trivial⟩
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

private lemma augGraph_degree_inr {V : Type*} [Fintype V]
    (Gc : SimpleGraph V) [DecidableRel Gc.Adj] (k : ℕ) (z : Fin k) :
    (augGraph Gc k).degree (.inr z) = Fintype.card V + k - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : (augGraph Gc k).neighborFinset (.inr z) = Finset.univ.erase (.inr z) := by
    ext x
    rw [mem_neighborFinset, Finset.mem_erase]
    cases x with
    | inl w =>
      refine ⟨fun _ ↦ ⟨Sum.inl_ne_inr, Finset.mem_univ _⟩, fun _ ↦ trivial⟩
    | inr j =>
      refine ⟨fun h ↦ ⟨fun heq ↦ h (Sum.inr.inj heq).symm, Finset.mem_univ _⟩,
        fun ⟨hne, _⟩ ↦ fun heq ↦ hne (congrArg Sum.inr heq.symm)⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]

private lemma sum_ncard_neighborSet_labelGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (v : V) :
    ∑ c : Fin r, ((χ.labelGraph c).neighborSet v).ncard = (G.neighborSet v).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hpart : ∀ c : Fin r, ((χ.labelGraph c).neighborSet v).ncard =
      ((G.neighborSet v).toFinset.filter fun w ↦ w ∈ (χ.labelGraph c).neighborSet v).card := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, mem_neighborSet,
      EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨hG, hget⟩ ↦ ⟨hG, hG, hget⟩, fun ⟨_, hG, hget⟩ ↦ ⟨hG, hget⟩⟩
  simp_rw [hpart]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun c : Fin r ↦
        (G.neighborSet v).toFinset.filter fun w ↦ w ∈ (χ.labelGraph c).neighborSet v) =
        (G.neighborSet v).toFinset := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Set.mem_toFinset, mem_neighborSet, EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨_, hwG, _⟩ ↦ hwG, fun hwG ↦ ⟨χ.get v w hwG, hwG, hwG, rfl⟩⟩
    rw [hunion, ← Set.ncard_coe_finset, Set.coe_toFinset]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have h₁ := (Finset.mem_filter.mp hw₁).2
    have h₂ := (Finset.mem_filter.mp hw₂).2
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at h₁ h₂
    rcases h₁ with ⟨hadj₁, hc₁⟩
    rcases h₂ with ⟨hadj₂, hc₂⟩
    exact hne (hc₁.symm.trans hc₂)

end AugGraph

/-! ### 2. Path-Forest Extraction from a Hamilton Cycle in `augGraph` -/

section PathForestExtraction

private def isLeftb {V : Type*} {k : ℕ} : V ⊕ Fin k → Bool
  | .inl _ => true
  | .inr _ => false

private def isRightb {V : Type*} {k : ℕ} : V ⊕ Fin k → Bool
  | .inl _ => false
  | .inr _ => true

private lemma countP_isLeftb_inl {V : Type*} {k : ℕ} (u : V) (l : List (V ⊕ Fin k)) :
    (Sum.inl u :: l).countP isLeftb = l.countP isLeftb + 1 := by
  simp [List.countP_cons, isLeftb]

private lemma countP_isLeftb_inr {V : Type*} {k : ℕ} (j : Fin k) (l : List (V ⊕ Fin k)) :
    (Sum.inr j :: l).countP isLeftb = l.countP isLeftb := by
  simp [isLeftb]

private lemma countP_isRightb_inl {V : Type*} {k : ℕ} (u : V) (l : List (V ⊕ Fin k)) :
    (Sum.inl u :: l).countP isRightb = l.countP isRightb := by
  simp [isRightb]

private lemma countP_isRightb_inr {V : Type*} {k : ℕ} (j : Fin k) (l : List (V ⊕ Fin k)) :
    (Sum.inr j :: l).countP isRightb = l.countP isRightb + 1 := by
  simp [List.countP_cons, isRightb]

private def leftBonus {V : Type*} {k : ℕ} : V ⊕ Fin k → ℕ
  | .inl _ => 1
  | .inr _ => 0

private lemma extract_paths_from_walk {V : Type*} {Gc : SimpleGraph V} {k : ℕ} :
    ∀ {a b : V ⊕ Fin k} (W : (augGraph Gc k).Walk a b), W.IsPath →
      ∃ L : List (Σ u v : V, Gc.Walk u v),
        (∀ p ∈ L, p.2.2.IsPath) ∧
        L.Pairwise (fun p q ↦ List.Disjoint p.2.2.support q.2.2.support) ∧
        (∀ x : V, (∃ p ∈ L, x ∈ p.2.2.support) ↔ Sum.inl x ∈ W.support) ∧
        (∀ u : V, a = Sum.inl u →
          ∃ (v₀ : V) (q : Gc.Walk u v₀) (L' : List (Σ a b : V, Gc.Walk a b)),
            L = ⟨u, v₀, q⟩ :: L') ∧
        (L.map (fun p ↦ p.2.2.length)).sum + L.length = W.support.countP isLeftb ∧
        L.length ≤ W.support.countP isRightb + leftBonus a
  | a, _, .nil, _ => by
    cases a with
    | inl u =>
      refine ⟨[⟨u, u, .nil⟩], ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact Walk.IsPath.nil
      · intro x
        simp only [List.mem_singleton, exists_eq_left, Walk.support_nil, List.mem_singleton,
          Sum.inl.injEq]
      · intro u' hu'
        cases hu'
        exact ⟨u, .nil, [], rfl⟩
      · simp [isLeftb]
      · simp [isRightb, leftBonus]
    | inr j =>
      refine ⟨[], by simp, List.Pairwise.nil, ?_, ?_, ?_, ?_⟩
      · intro x
        simp only [List.not_mem_nil, false_and, exists_false, Walk.support_nil,
          List.mem_singleton, reduceCtorEq]
      · intro u hu
        cases hu
      · simp [isLeftb]
      · simp [isRightb, leftBonus]
  | _, _, @Walk.cons _ _ a c b hadj W', hW => by
    have ha_not_mem : a ∉ W'.support := (List.nodup_cons.mp hW.support_nodup).1
    obtain ⟨L', hL'_path, hL'_disj, hL'_cov, hL'_head, hL'_sum, hL'_len⟩ :=
      extract_paths_from_walk W' hW.of_cons
    cases a with
    | inl u =>
      have hu_not_L' : ∀ p ∈ L', u ∉ p.2.2.support := fun p hp hup ↦
        ha_not_mem ((hL'_cov u).mp ⟨p, hp, hup⟩)
      cases c with
      | inl v =>
        obtain ⟨v₀, q, L'', rfl⟩ := hL'_head v rfl
        have hadj_Gc : Gc.Adj u v := hadj
        have hq_path : q.IsPath := hL'_path ⟨v, v₀, q⟩ (List.mem_cons_self ..)
        have hu_not_q : u ∉ q.support := hu_not_L' ⟨v, v₀, q⟩ (List.mem_cons_self ..)
        let q' : Gc.Walk u v₀ := .cons hadj_Gc q
        have hq'_path : q'.IsPath := hq_path.cons hu_not_q
        refine ⟨⟨u, v₀, q'⟩ :: L'', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp''
          · exact hq'_path
          · exact hL'_path p (List.mem_cons_of_mem _ hp'')
        · refine List.pairwise_cons.mpr ⟨fun p hp'' ↦ ?_, (List.pairwise_cons.mp hL'_disj).2⟩
          have hdisj_q : List.Disjoint q.support p.2.2.support :=
            (List.pairwise_cons.mp hL'_disj).1 p hp''
          intro x hx₁ hx₂
          rw [Walk.support_cons, List.mem_cons] at hx₁
          rcases hx₁ with rfl | hxq
          · exact hu_not_L' p (List.mem_cons_of_mem _ hp'') hx₂
          · exact hdisj_q hxq hx₂
        · intro x
          rw [Walk.support_cons, List.mem_cons, Sum.inl.injEq]
          constructor
          · rintro ⟨p, hp, hxp⟩
            rcases List.mem_cons.mp hp with rfl | hp''
            · rw [Walk.support_cons, List.mem_cons] at hxp
              rcases hxp with rfl | hxq
              · exact Or.inl rfl
              · exact Or.inr ((hL'_cov x).mp ⟨⟨v, v₀, q⟩, List.mem_cons_self .., hxq⟩)
            · exact Or.inr ((hL'_cov x).mp ⟨p, List.mem_cons_of_mem _ hp'', hxp⟩)
          · rintro (hxu | hxW')
            · refine ⟨⟨u, v₀, q'⟩, List.mem_cons_self .., ?_⟩
              rw [hxu]
              exact Walk.start_mem_support _
            · obtain ⟨p, hp', hxp⟩ := (hL'_cov x).mpr hxW'
              rcases List.mem_cons.mp hp' with rfl | hp''
              · exact ⟨⟨u, v₀, q'⟩, List.mem_cons_self .., Walk.support_cons hadj_Gc q ▸
                  List.mem_cons_of_mem _ hxp⟩
              · exact ⟨p, List.mem_cons_of_mem _ hp'', hxp⟩
        · intro u' hu'
          cases hu'
          exact ⟨v₀, q', L'', rfl⟩
        · rw [Walk.support_cons, countP_isLeftb_inl]
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hL'_sum ⊢
          have hqlen : q'.length = q.length + 1 := Walk.length_cons hadj_Gc q
          omega
        · rw [Walk.support_cons, countP_isRightb_inl]
          simp only [List.length_cons, leftBonus] at hL'_len ⊢
          exact hL'_len
      | inr j =>
        refine ⟨⟨u, u, .nil⟩ :: L', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Walk.IsPath.nil
          · exact hL'_path p hp'
        · refine List.pairwise_cons.mpr ⟨fun p hp' x hx1 hx2 ↦ ?_, hL'_disj⟩
          rw [Walk.support_nil, List.mem_singleton] at hx1
          subst hx1
          exact hu_not_L' p hp' hx2
        · intro x
          rw [Walk.support_cons, List.mem_cons, Sum.inl.injEq]
          constructor
          · rintro ⟨p, hp, hxp⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · rw [Walk.support_nil, List.mem_singleton] at hxp
              exact Or.inl hxp
            · exact Or.inr ((hL'_cov x).mp ⟨p, hp', hxp⟩)
          · rintro (hxu | hxW')
            · refine ⟨⟨u, u, .nil⟩, List.mem_cons_self .., ?_⟩
              rw [hxu]
              exact Walk.start_mem_support _
            · obtain ⟨p, hp', hxp⟩ := (hL'_cov x).mpr hxW'
              exact ⟨p, List.mem_cons_of_mem _ hp', hxp⟩
        · intro u' hu'
          cases hu'
          exact ⟨u, .nil, L', rfl⟩
        · rw [Walk.support_cons, countP_isLeftb_inl]
          simp only [List.map_cons, List.sum_cons, List.length_cons, Walk.length_nil]
          omega
        · rw [Walk.support_cons, countP_isRightb_inl]
          simp only [List.length_cons, leftBonus] at hL'_len ⊢
          omega
    | inr j =>
      refine ⟨L', hL'_path, hL'_disj, ?_, fun _ h ↦ Sum.inl_ne_inr h.symm |>.elim, ?_, ?_⟩
      · intro x
        simpa [Walk.support_cons] using hL'_cov x
      · rw [Walk.support_cons, countP_isLeftb_inr]
        exact hL'_sum
      · rw [Walk.support_cons, countP_isRightb_inr]
        cases c <;> simp only [leftBonus] at hL'_len ⊢ <;> omega

private def trimWalk {V : Type*} {Gc : SimpleGraph V} {u : V} :
    ∀ {v : V}, Gc.Walk u v → ℕ → Σ v' : V, Gc.Walk u v'
  | _, _, 0 => ⟨u, .nil⟩
  | _, .nil, _ + 1 => ⟨u, .nil⟩
  | _, .cons hadj w, t + 1 =>
    let res := trimWalk w t
    ⟨res.1, .cons hadj res.2⟩

private lemma trimWalk_length {V : Type*} {Gc : SimpleGraph V} {u v : V}
    (w : Gc.Walk u v) (t : ℕ) : (trimWalk w t).2.length = min w.length t := by
  induction w generalizing t with
  | nil => cases t <;> simp [trimWalk]
  | cons hadj w ih =>
    cases t with
    | zero => simp [trimWalk]
    | succ t' =>
      simp only [trimWalk, Walk.length_cons]
      rw [ih t']
      omega

private lemma trimWalk_support_subset {V : Type*} {Gc : SimpleGraph V} {u v : V}
    (w : Gc.Walk u v) (t : ℕ) :
    ∀ x, x ∈ (trimWalk w t).2.support → x ∈ w.support := by
  induction w generalizing t with
  | nil =>
    cases t <;> intro x hx <;> simpa [trimWalk] using hx
  | cons hadj w ih =>
    cases t with
    | zero =>
      intro x hx
      rw [trimWalk, Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact Walk.start_mem_support _
    | succ t' =>
      intro x hx
      simp only [trimWalk, Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hxw
      · exact Or.inl rfl
      · exact Or.inr (ih t' x hxw)

private lemma trimWalk_isPath {V : Type*} {Gc : SimpleGraph V} {u v : V}
    {w : Gc.Walk u v} (hw : w.IsPath) (t : ℕ) : (trimWalk w t).2.IsPath := by
  induction w generalizing t with
  | nil => cases t <;> simp [trimWalk]
  | cons hadj w ih =>
    cases t with
    | zero => simp [trimWalk]
    | succ t' =>
      refine (ih hw.of_cons t').cons fun hu ↦ ?_
      exact (List.nodup_cons.mp hw.support_nodup).1 (trimWalk_support_subset w t' _ hu)

private def trimPathList {V : Type*} {Gc : SimpleGraph V} :
    List (Σ u v : V, Gc.Walk u v) → ℕ → List (Σ u v : V, Gc.Walk u v)
  | [], _ => []
  | _ :: _, 0 => []
  | ⟨u, v, w⟩ :: rest, t + 1 =>
    if t + 1 ≤ w.length then
      let res := trimWalk w (t + 1)
      [⟨u, res.1, res.2⟩]
    else
      ⟨u, v, w⟩ :: trimPathList rest (t + 1 - w.length)

private lemma trimPathList_props {V : Type*} {Gc : SimpleGraph V} :
    ∀ (L : List (Σ u v : V, Gc.Walk u v)) (t : ℕ),
      (∀ p ∈ L, p.2.2.IsPath) →
      L.Pairwise (fun p q ↦ List.Disjoint p.2.2.support q.2.2.support) →
      t ≤ (L.map (fun p ↦ p.2.2.length)).sum →
      (∀ p ∈ trimPathList L t, p.2.2.IsPath) ∧
      (trimPathList L t).Pairwise (fun p q ↦ List.Disjoint p.2.2.support q.2.2.support) ∧
      ((trimPathList L t).map (fun p ↦ p.2.2.length)).sum = t ∧
      ∀ p ∈ trimPathList L t, ∃ q ∈ L, ∀ x ∈ p.2.2.support, x ∈ q.2.2.support
  | [], 0, _, _, _ => by simp [trimPathList]
  | [], t + 1, _, _, hsum => by simp at hsum
  | _ :: _, 0, _, _, _ => by simp [trimPathList]
  | ⟨u, v, w⟩ :: rest, t + 1, hpath, hdisj, hsum => by
    by_cases hle : t + 1 ≤ w.length
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [trimPathList, hle, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        exact trimWalk_isPath (hpath ⟨u, v, w⟩ (List.mem_cons_self ..)) (t + 1)
      · simp only [trimPathList, hle, ↓reduceIte]
        exact List.pairwise_singleton _ _
      · simp only [trimPathList, hle, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, trimWalk_length]
        omega
      · intro p hp
        simp only [trimPathList, hle, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        exact ⟨⟨u, v, w⟩, List.mem_cons_self .., fun x hx ↦ trimWalk_support_subset w (t + 1) x hx⟩
    · have hlt : w.length < t + 1 := Nat.lt_of_not_ge hle
      have hsum' : t + 1 - w.length ≤ (rest.map (fun p ↦ p.2.2.length)).sum := by
        simp only [List.map_cons, List.sum_cons] at hsum
        omega
      obtain ⟨ih_path, ih_disj, ih_sum, ih_sub⟩ :=
        trimPathList_props rest (t + 1 - w.length)
          (fun p hp ↦ hpath p (List.mem_cons_of_mem _ hp))
          (List.pairwise_cons.mp hdisj).2 hsum'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [trimPathList, hle, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hpath ⟨u, v, w⟩ (List.mem_cons_self ..)
        · exact ih_path p hp'
      · simp only [trimPathList, hle, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun p hp' x hxw hxp ↦ ?_, ih_disj⟩
        obtain ⟨q, hq_mem, hq_sub⟩ := ih_sub p hp'
        exact (List.pairwise_cons.mp hdisj).1 q hq_mem hxw (hq_sub x hxp)
      · simp only [trimPathList, hle, ↓reduceIte, List.map_cons, List.sum_cons, ih_sum]
        omega
      · intro p hp
        simp only [trimPathList, hle, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨⟨u, v, w⟩, List.mem_cons_self .., fun _ hx ↦ hx⟩
        · obtain ⟨q, hq_mem, hq_sub⟩ := ih_sub p hp'
          exact ⟨q, List.mem_cons_of_mem _ hq_mem, hq_sub⟩

private lemma countP_isLeftb_full {V : Type*} [Fintype V] {k : ℕ}
    {l : List (V ⊕ Fin k)} (hnd : l.Nodup) (hfull : ∀ x, x ∈ l) :
    l.countP isLeftb = Fintype.card V := by
  classical
  have hlen : l.countP isLeftb = (l.filter isLeftb).length := List.countP_eq_length_filter
  have hnd_f : (l.filter isLeftb).Nodup := hnd.filter _
  rw [hlen, ← List.toFinset_card_of_nodup hnd_f]
  symm
  refine Finset.card_bij (fun v _ ↦ Sum.inl v)
    (fun v _ ↦ by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨hfull _, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun x hx ↦ ?_)
  rw [List.mem_toFinset, List.mem_filter] at hx
  cases x with
  | inl v => exact ⟨v, Finset.mem_univ _, rfl⟩
  | inr j => simp [isLeftb] at hx

private lemma countP_isRightb_full {V : Type*} {k : ℕ}
    {l : List (V ⊕ Fin k)} (hnd : l.Nodup) (hfull : ∀ x, x ∈ l) :
    l.countP isRightb = k := by
  classical
  calc
    l.countP isRightb = (l.filter isRightb).length := List.countP_eq_length_filter
    _ = (l.filter isRightb).toFinset.card := (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ = (Finset.univ : Finset (Fin k)).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ Sum.inr j)
        (fun j _ ↦ by
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨hfull _, rfl⟩)
        (fun _ _ _ _ h ↦ Sum.inr.inj h)
        (fun x hx ↦ ?_)
      rw [List.mem_toFinset, List.mem_filter] at hx
      cases x with
      | inl v => simp [isRightb] at hx
      | inr j => exact ⟨j, Finset.mem_univ _, rfl⟩
    _ = k := Fintype.card_fin k

private lemma exists_pathForest_of_augGraph_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (c : Fin r) {L k : ℕ}
    (hk_pos : 1 ≤ k) (hLk : L + k = Fintype.card V)
    (hHam : (augGraph (χ.labelGraph c) k).IsHamiltonian) :
    ∃ P : G.Subgraph, IsVertexDisjointPathUnion G P ∧
      P.edgeSet.ncard = L ∧ P.edgeSet ⊆ (χ.labelGraph c).edgeSet := by
  have hcard_ge2 : 1 < Fintype.card (V ⊕ Fin k) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have : Nontrivial (V ⊕ Fin k) := Fintype.one_lt_card_iff_nontrivial.mp hcard_ge2
  let w₀ : V ⊕ Fin k := Sum.inr ⟨0, hk_pos⟩
  obtain ⟨cyc, hcyc⟩ := hHam.exists_isHamiltonianCycle w₀
  let P₀ := cyc.dropLast
  have hP₀ : P₀.IsHamiltonian := hcyc.isHamiltonian_dropLast
  obtain ⟨L_raw, hraw_path, hraw_disj, -, -, hraw_sum, hraw_len⟩ :=
    extract_paths_from_walk P₀ hP₀.isPath
  have hL_inl : P₀.support.countP isLeftb = Fintype.card V :=
    countP_isLeftb_full hP₀.isPath.support_nodup hP₀.mem_support
  have hL_inr : P₀.support.countP isRightb = k :=
    countP_isRightb_full hP₀.isPath.support_nodup hP₀.mem_support
  have hbonus : leftBonus w₀ = 0 := rfl
  rw [hL_inl] at hraw_sum
  rw [hL_inr, hbonus, add_zero] at hraw_len
  have hL_le_sum : L ≤ (L_raw.map (fun p ↦ p.2.2.length)).sum := by omega
  let L_trim := trimPathList L_raw L
  obtain ⟨htrim_path, htrim_disj, htrim_sum, -⟩ :=
    trimPathList_props L_raw L hraw_path hraw_disj hL_le_sum
  let m_paths := L_trim.length
  let hom : χ.labelGraph c →g G := SimpleGraph.Hom.ofLE χ.labelGraph_le
  let u : Fin m_paths → V := fun i ↦ (L_trim[i]).1
  let v : Fin m_paths → V := fun i ↦ (L_trim[i]).2.1
  let P_fam : ∀ i : Fin m_paths, G.Walk (u i) (v i) := fun i ↦ (L_trim[i]).2.2.map hom
  have hP_path : ∀ i : Fin m_paths, (P_fam i).IsPath := fun i ↦ by
    rw [Walk.isPath_def]
    have hsupp : (P_fam i).support = (L_trim[i]).2.2.support := by
      simp [P_fam, hom, Walk.support_map]
    rw [hsupp]
    exact (htrim_path (L_trim[i]) (List.getElem_mem ..)).support_nodup
  have hP_disj : Pairwise fun i j ↦ List.Disjoint (P_fam i).support (P_fam j).support := by
    intro i j hij
    have hs_i : (P_fam i).support = (L_trim[i]).2.2.support := by
      simp [P_fam, hom, Walk.support_map]
    have hs_j : (P_fam j).support = (L_trim[j]).2.2.support := by
      simp [P_fam, hom, Walk.support_map]
    rw [hs_i, hs_j]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp htrim_disj i.val j.val i.isLt j.isLt hlt
    · exact (List.pairwise_iff_getElem.mp htrim_disj j.val i.val j.isLt i.isLt hlt).symm
  let P : G.Subgraph := ⨆ i : Fin m_paths, (P_fam i).toSubgraph
  refine ⟨P, IsVertexDisjointPathUnion.of_paths P_fam hP_path hP_disj, ?_, ?_⟩
  · rw [ncard_edgeSet_iSup_of_pairwise_disjoint_paths P_fam hP_path hP_disj]
    have hsum_len : ∑ i : Fin m_paths, (P_fam i).length =
        (L_trim.map (fun p ↦ p.2.2.length)).sum := by
      have hlen_map : ∀ i : Fin m_paths, (P_fam i).length = (L_trim[i]).2.2.length :=
        fun i ↦ Walk.length_map _ _
      have hsum_idx : ∀ (L₀ : List (Σ u v : V, (χ.labelGraph c).Walk u v)),
          ∑ i : Fin L₀.length, (L₀[i]).2.2.length = (L₀.map (fun p ↦ p.2.2.length)).sum := by
        intro L₀
        induction L₀ with
        | nil => simp
        | cons hd tl ih =>
          rw [List.map_cons, List.sum_cons, ← ih]
          change (∑ i : Fin (tl.length + 1),
              ((hd :: tl)[i.val]'(i.isLt)).2.2.length) =
            hd.2.2.length + ∑ i : Fin tl.length, (tl[i]).2.2.length
          rw [Fin.sum_univ_succ]
          rfl
      simp_rw [hlen_map]
      exact hsum_idx L_trim
    rw [hsum_len, htrim_sum]
  · intro e he
    rw [Subgraph.edgeSet_iSup, Set.mem_iUnion] at he
    rcases he with ⟨i, hei⟩
    induction e using Sym2.ind with
    | h x y =>
      have hxy : s(x, y) ∈ (P_fam i).edges :=
        Walk.adj_toSubgraph_iff_mem_edges.mp hei
      have hxy' : s(x, y) ∈ (L_trim[i]).2.2.edges := by
        simpa [P_fam, hom, Walk.edges_map] using hxy
      exact (L_trim[i]).2.2.adj_of_mem_edges hxy'

end PathForestExtraction

/-! ### 3. Chvátal Contradiction and Quadratic Degree-Counting Inequality -/

section DegreeCountingContradiction

private lemma degree_counting_from_not_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {Gc : SimpleGraph V} [DecidableRel Gc.Adj] {L k : ℕ}
    (hL_pos : 1 ≤ L) (hk_pos : 1 ≤ k) (hLk : L + k = Fintype.card V)
    (hnotHam : ¬ (augGraph Gc k).IsHamiltonian) :
    ∃ j : ℕ, 2 * j + 1 ≤ L ∧
      ∃ A B : Finset V,
        (Finset.univ \ A).card ≤ L - j ∧
        (∀ x ∈ A, Gc.degree x ≤ j) ∧
        B.card ≤ j ∧
        (∀ x ∉ B, Gc.degree x + 1 ≤ L - j) := by
  let n := Fintype.card V
  have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let N := n + k
  have hcard_sum : Fintype.card (V ⊕ Fin k) = N := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hN3 : 3 ≤ N := by omega
  let e₀ : Fin N ≃ V ⊕ Fin k := (Fintype.equivFinOfCardEq hcard_sum).symm
  let v : Fin N ≃ V ⊕ Fin k := (Tuple.sort fun i : Fin N ↦ (augGraph Gc k).degree (e₀ i)).trans e₀
  have hv_mono : Monotone fun i : Fin N ↦ (augGraph Gc k).degree (v i) :=
    Tuple.monotone_sort fun i : Fin N ↦ (augGraph Gc k).degree (e₀ i)
  have hchv_fail : ¬ ∀ q : Fin N, 2 * (q.val + 1) < N →
      (augGraph Gc k).degree (v q) ≤ q.val + 1 →
      N - (q.val + 1) ≤ (augGraph Gc k).degree (v ⟨N - 2 - q.val, sub_two_sub_val_lt hN3 q⟩) :=
    fun hchv ↦ hnotHam (SimpleGraph.isHamiltonian_of_chvatal v hN3 hv_mono hchv)
  push Not at hchv_fail
  obtain ⟨q, hq_half, hq_lo, hq_hi⟩ := hchv_fail
  let p := q.val + 1
  have hp_pos : 1 ≤ p := Nat.succ_pos q.val
  have h2p : 2 * p < N := hq_half
  have hp_lt_Nm1 : p < N - 1 := by omega
  have hNm1_ge : N - p ≤ N - 1 := by omega
  have hdeg_inr_gt : ∀ z : Fin k, p < (augGraph Gc k).degree (.inr z) := fun z ↦ by
    rw [augGraph_degree_inr]; omega
  have hdeg_inr_ge : ∀ z : Fin k, N - p ≤ (augGraph Gc k).degree (.inr z) := fun z ↦ by
    rw [augGraph_degree_inr]; omega
  have hk_le_p : k ≤ p := by
    have hq0 : (augGraph Gc k).degree (v ⟨0, by omega⟩) ≤ p :=
      (hv_mono (Fin.mk_le_mk.mpr (Nat.zero_le q.val))).trans hq_lo
    cases hv0 : v ⟨0, by omega⟩ with
    | inl x =>
      rw [hv0, augGraph_degree_inl] at hq0
      omega
    | inr z =>
      rw [hv0] at hq0
      exact absurd hq0 (not_le_of_gt (hdeg_inr_gt z))
  let j := p - k
  have hj_2 : 2 * j + 1 ≤ L := by omega
  let A : Finset V := Finset.univ.filter fun x : V ↦ Gc.degree x ≤ j
  let B : Finset V := Finset.univ.filter fun x : V ↦ L - j ≤ Gc.degree x
  let v₀ : V := Classical.choice hne_V
  refine ⟨j, hj_2, A, B, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_,
    fun x hx ↦ ?_⟩
  · have hp_le_A : p ≤ A.card := by
      let S_idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < p
      have hS_card : S_idx.card = p := by
        rw [← Finset.card_range p]
        symm
        refine Finset.card_bij (fun (t : ℕ) ht ↦ ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
          (fun t ht ↦ by rw [Finset.mem_range] at ht; simp [S_idx, ht])
          (fun t₁ _ t₂ _ h ↦ congrArg Fin.val h)
          (fun i hi ↦ ?_)
        rw [Finset.mem_filter] at hi
        exact ⟨i.val, Finset.mem_range.mpr hi.2, Fin.ext rfl⟩
      rw [← hS_card]
      refine Finset.card_le_card_of_injOn
        (fun i ↦ match v i with | .inl x => x | .inr _ => v₀)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      · have hi_lt : i.val < p := (Finset.mem_filter.mp hi).2
        have hi_le : i ≤ q := Fin.mk_le_mk.mpr (by omega)
        have hdeg_le : (augGraph Gc k).degree (v i) ≤ p := (hv_mono hi_le).trans hq_lo
        cases hvi : v i with
        | inl x =>
          rw [hvi, augGraph_degree_inl] at hdeg_le
          dsimp only
          rw [hvi]
          dsimp only
          simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A]
            using (by omega : Gc.degree x ≤ j)
        | inr z =>
          rw [hvi] at hdeg_le
          exact absurd hdeg_le (not_le_of_gt (hdeg_inr_gt z))
      · have hi₁_le : i₁ ≤ q := Fin.mk_le_mk.mpr (by
          have := (Finset.mem_filter.mp hi₁).2; omega)
        have hi₂_le : i₂ ≤ q := Fin.mk_le_mk.mpr (by
          have := (Finset.mem_filter.mp hi₂).2; omega)
        have hdeg₁ : (augGraph Gc k).degree (v i₁) ≤ p := (hv_mono hi₁_le).trans hq_lo
        have hdeg₂ : (augGraph Gc k).degree (v i₂) ≤ p := (hv_mono hi₂_le).trans hq_lo
        cases hvi₁ : v i₁ with
        | inr z =>
          rw [hvi₁] at hdeg₁
          exact absurd hdeg₁ (not_le_of_gt (hdeg_inr_gt z))
        | inl x₁ =>
          cases hvi₂ : v i₂ with
          | inr z =>
            rw [hvi₂] at hdeg₂
            exact absurd hdeg₂ (not_le_of_gt (hdeg_inr_gt z))
          | inl x₂ =>
            dsimp only at heq
            rw [hvi₁, hvi₂] at heq
            exact v.injective (hvi₁.trans ((congrArg Sum.inl heq).trans hvi₂.symm))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    change n - A.card ≤ L - j
    omega
  · have hcompl_B : N - p ≤ (Finset.univ \ B).card := by
      let q' : Fin N := ⟨N - 2 - q.val, sub_two_sub_val_lt hN3 q⟩
      let S_idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < N - p
      have hS_card : S_idx.card = N - p := by
        rw [← Finset.card_range (N - p)]
        symm
        refine Finset.card_bij (fun (t : ℕ) ht ↦ ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
          (fun t ht ↦ by rw [Finset.mem_range] at ht; simp [S_idx, ht])
          (fun t₁ _ t₂ _ h ↦ congrArg Fin.val h)
          (fun i hi ↦ ?_)
        rw [Finset.mem_filter] at hi
        exact ⟨i.val, Finset.mem_range.mpr hi.2, Fin.ext rfl⟩
      rw [← hS_card]
      refine Finset.card_le_card_of_injOn
        (fun i ↦ match v i with | .inl x => x | .inr _ => v₀)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      · have hi_lt : i.val < N - p := (Finset.mem_filter.mp hi).2
        have hi_le : i ≤ q' := Fin.mk_le_mk.mpr (by dsimp [q', p] at *; omega)
        have hdeg_lt : (augGraph Gc k).degree (v i) < N - p :=
          lt_of_le_of_lt (hv_mono hi_le) hq_hi
        cases hvi : v i with
        | inl x =>
          rw [hvi, augGraph_degree_inl] at hdeg_lt
          dsimp only
          rw [hvi]
          dsimp only
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_filter, not_le, B]
          omega
        | inr z =>
          rw [hvi] at hdeg_lt
          exact absurd hdeg_lt (not_lt_of_ge (hdeg_inr_ge z))
      · have hi₁_le : i₁ ≤ q' := Fin.mk_le_mk.mpr (by
          have := (Finset.mem_filter.mp hi₁).2; dsimp [q', p] at *; omega)
        have hi₂_le : i₂ ≤ q' := Fin.mk_le_mk.mpr (by
          have := (Finset.mem_filter.mp hi₂).2; dsimp [q', p] at *; omega)
        have hdeg₁ : (augGraph Gc k).degree (v i₁) < N - p :=
          lt_of_le_of_lt (hv_mono hi₁_le) hq_hi
        have hdeg₂ : (augGraph Gc k).degree (v i₂) < N - p :=
          lt_of_le_of_lt (hv_mono hi₂_le) hq_hi
        cases hvi₁ : v i₁ with
        | inr z =>
          rw [hvi₁] at hdeg₁
          exact absurd hdeg₁ (not_lt_of_ge (hdeg_inr_ge z))
        | inl x₁ =>
          cases hvi₂ : v i₂ with
          | inr z =>
            rw [hvi₂] at hdeg₂
            exact absurd hdeg₂ (not_lt_of_ge (hdeg_inr_ge z))
          | inl x₂ =>
            dsimp only at heq
            rw [hvi₁, hvi₂] at heq
            exact v.injective (hvi₁.trans ((congrArg Sum.inl heq).trans hvi₂.symm))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcompl_B
    change N - p ≤ n - B.card at hcompl_B
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, B] at hx
    omega

private lemma quadratic_ineq_cases (r : ℕ) (hr : 2 ≤ r) {m n L S δ₀ : ℝ}
    (hm : 1 ≤ m) (hn_bound : 28 * (r : ℝ) ^ 2 * m ≤ n)
    (hL_lo : n / (r : ℝ) + 2 * m ≤ L) (hL_hi : L < n / (r : ℝ) + 2 * m + 1)
    (hS_hi : 2 * S ≤ (r : ℝ) * (L - 1))
    (hδ₀ : δ₀ = (r : ℝ) * n / (2 * (r : ℝ)) + n / (2 * (r : ℝ)) + m) :
    (r : ℝ) * L ^ 2 - 2 * L * S < (n - S) * (δ₀ - S) := by
  by_cases hr2 : r = 2
  · subst hr2
    have hδ_eq : δ₀ = 3 / 4 * n + m := by
      rw [hδ₀]; push_cast; ring
    rw [hδ_eq]
    have hL_lt : L < n / 2 + 2 * m + 1 := by norm_num at hL_hi; linarith
    have hL_ge : n / 2 + 2 * m ≤ L := by norm_num at hL_lo; linarith
    have hn_112 : 112 * m ≤ n := by norm_num at hn_bound; linarith
    have hn_pos : 112 ≤ n := by linarith
    let L₁ : ℝ := n / 2 + 2 * m + 1
    have hdiff_L :
        (4 * (n * (3 / 4 * n + m) - 2 * L ^ 2) - (n + (3 / 4 * n + m) - 2 * L) ^ 2) -
          (4 * (n * (3 / 4 * n + m) - 2 * L₁ ^ 2) - (n + (3 / 4 * n + m) - 2 * L₁) ^ 2) =
          (L₁ - L) * (12 * (L + L₁) - 4 * (7 / 4 * n + m)) := by
      dsimp [L₁]; ring
    have hmono_factor : 0 < 12 * (L + L₁) - 4 * (7 / 4 * n + m) := by
      dsimp [L₁]; linarith
    have hdiff_nonneg : 0 ≤ (L₁ - L) * (12 * (L + L₁) - 4 * (7 / 4 * n + m)) :=
      mul_nonneg (by dsimp [L₁]; linarith) hmono_factor.le
    have hL₁_pos :
        0 < 4 * (n * (3 / 4 * n + m) - 2 * L₁ ^ 2) - (n + (3 / 4 * n + m) - 2 * L₁) ^ 2 := by
      have hexp :
          16 * (4 * (n * (3 / 4 * n + m) - 2 * L₁ ^ 2) - (n + (3 / 4 * n + m) - 2 * L₁) ^ 2) =
            7 * n ^ 2 - 120 * n * m - 656 * m ^ 2 - 80 * n - 704 * m - 192 := by
        dsimp [L₁]; ring
      have hn_sq : 112 * n * m ≤ n ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hn_112 (by linarith : 0 ≤ n)
        linarith
      have hm_sq : 112 * m ^ 2 ≤ n * m := by
        have hmul := mul_le_mul_of_nonneg_right hn_112 (by linarith : 0 ≤ m)
        linarith
      have hn_nm : n ≤ n * m := by
        simpa using mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ n)
      have hm_nm : 112 * m ≤ n * m := by
        have hmul := mul_le_mul_of_nonneg_right hn_pos (by linarith : 0 ≤ m)
        linarith
      linarith
    have hdisc :
        0 < 4 * (n * (3 / 4 * n + m) - 2 * L ^ 2) - (n + (3 / 4 * n + m) - 2 * L) ^ 2 := by
      linarith [hdiff_L, hdiff_nonneg, hL₁_pos]
    have hsq :
        4 * ((n - S) * (3 / 4 * n + m - S) - (2 * L ^ 2 - 2 * L * S)) =
          (2 * S - (n + (3 / 4 * n + m) - 2 * L)) ^ 2 +
            (4 * (n * (3 / 4 * n + m) - 2 * L ^ 2) - (n + (3 / 4 * n + m) - 2 * L) ^ 2) := by
      ring
    have hnonneg_sq : 0 ≤ (2 * S - (n + (3 / 4 * n + m) - 2 * L)) ^ 2 := sq_nonneg _
    push_cast
    linarith
  · by_cases hr3 : r = 3
    · subst hr3
      have hδ_eq : δ₀ = 2 / 3 * n + m := by
        rw [hδ₀]; push_cast; ring
      rw [hδ_eq]
      have hL_lt : L < n / 3 + 2 * m + 1 := by norm_num at hL_hi; linarith
      have hL_ge : n / 3 + 2 * m ≤ L := by norm_num at hL_lo; linarith
      have hn_252 : 252 * m ≤ n := by norm_num at hn_bound; linarith
      have hn_pos : 252 ≤ n := by linarith
      let L₁ : ℝ := n / 3 + 2 * m + 1
      have hdiff_L :
          (4 * (n * (2 / 3 * n + m) - 3 * L ^ 2) - (n + (2 / 3 * n + m) - 2 * L) ^ 2) -
            (4 * (n * (2 / 3 * n + m) - 3 * L₁ ^ 2) - (n + (2 / 3 * n + m) - 2 * L₁) ^ 2) =
            (L₁ - L) * (16 * (L + L₁) - 4 * (5 / 3 * n + m)) := by
        dsimp [L₁]; ring
      have hmono_factor : 0 < 16 * (L + L₁) - 4 * (5 / 3 * n + m) := by
        dsimp [L₁]; linarith
      have hdiff_nonneg : 0 ≤ (L₁ - L) * (16 * (L + L₁) - 4 * (5 / 3 * n + m)) :=
        mul_nonneg (by dsimp [L₁]; linarith) hmono_factor.le
      have hL₁_pos :
          0 < 4 * (n * (2 / 3 * n + m) - 3 * L₁ ^ 2) -
            (n + (2 / 3 * n + m) - 2 * L₁) ^ 2 := by
        have hexp :
            3 * (4 * (n * (2 / 3 * n + m) - 3 * L₁ ^ 2) -
              (n + (2 / 3 * n + m) - 2 * L₁) ^ 2) =
              n ^ 2 - 18 * n * m - 171 * m ^ 2 - 12 * n - 180 * m - 48 := by
          dsimp [L₁]; ring
        have hn_sq : 252 * n * m ≤ n ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hn_252 (by linarith : 0 ≤ n)
          linarith
        have hm_sq : 252 * m ^ 2 ≤ n * m := by
          have hmul := mul_le_mul_of_nonneg_right hn_252 (by linarith : 0 ≤ m)
          linarith
        have hn_nm : n ≤ n * m := by
          simpa using mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ n)
        have hm_nm : 252 * m ≤ n * m := by
          have hmul := mul_le_mul_of_nonneg_right hn_pos (by linarith : 0 ≤ m)
          linarith
        linarith
      have hdisc :
          0 < 4 * (n * (2 / 3 * n + m) - 3 * L ^ 2) - (n + (2 / 3 * n + m) - 2 * L) ^ 2 := by
        linarith [hdiff_L, hdiff_nonneg, hL₁_pos]
      have hsq :
          4 * ((n - S) * (2 / 3 * n + m - S) - (3 * L ^ 2 - 2 * L * S)) =
            (2 * S - (n + (2 / 3 * n + m) - 2 * L)) ^ 2 +
              (4 * (n * (2 / 3 * n + m) - 3 * L ^ 2) -
                (n + (2 / 3 * n + m) - 2 * L) ^ 2) := by
        ring
      have hnonneg_sq : 0 ≤ (2 * S - (n + (2 / 3 * n + m) - 2 * L)) ^ 2 := sq_nonneg _
      push_cast
      linarith
    · have hr4 : (4 : ℝ) ≤ (r : ℝ) := by
        have : 4 ≤ r := by omega
        exact_mod_cast this
      have hm_pos : 0 < m := by linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hr_sq : 16 ≤ (r : ℝ) ^ 2 := by
        have := mul_le_mul hr4 hr4 (by linarith) (by linarith)
        linarith
      have hn_448 : 448 ≤ n := by
        have h1 : (448 : ℝ) ≤ 28 * (r : ℝ) ^ 2 := by linarith
        have h2 := mul_le_mul h1 hm (by linarith) (by positivity)
        linarith
      have hn_pos : 0 < n := by linarith
      have hδ_simp : δ₀ = n / 2 + n / (2 * (r : ℝ)) + m := by
        rw [hδ₀]
        field_simp
      let T : ℝ := n / 2 + (r : ℝ) * m
      have hS_lt_T : S < T := by
        have hrL : (r : ℝ) * (L - 1) < (r : ℝ) * (n / (r : ℝ) + 2 * m) :=
          mul_lt_mul_of_pos_left (by linarith) hr_pos
        have hr_eq : (r : ℝ) * (n / (r : ℝ) + 2 * m) = n + 2 * (r : ℝ) * m := by
          field_simp
        rw [hr_eq] at hrL
        dsimp [T]
        linarith
      have h2T_le_B : 2 * T ≤ n + δ₀ - 2 * L := by
        have hr_m : (r : ℝ) ≤ (r : ℝ) * m := by
          simpa using mul_le_mul_of_nonneg_left hm hr_pos.le
        have hbound_mul :
            4 * (r : ℝ) ^ 2 * m + 6 * (r : ℝ) * m + 4 * (r : ℝ) ≤
              ((r : ℝ) - 3) * n := by
          have h1 : 28 * (r : ℝ) ^ 2 * m ≤ n * ((r : ℝ) - 3) := by
            simpa using mul_le_mul hn_bound (by linarith : (1 : ℝ) ≤ (r : ℝ) - 3)
              (by linarith) (by linarith)
          have h2 : 10 * (r : ℝ) ≤ 3 * (r : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hr4 hr_pos.le
            linarith
          have h3 : 10 * (r : ℝ) * m ≤ 3 * (r : ℝ) ^ 2 * m :=
            mul_le_mul_of_nonneg_right h2 hm_pos.le
          have h_r2m : 0 ≤ (r : ℝ) ^ 2 * m := by positivity
          linarith
        have hdiv :
            2 * (r : ℝ) * m + 3 * m + 2 ≤ ((r : ℝ) - 3) * (n / (2 * (r : ℝ))) := by
          rw [show ((r : ℝ) - 3) * (n / (2 * (r : ℝ))) =
              ((r : ℝ) - 3) * n / (2 * (r : ℝ)) by ring,
            le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
          have hmul_eq : (2 * (r : ℝ) * m + 3 * m + 2) * (2 * (r : ℝ)) =
              4 * (r : ℝ) ^ 2 * m + 6 * (r : ℝ) * m + 4 * (r : ℝ) := by ring
          linarith
        have hdiv' : 2 * (r : ℝ) * m + 3 * m + 2 ≤ n / 2 - 3 * (n / (2 * (r : ℝ))) := by
          have hexp_div : ((r : ℝ) - 3) * (n / (2 * (r : ℝ))) =
              n / 2 - 3 * (n / (2 * (r : ℝ))) := by
            field_simp
          linarith [hdiv, hexp_div]
        have hnr : n / (r : ℝ) = 2 * (n / (2 * (r : ℝ))) := by
          field_simp
        rw [hnr] at hL_hi
        rw [hδ_simp]
        dsimp [T]
        linarith [hL_hi, hdiv']
      have hQ_ge : (n - T) * (δ₀ - T) - ((r : ℝ) * L ^ 2 - 2 * L * T) ≤
          (n - S) * (δ₀ - S) - ((r : ℝ) * L ^ 2 - 2 * L * S) := by
        have hdiff :
            ((n - S) * (δ₀ - S) - ((r : ℝ) * L ^ 2 - 2 * L * S)) -
              ((n - T) * (δ₀ - T) - ((r : ℝ) * L ^ 2 - 2 * L * T)) =
              (T - S) * (n + δ₀ - 2 * L - S - T) := by
          ring
        have hpos1 : 0 ≤ T - S := by linarith
        have hpos2 : 0 ≤ n + δ₀ - 2 * L - S - T := by linarith
        linarith [mul_nonneg hpos1 hpos2]
      have hn_T : n / 4 ≤ n - T := by
        have h4r : 4 * (r : ℝ) ≤ 28 * (r : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hr4 hr_pos.le
          linarith
        have hrm_le : 4 * (r : ℝ) * m ≤ n := by
          have := mul_le_mul_of_nonneg_right h4r hm_pos.le
          linarith
        dsimp [T]
        linarith
      have hδ_T : (53 : ℝ) ≤ δ₀ - T := by
        have hdiv_ge : 14 * (r : ℝ) * m ≤ n / (2 * (r : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
          linarith [hn_bound]
        have hr13 : 53 ≤ (13 * (r : ℝ) + 1) * m := by
          have := mul_le_mul (by linarith : (53 : ℝ) ≤ 13 * (r : ℝ) + 1) hm
            (by linarith) (by positivity)
          linarith
        rw [hδ_simp]
        dsimp [T]
        linarith
      have hprod_ge : 13 * n < (n - T) * (δ₀ - T) := by
        have h1 : (n / 4) * 53 ≤ (n - T) * (δ₀ - T) :=
          mul_le_mul hn_T hδ_T (by linarith) (by linarith)
        linarith
      have hrL_lt_2n : (r : ℝ) * L < 2 * n := by
        have hmul : (r : ℝ) * L < (r : ℝ) * (n / (r : ℝ) + 2 * m + 1) :=
          mul_lt_mul_of_pos_left hL_hi hr_pos
        have hr_eq : (r : ℝ) * (n / (r : ℝ) + 2 * m + 1) = n + 2 * (r : ℝ) * m + (r : ℝ) := by
          field_simp
        have hr_m : (r : ℝ) ≤ (r : ℝ) * m := by
          simpa using mul_le_mul_of_nonneg_left hm hr_pos.le
        have h4r : 4 * (r : ℝ) ≤ 28 * (r : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hr4 hr_pos.le
          linarith
        have h3rm : 3 * (r : ℝ) * m ≤ n := by
          have := mul_le_mul_of_nonneg_right h4r hm_pos.le
          linarith
        linarith
      have hL_nonneg : 0 ≤ L := by
        have : 0 ≤ n / (r : ℝ) + 2 * m := by positivity
        linarith
      have hright_lt : (r : ℝ) * L ^ 2 - 2 * L * T < 2 * n := by
        have hfac : (r : ℝ) * L ^ 2 - 2 * L * T = L * ((r : ℝ) * L - 2 * T) := by ring
        have hdiff_lt : (r : ℝ) * L - 2 * T < (r : ℝ) := by
          have hmul : (r : ℝ) * L < (r : ℝ) * (n / (r : ℝ) + 2 * m + 1) :=
            mul_lt_mul_of_pos_left hL_hi hr_pos
          have hr_eq : (r : ℝ) * (n / (r : ℝ) + 2 * m + 1) = n + 2 * (r : ℝ) * m + (r : ℝ) := by
            field_simp
          dsimp [T]
          linarith
        by_cases hsign : (r : ℝ) * L - 2 * T ≤ 0
        · have hle0 : L * ((r : ℝ) * L - 2 * T) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hL_nonneg hsign
          linarith
        · push Not at hsign
          have hmul1 : L * ((r : ℝ) * L - 2 * T) ≤ L * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hdiff_lt.le hL_nonneg
          linarith [mul_comm L (r : ℝ)]
      linarith

end DegreeCountingContradiction

/-! ### 4. Main Color-Bias Minimum-Degree Threshold Theorems (`thm:2021SIDMA`) -/

section ColorBiasThreshold

/-- **Color-biased Hamilton cycle minimum-degree threshold** (Freschi–Hyde–Lada–Treglown;
Gishboliner–Krivelevich–Michaeli): for `r ≥ 2` and integer `0 ≤ m ≤ |V| / (28 r²)`, every finite
simple graph `G` on `3 ≤ |V|` vertices with `δ(G) ≥ (r + 1) |V| / (2 r) + m` and every
`r`-edge-coloring `χ` of `G` contains a Hamilton cycle `H` with `d_χ(H) ≥ 2 m`. -/
theorem exists_isHamiltonCycle_colorBias_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {r m : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hm : (m : ℝ) ≤ (Fintype.card V : ℝ) / (28 * (r : ℝ) ^ 2))
    (hdeg : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) + (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 2 * (m : ℝ) ≤ colorBias χ H := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hdeg0 : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) ≤ (G.minDegree : ℝ) := by
      simpa using hdeg
    simpa using exists_isHamiltonCycle_colorBias_ge_zero G hn hr hdeg0 χ
  let n := Fintype.card V
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hr_ne_R : (r : ℝ) ≠ 0 := hr_pos_R.ne'
  have hm_nat_bound : 28 * r ^ 2 * m ≤ n := by
    have hR : ((28 * r ^ 2 * m : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hm' := (le_div_iff₀ (by positivity : (0 : ℝ) < 28 * (r : ℝ) ^ 2)).mp hm
      push_cast
      nlinarith
    exact Nat.cast_le.mp hR
  have hn_112m : 112 * m ≤ n := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have hn_112 : 112 ≤ n := by nlinarith
  let L_real : ℝ := (n : ℝ) / (r : ℝ) + 2 * (m : ℝ)
  let L : ℕ := Nat.ceil L_real
  have hL_real_nonneg : 0 ≤ L_real := by dsimp [L_real]; positivity
  have hL_ge_real : L_real ≤ (L : ℝ) := Nat.le_ceil L_real
  have hL_lt_real : (L : ℝ) < L_real + 1 := Nat.ceil_lt_add_one hL_real_nonneg
  have hL_pos : 1 ≤ L := by
    have h1 : ((1 : ℕ) : ℝ) < (L : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have : (0 : ℝ) ≤ (n : ℝ) / (r : ℝ) := by positivity
      dsimp [L_real] at hL_ge_real
      push_cast
      linarith
    have : 1 < L := Nat.cast_lt.mp h1
    omega
  have hL_le_n_sub_2 : L + 2 ≤ n := by
    have hr2_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnr_le : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hr2_R
    have h56 : 56 * ((L : ℝ) + 2) < 56 * (n : ℝ) := by
      have hm_R : (112 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_112m
      have hn_R : (112 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_112
      dsimp [L_real] at hL_lt_real
      linarith
    have hlt_nat : 56 * (L + 2) < 56 * n := by exact_mod_cast h56
    omega
  let k := n - L
  have hk_pos : 1 ≤ k := by omega
  have hLk : L + k = n := Nat.add_sub_cancel' (by omega)
  have hdeg_nat : n + L ≤ 2 * G.minDegree := by
    have h2deg : (n : ℝ) + L_real ≤ 2 * (G.minDegree : ℝ) := by
      have hsplit : (n : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) =
          (n : ℝ) / 2 + (n : ℝ) / (2 * (r : ℝ)) := by
        field_simp
      have h2split : 2 * ((n : ℝ) / 2 + (n : ℝ) / (2 * (r : ℝ)) + (m : ℝ)) =
          (n : ℝ) + L_real := by
        dsimp [L_real]
        field_simp
        ring
      linarith [hdeg, hsplit, h2split]
    have hn_le_2deg : n ≤ 2 * G.minDegree := by
      have : (n : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith
      exact_mod_cast this
    have hL_le_sub : L ≤ 2 * G.minDegree - n := Nat.ceil_le.mpr (by
      have hsub : ((2 * G.minDegree - n : ℕ) : ℝ) = 2 * (G.minDegree : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub hn_le_2deg]
        push_cast
        rfl
      linarith)
    omega
  by_cases hex_ham : ∃ c : Fin r, (augGraph (χ.labelGraph c) k).IsHamiltonian
  · obtain ⟨c, hc_ham⟩ := hex_ham
    obtain ⟨P, hP_union, hP_card, hP_sub⟩ :=
      exists_pathForest_of_augGraph_isHamiltonian χ c hk_pos hLk hc_ham
    obtain ⟨a, p, hp_ham, hP_le_p⟩ :=
      include_path_forest_nat G hL_pos hdeg_nat hP_union hP_card.le
    refine ⟨p.toSubgraph, IsHamiltonCycle.of_isHamiltonianCycle hp_ham, ?_⟩
    have hsub_inter : P.edgeSet ⊆ p.toSubgraph.edgeSet ∩ (χ.labelGraph c).edgeSet :=
      fun e he ↦ ⟨Subgraph.edgeSet_mono hP_le_p he, hP_sub he⟩
    have hL_le_cnt : L ≤ colorEdgeCount χ p.toSubgraph c := by
      rw [colorEdgeCount_def, ← hP_card]
      exact Set.ncard_le_ncard hsub_inter (Set.toFinite _)
    have hL_le_cnt_R : (L : ℝ) ≤ (colorEdgeCount χ p.toSubgraph c : ℝ) := by
      exact_mod_cast hL_le_cnt
    have hbias_ge : 2 * (m : ℝ) ≤ (colorEdgeCount χ p.toSubgraph c : ℝ) - (n : ℝ) / (r : ℝ) := by
      dsimp [L_real] at hL_ge_real
      linarith
    exact hbias_ge.trans ((le_abs_self _).trans (abs_sub_le_colorBias χ p.toSubgraph c))
  · exfalso
    push Not at hex_ham
    have hstep : ∀ c : Fin r, ∃ j : ℕ, 2 * j + 1 ≤ L ∧ ∃ A B : Finset V,
        (Finset.univ \ A).card ≤ L - j ∧ (∀ x ∈ A, (χ.labelGraph c).degree x ≤ j) ∧
        B.card ≤ j ∧ (∀ x ∉ B, (χ.labelGraph c).degree x + 1 ≤ L - j) := fun c ↦
      degree_counting_from_not_isHamiltonian hL_pos hk_pos hLk (hex_ham c)
    choose j hj_2 A B hA_compl hA_deg hB_card hB_not using hstep
    let U : Finset V := Finset.univ \ (Finset.univ.biUnion B)
    let S : ℕ := ∑ c : Fin r, j c
    have hU_ge : n ≤ U.card + S := by
      have hbi_le : (Finset.univ.biUnion B).card ≤ S :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ hB_card c)
      have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V)
        (Finset.univ.biUnion B)
      rw [Finset.univ_inter, Finset.card_univ] at hsdiff
      change U.card + (Finset.univ.biUnion B).card = n at hsdiff
      omega
    have hS_le_R : 2 * (S : ℝ) ≤ (r : ℝ) * ((L : ℝ) - 1) := by
      have hsum_nat : 2 * S ≤ r * (L - 1) := by
        calc 2 * S = ∑ c : Fin r, (2 * j c) := by simp [S, Finset.mul_sum]
          _ ≤ ∑ _c : Fin r, (L - 1) := Finset.sum_le_sum fun c _ ↦ by
            have := hj_2 c; omega
          _ = r * (L - 1) := by simp [Fintype.card_fin]
      have hR : ((2 * S : ℕ) : ℝ) ≤ ((r * (L - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      push_cast at hR
      rw [Nat.cast_sub hL_pos] at hR
      push_cast at hR
      linarith
    have hS_lt_n : S < n := by
      have hmul_R : 2 * (S : ℝ) < (n : ℝ) + 2 * (r : ℝ) * (m : ℝ) := by
        have hrL : (r : ℝ) * ((L : ℝ) - 1) < (r : ℝ) * ((n : ℝ) / (r : ℝ) + 2 * (m : ℝ)) :=
          mul_lt_mul_of_pos_left (by dsimp [L_real] at hL_lt_real; linarith) hr_pos_R
        have : (r : ℝ) * ((n : ℝ) / (r : ℝ) + 2 * (m : ℝ)) =
            (n : ℝ) + 2 * (r : ℝ) * (m : ℝ) := by
          field_simp
        linarith
      have h2rm_le_n : 2 * (r : ℝ) * (m : ℝ) < (n : ℝ) := by
        have hn_R : 28 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_nat_bound
        have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith only [hn_R, hr_R, hm_R]
      have hS_R : (S : ℝ) < (n : ℝ) := by linarith
      exact Nat.cast_lt.mp hS_R
    have hsum_c_le : ∀ c : Fin r,
        ((∑ x ∈ U, (χ.labelGraph c).degree x : ℕ) : ℝ) ≤
          (U.card : ℝ) * (j c : ℝ) + (L : ℝ) * ((L : ℝ) - 2 * (j c : ℝ)) := fun c ↦ by
      have hpt : ∀ x ∈ U, (χ.labelGraph c).degree x ≤
          j c + (if x ∉ A c then L - 2 * j c else 0) := fun x hxU ↦ by
        have hxB : x ∉ B c := fun hxBc ↦
          (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxBc⟩)
        by_cases hxA : x ∈ A c
        · simp only [hxA, not_true_eq_false, ↓reduceIte, add_zero]
          exact hA_deg c x hxA
        · simp only [hxA, not_false_eq_true, ↓reduceIte]
          have h1 := hB_not c x hxB
          have := hj_2 c
          omega
      have hsum_nat : ∑ x ∈ U, (χ.labelGraph c).degree x ≤
          U.card * j c + (U \ A c).card * (L - 2 * j c) := by
        have hfilt : U.filter (fun x ↦ x ∉ A c) = U \ A c := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
        calc ∑ x ∈ U, (χ.labelGraph c).degree x
            ≤ ∑ x ∈ U, (j c + if x ∉ A c then L - 2 * j c else 0) :=
              Finset.sum_le_sum hpt
          _ = U.card * j c + ∑ x ∈ U, (if x ∉ A c then L - 2 * j c else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ = U.card * j c + (U \ A c).card * (L - 2 * j c) := by
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul]
      have hUA_le : (U \ A c).card ≤ L := by
        have hsub : U \ A c ⊆ Finset.univ \ A c :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
        exact (Finset.card_le_card hsub).trans ((hA_compl c).trans (Nat.sub_le L (j c)))
      have hsum_nat' : ∑ x ∈ U, (χ.labelGraph c).degree x ≤ U.card * j c + L * (L - 2 * j c) :=
        hsum_nat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hUA_le) _)
      have hj2_le : 2 * j c ≤ L := by have := hj_2 c; omega
      have hR : ((∑ x ∈ U, (χ.labelGraph c).degree x : ℕ) : ℝ) ≤
          ((U.card * j c + L * (L - 2 * j c) : ℕ) : ℝ) := by exact_mod_cast hsum_nat'
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj2_le, Nat.cast_mul,
        Nat.cast_ofNat] at hR
      exact hR
    have hdeg_sum_U : (U.card : ℝ) * (G.minDegree : ℝ) ≤
        (U.card : ℝ) * (S : ℝ) + (r : ℝ) * (L : ℝ) ^ 2 - 2 * (L : ℝ) * (S : ℝ) := by
      have hswap : ∑ x ∈ U, G.degree x = ∑ c : Fin r, ∑ x ∈ U, (χ.labelGraph c).degree x := by
        have hpt : ∀ x : V, G.degree x = ∑ c : Fin r, (χ.labelGraph c).degree x := fun x ↦ by
          rw [← G.ncard_neighborSet, ← sum_ncard_neighborSet_labelGraph χ x]
          exact Finset.sum_congr rfl fun c _ ↦
            SimpleGraph.ncard_neighborSet (χ.labelGraph c) x
        calc ∑ x ∈ U, G.degree x
            = ∑ x ∈ U, ∑ c : Fin r, (χ.labelGraph c).degree x :=
              Finset.sum_congr rfl fun x _ ↦ hpt x
          _ = ∑ c : Fin r, ∑ x ∈ U, (χ.labelGraph c).degree x := Finset.sum_comm
      have hmin_le : U.card * G.minDegree ≤ ∑ x ∈ U, G.degree x := by
        calc U.card * G.minDegree = ∑ _x ∈ U, G.minDegree := by simp [smul_eq_mul]
          _ ≤ ∑ x ∈ U, G.degree x := Finset.sum_le_sum fun x _ ↦ G.minDegree_le_degree x
      have hmin_R : (U.card : ℝ) * (G.minDegree : ℝ) ≤
          ∑ c : Fin r, ((∑ x ∈ U, (χ.labelGraph c).degree x : ℕ) : ℝ) := by
        have hnat : U.card * G.minDegree ≤ ∑ c : Fin r, ∑ x ∈ U, (χ.labelGraph c).degree x := by
          omega
        have hR : ((U.card * G.minDegree : ℕ) : ℝ) ≤
            ((∑ c : Fin r, ∑ x ∈ U, (χ.labelGraph c).degree x : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum] at hR
        exact hR
      have hsum_R : ∑ c : Fin r, ((∑ x ∈ U, (χ.labelGraph c).degree x : ℕ) : ℝ) ≤
          ∑ c : Fin r, ((U.card : ℝ) * (j c : ℝ) + (L : ℝ) * ((L : ℝ) - 2 * (j c : ℝ))) :=
        Finset.sum_le_sum fun c _ ↦ hsum_c_le c
      have heval : ∑ c : Fin r, ((U.card : ℝ) * (j c : ℝ) + (L : ℝ) * ((L : ℝ) - 2 * (j c : ℝ))) =
          (U.card : ℝ) * (S : ℝ) + (r : ℝ) * (L : ℝ) ^ 2 - 2 * (L : ℝ) * (S : ℝ) := by
        have hS_cast : (S : ℝ) = ∑ c : Fin r, (j c : ℝ) := by simp [S]
        have hfirst : ∑ c : Fin r, (U.card : ℝ) * (j c : ℝ) = (U.card : ℝ) * (S : ℝ) := by
          rw [← Finset.mul_sum, ← hS_cast]
        have hsecond : ∑ c : Fin r, (L : ℝ) * ((L : ℝ) - 2 * (j c : ℝ)) =
            (r : ℝ) * (L : ℝ) ^ 2 - 2 * (L : ℝ) * (S : ℝ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum, ← hS_cast]
          ring
        rw [Finset.sum_add_distrib, hfirst, hsecond]
        ring
      linarith [hmin_R, hsum_R, heval]
    let δ₀ : ℝ := (r : ℝ) * (n : ℝ) / (2 * (r : ℝ)) + (n : ℝ) / (2 * (r : ℝ)) + (m : ℝ)
    have hδ₀_le : δ₀ ≤ (G.minDegree : ℝ) := by
      have hsplit : (n : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) + (m : ℝ) = δ₀ := by
        dsimp [δ₀]
        field_simp
      linarith [hdeg, hsplit]
    have hU_ge_R : (n : ℝ) - (S : ℝ) ≤ (U.card : ℝ) := by
      have : ((n - S : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : n - S ≤ U.card)
      rwa [Nat.cast_sub hS_lt_n.le] at this
    have hS_lt_δ₀ : (S : ℝ) < δ₀ := by
      have hn_R : 28 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_nat_bound
      have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h2S_lt : 2 * (S : ℝ) < (n : ℝ) + 2 * (r : ℝ) * (m : ℝ) := by
        have hrL : (r : ℝ) * ((L : ℝ) - 1) < (r : ℝ) * ((n : ℝ) / (r : ℝ) + 2 * (m : ℝ)) :=
          mul_lt_mul_of_pos_left (by dsimp [L_real] at hL_lt_real; linarith) hr_pos_R
        have : (r : ℝ) * ((n : ℝ) / (r : ℝ) + 2 * (m : ℝ)) =
            (n : ℝ) + 2 * (r : ℝ) * (m : ℝ) := by field_simp
        linarith
      have hdiff : ((n : ℝ) / (2 * (r : ℝ))) - ((r : ℝ) - 1) * (m : ℝ) > 0 := by
        have hmul : 0 < (n : ℝ) - 2 * (r : ℝ) * ((r : ℝ) - 1) * (m : ℝ) := by
          nlinarith only [hn_R, hr_R, hm_R]
        have : ((n : ℝ) / (2 * (r : ℝ))) - ((r : ℝ) - 1) * (m : ℝ) =
            ((n : ℝ) - 2 * (r : ℝ) * ((r : ℝ) - 1) * (m : ℝ)) / (2 * (r : ℝ)) := by
          field_simp
        rw [this]
        exact div_pos hmul (by positivity)
      have hδ₀_simp : δ₀ = (n : ℝ) / 2 + (n : ℝ) / (2 * (r : ℝ)) + (m : ℝ) := by
        dsimp [δ₀]; field_simp
      linarith [h2S_lt, hdiff, hδ₀_simp]
    have hLHS_le : ((n : ℝ) - (S : ℝ)) * (δ₀ - (S : ℝ)) ≤
        (U.card : ℝ) * ((G.minDegree : ℝ) - (S : ℝ)) :=
      mul_le_mul hU_ge_R (by linarith [hδ₀_le]) (by linarith [hS_lt_δ₀]) (by positivity)
    have hquad := quadratic_ineq_cases r hr (by exact_mod_cast hm_pos)
      (by exact_mod_cast hm_nat_bound) hL_ge_real hL_lt_real hS_le_R rfl
    linarith [hdeg_sum_U, hLHS_le, hquad]

/-- Natural-number division form of `exists_isHamiltonCycle_colorBias_ge`: for `r ≥ 2` and
`0 ≤ m ≤ |V| / (28 r²)`, if `(r + 1) |V| / (2 r) + m ≤ δ(G)` and `3 ≤ |V|`, then every
`r`-coloring admits a Hamilton cycle with color-bias at least `2 m`. -/
theorem exists_isHamiltonCycle_colorBias_ge_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : m ≤ Fintype.card V / (28 * r ^ 2))
    (hdeg : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) + (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 2 * (m : ℝ) ≤ colorBias χ H := by
  have hm_real : (m : ℝ) ≤ (Fintype.card V : ℝ) / (28 * (r : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : m * (28 * r ^ 2) ≤ Fintype.card V :=
      (Nat.le_div_iff_mul_le (by positivity)).mp hm
    have hR : ((m * (28 * r ^ 2) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    exact hR
  exact exists_isHamiltonCycle_colorBias_ge G hn hr hm_real hdeg χ

/-- Nonempty-vertex-type form of `exists_isHamiltonCycle_colorBias_ge`, automatically deriving
`3 ≤ Fintype.card V` from `[Nonempty V]` and `δ(G) ≥ (r + 1) |V| / (2 r) + m`. -/
theorem exists_isHamiltonCycle_colorBias_ge_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r m : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hm : (m : ℝ) ≤ (Fintype.card V : ℝ) / (28 * (r : ℝ) ^ 2))
    (hdeg : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) + (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 2 * (m : ℝ) ≤ colorBias χ H := by
  have hn3 : 3 ≤ Fintype.card V := by
    by_contra! hlt
    have hmin_lt : G.minDegree < Fintype.card V := G.minDegree_lt_card
    have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hmin_R : (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h1 : G.minDegree + 1 ≤ Fintype.card V := hmin_lt
      have hR : ((G.minDegree + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
      push_cast at hR
      linarith
    have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    have hmul : (Fintype.card V : ℝ) * ((r : ℝ) + 1) ≤
        ((Fintype.card V : ℝ) - 1) * (2 * (r : ℝ)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hle : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) ≤
          (Fintype.card V : ℝ) - 1 := by linarith
      exact (div_le_iff₀ hr_pos).mp hle
    have hn_le2 : (Fintype.card V : ℝ) ≤ 2 := by
      have : Fintype.card V ≤ 2 := by omega
      exact_mod_cast this
    have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hn_R : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  exact exists_isHamiltonCycle_colorBias_ge G hn3 hr hm hdeg χ

/-- Exact-equality specialization of `exists_isHamiltonCycle_colorBias_ge`. -/
theorem exists_isHamiltonCycle_colorBias_ge_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {r m : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hm : (m : ℝ) ≤ (Fintype.card V : ℝ) / (28 * (r : ℝ) ^ 2))
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) + (m : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 2 * (m : ℝ) ≤ colorBias χ H :=
  exists_isHamiltonCycle_colorBias_ge G hn hr hm hdeg.symm.le χ

end ColorBiasThreshold

end Papers.arxiv_2507_17739
