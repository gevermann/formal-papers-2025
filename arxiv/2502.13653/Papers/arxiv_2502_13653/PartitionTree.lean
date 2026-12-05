module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_13653.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Section 3 (Part 1): Spanning Trees, Spanning Paths, and Partition Trees

This module formalizes the structural results of Section 3 (`\label{sec3}`, `main.tex:212-249`)
and Appendix B (`main.tex:680-699`) of *A Query-Driven Approach to Space-Efficient Range Searching*
(`arXiv:2502.13653`):

- **Lemma 3.1**:
  1. `visitingStabbing_item1`: every spanning tree `T` admits a spanning path `π` with
     `σ(π, q) ≤ 2 · σ(T, q)` for every range `q`.
  2. `visitingStabbing_item2`, `visitingStabbing_item2_of_stabs`: every spanning path `π` yields a
     balanced binary partition tree `T` with `ζ(T, q) ≤ 2 ⌈log₂ n⌉ · σ(π, q) + 1` (and
     `≤ (2 ⌈log₂ n⌉ + 1) · σ(π, q)` when `q` stabs `P`), plus
     `visitingStabbing_item2_literal_counterexample` for `q = ∅`.
  3. `visitingStabbing_item3`: every valid partition tree `T` yields a spanning path `π = T.leaves`
     with `σ(π, q) + 1 ≤ ζ(T, q)` (hence `σ(π, q) ≤ ζ(T, q)`).
- **Corollary 3.2**: `ubStabbing_minSpanningTree` and
  `exists_minExpectedStabbing_tree`.
- **Corollary 3.3**: `ubVisiting_of_spanningTree`,
  `ubVisiting_of_spanningTree_of_ae_stabs`, and `ubVisiting_literal_counterexample`.

## Main results

- `Papers.arxiv_2502_13653.visitingStabbing_item1`
- `Papers.arxiv_2502_13653.visitingStabbing_item2`
- `Papers.arxiv_2502_13653.visitingStabbing_item3`
- `Papers.arxiv_2502_13653.ubStabbing_minSpanningTree`
- `Papers.arxiv_2502_13653.ubVisiting_of_spanningTree`
-/

public section

open MeasureTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_13653

/-! ### Path Stabbing Helpers and Cyclic Tour Invariant -/

/-- `0/1` indicator for whether query `q` stabs the edge `s(a, b)`. -/
private noncomputable def stabInd {V : Type*} (q : Set V) (a b : V) : ℕ := by
  classical
  exact if edgeStabbed q s(a, b) then 1 else 0

private lemma stabInd_self {V : Type*} (q : Set V) (a : V) : stabInd q a a = 0 := by
  classical
  simp [stabInd]

private lemma stabInd_symm {V : Type*} (q : Set V) (a b : V) :
    stabInd q a b = stabInd q b a := by
  classical
  simp [stabInd, Sym2.eq_swap]

private lemma stabInd_le_one {V : Type*} (q : Set V) (a b : V) : stabInd q a b ≤ 1 := by
  classical
  unfold stabInd
  split_ifs <;> omega

private lemma stabInd_triangle {V : Type*} (q : Set V) (a b c : V) :
    stabInd q a c ≤ stabInd q a b + stabInd q b c := by
  classical
  unfold stabInd
  by_cases ha : a ∈ q <;> by_cases hb : b ∈ q <;> by_cases hc : c ∈ q <;>
    simp [edgeStabbed_mk, ha, hb, hc]

private lemma pathStabbingNumber_cons_cons_eq {V : Type*} (a b : V) (rest : List V) (q : Set V) :
    pathStabbingNumber (a :: b :: rest) q =
      stabInd q a b + pathStabbingNumber (b :: rest) q := by
  classical
  unfold stabInd
  by_cases h : edgeStabbed q s(a, b)
  · simp [h, pathStabbingNumber_cons_cons_of_stabbed h]
  · simp [h, pathStabbingNumber_cons_cons_of_not_stabbed h]

private lemma pathStabbingNumber_append {V : Type*} (l₁ l₂ : List V)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (q : Set V) :
    pathStabbingNumber (l₁ ++ l₂) q =
      pathStabbingNumber l₁ q + stabInd q (l₁.getLast h₁) (l₂.head h₂) +
        pathStabbingNumber l₂ q := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b rest =>
        simp [pathStabbingNumber_cons_cons_eq]
    | cons b rest =>
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      rw [List.cons_append, List.cons_append, pathStabbingNumber_cons_cons_eq,
        ← List.cons_append, ih hne, pathStabbingNumber_cons_cons_eq]
      have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) =
          (b :: rest).getLast hne := List.getLast_cons hne
      rw [hlast]
      omega

private lemma pathStabbingNumber_map {V W : Type*} (f : V → W) (π : List V) (q : Set W) :
    pathStabbingNumber (π.map f) q = pathStabbingNumber π (f ⁻¹' q) := by
  induction π with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [List.map_cons, pathStabbingNumber_cons_cons_eq]
      have hind : stabInd q (f a) (f b) = stabInd (f ⁻¹' q) a b := by
        classical
        simp only [stabInd, edgeStabbed_mk, Set.mem_preimage]
      rw [hind, ← List.map_cons, ih]

/-- Cyclic tour stabbing count: path stabbing number plus the closing edge from last to first. -/
private noncomputable def tourStabbing {V : Type*} (π : List V) (q : Set V) : ℕ :=
  match π with
  | [] => 0
  | a :: rest => pathStabbingNumber (a :: rest) q + stabInd q ((a :: rest).getLast (by simp)) a

private lemma pathStabbingNumber_le_tourStabbing {V : Type*} (π : List V) (q : Set V) :
    pathStabbingNumber π q ≤ tourStabbing π q := by
  cases π with
  | nil => simp [tourStabbing]
  | cons a rest => simp [tourStabbing]

private lemma tourStabbing_singleton {V : Type*} (a : V) (q : Set V) :
    tourStabbing [a] q = 0 := by
  simp [tourStabbing, stabInd_self]

private lemma tourStabbing_map {V W : Type*} (f : V → W) (π : List V) (q : Set W) :
    tourStabbing (π.map f) q = tourStabbing π (f ⁻¹' q) := by
  cases π with
  | nil => simp [tourStabbing]
  | cons a rest =>
    rw [List.map_cons]
    unfold tourStabbing
    dsimp only
    have h1 : pathStabbingNumber (f a :: List.map f rest) q =
        pathStabbingNumber (a :: rest) (f ⁻¹' q) := by
      rw [← List.map_cons, pathStabbingNumber_map]
    have h2 : (f a :: List.map f rest).getLast (by simp) =
        f ((a :: rest).getLast (by simp)) := by
      simpa only [List.map_cons] using List.getLast_map (f := f) (l := a :: rest) (by simp)
    rw [h1, h2]
    have hind : stabInd q (f ((a :: rest).getLast (by simp))) (f a) =
        stabInd (f ⁻¹' q) ((a :: rest).getLast (by simp)) a := by
      classical
      simp only [stabInd, edgeStabbed_mk, Set.mem_preimage]
    rw [hind]

private lemma tourStabbing_splice_le {V : Type*} (r u : V) (t₁ t₂ : List V) (q : Set V) :
    tourStabbing (r :: ((u :: t₂) ++ t₁)) q ≤
      tourStabbing (r :: t₁) q + tourStabbing (u :: t₂) q + 2 * stabInd q r u := by
  set ℓ₂ : V := (u :: t₂).getLast (List.cons_ne_nil u t₂) with hℓ₂_def
  cases t₁ with
  | nil =>
    rw [List.append_nil, tourStabbing_singleton, zero_add]
    simp only [tourStabbing, pathStabbingNumber_cons_cons_eq]
    have hlast : (r :: u :: t₂).getLast (by simp) = ℓ₂ := List.getLast_cons (List.cons_ne_nil u t₂)
    rw [hlast, ← hℓ₂_def]
    have htri := stabInd_triangle q ℓ₂ u r
    rw [stabInd_symm q u r] at htri
    omega
  | cons a rest₁ =>
    set ℓ₁ : V := (a :: rest₁).getLast (List.cons_ne_nil a rest₁) with hℓ₁_def
    have hlast_full : (r :: ((u :: t₂) ++ a :: rest₁)).getLast (by simp) = ℓ₁ := by
      rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil a rest₁)]
    have hlast_one : (r :: a :: rest₁).getLast (by simp) = ℓ₁ :=
      List.getLast_cons (List.cons_ne_nil a rest₁)
    have hpath_full : pathStabbingNumber (r :: ((u :: t₂) ++ a :: rest₁)) q =
        stabInd q r u + pathStabbingNumber (u :: t₂) q + stabInd q ℓ₂ a +
          pathStabbingNumber (a :: rest₁) q := by
      rw [List.cons_append, pathStabbingNumber_cons_cons_eq, ← List.cons_append,
        pathStabbingNumber_append (u :: t₂) (a :: rest₁) (by simp) (by simp)]
      simp only [List.head_cons, ← hℓ₂_def]
      omega
    have htri1 := stabInd_triangle q ℓ₂ u a
    have htri2 := stabInd_triangle q u r a
    rw [stabInd_symm q u r] at htri2
    simp only [tourStabbing, hlast_full, hlast_one, hpath_full, pathStabbingNumber_cons_cons_eq,
      ← hℓ₂_def]
    omega

/-! ### Lemma 3.1(1): Spanning Tree to Spanning Path (`main.tex:223-224, 684-686`) -/

private lemma induced_edgeSide_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) :
    (T.induce (T.edgeSide r u : Set V)).IsTree := by
  have : Nonempty (T.edgeSide r u : Set V) := ⟨⟨r, T.self_mem_edgeSide r u⟩⟩
  constructor
  · refine ⟨fun x y => ?_⟩
    obtain ⟨w⟩ := T.reachable_deleteEdges_of_mem_edgeSide x.2 y.2
    have hmem : ∀ z ∈ w.support, z ∈ T.edgeSide r u := by
      have aux : ∀ {a b : V} (p : (T.deleteEdges {s(r, u)}).Walk a b),
          a ∈ T.edgeSide r u → ∀ z ∈ p.support, z ∈ T.edgeSide r u := by
        intro a b p
        induction p with
        | nil =>
          intro ha z hz
          rw [Walk.support_nil, List.mem_singleton] at hz
          rwa [hz]
        | @cons a b c hab rest ih =>
          intro ha z hz
          have habT : T.Adj a b := hab.1
          have habNe : s(a, b) ≠ s(r, u) := fun heq => hab.2 ⟨Set.mem_singleton_iff.2 heq, habT.ne⟩
          have hb : b ∈ T.edgeSide r u := (habT.mem_edgeSide_iff habNe).1 ha
          rcases List.mem_cons.1 hz with rfl | hrest
          · exact ha
          · exact ih hb z hrest
      exact aux w x.2
    have liftWalk : ∀ {a b : V} (p : (T.deleteEdges {s(r, u)}).Walk a b)
        (ha : a ∈ T.edgeSide r u) (hb : b ∈ T.edgeSide r u)
        (hp : ∀ z ∈ p.support, z ∈ T.edgeSide r u),
        (T.induce (T.edgeSide r u : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        intro ha hc hp
        have hb : b ∈ T.edgeSide r u := hp b (List.mem_cons_of_mem a (Walk.start_mem_support rest))
        have hstep : (T.induce (T.edgeSide r u : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab.1
        exact hstep.reachable.trans (ih hb hc fun z hz => hp z (List.mem_cons_of_mem a hz))
    exact liftWalk w x.2 y.2 hmem
  · intro x c hc
    exact hT.isAcyclic
      (c.map (SimpleGraph.Embedding.induce (G := T) (T.edgeSide r u : Set V)).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := T) (T.edgeSide r u : Set V)).injective)

private lemma graphStabbingNumber_split_edge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (hadj : T.Adj r u) (q : Set V) :
    graphStabbingNumber T q =
      graphStabbingNumber (T.induce (T.edgeSide r u : Set V)) (Subtype.val ⁻¹' q) +
      graphStabbingNumber (T.induce (T.edgeSide u r : Set V)) (Subtype.val ⁻¹' q) +
      stabInd q r u := by
  classical
  have hbridge : T.IsBridge s(r, u) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hadj
  have hdisj : Disjoint (T.edgeSide r u) (T.edgeSide u r) := hbridge.disjoint_edgeSide
  have hcov : ∀ v : V, v ∈ T.edgeSide r u ∨ v ∈ T.edgeSide u r := fun v =>
    (hT.1 r v).mem_edgeSide_or_mem_edgeSide
  let S₁ := T.edgeSide r u
  let S₂ := T.edgeSide u r
  let T₁ := T.induce (S₁ : Set V)
  let T₂ := T.induce (S₂ : Set V)
  let emb₁ : Sym2 S₁ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let emb₂ : Sym2 S₂ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E₁ : Finset (Sym2 V) :=
    (T₁.edgeFinset.filter fun e => edgeStabbed (Subtype.val ⁻¹' q) e).map emb₁
  let E₂ : Finset (Sym2 V) :=
    (T₂.edgeFinset.filter fun e => edgeStabbed (Subtype.val ⁻¹' q) e).map emb₂
  let E₀ : Finset (Sym2 V) := if edgeStabbed q s(r, u) then {s(r, u)} else ∅
  have hcard1 : E₁.card = graphStabbingNumber T₁ (Subtype.val ⁻¹' q) := by
    rw [graphStabbingNumber_eq T₁ (Subtype.val ⁻¹' q), Finset.card_map]
  have hcard2 : E₂.card = graphStabbingNumber T₂ (Subtype.val ⁻¹' q) := by
    rw [graphStabbingNumber_eq T₂ (Subtype.val ⁻¹' q), Finset.card_map]
  have hcard0 : E₀.card = stabInd q r u := by
    unfold E₀ stabInd
    split_ifs <;> simp
  have hE1_mem : ∀ e : Sym2 V, e ∈ E₁ ↔
      e ∈ T.edgeFinset ∧ edgeStabbed q e ∧ ∀ x ∈ e, x ∈ S₁ := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E₁, Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, emb₁, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨e', ⟨hadj', hstab'⟩, heq⟩
        induction e' using Sym2.ind with
        | _ a' b' =>
          rw [Sym2.map_mk] at heq
          have hab : (a'.1 = a ∧ b'.1 = b) ∨ (a'.1 = b ∧ b'.1 = a) := Sym2.eq_iff.1 heq
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hadj', ?_, fun x hx => ?_⟩
            · simpa [edgeStabbed_mk] using hstab'
            · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> [exact a'.2; exact b'.2]
          · refine ⟨hadj'.symm, ?_, fun x hx => ?_⟩
            · rw [Sym2.eq_swap]; simpa [edgeStabbed_mk] using hstab'
            · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> [exact b'.2; exact a'.2]
      · rintro ⟨hab, hstab, hmem⟩
        have ha : a ∈ S₁ := hmem a (Sym2.mem_mk_left a b)
        have hb : b ∈ S₁ := hmem b (Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨hab, by simpa [edgeStabbed_mk] using hstab⟩, rfl⟩
  have hE2_mem : ∀ e : Sym2 V, e ∈ E₂ ↔
      e ∈ T.edgeFinset ∧ edgeStabbed q e ∧ ∀ x ∈ e, x ∈ S₂ := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E₂, Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, emb₂, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨e', ⟨hadj', hstab'⟩, heq⟩
        induction e' using Sym2.ind with
        | _ a' b' =>
          rw [Sym2.map_mk] at heq
          have hab : (a'.1 = a ∧ b'.1 = b) ∨ (a'.1 = b ∧ b'.1 = a) := Sym2.eq_iff.1 heq
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hadj', ?_, fun x hx => ?_⟩
            · simpa [edgeStabbed_mk] using hstab'
            · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> [exact a'.2; exact b'.2]
          · refine ⟨hadj'.symm, ?_, fun x hx => ?_⟩
            · rw [Sym2.eq_swap]; simpa [edgeStabbed_mk] using hstab'
            · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> [exact b'.2; exact a'.2]
      · rintro ⟨hab, hstab, hmem⟩
        have ha : a ∈ S₂ := hmem a (Sym2.mem_mk_left a b)
        have hb : b ∈ S₂ := hmem b (Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨hab, by simpa [edgeStabbed_mk] using hstab⟩, rfl⟩
  have hd12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 : a ∈ S₁ := ((hE1_mem s(a, b)).1 he1).2.2 a (Sym2.mem_mk_left a b)
      have ha2 : a ∈ S₂ := ((hE2_mem s(a, b)).1 he2).2.2 a (Sym2.mem_mk_left a b)
      exact Finset.disjoint_left.1 hdisj ha1 ha2
  have hd12_0 : Disjoint (E₁ ∪ E₂) E₀ := by
    rw [Finset.disjoint_right]
    intro e he0
    have he_eq : e = s(r, u) := by
      unfold E₀ at he0
      split_ifs at he0
      · exact Finset.mem_singleton.1 he0
      · exact absurd he0 (Finset.notMem_empty e)
    subst he_eq
    intro hu12
    rcases Finset.mem_union.1 hu12 with h1 | h2
    · exact hbridge.notMem_edgeSide (((hE1_mem _).1 h1).2.2 u (Sym2.mem_mk_right r u))
    · have hbr' : T.IsBridge s(u, r) := by rwa [Sym2.eq_swap]
      exact hbr'.notMem_edgeSide (((hE2_mem _).1 h2).2.2 r (Sym2.mem_mk_left r u))
  have hunion : T.edgeFinset.filter (fun e => edgeStabbed q e) = (E₁ ∪ E₂) ∪ E₀ := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_union, hE1_mem, hE2_mem]
      constructor
      · rintro ⟨hab_fin, hstab⟩
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.1 hab_fin
        by_cases he : s(a, b) = s(r, u)
        · right
          unfold E₀
          rw [he] at hstab ⊢
          simp [hstab]
        · left
          rcases hcov a with ha1 | ha2
          · left
            have hb1 : b ∈ S₁ := (hab.mem_edgeSide_iff he).1 ha1
            refine ⟨hab_fin, hstab, fun x hx => ?_⟩
            rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
          · right
            have he' : s(a, b) ≠ s(u, r) := fun h => he (h.trans Sym2.eq_swap)
            have hb2 : b ∈ S₂ := (hab.mem_edgeSide_iff he').1 ha2
            refine ⟨hab_fin, hstab, fun x hx => ?_⟩
            rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
      · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | h0)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · unfold E₀ at h0
          split_ifs at h0 with hst
          · rw [Finset.mem_singleton.1 h0]
            exact ⟨SimpleGraph.mem_edgeFinset.2 hadj, hst⟩
          · exact absurd h0 (Finset.notMem_empty _)
  rw [graphStabbingNumber_eq T q, hunion, Finset.card_union_of_disjoint hd12_0,
    Finset.card_union_of_disjoint hd12, hcard1, hcard2, hcard0]

/-- Strong-induction helper for Lemma 3.1(1): every rooted spanning tree admits a cyclic tour
starting at `r` whose cyclic stabbing count is at most `2 * graphStabbingNumber T q`. -/
private lemma exists_tour_of_isTree_aux : ∀ (n : ℕ) {V : Type*} [Fintype V]
    (T : SimpleGraph V), T.IsTree → Fintype.card V = n → ∀ r : V,
    ∃ π : List V, π.head? = some r ∧ π.Nodup ∧ (∀ x : V, x ∈ π) ∧
      ∀ q : Set V, tourStabbing π q ≤ 2 * graphStabbingNumber T q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard r
    by_cases h1 : n ≤ 1
    · refine ⟨[r], rfl, List.nodup_singleton r, fun x => ?_, fun q => ?_⟩
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (hcard.le.trans h1)
        simp [Subsingleton.elim x r]
      · rw [tourStabbing_singleton]
        exact Nat.zero_le _
    · push Not at h1
      have hex_ne : ∃ z : V, z ≠ r := by
        by_contra h
        push Not at h
        have hsub : Subsingleton V := ⟨fun x y => (h x).trans (h y).symm⟩
        have := Fintype.card_le_one_iff_subsingleton.2 hsub
        omega
      obtain ⟨z, hzr⟩ := hex_ne
      obtain ⟨u, hadj, _⟩ := (hT.1 r z).exists_adj_mem_edgeSide hzr
      have hbridge : T.IsBridge s(r, u) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hadj
      set S₁ := T.edgeSide r u
      set S₂ := T.edgeSide u r
      have hdisj : Disjoint S₁ S₂ := hbridge.disjoint_edgeSide
      have hcov : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂ := fun v =>
        (hT.1 r v).mem_edgeSide_or_mem_edgeSide
      have hcard1_lt : Fintype.card S₁ < n := by
        rw [Fintype.card_coe, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h =>
          hbridge.notMem_edgeSide (show u ∈ S₁ by rw [h]; exact Finset.mem_univ u))
      have hcard2_lt : Fintype.card S₂ < n := by
        rw [Fintype.card_coe, ← hcard]
        have hbr' : T.IsBridge s(u, r) := by rwa [Sym2.eq_swap]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h =>
          hbr'.notMem_edgeSide (show r ∈ S₂ by rw [h]; exact Finset.mem_univ r))
      have hT₁ := induced_edgeSide_isTree hT r u
      have hT₂ := induced_edgeSide_isTree hT u r
      obtain ⟨π₁', hhead₁, hnd₁, hmem₁, hstab₁⟩ :=
        ih (Fintype.card S₁) hcard1_lt (T.induce (S₁ : Set V)) hT₁ rfl ⟨r, T.self_mem_edgeSide r u⟩
      obtain ⟨π₂', hhead₂, hnd₂, hmem₂, hstab₂⟩ :=
        ih (Fintype.card S₂) hcard2_lt (T.induce (S₂ : Set V)) hT₂ rfl ⟨u, T.self_mem_edgeSide u r⟩
      cases π₁' with
      | nil => simp at hhead₁
      | cons r₁ t₁' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead₁
        cases π₂' with
        | nil => simp at hhead₂
        | cons u₂ t₂' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead₂
          let t₁ : List V := t₁'.map Subtype.val
          let t₂ : List V := t₂'.map Subtype.val
          refine ⟨r :: ((u :: t₂) ++ t₁), rfl, ?_, ?_, ?_⟩
          · have hnd1V : (r :: t₁).Nodup := by
              have hmap : (r₁ :: t₁').map Subtype.val = r :: t₁ := by simp [t₁, hhead₁]
              rw [← hmap]
              exact hnd₁.map Subtype.val_injective
            have hnd2V : (u :: t₂).Nodup := by
              have hmap : (u₂ :: t₂').map Subtype.val = u :: t₂ := by simp [t₂, hhead₂]
              rw [← hmap]
              exact hnd₂.map Subtype.val_injective
            rw [List.nodup_cons] at hnd1V ⊢
            refine ⟨fun hr => ?_, ?_⟩
            · rcases List.mem_append.1 hr with hr2 | hr1
              · have huS₂ : r ∈ S₂ := by
                  rcases List.mem_cons.1 hr2 with hru | hmemt2
                  · exact hru ▸ T.self_mem_edgeSide u r
                  · obtain ⟨x, _, hx⟩ := List.mem_map.1 hmemt2
                    exact hx ▸ x.2
                exact Finset.disjoint_left.1 hdisj (T.self_mem_edgeSide r u) huS₂
              · exact hnd1V.1 hr1
            · rw [List.nodup_append]
              refine ⟨hnd2V, hnd1V.2, fun a ha b hb hab => ?_⟩
              subst hab
              have haS₂ : a ∈ S₂ := by
                rcases List.mem_cons.1 ha with hau | hmemt2
                · exact hau ▸ T.self_mem_edgeSide u r
                · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hmemt2
                  exact x.2
              have haS₁ : a ∈ S₁ := by
                obtain ⟨x, _, rfl⟩ := List.mem_map.1 hb
                exact x.2
              exact Finset.disjoint_left.1 hdisj haS₁ haS₂
          · intro x
            rcases hcov x with hx1 | hx2
            · have hm := hmem₁ ⟨x, hx1⟩
              rcases List.mem_cons.1 hm with hxr | hxt1
              · have : x = r := congrArg Subtype.val (hxr.trans hhead₁)
                simp [this]
              · exact List.mem_cons_of_mem r (List.mem_append_right _ (List.mem_map_of_mem hxt1))
            · have hm := hmem₂ ⟨x, hx2⟩
              rcases List.mem_cons.1 hm with hxu | hxt2
              · have : x = u := congrArg Subtype.val (hxu.trans hhead₂)
                simp [this]
              · exact List.mem_cons_of_mem r
                  (List.mem_append_left _ (List.mem_cons_of_mem u (List.mem_map_of_mem hxt2)))
          · intro q
            have hs1 : tourStabbing (r :: t₁) q ≤
                2 * graphStabbingNumber (T.induce (S₁ : Set V)) (Subtype.val ⁻¹' q) := by
              have hmap : (r₁ :: t₁').map Subtype.val = r :: t₁ := by simp [t₁, hhead₁]
              rw [← hmap, tourStabbing_map]
              exact hstab₁ (Subtype.val ⁻¹' q)
            have hs2 : tourStabbing (u :: t₂) q ≤
                2 * graphStabbingNumber (T.induce (S₂ : Set V)) (Subtype.val ⁻¹' q) := by
              have hmap : (u₂ :: t₂').map Subtype.val = u :: t₂ := by simp [t₂, hhead₂]
              rw [← hmap, tourStabbing_map]
              exact hstab₂ (Subtype.val ⁻¹' q)
            have hsp := tourStabbing_splice_le r u t₁ t₂ q
            have hgs : graphStabbingNumber T q =
                graphStabbingNumber (T.induce (S₁ : Set V)) (Subtype.val ⁻¹' q) +
                graphStabbingNumber (T.induce (S₂ : Set V)) (Subtype.val ⁻¹' q) +
                stabInd q r u := graphStabbingNumber_split_edge hT hadj q
            omega

/-- **Lemma 3.1(1) (`\label{lemma:visitingstabbing}`, `main.tex:223-224`)**: every spanning tree `T`
on a finite nonempty pointset `V` admits a spanning path `π` with `σ(π, q) ≤ 2 · σ(T, q)` for every
query range `q`. -/
theorem visitingStabbing_item1 {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ π : List V, π.Nodup ∧ (∀ x : V, x ∈ π) ∧
      ∀ q : Set V, pathStabbingNumber π q ≤ 2 * graphStabbingNumber T q := by
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨π, _, hnd, hmem, htour⟩ := exists_tour_of_isTree_aux (Fintype.card V) T hT rfl r
  exact ⟨π, hnd, hmem, fun q => (pathStabbingNumber_le_tourStabbing π q).trans (htour q)⟩

/-! ### Lemma 3.1(2): Spanning Path to Balanced Binary Partition Tree (`main.tex:225-226`) -/

/-- Construct a balanced binary partition tree whose left-to-right leaves equal a nonempty list `l`
by recursively splitting at `l.length / 2`. -/
def balancedBinaryTree {V : Type*} : (l : List V) → l ≠ [] → PartitionTree V
  | [x], _ => PartitionTree.leaf x
  | a :: b :: rest, _ =>
    let l := a :: b :: rest
    let k := l.length / 2
    have _hlt1 : (l.take k).length < l.length := by
      simp only [List.length_take, l, k, List.length_cons]
      omega
    have _hlt2 : (l.drop k).length < l.length := by
      simp only [List.length_drop, l, k, List.length_cons]
      omega
    have hne1 : l.take k ≠ [] := by
      intro h
      have hlen : (l.take k).length = 0 := by simp [h]
      simp only [List.length_take, l, k, List.length_cons] at hlen
      omega
    have hne2 : l.drop k ≠ [] := by
      intro h
      have hlen : (l.drop k).length = 0 := by simp [h]
      simp only [List.length_drop, l, k, List.length_cons] at hlen
      omega
    PartitionTree.node [balancedBinaryTree (l.take k) hne1, balancedBinaryTree (l.drop k) hne2]
termination_by l _ => l.length

/-- The leaves of `balancedBinaryTree l hl` are `l` in left-to-right order. -/
lemma leaves_balancedBinaryTree {V : Type*} (l : List V) (hl : l ≠ []) :
    (balancedBinaryTree l hl).leaves = l := by
  match l, hl with
  | [x], _ => simp [balancedBinaryTree]
  | a :: b :: rest, _ =>
    rw [balancedBinaryTree]
    simp only [PartitionTree.leaves_node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [leaves_balancedBinaryTree, leaves_balancedBinaryTree, List.take_append_drop]
termination_by l.length

/-- `balancedBinaryTree l hl` is a binary partition tree. -/
lemma isBinary_balancedBinaryTree {V : Type*} (l : List V) (hl : l ≠ []) :
    (balancedBinaryTree l hl).IsBinary := by
  match l, hl with
  | [x], _ =>
    rw [balancedBinaryTree]
    exact PartitionTree.isBinary_leaf x
  | a :: b :: rest, _ =>
    rw [balancedBinaryTree, PartitionTree.isBinary_node_iff]
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact isBinary_balancedBinaryTree _ _
    · exact isBinary_balancedBinaryTree _ _
termination_by l.length

/-- `balancedBinaryTree l hl` has nonempty internal nodes. -/
lemma hasNonemptyNodes_balancedBinaryTree {V : Type*} (l : List V) (hl : l ≠ []) :
    (balancedBinaryTree l hl).HasNonemptyNodes := by
  match l, hl with
  | [x], _ =>
    rw [balancedBinaryTree]
    exact PartitionTree.hasNonemptyNodes_leaf x
  | a :: b :: rest, _ =>
    rw [balancedBinaryTree, PartitionTree.hasNonemptyNodes_node_iff]
    refine ⟨by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hasNonemptyNodes_balancedBinaryTree _ _
    · exact hasNonemptyNodes_balancedBinaryTree _ _
termination_by l.length

/-- `balancedBinaryTree l hl` has exactly `2 * l.length - 1` nodes (linear tree size). -/
lemma numNodes_balancedBinaryTree {V : Type*} (l : List V) (hl : l ≠ []) :
    (balancedBinaryTree l hl).numNodes = 2 * l.length - 1 := by
  match l, hl with
  | [x], _ => simp [balancedBinaryTree]
  | a :: b :: rest, _ =>
    rw [balancedBinaryTree]
    simp only [PartitionTree.numNodes_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [numNodes_balancedBinaryTree, numNodes_balancedBinaryTree]
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega
termination_by l.length

/-- If a range `q` stabs the elements of a list `l`, then at least one consecutive edge of `l` is
stabbed by `q`. -/
private lemma one_le_pathStabbingNumber_of_stabs {V : Type*} {l : List V} {q : Set V}
    (h : stabs {x | x ∈ l} q) : 1 ≤ pathStabbingNumber l q := by
  induction l with
  | nil =>
    obtain ⟨⟨x, hx, _⟩, _⟩ := (stabs_iff _ _).1 h
    simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      have heq : {x : V | x ∈ [a]} = {a} := by ext x; simp
      rw [heq] at h
      exact absurd h (not_stabs_singleton a q)
    | cons b rest =>
      by_cases hab : edgeStabbed q s(a, b)
      · rw [pathStabbingNumber_cons_cons_of_stabbed hab]; omega
      · rw [pathStabbingNumber_cons_cons_of_not_stabbed hab]
        refine ih ?_
        obtain ⟨⟨x, hx, hxq⟩, ⟨y, hy, hyq⟩⟩ := (stabs_iff _ _).1 h
        have hab_iff : a ∈ q ↔ b ∈ q := by
          simp only [edgeStabbed_mk, not_or, not_and, not_not] at hab
          exact ⟨fun ha => hab.1 ha, fun hb => by_contra fun ha => hab.2 ha hb⟩
        rw [stabs_iff]
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hxt
          · exact ⟨b, List.mem_cons_self .., hab_iff.1 hxq⟩
          · exact ⟨x, hxt, hxq⟩
        · rcases List.mem_cons.1 hy with rfl | hyt
          · exact ⟨b, List.mem_cons_self .., fun hb => hyq (hab_iff.2 hb)⟩
          · exact ⟨y, hyt, hyq⟩

private lemma clog_half_le_pred {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 := by
  have hc_pos : 1 ≤ Nat.clog 2 n := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ, mul_comm]
  omega

/-- Key depth bound for Lemma 3.1(2): the number of stabbed internal nodes of
`balancedBinaryTree l hl` is at most `⌈log₂ |l|⌉ · σ(l, q)`. -/
lemma stabbedInternalNodes_balancedBinaryTree_le {V : Type*} (l : List V) (hl : l ≠ [])
    (q : Set V) :
    (balancedBinaryTree l hl).stabbedInternalNodes q ≤
      Nat.clog 2 l.length * pathStabbingNumber l q := by
  match l, hl with
  | [x], _ => simp [balancedBinaryTree]
  | a :: b :: rest, hl =>
    let l := a :: b :: rest
    let k := l.length / 2
    have hne1 : l.take k ≠ [] := by
      intro h
      have hlen : (l.take k).length = 0 := by simp [h]
      simp only [List.length_take, l, k, List.length_cons] at hlen
      omega
    have hne2 : l.drop k ≠ [] := by
      intro h
      have hlen : (l.drop k).length = 0 := by simp [h]
      simp only [List.length_drop, l, k, List.length_cons] at hlen
      omega
    have _hlt1 : (l.take k).length < l.length := by
      simp only [List.length_take, l, k, List.length_cons]; omega
    have _hlt2 : (l.drop k).length < l.length := by
      simp only [List.length_drop, l, k, List.length_cons]; omega
    have hT_eq : balancedBinaryTree l hl =
        PartitionTree.node [balancedBinaryTree (l.take k) hne1,
          balancedBinaryTree (l.drop k) hne2] := by
      conv_lhs => rw [balancedBinaryTree]
    rw [hT_eq]
    by_cases hs : stabs (PartitionTree.node [balancedBinaryTree (l.take k) hne1,
        balancedBinaryTree (l.drop k) hne2]).pointSet q
    · rw [PartitionTree.stabbedInternalNodes_node_of_stabs hs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have ih1 := stabbedInternalNodes_balancedBinaryTree_le (l.take k) hne1 q
      have ih2 := stabbedInternalNodes_balancedBinaryTree_le (l.drop k) hne2 q
      have hcl1 : Nat.clog 2 (l.take k).length ≤ Nat.clog 2 l.length - 1 := by
        have hle : (l.take k).length ≤ (l.length + 1) / 2 := by
          simp only [List.length_take, l, k, List.length_cons]; omega
        exact (Nat.clog_mono_right 2 hle).trans (clog_half_le_pred (by simp [l]))
      have hcl2 : Nat.clog 2 (l.drop k).length ≤ Nat.clog 2 l.length - 1 := by
        have hle : (l.drop k).length ≤ (l.length + 1) / 2 := by
          simp only [List.length_drop, l, k, List.length_cons]; omega
        exact (Nat.clog_mono_right 2 hle).trans (clog_half_le_pred (by simp [l]))
      have hpath_sum : pathStabbingNumber (l.take k) q + pathStabbingNumber (l.drop k) q ≤
          pathStabbingNumber l q := by
        have hcat := pathStabbingNumber_append (l.take k) (l.drop k) hne1 hne2 q
        rw [List.take_append_drop] at hcat
        omega
      have hst_l : stabs {x | x ∈ l} q := by
        have hpts : (PartitionTree.node [balancedBinaryTree (l.take k) hne1,
            balancedBinaryTree (l.drop k) hne2]).pointSet = {x | x ∈ l} := by
          rw [← hT_eq, PartitionTree.pointSet_eq, leaves_balancedBinaryTree]
        rwa [← hpts]
      have hone : 1 ≤ pathStabbingNumber l q := one_le_pathStabbingNumber_of_stabs hst_l
      have hcl_pos : 1 ≤ Nat.clog 2 l.length := by
        have : 0 < Nat.clog 2 l.length := Nat.clog_pos (by norm_num) (by simp [l])
        omega
      have hstep1 : Nat.clog 2 (l.take k).length * pathStabbingNumber (l.take k) q ≤
          (Nat.clog 2 l.length - 1) * pathStabbingNumber (l.take k) q :=
        Nat.mul_le_mul_right _ hcl1
      have hstep2 : Nat.clog 2 (l.drop k).length * pathStabbingNumber (l.drop k) q ≤
          (Nat.clog 2 l.length - 1) * pathStabbingNumber (l.drop k) q :=
        Nat.mul_le_mul_right _ hcl2
      have hstep3 : (Nat.clog 2 l.length - 1) *
          (pathStabbingNumber (l.take k) q + pathStabbingNumber (l.drop k) q) ≤
          (Nat.clog 2 l.length - 1) * pathStabbingNumber l q :=
        Nat.mul_le_mul_left _ hpath_sum
      have hmul_eq : pathStabbingNumber l q + (Nat.clog 2 l.length - 1) * pathStabbingNumber l q =
          Nat.clog 2 l.length * pathStabbingNumber l q := by
        calc pathStabbingNumber l q + (Nat.clog 2 l.length - 1) * pathStabbingNumber l q
            = (1 + (Nat.clog 2 l.length - 1)) * pathStabbingNumber l q := by ring
          _ = Nat.clog 2 l.length * pathStabbingNumber l q := by
              rw [Nat.add_sub_of_le hcl_pos]
      have hdist : (Nat.clog 2 l.length - 1) * pathStabbingNumber (l.take k) q +
          (Nat.clog 2 l.length - 1) * pathStabbingNumber (l.drop k) q =
          (Nat.clog 2 l.length - 1) *
            (pathStabbingNumber (l.take k) q + pathStabbingNumber (l.drop k) q) := by ring
      change 1 + ((balancedBinaryTree (l.take k) hne1).stabbedInternalNodes q +
          (balancedBinaryTree (l.drop k) hne2).stabbedInternalNodes q) ≤
        Nat.clog 2 l.length * pathStabbingNumber l q
      omega
    · rw [PartitionTree.stabbedInternalNodes_eq_zero_of_not_stabs hs]
      exact Nat.zero_le _
termination_by l.length

/-- **Lemma 3.1(2) (`\label{lemma:visitingstabbing}`, `main.tex:225-226, 688-693`)**: every
spanning path `π` of a finite nonempty pointset `V` gives a balanced binary partition tree `T`
with `T.numNodes = 2 * |V| - 1` and `ζ(T, q) ≤ 2 ⌈log₂ |V|⌉ · σ(π, q) + 1` for every range `q`
(the `+ 1` for the always-visited root matches `main.tex:692`). -/
theorem visitingStabbing_item2 {V : Type*} [Fintype V] [Nonempty V]
    {π : List V} (hnd : π.Nodup) (hmem : ∀ x : V, x ∈ π) :
    ∃ T : PartitionTree V, T.IsValidOn ∧ T.IsBinary ∧
      T.numNodes = 2 * Fintype.card V - 1 ∧
      ∀ q : Set V, T.visitingNumber q ≤
        2 * Nat.clog 2 (Fintype.card V) * pathStabbingNumber π q + 1 := by
  classical
  have hne : π ≠ [] := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact List.ne_nil_of_mem (hmem x)
  have hlen : π.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [hmem x]
  refine ⟨balancedBinaryTree π hne,
    (PartitionTree.isValidOn_iff _).2
      ⟨hasNonemptyNodes_balancedBinaryTree π hne,
       by rwa [leaves_balancedBinaryTree],
       by simpa [leaves_balancedBinaryTree] using hmem⟩,
    isBinary_balancedBinaryTree π hne,
    by rw [numNodes_balancedBinaryTree, hlen], fun q => ?_⟩
  rw [PartitionTree.visitingNumber_eq_of_isBinary (isBinary_balancedBinaryTree π hne) q]
  have hst := stabbedInternalNodes_balancedBinaryTree_le π hne q
  rw [hlen] at hst
  have hassoc : 2 * Nat.clog 2 (Fintype.card V) * pathStabbingNumber π q =
      2 * (Nat.clog 2 (Fintype.card V) * pathStabbingNumber π q) := by ring
  omega

/-- Literal Lemma 3.1(2) bound `(2 ⌈log₂ |V|⌉ + 1) · σ(π, q)` holds whenever `q` stabs `V`. -/
theorem visitingStabbing_item2_of_stabs {V : Type*} [Fintype V] [Nonempty V]
    {π : List V} (hnd : π.Nodup) (hmem : ∀ x : V, x ∈ π) :
    ∃ T : PartitionTree V, T.IsValidOn ∧ T.IsBinary ∧
      T.numNodes = 2 * Fintype.card V - 1 ∧
      ∀ q : Set V, stabs Set.univ q → T.visitingNumber q ≤
        (2 * Nat.clog 2 (Fintype.card V) + 1) * pathStabbingNumber π q := by
  obtain ⟨T, hval, hbin, hnum, hbound⟩ := visitingStabbing_item2 hnd hmem
  refine ⟨T, hval, hbin, hnum, fun q hq => ?_⟩
  have hq' : stabs {x | x ∈ π} q := by
    have : {x | x ∈ π} = Set.univ := by ext x; simp [hmem x]
    rwa [this]
  have hone : 1 ≤ pathStabbingNumber π q := one_le_pathStabbingNumber_of_stabs hq'
  have hb := hbound q
  have hmul : (2 * Nat.clog 2 (Fintype.card V) + 1) * pathStabbingNumber π q =
      2 * Nat.clog 2 (Fintype.card V) * pathStabbingNumber π q + pathStabbingNumber π q := by ring
  omega

/-- Formalization-note witness: the literal Lemma 3.1(2) inequality
`ζ(T, q) ≤ (2 ⌈log₂ n⌉ + 1) · σ(π, q)` (`main.tex:226`) fails for unstabbed ranges such as
`q = ∅`, since every partition tree visits its root (`ζ(T, ∅) ≥ 1`) while `σ(π, ∅) = 0`. -/
theorem visitingStabbing_item2_literal_counterexample {V : Type*} [Fintype V]
    (π : List V) (T : PartitionTree V) :
    (2 * Nat.clog 2 (Fintype.card V) + 1) * pathStabbingNumber π (∅ : Set V) <
      T.visitingNumber (∅ : Set V) := by
  have h0 : pathStabbingNumber π (∅ : Set V) = 0 := by
    induction π with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b rest =>
        rw [pathStabbingNumber_cons_cons_of_not_stabbed (by simp [edgeStabbed_mk])]
        exact ih
  rw [h0, mul_zero]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (T.one_le_visitingNumber ∅)

/-! ### Lemma 3.1(3): Partition Tree to Spanning Path (`main.tex:227, 694-699`) -/

private lemma pathStabbingNumber_eq_zero_of_not_stabs {V : Type*} {l : List V} {q : Set V}
    (h : ¬ stabs {x | x ∈ l} q) : pathStabbingNumber l q = 0 := by
  by_contra hne
  have hpos : 1 ≤ pathStabbingNumber l q := Nat.pos_of_ne_zero hne
  have aux : ∀ l : List V, 1 ≤ pathStabbingNumber l q → stabs {x | x ∈ l} q := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b rest =>
        intro hp
        by_cases hab : edgeStabbed q s(a, b)
        · exact stabs_mono (fun x hx => by
            rcases hx with rfl | rfl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a (List.mem_cons_self ..))
            ((edgeStabbed_iff_stabs q a b).1 hab)
        · rw [pathStabbingNumber_cons_cons_of_not_stabbed hab] at hp
          exact stabs_mono (fun x hx => List.mem_cons_of_mem a hx) (ih hp)
  exact h (aux l hpos)

private lemma pathStabbingNumber_leaves_add_one_le {V : Type*} (T : PartitionTree V)
    (hT : T.HasNonemptyNodes) (q : Set V) :
    pathStabbingNumber T.leaves q + 1 ≤ T.visitingNumber q := by
  match T with
  | .leaf x => simp
  | .node cs =>
    obtain ⟨hne, hcs⟩ := PartitionTree.hasNonemptyNodes_node_iff.1 hT
    by_cases hs : stabs (PartitionTree.node cs).pointSet q
    · rw [PartitionTree.visitingNumber_node_of_stabs hs, PartitionTree.leaves_node]
      have hlist : ∀ (l : List (PartitionTree V)), l ≠ [] →
          (∀ c ∈ l, c.HasNonemptyNodes) →
          (∀ c ∈ l, pathStabbingNumber c.leaves q + 1 ≤ c.visitingNumber q) →
          pathStabbingNumber (l.flatMap PartitionTree.leaves) q + 1 ≤
            (l.map fun c => c.visitingNumber q).sum := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons c rest ih =>
          intro _ hne_all hih_all
          cases rest with
          | nil =>
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact hih_all c (List.mem_cons_self ..)
          | cons c' rest' =>
            have hc_ne : c.leaves ≠ [] :=
              PartitionTree.leaves_nonempty_of_hasNonemptyNodes (hne_all c (List.mem_cons_self ..))
            have hrest_ne : ((c' :: rest').flatMap PartitionTree.leaves) ≠ [] := by
              have hc'_ne : c'.leaves ≠ [] :=
                PartitionTree.leaves_nonempty_of_hasNonemptyNodes
                  (hne_all c' (List.mem_cons_of_mem c (List.mem_cons_self ..)))
              intro h
              simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
              exact hc'_ne h.1
            have hc_le := hih_all c (List.mem_cons_self ..)
            have hr_le := ih (List.cons_ne_nil c' rest')
              (fun d hd => hne_all d (List.mem_cons_of_mem c hd))
              (fun d hd => hih_all d (List.mem_cons_of_mem c hd))
            conv_lhs => rw [List.flatMap_cons]
            rw [List.map_cons, List.sum_cons,
              pathStabbingNumber_append c.leaves ((c' :: rest').flatMap PartitionTree.leaves)
                hc_ne hrest_ne]
            have hind := stabInd_le_one q (c.leaves.getLast hc_ne)
              (((c' :: rest').flatMap PartitionTree.leaves).head hrest_ne)
            omega
      have hbound := hlist cs hne hcs fun c hc =>
        pathStabbingNumber_leaves_add_one_le c (hcs c hc) q
      omega
    · rw [PartitionTree.visitingNumber_node_of_not_stabs hs]
      rw [PartitionTree.pointSet_eq] at hs
      have h0 : pathStabbingNumber (PartitionTree.node cs).leaves q = 0 :=
        pathStabbingNumber_eq_zero_of_not_stabs hs
      omega

/-- **Lemma 3.1(3) (`\label{lemma:visitingstabbing}`, `main.tex:227, 694-699`)**: for any valid
partition tree `T`, its left-to-right leaf order `π = T.leaves` is a spanning path satisfying
`σ(π, q) + 1 ≤ ζ(T, q)` (and in particular `σ(π, q) ≤ ζ(T, q)`) for every query range `q`. -/
theorem visitingStabbing_item3 {V : Type*} {T : PartitionTree V}
    (hT : T.IsValidOn) :
    ∃ π : List V, π.Nodup ∧ (∀ x : V, x ∈ π) ∧
      ∀ q : Set V, pathStabbingNumber π q + 1 ≤ T.visitingNumber q := by
  obtain ⟨hne, hnd, hmem⟩ := (PartitionTree.isValidOn_iff T).1 hT
  exact ⟨T.leaves, hnd, hmem, fun q => pathStabbingNumber_leaves_add_one_le T hne q⟩

/-! ### Path Graph Bridge: Spanning Paths as Spanning Trees -/

/-- Simple graph whose edges are the consecutive pairs along a vertex list `π`. -/
def pathGraph {V : Type*} (π : List V) : SimpleGraph V where
  Adj u v := s(u, v) ∈ pathEdges π ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨Sym2.eq_swap ▸ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Adjacency characterization for `pathGraph`. -/
lemma pathGraph_adj {V : Type*} {π : List V} {u v : V} :
    (pathGraph π).Adj u v ↔ s(u, v) ∈ pathEdges π ∧ u ≠ v := by
  unfold pathGraph; rfl

private lemma mem_pathEdges_mem {V : Type*} {π : List V} {u v : V}
    (h : s(u, v) ∈ pathEdges π) : u ∈ π ∧ v ∈ π := by
  induction π with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b rest =>
      simp only [pathEdges_cons_cons, List.mem_cons] at h
      rcases h with heq | hrest
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
      · obtain ⟨hu, hv⟩ := ih hrest
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma nodup_pathEdges {V : Type*} {π : List V} (hnd : π.Nodup) :
    (pathEdges π).Nodup := by
  induction π with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      rw [List.nodup_cons] at hnd
      rw [pathEdges_cons_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (mem_pathEdges_mem hmem).1, ih hnd.2⟩

private lemma pathGraph_reachable_of_mem {V : Type*} {π : List V} (hnd : π.Nodup)
    {a b : V} (ha : a ∈ π) (hb : b ∈ π) : (pathGraph π).Reachable a b := by
  induction π generalizing a b with
  | nil => simp at ha
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      rw [ha, hb]
    | cons y rest =>
      rw [List.nodup_cons] at hnd
      have hxy : (pathGraph (x :: y :: rest)).Adj x y :=
        pathGraph_adj.2 ⟨by simp, fun h => hnd.1 (h ▸ List.mem_cons_self ..)⟩
      have hsub : pathGraph (y :: rest) ≤ pathGraph (x :: y :: rest) := fun u v huv => by
        rw [pathGraph_adj] at huv ⊢
        rw [pathEdges_cons_cons]
        exact ⟨List.mem_cons_of_mem _ huv.1, huv.2⟩
      have hlift : ∀ {u v}, u ∈ y :: rest → v ∈ y :: rest →
          (pathGraph (x :: y :: rest)).Reachable u v := fun hu hv =>
        (ih hnd.2 hu hv).mono hsub
      rcases List.mem_cons.1 ha with rfl | hat <;> rcases List.mem_cons.1 hb with rfl | hbt
      · exact SimpleGraph.Reachable.refl _
      · exact hxy.reachable.trans (hlift (List.mem_cons_self ..) hbt)
      · exact (hlift hat (List.mem_cons_self ..)).trans hxy.symm.reachable
      · exact hlift hat hbt

private lemma edgeFinset_pathGraph {V : Type*} [DecidableEq V] {π : List V}
    [Fintype (pathGraph π).edgeSet] (hnd : π.Nodup) :
    (pathGraph π).edgeFinset = (pathEdges π).toFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj, List.mem_toFinset]
    constructor
    · exact And.left
    · intro hmem
      refine ⟨hmem, fun huv => ?_⟩
      subst huv
      have aux : ∀ l : List V, l.Nodup → s(u, u) ∉ pathEdges l := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          cases t with
          | nil => simp
          | cons b rest =>
            intro hnd'
            rw [List.nodup_cons] at hnd'
            simp only [pathEdges_cons_cons, List.mem_cons, not_or]
            refine ⟨fun heq => ?_, ih hnd'.2⟩
            rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hnd'.1 (List.mem_cons_self ..)
      exact aux π hnd hmem

/-- A Hamiltonian vertex list `π` defines a spanning tree `pathGraph π`. -/
lemma pathGraph_isTree {V : Type*} [Finite V] [Nonempty V] {π : List V}
    (hnd : π.Nodup) (hmem : ∀ x : V, x ∈ π) : (pathGraph π).IsTree := by
  classical
  have := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b => pathGraph_reachable_of_mem hnd (hmem a) (hmem b)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    edgeFinset_pathGraph hnd, List.toFinset_card_of_nodup (nodup_pathEdges hnd), length_pathEdges]
  have hlen : π.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x; simp [hmem x]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- The graph stabbing number of `pathGraph π` equals the path stabbing number of `π`. -/
lemma graphStabbingNumber_pathGraph {V : Type*} [Fintype V] {π : List V}
    (hnd : π.Nodup) (q : Set V) :
    graphStabbingNumber (pathGraph π) q = pathStabbingNumber π q := by
  classical
  rw [graphStabbingNumber_eq (pathGraph π) q, pathStabbingNumber_eq π q, edgeFinset_pathGraph hnd]
  have hfilt : (pathEdges π).toFinset.filter (fun e => edgeStabbed q e) =
      ((pathEdges π).filter fun e => decide (edgeStabbed q e)).toFinset := by
    ext e; simp
  rw [hfilt]
  exact List.toFinset_card_of_nodup ((nodup_pathEdges hnd).filter _)

/-! ### Expected Stabbing and Visiting Numbers; Corollaries 3.2 and 3.3 -/

/-- Expected stabbing number `E_{q ~ μ}[σ(G, rangeSet q)]` of a graph `G`. -/
noncomputable def expectedStabbing {V Q : Type*} [Fintype V] [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (G : SimpleGraph V) : ℝ :=
  ∫ q, (graphStabbingNumber G (rangeSet q) : ℝ) ∂μ

/-- Expected visiting number `E_{q ~ μ}[ζ(T, rangeSet q)]` of a partition tree `T`. -/
noncomputable def expectedVisiting {V Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (T : PartitionTree V) : ℝ :=
  ∫ q, (T.visitingNumber (rangeSet q) : ℝ) ∂μ

/-- Per-edge expected stabbing probability `Pr_{q ~ μ}[q stabs e]`. -/
noncomputable def expectedEdgeWeight {V Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (e : Sym2 V) : ℝ :=
  (μ {q | edgeStabbed (rangeSet q) e}).toReal

/-- Equation lemma for `expectedStabbing`. -/
lemma expectedStabbing_eq {V Q : Type*} [Fintype V] [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (G : SimpleGraph V) :
    expectedStabbing μ rangeSet G = ∫ q, (graphStabbingNumber G (rangeSet q) : ℝ) ∂μ := by
  unfold expectedStabbing; rfl

/-- Equation lemma for `expectedVisiting`. -/
lemma expectedVisiting_eq {V Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (T : PartitionTree V) :
    expectedVisiting μ rangeSet T = ∫ q, (T.visitingNumber (rangeSet q) : ℝ) ∂μ := by
  unfold expectedVisiting; rfl

/-- Equation lemma for `expectedEdgeWeight`. -/
lemma expectedEdgeWeight_eq {V Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (rangeSet : Q → Set V) (e : Sym2 V) :
    expectedEdgeWeight μ rangeSet e = (μ {q | edgeStabbed (rangeSet q) e}).toReal := by
  unfold expectedEdgeWeight; rfl

private lemma measurableSet_edgeStabbed {V Q : Type*} [MeasurableSpace Q]
    {rangeSet : Q → Set V} (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    (e : Sym2 V) : MeasurableSet {q : Q | edgeStabbed (rangeSet q) e} := by
  induction e using Sym2.ind with
  | _ a b =>
    have heq : {q : Q | edgeStabbed (rangeSet q) s(a, b)} =
        ({q | a ∈ rangeSet q} ∩ {q | b ∈ rangeSet q}ᶜ) ∪
          ({q | a ∈ rangeSet q}ᶜ ∩ {q | b ∈ rangeSet q}) := by
      ext q; simp [edgeStabbed_mk]
    rw [heq]
    exact ((hmeas a).inter (hmeas b).compl).union ((hmeas a).compl.inter (hmeas b))

private lemma measurableSet_stabs {V Q : Type*} [Finite V] [MeasurableSpace Q]
    {rangeSet : Q → Set V} (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    (S : Set V) : MeasurableSet {q : Q | stabs S (rangeSet q)} := by
  classical
  have := Fintype.ofFinite V
  have heq : {q : Q | stabs S (rangeSet q)} =
      (⋃ x ∈ (Finset.univ.filter fun x : V => x ∈ S), {q | x ∈ rangeSet q}) ∩
      (⋃ x ∈ (Finset.univ.filter fun x : V => x ∈ S), {q | x ∈ rangeSet q}ᶜ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_compl_iff, stabs_iff]
    constructor
    · rintro ⟨⟨x, hxS, hxq⟩, ⟨y, hyS, hyq⟩⟩
      exact ⟨⟨x, hxS, hxq⟩, ⟨y, hyS, hyq⟩⟩
    · rintro ⟨⟨x, hxS, hxq⟩, ⟨y, hyS, hyq⟩⟩
      exact ⟨⟨x, hxS, hxq⟩, ⟨y, hyS, hyq⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biUnion _ fun x _ => hmeas x).inter
    (Finset.measurableSet_biUnion _ fun x _ => (hmeas x).compl)

private lemma integrable_graphStabbingNumber {V Q : Type*} [Fintype V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q}) (G : SimpleGraph V) :
    Integrable (fun q => (graphStabbingNumber G (rangeSet q) : ℝ)) μ := by
  classical
  have hfun : (fun q => (graphStabbingNumber G (rangeSet q) : ℝ)) =
      fun q => ∑ e ∈ G.edgeFinset, if edgeStabbed (rangeSet q) e then (1 : ℝ) else 0 :=
    funext fun q => graphStabbingNumber_eq_sum G (rangeSet q)
  rw [hfun]
  refine integrable_finsetSum _ fun e _ => ?_
  have hind : (fun q => if edgeStabbed (rangeSet q) e then (1 : ℝ) else 0) =
      Set.indicator {q | edgeStabbed (rangeSet q) e} (fun _ => (1 : ℝ)) := by
    ext q; simp [Set.indicator]
  rw [hind]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_edgeStabbed hmeas e)

private lemma numNodes_lt_node_of_mem {V : Type*} {cs : List (PartitionTree V)}
    {c : PartitionTree V} (hc : c ∈ cs) : c.numNodes < (PartitionTree.node cs).numNodes := by
  rw [PartitionTree.numNodes_node]
  have hle : c.numNodes ≤ (cs.map PartitionTree.numNodes).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

private lemma measurable_visitingNumber {V Q : Type*} [Finite V] [MeasurableSpace Q]
    {rangeSet : Q → Set V} (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    (T : PartitionTree V) : Measurable (fun q => (T.visitingNumber (rangeSet q) : ℝ)) := by
  classical
  match T with
  | .leaf x =>
    simp only [PartitionTree.visitingNumber_leaf, Nat.cast_one]
    exact measurable_const
  | .node cs =>
    have hEq : (fun q => ((PartitionTree.node cs).visitingNumber (rangeSet q) : ℝ)) =
        fun q => 1 + if stabs (PartitionTree.node cs).pointSet (rangeSet q) then
          ∑ i : Fin cs.length, ((cs.get i).visitingNumber (rangeSet q) : ℝ) else 0 := by
      ext q
      by_cases hs : stabs (PartitionTree.node cs).pointSet (rangeSet q)
      · rw [PartitionTree.visitingNumber_node_of_stabs hs]
        simp only [hs, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        congr 1
        rw [Nat.cast_list_sum, List.map_map, ← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      · rw [PartitionTree.visitingNumber_node_of_not_stabs hs]
        simp [hs]
    rw [hEq]
    refine measurable_const.add (Measurable.ite (measurableSet_stabs hmeas _) ?_ measurable_const)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_visitingNumber hmeas (cs.get i)
termination_by T.numNodes
decreasing_by
  simpa only [PartitionTree.numNodes_node, List.get_eq_getElem] using
    numNodes_lt_node_of_mem (List.getElem_mem i.isLt)

/-- Visiting number of any partition tree is integrable under measurable point-membership events. -/
lemma integrable_visitingNumber {V Q : Type*} [Finite V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q}) (T : PartitionTree V) :
    Integrable (fun q => (T.visitingNumber (rangeSet q) : ℝ)) μ :=
  Integrable.of_bound (measurable_visitingNumber hmeas T).aestronglyMeasurable (T.numNodes : ℝ)
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast T.visitingNumber_le_numNodes (rangeSet q))

/-- Linearity of expectation: `E[σ(G, q)] = ∑_{e ∈ E(G)} Pr[q stabs e]`. -/
lemma expectedStabbing_eq_sum {V Q : Type*} [Fintype V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q}) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    expectedStabbing μ rangeSet G = ∑ e ∈ G.edgeFinset, expectedEdgeWeight μ rangeSet e := by
  classical
  unfold expectedStabbing expectedEdgeWeight
  have hfun : (fun q => (graphStabbingNumber G (rangeSet q) : ℝ)) =
      fun q => ∑ e ∈ G.edgeFinset,
        Set.indicator {q' | edgeStabbed (rangeSet q') e} (1 : Q → ℝ) q := by
    ext q
    rw [graphStabbingNumber_eq_sum G (rangeSet q)]
    refine Finset.sum_congr (by ext e; simp) fun e _ => ?_
    simp [Set.indicator]
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_indicator_one (measurableSet_edgeStabbed hmeas e), Measure.real]
  · intro e _
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_edgeStabbed hmeas e)

/-- **Corollary 3.2 (`\label{cor:ubstabbing}`, `main.tex:231-238`)**: if `Φ` minimizes
`E[σ(Φ, q)]` over all spanning trees of `V`, then `E[σ(Φ, q)] + 1 ≤ E[ζ(T, q)]` (and hence
`E[σ(Φ, q)] ≤ E[ζ(T, q)]`) for every valid partition tree `T`. -/
theorem ubStabbing_minSpanningTree {V Q : Type*} [Fintype V] [Nonempty V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    {Φ : SimpleGraph V}
    (hmin : ∀ Ψ : SimpleGraph V, Ψ.IsTree →
      expectedStabbing μ rangeSet Φ ≤ expectedStabbing μ rangeSet Ψ)
    {T : PartitionTree V} (hT : T.IsValidOn) :
    expectedStabbing μ rangeSet Φ + 1 ≤ expectedVisiting μ rangeSet T := by
  obtain ⟨π, hnd, hmem, hle⟩ := visitingStabbing_item3 hT
  have htree : (pathGraph π).IsTree := pathGraph_isTree hnd hmem
  have hstep1 : expectedStabbing μ rangeSet Φ ≤ expectedStabbing μ rangeSet (pathGraph π) :=
    hmin (pathGraph π) htree
  have hstep2 : expectedStabbing μ rangeSet (pathGraph π) + 1 ≤ expectedVisiting μ rangeSet T := by
    unfold expectedStabbing expectedVisiting
    have hconst : (1 : ℝ) = ∫ _ : Q, (1 : ℝ) ∂μ := by simp
    rw [hconst, ← integral_add (integrable_graphStabbingNumber μ hmeas (pathGraph π))
      (integrable_const (1 : ℝ))]
    refine integral_mono
      ((integrable_graphStabbingNumber μ hmeas (pathGraph π)).add (integrable_const (1 : ℝ)))
      (integrable_visitingNumber μ hmeas T) fun q => ?_
    rw [graphStabbingNumber_pathGraph hnd]
    exact_mod_cast hle (rangeSet q)
  linarith

/-- Existence of a spanning tree minimizing `expectedStabbing` (via `SimpleGraph.exists_isMST`). -/
theorem exists_minExpectedStabbing_tree {V Q : Type*} [Fintype V] [Nonempty V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q}) :
    ∃ Φ : SimpleGraph V, Φ.IsTree ∧
      ∀ Ψ : SimpleGraph V, Ψ.IsTree →
        expectedStabbing μ rangeSet Φ ≤ expectedStabbing μ rangeSet Ψ := by
  classical
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨Φ, hMST⟩ := SimpleGraph.exists_isMST hconn (expectedEdgeWeight μ rangeSet)
  refine ⟨Φ, hMST.1.2, fun Ψ hΨ => ?_⟩
  rw [expectedStabbing_eq_sum μ hmeas Φ, expectedStabbing_eq_sum μ hmeas Ψ,
    ← SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, ← SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  exact hMST.2 Ψ ⟨le_top, hΨ⟩

/-- **Corollary 3.3 (`\label{cor:ubvisiting}`, `main.tex:240-248`)**: from any spanning tree `Φ`,
we obtain a linear-size (`2 |V| - 1` nodes) balanced binary partition tree `T` with
`E[ζ(T, q)] ≤ 4 ⌈log₂ |V|⌉ · E[σ(Φ, q)] + 1`. -/
theorem ubVisiting_of_spanningTree {V Q : Type*} [Fintype V] [Nonempty V] [MeasurableSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    {Φ : SimpleGraph V} (hΦ : Φ.IsTree) :
    ∃ T : PartitionTree V, T.IsValidOn ∧ T.IsBinary ∧
      T.numNodes = 2 * Fintype.card V - 1 ∧
      expectedVisiting μ rangeSet T ≤
        4 * (Nat.clog 2 (Fintype.card V) : ℝ) * expectedStabbing μ rangeSet Φ + 1 := by
  obtain ⟨π, hnd, hmem, hpath⟩ := visitingStabbing_item1 hΦ
  obtain ⟨T, hval, hbin, hnum, hvis⟩ := visitingStabbing_item2 hnd hmem
  refine ⟨T, hval, hbin, hnum, ?_⟩
  unfold expectedVisiting expectedStabbing
  have hconst : (1 : ℝ) = ∫ _ : Q, (1 : ℝ) ∂μ := by simp
  have hmul : 4 * (Nat.clog 2 (Fintype.card V) : ℝ) *
      (∫ q, (graphStabbingNumber Φ (rangeSet q) : ℝ) ∂μ) + 1 =
      ∫ q, (4 * (Nat.clog 2 (Fintype.card V) : ℝ) *
        (graphStabbingNumber Φ (rangeSet q) : ℝ) + 1) ∂μ := by
    rw [integral_add ((integrable_graphStabbingNumber μ hmeas Φ).const_mul _)
      (integrable_const (1 : ℝ)), integral_const_mul, ← hconst]
  rw [hmul]
  refine integral_mono (integrable_visitingNumber μ hmeas T)
    (((integrable_graphStabbingNumber μ hmeas Φ).const_mul _).add (integrable_const (1 : ℝ)))
    fun q => ?_
  have h1 : T.visitingNumber (rangeSet q) ≤
      4 * Nat.clog 2 (Fintype.card V) * graphStabbingNumber Φ (rangeSet q) + 1 := by
    have ha := hvis (rangeSet q)
    have hb := hpath (rangeSet q)
    have hc : 2 * Nat.clog 2 (Fintype.card V) * pathStabbingNumber π (rangeSet q) ≤
        2 * Nat.clog 2 (Fintype.card V) * (2 * graphStabbingNumber Φ (rangeSet q)) :=
      Nat.mul_le_mul_left _ hb
    linarith
  exact_mod_cast h1

/-- Literal Corollary 3.3 bound `(4 ⌈log₂ |V|⌉ + 2) · E[σ(Φ, q)]` holds when queries a.s. stab
`V`. -/
theorem ubVisiting_of_spanningTree_of_ae_stabs {V Q : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ] {rangeSet : Q → Set V}
    (hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q})
    (hae : ∀ᵐ q ∂μ, stabs Set.univ (rangeSet q))
    {Φ : SimpleGraph V} (hΦ : Φ.IsTree) :
    ∃ T : PartitionTree V, T.IsValidOn ∧ T.IsBinary ∧
      T.numNodes = 2 * Fintype.card V - 1 ∧
      expectedVisiting μ rangeSet T ≤
        (4 * (Nat.clog 2 (Fintype.card V) : ℝ) + 2) * expectedStabbing μ rangeSet Φ := by
  obtain ⟨π, hnd, hmem, hpath⟩ := visitingStabbing_item1 hΦ
  obtain ⟨T, hval, hbin, hnum, hvis⟩ := visitingStabbing_item2_of_stabs hnd hmem
  refine ⟨T, hval, hbin, hnum, ?_⟩
  unfold expectedVisiting expectedStabbing
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_visitingNumber μ hmeas T)
    ((integrable_graphStabbingNumber μ hmeas Φ).const_mul _) ?_
  filter_upwards [hae] with q hq
  have ha := hvis (rangeSet q) hq
  have hb := hpath (rangeSet q)
  have hnat : T.visitingNumber (rangeSet q) ≤
      (4 * Nat.clog 2 (Fintype.card V) + 2) * graphStabbingNumber Φ (rangeSet q) := by
    have hc : (2 * Nat.clog 2 (Fintype.card V) + 1) * pathStabbingNumber π (rangeSet q) ≤
        (2 * Nat.clog 2 (Fintype.card V) + 1) * (2 * graphStabbingNumber Φ (rangeSet q)) :=
      Nat.mul_le_mul_left _ hb
    calc T.visitingNumber (rangeSet q)
        ≤ (2 * Nat.clog 2 (Fintype.card V) + 1) * (2 * graphStabbingNumber Φ (rangeSet q)) :=
          ha.trans hc
      _ = (4 * Nat.clog 2 (Fintype.card V) + 2) * graphStabbingNumber Φ (rangeSet q) := by ring
  exact_mod_cast hnat

/-- Formalization-note witness: the literal Corollary 3.3 inequality
`E[ζ(T, q)] ≤ (4 ⌈log₂ n⌉ + 2) · E[σ(Φ, q)]` (`main.tex:244-245`) fails when `μ` concentrates on
the empty range `∅`. -/
theorem ubVisiting_literal_counterexample {V : Type*} [Fintype V]
    (Φ : SimpleGraph V) (T : PartitionTree V) :
    (4 * (Nat.clog 2 (Fintype.card V) : ℝ) + 2) *
        expectedStabbing (Measure.dirac (∅ : Set V)) id Φ <
      expectedVisiting (Measure.dirac (∅ : Set V)) id T := by
  classical
  unfold expectedStabbing expectedVisiting
  rw [integral_dirac, integral_dirac]
  simp only [id_eq]
  have h0 : graphStabbingNumber Φ (∅ : Set V) = 0 := by
    rw [graphStabbingNumber_eq Φ (∅ : Set V)]
    have hemp : Φ.edgeFinset.filter (fun e => edgeStabbed (∅ : Set V) e) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => simp [edgeStabbed_mk]
    simp [hemp]
  rw [h0, Nat.cast_zero, mul_zero]
  have h1 : (1 : ℝ) ≤ (T.visitingNumber (∅ : Set V) : ℝ) := by
    exact_mod_cast T.one_le_visitingNumber ∅
  linarith

end Papers.arxiv_2502_13653
