module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Combinatorics, Inclusion Probabilities, and Canonical Embeddings

This module establishes the combinatorial identities on `ℳ_{U, d}` and `Ω^{U, m}` used in
Sections 2–4 of *Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* (`arXiv:2503.23404`):

* Exact edge counts, incident-vertex cardinalities `|N(S)| = 2 |S|`, matching recurrences
  `(m + 1) |ℳ_{U, m+1}| = \binom{|U|}{2} |ℳ_{U \setminus e, m}|`, and labeled matching counts
  `|Ω^{U, m}| = 2^m |ℳ_{U, m}|`.
* Exact evaluation of `Ψ(n, m, d)` as the probability that a fixed matching of size `d` is
  contained in a uniformly random matching of size `m`, multiplicativity
  `Ψ(n, m, s) Ψ(n - 2s, m - s, d - s) = Ψ(n, m, d)`, and the perfect-matching identity
  `Ψ(n, m, d) |ℳ_{Fin (2d), d}| = \binom{m}{d} / \binom{n}{2d}`.
* The canonical embedding `𝔮 : Ω^{U, m}_{\setminus S} × (S → Bool) ↪ Ω^{U, m}`
  (`global_hypercontractivity.tex:60-66`, `def:embedding`) and restricted-space cardinality
  `|Ω_z| = 2^{-|supp(z)|} Ψ(|U|, m, |supp(z)|) |Ω^{U, m}|`.
* Proposition 4.13 (`global_hypercontractivity.tex:244-273`, `prop:approximate-product`):
  approximate product scaling of `Ψ(n, m, s)` against `p = Ψ(n, m, d)^{1/d}`.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Edge Maps, Lifting, and Incident Vertices -/

section EdgeMaps

variable {U V : Type*}

private theorem sym2_ext_toFinset [DecidableEq U] {e₁ e₂ : Sym2 U}
    (h : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  ext u
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]

/-- Transport an undirected edge along an equivalence of vertex types. -/
def edgeEquiv (e : U ≃ V) : Edge U ≃ Edge V where
  toFun x := ⟨Sym2.map e x.1, by
    rcases x with ⟨x', hx'⟩
    induction x' using Sym2.ind with
    | _ u v =>
      change ¬(s(e u, e v)).IsDiag
      rw [Sym2.mk_isDiag_iff] at hx' ⊢
      exact fun h => hx' (e.injective h)⟩
  invFun y := ⟨Sym2.map e.symm y.1, by
    rcases y with ⟨y', hy'⟩
    induction y' using Sym2.ind with
    | _ u v =>
      change ¬(s(e.symm u, e.symm v)).IsDiag
      rw [Sym2.mk_isDiag_iff] at hy' ⊢
      exact fun h => hy' (e.symm.injective h)⟩
  left_inv x := Subtype.ext (by
    rcases x with ⟨x', _⟩
    induction x' using Sym2.ind with
    | _ u v =>
      change s(e.symm (e u), e.symm (e v)) = s(u, v)
      simp)
  right_inv y := Subtype.ext (by
    rcases y with ⟨y', _⟩
    induction y' using Sym2.ind with
    | _ u v =>
      change s(e (e.symm u), e (e.symm v)) = s(u, v)
      simp)

/-- Lifting an edge on a subtype `P : U → Prop` to `Edge U`. -/
def liftEdge {P : U → Prop} (e : Edge {u : U // P u}) : Edge U :=
  ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ a b =>
      change ¬(s(a.1, b.1)).IsDiag
      rw [Sym2.mk_isDiag_iff] at hx ⊢
      exact fun h => hx (Subtype.ext h)⟩

theorem liftEdge_injective {P : U → Prop} : Function.Injective (liftEdge (P := P)) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have h1 : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 := congrArg Subtype.val h
  exact Sym2.map.injective Subtype.val_injective h1

/-- Embedding `liftEdge` as a `Function.Embedding`. -/
def liftEdgeEmb (P : U → Prop) : Edge {u : U // P u} ↪ Edge U :=
  ⟨liftEdge, liftEdge_injective⟩

@[simp] theorem liftEdgeEmb_apply {P : U → Prop} (e : Edge {u : U // P u}) :
    liftEdgeEmb P e = liftEdge e := by
  rfl

theorem liftEdge_mk {P : U → Prop} {a b : {u : U // P u}} (h : ¬(s(a, b)).IsDiag) :
    (liftEdge ⟨s(a, b), h⟩).1 = s(a.1, b.1) := by
  rfl

theorem mem_liftEdge_iff {P : U → Prop} (e : Edge {u : U // P u}) (u : U) :
    u ∈ (liftEdge e).1 ↔ ∃ hu : P u, ⟨u, hu⟩ ∈ e.1 := by
  rcases e with ⟨x, _⟩
  induction x using Sym2.ind with
  | _ a b =>
    change u ∈ s(a.1, b.1) ↔ ∃ hu : P u, ⟨u, hu⟩ ∈ s(a, b)
    simp only [Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a.2, Or.inl rfl⟩
      · exact ⟨b.2, Or.inr rfl⟩
    · rintro ⟨hu, h | h⟩
      · left; exact congrArg Subtype.val h
      · right; exact congrArg Subtype.val h

/-- Restricting an edge of `U` whose endpoints satisfy `P` back to `Edge {u // P u}`. -/
noncomputable def unliftEdge [DecidableEq U] {P : U → Prop} (e : Edge U) (h : ∀ u ∈ e.1, P u) :
    Edge {u : U // P u} :=
  have h2 : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
  have hp : ∃ x y, x ≠ y ∧ e.1.toFinset = {x, y} := Finset.card_eq_two.mp h2
  have hu : hp.choose ∈ e.1 := by
    rw [← Sym2.mem_toFinset]
    exact (Finset.ext_iff.mp hp.choose_spec.choose_spec.2 _).mpr (mem_insert_self _ _)
  have hv : hp.choose_spec.choose ∈ e.1 := by
    rw [← Sym2.mem_toFinset]
    exact (Finset.ext_iff.mp hp.choose_spec.choose_spec.2 _).mpr
      (mem_insert_of_mem (mem_singleton_self _))
  ⟨s(⟨hp.choose, h _ hu⟩, ⟨hp.choose_spec.choose, h _ hv⟩), by
    rw [Sym2.mk_isDiag_iff]
    intro heq
    exact hp.choose_spec.choose_spec.1 (congrArg Subtype.val heq)⟩

theorem liftEdge_unliftEdge [DecidableEq U] {P : U → Prop} (e : Edge U) (h : ∀ u ∈ e.1, P u) :
    liftEdge (unliftEdge e h) = e := by
  apply Subtype.ext
  apply sym2_ext_toFinset
  have h2 : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
  have hp : ∃ x y, x ≠ y ∧ e.1.toFinset = {x, y} := Finset.card_eq_two.mp h2
  change (s(hp.choose, hp.choose_spec.choose)).toFinset = e.1.toFinset
  rw [Sym2.toFinset_mk_eq, ← hp.choose_spec.choose_spec.2]

theorem mem_edgeEquiv_iff (e : U ≃ V) (x : Edge U) (v : V) :
    v ∈ (edgeEquiv e x).1 ↔ e.symm v ∈ x.1 := by
  rcases x with ⟨x', _⟩
  induction x' using Sym2.ind with
  | _ a b =>
    change v ∈ s(e a, e b) ↔ e.symm v ∈ s(a, b)
    simp only [Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h)
      · left; exact e.symm_apply_eq.mp h
      · right; exact e.symm_apply_eq.mp h

theorem edgeEquiv_symm_eq (e : U ≃ V) : (edgeEquiv e).symm = edgeEquiv e.symm := by
  ext x
  rcases x with ⟨x', _⟩
  induction x' using Sym2.ind with
  | _ a b => rfl

theorem edgeEquiv_mk (e : U ≃ V) {a b : U} (h : ¬(s(a, b)).IsDiag) :
    (edgeEquiv e ⟨s(a, b), h⟩).1 = s(e a, e b) := by
  rfl

end EdgeMaps

section EdgeCounting

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Bijection between `Edge U` and 2-element subsets of `U`. -/
noncomputable def edgeEquivPowersetCardTwo :
    Edge U ≃ {s : Finset U // s ∈ powersetCard 2 (univ : Finset U)} where
  toFun e :=
    ⟨e.1.toFinset,
      mem_powersetCard.mpr ⟨subset_univ _, Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩⟩
  invFun s :=
    have h2 : s.1.card = 2 := (mem_powersetCard.mp s.2).2
    let h := Finset.card_eq_two.mp h2
    ⟨s(h.choose, h.choose_spec.choose), by
      rw [Sym2.mk_isDiag_iff]
      exact h.choose_spec.choose_spec.1⟩
  left_inv e := by
    apply Subtype.ext
    apply sym2_ext_toFinset
    have h2 : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
    have hspec := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
    rw [Sym2.toFinset_mk_eq, ← hspec.2]
  right_inv s := by
    apply Subtype.ext
    have h2 : s.1.card = 2 := (mem_powersetCard.mp s.2).2
    have hspec := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
    simp only [Sym2.toFinset_mk_eq, ← hspec.2]

end EdgeCounting

/-- The number of non-loop undirected edges on `U` is `|U|.choose 2`. -/
theorem card_edge (U : Type*) [Fintype U] [DecidableEq U] :
    Fintype.card (Edge U) = (Fintype.card U).choose 2 := by
  rw [Fintype.card_congr (edgeEquivPowersetCardTwo (U := U)), Fintype.card_coe,
    card_powersetCard, card_univ]

section EdgeCounting

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The vertices of a single non-loop edge have cardinality 2. -/
theorem card_filter_mem_edge (e : Edge U) :
    (univ.filter fun u : U => u ∈ e.1).card = 2 := by
  have h : (univ.filter fun u : U => u ∈ e.1) = e.1.toFinset := by
    ext u
    simp [Sym2.mem_toFinset]
  rw [h]
  exact Sym2.card_toFinset_of_not_isDiag e.1 e.2

/-- Every matching `S` on `U` has `|N(S)| = 2 |S|`. -/
theorem card_incidentVertices {S : Finset (Edge U)} (hS : IsMatching S) :
    (incidentVertices S).card = 2 * S.card := by
  have hbi : incidentVertices S = S.biUnion (fun e => e.1.toFinset) := by
    ext u
    simp [mem_incidentVertices, Sym2.mem_toFinset]
  rw [hbi, card_biUnion]
  · calc ∑ e ∈ S, e.1.toFinset.card
        = ∑ _e ∈ S, 2 := sum_congr rfl fun e _ => Sym2.card_toFinset_of_not_isDiag e.1 e.2
      _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro e₁ h₁ e₂ h₂ hne
    change Disjoint e₁.1.toFinset e₂.1.toFinset
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hS e₁ h₁ e₂ h₂ hne u (Sym2.mem_toFinset.mp hu₁) (Sym2.mem_toFinset.mp hu₂)

end EdgeCounting

/-- Every matching `S` on `U` satisfies `2 * |S| ≤ |U|`. -/
theorem two_mul_card_le_of_isMatching {U : Type*} [Fintype U] {S : Finset (Edge U)}
    (hS : IsMatching S) : 2 * S.card ≤ Fintype.card U := by
  classical
  rw [← card_incidentVertices hS]
  exact card_le_univ _

section EdgeCounting

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The number of vertices outside `N(S)` for a matching `S` is `|U| - 2 * |S|`. -/
theorem card_compl_incidentVertices {S : Finset (Edge U)} (hS : IsMatching S) :
    Fintype.card {u : U // u ∉ incidentVertices S} = Fintype.card U - 2 * S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, card_incidentVertices hS]

/-- Transporting matchings along an equivalence of vertex types preserves cardinality. -/
theorem card_matchings_congr (e : U ≃ V) (d : ℕ) :
    (matchings U d).card = (matchings V d).card := by
  refine Finset.card_bij (fun S _ => S.map (edgeEquiv e).toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_matchings] at hS ⊢
    refine ⟨?_, by rw [card_map, hS.2]⟩
    intro f₁ hf₁ f₂ hf₂ hne v hv₁ hv₂
    rcases mem_map.mp hf₁ with ⟨e₁, he₁, rfl⟩
    rcases mem_map.mp hf₂ with ⟨e₂, he₂, rfl⟩
    exact hS.1 e₁ he₁ e₂ he₂ (fun h => hne (by subst h; rfl)) (e.symm v)
      ((mem_edgeEquiv_iff e e₁ v).mp hv₁) ((mem_edgeEquiv_iff e e₂ v).mp hv₂)
  · intro S₁ _ S₂ _ h
    ext x
    have := Finset.ext_iff.mp h (edgeEquiv e x)
    simpa only [mem_map, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right] using this
  · intro T hT
    refine ⟨T.map (edgeEquiv e.symm).toEmbedding, ?_, ?_⟩
    · rw [mem_matchings] at hT ⊢
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro f₁ hf₁ f₂ hf₂ hne u hu₁ hu₂
      rcases mem_map.mp hf₁ with ⟨e₁, he₁, rfl⟩
      rcases mem_map.mp hf₂ with ⟨e₂, he₂, rfl⟩
      exact hT.1 e₁ he₁ e₂ he₂ (fun h => hne (by subst h; rfl)) (e u)
        ((mem_edgeEquiv_iff e.symm e₁ u).mp hu₁) ((mem_edgeEquiv_iff e.symm e₂ u).mp hu₂)
    · ext y
      simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        have hcomp : edgeEquiv e (edgeEquiv e.symm y') = y' := by
          apply Subtype.ext
          rcases y' with ⟨x', _⟩
          induction x' using Sym2.ind with
          | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp
        rwa [hcomp]
      · intro hy
        refine ⟨edgeEquiv e.symm y, ⟨y, hy, rfl⟩, ?_⟩
        apply Subtype.ext
        rcases y with ⟨x', _⟩
        induction x' using Sym2.ind with
        | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp

end EdgeCounting

/-- Matching count depends only on the cardinality of the vertex set. -/
theorem card_matchings_eq_fin (U : Type*) [Fintype U] [DecidableEq U] (d : ℕ) :
    (matchings U d).card = (matchings (Fin (Fintype.card U)) d).card :=
  card_matchings_congr (Fintype.equivFin U) d

section EdgeCounting

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- For a fixed matching `S` of size `d ≤ m`, the matchings of size `m` containing `S` are in
bijection with matchings of size `m - d` on `U \ N(S)`. -/
theorem card_matchings_filter_supset {d m : ℕ} {S : Finset (Edge U)}
    (hS : S ∈ matchings U d) (hdm : d ≤ m) :
    ((matchings U m).filter fun M => S ⊆ M).card =
      (matchings {u : U // u ∉ incidentVertices S} (m - d)).card := by
  classical
  rw [mem_matchings] at hS
  symm
  refine Finset.card_bij
    (fun T _ => S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) ?_ ?_ ?_
  · intro T hT
    rw [mem_matchings] at hT
    have hdisj : Disjoint S (T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
      rw [Finset.disjoint_left]
      intro e heS heT
      rcases mem_map.mp heT with ⟨e', _, rfl⟩
      rcases e' with ⟨x', hx'⟩
      induction x' using Sym2.ind with
      | _ a b =>
        have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by
          change a.1 ∈ s(a.1, b.1); simp
        exact a.2 (mem_incidentVertices.mpr ⟨_, heS, ha⟩)
    rw [mem_filter, mem_matchings]
    refine ⟨⟨?_, ?_⟩, subset_union_left⟩
    · intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
      rcases mem_union.mp h₁ with h₁S | h₁T <;> rcases mem_union.mp h₂ with h₂S | h₂T
      · exact hS.1 e₁ h₁S e₂ h₂S hne u hu₁ hu₂
      · rcases mem_map.mp h₂T with ⟨e₂', _, rfl⟩
        obtain ⟨hu, _⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
        exact hu (mem_incidentVertices.mpr ⟨e₁, h₁S, hu₁⟩)
      · rcases mem_map.mp h₁T with ⟨e₁', _, rfl⟩
        obtain ⟨hu, _⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
        exact hu (mem_incidentVertices.mpr ⟨e₂, h₂S, hu₂⟩)
      · rcases mem_map.mp h₁T with ⟨e₁', he₁', rfl⟩
        rcases mem_map.mp h₂T with ⟨e₂', he₂', rfl⟩
        obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
        obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
        exact hT.1 e₁' he₁' e₂' he₂' (fun h => hne (by subst h; rfl)) ⟨u, hu⟩ hu₁' hu₂'
    · rw [card_union_of_disjoint hdisj, hS.2, card_map, hT.2, Nat.add_sub_of_le hdm]
  · intro T₁ _ T₂ _ hEq
    have hdisj (T : Finset (Edge {u : U // u ∉ incidentVertices S})) :
        Disjoint S (T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
      rw [Finset.disjoint_left]
      intro e heS heT
      rcases mem_map.mp heT with ⟨e', _, rfl⟩
      rcases e' with ⟨x', hx'⟩
      induction x' using Sym2.ind with
      | _ a b =>
        have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by
          change a.1 ∈ s(a.1, b.1); simp
        exact a.2 (mem_incidentVertices.mpr ⟨_, heS, ha⟩)
    have hmap : T₁.map (liftEdgeEmb fun u => u ∉ incidentVertices S) =
        T₂.map (liftEdgeEmb fun u => u ∉ incidentVertices S) := by
      have h1 := congrArg (· \ S) hEq
      simpa only [union_sdiff_cancel_left (hdisj T₁), union_sdiff_cancel_left (hdisj T₂)] using h1
    ext e'
    have := Finset.ext_iff.mp hmap (liftEdge e')
    simpa only [mem_map, liftEdgeEmb, Function.Embedding.coeFn_mk, liftEdge_injective.eq_iff,
      exists_eq_right] using this
  · intro M hM
    rw [mem_filter, mem_matchings] at hM
    rcases hM with ⟨⟨hMatch, hMcard⟩, hSM⟩
    let T : Finset (Edge {u : U // u ∉ incidentVertices S}) :=
      univ.filter fun e' => liftEdge e' ∈ M \ S
    have hTmap : T.map (liftEdgeEmb fun u => u ∉ incidentVertices S) = M \ S := by
      ext e
      simp only [mem_map, mem_filter, mem_univ, true_and, liftEdgeEmb,
        Function.Embedding.coeFn_mk, T]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro he
        have hP : ∀ u ∈ e.1, u ∉ incidentVertices S := by
          intro u hu hinc
          obtain ⟨f, hfS, huf⟩ := mem_incidentVertices.mp hinc
          have hne : e ≠ f := fun h => (mem_sdiff.mp he).2 (h ▸ hfS)
          exact hMatch e (mem_sdiff.mp he).1 f (hSM hfS) hne u hu huf
        exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩
    refine ⟨T, ?_, ?_⟩
    · rw [mem_matchings]
      refine ⟨?_, ?_⟩
      · intro e₁' h₁ e₂' h₂ hne v hv₁ hv₂
        have h₁M : liftEdge e₁' ∈ M := (mem_sdiff.mp (mem_filter.mp h₁).2).1
        have h₂M : liftEdge e₂' ∈ M := (mem_sdiff.mp (mem_filter.mp h₂).2).1
        exact hMatch _ h₁M _ h₂M (fun h => hne (liftEdge_injective h)) v.1
          ((mem_liftEdge_iff e₁' v.1).mpr ⟨v.2, hv₁⟩)
          ((mem_liftEdge_iff e₂' v.1).mpr ⟨v.2, hv₂⟩)
      · have hc := congrArg Finset.card hTmap
        rw [card_map, card_sdiff_of_subset hSM, hMcard, hS.2] at hc
        exact hc
    · rw [hTmap, union_sdiff_of_subset hSM]

end EdgeCounting

/-- Matching count for `d = 0` is 1. -/
@[simp] theorem card_matchings_zero (U : Type*) [Fintype U] [DecidableEq U] :
    (matchings U 0).card = 1 := by
  have h : matchings U 0 = {∅} := by
    ext S
    simp only [mem_matchings, mem_singleton, card_eq_zero]
    exact ⟨fun h => h.2, fun h => by subst h; exact ⟨isMatching_empty, rfl⟩⟩
  rw [h, card_singleton]

/-- Double-counting recurrence: `(m + 1) |ℳ_{U, m+1}| = \binom{|U|}{2} |ℳ_{Fin(|U|-2), m}|`. -/
theorem mul_card_matchings_succ (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ) :
    (m + 1) * (matchings U (m + 1)).card =
      (Fintype.card U).choose 2 * (matchings (Fin (Fintype.card U - 2)) m).card := by
  have hleft : ∑ M ∈ matchings U (m + 1), M.card = (m + 1) * (matchings U (m + 1)).card := by
    rw [sum_congr rfl fun M hM => (mem_matchings.mp hM).2, sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ M ∈ matchings U (m + 1), M.card =
      ∑ e : Edge U, ((matchings U (m + 1)).filter fun M => e ∈ M).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    rw [sum_ite_mem, univ_inter]
  have hsingle (e : Edge U) :
      ((matchings U (m + 1)).filter fun M => e ∈ M).card =
        (matchings (Fin (Fintype.card U - 2)) m).card := by
    have hfilt : ((matchings U (m + 1)).filter fun M => e ∈ M) =
        ((matchings U (m + 1)).filter fun M => ({e} : Finset (Edge U)) ⊆ M) := by
      ext M; simp
    have hs1 : ({e} : Finset (Edge U)) ∈ matchings U 1 := by
      rw [mem_matchings]
      refine ⟨fun e₁ h₁ e₂ h₂ hne => absurd (by
        rw [mem_singleton.mp h₁, mem_singleton.mp h₂]) hne, card_singleton e⟩
    rw [hfilt, card_matchings_filter_supset hs1 (Nat.succ_le_succ (Nat.zero_le m)),
      show m + 1 - 1 = m by omega, card_matchings_eq_fin,
      card_compl_incidentVertices (mem_matchings.mp hs1).1, card_singleton, mul_one]
  rw [← hleft, hswap, sum_congr rfl fun e _ => hsingle e, sum_const, card_univ,
    card_edge U, smul_eq_mul]

/-- If `2 * m ≤ |U|`, then `ℳ_{U, m}` is nonempty (has positive cardinality). -/
theorem card_matchings_pos {n m : ℕ} (h : 2 * m ≤ n) :
    0 < (matchings (Fin n) m).card := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hrec := mul_card_matchings_succ (Fin n) m
    rw [Fintype.card_fin] at hrec
    have hchoose : 0 < n.choose 2 := Nat.choose_pos (by omega)
    have hprev : 0 < (matchings (Fin (n - 2)) m).card := ih (by omega)
    have hprod : 0 < (m + 1) * (matchings (Fin n) (m + 1)).card := by
      rw [hrec]; exact Nat.mul_pos hchoose hprev
    exact Nat.pos_of_mul_pos_left hprod

theorem card_matchings_pos_of_le (U : Type*) [Fintype U] [DecidableEq U] {m : ℕ}
    (h : 2 * m ≤ Fintype.card U) : 0 < (matchings U m).card := by
  rw [card_matchings_eq_fin]
  exact card_matchings_pos h

/-- `Ψ(n, m, d)` is positive whenever `d ≤ m` and `2 * m ≤ n`. -/
theorem psi_pos {n m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ n) : 0 < psi n m d := by
  induction d generalizing n m with
  | zero => simp [psi_zero]
  | succ d ih =>
    rw [psi_succ]
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hc : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
    exact mul_pos (div_pos hm hc) (ih (by omega) (by omega))

/-- `Ψ(n, m, d)` equals the exact ratio `|ℳ_{Fin(n-2d), m-d}| / |ℳ_{Fin n, m}|`. -/
theorem psi_eq_card_matchings_div {n m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ n) :
    psi n m d = ((matchings (Fin (n - 2 * d)) (m - d)).card : ℝ) /
      ((matchings (Fin n) m).card : ℝ) := by
  induction d generalizing n m with
  | zero =>
    have hpos : ((matchings (Fin n) m).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_matchings_pos hmn).ne'
    rw [psi_zero, Nat.mul_zero, Nat.sub_zero, Nat.sub_zero, div_self hpos]
  | succ d ih =>
    rw [psi_succ, ih (by omega) (by omega)]
    have hm : m = (m - 1) + 1 := by omega
    have hrec := mul_card_matchings_succ (Fin n) (m - 1)
    rw [Fintype.card_fin, ← hm] at hrec
    have hrecR : (m : ℝ) * ((matchings (Fin n) m).card : ℝ) =
        ((n.choose 2 : ℕ) : ℝ) * ((matchings (Fin (n - 2)) (m - 1)).card : ℝ) := by
      exact_mod_cast hrec
    have hsub : n - 2 - 2 * d = n - 2 * (d + 1) := by omega
    have hm1 : m - 1 - d = m - (d + 1) := by omega
    rw [hsub, hm1]
    set a := ((n.choose 2 : ℕ) : ℝ)
    set b := ((matchings (Fin n) m).card : ℝ)
    set c := ((matchings (Fin (n - 2)) (m - 1)).card : ℝ)
    set r := ((matchings (Fin (n - 2 * (d + 1))) (m - (d + 1))).card : ℝ)
    have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (show 2 ≤ n by omega)).ne'
    have hb : b ≠ 0 := Nat.cast_ne_zero.mpr (card_matchings_pos hmn).ne'
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (card_matchings_pos (by omega)).ne'
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero ha hc) hb]
    calc (m : ℝ) * r * b = ((m : ℝ) * b) * r := by ring
      _ = (a * c) * r := by rw [hrecR]
      _ = r * (a * c) := by ring

/-- Probability that a fixed matching `S` of size `d` is contained in a uniform matching of
size `m` equals `Ψ(|U|, m, d)`. -/
theorem card_matchings_filter_supset_div {U : Type*} [Fintype U] [DecidableEq U]
    {d m : ℕ} {S : Finset (Edge U)} (hS : S ∈ matchings U d) (hdm : d ≤ m)
    (hmn : 2 * m ≤ Fintype.card U) :
    (((matchings U m).filter fun M => S ⊆ M).card : ℝ) / ((matchings U m).card : ℝ) =
      psi (Fintype.card U) m d := by
  rw [card_matchings_filter_supset hS hdm, card_matchings_eq_fin, card_matchings_eq_fin U m,
    card_compl_incidentVertices (mem_matchings.mp hS).1, (mem_matchings.mp hS).2,
    psi_eq_card_matchings_div hdm hmn]

/-- Multiplicativity of `Ψ`: `Ψ(n, m, s) * Ψ(n - 2s, m - s, d - s) = Ψ(n, m, d)`. -/
theorem psi_mul_psi {n m s d : ℕ} (hsd : s ≤ d) (hdm : d ≤ m) (hmn : 2 * m ≤ n) :
    psi n m s * psi (n - 2 * s) (m - s) (d - s) = psi n m d := by
  rw [psi_eq_card_matchings_div (hsd.trans hdm) hmn,
    psi_eq_card_matchings_div (by omega) (by omega),
    psi_eq_card_matchings_div hdm hmn]
  have h1 : n - 2 * s - 2 * (d - s) = n - 2 * d := by omega
  have h2 : m - s - (d - s) = m - d := by omega
  rw [h1, h2]
  have hpos : ((matchings (Fin (n - 2 * s)) (m - s)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_matchings_pos (by omega)).ne'
  field_simp

/-- Perfect-matching identity: `Ψ(n, m, d) * |ℳ_{Fin (2d), d}| = \binom{m}{d} / \binom{n}{2d}`
(`global_hypercontractivity.tex:440-441`). -/
theorem psi_mul_card_perfectMatchings {n m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ n) :
    psi n m d * ((matchings (Fin (2 * d)) d).card : ℝ) =
      ((m.choose d : ℕ) : ℝ) / ((n.choose (2 * d) : ℕ) : ℝ) := by
  induction d generalizing n m with
  | zero => simp [psi_zero]
  | succ d ih =>
    rw [psi_succ]
    have hperf := mul_card_matchings_succ (Fin (2 * (d + 1))) d
    rw [Fintype.card_fin, show 2 * (d + 1) - 2 = 2 * d by omega] at hperf
    have hchoose2d : (2 * (d + 1)).choose 2 = (2 * d + 1) * (d + 1) := by
      have h := Nat.choose_two_right (2 * (d + 1))
      rw [h]
      have : 2 * (d + 1) * (2 * (d + 1) - 1) = 2 * ((2 * d + 1) * (d + 1)) := by
        rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hchoose2d] at hperf
    have hperf' : (matchings (Fin (2 * (d + 1))) (d + 1)).card =
        (2 * d + 1) * (matchings (Fin (2 * d)) d).card := by
      have : (d + 1) * (matchings (Fin (2 * (d + 1))) (d + 1)).card =
          (d + 1) * ((2 * d + 1) * (matchings (Fin (2 * d)) d).card) := by
        rw [hperf]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) this
    have hperfR : ((matchings (Fin (2 * (d + 1))) (d + 1)).card : ℝ) =
        (2 * (d : ℝ) + 1) * ((matchings (Fin (2 * d)) d).card : ℝ) := by
      exact_mod_cast hperf'
    rw [hperfR, show ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) * psi (n - 2) (m - 1) d *
        ((2 * (d : ℝ) + 1) * ((matchings (Fin (2 * d)) d).card : ℝ)) =
        ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) * (2 * (d : ℝ) + 1) *
          (psi (n - 2) (m - 1) d * ((matchings (Fin (2 * d)) d).card : ℝ)) by ring,
      ih (by omega) (by omega)]
    have hm_succ : (d + 1) * m.choose (d + 1) = m * (m - 1).choose d := by
      have h := Nat.add_one_mul_choose_eq (m - 1) d
      rw [show m - 1 + 1 = m by omega] at h
      linarith
    have hn_succ1 : (2 * d + 2) * n.choose (2 * d + 2) = n * (n - 1).choose (2 * d + 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (2 * d + 1)
      rw [show n - 1 + 1 = n by omega] at h
      linarith
    have hn_succ2 : (2 * d + 1) * (n - 1).choose (2 * d + 1) =
        (n - 1) * (n - 2).choose (2 * d) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (2 * d)
      rw [show n - 2 + 1 = n - 1 by omega] at h
      linarith
    have hn2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hn_comb : (2 * d + 1) * (d + 1) * n.choose (2 * (d + 1)) =
        n.choose 2 * (n - 2).choose (2 * d) := by
      have hmul : 2 * ((2 * d + 1) * (d + 1) * n.choose (2 * (d + 1))) =
          2 * (n.choose 2 * (n - 2).choose (2 * d)) := by
        have hstep1 : 2 * ((2 * d + 1) * (d + 1) * n.choose (2 * (d + 1))) =
            (2 * d + 1) * ((2 * d + 2) * n.choose (2 * d + 2)) := by
          rw [show 2 * (d + 1) = 2 * d + 2 by omega]; ring
        calc 2 * ((2 * d + 1) * (d + 1) * n.choose (2 * (d + 1)))
            = (2 * d + 1) * ((2 * d + 2) * n.choose (2 * d + 2)) := hstep1
          _ = (2 * d + 1) * (n * (n - 1).choose (2 * d + 1)) := by rw [hn_succ1]
          _ = n * ((2 * d + 1) * (n - 1).choose (2 * d + 1)) := by ring
          _ = n * ((n - 1) * (n - 2).choose (2 * d)) := by rw [hn_succ2]
          _ = (n * (n - 1)) * (n - 2).choose (2 * d) := by ring
          _ = (2 * n.choose 2) * (n - 2).choose (2 * d) := by rw [← hn2]
          _ = 2 * (n.choose 2 * (n - 2).choose (2 * d)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
    have hm_succR : ((d : ℝ) + 1) * (m.choose (d + 1) : ℝ) =
        (m : ℝ) * ((m - 1).choose d : ℝ) := by exact_mod_cast hm_succ
    have hn_combR : (2 * (d : ℝ) + 1) * ((d : ℝ) + 1) * (n.choose (2 * (d + 1)) : ℝ) =
        ((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose (2 * d) : ℕ) : ℝ) := by
      exact_mod_cast hn_comb
    have hne1 : ((n.choose 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (show 2 ≤ n by omega)).ne'
    have hne2 : (((n - 2).choose (2 * d) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (show 2 * d ≤ n - 2 by omega)).ne'
    have hne3 : ((n.choose (2 * (d + 1)) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (show 2 * (d + 1) ≤ n by omega)).ne'
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    have hgoal : (m : ℝ) * (2 * (d : ℝ) + 1) * ((m - 1).choose d : ℝ) *
        (n.choose (2 * (d + 1)) : ℝ) * ((d : ℝ) + 1) =
        ((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose (2 * d) : ℕ) : ℝ) *
          (m.choose (d + 1) : ℝ) * ((d : ℝ) + 1) := by
      calc (m : ℝ) * (2 * (d : ℝ) + 1) * ((m - 1).choose d : ℝ) *
              (n.choose (2 * (d + 1)) : ℝ) * ((d : ℝ) + 1)
          = ((m : ℝ) * ((m - 1).choose d : ℝ)) *
              ((2 * (d : ℝ) + 1) * ((d : ℝ) + 1) * (n.choose (2 * (d + 1)) : ℝ)) := by ring
        _ = (((d : ℝ) + 1) * (m.choose (d + 1) : ℝ)) *
              (((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose (2 * d) : ℕ) : ℝ)) := by
            rw [hm_succR, hn_combR]
        _ = ((n.choose 2 : ℕ) : ℝ) * (((n - 2).choose (2 * d) : ℕ) : ℝ) *
              (m.choose (d + 1) : ℝ) * ((d : ℝ) + 1) := by ring
    exact mul_right_cancel₀ hd1 hgoal

/-! ### Labeled Matching Counts, Canonical Embeddings, and Restricted Spaces -/

section Embeddings

private theorem ofBool_beq_neg (l : EdgeLabel) (hl : l ≠ .zero) :
    EdgeLabel.ofBool (l == .neg) = l := by
  cases l
  · rfl
  · exact absurd rfl hl
  · rfl

private theorem beq_neg_ofBool (b : Bool) : (EdgeLabel.ofBool b == .neg) = b := by
  cases b <;> rfl

/-- Bijection between `Ω^{U, m}` and pairs `(M, σ)` where `M ∈ ℳ_{U, m}` and `σ : M → Bool`. -/
noncomputable def labeledMatchingEquiv (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ) :
    LabeledMatching U m ≃ Σ M : {M : Finset (Edge U) // M ∈ matchings U m}, (M.1 → Bool) :=
  (Equiv.ofBijective
    (fun p : Σ M : {M : Finset (Edge U) // M ∈ matchings U m}, (M.1 → Bool) =>
      ({ toFun := fun e => if h : e ∈ p.1.1 then EdgeLabel.ofBool (p.2 ⟨e, h⟩) else .zero
         isMatching_supp := by
           have hsupp : supp (fun e => if h : e ∈ p.1.1 then EdgeLabel.ofBool (p.2 ⟨e, h⟩)
               else .zero) = p.1.1 := by
             ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
           rw [hsupp]
           exact (mem_matchings.mp p.1.2).1
         card_supp := by
           have hsupp : supp (fun e => if h : e ∈ p.1.1 then EdgeLabel.ofBool (p.2 ⟨e, h⟩)
               else .zero) = p.1.1 := by
             ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
           rw [hsupp]
           exact (mem_matchings.mp p.1.2).2 } : LabeledMatching U m))
    ⟨by
      rintro ⟨⟨M₁, hM₁⟩, σ₁⟩ ⟨⟨M₂, hM₂⟩, σ₂⟩ h
      have hfun := congrArg LabeledMatching.toFun h
      have hM : M₁ = M₂ := by
        ext e
        have he := congrFun hfun e
        constructor
        · intro h1
          by_contra h2
          simp only [dite_eq_left h1, dite_eq_right h2] at he
          exact EdgeLabel.ofBool_ne_zero _ he
        · intro h2
          by_contra h1
          simp only [dite_eq_right h1, dite_eq_left h2] at he
          exact EdgeLabel.ofBool_ne_zero _ he.symm
      subst hM
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext e
      have he := congrFun hfun e.1
      simp only [dite_eq_left e.2] at he
      have hbeq := congrArg (· == .neg) he
      simpa only [beq_neg_ofBool] using hbeq, by
      intro y
      refine ⟨⟨⟨supp y.toFun, mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩⟩,
        fun e => y.toFun e.1 == .neg⟩, ?_⟩
      ext e
      simp only
      split_ifs with h
      · exact ofBool_beq_neg _ (mem_supp.mp h)
      · by_contra hne
        exact h (mem_supp.mpr (Ne.symm hne))⟩).symm

/-- Exact cardinality of `Ω^{U, m}`: `|Ω^{U, m}| = 2^m * |ℳ_{U, m}|`. -/
theorem card_labeledMatching (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ) :
    Fintype.card (LabeledMatching U m) = 2 ^ m * (matchings U m).card := by
  rw [Fintype.card_congr (labeledMatchingEquiv U m), Fintype.card_sigma]
  have hterm (M : {M : Finset (Edge U) // M ∈ matchings U m}) :
      Fintype.card (M.1 → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, (mem_matchings.mp M.2).2]
  simp only [hterm, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

theorem nonempty_labeledMatching_of_le (U : Type*) [Fintype U] [DecidableEq U] {m : ℕ}
    (h : 2 * m ≤ Fintype.card U) : Nonempty (LabeledMatching U m) := by
  rw [← Fintype.card_pos_iff, card_labeledMatching]
  exact Nat.mul_pos (pow_pos (by norm_num) m) (card_matchings_pos_of_le U h)

/-- The restricted domain `Ω^{U, m}_{\setminus S} = Ω^{U \setminus N(S), m - |S|}`
(`global_hypercontractivity.tex:65`). -/
abbrev RestrictedMatching (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ)
    (S : Finset (Edge U)) : Type _ :=
  LabeledMatching {u : U // u ∉ incidentVertices S} (m - S.card)

variable {U : Type*} [Fintype U] [DecidableEq U]

private theorem supp_embedFun {m : ℕ} {S : Finset (Edge U)}
    (y : RestrictedMatching U m S) (z : S → Bool) :
    supp (fun e =>
        if h1 : e ∈ S then EdgeLabel.ofBool (z ⟨e, h1⟩)
        else if h2 : ∀ u ∈ e.1, u ∉ incidentVertices S then y.toFun (unliftEdge e h2)
        else .zero) =
      S ∪ (supp y.toFun).map (liftEdgeEmb fun u => u ∉ incidentVertices S) := by
  ext e
  simp only [mem_supp, mem_union, mem_map, liftEdgeEmb, Function.Embedding.coeFn_mk]
  split_ifs with h1 h2
  · simp only [h1, true_or, iff_true]
    exact EdgeLabel.ofBool_ne_zero _
  · simp only [h1, false_or]
    constructor
    · intro hy
      exact ⟨unliftEdge e h2, hy, liftEdge_unliftEdge e h2⟩
    · rintro ⟨e', he', rfl⟩
      have : unliftEdge (liftEdge e') h2 = e' :=
        liftEdge_injective (liftEdge_unliftEdge (liftEdge e') h2)
      rwa [this]
  · simp only [h1, false_or, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro e' _ heq
    apply h2
    intro u hu
    rw [← heq] at hu
    exact ((mem_liftEdge_iff e' u).mp hu).1

/-- The canonical embedding `𝔮 : Ω^{U, m}_{\setminus S} × (S → Bool) ↪ Ω^{U, m}`
(`global_hypercontractivity.tex:60-66`, `def:embedding`), where `z e = false` gives `+1` and
`z e = true` gives `-1`. -/
noncomputable def embedMatching {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (y : RestrictedMatching U m S) (z : S → Bool) : LabeledMatching U m where
  toFun e :=
    if h1 : e ∈ S then
      EdgeLabel.ofBool (z ⟨e, h1⟩)
    else if h2 : ∀ u ∈ e.1, u ∉ incidentVertices S then
      y.toFun (unliftEdge e h2)
    else .zero
  isMatching_supp := by
    rw [supp_embedFun y z]
    intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
    rcases mem_union.mp h₁ with h₁S | h₁T <;> rcases mem_union.mp h₂ with h₂S | h₂T
    · exact hS e₁ h₁S e₂ h₂S hne u hu₁ hu₂
    · rcases mem_map.mp h₂T with ⟨e₂', _, rfl⟩
      exact ((mem_liftEdge_iff e₂' u).mp hu₂).1 (mem_incidentVertices.mpr ⟨e₁, h₁S, hu₁⟩)
    · rcases mem_map.mp h₁T with ⟨e₁', _, rfl⟩
      exact ((mem_liftEdge_iff e₁' u).mp hu₁).1 (mem_incidentVertices.mpr ⟨e₂, h₂S, hu₂⟩)
    · rcases mem_map.mp h₁T with ⟨e₁', he₁', rfl⟩
      rcases mem_map.mp h₂T with ⟨e₂', he₂', rfl⟩
      obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
      obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
      exact y.isMatching_supp e₁' he₁' e₂' he₂' (fun h => hne (by subst h; rfl)) ⟨u, hu⟩ hu₁' hu₂'
  card_supp := by
    have hdisj : Disjoint S
        ((supp y.toFun).map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
      rw [Finset.disjoint_left]
      intro e heS heT
      rcases mem_map.mp heT with ⟨e', _, rfl⟩
      rcases e' with ⟨x', hx'⟩
      induction x' using Sym2.ind with
      | _ a b =>
        have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by change a.1 ∈ s(a.1, b.1); simp
        exact a.2 (mem_incidentVertices.mpr ⟨_, heS, ha⟩)
    rw [supp_embedFun y z, card_union_of_disjoint hdisj, card_map, y.card_supp,
      Nat.add_sub_of_le hSm]

theorem embedMatching_apply_mem {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (y : RestrictedMatching U m S) (z : S → Bool) {e : Edge U} (he : e ∈ S) :
    (embedMatching hS hSm y z).toFun e = EdgeLabel.ofBool (z ⟨e, he⟩) := by
  simp [embedMatching, he]

theorem embedMatching_apply_lift {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (y : RestrictedMatching U m S) (z : S → Bool)
    (e' : Edge {u : U // u ∉ incidentVertices S}) :
    (embedMatching hS hSm y z).toFun (liftEdge e') = y.toFun e' := by
  have h1 : liftEdge e' ∉ S := by
    intro hmem
    rcases e' with ⟨x', hx'⟩
    induction x' using Sym2.ind with
    | _ a b =>
      have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by change a.1 ∈ s(a.1, b.1); simp
      exact a.2 (mem_incidentVertices.mpr ⟨_, hmem, ha⟩)
  have h2 : ∀ u ∈ (liftEdge e').1, u ∉ incidentVertices S := fun u hu =>
    ((mem_liftEdge_iff e' u).mp hu).1
  simp only [embedMatching, dite_eq_right h1, dite_eq_left h2]
  congr 1
  exact liftEdge_injective (liftEdge_unliftEdge (liftEdge e') h2)

theorem embedMatching_apply_other {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (y : RestrictedMatching U m S) (z : S → Bool) {e : Edge U}
    (h1 : e ∉ S) (h2 : ¬∀ u ∈ e.1, u ∉ incidentVertices S) :
    (embedMatching hS hSm y z).toFun e = .zero := by
  simp only [embedMatching, dite_eq_right h1, dite_eq_right h2]

theorem supp_embedMatching {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (y : RestrictedMatching U m S) (z : S → Bool) :
    supp (embedMatching hS hSm y z).toFun =
      S ∪ (supp y.toFun).map (liftEdgeEmb fun u => u ∉ incidentVertices S) :=
  supp_embedFun y z

theorem embedMatching_injective {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) :
    Function.Injective (fun p : RestrictedMatching U m S × (S → Bool) =>
      embedMatching hS hSm p.1 p.2) := by
  rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
  have hfun : (embedMatching hS hSm y₁ z₁).toFun = (embedMatching hS hSm y₂ z₂).toFun :=
    congrArg LabeledMatching.toFun h
  apply Prod.ext
  · ext e'
    have := congrFun hfun (liftEdge e')
    rwa [embedMatching_apply_lift, embedMatching_apply_lift] at this
  · funext e
    have := congrFun hfun e.1
    rw [embedMatching_apply_mem hS hSm y₁ z₁ e.2, embedMatching_apply_mem hS hSm y₂ z₂ e.2] at this
    have hbeq := congrArg (· == .neg) this
    simpa only [beq_neg_ofBool] using hbeq

/-- Bijection between `Ω^{U, m}_{\setminus S} × (S → Bool)` and `{ξ ∈ Ω^{U, m} | S ⊆ supp ξ}`. -/
noncomputable def embedMatchingEquiv {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) :
    RestrictedMatching U m S × (S → Bool) ≃
      {ξ : LabeledMatching U m // S ⊆ supp ξ.toFun} :=
  Equiv.ofBijective
    (fun p => ⟨embedMatching hS hSm p.1 p.2, by
      rw [supp_embedMatching]; exact subset_union_left⟩)
    ⟨fun p₁ p₂ h => embedMatching_injective hS hSm (congrArg Subtype.val h), by
      rintro ⟨ξ, hξ⟩
      let y : RestrictedMatching U m S :=
        { toFun := fun e' => ξ.toFun (liftEdge e')
          isMatching_supp := by
            intro e₁' h₁ e₂' h₂ hne v hv₁ hv₂
            have h₁' : liftEdge e₁' ∈ supp ξ.toFun := by
              rw [mem_supp] at h₁ ⊢; exact h₁
            have h₂' : liftEdge e₂' ∈ supp ξ.toFun := by
              rw [mem_supp] at h₂ ⊢; exact h₂
            exact ξ.isMatching_supp (liftEdge e₁') h₁' (liftEdge e₂') h₂'
              (fun h => hne (liftEdge_injective h)) v.1
              ((mem_liftEdge_iff e₁' v.1).mpr ⟨v.2, hv₁⟩)
              ((mem_liftEdge_iff e₂' v.1).mpr ⟨v.2, hv₂⟩)
          card_supp := by
            have hmap : (supp fun e' => ξ.toFun (liftEdge e')).map
                (liftEdgeEmb fun u => u ∉ incidentVertices S) = supp ξ.toFun \ S := by
              ext e
              simp only [mem_map, mem_supp, liftEdgeEmb, Function.Embedding.coeFn_mk, mem_sdiff]
              constructor
              · rintro ⟨e', he', rfl⟩
                refine ⟨he', fun hmem => ?_⟩
                rcases e' with ⟨x', hx'⟩
                induction x' using Sym2.ind with
                | _ a b =>
                  have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by
                    change a.1 ∈ s(a.1, b.1); simp
                  exact a.2 (mem_incidentVertices.mpr ⟨_, hmem, ha⟩)
              · rintro ⟨heξ, heS⟩
                have hP : ∀ u ∈ e.1, u ∉ incidentVertices S := by
                  intro u hu hinc
                  obtain ⟨f, hfS, huf⟩ := mem_incidentVertices.mp hinc
                  exact ξ.isMatching_supp e (mem_supp.mpr heξ) f (hξ hfS)
                    (fun h => heS (h ▸ hfS)) u hu huf
                exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩
            have hc := congrArg Finset.card hmap
            rw [card_map, card_sdiff_of_subset hξ, ξ.card_supp] at hc
            exact hc }
      let z : S → Bool := fun e => ξ.toFun e.1 == .neg
      refine ⟨(y, z), Subtype.ext ?_⟩
      ext e
      by_cases h1 : e ∈ S
      · rw [embedMatching_apply_mem hS hSm y z h1]
        exact ofBool_beq_neg _ (mem_supp.mp (hξ h1))
      · by_cases h2 : ∀ u ∈ e.1, u ∉ incidentVertices S
        · conv_lhs => rw [← liftEdge_unliftEdge e h2]
          rw [embedMatching_apply_lift]
          simp [y, liftEdge_unliftEdge]
        · rw [embedMatching_apply_other hS hSm y z h1 h2]
          symm
          by_contra hne
          apply h2
          intro u hu hinc
          obtain ⟨f, hfS, huf⟩ := mem_incidentVertices.mp hinc
          exact ξ.isMatching_supp e (mem_supp.mpr hne) f (hξ hfS)
            (fun h => h1 (h ▸ hfS)) u hu huf⟩

@[simp] theorem embedMatchingEquiv_apply {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (p : RestrictedMatching U m S × (S → Bool)) :
    (embedMatchingEquiv hS hSm p).1 = embedMatching hS hSm p.1 p.2 := by
  rfl

/-- Bijection between `Ω_z` and `Ω^{U \setminus N(supp z), m - |supp z|}` for any restriction `z`
with matching support of size `≤ m`. -/
noncomputable def restrictedSpaceEquiv {m : ℕ} {z : SignedGraph U} (hz : IsMatching (supp z))
    (hcard : (supp z).card ≤ m) :
    RestrictedMatching U m (supp z) ≃ {ξ : LabeledMatching U m // ξ ∈ restrictedSpace m z} :=
  let σ : supp z → Bool := fun e => z e.1 == .neg
  Equiv.ofBijective
    (fun y => ⟨embedMatching hz hcard y σ, by
      rw [mem_restrictedSpace]
      intro e he
      rw [embedMatching_apply_mem hz hcard y σ (mem_supp.mpr he)]
      exact ofBool_beq_neg _ he⟩)
    ⟨fun y₁ y₂ h => by
      have hval : embedMatching hz hcard y₁ σ = embedMatching hz hcard y₂ σ :=
        congrArg Subtype.val h
      have hinj := embedMatching_injective hz hcard (a₁ := (y₁, σ)) (a₂ := (y₂, σ)) hval
      exact (Prod.ext_iff.mp hinj).1, by
      rintro ⟨ξ, hξ⟩
      have hsub : supp z ⊆ supp ξ.toFun := (mem_restrictedSpace.mp hξ).supp_subset
      obtain ⟨⟨y, z'⟩, hEq⟩ := (embedMatchingEquiv hz hcard).surjective ⟨ξ, hsub⟩
      have hvalEq : embedMatching hz hcard y z' = ξ := congrArg Subtype.val hEq
      have hz' : z' = σ := by
        funext e
        have h1 : (embedMatching hz hcard y z').toFun e.1 = ξ.toFun e.1 :=
          congrFun (congrArg LabeledMatching.toFun hvalEq) e.1
        rw [embedMatching_apply_mem hz hcard y z' e.2] at h1
        have h2 : ξ.toFun e.1 = z e.1 := (mem_restrictedSpace.mp hξ) e.1 (mem_supp.mp e.2)
        rw [h2] at h1
        have hbeq := congrArg (· == .neg) h1
        simpa only [beq_neg_ofBool] using hbeq
      subst hz'
      exact ⟨y, Subtype.ext hvalEq⟩⟩

/-- Every restriction `z` has matching support of size `≤ m`. -/
theorem isMatching_and_card_le_of_isRestriction {m : ℕ} {z : SignedGraph U}
    (hz : IsRestriction m z) : IsMatching (supp z) ∧ (supp z).card ≤ m := by
  obtain ⟨y, hy⟩ := hz
  have hsub : supp z ⊆ supp y.toFun := (mem_restrictedSpace.mp hy).supp_subset
  exact ⟨y.isMatching_supp.subset hsub, (card_le_card hsub).trans_eq y.card_supp⟩

/-- Characterization of `IsRestriction m z` when `2 * m ≤ |U|`. -/
theorem isRestriction_iff {m : ℕ} {z : SignedGraph U} (hmn : 2 * m ≤ Fintype.card U) :
    IsRestriction m z ↔ IsMatching (supp z) ∧ (supp z).card ≤ m := by
  constructor
  · exact isMatching_and_card_le_of_isRestriction
  · rintro ⟨hz, hcard⟩
    have hrem :
        2 * (m - (supp z).card) ≤ Fintype.card {u : U // u ∉ incidentVertices (supp z)} := by
      rw [card_compl_incidentVertices hz]
      omega
    obtain ⟨y⟩ := nonempty_labeledMatching_of_le _ hrem
    exact ⟨(restrictedSpaceEquiv hz hcard y).1, (restrictedSpaceEquiv hz hcard y).2⟩

/-- Exact cardinality of `Ω_z` for any restriction `z`. -/
theorem card_restrictedSpace {m : ℕ} {z : SignedGraph U} (hz : IsRestriction m z) :
    (restrictedSpace m z).card =
      Fintype.card (RestrictedMatching U m (supp z)) := by
  obtain ⟨hm, hc⟩ := isMatching_and_card_le_of_isRestriction hz
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (restrictedSpaceEquiv hm hc)).symm

/-- Relative size of `Ω_z` inside `Ω^{U, m}`:
`|Ω_z| / |Ω^{U, m}| = 2^{-|supp z|} Ψ(|U|, m, |supp z|)`. -/
theorem card_restrictedSpace_div {m : ℕ} {z : SignedGraph U} (hz : IsRestriction m z)
    (hmn : 2 * m ≤ Fintype.card U) :
    ((restrictedSpace m z).card : ℝ) / (Fintype.card (LabeledMatching U m) : ℝ) =
      (2 : ℝ)⁻¹ ^ (supp z).card * psi (Fintype.card U) m (supp z).card := by
  obtain ⟨hm, hc⟩ := isMatching_and_card_le_of_isRestriction hz
  rw [card_restrictedSpace hz, card_labeledMatching, card_labeledMatching,
    card_matchings_eq_fin, card_compl_incidentVertices hm, card_matchings_eq_fin U m,
    psi_eq_card_matchings_div hc hmn]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (supp z).card * (2 : ℝ) ^ (m - (supp z).card) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  push_cast
  rw [hpow, inv_pow]
  have h2ne : (2 : ℝ) ^ (supp z).card ≠ 0 := by positivity
  have h2ne' : (2 : ℝ) ^ (m - (supp z).card) ≠ 0 := by positivity
  have hmne : ((matchings (Fin (Fintype.card U)) m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_matchings_pos hmn).ne'
  field_simp

/-- Number of elements of `Ω^{U, m}` whose support contains a fixed matching `S` of size `≤ m`:
`|{ξ ∈ Ω^{U, m} | S ⊆ supp ξ}| / |Ω^{U, m}| = Ψ(|U|, m, |S|)`. -/
theorem card_filter_supset_labeledMatching_div {m : ℕ} {S : Finset (Edge U)}
    (hS : IsMatching S) (hSm : S.card ≤ m) (hmn : 2 * m ≤ Fintype.card U) :
    ((univ.filter fun ξ : LabeledMatching U m => S ⊆ supp ξ.toFun).card : ℝ) /
      (Fintype.card (LabeledMatching U m) : ℝ) = psi (Fintype.card U) m S.card := by
  have hcard : (univ.filter fun ξ : LabeledMatching U m => S ⊆ supp ξ.toFun).card =
      Fintype.card (RestrictedMatching U m S) * 2 ^ S.card := by
    have h1 : (univ.filter fun ξ : LabeledMatching U m => S ⊆ supp ξ.toFun).card =
        Fintype.card {ξ : LabeledMatching U m // S ⊆ supp ξ.toFun} := by
      rw [Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr (embedMatchingEquiv hS hSm), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard, card_labeledMatching, card_labeledMatching, card_matchings_eq_fin,
    card_compl_incidentVertices hS, card_matchings_eq_fin U m, psi_eq_card_matchings_div hSm hmn]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hSm]
  push_cast
  rw [hpow]
  have h2ne : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have h2ne' : (2 : ℝ) ^ (m - S.card) ≠ 0 := by positivity
  have hmne : ((matchings (Fin (Fintype.card U)) m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_matchings_pos hmn).ne'
  field_simp

end Embeddings

/-! ### Proposition 4.13: Approximate Product Behavior of `Ψ(n, m, s)` -/

section ApproximateProduct

/-- One-step factor `Ψ(n - 2i, m - i, 1)` is decreasing in `i` when `n ≥ 10 m`. -/
private theorem psi_step_antitone {n m i : ℕ} (hnm : 10 * m ≤ n) (hi : i + 1 ≤ m) :
    psi (n - 2 * (i + 1)) (m - (i + 1)) 1 ≤ psi (n - 2 * i) (m - i) 1 := by
  simp only [psi_succ, psi_zero, mul_one]
  by_cases him : i + 1 = m
  · rw [him, Nat.sub_self, Nat.cast_zero, zero_div]
    positivity
  · have hM : 2 ≤ m - i := by omega
    have hN : 10 * (m - i) ≤ n - 2 * i := by omega
    set N := n - 2 * i
    set M := m - i
    have hN2 : n - 2 * (i + 1) = N - 2 := by omega
    have hM1 : m - (i + 1) = M - 1 := by omega
    rw [hN2, hM1]
    have hc1 : (0 : ℝ) < ((N - 2).choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ N - 2 by omega)
    have hc2 : (0 : ℝ) < (N.choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ N by omega)
    rw [div_le_div_iff₀ hc1 hc2]
    have hchoose1 : 2 * (N - 2).choose 2 = (N - 2) * (N - 3) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (N - 2)).two_dvd
    have hchoose2 : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
    have hnat : (M - 1) * (N * (N - 1)) ≤ M * ((N - 2) * (N - 3)) := by
      zify [show 1 ≤ M by omega, show 1 ≤ N by omega, show 2 ≤ N by omega,
        show 3 ≤ N by omega]
      have hN' : (10 : ℤ) * M ≤ N := by exact_mod_cast hN
      have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
      nlinarith
    have hnat2 : 2 * ((M - 1) * N.choose 2) ≤ 2 * (M * (N - 2).choose 2) := by
      calc 2 * ((M - 1) * N.choose 2)
          = (M - 1) * (2 * N.choose 2) := by ring
        _ = (M - 1) * (N * (N - 1)) := by rw [hchoose2]
        _ ≤ M * ((N - 2) * (N - 3)) := hnat
        _ = M * (2 * (N - 2).choose 2) := by rw [← hchoose1]
        _ = 2 * (M * (N - 2).choose 2) := by ring
    exact_mod_cast Nat.le_of_mul_le_mul_left hnat2 (by norm_num)

/-- Writing `Ψ(n, m, s)` as a product of single-step factors. -/
private theorem psi_eq_prod_step (n m s : ℕ) :
    psi n m s = ∏ i ∈ range s, psi (n - 2 * i) (m - i) 1 := by
  induction s generalizing n m with
  | zero => simp [psi_zero]
  | succ s ih =>
    rw [psi_succ, prod_range_succ']
    have h0 : psi (n - 2 * 0) (m - 0) 1 = (m : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by
      simp [psi_succ, psi_zero]
    rw [h0, mul_comm, ih (n - 2) (m - 1)]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [show n - 2 - 2 * i = n - 2 * (i + 1) by omega,
      show m - 1 - i = m - (i + 1) by omega]

/-- Antitonicity of `i ↦ Ψ(n - 2i, m - i, 1)` on `i ≤ m`. -/
private theorem psi_step_antitone_le {n m i j : ℕ} (hnm : 10 * m ≤ n) (hij : i ≤ j)
    (hj : j ≤ m) : psi (n - 2 * j) (m - j) 1 ≤ psi (n - 2 * i) (m - i) 1 := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (psi_step_antitone hnm hj).trans (ih (by omega) (by omega))

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- **Proposition 4.13** (`global_hypercontractivity.tex:244-273`, `prop:approximate-product`):
if `n ≥ 10 m` and `m ≥ 10 (d + 1)`, and `p = Ψ(n, m, d)^{1/d}` (for `d ≥ 1`), then:
1. for all `s ≤ d`, `p^s ≤ Ψ(n, m, s) ≤ (2 p)^s`;
2. for all `d ≤ s ≤ m`, `Ψ(n, m, s) ≤ p^s`. -/
theorem approximate_product {n m d : ℕ} (hnm : 10 * m ≤ n) (hmd : 10 * (d + 1) ≤ m)
    (hd : 1 ≤ d) :
    let p := (psi n m d) ^ ((d : ℝ)⁻¹)
    (∀ s ≤ d, p ^ s ≤ psi n m s ∧ psi n m s ≤ (2 * p) ^ s) ∧
      (∀ s, d ≤ s → s ≤ m → psi n m s ≤ p ^ s) := by
  intro p
  have hmn : 2 * m ≤ n := by omega
  have hdm : d ≤ m := by omega
  have hpsi_pos : 0 < psi n m d := psi_pos hdm hmn
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hpsi_pos _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp_pow_d : p ^ d = psi n m d := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow hpsi_pos.le hd_pos.ne']
  let a : ℕ → ℝ := fun i => psi (n - 2 * i) (m - i) 1
  have ha_nonneg (i : ℕ) : 0 ≤ a i := by
    simp only [a, psi_succ, psi_zero, mul_one]; positivity
  have ha_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : a j ≤ a i :=
    psi_step_antitone_le hnm hij hj
  have hratio : a 0 ≤ 2 * a d := by
    simp only [a, Nat.mul_zero, Nat.sub_zero, psi_succ, psi_zero, mul_one]
    have hc1 : (0 : ℝ) < (n.choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
    have hc2 : (0 : ℝ) < ((n - 2 * d).choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ n - 2 * d by omega)
    have hcle : ((n - 2 * d).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n (2 * d))
    have hmle : (m : ℝ) ≤ 2 * ((m - d : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - d) := by omega
      exact_mod_cast this
    calc (m : ℝ) / (n.choose 2 : ℕ)
        ≤ (2 * ((m - d : ℕ) : ℝ)) / (n.choose 2 : ℕ) := by gcongr
      _ ≤ (2 * ((m - d : ℕ) : ℝ)) / ((n - 2 * d).choose 2 : ℕ) := by gcongr
      _ = 2 * (((m - d : ℕ) : ℝ) / ((n - 2 * d).choose 2 : ℕ)) := by ring
  have had_le_p : a d ≤ p := by
    have hpow : a d ^ d ≤ p ^ d := by
      rw [hp_pow_d, psi_eq_prod_step]
      calc a d ^ d = ∏ _i ∈ range d, a d := by rw [prod_const, card_range]
        _ ≤ ∏ i ∈ range d, a i :=
          prod_le_prod_nonneg (range d) (fun _ _ => ha_nonneg d) fun i hi =>
            ha_anti (le_of_lt (mem_range.mp hi)) hdm
    exact (pow_le_pow_iff_left₀ (ha_nonneg d) hp_pos.le (by omega)).mp hpow
  constructor
  · intro s hsd
    constructor
    · -- p^s ≤ Ψ(n, m, s): raise both sides to power d
      have hpow : (p ^ s) ^ d ≤ (psi n m s) ^ d := by
        rw [← pow_mul, mul_comm s d, pow_mul, hp_pow_d, psi_eq_prod_step, psi_eq_prod_step]
        have hsplit : ∏ i ∈ range d, a i =
            (∏ i ∈ range s, a i) * (∏ i ∈ Ico s d, a i) := by
          rw [← Finset.prod_range_mul_prod_Ico _ hsd]
        rw [hsplit, mul_pow]
        have hpow_s : (∏ i ∈ range s, a i) ^ d =
            (∏ i ∈ range s, a i) ^ s * (∏ i ∈ range s, a i) ^ (d - s) := by
          rw [← pow_add, Nat.add_sub_of_le hsd]
        rw [hpow_s]
        have hprod_nonneg : 0 ≤ (∏ i ∈ range s, a i) ^ s :=
          pow_nonneg (Finset.prod_nonneg fun i _ => ha_nonneg i) _
        refine mul_le_mul_of_nonneg_left ?_ hprod_nonneg
        have hIco_le : ∏ i ∈ Ico s d, a i ≤ a s ^ (d - s) := by
          calc ∏ i ∈ Ico s d, a i
              ≤ ∏ _i ∈ Ico s d, a s :=
                prod_le_prod_nonneg (Ico s d) (fun i _ => ha_nonneg i) fun i hi =>
                  ha_anti (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.le.trans hdm)
            _ = a s ^ (d - s) := by rw [prod_const, Nat.card_Ico]
        have hrange_ge : a s ^ s ≤ ∏ i ∈ range s, a i := by
          calc a s ^ s = ∏ _i ∈ range s, a s := by rw [prod_const, card_range]
            _ ≤ ∏ i ∈ range s, a i :=
              prod_le_prod_nonneg (range s) (fun _ _ => ha_nonneg s) fun i hi =>
                ha_anti (mem_range.mp hi).le (hsd.trans hdm)
        calc (∏ i ∈ Ico s d, a i) ^ s
            ≤ (a s ^ (d - s)) ^ s :=
              pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => ha_nonneg i) hIco_le s
          _ = (a s ^ s) ^ (d - s) := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (∏ i ∈ range s, a i) ^ (d - s) :=
              pow_le_pow_left₀ (pow_nonneg (ha_nonneg s) s) hrange_ge (d - s)
      exact (pow_le_pow_iff_left₀ (by positivity) (psi_pos (hsd.trans hdm) hmn).le
        (by omega)).mp hpow
    · -- Ψ(n, m, s) ≤ (2 p)^s
      rw [psi_eq_prod_step]
      calc ∏ i ∈ range s, a i
          ≤ ∏ _i ∈ range s, a 0 :=
            prod_le_prod_nonneg (range s) (fun i _ => ha_nonneg i) fun i hi =>
              ha_anti (Nat.zero_le i) ((mem_range.mp hi).le.trans (hsd.trans hdm))
        _ = a 0 ^ s := by rw [prod_const, card_range]
        _ ≤ (2 * a d) ^ s := pow_le_pow_left₀ (ha_nonneg 0) hratio s
        _ ≤ (2 * p) ^ s := pow_le_pow_left₀ (by linarith [ha_nonneg d]) (by linarith) s
  · intro s hds hsm
    rw [psi_eq_prod_step, ← Finset.prod_range_mul_prod_Ico _ hds, ← psi_eq_prod_step,
      ← hp_pow_d]
    have hIco : ∏ i ∈ Ico d s, a i ≤ p ^ (s - d) := by
      calc ∏ i ∈ Ico d s, a i
          ≤ ∏ _i ∈ Ico d s, a d :=
            prod_le_prod_nonneg (Ico d s) (fun i _ => ha_nonneg i) fun i hi =>
              ha_anti (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.le.trans hsm)
        _ = a d ^ (s - d) := by rw [prod_const, Nat.card_Ico]
        _ ≤ p ^ (s - d) := pow_le_pow_left₀ (ha_nonneg d) had_le_p (s - d)
    calc p ^ d * ∏ i ∈ Ico d s, a i
        ≤ p ^ d * p ^ (s - d) := mul_le_mul_of_nonneg_left hIco (pow_nonneg hp_pos.le d)
      _ = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hds]

end ApproximateProduct

end Papers.arxiv_2503_23404
