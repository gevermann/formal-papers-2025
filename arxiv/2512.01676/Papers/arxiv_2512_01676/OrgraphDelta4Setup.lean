module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Counterexample Setup and Claims A–B for Oriented Graphs with `Δ ≤ 4`

This module sets up the minimal-order counterexample `IsMinCounterexample` to Theorem `main4`
(`7 * fvs(D) ≤ |V(D)| + |A(D)| + h(D)` for oriented graphs `D` with `Δ(D) ≤ 4`), establishes
component decomposition and cut-arc helpers, and proves Claims A and B of `arXiv:2512.01676v1`.

## Main declarations

- `IsCounterexample`, `IsMinCounterexample`, `IsMinCounterexample.bound_of_lt`,
  `IsMinCounterexample.reverse`, `IsMinCounterexample.nonempty`.
- Decomposition & cut-arc helpers: `card_eq_sum_wcc`, `arcCount_eq_sum_wcc`,
  `arcCount_eq_induce_add_boundary`, `boundaryFinset`, `boundaryFinset_card`,
  `isFeedbackVertexSet_union_of_at_most_one_cross_arc`,
  `fvs_le_add_of_at_most_one_cross_arc`.
- Claims A–B: `claimA_connected`, `claimA_hCount_eq_zero`, `claimA_not_inClassH`,
  `claimA_two_edge_connected`, `claimA_two_le_boundary_arcs`, `claimB_four_le_card`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  setup of Theorem `\label{main4}` and Claims A and B.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u v

/-! ### Section 1: Minimal Counterexample Definition and Basic Properties -/

section MinCounterexample

/-- A finite digraph `D` is a counterexample to Theorem `main4` if it is oriented, has maximum
total degree at most `4`, and satisfies `|V| + |A| + h(D) < 7 * fvs(D)`. -/
def IsCounterexample {V : Type u} [Fintype V] (D : Digraph V) : Prop :=
  D.IsOriented ∧ D.maxTotalDegree ≤ 4 ∧
    Fintype.card V + D.arcCount + hCount D < 7 * D.feedbackVertexNumber

/-- Definitional unfolding of `IsCounterexample`. -/
lemma isCounterexample_def {V : Type u} [Fintype V] (D : Digraph V) :
    IsCounterexample D = (D.IsOriented ∧ D.maxTotalDegree ≤ 4 ∧
      Fintype.card V + D.arcCount + hCount D < 7 * D.feedbackVertexNumber) := by rfl

/-- Characterization of `IsCounterexample`. -/
@[simp] theorem isCounterexample_iff {V : Type u} [Fintype V] (D : Digraph V) :
    IsCounterexample D ↔ D.IsOriented ∧ D.maxTotalDegree ≤ 4 ∧
      Fintype.card V + D.arcCount + hCount D < 7 * D.feedbackVertexNumber := by rfl

/-- A finite digraph `D` is a minimum-order counterexample to Theorem `main4` if it is a
counterexample and every oriented graph on `Fin k` (`k < |V|`) with `Δ ≤ 4` satisfies the
bound `7 * fvs(E) ≤ k + |A(E)| + h(E)`. -/
def IsMinCounterexample {V : Type u} [Fintype V] (D : Digraph V) : Prop :=
  IsCounterexample D ∧
    ∀ k : ℕ, k < Fintype.card V → ∀ E : Digraph (Fin k),
      E.IsOriented → E.maxTotalDegree ≤ 4 →
      7 * E.feedbackVertexNumber ≤ k + E.arcCount + hCount E

/-- Definitional unfolding of `IsMinCounterexample`. -/
lemma isMinCounterexample_def {V : Type u} [Fintype V] (D : Digraph V) :
    IsMinCounterexample D = (IsCounterexample D ∧
      ∀ k : ℕ, k < Fintype.card V → ∀ E : Digraph (Fin k),
        E.IsOriented → E.maxTotalDegree ≤ 4 →
        7 * E.feedbackVertexNumber ≤ k + E.arcCount + hCount E) := by rfl

/-- A minimal counterexample is oriented. -/
theorem IsMinCounterexample.isOriented {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) : D.IsOriented :=
  (isCounterexample_iff D).mp ((isMinCounterexample_def D) ▸ h).1 |>.1

/-- A minimal counterexample is loopless. -/
theorem IsMinCounterexample.isLoopless {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) : D.IsLoopless := h.isOriented.isLoopless

/-- A minimal counterexample has maximum total degree at most `4`. -/
theorem IsMinCounterexample.maxTotalDegree_le {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) : D.maxTotalDegree ≤ 4 :=
  (isCounterexample_iff D).mp ((isMinCounterexample_def D) ▸ h).1 |>.2.1

/-- Every vertex of a minimal counterexample has total degree at most `4`. -/
theorem IsMinCounterexample.totalDegree_le {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) (x : V) : D.totalDegree x ≤ 4 :=
  (D.totalDegree_le_maxTotalDegree x).trans h.maxTotalDegree_le

/-- A minimal counterexample strictly violates `7 * fvs(D) ≤ |V| + |A| + h(D)`. -/
theorem IsMinCounterexample.lt_seven_mul_fvs {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) :
    Fintype.card V + D.arcCount + hCount D < 7 * D.feedbackVertexNumber :=
  (isCounterexample_iff D).mp ((isMinCounterexample_def D) ▸ h).1 |>.2.2

/-- Any finite oriented graph `E` in any universe with `|V(E)| < |V(D)|` and `Δ(E) ≤ 4`
satisfies `7 * fvs(E) ≤ |V(E)| + |A(E)| + h(E)`. -/
theorem IsMinCounterexample.bound_of_lt {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) {W : Type v} [Fintype W] {E : Digraph W}
    (hlt : Fintype.card W < Fintype.card V) (hor : E.IsOriented)
    (hdeg : E.maxTotalDegree ≤ 4) :
    7 * E.feedbackVertexNumber ≤ Fintype.card W + E.arcCount + hCount E := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let E' : Digraph (Fin (Fintype.card W)) := E.mapEquiv e
  let φ : E.Iso E' := E.isoMapEquiv e
  have hbound := ((isMinCounterexample_def D) ▸ h).2
  have hle := hbound (Fintype.card W) hlt E' (φ.isOriented_iff.mp hor)
    (φ.maxTotalDegree_eq.le.trans hdeg)
  rwa [φ.feedbackVertexNumber_eq, φ.arcCount_eq, hCount_iso φ] at hle

/-- A minimal counterexample has a nonempty vertex type. -/
theorem IsMinCounterexample.nonempty {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hlt := h.lt_seven_mul_fvs
  rw [Digraph.feedbackVertexNumber_of_isEmpty] at hlt
  omega

/-- Reversing all arcs preserves `IsMinCounterexample`. -/
theorem IsMinCounterexample.reverse {V : Type u} [Fintype V] {D : Digraph V}
    (h : IsMinCounterexample D) : IsMinCounterexample D.reverse := by
  rw [isMinCounterexample_def]
  refine ⟨⟨Digraph.isOriented_reverse_iff.mpr h.isOriented, ?_, ?_⟩,
    ((isMinCounterexample_def D) ▸ h).2⟩
  · simpa using h.maxTotalDegree_le
  · simpa using h.lt_seven_mul_fvs

end MinCounterexample

/-! ### Section 2: General Component, Cut-Arc, and FVS Reduction Helpers -/

section ReductionHelpers

/-- Identity isomorphism from `D.induce Set.univ` to `D`. -/
def isoInduceUniv {V : Type u} (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun v := v.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; exact Digraph.induce_adj.symm

/-- Congruence isomorphism between induced subdigraphs on equal sets. -/
def isoInduceOfEq {V : Type u} (D : Digraph V) {S T : Set V} (h : S = T) :
    (D.induce S).Iso (D.induce T) where
  toEquiv := Set.equivOfEq h
  map_rel_iff' := by intro _ _; subst h; rfl

/-- Nested induced subdigraph `(D.induce S).induce T` is isomorphic to `D.induce (val '' T)`. -/
noncomputable def isoInduceSubtypeImage {V : Type u} (D : Digraph V) (S : Set V)
    (T : Set S) : ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
  map_rel_iff' := by intro _ _; simp only [Digraph.induce_adj, Equiv.Set.image_apply]

/-- Vertex count decomposes additively over weakly connected components. -/
theorem card_eq_sum_wcc {V : Type u} [Fintype V] (D : Digraph V) [Fintype D.WCC] :
    Fintype.card V = ∑ W : D.WCC, W.finset.card := by
  classical
  rw [← Finset.card_biUnion, Digraph.WCC.biUnion_finset, Finset.card_univ]
  intro W₁ _ W₂ _ hne; exact Digraph.WCC.disjoint_finset_of_ne hne

/-- Total arc count decomposes additively over weakly connected components. -/
theorem arcCount_eq_sum_wcc {V : Type u} [Fintype V] (D : Digraph V) [Fintype D.WCC] :
    D.arcCount = ∑ W : D.WCC, (D.induce W.carrier).arcSet.ncard := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  let A : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  have hfib : A.card = ∑ W : D.WCC, (A.filter fun p ↦ D.toWCC p.1 = W).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨D.toWCC p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
    · intro W₁ _ W₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [show #{p : V × V | D.Adj p.1 p.2} = A.card from rfl, hfib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have : Fintype W.carrier := Fintype.ofFinite _
  rw [← Digraph.arcCount_def, Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩,
    ⟨p.2, ((Digraph.toWCC_eq_of_adj (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2).symm.trans
      (Finset.mem_filter.mp hp).2)⟩)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg (fun q ↦ q.1.1) heq) (congrArg (fun q ↦ q.2.1) heq)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj] at hq
    refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq, q.1.2⟩

/-- The finset of all directed arcs of `D` crossing between `S` and `Sᶜ`. -/
noncomputable def boundaryFinset {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) : Finset (V × V) :=
  by
    classical
    exact (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ Sᶜ) ∪
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ Sᶜ ∧ p.2 ∈ S)

/-- Membership characterization for `boundaryFinset`. -/
theorem mem_boundaryFinset {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {p : V × V} :
    p ∈ boundaryFinset D S ↔ D.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)) := by
  classical
  simp only [boundaryFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl]
  tauto

/-- The cardinality of `boundaryFinset D S` equals
`D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S`. -/
theorem boundaryFinset_card {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) :
    (boundaryFinset D S).card = D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  have h12 : Disjoint (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ Sᶜ)
      (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ Sᶜ ∧ p.2 ∈ S) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (Finset.mem_compl.mp h2.2.1) h1.2.1
  rw [boundaryFinset, Finset.card_union_of_disjoint h12,
    Digraph.arcCountBetween_eq_card_filter, Digraph.arcCountBetween_eq_card_filter]
  congr 1 <;> congr 1 <;> ext p <;> simp [and_comm]

/-- For any vertex partition `S` and `Sᶜ`, `D.arcCount` splits into arcs inside `S`, arcs inside
`Sᶜ`, and boundary arcs between `S` and `Sᶜ`. -/
theorem arcCount_eq_induce_add_boundary {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) :
    D.arcCount = (D.induce (S : Set V)).arcCount + (D.induce (S : Set V)ᶜ).arcCount +
      (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter,
    Digraph.arcCount_eq_card_filter, ← boundaryFinset_card D S]
  let A : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  let A₁ := A.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S
  let A₂ := A.filter fun p ↦ p.1 ∉ S ∧ p.2 ∉ S
  let A₃ := boundaryFinset D S
  have h12 : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have h123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun p hp₁₂ hp₃ ↦ by
    rw [mem_boundaryFinset] at hp₃
    rcases Finset.mem_union.mp hp₁₂ with hp₁ | hp₂
    · have h := (Finset.mem_filter.mp hp₁).2; tauto
    · have h := (Finset.mem_filter.mp hp₂).2; tauto
  have hcov : A = (A₁ ∪ A₂) ∪ A₃ := by
    ext p
    simp only [A₁, A₂, A₃, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_boundaryFinset]
    constructor
    · intro hp; by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
      · exact .inl (.inl ⟨hp, h1, h2⟩)
      · exact .inr ⟨hp, .inl ⟨h1, h2⟩⟩
      · exact .inr ⟨hp, .inr ⟨h1, h2⟩⟩
      · exact .inl (.inr ⟨hp, h1, h2⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  let PS := (S : Set V)
  let PSc := ((S : Set V)ᶜ : Set V)
  have hc1 : A₁.card = #{p : PS × PS | (D.induce PS).Adj p.1 p.2} := by
    refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · intro _ _ _ _ h
      exact Prod.ext (congrArg (fun q ↦ q.1.1) h) (congrArg (fun q ↦ q.2.1) h)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj] at hq
      exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
        q.1.2, q.2.2⟩, rfl⟩
  have hc2 : A₂.card = #{p : PSc × PSc | (D.induce PSc).Adj p.1 p.2} := by
    refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · intro _ _ _ _ h
      exact Prod.ext (congrArg (fun q ↦ q.1.1) h) (congrArg (fun q ↦ q.2.1) h)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj] at hq
      exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
        q.1.2, q.2.2⟩, rfl⟩
  rw [show #{p : V × V | D.Adj p.1 p.2} = A.card from rfl, hcov,
    Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12, hc1, hc2]

private lemma isFeedbackVertexSet_union_of_no_cross {V : Type u} {D : Digraph V}
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    {F₁ : Set S₁} {F₂ : Set S₂}
    (hF₁ : (D.induce S₁).IsFeedbackVertexSet F₁)
    (hF₂ : (D.induce S₂).IsFeedbackVertexSet F₂)
    (hno : ∀ a b : V,
      a ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
      b ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
      a ∈ S₁ → b ∈ S₂ → ¬ D.Adj a b) :
    D.IsFeedbackVertexSet (Subtype.val '' F₁ ∪ Subtype.val '' F₂) := by
  let F : Set V := Subtype.val '' F₁ ∪ Subtype.val '' F₂
  rw [Digraph.isFeedbackVertexSet_iff] at hF₁ hF₂ ⊢
  have hmem₁ : ∀ {x : V}, x ∉ S₂ → x ∈ S₁ := fun {x} hx ↦
    ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x)).resolve_right hx
  have hmem₂ : ∀ {x : V}, x ∉ S₁ → x ∈ S₂ := fun {x} hx ↦
    ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x)).resolve_left hx
  have hstay₁ : ∀ {a b : (Fᶜ : Set V)},
      ReflTransGen (D.induce Fᶜ).Adj a b → a.1 ∈ S₁ → b.1 ∈ S₁ := by
    intro a b hab ha; induction hab with
    | refl => exact ha
    | @tail x y _ hxy ih =>
      by_contra hy₁
      exact hno x.1 y.1 x.2 y.2 ih (hmem₂ hy₁) (Digraph.induce_adj.mp hxy)
  intro v hvv
  by_cases hv₁ : v.1 ∈ S₁
  · have hsub₁ : ∀ {x y : (Fᶜ : Set V)},
        (hxy : TransGen (D.induce Fᶜ).Adj x y) → (hx : x.1 ∈ S₁) →
        TransGen ((D.induce S₁).induce F₁ᶜ).Adj
          ⟨⟨x.1, hx⟩, fun h ↦ x.2 (.inl ⟨⟨x.1, hx⟩, h, rfl⟩)⟩
          ⟨⟨y.1, hstay₁ hxy.to_reflTransGen hx⟩,
            fun h ↦ y.2 (.inl ⟨⟨y.1, hstay₁ hxy.to_reflTransGen hx⟩, h, rfl⟩)⟩ := by
      intro x y hxy; induction hxy with
      | @single y h =>
        intro hx
        have h' : D.Adj x.1 y.1 := Digraph.induce_adj.mp h
        exact .single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr h'))
      | @tail y z hxy hyz ih =>
        intro hx
        have h' : D.Adj y.1 z.1 := Digraph.induce_adj.mp hyz
        exact (ih hx).tail (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr h'))
    exact hF₁ _ (hsub₁ hvv hv₁)
  · have hsub₂ : ∀ {a b : (Fᶜ : Set V)},
        (hab : TransGen (D.induce Fᶜ).Adj a b) → a.1 ∈ S₂ → b.1 ∈ S₂ →
        ∀ (ha : a.1 ∈ S₂) (hb : b.1 ∈ S₂),
        TransGen ((D.induce S₂).induce F₂ᶜ).Adj
          ⟨⟨a.1, ha⟩, fun h ↦ a.2 (.inr ⟨⟨a.1, ha⟩, h, rfl⟩)⟩
          ⟨⟨b.1, hb⟩, fun h ↦ b.2 (.inr ⟨⟨b.1, hb⟩, h, rfl⟩)⟩ := by
      intro a b hab; induction hab with
      | @single y h =>
        intro _ _ ha hb
        have h' : D.Adj a.1 y.1 := Digraph.induce_adj.mp h
        exact .single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr h'))
      | @tail y z hxy hyz ih =>
        intro ha hb ha' hb'
        by_cases hy₂ : y.1 ∈ S₂
        · have h' : D.Adj y.1 z.1 := Digraph.induce_adj.mp hyz
          exact (ih ha hy₂ ha' hy₂).tail (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr h'))
        · exact (Set.disjoint_left.mp hdisj
            (hstay₁ (ReflTransGen.single hyz) (hmem₁ hy₂)) hb).elim
    exact hF₂ _ (hsub₂ hvv (hmem₂ hv₁) (hmem₂ hv₁) (hmem₂ hv₁) (hmem₂ hv₁))

/-- If `F₁` is a feedback vertex set of `D.induce S`, `F₂` is a feedback vertex set of
`D.induce Sᶜ`, and at most one directed arc in `D` crosses between `S \ F₁` and `Sᶜ \ F₂`,
then `(Subtype.val '' F₁) ∪ (Subtype.val '' F₂)` is a feedback vertex set of `D`. -/
theorem isFeedbackVertexSet_union_of_at_most_one_cross_arc {V : Type u} {D : Digraph V}
    {S : Set V} {F₁ : Set S} {F₂ : Set (Sᶜ : Set V)}
    (hF₁ : (D.induce S).IsFeedbackVertexSet F₁)
    (hF₂ : (D.induce Sᶜ).IsFeedbackVertexSet F₂)
    (hcross : (∃ u v : V, ∀ a b : V,
        a ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
        b ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
        ((a ∈ S ∧ b ∈ Sᶜ) ∨ (a ∈ Sᶜ ∧ b ∈ S)) → D.Adj a b → a = u ∧ b = v)) :
    D.IsFeedbackVertexSet (Subtype.val '' F₁ ∪ Subtype.val '' F₂) := by
  obtain ⟨u₀, v₀, huniq⟩ := hcross
  by_cases huv_dir : (u₀ ∈ S ∧ v₀ ∈ Sᶜ)
  · have h := isFeedbackVertexSet_union_of_no_cross disjoint_compl_left
      (Set.compl_union_self S) hF₂ hF₁ fun a b ha hb haSc hbS hab ↦ by
        rw [Set.union_comm] at ha hb
        exact haSc ((huniq a b ha hb (.inr ⟨haSc, hbS⟩) hab).1 ▸ huv_dir.1)
    simpa only [Set.union_comm] using h
  · exact isFeedbackVertexSet_union_of_no_cross disjoint_compl_right
      (Set.union_compl_self S) hF₁ hF₂ fun a b ha hb haS hbSc hab ↦
      huv_dir (let ⟨h1, h2⟩ := huniq a b ha hb (.inl ⟨haS, hbSc⟩) hab; ⟨h1 ▸ haS, h2 ▸ hbSc⟩)

/-- A pair `(F₁, F₂)` of feedback vertex sets of `D.induce S` and `D.induce Sᶜ` bounds
`D.feedbackVertexNumber` by `F₁.ncard + F₂.ncard` whenever at most one arc crosses between
`S \ F₁` and `Sᶜ \ F₂`. -/
theorem fvs_le_add_of_at_most_one_cross_arc {V : Type u} [Finite V] {D : Digraph V}
    {S : Set V} {F₁ : Set S} {F₂ : Set (Sᶜ : Set V)}
    (hF₁ : (D.induce S).IsFeedbackVertexSet F₁)
    (hF₂ : (D.induce Sᶜ).IsFeedbackVertexSet F₂)
    (hcross : (∃ u v : V, ∀ a b : V,
        a ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
        b ∉ (Subtype.val '' F₁ ∪ Subtype.val '' F₂) →
        ((a ∈ S ∧ b ∈ Sᶜ) ∨ (a ∈ Sᶜ ∧ b ∈ S)) → D.Adj a b → a = u ∧ b = v)) :
    D.feedbackVertexNumber ≤ F₁.ncard + F₂.ncard := by
  have hfvs := isFeedbackVertexSet_union_of_at_most_one_cross_arc hF₁ hF₂ hcross
  refine (Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hfvs).trans ?_
  refine (Set.ncard_union_le _ _).trans_eq ?_
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]

end ReductionHelpers

/-! ### Section 3: Claims A and B -/

section ClaimAB

/-- **Claim A (part 1)**: a minimal counterexample `D` is weakly connected. -/
theorem claimA_connected {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D) :
    D.toSimpleGraphInclusive.Connected := by
  classical
  have : Nonempty V := hmin.nonempty
  by_contra hnc
  have hwcc_ne : ∀ W : D.WCC, ∃ W' : D.WCC, W' ≠ W := fun W ↦ by
    by_contra huniq; push Not at huniq
    refine hnc ⟨fun x y ↦ ?_⟩
    exact Digraph.toWCC_eq_iff_reachable.mp ((huniq (D.toWCC x)).trans (huniq (D.toWCC y)).symm)
  have hlt : ∀ W : D.WCC, Fintype.card W.carrier < Fintype.card V := fun W ↦ by
    obtain ⟨W', hne⟩ := hwcc_ne W
    have h1 : Fintype.card W.carrier = W.finset.card := by
      rw [Digraph.WCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hcard := Finset.card_le_card (Finset.subset_univ (W.finset ∪ W'.finset))
    rw [Finset.card_union_of_disjoint (Digraph.WCC.disjoint_finset_of_ne hne.symm),
      Finset.card_univ] at hcard
    have hpos : 0 < W'.finset.card := Digraph.WCC.card_finset_pos W'
    omega
  have hbound : ∀ W : D.WCC, 7 * (D.induce W.carrier).feedbackVertexNumber ≤
      W.finset.card + (D.induce W.carrier).arcSet.ncard + hCount (D.induce W.carrier) := fun W ↦ by
    have h1 : Fintype.card W.carrier = W.finset.card := by
      rw [Digraph.WCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← h1, ← Digraph.arcCount_def]
    exact hmin.bound_of_lt (hlt W) (hmin.isOriented.induce W.carrier)
      ((Digraph.maxTotalDegree_induce_le D W.carrier).trans hmin.maxTotalDegree_le)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset D.WCC)) fun W _ ↦ hbound W
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Digraph.feedbackVertexNumber_eq_sum_wcc D, ← card_eq_sum_wcc D,
    ← arcCount_eq_sum_wcc D, ← hCount_eq_sum_wcc D] at hsum
  exact absurd hmin.lt_seven_mul_fvs (Nat.not_lt.mpr hsum)

/-- **Claim A (part 2)**: a minimal counterexample `D` has `h(D) = 0`. -/
theorem claimA_hCount_eq_zero {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : hCount D = 0 := by
  by_contra hne
  have hle := hCount_le_one_of_connected (claimA_connected hmin)
  have h1 : hCount D = 1 := by omega
  have hH : InClassH D := (hCount_eq_one_iff_of_connected (claimA_connected hmin)).mp h1
  have ha := Hlemma_a hH
  have hlt := hmin.lt_seven_mul_fvs
  omega

/-- Corollary of Claim A: a minimal counterexample does not belong to `InClassH`. -/
theorem claimA_not_inClassH {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : ¬ InClassH D := fun hH ↦ by
  have := hCount_eq_one_of_inClassH hH
  have := claimA_hCount_eq_zero hmin
  omega

/-- **Claim A (part 3)**: the underlying undirected graph of a minimal counterexample `D` is
2-edge-connected. -/
theorem claimA_two_edge_connected {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : D.toSimpleGraphInclusive.IsEdgeConnected 2 := by
  classical
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  intro e
  by_cases he : e ∈ D.toSimpleGraphInclusive.edgeSet
  · induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨u, v, huv, huv_eq⟩ : ∃ u v : V, D.Adj u v ∧ s(x, y) = s(u, v) := by
        rcases he.2 with h | h
        · exact ⟨x, y, h, rfl⟩
        · exact ⟨y, x, h, Sym2.eq_swap⟩
      rw [huv_eq]
      let D' : Digraph V := ⟨fun a b ↦ D.Adj a b ∧ ¬ (a = u ∧ b = v)⟩
      have hD'_le : D' ≤ D := fun _ _ h ↦ h.1
      have hD'_or : D'.IsOriented := hmin.isOriented.anti hD'_le
      have hD'_deg : D'.maxTotalDegree ≤ 4 :=
        (Digraph.maxTotalDegree_mono hD'_le).trans hmin.maxTotalDegree_le
      have hG'_eq : D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive.deleteEdges {s(u, v)} := by
        ext a b
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, D']
        refine ⟨fun ⟨hne, h⟩ ↦ ⟨⟨hne, h.elim (fun h1 ↦ .inl h1.1) (fun h2 ↦ .inr h2.1)⟩,
            fun hs ↦ ?_⟩,
          fun ⟨⟨hne, h⟩, hs⟩ ↦ ⟨hne, ?_⟩⟩
        · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases h with ⟨_, hnot⟩ | ⟨hvu, _⟩
            · exact hnot ⟨rfl, rfl⟩
            · exact hmin.isOriented.not_adj_symm huv hvu
          · rcases h with ⟨hvu, _⟩ | ⟨_, hnot⟩
            · exact hmin.isOriented.not_adj_symm huv hvu
            · exact hnot ⟨rfl, rfl⟩
        · rcases h with hab | hba
          · exact .inl ⟨hab, fun ⟨ha, hb⟩ ↦ hs (ha ▸ hb ▸ rfl)⟩
          · exact .inr ⟨hba, fun ⟨hb, ha⟩ ↦ hs (ha ▸ hb ▸ Sym2.eq_swap)⟩
      rw [← hG'_eq]
      by_contra hnc
      have hreach_uv : ∀ w : V, D'.toWCC w = D'.toWCC u ∨ D'.toWCC w = D'.toWCC v := fun w ↦ by
        obtain ⟨p⟩ := (claimA_connected hmin).preconnected w u
        have hwalk : ∀ {a b : V}, D.toSimpleGraphInclusive.Walk a b → b = u →
            D'.toWCC a = D'.toWCC u ∨ D'.toWCC a = D'.toWCC v := by
          intro a b q; induction q with
          | nil => intro h; subst h; exact .inl rfl
          | @cons a b c hadj _ ih =>
            intro hcu
            by_cases hs : s(a, b) = s(u, v)
            · rcases Sym2.eq_iff.mp hs with ⟨hau, _⟩ | ⟨hav, _⟩
              · exact .inl (congrArg D'.toWCC hau)
              · exact .inr (congrArg D'.toWCC hav)
            · have hadj' : D'.toSimpleGraphInclusive.Adj a b := by
                rw [hG'_eq, SimpleGraph.deleteEdges_adj]
                exact ⟨hadj, hs⟩
              rw [Digraph.toWCC_eq_iff_reachable.mpr hadj'.reachable]
              exact ih hcu
        exact hwalk p rfl
      have hw_ne : D'.toWCC u ≠ D'.toWCC v := fun heq ↦ by
        refine hnc fun a b ↦ ?_
        rw [← Digraph.toWCC_eq_iff_reachable]
        rcases hreach_uv a with ha | ha <;> rcases hreach_uv b with hb | hb <;>
          simp [ha, hb, heq]
      have hcov_wcc : ∀ W : D'.WCC, W = D'.toWCC u ∨ W = D'.toWCC v := fun W ↦ by
        obtain ⟨w, rfl⟩ := D'.toWCC_surjective W
        exact hreach_uv w
      have hlt_wcc : ∀ W : D'.WCC, Fintype.card W.carrier < Fintype.card V := fun W ↦ by
        let W' : D'.WCC := if W = D'.toWCC u then D'.toWCC v else D'.toWCC u
        have hne : W' ≠ W := by
          dsimp only [W']; split_ifs with h
          · exact h ▸ hw_ne.symm
          · exact fun heq ↦ h heq.symm
        have h1 : Fintype.card W.carrier = W.finset.card := by
          rw [Digraph.WCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        have hcard := Finset.card_le_card (Finset.subset_univ (W.finset ∪ W'.finset))
        rw [Finset.card_union_of_disjoint (Digraph.WCC.disjoint_finset_of_ne hne.symm),
          Finset.card_univ] at hcard
        have hpos : 0 < W'.finset.card := Digraph.WCC.card_finset_pos W'
        omega
      have hbound : ∀ W : D'.WCC, 7 * (D'.induce W.carrier).feedbackVertexNumber ≤
          W.finset.card + (D'.induce W.carrier).arcSet.ncard + hCount (D'.induce W.carrier) :=
          fun W ↦ by
        have h1 : Fintype.card W.carrier = W.finset.card := by
          rw [Digraph.WCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        rw [← h1, ← Digraph.arcCount_def]
        exact hmin.bound_of_lt (hlt_wcc W) (hD'_or.induce W.carrier)
          ((Digraph.maxTotalDegree_induce_le D' W.carrier).trans hD'_deg)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset D'.WCC)) fun W _ ↦ hbound W
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rw [← Digraph.feedbackVertexNumber_eq_sum_wcc D', ← card_eq_sum_wcc D',
        ← arcCount_eq_sum_wcc D', ← hCount_eq_sum_wcc D'] at hsum
      have harc_D : D.arcCount = D'.arcCount + 1 := by
        rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
        have hins : Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2) =
            insert (u, v) (Finset.univ.filter fun p : V × V ↦ D'.Adj p.1 p.2) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Prod.mk.injEq, D']
          exact ⟨fun h ↦ by by_cases heq : a = u ∧ b = v
                            · exact .inl heq
                            · exact .inr ⟨h, heq⟩,
            fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ huv) (fun h' ↦ h'.1)⟩
        have hnot : (u, v) ∉ Finset.univ.filter fun p : V × V ↦ D'.Adj p.1 p.2 := by
          simp [D']
        rw [hins, Finset.card_insert_of_notMem hnot]
      have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
        obtain ⟨F, hF, hFcard⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
        rw [← hFcard]
        refine Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet ?_
        rw [Digraph.isFeedbackVertexSet_iff] at hF ⊢
        intro a haa
        have hno_cross : ∀ x y : V, D.Adj x y → x ∈ (D'.toWCC v).carrier →
            y ∈ (D'.toWCC v).carrier := fun x y hxy hx ↦ by
          by_cases heq : x = u ∧ y = v
          · exact (hw_ne (heq.1 ▸ hx)).elim
          · exact Digraph.WCC.mem_carrier_of_adj_left hx (show D'.Adj x y from ⟨hxy, heq⟩)
        have hstay_v : ∀ {x y : (Fᶜ : Set V)}, ReflTransGen (D.induce Fᶜ).Adj x y →
            x.1 ∈ (D'.toWCC v).carrier → y.1 ∈ (D'.toWCC v).carrier := by
          intro x y hxy; induction hxy with
          | refl => exact id
          | @tail p q _ hpq ih =>
            exact fun hx ↦ hno_cross p.1 q.1 (Digraph.induce_adj.mp hpq) (ih hx)
        have hstay_u : ∀ {x y : (Fᶜ : Set V)}, ReflTransGen (D.induce Fᶜ).Adj x y →
            y.1 ∈ (D'.toWCC u).carrier → x.1 ∈ (D'.toWCC u).carrier := by
          intro x y hxy; induction hxy with
          | refl => exact id
          | @tail p q _ hpq ih =>
            intro hq; refine ih ?_
            by_cases heq : p.1 = u ∧ q.1 = v
            · exact (hw_ne (hq.symm.trans (heq.2 ▸ rfl))).elim
            · exact Digraph.WCC.mem_carrier_of_adj_right hq
                (show D'.Adj p.1 q.1 from ⟨Digraph.induce_adj.mp hpq, heq⟩)
        have hlift : ∀ {x y : (Fᶜ : Set V)},
            (D.induce Fᶜ).Adj x y →
            (x.1 ∈ (D'.toWCC a.1).carrier ∧ y.1 ∈ (D'.toWCC a.1).carrier) →
            (D'.induce Fᶜ).Adj x y := fun hxy ⟨hx, hy⟩ ↦ by
          refine Digraph.induce_adj.mpr ⟨Digraph.induce_adj.mp hxy, fun ⟨hu, hv⟩ ↦ ?_⟩
          have hx' : D'.toWCC u = D'.toWCC a.1 := Digraph.WCC.mem_carrier.mp (hu ▸ hx)
          have hy' : D'.toWCC v = D'.toWCC a.1 := Digraph.WCC.mem_carrier.mp (hv ▸ hy)
          exact hw_ne (hx'.trans hy'.symm)
        have htrans : ∀ {x y : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj x y →
            x.1 ∈ (D'.toWCC a.1).carrier → y.1 ∈ (D'.toWCC a.1).carrier →
            TransGen (D'.induce Fᶜ).Adj x y := by
          intro x y hxy hx hy
          induction hxy with
          | @single z h => exact .single (hlift h ⟨hx, hy⟩)
          | @tail p q hxp hpq ih =>
            have hp : p.1 ∈ (D'.toWCC a.1).carrier := by
              rcases hreach_uv a.1 with ha_u | ha_v
              · exact Digraph.WCC.mem_carrier.mpr
                  ((Digraph.WCC.mem_carrier.mp
                    (hstay_u (ReflTransGen.single hpq) (ha_u ▸ hy))).trans ha_u.symm)
              · exact Digraph.WCC.mem_carrier.mpr
                  ((Digraph.WCC.mem_carrier.mp
                    (hstay_v hxp.to_reflTransGen (ha_v ▸ hx))).trans ha_v.symm)
            exact (ih hp).tail (hlift hpq ⟨hp, hy⟩)
        exact hF a (htrans haa rfl rfl)
      have hwcc_card : Fintype.card D'.WCC = 2 := by
        have hpair : (Finset.univ : Finset D'.WCC) = {D'.toWCC u, D'.toWCC v} := by
          ext W; simp [hcov_wcc W]
        rw [← Finset.card_univ, hpair, Finset.card_pair hw_ne]
      have hh_le : hCount D' ≤ 2 := by
        classical
        have hsub : hCount D' ≤ Fintype.card D'.WCC := by
          rw [hCount_eq_card_filter]; exact Finset.card_filter_le _ _
        omega
      rcases Nat.le_iff_lt_or_eq.mp hh_le with hlt1 | h2
      · have hlt_D := hmin.lt_seven_mul_fvs
        have hcA := claimA_hCount_eq_zero hmin
        omega
      · have hall_H : ∀ W : D'.WCC, InClassH (D'.induce W.carrier) := by
          intro W; by_contra hnH
          have hlt2 : hCount D' < 2 := by
            rw [hCount_eq_card_filter, ← hwcc_card]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
                have hmem : W ∈ Finset.univ.filter fun W : D'.WCC ↦
                    InClassH (D'.induce W.carrier) := heq.symm ▸ Finset.mem_univ W
                exact hnH (Finset.mem_filter.mp hmem).2⟩)
          omega
        let S₁ := (D'.toWCC u).carrier
        let S₂ := (D'.toWCC v).carrier
        have hdisj : Disjoint S₁ S₂ := Digraph.WCC.disjoint_carrier_of_ne hw_ne
        have hcov : S₁ ∪ S₂ = Set.univ := by
          ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, S₁, S₂]
          exact hreach_uv w
        have hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) →
            D.Adj a b → a = u ∧ b = v := by
          intro a b hs hab
          by_contra hne
          have hadj' : D'.Adj a b := ⟨hab, hne⟩
          have heq := Digraph.toWCC_eq_of_adj hadj'
          rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hw_ne (ha.symm.trans (heq.trans hb))
          · exact hw_ne (hb.symm.trans (heq.symm.trans ha))
        have hiso₁ : (D'.induce S₁).Iso (D.induce S₁) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              intro a b; simp only [Equiv.refl_apply, Digraph.induce_adj]
              change D.Adj a.1 b.1 ↔ (D.Adj a.1 b.1 ∧ ¬ (a.1 = u ∧ b.1 = v))
              exact ⟨fun h ↦ ⟨h, fun ⟨_, hb⟩ ↦
                hw_ne (Digraph.WCC.mem_carrier.mp (hb ▸ b.2)).symm⟩, fun h ↦ h.1⟩ }
        have hiso₂ : (D'.induce S₂).Iso (D.induce S₂) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              intro a b; simp only [Equiv.refl_apply, Digraph.induce_adj]
              change D.Adj a.1 b.1 ↔ (D.Adj a.1 b.1 ∧ ¬ (a.1 = u ∧ b.1 = v))
              exact ⟨fun h ↦ ⟨h, fun ⟨ha, _⟩ ↦
                hw_ne (Digraph.WCC.mem_carrier.mp (ha ▸ a.2))⟩, fun h ↦ h.1⟩ }
        have hInH : InClassH D := .join S₁ S₂ hdisj hcov u v rfl rfl huv hcross
          ((hall_H (D'.toWCC u)).iso hiso₁) ((hall_H (D'.toWCC v)).iso hiso₂)
        exact claimA_not_inClassH hmin hInH
  · have hEq : D.toSimpleGraphInclusive.deleteEdges {e} = D.toSimpleGraphInclusive := by
      ext a b; simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hab hs; exact he (hs ▸ (D.toSimpleGraphInclusive.mem_edgeSet.mpr hab))
    rw [hEq]; exact (claimA_connected hmin).preconnected

/-- Because `UG(D)` is 2-edge-connected, every proper nonempty vertex subset `S` has at least `2`
incident boundary arcs in `D`. -/
theorem claimA_two_le_boundary_arcs {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    2 ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  let B := boundaryFinset D S
  have hB_ge : 2 ≤ B.card := by
    by_contra hlt
    have hSc : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h; apply hnu; rw [← Finset.compl_empty, ← h, compl_compl])
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨t₀, ht₀⟩ := hSc
    have hnot_reach : ∀ e : Sym2 V,
        (∀ p ∈ B, e = s(p.1, p.2)) →
        ¬ (D.toSimpleGraphInclusive.deleteEdges {e}).Reachable s₀ t₀ := fun e he ⟨w⟩ ↦ by
      have hstay : ∀ {a b : V}, (D.toSimpleGraphInclusive.deleteEdges {e}).Walk a b →
          a ∈ S → b ∈ S := by
        intro a b p; induction p with
        | nil => exact id
        | @cons a b c hadj _ ih =>
          intro ha; refine ih ?_
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          by_contra hb
          have hpB : (a, b) ∈ B ∨ (b, a) ∈ B := by
            rcases hadj.1.2 with hab | hba
            · exact .inl (mem_boundaryFinset.mpr ⟨hab, .inl ⟨ha, hb⟩⟩)
            · exact .inr (mem_boundaryFinset.mpr ⟨hba, .inr ⟨hb, ha⟩⟩)
          rcases hpB with hp | hp
          · exact hadj.2 (he (a, b) hp).symm
          · exact hadj.2 (Sym2.eq_swap.trans (he (b, a) hp).symm)
      exact (Finset.mem_compl.mp ht₀) (hstay w hs₀)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : B.card ≤ 1) with h0 | h1
    · have hempty : B = ∅ := Finset.card_eq_zero.mp h0
      have hpre := (SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp
        (claimA_two_edge_connected hmin)) s(s₀, t₀)
      exact hnot_reach s(s₀, t₀) (fun p hp ↦ (Finset.notMem_empty p (hempty ▸ hp)).elim)
        (hpre s₀ t₀)
    · obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_eq_one.mp h1
      have hpre := (SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp
        (claimA_two_edge_connected hmin)) s(u, v)
      exact hnot_reach s(u, v) (fun p hp ↦ by
        rw [huv, Finset.mem_singleton] at hp; rw [hp]) (hpre s₀ t₀)
  rw [← boundaryFinset_card]; exact hB_ge

/-- **Claim B**: a minimal counterexample `D` has at least `4` vertices. -/
theorem claimB_four_le_card {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : 4 ≤ Fintype.card V := by
  by_contra hlt
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by
    have h0 : D.feedbackVertexNumber = 0 := Digraph.feedbackVertexNumber_eq_zero_iff.mpr hacyc
    have hfv := hmin.lt_seven_mul_fvs
    rw [h0] at hfv; omega
  have hn3 : Fintype.card V = 3 := by
    by_contra hne3
    have hle2 : Fintype.card V ≤ 2 := by omega
    let n := Fintype.card V
    let E : Digraph (Fin n) := D.mapEquiv (Fintype.equivFin V)
    let φ : D.Iso E := D.isoMapEquiv (Fintype.equivFin V)
    have hE_or : E.IsOriented := φ.isOriented_iff.mp hmin.isOriented
    have hE_not_acyc : ¬ E.IsAcyclic := fun h ↦ hnot_acyc (φ.isAcyclic_iff.mpr h)
    apply hE_not_acyc
    intro v hvv
    have hstep : ∀ {a b : Fin n}, TransGen E.Adj a b → a ≠ b ∧ E.Adj a b := by
      intro a b hab; induction hab with
      | single h => exact ⟨hE_or.isLoopless.ne_of_adj h, h⟩
      | @tail x y _ hyz ih =>
        have hxy : x ≠ y := hE_or.isLoopless.ne_of_adj hyz
        have hax : a ≠ x := ih.1
        have : a = y := by omega
        subst this; exact (hE_or.not_adj_symm ih.2 hyz).elim
    exact (hstep hvv).1 rfl
  let e : V ≃ Fin 3 := (Fintype.equivFin V).trans (finCongr hn3)
  let E : Digraph (Fin 3) := D.mapEquiv e
  let φ : D.Iso E := D.isoMapEquiv e
  have hE_or : E.IsOriented := φ.isOriented_iff.mp hmin.isOriented
  have hE_not_acyc : ¬ E.IsAcyclic := fun h ↦ hnot_acyc (φ.isAcyclic_iff.mpr h)
  have htri : ∃ a b c : Fin 3, E.Adj a b ∧ E.Adj b c ∧ E.Adj c a := by
    by_contra hno; push Not at hno
    apply hE_not_acyc
    intro v hvv
    have hinv : ∀ {a b : Fin 3}, TransGen E.Adj a b →
        a ≠ b ∧ (E.Adj a b ∨ ∃ w : Fin 3, E.Adj a w ∧ E.Adj w b) := by
      intro a b hab; induction hab with
      | single h => exact ⟨hE_or.isLoopless.ne_of_adj h, .inl h⟩
      | @tail x y _ hyz ih =>
        rcases ih with ⟨hax, hax_e | ⟨w, haw, hwx⟩⟩
        · have hyx : y ≠ a := fun h ↦ hE_or.not_adj_symm hax_e (h ▸ hyz)
          exact ⟨hyx.symm, .inr ⟨x, hax_e, hyz⟩⟩
        · have haw_ne : a ≠ w := hE_or.isLoopless.ne_of_adj haw
          have hwx_ne : w ≠ x := hE_or.isLoopless.ne_of_adj hwx
          have hxy_ne : x ≠ y := hE_or.isLoopless.ne_of_adj hyz
          have hax_ne : a ≠ x := fun h ↦ hE_or.not_adj_symm haw (h ▸ hwx)
          have hwy_ne : w ≠ y := fun h ↦ hE_or.not_adj_symm hwx (h ▸ hyz)
          have hy_eq : y = a := by
            fin_cases a <;> fin_cases w <;> fin_cases x <;> fin_cases y <;> simp_all
          exact (hno a w x haw hwx (hy_eq ▸ hyz)).elim
    exact (hinv hvv).1 rfl
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have hne_ab : a ≠ b := hE_or.isLoopless.ne_of_adj hab
  have hne_bc : b ≠ c := hE_or.isLoopless.ne_of_adj hbc
  have hne_ca : c ≠ a := hE_or.isLoopless.ne_of_adj hca
  let g : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  have hg_inj : Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let σ : Fin 3 ≃ Fin 3 := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  let ψ : E.Iso H1 :=
    { toEquiv := σ.symm
      map_rel_iff' := by
        intro u v
        obtain ⟨i, rfl⟩ := σ.surjective u
        obtain ⟨j, rfl⟩ := σ.surjective v
        simp only [Equiv.symm_apply_apply, H1_adj]
        change (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 0) ↔ E.Adj (g i) (g j)
        fin_cases i <;> fin_cases j <;> dsimp only [g]
        · exact iff_of_false (by decide) (hE_or.isLoopless a)
        · exact iff_of_true (by decide) hab
        · exact iff_of_false (by decide) (hE_or.not_adj_symm hca)
        · exact iff_of_false (by decide) (hE_or.not_adj_symm hab)
        · exact iff_of_false (by decide) (hE_or.isLoopless b)
        · exact iff_of_true (by decide) hbc
        · exact iff_of_true (by decide) hca
        · exact iff_of_false (by decide) (hE_or.not_adj_symm hbc)
        · exact iff_of_false (by decide) (hE_or.isLoopless c) }
  exact claimA_not_inClassH hmin (.of_iso_H1 ⟨φ.trans ψ⟩)

end ClaimAB

end Papers.arxiv_2512_01676
