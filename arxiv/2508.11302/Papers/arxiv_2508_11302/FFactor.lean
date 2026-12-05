module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Tutte's $f$-Factor Theorem and Parity Congruence

This module formalizes Tutte's $f$-factor theorem and parity congruence on `SimpleGraph.HasGFFactor`
(from `PaperLib.Combinatorics.GraphFactor.ParityFactor`), together with vertex-subset weight
sums, crossing edge sets and counts, deleted-graph degree sums, $f$-odd connected components,
Tutte's $f$-factor deficiency $\delta(S, T)$, single-vertex removal bounds, and the modulo-$2$
congruence $\delta(S, T) \equiv f(V(G)) \pmod{2}$, in Lean with standard Lean axioms by reduction to
`SimpleGraph.tutte`.

## Main declarations

- `Papers.arxiv_2508_11302.fSum`, `Papers.arxiv_2508_11302.edgeBetween`,
  `Papers.arxiv_2508_11302.edgeCountBetween`, `Papers.arxiv_2508_11302.degSumDelete`:
  weight sums, crossing edges/counts, edge-connectivity bounds, and deleted-graph degree sums.
- `Papers.arxiv_2508_11302.disjoint_image_supp`,
  `Papers.arxiv_2508_11302.pairwise_disjoint_image_supp`,
  `Papers.arxiv_2508_11302.iUnion_image_supp_eq_compl`,
  `Papers.arxiv_2508_11302.IsFOddComponent`, `Papers.arxiv_2508_11302.oddFComponentsCard`,
  `Papers.arxiv_2508_11302.tutteDeficiency`: component partitions, $f$-odd components, $q(S, T)$,
  and $\delta(S, T)$.
- `Papers.arxiv_2508_11302.tutteDeficiency_modEq_two` and
  `Papers.arxiv_2508_11302.hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg`.

## Source correspondence

Section 2 (lines 123–174) of `arXiv:2508.11302v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

open Function SimpleGraph
open scoped BigOperators

private abbrev DelVerts {W : Type*} (H : SimpleGraph W) (U : Set W) :=
  ((⊤ : H.Subgraph).deleteVerts U).verts

private abbrev DelGraph {W : Type*} (H : SimpleGraph W) (U : Set W) :=
  ((⊤ : H.Subgraph).deleteVerts U).coe

private theorem deleteVerts_top_coe_adj {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : DelVerts H U} : (DelGraph H U).Adj a b ↔ H.Adj a.1 b.1 := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.1 b.1 ↔ H.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, h⟩⟩

private theorem connectedComponentMk_supp_eq {α : Type*} {H : SimpleGraph α} {P : Set α}
    {r : α} (hr : r ∈ P) (hclosed : ∀ ⦃a b⦄, a ∈ P → H.Adj a b → b ∈ P)
    (hconn : ∀ a ∈ P, H.Reachable r a) : (H.connectedComponentMk r).supp = P := by
  have hwalk : ∀ {a b}, H.Walk a b → a ∈ P → b ∈ P := by
    intro a b p; induction p with
    | nil => exact id | cons hab _ ih => exact fun ha ↦ ih (hclosed ha hab)
  ext z; rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
  exact ⟨fun ⟨p⟩ ↦ hwalk p hr, hconn z⟩

private theorem finite_dart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

private theorem finsum_mem_const_one {α : Type*} [Finite α] (X : Set α) :
    (∑ᶠ _ ∈ X, (1 : ℕ)) = X.ncard := by
  classical
  have hX : X.Finite := Set.toFinite X
  conv_lhs => rw [← hX.coe_toFinset]
  rw [finsum_mem_coe_finset, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card X hX]

private theorem ncard_inter_add_ncard_sdiff {α : Type*} [Finite α] (A B : Set α) :
    (A ∩ B).ncard + (A \ B).ncard = A.ncard := by
  have hd : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]

/-! ### 1. Vertex-Set Weight Sums -/

/-- The sum $\sum_{x \in X} f(x)$ of a vertex weight function `f : V → ℕ` over `X : Set V`. -/
noncomputable def fSum {V : Type*} (f : V → ℕ) (X : Set V) : ℕ := ∑ᶠ x ∈ X, f x

/-- Definitional expansion of `fSum`. -/
theorem fSum_def {V : Type*} (f : V → ℕ) (X : Set V) : fSum f X = ∑ᶠ x ∈ X, f x := rfl

/-- The weight sum over the empty set is `0`. -/
@[simp, grind =]
theorem fSum_empty {V : Type*} (f : V → ℕ) : fSum f ∅ = 0 := finsum_mem_empty

/-- The weight sum over a singleton `{v}` equals `f v`. -/
@[simp, grind =]
theorem fSum_singleton {V : Type*} (f : V → ℕ) (v : V) : fSum f {v} = f v := finsum_mem_singleton

/-- The weight sum over a coerced `Finset` agrees with `Finset.sum`. -/
@[simp, grind =]
theorem fSum_coe_finset {V : Type*} (f : V → ℕ) (S : Finset V) :
    fSum f (S : Set V) = ∑ x ∈ S, f x := finsum_mem_coe_finset f S

/-- Additivity of `fSum` over a disjoint union of sets on a finite vertex type. -/
theorem fSum_union_disjoint {V : Type*} [Finite V] (f : V → ℕ) {X Y : Set V}
    (hXY : Disjoint X Y) : fSum f (X ∪ Y) = fSum f X + fSum f Y :=
  finsum_mem_union hXY (Set.toFinite X) (Set.toFinite Y)

/-- Removing `x ∈ X` decreases `fSum f X` by `f x` (additive form). -/
theorem fSum_sdiff_singleton_add {V : Type*} [Finite V] (f : V → ℕ) {X : Set V} {x : V}
    (hx : x ∈ X) : fSum f (X \ {x}) + f x = fSum f X := by
  have h := finsum_mem_add_sdiff (f := f) (Set.singleton_subset_iff.mpr hx) (Set.toFinite X)
  rwa [finsum_mem_singleton, add_comm] at h

/-- Removing `x ∈ X` yields `fSum f X - f x`. -/
theorem fSum_sdiff_singleton {V : Type*} [Finite V] (f : V → ℕ) {X : Set V} {x : V}
    (hx : x ∈ X) : fSum f (X \ {x}) = fSum f X - f x := by
  have := fSum_sdiff_singleton_add f hx; omega

/-- Pointwise lower bound `c ≤ f x` on `X` yields `c * X.ncard ≤ fSum f X`. -/
theorem ncard_mul_le_fSum {V : Type*} [Finite V] {f : V → ℕ} {X : Set V} {c : ℕ}
    (hc : ∀ x ∈ X, c ≤ f x) : c * X.ncard ≤ fSum f X := by
  classical
  have hX : X.Finite := Set.toFinite X
  have hf : fSum f X = ∑ x ∈ hX.toFinset, f x := by rw [← fSum_coe_finset, hX.coe_toFinset]
  rw [hf, Set.ncard_eq_toFinset_card X hX, mul_comm]
  exact Finset.card_nsmul_le_sum hX.toFinset _ c fun x hx ↦ hc x (hX.mem_toFinset.mp hx)

/-- Pointwise upper bound `f x ≤ c` on `X` yields `fSum f X ≤ c * X.ncard`. -/
theorem fSum_le_ncard_mul {V : Type*} [Finite V] {f : V → ℕ} {X : Set V} {c : ℕ}
    (hc : ∀ x ∈ X, f x ≤ c) : fSum f X ≤ c * X.ncard := by
  classical
  have hX : X.Finite := Set.toFinite X
  have hf : fSum f X = ∑ x ∈ hX.toFinset, f x := by rw [← fSum_coe_finset, hX.coe_toFinset]
  rw [hf, Set.ncard_eq_toFinset_card X hX, mul_comm]
  exact Finset.sum_le_card_nsmul hX.toFinset _ c fun x hx ↦ hc x (hX.mem_toFinset.mp hx)

/-! ### 3. Crossing Edges and Edge-Connectivity Lower Bound -/

/-- The set $E_G(X, Y)$ of edges of `G` with one endpoint in `X` and the other in `Y`. -/
def edgeBetween {V : Type*} (G : SimpleGraph V) (X Y : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)}

/-- Definitional expansion of `edgeBetween`. -/
theorem edgeBetween_def {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    edgeBetween G X Y = {e ∈ G.edgeSet | ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)} := rfl

/-- Membership characterization for `edgeBetween`. -/
@[simp, grind =]
theorem mem_edgeBetween_iff {V : Type*} {G : SimpleGraph V} {X Y : Set V} {e : Sym2 V} :
    e ∈ edgeBetween G X Y ↔ e ∈ G.edgeSet ∧ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) := Iff.rfl

/-- Displayed-pair membership in `edgeBetween G X Y`. -/
theorem sym2_mem_edgeBetween_iff {V : Type*} {G : SimpleGraph V} {X Y : Set V} {u v : V} :
    s(u, v) ∈ edgeBetween G X Y ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := by
  rw [mem_edgeBetween_iff, mem_edgeSet]; refine and_congr Iff.rfl ⟨fun ⟨x, hx, y, hy, heq⟩ ↦ ?_,
    fun h ↦ h.elim (fun ⟨hu, hv⟩ ↦ ⟨u, hu, v, hv, rfl⟩)
      fun ⟨hu, hv⟩ ↦ ⟨v, hv, u, hu, Sym2.eq_swap⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨hx, hy⟩;
    exact Or.inr ⟨hy, hx⟩]

/-- Symmetry of `edgeBetween` in its two vertex-set arguments. -/
theorem edgeBetween_comm {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    edgeBetween G X Y = edgeBetween G Y X := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v => simp only [sym2_mem_edgeBetween_iff, or_comm]

/-- No edges join the empty set on the left. -/
@[simp, grind =]
theorem edgeBetween_empty_left {V : Type*} (G : SimpleGraph V) (Y : Set V) :
    edgeBetween G ∅ Y = ∅ := by ext e; simp [edgeBetween]

/-- No edges join the empty set on the right. -/
@[simp, grind =]
theorem edgeBetween_empty_right {V : Type*} (G : SimpleGraph V) (X : Set V) :
    edgeBetween G X ∅ = ∅ := by ext e; simp [edgeBetween]

/-- `edgeBetween` distributes over binary union in the left argument. -/
theorem edgeBetween_union_left {V : Type*} (G : SimpleGraph V) (X₁ X₂ Y : Set V) :
    edgeBetween G (X₁ ∪ X₂) Y = edgeBetween G X₁ Y ∪ edgeBetween G X₂ Y := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v => simp only [sym2_mem_edgeBetween_iff, Set.mem_union]; tauto

/-- The number $e_G(X, Y)$ of edges of `G` joining `X` to `Y`. -/
noncomputable def edgeCountBetween {V : Type*} (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  (edgeBetween G X Y).ncard

/-- Definitional expansion of `edgeCountBetween`. -/
theorem edgeCountBetween_def {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    edgeCountBetween G X Y = (edgeBetween G X Y).ncard := rfl

/-- Symmetry of `edgeCountBetween` in its two vertex-set arguments. -/
theorem edgeCountBetween_comm {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    edgeCountBetween G X Y = edgeCountBetween G Y X := by
  rw [edgeCountBetween_def, edgeBetween_comm, ← edgeCountBetween_def]

/-- The number of edges joining the empty set on the left is `0`. -/
@[simp, grind =]
theorem edgeCountBetween_empty_left {V : Type*} (G : SimpleGraph V) (Y : Set V) :
    edgeCountBetween G ∅ Y = 0 := by simp [edgeCountBetween]

/-- The number of edges joining the empty set on the right is `0`. -/
@[simp, grind =]
theorem edgeCountBetween_empty_right {V : Type*} (G : SimpleGraph V) (X : Set V) :
    edgeCountBetween G X ∅ = 0 := by simp [edgeCountBetween]

private theorem disjoint_edgeBetween_left {V : Type*} (G : SimpleGraph V) {X₁ X₂ Y : Set V}
    (h12 : Disjoint X₁ X₂) (hY : Disjoint (X₁ ∪ X₂) Y) :
    Disjoint (edgeBetween G X₁ Y) (edgeBetween G X₂ Y) := by
  rw [Set.disjoint_left]; intro e he₁ he₂; induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨-, (⟨hu₁, _⟩ | ⟨_, hv₁⟩)⟩ := sym2_mem_edgeBetween_iff.mp he₁ <;>
    obtain ⟨-, (⟨hu₂, hvY'⟩ | ⟨huY', hv₂⟩)⟩ := sym2_mem_edgeBetween_iff.mp he₂
    · exact Set.disjoint_left.mp h12 hu₁ hu₂
    · exact Set.disjoint_left.mp hY (Or.inl hu₁) huY'
    · exact Set.disjoint_left.mp hY (Or.inl hv₁) hvY'
    · exact Set.disjoint_left.mp h12 hv₁ hv₂

/-- Additivity of `edgeCountBetween` in the left argument for disjoint vertex sets. -/
theorem edgeCountBetween_union_left {V : Type*} [Finite V] (G : SimpleGraph V) {X₁ X₂ Y : Set V}
    (h12 : Disjoint X₁ X₂) (hY : Disjoint (X₁ ∪ X₂) Y) :
    edgeCountBetween G (X₁ ∪ X₂) Y = edgeCountBetween G X₁ Y + edgeCountBetween G X₂ Y := by
  rw [edgeCountBetween_def, edgeBetween_union_left,
    Set.ncard_union_eq (disjoint_edgeBetween_left G h12 hY) (Set.toFinite _) (Set.toFinite _),
    ← edgeCountBetween_def, ← edgeCountBetween_def]

/-- Additivity of `edgeCountBetween` in the right argument for disjoint vertex sets. -/
theorem edgeCountBetween_union_right {V : Type*} [Finite V] (G : SimpleGraph V) {X Y₁ Y₂ : Set V}
    (h12 : Disjoint Y₁ Y₂) (hX : Disjoint X (Y₁ ∪ Y₂)) :
    edgeCountBetween G X (Y₁ ∪ Y₂) = edgeCountBetween G X Y₁ + edgeCountBetween G X Y₂ := by
  rw [edgeCountBetween_comm, edgeCountBetween_union_left G h12 hX.symm,
    edgeCountBetween_comm G Y₁, edgeCountBetween_comm G Y₂]

/-- Additivity of `edgeCountBetween` over a finite pairwise-disjoint indexed union on the left. -/
theorem edgeCountBetween_iUnion_left {V ι : Type*} [Finite V] [Finite ι] (G : SimpleGraph V)
    {t : ι → Set V} {Y : Set V} (ht : Pairwise (Disjoint on t)) (hY : ∀ i, Disjoint (t i) Y) :
    edgeCountBetween G (⋃ i, t i) Y = ∑ᶠ i, edgeCountBetween G (t i) Y := by
  classical
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype V := Fintype.ofFinite V
  have heq : edgeBetween G (⋃ i, t i) Y = ⋃ i, edgeBetween G (t i) Y := by
    ext e; induction e using Sym2.inductionOn with | _ u v =>
      simp only [sym2_mem_edgeBetween_iff, Set.mem_iUnion]
      exact ⟨fun ⟨huv, h⟩ ↦ h.elim (fun ⟨⟨i, hi⟩, hv⟩ ↦ ⟨i, huv, Or.inl ⟨hi, hv⟩⟩)
          (fun ⟨hu, ⟨i, hi⟩⟩ ↦ ⟨i, huv, Or.inr ⟨hu, hi⟩⟩),
        fun ⟨i, huv, h⟩ ↦ ⟨huv, h.imp (fun ⟨hi, hv⟩ ↦ ⟨⟨i, hi⟩, hv⟩)
          fun ⟨hu, hi⟩ ↦ ⟨hu, ⟨i, hi⟩⟩⟩⟩
  have hpw : Pairwise (Disjoint on fun i ↦ edgeBetween G (t i) Y) := fun i j hij ↦
    disjoint_edgeBetween_left G (ht hij) (Set.disjoint_union_left.mpr ⟨hY i, hY j⟩)
  have hfin : (⋃ i, edgeBetween G (t i) Y).toFinset =
      Finset.univ.biUnion fun i ↦ (edgeBetween G (t i) Y).toFinset := by ext; simp
  rw [edgeCountBetween_def, heq, finsum_eq_sum_of_fintype, Set.ncard_eq_toFinset_card', hfin,
    Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Set.ncard_eq_toFinset_card', ← edgeCountBetween_def]
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun _ h1 h2 ↦ Set.disjoint_left.mp (hpw hij) (Set.mem_toFinset.mp h1)
      (Set.mem_toFinset.mp h2)

/-- For disjoint vertex subsets `X` and `Y` of a finite graph `G`, `edgeCountBetween G X Y` equals
the sum over `x ∈ X` of `(G.neighborSet x ∩ Y).ncard`. -/
theorem edgeCountBetween_eq_sum_ncard {V : Type*} [Finite V] (G : SimpleGraph V) {X Y : Set V}
    (hXY : Disjoint X Y) : edgeCountBetween G X Y = ∑ᶠ x ∈ X, (G.neighborSet x ∩ Y).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : (Σ x : X, ↑(G.neighborSet x.1 ∩ Y)) → edgeBetween G X Y :=
    fun ⟨x, y⟩ ↦ ⟨s(x.1, y.1), sym2_mem_edgeBetween_iff.mpr ⟨y.2.1, Or.inl ⟨x.2, y.2.2⟩⟩⟩
  have hf_bij : Bijective f := ⟨fun ⟨⟨x₁, hx₁⟩, ⟨_, _, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _, hy₂Y⟩⟩ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (Set.disjoint_left.mp hXY hx₁ hy₂Y).elim,
    fun ⟨_, hG, x, hx, y, hy, heq⟩ ↦ by
      subst heq; rw [mem_edgeSet] at hG; exact ⟨⟨⟨x, hx⟩, ⟨y, hG, hy⟩⟩, rfl⟩⟩
  rw [edgeCountBetween_def, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_sigma, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- For `v ∉ Y`, the number of edges between `{v}` and `Y` is `(G.neighborSet v ∩ Y).ncard`. -/
theorem edgeCountBetween_singleton_left {V : Type*} [Finite V] (G : SimpleGraph V) {v : V}
    {Y : Set V} (hv : v ∉ Y) : edgeCountBetween G {v} Y = (G.neighborSet v ∩ Y).ncard := by
  rw [edgeCountBetween_eq_sum_ncard G (Set.disjoint_singleton_left.mpr hv), finsum_mem_singleton]

/-- In a finite `k`-edge-connected graph `G`, every proper nonempty vertex subset `X` has at least
`k` edges joining `X` to `Xᶜ`. -/
theorem le_edgeCountBetween_compl_of_isEdgeConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hconn : G.IsEdgeConnected k) {X : Set V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    k ≤ edgeCountBetween G X Xᶜ := by
  obtain ⟨u, hu⟩ := hX; obtain ⟨v, hv⟩ := hXc; by_contra! hlt
  have henc : (edgeBetween G X Xᶜ).encard < (k : ℕ∞) := by
    rw [← (Set.toFinite _).cast_ncard_eq, ← edgeCountBetween_def]; exact_mod_cast hlt
  obtain ⟨p⟩ := isEdgeConnected_iff.mp hconn henc u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart X hu hv
  have hadj := deleteEdges_adj.mp d.adj
  exact hadj.2 (sym2_mem_edgeBetween_iff.mpr ⟨hadj.1, Or.inl ⟨hd1, hd2⟩⟩)

/-! ### 4. Deleted-Graph Degree Sums -/

/-- Deleted-graph degree sum $\deg_{G - S}(T) = \sum_{y \in T} |N_G(y) \setminus S|$. -/
noncomputable def degSumDelete {V : Type*} (G : SimpleGraph V) (S T : Set V) : ℕ :=
  ∑ᶠ y ∈ T, (G.neighborSet y \ S).ncard

/-- Definitional expansion of `degSumDelete`. -/
theorem degSumDelete_def {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    degSumDelete G S T = ∑ᶠ y ∈ T, (G.neighborSet y \ S).ncard := rfl

/-- The deleted-degree sum over `T = ∅` is `0`. -/
@[simp, grind =]
theorem degSumDelete_empty_right {V : Type*} (G : SimpleGraph V) (S : Set V) :
    degSumDelete G S ∅ = 0 := finsum_mem_empty

/-- The deleted-degree sum over `{y}` is `(G.neighborSet y \ S).ncard`. -/
@[simp, grind =]
theorem degSumDelete_singleton_right {V : Type*} (G : SimpleGraph V) (S : Set V) (y : V) :
    degSumDelete G S {y} = (G.neighborSet y \ S).ncard := finsum_mem_singleton

/-- When `S = ∅`, `degSumDelete G ∅ T` sums `(G.neighborSet y).ncard` over `y ∈ T`. -/
@[simp, grind =]
theorem degSumDelete_empty_left {V : Type*} (G : SimpleGraph V) (T : Set V) :
    degSumDelete G ∅ T = ∑ᶠ y ∈ T, (G.neighborSet y).ncard := by simp [degSumDelete]

/-- Additivity of `degSumDelete` over a disjoint union in its second argument. -/
theorem degSumDelete_union_right {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    {T₁ T₂ : Set V} (h12 : Disjoint T₁ T₂) :
    degSumDelete G S (T₁ ∪ T₂) = degSumDelete G S T₁ + degSumDelete G S T₂ :=
  finsum_mem_union h12 (Set.toFinite T₁) (Set.toFinite T₂)

/-- Removing `y ∈ T` decreases `degSumDelete G S T` by `(G.neighborSet y \ S).ncard` (additive). -/
theorem degSumDelete_sdiff_singleton_add {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    {T : Set V} {y : V} (hy : y ∈ T) :
    degSumDelete G S (T \ {y}) + (G.neighborSet y \ S).ncard = degSumDelete G S T := by
  have h := finsum_mem_add_sdiff (f := fun z ↦ (G.neighborSet z \ S).ncard)
    (Set.singleton_subset_iff.mpr hy) (Set.toFinite T)
  rwa [finsum_mem_singleton, add_comm] at h

/-- Removing `y ∈ T` yields `degSumDelete G S T - (G.neighborSet y \ S).ncard`. -/
theorem degSumDelete_sdiff_singleton {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    {T : Set V} {y : V} (hy : y ∈ T) :
    degSumDelete G S (T \ {y}) = degSumDelete G S T - (G.neighborSet y \ S).ncard := by
  have := degSumDelete_sdiff_singleton_add G S hy; omega

/-- When `U` is disjoint from `S` and `T`,
$\deg_{G - S}(T) = \deg_{G - (S \cup U)}(T) + e_G(T, U)$. -/
theorem degSumDelete_eq_add_edgeCountBetween {V : Type*} [Finite V] (G : SimpleGraph V)
    {S T U : Set V} (hSU : Disjoint S U) (hTU : Disjoint T U) :
    degSumDelete G S T =
      (∑ᶠ y ∈ T, (G.neighborSet y \ (S ∪ U)).ncard) + edgeCountBetween G T U := by
  rw [degSumDelete_def, edgeCountBetween_eq_sum_ncard G hTU,
    ← finsum_mem_add_distrib (Set.toFinite T)]
  refine finsum_mem_congr rfl fun y _ ↦ ?_
  have hi : (G.neighborSet y \ S) ∩ U = G.neighborSet y ∩ U := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨hz, _⟩, hzU⟩ ↦ ⟨hz, hzU⟩,
      fun ⟨hz, hzU⟩ ↦ ⟨⟨hz, fun hzS ↦ Set.disjoint_left.mp hSU hzS hzU⟩, hzU⟩⟩
  have hs : (G.neighborSet y \ S) \ U = G.neighborSet y \ (S ∪ U) := by
    ext; simp [Set.mem_sdiff, not_or, and_assoc]
  have h := (ncard_inter_add_ncard_sdiff (G.neighborSet y \ S) U).symm
  rw [hi, hs, add_comm] at h; exact h

private theorem finsum_ncard_neighborSet_inter_self {V : Type*} [Finite V] (G : SimpleGraph V)
    (T : Set V) : (∑ᶠ y ∈ T, (G.neighborSet y ∩ T).ncard) = 2 * (G.induce T).edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Fintype T := Fintype.ofFinite T
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have hdeg : ∀ y : T, (G.neighborSet y.1 ∩ T).ncard = (G.induce T).degree y := fun y ↦ by
    rw [← (G.induce T).ncard_neighborSet y, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun ⟨z, hzG, hzT⟩ ↦ ⟨⟨z, hzT⟩, hzG⟩,
      fun ⟨⟨z, hzT⟩, hzG⟩ ↦ ⟨z, hzG, hzT⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp_rw [hdeg]; rw [sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]

/-! ### 5. $f$-Odd Components, Deficiency, Single-Vertex Bounds, and Parity Identity -/

/-- The vertex image of a connected component `D` of `G - U` is disjoint from `U`. -/
theorem disjoint_image_supp {V : Type*} {G : SimpleGraph V} {U : Set V}
    (D : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    Disjoint (Subtype.val '' D.supp) U := by
  rw [Set.disjoint_left]; rintro _ ⟨v, -, rfl⟩ hvU; exact v.2.2 hvU

/-- Distinct connected components of `G - U` have disjoint vertex images in `V`. -/
theorem pairwise_disjoint_image_supp {V : Type*} (G : SimpleGraph V) (U : Set V) :
    Pairwise (Disjoint on
      fun D : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent ↦ Subtype.val '' D.supp) :=
  fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective
    (pairwise_disjoint_supp_connectedComponent _ hne)

/-- The vertex images of the connected components of `G - U` partition `Uᶜ`. -/
theorem iUnion_image_supp_eq_compl {V : Type*} (G : SimpleGraph V) (U : Set V) :
    (⋃ D : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent,
      Subtype.val '' D.supp) = Uᶜ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_compl_iff]
  exact ⟨by rintro ⟨_, ⟨w, -, rfl⟩⟩; exact w.2.2, fun hvU ↦
    let w : DelVerts G U := ⟨v, ⟨Set.mem_univ v, hvU⟩⟩
    ⟨(DelGraph G U).connectedComponentMk w, w, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩

private theorem edgeBetween_image_supp_compl_eq {V : Type*} (G : SimpleGraph V) (U : Set V)
    (D : (DelGraph G U).ConnectedComponent) :
    edgeBetween G (Subtype.val '' D.supp) (Subtype.val '' D.supp)ᶜ =
      edgeBetween G (Subtype.val '' D.supp) U := by
  have hno : ∀ {a b : V}, G.Adj a b → a ∈ Subtype.val '' D.supp → b ∉ Subtype.val '' D.supp →
      b ∈ U := by
    rintro _ b hab ⟨va, hva, rfl⟩ hbD; by_contra hbU
    let vb : DelVerts G U := ⟨b, ⟨Set.mem_univ b, hbU⟩⟩
    exact hbD ⟨vb, (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr hab).reachable).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hva)), rfl⟩
  have hdisj := Set.disjoint_left.mp (disjoint_image_supp D)
  ext e; induction e using Sym2.inductionOn with | _ x y =>
    simp only [sym2_mem_edgeBetween_iff, Set.mem_compl_iff]
    exact and_congr_right fun hxy ↦
      ⟨fun h ↦ h.imp (fun ⟨hx, hy⟩ ↦ ⟨hx, hno hxy hx hy⟩)
          fun ⟨hx, hy⟩ ↦ ⟨hno hxy.symm hy hx, hy⟩,
        fun h ↦ h.imp (fun ⟨hx, hy⟩ ↦ ⟨hx, fun hyD ↦ hdisj hyD hy⟩)
          fun ⟨hx, hy⟩ ↦ ⟨fun hxD ↦ hdisj hxD hx, hy⟩⟩

/-- Edge-boundary count of a connected component `D` of `G - U` equals `edgeCountBetween` to `U`. -/
theorem edgeCountBetween_image_supp_compl_eq {V : Type*} (G : SimpleGraph V) (U : Set V)
    (D : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    edgeCountBetween G (Subtype.val '' D.supp) (Subtype.val '' D.supp)ᶜ =
      edgeCountBetween G (Subtype.val '' D.supp) U := by
  rw [edgeCountBetween_def, edgeBetween_image_supp_compl_eq, ← edgeCountBetween_def]

/-- In a finite `k`-edge-connected graph `G`, if `U` is nonempty, every connected component `D` of
`G - U` is joined to `U` by at least `k` edges. -/
theorem le_edgeCountBetween_image_supp_of_isEdgeConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsEdgeConnected k) {U : Set V} (hU : U.Nonempty)
    (D : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent) :
    k ≤ edgeCountBetween G (Subtype.val '' D.supp) U := by
  rw [← edgeCountBetween_image_supp_compl_eq]; obtain ⟨u, hu⟩ := hU
  exact le_edgeCountBetween_compl_of_isEdgeConnected hconn (D.nonempty_supp.image Subtype.val)
    ⟨u, fun huD ↦ Set.disjoint_left.mp (disjoint_image_supp D) huD hu⟩

/-- A connected component `D` of `G - (S ∪ T)` is `$f$-odd` if $f(V(D)) + e_G(V(D), T)$ is odd. -/
def IsFOddComponent {V : Type*} (G : SimpleGraph V) (f : V → ℕ) {S : Set V} (T : Set V)
    (D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) : Prop :=
  Odd (fSum f (Subtype.val '' D.supp) + edgeCountBetween G (Subtype.val '' D.supp) T)

/-- Definitional expansion of `IsFOddComponent`. -/
theorem isFOddComponent_def {V : Type*} (G : SimpleGraph V) (f : V → ℕ) {S : Set V} (T : Set V)
    (D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent) :
    IsFOddComponent G f T D =
      Odd (fSum f (Subtype.val '' D.supp) + edgeCountBetween G (Subtype.val '' D.supp) T) := rfl

/-- Characterization of `IsFOddComponent` via oddness of $f(V(D)) + e_G(V(D), T)$. -/
@[simp, grind =]
theorem isFOddComponent_iff {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {S T : Set V}
    {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent} :
    IsFOddComponent G f T D ↔
      Odd (fSum f (Subtype.val '' D.supp) + edgeCountBetween G (Subtype.val '' D.supp) T) := Iff.rfl

/-- The number $q(S, T)$ of `$f$-odd` connected components of `G - (S ∪ T)`. -/
noncomputable def oddFComponentsCard {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (S T : Set V) : ℕ :=
  {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent |
    IsFOddComponent G f T D}.ncard

/-- Definitional expansion of `oddFComponentsCard`. -/
theorem oddFComponentsCard_def {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) :
    oddFComponentsCard G f S T =
      {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent |
        IsFOddComponent G f T D}.ncard := rfl

/-- Tutte's `$f$-factor` deficiency $\delta(S, T) = f(S) + \deg_{G - S}(T) - f(T) - q(S, T)$. -/
noncomputable def tutteDeficiency {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (S T : Set V) : ℤ :=
  (fSum f S : ℤ) + (degSumDelete G S T : ℤ) - (fSum f T : ℤ) - (oddFComponentsCard G f S T : ℤ)

/-- Definitional expansion of `tutteDeficiency`. -/
theorem tutteDeficiency_def {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) :
    tutteDeficiency G f S T = (fSum f S : ℤ) + (degSumDelete G S T : ℤ) -
      (fSum f T : ℤ) - (oddFComponentsCard G f S T : ℤ) := rfl

/-- At `S = ∅` and `T = ∅`, `tutteDeficiency` equals `-q(∅, ∅)`. -/
@[simp, grind =]
theorem tutteDeficiency_empty_empty {V : Type*} (G : SimpleGraph V) (f : V → ℕ) :
    tutteDeficiency G f ∅ ∅ = -(oddFComponentsCard G f ∅ ∅ : ℤ) := by simp [tutteDeficiency]

private def deleteVertsMonoHom {W : Type*} (H : SimpleGraph W) {U' U : Set W} (hU : U' ⊆ U) :
    DelGraph H U →g DelGraph H U' where
  toFun y := ⟨y.1, ⟨Set.mem_univ _, fun hy ↦ y.2.2 (hU hy)⟩⟩
  map_rel' hadj :=
    (deleteVerts_top_coe_adj (U := U')).mpr ((deleteVerts_top_coe_adj (U := U)).mp hadj)

private theorem deleteVertsMonoHom_injective {W : Type*} (H : SimpleGraph W) {U' U : Set W}
    (hU : U' ⊆ U) : Injective (deleteVertsMonoHom H hU) :=
  fun _ _ hab ↦ Subtype.ext (congrArg (fun z : DelVerts H U' ↦ z.1) hab)

private theorem supp_map_deleteVertsMonoHom {W : Type*} {H : SimpleGraph W} {U : Set W} {x : W}
    {U' : Set W} (hU' : U' = U \ {x}) {C : (DelGraph H U).ConnectedComponent}
    (hCN : ¬ ∃ y : DelVerts H U, y ∈ C.supp ∧ H.Adj x y.1) :
    (C.map (deleteVertsMonoHom H (hU' ▸ Set.sdiff_subset : U' ⊆ U))).supp =
      deleteVertsMonoHom H (hU' ▸ Set.sdiff_subset : U' ⊆ U) '' C.supp := by
  let ι := deleteVertsMonoHom H (hU' ▸ Set.sdiff_subset : U' ⊆ U)
  obtain ⟨y₀, hy₀⟩ := C.nonempty_supp
  have hC := (ConnectedComponent.mem_supp_iff C y₀).mp hy₀
  have hmap : C.map ι = (DelGraph H U').connectedComponentMk (ι y₀) := by rw [← hC]; rfl
  rw [hmap]; refine connectedComponentMk_supp_eq ⟨y₀, hy₀, rfl⟩ ?_ ?_
  · rintro _ b ⟨y, hyC, rfl⟩ hab
    have hb_ne : b.1 ≠ x := fun hbx ↦ hCN ⟨y, hyC, by
      have h : H.Adj y.1 b.1 := (deleteVerts_top_coe_adj (U := U')).mp hab
      rw [hbx] at h; exact h.symm⟩
    let y₁ : DelVerts H U := ⟨b.1, ⟨Set.mem_univ _,
      fun hbU ↦ b.2.2 (hU'.symm ▸ (⟨hbU, hb_ne⟩ : b.1 ∈ U \ {x}))⟩⟩
    have hyy₁ : (DelGraph H U).Adj y y₁ :=
      (deleteVerts_top_coe_adj (U := U)).mpr ((deleteVerts_top_coe_adj (U := U')).mp hab)
    exact ⟨y₁, (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound hyy₁.reachable).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hyC)), Subtype.ext rfl⟩
  · rintro _ ⟨y, hyC, rfl⟩; rw [← ConnectedComponent.eq]
    change ((DelGraph H U).connectedComponentMk y₀).map ι =
      ((DelGraph H U).connectedComponentMk y).map ι
    rw [hC, (ConnectedComponent.mem_supp_iff _ _).mp hyC]

private theorem oddFComponentsCard_le_of_sdiff_singleton {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) {S T S' T' : Set V} {v : V} (hU' : S' ∪ T' = (S ∪ T) \ {v})
    (hpres : ∀ D : (DelGraph G (S ∪ T)).ConnectedComponent, IsFOddComponent G f T D →
      (¬ ∃ z : DelVerts G (S ∪ T), z ∈ D.supp ∧ G.Adj v z.1) →
      IsFOddComponent G f T'
        (D.map (deleteVertsMonoHom G (hU' ▸ Set.sdiff_subset : S' ∪ T' ⊆ S ∪ T)))) :
    oddFComponentsCard G f S T ≤ oddFComponentsCard G f S' T' +
      {D : (DelGraph G (S ∪ T)).ConnectedComponent | IsFOddComponent G f T D ∧
        ∃ z : DelVerts G (S ∪ T), z ∈ D.supp ∧ G.Adj v z.1}.ncard := by
  have : Finite (DelGraph G (S ∪ T)).ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Finite (DelGraph G (S' ∪ T')).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let O := {D : (DelGraph G (S ∪ T)).ConnectedComponent | IsFOddComponent G f T D}
  let A := {D : (DelGraph G (S ∪ T)).ConnectedComponent | ∃ z ∈ D.supp, G.Adj v z.1}
  have hsplit := (ncard_inter_add_ncard_sdiff O A).symm
  let ι := deleteVertsMonoHom G (hU' ▸ Set.sdiff_subset : S' ∪ T' ⊆ S ∪ T)
  have hι_inj := deleteVertsMonoHom_injective G (hU' ▸ Set.sdiff_subset : S' ∪ T' ⊆ S ∪ T)
  let φ : ↑(O \ A) → {D' | IsFOddComponent G f (S := S') T' D'} :=
    fun ⟨D, hDO, hDA⟩ ↦ ⟨D.map ι, hpres D hDO hDA⟩
  have hφ_inj : Injective φ := by
    rintro ⟨D₁, _, h₁⟩ ⟨D₂, _, h₂⟩ hEq; apply Subtype.ext; obtain ⟨z, hz₁⟩ := D₁.nonempty_supp
    have hmap : D₁.map ι = D₂.map ι := congrArg Subtype.val hEq
    have hmem : ι z ∈ (D₂.map ι).supp := by
      rw [← hmap, supp_map_deleteVertsMonoHom hU' h₁]; exact ⟨z, hz₁, rfl⟩
    rw [supp_map_deleteVertsMonoHom hU' h₂] at hmem
    obtain ⟨z', hz₂, hzz'⟩ := hmem; rw [hι_inj hzz'] at hz₂
    exact ConnectedComponent.eq_of_common_vertex hz₁ hz₂
  have hle : (O \ A).ncard ≤ oddFComponentsCard G f S' T' := by
    rw [oddFComponentsCard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective φ hφ_inj
  rw [oddFComponentsCard_def]; change O.ncard ≤ oddFComponentsCard G f S' T' + (O ∩ A).ncard; omega

/-- Deleting `y ∈ T` from `T` (when `Disjoint S T`) reduces `oddFComponentsCard G f S T` by at
most the number of `$f$-odd` components of `G - (S ∪ T)` adjacent to `y`. -/
theorem oddFComponentsCard_le_sdiff_singleton_right_add {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) {S T : Set V} (hST : Disjoint S T) {y : V} (hy : y ∈ T) :
    oddFComponentsCard G f S T ≤ oddFComponentsCard G f S (T \ {y}) +
      {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent |
        IsFOddComponent G f T D ∧
          ∃ z : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts, z ∈ D.supp ∧ G.Adj y z.1}.ncard := by
  have hU' : S ∪ (T \ {y}) = (S ∪ T) \ {y} := by
    ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim
        (fun hvS ↦ ⟨Or.inl hvS, fun hvy ↦ Set.disjoint_left.mp hST hvS (hvy ▸ hy)⟩)
        fun ⟨hvT, hvy⟩ ↦ ⟨Or.inr hvT, hvy⟩, fun ⟨hv, hvy⟩ ↦ hv.imp id fun hvT ↦ ⟨hvT, hvy⟩⟩
  refine oddFComponentsCard_le_of_sdiff_singleton G f hU' fun D hDO hDA ↦ ?_
  have hs : Subtype.val ''
      (D.map (deleteVertsMonoHom G (hU' ▸ Set.sdiff_subset : S ∪ (T \ {y}) ⊆ S ∪ T))).supp =
      Subtype.val '' D.supp := by rw [supp_map_deleteVertsMonoHom hU' hDA, ← Set.image_comp]; rfl
  have he : edgeBetween G (Subtype.val '' D.supp) (T \ {y}) =
      edgeBetween G (Subtype.val '' D.supp) T := by
    ext e; induction e using Sym2.inductionOn with | _ u v =>
      simp only [sym2_mem_edgeBetween_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact and_congr_right fun huv ↦
        ⟨fun h ↦ h.imp (fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩) fun ⟨hu, hv⟩ ↦ ⟨hu.1, hv⟩,
          fun h ↦ h.imp
            (fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun hvy ↦ by
              obtain ⟨zu, hzu, rfl⟩ := hu; exact hDA ⟨zu, hzu, hvy ▸ huv.symm⟩⟩)
            fun ⟨hu, hv⟩ ↦ ⟨⟨hu, fun huy ↦ by
              obtain ⟨zv, hzv, rfl⟩ := hv; exact hDA ⟨zv, hzv, huy ▸ huv⟩⟩, hv⟩⟩
  rwa [isFOddComponent_iff, hs, edgeCountBetween_def, he, ← edgeCountBetween_def]

/-- Deleting `x ∈ S` from `S` (when `Disjoint S T`) reduces `oddFComponentsCard G f S T` by at
most the number of `$f$-odd` components of `G - (S ∪ T)` adjacent to `x`. -/
theorem oddFComponentsCard_le_sdiff_singleton_left_add {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) {S T : Set V} (hST : Disjoint S T) {x : V} (hx : x ∈ S) :
    oddFComponentsCard G f S T ≤ oddFComponentsCard G f (S \ {x}) T +
      {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent |
        IsFOddComponent G f T D ∧
          ∃ z : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts, z ∈ D.supp ∧ G.Adj x z.1}.ncard := by
  have hU' : (S \ {x}) ∪ T = (S ∪ T) \ {x} := by
    ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hvS, hvx⟩ ↦ ⟨Or.inl hvS, hvx⟩)
        (fun hvT ↦ ⟨Or.inr hvT, fun hvx ↦ Set.disjoint_left.mp hST (hvx ▸ hx) hvT⟩),
      fun ⟨hv, hvx⟩ ↦ hv.imp (fun hvS ↦ ⟨hvS, hvx⟩) id⟩
  refine oddFComponentsCard_le_of_sdiff_singleton G f hU' fun D hDO hDA ↦ ?_
  have hs : Subtype.val ''
      (D.map (deleteVertsMonoHom G (hU' ▸ Set.sdiff_subset : (S \ {x}) ∪ T ⊆ S ∪ T))).supp =
      Subtype.val '' D.supp := by rw [supp_map_deleteVertsMonoHom hU' hDA, ← Set.image_comp]; rfl
  rwa [isFOddComponent_iff, hs]

/-- The number of `$f$-odd` components of `G - (S ∪ T)` adjacent to `v` is at most
`(G.neighborSet v \ (S ∪ T)).ncard`. -/
theorem ncard_adjacent_oddFComponents_le_ncard_neighborSet_sdiff {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) (v : V) :
    {D : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent |
      IsFOddComponent G f T D ∧
        ∃ z : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts, z ∈ D.supp ∧ G.Adj v z.1}.ncard ≤
      (G.neighborSet v \ (S ∪ T)).ncard := by
  classical
  have : Finite (DelGraph G (S ∪ T)).ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  let g : {D : (DelGraph G (S ∪ T)).ConnectedComponent | IsFOddComponent G f T D ∧
      ∃ z : DelVerts G (S ∪ T), z ∈ D.supp ∧ G.Adj v z.1} → ↑(G.neighborSet v \ (S ∪ T)) :=
    fun ⟨_, _, hex⟩ ↦ ⟨hex.choose.1, hex.choose_spec.2, hex.choose.2.2⟩
  have hg_inj : Injective g := fun ⟨D₁, h1, hex₁⟩ ⟨D₂, h2, hex₂⟩ hEq ↦ Subtype.ext <| by
    have hz : hex₁.choose = hex₂.choose :=
      Subtype.ext (congrArg Subtype.val hEq : (g ⟨D₁, h1, hex₁⟩).1 = (g ⟨D₂, h2, hex₂⟩).1)
    exact ConnectedComponent.eq_of_common_vertex hex₁.choose_spec.1 (hz ▸ hex₂.choose_spec.1)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective g hg_inj

/-- Single-vertex removal bound on `T`: for `y ∈ T` and `Disjoint S T`,
$\delta(S, T \setminus \{y\}) \le \delta(S, T) + f(y) - |N_G(y) \cap T|$. -/
theorem tutteDeficiency_sdiff_singleton_right_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) {S T : Set V} (hST : Disjoint S T) {y : V} (hy : y ∈ T) :
    tutteDeficiency G f S (T \ {y}) ≤
      tutteDeficiency G f S T + (f y : ℤ) - ((G.neighborSet y ∩ T).ncard : ℤ) := by
  have hdeg := degSumDelete_sdiff_singleton_add G S hy; have hf := fSum_sdiff_singleton_add f hy
  have hodd := (oddFComponentsCard_le_sdiff_singleton_right_add G f hST hy).trans
    (Nat.add_le_add_left (ncard_adjacent_oddFComponents_le_ncard_neighborSet_sdiff G f S T y) _)
  have hns : (G.neighborSet y \ S).ncard =
      (G.neighborSet y ∩ T).ncard + (G.neighborSet y \ (S ∪ T)).ncard := by
    have heq : (G.neighborSet y \ S) ∩ T = G.neighborSet y ∩ T := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨hz, _⟩, hzT⟩ ↦ ⟨hz, hzT⟩,
        fun ⟨hz, hzT⟩ ↦ ⟨⟨hz, fun hzS ↦ Set.disjoint_left.mp hST hzS hzT⟩, hzT⟩⟩
    have hs : (G.neighborSet y \ S) \ T = G.neighborSet y \ (S ∪ T) := by
      ext; simp [Set.mem_sdiff, not_or, and_assoc]
    have h := (ncard_inter_add_ncard_sdiff (G.neighborSet y \ S) T).symm; rwa [heq, hs] at h
  rw [tutteDeficiency_def, tutteDeficiency_def]; omega

/-- Single-vertex removal bound on `S`: for `x ∈ S` and `Disjoint S T`,
$\delta(S \setminus \{x\}, T) \le \delta(S, T) - f(x) + |N_G(x) \cap T| +
|N_G(x) \setminus (S \cup T)|$. -/
theorem tutteDeficiency_sdiff_singleton_left_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) {S T : Set V} (hST : Disjoint S T) {x : V} (hx : x ∈ S) :
    tutteDeficiency G f (S \ {x}) T ≤
      tutteDeficiency G f S T - (f x : ℤ) + ((G.neighborSet x ∩ T).ncard : ℤ) +
        ((G.neighborSet x \ (S ∪ T)).ncard : ℤ) := by
  have hf := fSum_sdiff_singleton_add f hx
  have hodd := (oddFComponentsCard_le_sdiff_singleton_left_add G f hST hx).trans
    (Nat.add_le_add_left (ncard_adjacent_oddFComponents_le_ncard_neighborSet_sdiff G f S T x) _)
  have hxT : x ∉ T := fun h ↦ Set.disjoint_left.mp hST hx h
  have hdeg := degSumDelete_eq_add_edgeCountBetween G (S := S \ {x}) (T := T) (U := {x})
    Set.disjoint_sdiff_left (Set.disjoint_singleton_right.mpr hxT)
  rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hx), edgeCountBetween_comm,
    edgeCountBetween_singleton_left G hxT, ← degSumDelete_def] at hdeg
  rw [tutteDeficiency_def, tutteDeficiency_def, hdeg]; omega

private theorem oddFComponentsCard_eq_sum_ite {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (S T : Set V) [Fintype (DelGraph G (S ∪ T)).ConnectedComponent]
    [DecidablePred (IsFOddComponent G f (S := S) T)] :
    oddFComponentsCard G f S T =
      ∑ D : (DelGraph G (S ∪ T)).ConnectedComponent, if IsFOddComponent G f T D then 1 else 0 := by
  rw [oddFComponentsCard_def, Set.ncard_eq_toFinset_card']
  have hfin : {D : (DelGraph G (S ∪ T)).ConnectedComponent | IsFOddComponent G f T D}.toFinset =
      Finset.univ.filter (IsFOddComponent G f (S := S) T) := by ext; simp
  rw [hfin, Finset.card_filter]

private theorem sum_edgeCountBetween_supp {V : Type*} [Finite V] (G H : SimpleGraph V)
    (S T X : Set V) [Fintype (DelGraph G (S ∪ T)).ConnectedComponent] (hX : Disjoint X (S ∪ T)ᶜ) :
    (∑ D : (DelGraph G (S ∪ T)).ConnectedComponent, edgeCountBetween H (Subtype.val '' D.supp) X) =
      edgeCountBetween H X (S ∪ T)ᶜ := by
  have : Finite (DelGraph G (S ∪ T)).ConnectedComponent := inferInstance
  rw [← finsum_eq_sum_of_fintype,
    ← edgeCountBetween_iUnion_left H (pairwise_disjoint_image_supp G (S ∪ T))
      (fun D ↦ by rw [← iUnion_image_supp_eq_compl G (S ∪ T)] at hX
                  exact (hX.mono_right (Set.subset_iUnion _ D)).symm),
    iUnion_image_supp_eq_compl, edgeCountBetween_comm]

/-- For any disjoint vertex subsets `S` and `T` of a finite graph `G`, Tutte's deficiency
satisfies $\delta(S, T) \equiv f(V(G)) \pmod{2}$. -/
theorem tutteDeficiency_modEq_two {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℕ)
    {S T : Set V} (hST : Disjoint S T) :
    tutteDeficiency G f S T ≡ (fSum f Set.univ : ℤ) [ZMOD 2] := by
  classical
  let GST := DelGraph G (S ∪ T)
  have : Finite GST.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GST.ConnectedComponent := Fintype.ofFinite _
  have huniv : fSum f Set.univ = fSum f S + fSum f T + fSum f (S ∪ T)ᶜ := by
    rw [← Set.union_compl_self (S ∪ T), fSum_union_disjoint f disjoint_compl_right,
      fSum_union_disjoint f hST, add_assoc]
  have hf_compl : fSum f (S ∪ T)ᶜ =
      ∑ D : GST.ConnectedComponent, fSum f (Subtype.val '' D.supp) := by
    rw [← iUnion_image_supp_eq_compl G (S ∪ T), fSum_def,
      finsum_mem_iUnion (pairwise_disjoint_image_supp G (S ∪ T)) (fun _ ↦ Set.toFinite _),
      finsum_eq_sum_of_fintype]; rfl
  have hT_disj : Disjoint T (S ∪ T)ᶜ :=
    Disjoint.mono_left Set.subset_union_right disjoint_compl_right
  have hdeg : degSumDelete G S T = 2 * (G.induce T).edgeSet.ncard +
      ∑ D : GST.ConnectedComponent, edgeCountBetween G (Subtype.val '' D.supp) T := by
    have h1 := degSumDelete_eq_add_edgeCountBetween G
      (Disjoint.mono_left Set.subset_union_left disjoint_compl_right) hT_disj
    have hs : ∀ y : V, G.neighborSet y \ (S ∪ (S ∪ T)ᶜ) = G.neighborSet y ∩ T := fun y ↦ by
      ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      exact ⟨fun ⟨hz, hnot⟩ ↦ ⟨hz, by_contra fun hzT ↦
          hnot (Or.inr fun h ↦ h.elim (fun hzS ↦ hnot (Or.inl hzS)) hzT)⟩,
        fun ⟨hz, hzT⟩ ↦ ⟨hz, fun h ↦ h.elim (fun hzS ↦ Set.disjoint_left.mp hST hzS hzT)
          (fun hc ↦ hc (Or.inr hzT))⟩⟩
    simp_rw [hs] at h1
    rw [h1, finsum_ncard_neighborSet_inter_self, ← sum_edgeCountBetween_supp G G S T T hT_disj]
  have hsum_mod : ∀ s : Finset GST.ConnectedComponent,
      (∑ D ∈ s, if IsFOddComponent G f T D then 1 else 0) % 2 =
        (∑ D ∈ s, (fSum f (Subtype.val '' D.supp) +
          edgeCountBetween G (Subtype.val '' D.supp) T)) % 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert D s hDs ih =>
      rw [Finset.sum_insert hDs, Finset.sum_insert hDs]; split_ifs with hD
      · obtain ⟨k, hk⟩ := hD; omega
      · rw [isFOddComponent_iff, Nat.not_odd_iff_even] at hD; obtain ⟨k, hk⟩ := hD; omega
  have hmod := hsum_mod Finset.univ
  rw [← oddFComponentsCard_eq_sum_ite, Finset.sum_add_distrib, ← hf_compl] at hmod
  rw [Int.ModEq, tutteDeficiency_def, huniv, hdeg]; omega

/-! ### 6. Padded Tutte Gadget and Tutte's $f$-Factor Theorem -/

private theorem tutteDeficiency_nonneg_of_hasGFFactor {V : Type*} [Finite V] {G : SimpleGraph V}
    {f : V → ℕ} (hF : G.HasGFFactor f f) {S T : Set V} (hST : Disjoint S T) :
    0 ≤ tutteDeficiency G f S T := by
  classical
  obtain ⟨F, hFG, hFdeg⟩ := hF
  let GST := DelGraph G (S ∪ T)
  have : Finite GST.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GST.ConnectedComponent := Fintype.ofFinite _
  have hedge_le : ∀ X Y : Set V, edgeCountBetween F X Y ≤ edgeCountBetween G X Y := fun X Y ↦
    Set.ncard_le_ncard (fun _ ⟨he, hxy⟩ ↦ ⟨edgeSet_mono hFG he, hxy⟩) (Set.toFinite _)
  have hf_eq_deg : ∀ X : Set V, fSum f X = degSumDelete F ∅ X := fun X ↦ by
    rw [fSum_def, degSumDelete_empty_left]
    exact finsum_mem_congr rfl fun u _ ↦ (le_antisymm (hFdeg u).2 (hFdeg u).1).symm
  have hcomp_one : ∀ D : GST.ConnectedComponent, IsFOddComponent G f T D →
      1 ≤ edgeCountBetween F (Subtype.val '' D.supp) S +
        (edgeCountBetween G (Subtype.val '' D.supp) T -
          edgeCountBetween F (Subtype.val '' D.supp) T) := fun D hD ↦ by
    let VD := Subtype.val '' D.supp
    have hfVD : fSum f VD = 2 * (F.induce VD).edgeSet.ncard + edgeCountBetween F VD VDᶜ := by
      have h2 := degSumDelete_eq_add_edgeCountBetween F (S := ∅) (T := VD) (U := VDᶜ)
        (by simp) disjoint_compl_right
      have hs : ∀ u : V, F.neighborSet u \ (∅ ∪ VDᶜ) = F.neighborSet u ∩ VD := fun _ ↦ by ext; simp
      simp_rw [hs] at h2; rw [hf_eq_deg, h2, finsum_ncard_neighborSet_inter_self]
    have heq : edgeBetween F VD VDᶜ = edgeBetween F VD (S ∪ T) := by
      ext e; refine ⟨fun he ↦ ?_, ?_⟩
      · have heG : e ∈ edgeBetween G VD (S ∪ T) := by
          rw [← edgeBetween_image_supp_compl_eq]; exact ⟨edgeSet_mono hFG he.1, he.2⟩
        exact ⟨he.1, heG.2⟩
      · rintro ⟨heF, x, hx, y, hy, rfl⟩
        exact ⟨heF, x, hx, y, fun hyD ↦ Set.disjoint_left.mp (disjoint_image_supp D) hyD hy, rfl⟩
    have hF_bdry : edgeCountBetween F VD VDᶜ =
        edgeCountBetween F VD S + edgeCountBetween F VD T := by
      rw [edgeCountBetween_def, heq, ← edgeCountBetween_def,
        edgeCountBetween_union_right F hST (disjoint_image_supp D)]
    have := hedge_le VD T; obtain ⟨k, hk⟩ := hD
    change fSum f VD + edgeCountBetween G VD T = 2 * k + 1 at hk
    change 1 ≤ edgeCountBetween F VD S + (edgeCountBetween G VD T - edgeCountBetween F VD T); omega
  have hS_disj : Disjoint S (S ∪ T)ᶜ :=
    Disjoint.mono_left Set.subset_union_left disjoint_compl_right
  have hT_disj : Disjoint T (S ∪ T)ᶜ :=
    Disjoint.mono_left Set.subset_union_right disjoint_compl_right
  have hodd_le : oddFComponentsCard G f S T ≤ edgeCountBetween F S (S ∪ T)ᶜ +
      (∑ D : GST.ConnectedComponent, (edgeCountBetween G (Subtype.val '' D.supp) T -
        edgeCountBetween F (Subtype.val '' D.supp) T)) := by
    rw [oddFComponentsCard_eq_sum_ite, ← sum_edgeCountBetween_supp G F S T S hS_disj,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    split_ifs with hD <;> [exact hcomp_one D hD; exact Nat.zero_le _]
  have hsum_diffT : (∑ D : GST.ConnectedComponent, (edgeCountBetween G (Subtype.val '' D.supp) T -
      edgeCountBetween F (Subtype.val '' D.supp) T)) + edgeCountBetween F T (S ∪ T)ᶜ =
      edgeCountBetween G T (S ∪ T)ᶜ := by
    have hadd : (∑ D : GST.ConnectedComponent, ((edgeCountBetween G (Subtype.val '' D.supp) T -
        edgeCountBetween F (Subtype.val '' D.supp) T) +
        edgeCountBetween F (Subtype.val '' D.supp) T)) =
        ∑ D : GST.ConnectedComponent, edgeCountBetween G (Subtype.val '' D.supp) T :=
      Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel (hedge_le _ _)
    rwa [Finset.sum_add_distrib, sum_edgeCountBetween_supp G F S T T hT_disj,
      sum_edgeCountBetween_supp G G S T T hT_disj] at hadd
  have hfS_eq := degSumDelete_eq_add_edgeCountBetween F (S := ∅) (T := S) (U := T ∪ (S ∪ T)ᶜ)
    (by simp) (Set.disjoint_union_right.mpr ⟨hST, hS_disj⟩)
  rw [← hf_eq_deg S, edgeCountBetween_union_right F hT_disj
    (Set.disjoint_union_right.mpr ⟨hST, hS_disj⟩)] at hfS_eq
  have hfT_eq := degSumDelete_eq_add_edgeCountBetween F (S := ∅) (U := S) (by simp) hST.symm
  rw [← hf_eq_deg T, Set.empty_union, ← degSumDelete_def, edgeCountBetween_comm F T S,
    degSumDelete_eq_add_edgeCountBetween F hS_disj hT_disj] at hfT_eq
  have hdegG_eq := degSumDelete_eq_add_edgeCountBetween G hS_disj hT_disj
  have hint_le : (∑ᶠ y ∈ T, (F.neighborSet y \ (S ∪ (S ∪ T)ᶜ)).ncard) ≤
      ∑ᶠ y ∈ T, (G.neighborSet y \ (S ∪ (S ∪ T)ᶜ)).ncard := by
    have hfinT : T.Finite := Set.toFinite T
    rw [← hfinT.coe_toFinset, finsum_mem_coe_finset, finsum_mem_coe_finset]
    exact Finset.sum_le_sum fun y _ ↦
      Set.ncard_le_ncard (fun _ hz ↦ ⟨neighborSet_mono hFG y hz.1, hz.2⟩) (Set.toFinite _)
  rw [tutteDeficiency_def]; omega

private abbrev TutteGadgetVert {V : Type*} (G : SimpleGraph V) (f : V → ℕ) :=
  (Σ v : V, Fin ((G.neighborSet v).ncard - f v + 1)) ⊕ (V ⊕ G.Dart)

private theorem finite_tutteGadgetVert {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    Finite (TutteGadgetVert G f) := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Finite G.Dart := finite_dart G
  have : Fintype G.Dart := Fintype.ofFinite G.Dart; exact Finite.of_fintype (TutteGadgetVert G f)

private def tutteGadget {V : Type*} (G : SimpleGraph V) (f : V → ℕ) :
    SimpleGraph (TutteGadgetVert G f) where
  Adj
    | .inl p, .inr (.inl v) | .inr (.inl v), .inl p => p.1 = v
    | .inl p, .inr (.inr d) | .inr (.inr d), .inl p => p.1 = d.fst
    | .inr (.inr d₁), .inr (.inr d₂) => d₂ = d₁.symm
    | _, _ => False
  symm.symm := by
    rintro (p | (v₁ | d₁)) (q | (v₂ | d₂)) h <;> try exact h.elim
    · exact h
    · exact h
    · exact h
    · exact h
    · subst h; exact (Dart.symm_symm d₁).symm
  loopless.irrefl := by rintro (_ | (_ | d)) h <;> [exact h; exact h; exact d.symm_ne h.symm]

@[simp] private theorem tutteGadget_adj_inl_inr_inl {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (u : V) (i : Fin _) (v : V) : (tutteGadget G f).Adj (.inl ⟨u, i⟩) (.inr (.inl v)) ↔ u = v :=
  Iff.rfl
@[simp] private theorem tutteGadget_adj_inr_inl_inl {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (v u : V) (i : Fin _) : (tutteGadget G f).Adj (.inr (.inl v)) (.inl ⟨u, i⟩) ↔ u = v := Iff.rfl
@[simp] private theorem tutteGadget_adj_inl_inr_inr {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (u : V) (i : Fin _) (d : G.Dart) :
    (tutteGadget G f).Adj (.inl ⟨u, i⟩) (.inr (.inr d)) ↔ u = d.fst := Iff.rfl
@[simp] private theorem tutteGadget_adj_inr_inr_inl {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (d : G.Dart) (u : V) (i : Fin _) :
    (tutteGadget G f).Adj (.inr (.inr d)) (.inl ⟨u, i⟩) ↔ u = d.fst := Iff.rfl
@[simp] private theorem tutteGadget_adj_inr_inr_inr_inr {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (d₁ d₂ : G.Dart) : (tutteGadget G f).Adj (.inr (.inr d₁)) (.inr (.inr d₂)) ↔ d₂ = d₁.symm :=
  Iff.rfl

private def factorOfTutteGadgetMatching {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (M : (tutteGadget G f).Subgraph) : SimpleGraph V where
  Adj u v := ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ M.Adj (.inr (.inr d)) (.inr (.inr d.symm))
  symm.symm := by
    rintro _ _ ⟨d, rfl, rfl, hM⟩; exact ⟨d.symm, rfl, rfl, by rwa [Dart.symm_symm, M.adj_comm]⟩
  loopless.irrefl := by rintro _ ⟨d, rfl, hsnd, -⟩; exact d.fst_ne_snd hsnd.symm

private theorem isGFFactor_factorOfTutteGadgetMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : V → ℕ} (hf_le : ∀ v : V, f v ≤ (G.neighborSet v).ncard)
    {M : (tutteGadget G f).Subgraph} (hM : M.IsPerfectMatching) :
    (factorOfTutteGadgetMatching G f M).IsGFFactor f f G := by
  classical
  have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
  let F := factorOfTutteGadgetMatching G f M
  have hFG : F ≤ G := by rintro _ _ ⟨d, rfl, rfl, -⟩; exact d.adj
  let μ : TutteGadgetVert G f → TutteGadgetVert G f := fun x ↦ (hM.1 (hM.2 x)).choose
  have hμ_adj : ∀ x, M.Adj x (μ x) := fun x ↦ (hM.1 (hM.2 x)).choose_spec.1
  have hμ_inv : ∀ x, μ (μ x) = x := fun x ↦ hM.1.eq_of_adj_left (hμ_adj (μ x)) (hμ_adj x).symm
  refine ⟨hFG, fun v ↦ ?_⟩
  let Rv := (fun i : Fin ((G.neighborSet v).ncard - f v + 1) ↦
    (.inl ⟨v, i⟩ : TutteGadgetVert G f)) '' Set.univ
  let Ddiff : Set G.Dart :=
    (fun w : ↑(G.neighborSet v \ F.neighborSet v) ↦ (⟨(v, w.1), w.2.1⟩ : G.Dart)) '' Set.univ
  let Lunm : Set (TutteGadgetVert G f) :=
    insert (.inr (.inl v)) ((fun d : G.Dart ↦ (.inr (.inr d) : TutteGadgetVert G f)) '' Ddiff)
  have hbij : Set.BijOn μ Rv Lunm :=
    ⟨by rintro _ ⟨i, -, rfl⟩; have hadj := hμ_adj (.inl ⟨v, i⟩)
        rcases hμ : μ (.inl ⟨v, i⟩) with _ | (w | d) <;> rw [hμ] at hadj
        · exact hadj.adj_sub.elim
        · have hvw : v = w := hadj.adj_sub; subst hvw; exact Or.inl rfl
        · have hvd : v = d.fst := hadj.adj_sub
          have hwF : d.snd ∉ F.neighborSet v := fun ⟨d', h1, h2, hM'⟩ ↦ by
            have hd' : d' = d := Dart.ext _ _ (Prod.ext (h1.trans hvd) h2)
            subst hd'; cases hM.1.eq_of_adj_left hadj.symm hM'
          exact Or.inr ⟨d, ⟨⟨d.snd, hvd ▸ d.adj, hwF⟩, Set.mem_univ _,
            Dart.ext _ _ (Prod.ext hvd rfl)⟩, rfl⟩,
      fun x _ y _ hxy ↦ by rw [← hμ_inv x, hxy, hμ_inv y],
      fun z hz ↦ ⟨μ z, by
        rcases hz with rfl | ⟨_, ⟨w, -, rfl⟩, rfl⟩
        · have hadj := hμ_adj (.inr (.inl v))
          rcases hμ : μ (.inr (.inl v)) with ⟨v', i⟩ | (_ | _) <;> rw [hμ] at hadj
          · have hv' : v' = v := hadj.adj_sub; subst hv'; exact ⟨i, Set.mem_univ i, rfl⟩
          · exact hadj.adj_sub.elim
          · exact hadj.adj_sub.elim
        · let d : G.Dart := ⟨(v, w.1), w.2.1⟩; have hadj := hμ_adj (.inr (.inr d))
          rcases hμ : μ (.inr (.inr d)) with ⟨v', i⟩ | (_ | d₂) <;> rw [hμ] at hadj
          · have hv' : v' = v := hadj.adj_sub; subst hv'; exact ⟨i, Set.mem_univ i, rfl⟩
          · exact hadj.adj_sub.elim
          · have hd₂ : d₂ = d.symm := hadj.adj_sub
            subst hd₂; exact (w.2.2 ⟨d, rfl, rfl, hadj⟩).elim, hμ_inv z⟩⟩
  have hinj : Injective (fun i : Fin ((G.neighborSet v).ncard - f v + 1) ↦
      (.inl ⟨v, i⟩ : TutteGadgetVert G f)) := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
  have hnotMem : (.inr (.inl v) : TutteGadgetVert G f) ∉
      (fun d : G.Dart ↦ (.inr (.inr d) : TutteGadgetVert G f)) '' Ddiff := by
    rintro ⟨_, -, h⟩; cases Sum.inr.inj h
  have hcard_eq := hbij.ncard_eq
  dsimp only [Rv, Lunm, Ddiff] at hcard_eq hnotMem
  rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
    Set.ncard_image_of_injective Set.univ (fun _ _ h ↦
      Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h)),
    Set.ncard_univ, Nat.card_coe_set_eq] at hcard_eq
  have htot := ncard_inter_add_ncard_sdiff (G.neighborSet v) (F.neighborSet v)
  rw [Set.inter_eq_self_of_subset_right (neighborSet_mono hFG v)] at htot
  have := hf_le v
  have hFeq : (F.neighborSet v).ncard = f v := by omega
  exact ⟨hFeq.ge, hFeq.le⟩

private theorem isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two
    {W : Type*} [Finite W] {H : SimpleGraph W} {U : Set W} {x : W}
    (hU : H.IsTutteViolator U) (hx : x ∈ U)
    (hN : ({C : (DelGraph H U).ConnectedComponent |
      ∃ y : DelVerts H U, y ∈ C.supp ∧ H.Adj x y.1}).ncard ≤ 2) :
    H.IsTutteViolator (U \ {x}) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let HU := DelGraph H U; let HU' := DelGraph H (U \ {x})
  let N : Set HU.ConnectedComponent := {C | ∃ y : DelVerts H U, y ∈ C.supp ∧ H.Adj x y.1}
  let ι := deleteVertsMonoHom H (Set.sdiff_subset : U \ {x} ⊆ U)
  have hι_inj := deleteVertsMonoHom_injective H (Set.sdiff_subset : U \ {x} ⊆ U)
  let x' : DelVerts H (U \ {x}) := ⟨x, ⟨Set.mem_univ _, fun h ↦ h.2 rfl⟩⟩
  let Kx : HU'.ConnectedComponent := HU'.connectedComponentMk x'
  let φ : HU.ConnectedComponent → HU'.ConnectedComponent := ConnectedComponent.map ι
  have hφ_in : ∀ C ∈ N, φ C = Kx := fun C ⟨y, hyC, hxy⟩ ↦ by
    rw [← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
    exact ConnectedComponent.sound ((deleteVerts_top_coe_adj (U := U \ {x})).mpr hxy.symm).reachable
  have hφ_ne_Kx : ∀ {C : HU.ConnectedComponent}, C ∉ N → φ C ≠ Kx := fun {C} hCN hEq ↦ by
    have hxmem : x' ∈ (φ C).supp := by rw [hEq, ConnectedComponent.mem_supp_iff]
    rw [supp_map_deleteVertsMonoHom rfl hCN] at hxmem
    obtain ⟨y, -, hyx⟩ := hxmem; exact y.2.2 (congrArg Subtype.val hyx ▸ hx)
  have hφ_injOn : Set.InjOn φ Nᶜ := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
    obtain ⟨y, hy₁⟩ := C₁.nonempty_supp
    have hmem : ι y ∈ (φ C₂).supp := by
      rw [← hEq, supp_map_deleteVertsMonoHom rfl hC₁]; exact ⟨y, hy₁, rfl⟩
    rw [supp_map_deleteVertsMonoHom rfl hC₂] at hmem
    obtain ⟨y', hy₂, hyy'⟩ := hmem; rw [hι_inj hyy'] at hy₂
    exact ConnectedComponent.eq_of_common_vertex hy₁ hy₂
  have hKx_supp : Kx.supp = insert x' (⋃ C ∈ N, ι '' C.supp) := by
    ext z; refine ⟨fun hz ↦ if hzx : z = x' then Or.inl hzx else Or.inr ?_, ?_⟩
    · let y : DelVerts H U :=
        ⟨z.1, ⟨Set.mem_univ _, fun hzU ↦ z.2.2 ⟨hzU, fun h ↦ hzx (Subtype.ext h)⟩⟩⟩
      have hCN : HU.connectedComponentMk y ∈ N := by_contra fun hnot ↦
        hφ_ne_Kx hnot (by rw [← (ConnectedComponent.mem_supp_iff _ _).mp hz]; rfl)
      exact Set.mem_biUnion hCN ⟨y, (ConnectedComponent.mem_supp_iff _ y).mpr rfl, Subtype.ext rfl⟩
    · rintro (rfl | hz); · exact (ConnectedComponent.mem_supp_iff Kx x').mpr rfl
      · obtain ⟨C, hCN, y, hyC, rfl⟩ := Set.mem_iUnion₂.mp hz
        rw [ConnectedComponent.mem_supp_iff, ← hφ_in C hCN,
          ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl
  let O_out := HU.oddComponents \ N; let O_in := HU.oddComponents ∩ N
  have hHU_split : HU.oddComponents.ncard = O_in.ncard + O_out.ncard :=
    (ncard_inter_add_ncard_sdiff HU.oddComponents N).symm
  have hO_out_le : O_out.ncard ≤ (HU'.oddComponents \ {Kx}).ncard := by
    let g : O_out → (HU'.oddComponents \ {Kx} : Set HU'.ConnectedComponent) :=
      fun ⟨C, hCodd, hCN⟩ ↦ ⟨φ C, ⟨by
        change Odd (φ C).supp.ncard; rwa [supp_map_deleteVertsMonoHom rfl hCN,
          Set.ncard_image_of_injective _ hι_inj], hφ_ne_Kx hCN⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g fun ⟨C₁, _, h₁⟩ ⟨C₂, _, h₂⟩ hEq ↦
      Subtype.ext (hφ_injOn h₁ h₂ (congrArg Subtype.val hEq))
  have hO_in_le : O_in.ncard ≤ 2 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hN
  have hodd_bound : HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1 := by
    by_cases h2 : O_in.ncard ≤ 1
    · have := Set.ncard_le_ncard (Set.sdiff_subset : HU'.oddComponents \ {Kx} ⊆ _) (Set.toFinite _)
      omega
    · have hO_in_eq2 : O_in.ncard = 2 := by omega
      have hKx_card : Kx.supp.ncard = 1 + ∑ C ∈ N.toFinset, C.supp.ncard := by
        have hf : Kx.supp.toFinset =
            insert x' (N.toFinset.biUnion fun C ↦ (ι '' C.supp).toFinset) := by ext; simp [hKx_supp]
        rw [Set.ncard_eq_toFinset_card' Kx.supp, hf, Finset.card_insert_of_notMem]
        · rw [Finset.card_biUnion]
          · rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
            rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ hι_inj]
          · intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro _ hz₁ hz₂; obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_toFinset.mp hz₁
            obtain ⟨y₂, hy₂, hy⟩ := Set.mem_toFinset.mp hz₂; rw [hι_inj hy] at hy₂
            exact hne (ConnectedComponent.eq_of_common_vertex hy₁ hy₂)
        · simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_image, not_exists, not_and]
          exact fun _ _ y _ hyx ↦ y.2.2 (congrArg Subtype.val hyx ▸ hx)
      have hKx_odd : Kx ∈ HU'.oddComponents := by
        change Odd Kx.supp.ncard; rw [hKx_card]
        have heven : Even (∑ C ∈ N.toFinset, C.supp.ncard) := by
          rw [← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd]
          have hfilt : (N.toFinset.filter fun C ↦ Odd C.supp.ncard) = O_in.toFinset := by
            ext; rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]; exact and_comm
          rw [hfilt, ← Set.ncard_eq_toFinset_card', hO_in_eq2]; decide
        obtain ⟨r, hr⟩ := heven; exact ⟨r, by omega⟩
      have := Set.ncard_sdiff_singleton_add_one hKx_odd (Set.toFinite _); omega
  have := Set.ncard_sdiff_singleton_add_one hx (Set.toFinite U)
  change (U \ {x}).ncard < HU'.oddComponents.ncard
  change U.ncard < HU.oddComponents.ncard at hU; omega

private def tutteGadgetSet {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) :
    Set (TutteGadgetVert G f) :=
  {z | match z with | .inl ⟨v, _⟩ => v ∈ T | .inr (.inl v) => v ∈ S | .inr (.inr d) => d.fst ∈ S}

private def isInLv {V : Type*} {G : SimpleGraph V} {f : V → ℕ} (v : V) :
    TutteGadgetVert G f → Prop
  | .inl _ => False | .inr (.inl w) => w = v | .inr (.inr d) => d.fst = v

private theorem ncard_neighborComponents_le_two {W : Type*} [Finite W] {H : SimpleGraph W}
    {U : Set W} {x : W} (c₀ : (DelGraph H U).ConnectedComponent) (w₁ : W)
    (h : ∀ y : DelVerts H U, H.Adj x y.1 →
      (DelGraph H U).connectedComponentMk y = c₀ ∨ y.1 = w₁) :
    ({C : (DelGraph H U).ConnectedComponent | ∃ y ∈ C.supp, H.Adj x y.1}).ncard ≤ 2 := by
  by_cases hw₁ : w₁ ∈ U
  · have hsub : {C : (DelGraph H U).ConnectedComponent | ∃ y ∈ C.supp, H.Adj x y.1} ⊆ {c₀} :=
      fun C ⟨y, hyC, hadj⟩ ↦ by
        rw [Set.mem_singleton_iff, ← (ConnectedComponent.mem_supp_iff C y).mp hyC]
        exact (h y hadj).resolve_right fun hyw ↦ y.2.2 (hyw ▸ hw₁)
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
  · let c₁ := (DelGraph H U).connectedComponentMk ⟨w₁, ⟨Set.mem_univ _, hw₁⟩⟩
    have hsub : {C : (DelGraph H U).ConnectedComponent | ∃ y ∈ C.supp, H.Adj x y.1} ⊆ {c₀, c₁} :=
      fun C ⟨y, hyC, hadj⟩ ↦ by
        rw [← (ConnectedComponent.mem_supp_iff C y).mp hyC]
        exact (h y hadj).imp id fun hyw ↦ congrArg _ (Subtype.ext hyw)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le c₀ {c₁}).trans (by simp))

private theorem exists_disjoint_isTutteViolator_tutteGadgetSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : V → ℕ} {U : Set (TutteGadgetVert G f)}
    (hU : (tutteGadget G f).IsTutteViolator U) :
    ∃ S T : Set V, Disjoint S T ∧ (tutteGadget G f).IsTutteViolator (tutteGadgetSet G f S T) := by
  have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
  suffices ∀ n : ℕ, ∀ W : Set (TutteGadgetVert G f), W.ncard = n →
      (tutteGadget G f).IsTutteViolator W →
      ∃ S T : Set V, Disjoint S T ∧ (tutteGadget G f).IsTutteViolator (tutteGadgetSet G f S T) from
    this U.ncard U rfl hU
  intro n; refine Nat.strongRecOn n fun n ih W hcard hW ↦ ?_
  have step : ∀ {x : TutteGadgetVert G f} (hxW : x ∈ W)
      (hN : ({C : (DelGraph (tutteGadget G f) W).ConnectedComponent |
        ∃ y ∈ C.supp, (tutteGadget G f).Adj x y.1}).ncard ≤ 2),
      ∃ S T : Set V, Disjoint S T ∧ (tutteGadget G f).IsTutteViolator (tutteGadgetSet G f S T) :=
    fun hxW hN ↦ ih _ (by have := Set.ncard_sdiff_singleton_add_one hxW (Set.toFinite W); omega)
      _ rfl (isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two hW hxW hN)
  by_cases h1 : ∃ (v : V) (i j : Fin ((G.neighborSet v).ncard - f v + 1)),
      (.inl ⟨v, i⟩ : TutteGadgetVert G f) ∈ W ∧ (.inl ⟨v, j⟩ : TutteGadgetVert G f) ∉ W
  · obtain ⟨v, i, j, hi, hj⟩ := h1
    refine step hi (ncard_neighborComponents_le_two
      ((DelGraph (tutteGadget G f) W).connectedComponentMk ⟨.inl ⟨v, j⟩, ⟨Set.mem_univ _, hj⟩⟩)
      (.inl ⟨v, i⟩) fun ⟨z, _⟩ hadj ↦ Or.inl (ConnectedComponent.sound
        (deleteVerts_top_coe_adj.mpr ?_).reachable))
    rcases z with _ | (_ | _) <;> exact hadj
  · push Not at h1
    by_cases h2 : ∃ (v : V) (x : TutteGadgetVert G f),
        (∀ i : Fin ((G.neighborSet v).ncard - f v + 1),
          (.inl ⟨v, i⟩ : TutteGadgetVert G f) ∈ W) ∧ isInLv v x ∧ x ∈ W
    · obtain ⟨v, x, hR, hxL, hxW⟩ := h2; refine step hxW ?_
      by_cases hne : ({C : (DelGraph (tutteGadget G f) W).ConnectedComponent |
          ∃ y ∈ C.supp, (tutteGadget G f).Adj x y.1}).Nonempty
      · obtain ⟨c₀, -⟩ := hne
        refine ncard_neighborComponents_le_two c₀
          (match x with | .inr (.inr d) => .inr (.inr d.symm) | _ => x) fun ⟨z, hzW⟩ hadj ↦
            Or.inr ?_
        rcases x with _ | (w | d)
        · exact hxL.elim
        · change w = v at hxL; subst hxL; rcases z with ⟨vp, ip⟩ | (_ | _)
          · rw [tutteGadget_adj_inr_inl_inl] at hadj; subst hadj; exact (hzW.2 (hR ip)).elim
          · exact hadj.elim
          · exact hadj.elim
        · have hdv : d.fst = v := hxL; rcases z with ⟨vp, ip⟩ | (_ | _)
          · rw [tutteGadget_adj_inr_inr_inl] at hadj
            have hvp : vp = v := hadj.trans hdv; subst hvp; exact (hzW.2 (hR ip)).elim
          · exact hadj.elim
          · rw [tutteGadget_adj_inr_inr_inr_inr] at hadj; exact congrArg (Sum.inr ∘ Sum.inr) hadj
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; decide
    · push Not at h2
      by_cases h3 : ∃ (v : V) (x yL : TutteGadgetVert G f),
          isInLv v x ∧ x ∈ W ∧ isInLv v yL ∧ yL ∉ W
      · obtain ⟨v, x, yL, hxL, hxW, hyL, hyLW⟩ := h3
        refine step hxW (ncard_neighborComponents_le_two
          ((DelGraph (tutteGadget G f) W).connectedComponentMk ⟨yL, ⟨Set.mem_univ _, hyLW⟩⟩)
          (match x with | .inr (.inr d) => .inr (.inr d.symm) | _ => x) fun y hadj ↦ ?_)
        have hinl : ∀ {i}, y.1 = .inl ⟨v, i⟩ →
            (DelGraph (tutteGadget G f) W).connectedComponentMk y =
              (DelGraph (tutteGadget G f) W).connectedComponentMk ⟨yL, ⟨Set.mem_univ _, hyLW⟩⟩ :=
          fun hy ↦ ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr <| by
            change (tutteGadget G f).Adj y.1 yL; rw [hy]; rcases yL with _ | (_ | _) <;>
              [exact hyL.elim; exact hyL.symm; exact hyL.symm]).reachable
        rcases x with _ | (w | d)
        · exact hxL.elim
        · change w = v at hxL; subst hxL
          rcases hy : y.1 with ⟨v', i'⟩ | (_ | _) <;> rw [hy] at hadj
          · rw [tutteGadget_adj_inr_inl_inl] at hadj; subst hadj; exact Or.inl (hinl hy)
          · exact hadj.elim
          · exact hadj.elim
        · have hdv : d.fst = v := hxL
          rcases hy : y.1 with ⟨v', i'⟩ | (_ | _) <;> rw [hy] at hadj
          · rw [tutteGadget_adj_inr_inr_inl] at hadj
            have hv' : v' = v := hadj.trans hdv; subst hv'; exact Or.inl (hinl hy)
          · exact hadj.elim
          · rw [tutteGadget_adj_inr_inr_inr_inr] at hadj
            exact Or.inr (congrArg (Sum.inr ∘ Sum.inr) hadj)
      · push Not at h3
        let S : Set V := {v | (.inr (.inl v) : TutteGadgetVert G f) ∈ W}
        let T : Set V := {v | (.inl ⟨v, 0⟩ : TutteGadgetVert G f) ∈ W}
        have hST : Disjoint S T := Set.disjoint_left.mpr fun v hvS hvT ↦
          h2 v (.inr (.inl v)) (fun i ↦ h1 v 0 i hvT) rfl hvS
        have hW_eq : W = tutteGadgetSet G f S T := by
          ext z; rcases z with ⟨v, i⟩ | (v | d)
          · exact ⟨fun hi ↦ h1 v i 0 hi, fun h0 ↦ h1 v 0 i h0⟩
          · exact Iff.rfl
          · exact ⟨fun hd ↦ h3 d.fst (.inr (.inr d)) (.inr (.inl d.fst)) rfl hd rfl,
              fun hv ↦ h3 d.fst (.inr (.inl d.fst)) (.inr (.inr d)) rfl hv rfl⟩
        exact ⟨S, T, hST, hW_eq ▸ hW⟩

private theorem ncard_tutteGadgetSet {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℕ)
    (S T : Set V) : (tutteGadgetSet G f S T).ncard =
      (∑ᶠ x ∈ S, ((G.neighborSet x).ncard + 1)) +
        (∑ᶠ y ∈ T, ((G.neighborSet y).ncard - f y + 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
  have : Fintype (TutteGadgetVert G f) := Fintype.ofFinite _
  have : Fintype S := Fintype.ofFinite S; have : Fintype T := Fintype.ofFinite T
  let e : ((Σ y : T, Fin ((G.neighborSet y.1).ncard - f y.1 + 1)) ⊕
      (S ⊕ (Σ x : S, ↑(G.neighborSet x.1)))) ≃ tutteGadgetSet G f S T :=
    { toFun
        | .inl ⟨y, i⟩ => ⟨.inl ⟨y.1, i⟩, y.2⟩ | .inr (.inl x) => ⟨.inr (.inl x.1), x.2⟩
        | .inr (.inr ⟨x, w⟩) => ⟨.inr (.inr ⟨(x.1, w.1), w.2⟩), x.2⟩
      invFun
        | ⟨.inl ⟨y, i⟩, hy⟩ => .inl ⟨⟨y, hy⟩, i⟩ | ⟨.inr (.inl x), hx⟩ => .inr (.inl ⟨x, hx⟩)
        | ⟨.inr (.inr d), hx⟩ => .inr (.inr ⟨⟨d.fst, hx⟩, ⟨d.snd, d.adj⟩⟩)
      left_inv := by rintro (⟨⟨_, _⟩, _⟩ | (⟨_, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)) <;> rfl
      right_inv := by rintro ⟨⟨_, _⟩ | (_ | ⟨⟨_, _⟩, _⟩), _⟩ <;> rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, add_comm]
  simp only [Fintype.card_fin]
  congr 1
  · have hc : (∑ x : S, Fintype.card ↑(G.neighborSet x.1)) = ∑ᶠ x ∈ S, (G.neighborSet x).ncard := by
      rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [hc, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← finsum_mem_const_one S, add_comm,
      ← finsum_mem_add_distrib (Set.toFinite S)]
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

private def inGadgetComp {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {S T : Set V}
    (D : (DelGraph G (S ∪ T)).ConnectedComponent)
    (w : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T)) : Prop :=
  match w.1 with
  | .inl ⟨u, _⟩ | .inr (.inl u) => u ∈ Subtype.val '' D.supp
  | .inr (.inr d) => d.fst ∈ Subtype.val '' D.supp ∨ (d.fst ∈ T ∧ d.snd ∈ Subtype.val '' D.supp)

private theorem supp_gadgetComp_eq {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {S T : Set V}
    (D : (DelGraph G (S ∪ T)).ConnectedComponent) (u₀ : DelVerts G (S ∪ T)) (hu₀ : u₀ ∈ D.supp) :
    let r₀ : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
      ⟨.inl ⟨u₀.1, 0⟩, ⟨Set.mem_univ _, fun hT ↦ u₀.2.2 (Or.inr hT)⟩⟩
    ((DelGraph (tutteGadget G f) (tutteGadgetSet G f S T)).connectedComponentMk r₀).supp =
      {w | inGadgetComp D w} := by
  intro r₀; let HU := DelGraph (tutteGadget G f) (tutteGadgetSet G f S T)
  let liftInl0 : DelVerts G (S ∪ T) → DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
    fun u ↦ ⟨.inl ⟨u.1, 0⟩, ⟨Set.mem_univ _, fun hT ↦ u.2.2 (Or.inr hT)⟩⟩
  have hwalk_lift : ∀ {a c : DelVerts G (S ∪ T)},
      (DelGraph G (S ∪ T)).Walk a c → HU.Reachable (liftInl0 a) (liftInl0 c) := by
    intro a c p; induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      let d : G.Dart := ⟨(a.1, b.1), deleteVerts_top_coe_adj.mp hab⟩
      let da : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
        ⟨.inr (.inr d), ⟨Set.mem_univ _, fun hS ↦ a.2.2 (Or.inl hS)⟩⟩
      let db : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
        ⟨.inr (.inr d.symm), ⟨Set.mem_univ _, fun hS ↦ b.2.2 (Or.inl hS)⟩⟩
      have h1 : HU.Adj (liftInl0 a) da := deleteVerts_top_coe_adj.mpr rfl
      have h2 : HU.Adj da db := deleteVerts_top_coe_adj.mpr rfl
      have h3 : HU.Adj db (liftInl0 b) := deleteVerts_top_coe_adj.mpr rfl
      exact ((h1.reachable.trans h2.reachable).trans h3.reachable).trans ih
  have hreach_inl0 : ∀ u ∈ D.supp, HU.Reachable r₀ (liftInl0 u) := fun u hu ↦ by
    obtain ⟨p⟩ : (DelGraph G (S ∪ T)).Reachable u₀ u := by
      rw [← ConnectedComponent.eq, (ConnectedComponent.mem_supp_iff D u₀).mp hu₀,
        (ConnectedComponent.mem_supp_iff D u).mp hu]
    exact hwalk_lift p
  refine connectedComponentMk_supp_eq ⟨u₀, hu₀, rfl⟩ ?_ ?_
  · rintro ⟨⟨u, i⟩ | (u | d), _⟩ ⟨⟨u', i'⟩ | (u' | d'), hw'U⟩ hw hadj <;>
    have hH : (tutteGadget G f).Adj _ _ := deleteVerts_top_coe_adj.mp hadj <;> try exact hH.elim
    · rw [tutteGadget_adj_inl_inr_inl] at hH; exact hH ▸ hw
    · rw [tutteGadget_adj_inl_inr_inr] at hH; exact Or.inl (hH ▸ hw)
    · rw [tutteGadget_adj_inr_inl_inl] at hH; exact hH.symm ▸ hw
    · rw [tutteGadget_adj_inr_inr_inl] at hH
      exact hw.elim (fun hdD ↦ hH.symm ▸ hdD) fun ⟨hdT, _⟩ ↦ (hw'U.2 (hH.symm ▸ hdT)).elim
    · rw [tutteGadget_adj_inr_inr_inr_inr] at hH; subst hH
      refine hw.elim (fun ⟨va, hva, hval⟩ ↦ ?_) fun ⟨_, hsndD⟩ ↦ Or.inl hsndD
      by_cases hbT : d.snd ∈ T
      · exact Or.inr ⟨hbT, va, hva, hval⟩
      · let vb : DelVerts G (S ∪ T) := ⟨d.snd, ⟨Set.mem_univ _, fun h ↦ h.elim hw'U.2 hbT⟩⟩
        have hvb : vb ∈ D.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
            (hval.symm ▸ d.adj : G.Adj va.1 vb.1)).reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hva))
        exact Or.inl ⟨vb, hvb, rfl⟩
  · rintro ⟨⟨u, i⟩ | (u | d), hwU⟩ hw
    · obtain ⟨vu, hvu, hval⟩ := hw; subst hval
      let mid : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
        ⟨.inr (.inl vu.1), ⟨Set.mem_univ _, fun hS ↦ vu.2.2 (Or.inl hS)⟩⟩
      have h1 : HU.Adj (liftInl0 vu) mid := deleteVerts_top_coe_adj.mpr rfl
      have h2 : HU.Adj mid ⟨.inl ⟨vu.1, i⟩, hwU⟩ := deleteVerts_top_coe_adj.mpr rfl
      exact (hreach_inl0 vu hvu).trans (h1.reachable.trans h2.reachable)
    · obtain ⟨vu, hvu, hval⟩ := hw; subst hval
      have h1 : HU.Adj (liftInl0 vu) ⟨.inr (.inl vu.1), hwU⟩ := deleteVerts_top_coe_adj.mpr rfl
      exact (hreach_inl0 vu hvu).trans h1.reachable
    · rcases hw with ⟨vu, hvu, hval⟩ | ⟨_, vu, hvu, hval⟩
      · have h1 : HU.Adj (liftInl0 vu) ⟨.inr (.inr d), hwU⟩ := deleteVerts_top_coe_adj.mpr hval
        exact (hreach_inl0 vu hvu).trans h1.reachable
      · let dsym : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) :=
          ⟨.inr (.inr d.symm), ⟨Set.mem_univ _, fun hS ↦ vu.2.2 (Or.inl (hval ▸ hS))⟩⟩
        have h1 : HU.Adj (liftInl0 vu) dsym := deleteVerts_top_coe_adj.mpr hval
        have h2 : HU.Adj dsym ⟨.inr (.inr d), hwU⟩ := deleteVerts_top_coe_adj.mpr d.symm_symm.symm
        exact (hreach_inl0 vu hvu).trans (h1.reachable.trans h2.reachable)

private theorem ncard_darts_between {V : Type*} [Finite V] (G : SimpleGraph V) {X Y : Set V}
    (hXY : Disjoint X Y) : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}.ncard = edgeCountBetween G X Y := by
  have : Finite G.Dart := finite_dart G
  let g : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} → edgeBetween G X Y :=
    fun ⟨d, hdX, hdY⟩ ↦ ⟨s(d.fst, d.snd), sym2_mem_edgeBetween_iff.mpr ⟨d.adj, Or.inl ⟨hdX, hdY⟩⟩⟩
  have hg_bij : Bijective g := ⟨fun ⟨d₁, h₁X, _⟩ ⟨d₂, _, h₂Y⟩ heq ↦ Subtype.ext <| by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Dart.ext _ _ (Prod.ext h1 h2)
      · exact (Set.disjoint_left.mp hXY h₁X (h1 ▸ h₂Y)).elim,
    fun ⟨_, hG, x, hx, y, hy, heq⟩ ↦ by
      subst heq; rw [mem_edgeSet] at hG; exact ⟨⟨⟨(x, y), hG⟩, hx, hy⟩, rfl⟩⟩
  rw [edgeCountBetween_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective g hg_bij)

private theorem isFOddComponent_of_odd_ncard_inGadgetComp {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : V → ℕ} (hf_le : ∀ v : V, f v ≤ (G.neighborSet v).ncard)
    {S T : Set V} (hST : Disjoint S T) (D : (DelGraph G (S ∪ T)).ConnectedComponent)
    (hodd : Odd ({w : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) |
      inGadgetComp D w}.ncard)) : IsFOddComponent G f T D := by
  classical
  have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
  let VD := Subtype.val '' D.supp; have hVD_disj : Disjoint VD (S ∪ T) := disjoint_image_supp D
  let e : tutteGadgetSet G f VD VD ⊕ {d : G.Dart | d.fst ∈ T ∧ d.snd ∈ VD} ≃
      {w : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) | inGadgetComp D w} :=
    { toFun
        | .inl ⟨z, hz⟩ => ⟨⟨z, ⟨Set.mem_univ z, by
            rcases z with _ | (_ | _) <;>
              [exact fun hT ↦ Set.disjoint_left.mp hVD_disj hz (Or.inr hT);
               exact fun hS ↦ Set.disjoint_left.mp hVD_disj hz (Or.inl hS);
               exact fun hS ↦ Set.disjoint_left.mp hVD_disj hz (Or.inl hS)]⟩⟩,
            by rcases z with _ | (_ | _) <;> [exact hz; exact hz; exact Or.inl hz]⟩
        | .inr ⟨d, hdT, hdVD⟩ =>
            ⟨⟨.inr (.inr d), ⟨Set.mem_univ _, fun hS ↦ Set.disjoint_left.mp hST hS hdT⟩⟩,
              Or.inr ⟨hdT, hdVD⟩⟩
      invFun
        | ⟨⟨.inl p, _⟩, hD⟩ => .inl ⟨.inl p, hD⟩
        | ⟨⟨.inr (.inl u), _⟩, hD⟩ => .inl ⟨.inr (.inl u), hD⟩
        | ⟨⟨.inr (.inr d), _⟩, hD⟩ =>
            if hd : d.fst ∈ VD then .inl ⟨.inr (.inr d), hd⟩ else .inr ⟨d, hD.resolve_left hd⟩
      left_inv := by
        rintro (⟨⟨_, _⟩ | (_ | d), hz⟩ | ⟨d, hdT, _⟩) <;> try rfl
        · dsimp only; split_ifs with hd <;> [rfl; exact (hd hz).elim]
        · dsimp only; split_ifs with hd <;>
            [exact (Set.disjoint_left.mp hVD_disj hd (Or.inr hdT)).elim; rfl]
      right_inv := by
        rintro ⟨⟨⟨_, _⟩ | (_ | _), _⟩, _⟩
        · rfl
        · rfl
        · dsimp only; split_ifs <;> rfl }
  have hcard : {w : DelVerts (tutteGadget G f) (tutteGadgetSet G f S T) |
      inGadgetComp D w}.ncard = (tutteGadgetSet G f VD VD).ncard + edgeCountBetween G VD T := by
    have : Finite G.Dart := finite_dart G
    have : Fintype (tutteGadgetSet G f VD VD) := Fintype.ofFinite _
    have : Fintype {d : G.Dart | d.fst ∈ T ∧ d.snd ∈ VD} := Fintype.ofFinite _
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, ncard_darts_between G (hVD_disj.mono_right Set.subset_union_right).symm,
      edgeCountBetween_comm]
  have hf_add : (tutteGadgetSet G f VD VD).ncard + fSum f VD =
      2 * (∑ᶠ u ∈ VD, ((G.neighborSet u).ncard + 1)) := by
    have hc : (∑ᶠ u ∈ VD, ((G.neighborSet u).ncard - f u + 1)) + fSum f VD =
        ∑ᶠ u ∈ VD, ((G.neighborSet u).ncard + 1) := by
      rw [fSum_def, ← finsum_mem_add_distrib (Set.toFinite VD)]
      exact finsum_mem_congr rfl fun u _ ↦ by have := hf_le u; omega
    rw [ncard_tutteGadgetSet, add_assoc, hc, two_mul]
  rw [hcard] at hodd; obtain ⟨k, hk⟩ := hodd
  change (tutteGadgetSet G f VD VD).ncard + edgeCountBetween G VD T = 2 * k + 1 at hk
  rw [isFOddComponent_iff]; change Odd (fSum f VD + edgeCountBetween G VD T)
  exact ⟨(∑ᶠ u ∈ VD, ((G.neighborSet u).ncard + 1)) + edgeCountBetween G VD T - k - 1, by omega⟩

private theorem ncard_oddComponents_tutteGadgetSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {f : V → ℕ} (hf_le : ∀ v : V, f v ≤ (G.neighborSet v).ncard)
    {S T : Set V} (hST : Disjoint S T) :
    ((DelGraph (tutteGadget G f) (tutteGadgetSet G f S T)).oddComponents).ncard ≤
      (∑ᶠ x ∈ S, ((G.neighborSet x).ncard - f x + 1)) + T.ncard +
        (∑ᶠ y ∈ T, (G.neighborSet y ∩ S).ncard) + oddFComponentsCard G f S T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
  have : Fintype (TutteGadgetVert G f) := Fintype.ofFinite _
  let U := tutteGadgetSet G f S T; let HU := DelGraph (tutteGadget G f) U
  let GST := DelGraph G (S ∪ T)
  have : Finite GST.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GST.ConnectedComponent := Fintype.ofFinite _
  have : Fintype S := Fintype.ofFinite S; have : Fintype T := Fintype.ofFinite T
  let DartsTS := {d : G.Dart | d.fst ∈ T ∧ d.snd ∈ S}
  let OddD := {D : GST.ConnectedComponent | IsFOddComponent G f T D}
  have : Fintype DartsTS := Fintype.ofFinite _; have : Fintype OddD := Fintype.ofFinite _
  let mkComp : GST.ConnectedComponent → HU.ConnectedComponent := fun D ↦
    let u₀ := D.nonempty_supp.choose
    HU.connectedComponentMk ⟨.inl ⟨u₀.1, 0⟩, ⟨Set.mem_univ _, fun hT ↦ u₀.2.2 (Or.inr hT)⟩⟩
  have hmkComp_supp : ∀ D : GST.ConnectedComponent, (mkComp D).supp = {w | inGadgetComp D w} :=
    fun D ↦ supp_gadgetComp_eq D D.nonempty_supp.choose D.nonempty_supp.choose_spec
  let Dom := ((Σ x : S, Fin ((G.neighborSet x.1).ncard - f x.1 + 1)) ⊕ T) ⊕ (DartsTS ⊕ OddD)
  let Ψ : Dom → HU.ConnectedComponent
    | .inl (.inl ⟨x, i⟩) => HU.connectedComponentMk
        ⟨.inl ⟨x.1, i⟩, ⟨Set.mem_univ _, fun hxT ↦ Set.disjoint_left.mp hST x.2 hxT⟩⟩
    | .inl (.inr y) => HU.connectedComponentMk
        ⟨.inr (.inl y.1), ⟨Set.mem_univ _, fun hyS ↦ Set.disjoint_left.mp hST hyS y.2⟩⟩
    | .inr (.inl d) => HU.connectedComponentMk
        ⟨.inr (.inr d.1), ⟨Set.mem_univ _, fun hS ↦ Set.disjoint_left.mp hST hS d.2.1⟩⟩
    | .inr (.inr D) => mkComp D.1
  have hC2_not_odd : ∀ (d : G.Dart) (hwU : (.inr (.inr d) : TutteGadgetVert G f) ∈
      DelVerts (tutteGadget G f) U),
      d.fst ∈ T → d.snd ∈ T → HU.connectedComponentMk ⟨.inr (.inr d), hwU⟩ ∉ HU.oddComponents := by
    intro d hwU hd1 hd2 hodd
    let w : DelVerts (tutteGadget G f) U := ⟨.inr (.inr d), hwU⟩
    let wsym : DelVerts (tutteGadget G f) U :=
      ⟨.inr (.inr d.symm), ⟨Set.mem_univ _, fun hS ↦ Set.disjoint_left.mp hST hS hd2⟩⟩
    have hw_ne : w ≠ wsym := fun hEq ↦
      d.symm_ne (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val hEq))).symm
    have hadj_pair : HU.Adj w wsym := deleteVerts_top_coe_adj.mpr rfl
    have hsupp2 : (HU.connectedComponentMk w).supp = {w, wsym} :=
      connectedComponentMk_supp_eq (Or.inl rfl)
        (by rintro a b (rfl | rfl) hab <;> rcases b with ⟨⟨v', i'⟩ | (_ | d'), hbU⟩ <;>
              have hH := deleteVerts_top_coe_adj.mp hab
            · rw [tutteGadget_adj_inr_inr_inl] at hH; subst hH; exact (hbU.2 hd1).elim
            · exact hH.elim
            · rw [tutteGadget_adj_inr_inr_inr_inr] at hH; subst hH; exact Or.inr rfl
            · change (tutteGadget G f).Adj (.inr (.inr d.symm)) (.inl ⟨v', i'⟩) at hH
              rw [tutteGadget_adj_inr_inr_inl] at hH; subst hH; exact (hbU.2 hd2).elim
            · exact hH.elim
            · change (tutteGadget G f).Adj (.inr (.inr d.symm)) (.inr (.inr d')) at hH
              rw [tutteGadget_adj_inr_inr_inr_inr, Dart.symm_symm] at hH
              subst hH; exact Or.inl rfl)
        (by rintro _ (rfl | rfl) <;> [exact Reachable.refl _; exact hadj_pair.reachable])
    change Odd (HU.connectedComponentMk w).supp.ncard at hodd
    rw [hsupp2, Set.ncard_pair hw_ne] at hodd; exact absurd hodd (by decide)
  have hsub : HU.oddComponents ⊆ Set.range Ψ := by
    intro K hKodd; obtain ⟨w, hwK⟩ := K.nonempty_supp
    have hK_eq : HU.connectedComponentMk w = K := (ConnectedComponent.mem_supp_iff K w).mp hwK
    have hfrom : ∀ D : GST.ConnectedComponent, inGadgetComp D w → K ∈ Set.range Ψ := fun D hwD ↦ by
      have hw_mem : w ∈ (mkComp D).supp := by rw [hmkComp_supp]; exact hwD
      have hK_comp : mkComp D = K :=
        ((ConnectedComponent.mem_supp_iff (mkComp D) w).mp hw_mem).symm.trans hK_eq
      exact ⟨.inr (.inr ⟨D, isFOddComponent_of_odd_ncard_inGadgetComp hf_le hST D
        (by rw [← hmkComp_supp D, hK_comp]; exact hKodd)⟩), hK_comp⟩
    rcases w with ⟨⟨u, i⟩ | (u | d), hwU⟩
    · by_cases huS : u ∈ S
      · exact ⟨.inl (.inl ⟨⟨u, huS⟩, i⟩), hK_eq⟩
      · let vu : DelVerts G (S ∪ T) := ⟨u, ⟨Set.mem_univ u, fun h ↦ h.elim huS hwU.2⟩⟩
        exact hfrom (GST.connectedComponentMk vu)
          ⟨vu, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    · by_cases huT : u ∈ T
      · exact ⟨.inl (.inr ⟨u, huT⟩), hK_eq⟩
      · let vu : DelVerts G (S ∪ T) := ⟨u, ⟨Set.mem_univ u, fun h ↦ h.elim hwU.2 huT⟩⟩
        exact hfrom (GST.connectedComponentMk vu)
          ⟨vu, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    · by_cases hfstT : d.fst ∈ T
      · by_cases hsndS : d.snd ∈ S
        · exact ⟨.inr (.inl ⟨d, hfstT, hsndS⟩), hK_eq⟩
        · by_cases hsndT : d.snd ∈ T
          · exact (hC2_not_odd d hwU hfstT hsndT (hK_eq ▸ hKodd)).elim
          · let vsnd : DelVerts G (S ∪ T) := ⟨d.snd, ⟨Set.mem_univ _, fun h ↦ h.elim hsndS hsndT⟩⟩
            exact hfrom (GST.connectedComponentMk vsnd)
              (Or.inr ⟨hfstT, vsnd, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩)
      · let vfst : DelVerts G (S ∪ T) := ⟨d.fst, ⟨Set.mem_univ _, fun h ↦ h.elim hwU.2 hfstT⟩⟩
        exact hfrom (GST.connectedComponentMk vfst)
          (Or.inl ⟨vfst, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩)
  have hrange_le : (Set.range Ψ).ncard ≤ Fintype.card Dom := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hDom_card : Fintype.card Dom =
      (∑ᶠ x ∈ S, ((G.neighborSet x).ncard - f x + 1)) + T.ncard +
        (∑ᶠ y ∈ T, (G.neighborSet y ∩ S).ncard) + oddFComponentsCard G f S T := by
    dsimp only [Dom]; rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : (∑ x : S, ((G.neighborSet x.1).ncard - f x.1 + 1)) =
        ∑ᶠ x ∈ S, ((G.neighborSet x).ncard - f x + 1) := by
      rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    rw [h1, ← Nat.card_eq_fintype_card (α := T), Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card (α := DartsTS), Nat.card_coe_set_eq,
      ncard_darts_between G hST.symm, edgeCountBetween_eq_sum_ncard G hST.symm,
      ← Nat.card_eq_fintype_card (α := OddD), Nat.card_coe_set_eq, ← oddFComponentsCard_def]; omega
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange_le).trans_eq hDom_card

private theorem tutteDeficiency_le_ncard_sub_oddComponents_ncard {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : V → ℕ} (hf_le : ∀ v : V, f v ≤ (G.neighborSet v).ncard)
    {S T : Set V} (hST : Disjoint S T) :
    tutteDeficiency G f S T ≤ ((tutteGadgetSet G f S T).ncard : ℤ) -
      (((DelGraph (tutteGadget G f) (tutteGadgetSet G f S T)).oddComponents).ncard : ℤ) := by
  have hS_add : (∑ᶠ x ∈ S, ((G.neighborSet x).ncard - f x + 1)) + fSum f S =
      ∑ᶠ x ∈ S, ((G.neighborSet x).ncard + 1) := by
    rw [fSum_def, ← finsum_mem_add_distrib (Set.toFinite S)]
    exact finsum_mem_congr rfl fun x _ ↦ by have := hf_le x; omega
  have hT_add : (∑ᶠ y ∈ T, ((G.neighborSet y).ncard - f y + 1)) + fSum f T =
      (∑ᶠ y ∈ T, (G.neighborSet y).ncard) + T.ncard := by
    rw [fSum_def, ← finsum_mem_add_distrib (Set.toFinite T), ← finsum_mem_const_one T,
      ← finsum_mem_add_distrib (Set.toFinite T)]
    exact finsum_mem_congr rfl fun y _ ↦ by have := hf_le y; omega
  have hT_deg : (∑ᶠ y ∈ T, (G.neighborSet y ∩ S).ncard) + degSumDelete G S T =
      ∑ᶠ y ∈ T, (G.neighborSet y).ncard := by
    rw [degSumDelete_def, ← finsum_mem_add_distrib (Set.toFinite T)]
    exact finsum_mem_congr rfl fun y _ ↦ ncard_inter_add_ncard_sdiff (G.neighborSet y) S
  have := ncard_oddComponents_tutteGadgetSet_le hf_le hST
  rw [ncard_tutteGadgetSet G f S T, tutteDeficiency_def]; omega

/-- **Tutte's $f$-Factor Theorem**: a finite simple graph `G` has an `(f, f)`-factor if and only if
`0 ≤ tutteDeficiency G f S T` for all disjoint vertex subsets `S, T : Set V`. -/
theorem hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → ℕ) :
    G.HasGFFactor f f ↔ ∀ S T : Set V, Disjoint S T → 0 ≤ tutteDeficiency G f S T := by
  refine ⟨fun hF _ _ hST ↦ tutteDeficiency_nonneg_of_hasGFFactor hF hST, fun hall ↦ ?_⟩
  by_cases hbad : ∃ v : V, (G.neighborSet v).ncard < f v
  · obtain ⟨v, hv⟩ := hbad; have h0 := hall ∅ {v} (by simp)
    rw [tutteDeficiency_def, fSum_empty, degSumDelete_singleton_right, Set.sdiff_empty,
      fSum_singleton] at h0; omega
  · push Not at hbad; have : Finite (TutteGadgetVert G f) := finite_tutteGadgetVert G f
    obtain ⟨M, hM⟩ : ∃ M : (tutteGadget G f).Subgraph, M.IsPerfectMatching :=
      tutte.mpr fun U hU ↦ by
        obtain ⟨S, T, hST, hST_viol⟩ := exists_disjoint_isTutteViolator_tutteGadgetSet hU
        change (tutteGadgetSet G f S T).ncard <
          ((DelGraph (tutteGadget G f) (tutteGadgetSet G f S T)).oddComponents).ncard at hST_viol
        have := hall S T hST
        have := tutteDeficiency_le_ncard_sub_oddComponents_ncard hbad hST; omega
    exact ⟨factorOfTutteGadgetMatching G f M, isGFFactor_factorOfTutteGadgetMatching hbad hM⟩

end Papers.arxiv_2508_11302
