module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Densest Subgraph Preliminaries

Core definitions and basic API lemmas for Section 2 (`sec:prelim`) of
*New Parallel and Streaming Algorithms for Directed Densest Subgraph* (`arXiv:2509.21729`).

A directed graph `G : Digraph V` on a finite vertex type `V` is viewed equivalently as a
bipartite undirected graph `toBipartiteSimpleGraph G` on `V ⊕ V` where `inl u` is adjacent to
`inr v` iff `G.Adj u v`. For vertex subsets `S, T : Finset V`, we define the directed edge set
`edgesBetween G S T`, induced left/right degrees `degLeft` and `degRight`, directed density
`density G S T = |E_G(S, T)| / √(|S| · |T|)`, and exact/approximate directed densest subgraphs.

## Main definitions

* `Papers.arxiv_2509_21729.edgesBetween`: directed edges from `S` to `T` in `G`.
* `Papers.arxiv_2509_21729.degLeft`, `degRight`: degrees in the induced bipartite subgraph.
* `Papers.arxiv_2509_21729.density`: directed density `|E_G(S, T)| / √(|S| · |T|)`.
* `Papers.arxiv_2509_21729.ratio`: aspect ratio `√(|S| / |T|)`.
* `Papers.arxiv_2509_21729.IsDensestSubgraph`: exact directed densest subgraph predicate.
* `Papers.arxiv_2509_21729.IsApproxDensestSubgraph`: `c`-approximate directed densest subgraph.
* `Papers.arxiv_2509_21729.toBipartiteSimpleGraph`: directed-to-bipartite transformation.

## Main results

* `sum_degLeft_eq_card_edgesBetween`, `sum_degRight_eq_card_edgesBetween`: degree-sum identities.
* `exists_isDensestSubgraph`: every directed graph on a nonempty finite vertex set has a directed
  densest subgraph.
* `one_le_density_of_isDensestSubgraph`, `density_le_card`: density range `[1, |V|]` when `G` has
  at least one edge.
* `ratio_ge_inv_sqrt_card`, `ratio_le_sqrt_card`: aspect ratio bounds `[1 / √|V|, √|V|]`.
* `toBipartiteSimpleGraph_isBipartiteWith`: the bipartite representation is bipartite with sides
  `Sum.inl` and `Sum.inr`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section Basic

variable {V : Type*}

/-- The set of directed edges of `G` from `S` to `T`:
`E_G(S, T) = {(u, v) ∈ S × T | G.Adj u v}`. -/
noncomputable def edgesBetween (G : Digraph V) (S T : Finset V) : Finset (V × V) :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  (S ×ˢ T).filter fun e ↦ G.Adj e.1 e.2

/-- Out-degree of `u` into `T` in the induced bipartite subgraph on `(S, T)`. -/
noncomputable def degLeft (G : Digraph V) (T : Finset V) (u : V) : ℕ :=
  let _ : DecidablePred (G.Adj u) := Classical.decPred (G.Adj u)
  (T.filter fun v ↦ G.Adj u v).card

/-- In-degree of `v` from `S` in the induced bipartite subgraph on `(S, T)`. -/
noncomputable def degRight (G : Digraph V) (S : Finset V) (v : V) : ℕ :=
  let _ : DecidablePred (fun u ↦ G.Adj u v) := Classical.decPred (fun u ↦ G.Adj u v)
  (S.filter fun u ↦ G.Adj u v).card

/-- Directed subgraph density `ρ(S, T) = |E_G(S, T)| / √(|S| · |T|)`. -/
noncomputable def density (G : Digraph V) (S T : Finset V) : ℝ :=
  ((edgesBetween G S T).card : ℝ) / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))

/-- Aspect ratio `z(S, T) = √(|S| / |T|)` of a vertex-subset pair `(S, T)`. -/
noncomputable def ratio (S T : Finset V) : ℝ :=
  Real.sqrt ((S.card : ℝ) / (T.card : ℝ))

/-- `(S*, T*)` is a directed densest subgraph of `G` if `S*, T*` are nonempty and maximize
`density G` over all pairs of finite subsets of `V`. -/
structure IsDensestSubgraph (G : Digraph V) (S T : Finset V) : Prop where
  /-- The left vertex subset is nonempty. -/
  left_nonempty : S.Nonempty
  /-- The right vertex subset is nonempty. -/
  right_nonempty : T.Nonempty
  /-- Maximality of `density G S T` over all finite pairs `(A, B)`. -/
  le_density : ∀ A B : Finset V, density G A B ≤ density G S T

/-- `(S, T)` is a `c`-approximate directed densest subgraph of `G` if `S, T` are nonempty and
`density G A B ≤ c * density G S T` for all `A, B : Finset V`. -/
structure IsApproxDensestSubgraph (G : Digraph V) (c : ℝ) (S T : Finset V) : Prop where
  /-- The left vertex subset is nonempty. -/
  left_nonempty : S.Nonempty
  /-- The right vertex subset is nonempty. -/
  right_nonempty : T.Nonempty
  /-- Approximation bound `ρ(A, B) ≤ c · ρ(S, T)` over all finite pairs `(A, B)`. -/
  le_mul_density : ∀ A B : Finset V, density G A B ≤ c * density G S T

/-- The undirected bipartite graph on `V ⊕ V` corresponding to a directed graph `G : Digraph V`
(Section 2, "Transformation: General directed to bipartite undirected graph"). -/
def toBipartiteSimpleGraph (G : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr v => G.Adj u v
    | Sum.inr v, Sum.inl u => G.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- The bipartite transformation `toBipartiteSimpleGraph G` is bipartite with sides
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem toBipartiteSimpleGraph_isBipartiteWith (G : Digraph V) :
    (toBipartiteSimpleGraph G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    exact Sum.inl_ne_inr h.symm
  · rintro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr v => exact Or.inl ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    | inr v =>
      cases y with
      | inl u => exact Or.inr ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩
      | inr _ => exact False.elim hxy

/-- Membership characterization for `edgesBetween`. -/
theorem mem_edgesBetween {G : Digraph V} {S T : Finset V} {e : V × V} :
    e ∈ edgesBetween G S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
  classical
  simp only [edgesBetween, mem_filter, mem_product, and_assoc]

/-- `edgesBetween` is monotone in both vertex subsets. -/
theorem edgesBetween_mono {G : Digraph V} {S₁ S₂ T₁ T₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    edgesBetween G S₁ T₁ ⊆ edgesBetween G S₂ T₂ := by
  intro e he
  rw [mem_edgesBetween] at he ⊢
  exact ⟨hS he.1, hT he.2.1, he.2.2⟩

/-- `edgesBetween` is monotone in the digraph relation. -/
theorem edgesBetween_mono_graph {G H : Digraph V} (hGH : G ≤ H) (S T : Finset V) :
    edgesBetween G S T ⊆ edgesBetween H S T := by
  intro e he
  rw [mem_edgesBetween] at he ⊢
  exact ⟨he.1, he.2.1, hGH he.2.2⟩

/-- Formula for `degLeft G T u` as the cardinality of `{v ∈ T | G.Adj u v}`. -/
theorem degLeft_eq_card_filter (G : Digraph V) (T : Finset V) (u : V)
    [DecidablePred (G.Adj u)] :
    degLeft G T u = (T.filter fun v ↦ G.Adj u v).card := by
  unfold degLeft
  exact congrArg Finset.card (by ext v; simp)

/-- Formula for `degRight G S v` as the cardinality of `{u ∈ S | G.Adj u v}`. -/
theorem degRight_eq_card_filter (G : Digraph V) (S : Finset V) (v : V)
    [DecidablePred (fun u ↦ G.Adj u v)] :
    degRight G S v = (S.filter fun u ↦ G.Adj u v).card := by
  unfold degRight
  exact congrArg Finset.card (by ext u; simp)

/-- `degLeft` is monotone in `T`. -/
@[gcongr]
theorem degLeft_mono {G : Digraph V} {T₁ T₂ : Finset V} (hT : T₁ ⊆ T₂) (u : V) :
    degLeft G T₁ u ≤ degLeft G T₂ u := by
  classical
  exact card_le_card (filter_subset_filter _ hT)

/-- `degRight` is monotone in `S`. -/
@[gcongr]
theorem degRight_mono {G : Digraph V} {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) (v : V) :
    degRight G S₁ v ≤ degRight G S₂ v := by
  classical
  exact card_le_card (filter_subset_filter _ hS)

/-- `degLeft` is bounded above by `T.card`. -/
theorem degLeft_le_card (G : Digraph V) (T : Finset V) (u : V) :
    degLeft G T u ≤ T.card := by
  classical
  exact card_filter_le _ _

/-- `degRight` is bounded above by `S.card`. -/
theorem degRight_le_card (G : Digraph V) (S : Finset V) (v : V) :
    degRight G S v ≤ S.card := by
  classical
  exact card_filter_le _ _

/-- `degLeft` is monotone in the digraph `G`. -/
theorem degLeft_mono_graph {G H : Digraph V} (hGH : G ≤ H) (T : Finset V) (u : V) :
    degLeft G T u ≤ degLeft H T u := by
  classical
  refine card_le_card fun v hv ↦ ?_
  simp only [mem_filter] at hv ⊢
  exact ⟨hv.1, hGH hv.2⟩

/-- `degRight` is monotone in the digraph `G`. -/
theorem degRight_mono_graph {G H : Digraph V} (hGH : G ≤ H) (S : Finset V) (v : V) :
    degRight G S v ≤ degRight H S v := by
  classical
  refine card_le_card fun u hu ↦ ?_
  simp only [mem_filter] at hu ⊢
  exact ⟨hu.1, hGH hu.2⟩

/-- The sum of left degrees over `S` equals `|E_G(S, T)|`. -/
theorem sum_degLeft_eq_card_edgesBetween (G : Digraph V) (S T : Finset V) :
    ∑ u ∈ S, degLeft G T u = (edgesBetween G S T).card := by
  classical
  simp only [edgesBetween, degLeft, card_filter, sum_product]

/-- The sum of right degrees over `T` equals `|E_G(S, T)|`. -/
theorem sum_degRight_eq_card_edgesBetween (G : Digraph V) (S T : Finset V) :
    ∑ v ∈ T, degRight G S v = (edgesBetween G S T).card := by
  classical
  simp only [edgesBetween, degRight, card_filter, sum_product_right]

/-- Erasing a vertex `u ∈ S` decreases `|E_G(S, T)|` by `degLeft G T u`. -/
theorem card_edgesBetween_erase_left [DecidableEq V] (G : Digraph V) {S T : Finset V} {u : V}
    (hu : u ∈ S) :
    (edgesBetween G (S.erase u) T).card + degLeft G T u = (edgesBetween G S T).card := by
  rw [← sum_degLeft_eq_card_edgesBetween, ← sum_degLeft_eq_card_edgesBetween]
  exact sum_erase_add S (degLeft G T) hu

/-- Erasing a vertex `v ∈ T` decreases `|E_G(S, T)|` by `degRight G S v`. -/
theorem card_edgesBetween_erase_right [DecidableEq V] (G : Digraph V) {S T : Finset V} {v : V}
    (hv : v ∈ T) :
    (edgesBetween G S (T.erase v)).card + degRight G S v = (edgesBetween G S T).card := by
  rw [← sum_degRight_eq_card_edgesBetween, ← sum_degRight_eq_card_edgesBetween]
  exact sum_erase_add T (degRight G S) hv

/-- `density G S T` is always nonnegative. -/
theorem density_nonneg (G : Digraph V) (S T : Finset V) : 0 ≤ density G S T := by
  unfold density
  positivity

/-- If `S` is empty, `density G S T = 0`. -/
@[simp]
theorem density_empty_left (G : Digraph V) (T : Finset V) : density G ∅ T = 0 := by
  simp [density]

/-- If `T` is empty, `density G S T = 0`. -/
@[simp]
theorem density_empty_right (G : Digraph V) (S : Finset V) : density G S ∅ = 0 := by
  simp [density]

/-- `edgesBetween G S T` has size at most `|S| · |T|`. -/
theorem card_edgesBetween_le (G : Digraph V) (S T : Finset V) :
    (edgesBetween G S T).card ≤ S.card * T.card := by
  classical
  calc (edgesBetween G S T).card
      ≤ (S ×ˢ T).card := card_filter_le _ _
    _ = S.card * T.card := card_product S T

/-- The density of `(S, T)` is at most `√(|S| · |T|)`. -/
theorem density_le_sqrt_mul (G : Digraph V) (S T : Finset V) :
    density G S T ≤ Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  unfold density
  by_cases h0 : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) = 0
  · rw [h0, div_zero]
  · have hpos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [div_le_iff₀ hpos, Real.mul_self_sqrt (by positivity)]
    exact_mod_cast card_edgesBetween_le G S T

/-- For any edge `G.Adj u v`, the singleton pair `({u}, {v})` has density `1`. -/
theorem density_singleton_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) :
    density G {u} {v} = 1 := by
  classical
  have hedge : edgesBetween G {u} {v} = {(u, v)} := by
    ext ⟨a, b⟩
    simp only [mem_edgesBetween, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, h⟩
  simp [density, hedge]

/-- Formula for `ratio S T` as `√(|S| / |T|)`. -/
theorem ratio_eq (S T : Finset V) :
    ratio S T = Real.sqrt ((S.card : ℝ) / (T.card : ℝ)) := by
  rfl

/-- For nonempty `S, T`, `ratio S T > 0`. -/
theorem ratio_pos {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) :
    0 < ratio S T := by
  unfold ratio
  have hS' : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hT' : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  exact Real.sqrt_pos.mpr (div_pos hS' hT')

/-- Square of `ratio S T` equals `|S| / |T|`. -/
theorem ratio_sq (S T : Finset V) :
    (ratio S T) ^ 2 = (S.card : ℝ) / (T.card : ℝ) := by
  unfold ratio
  exact Real.sq_sqrt (by positivity)

/-- `density G S T / ratio S T = |E_G(S, T)| / |S|` for nonempty `S, T`. -/
theorem density_div_ratio (G : Digraph V) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    density G S T / ratio S T = ((edgesBetween G S T).card : ℝ) / (S.card : ℝ) := by
  have hS' : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hT' : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  unfold density ratio
  rw [Real.sqrt_mul hS'.le, Real.sqrt_div hS'.le, div_div,
    show Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ) *
        (Real.sqrt (S.card : ℝ) / Real.sqrt (T.card : ℝ)) =
      (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ)) *
        (Real.sqrt (T.card : ℝ) / Real.sqrt (T.card : ℝ)) by ring,
    Real.mul_self_sqrt hS'.le, div_self (Real.sqrt_pos.mpr hT').ne', mul_one]

/-- `density G S T * ratio S T = |E_G(S, T)| / |T|` for nonempty `S, T`. -/
theorem density_mul_ratio (G : Digraph V) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    density G S T * ratio S T = ((edgesBetween G S T).card : ℝ) / (T.card : ℝ) := by
  have hS' : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hT' : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  unfold density ratio
  rw [Real.sqrt_mul hS'.le, Real.sqrt_div hS'.le]
  have hs0 : Real.sqrt (S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS').ne'
  have ht0 : Real.sqrt (T.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT').ne'
  field_simp [hs0, ht0]
  rw [Real.sq_sqrt hT'.le]

/-- Formula for `density G S T` in terms of `|E_G(S, T)|` and `√(|S| · |T|)`. -/
theorem density_eq (G : Digraph V) (S T : Finset V) :
    density G S T = ((edgesBetween G S T).card : ℝ) / Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  rfl

/-- Lower-bound characterization of `density G S T` for nonempty `S, T`. -/
theorem le_density_iff (G : Digraph V) {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty)
    {r : ℝ} :
    r ≤ density G S T ↔
      r * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ ((edgesBetween G S T).card : ℝ) := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hsqpos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
  exact le_div_iff₀ hsqpos

/-- Equivalence between `IsApproxDensestSubgraph` and comparing to a densest subgraph `(S*, T*)`. -/
theorem isApproxDensestSubgraph_iff_of_isDensestSubgraph {G : Digraph V} {c : ℝ}
    {S T Sstar Tstar : Finset V} (hstar : IsDensestSubgraph G Sstar Tstar) :
    IsApproxDensestSubgraph G c S T ↔
      S.Nonempty ∧ T.Nonempty ∧ density G Sstar Tstar ≤ c * density G S T := by
  constructor
  · intro h
    exact ⟨h.left_nonempty, h.right_nonempty, h.le_mul_density Sstar Tstar⟩
  · rintro ⟨hS, hT, hle⟩
    exact ⟨hS, hT, fun A B ↦ (hstar.le_density A B).trans hle⟩

/-- Monotonicity of `IsApproxDensestSubgraph` in the approximation factor `c`. -/
theorem IsApproxDensestSubgraph.mono {G : Digraph V} {c₁ c₂ : ℝ} {S T : Finset V}
    (h : IsApproxDensestSubgraph G c₁ S T) (hle : c₁ ≤ c₂) :
    IsApproxDensestSubgraph G c₂ S T :=
  ⟨h.left_nonempty, h.right_nonempty, fun A B ↦ (h.le_mul_density A B).trans
    (mul_le_mul_of_nonneg_right hle (density_nonneg G S T))⟩

/-- If `G` has at least one directed edge, its densest subgraph has density at least `1`. -/
theorem one_le_density_of_isDensestSubgraph {G : Digraph V} {Sstar Tstar : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) (hedge : ∃ u v : V, G.Adj u v) :
    1 ≤ density G Sstar Tstar := by
  obtain ⟨u, v, huv⟩ := hedge
  simpa [density_singleton_of_adj huv] using hstar.le_density {u} {v}

/-- Every directed graph on a nonempty finite vertex set admits a directed densest subgraph. -/
theorem exists_isDensestSubgraph [Finite V] [Nonempty V] (G : Digraph V) :
    ∃ S T : Finset V, IsDensestSubgraph G S T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let nonEmptyPairs : Finset (Finset V × Finset V) :=
    (Finset.univ : Finset (Finset V × Finset V)).filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty
  have hne : nonEmptyPairs.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨({v₀}, {v₀}), ?_⟩
    simp [nonEmptyPairs]
  obtain ⟨⟨S, T⟩, hmem, hmax⟩ := nonEmptyPairs.exists_max_image (fun p ↦ density G p.1 p.2) hne
  simp only [nonEmptyPairs, mem_filter, mem_univ, true_and] at hmem
  refine ⟨S, T, hmem.1, hmem.2, fun A B ↦ ?_⟩
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact hmax (A, B) (by simp [nonEmptyPairs, hA, hB])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, density_empty_right]
      exact density_nonneg G S T
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, density_empty_left]
    exact density_nonneg G S T

end Basic

section Finite

variable {V : Type*} [Fintype V]

/-- Every pair `(S, T)` in a finite graph has density at most `|V|`. -/
theorem density_le_card (G : Digraph V) (S T : Finset V) :
    density G S T ≤ (Fintype.card V : ℝ) := by
  refine (density_le_sqrt_mul G S T).trans ?_
  have hS : (S.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ S)
  have hT : (T.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ T)
  calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
      ≤ Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
        exact Real.sqrt_le_sqrt (mul_le_mul hS hT (by positivity) (by positivity))
    _ = (Fintype.card V : ℝ) := Real.sqrt_mul_self (by positivity)

/-- For nonempty `S, T ⊆ V`, `ratio S T ≥ 1 / √|V|`. -/
theorem inv_sqrt_card_le_ratio {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) :
    1 / Real.sqrt (Fintype.card V : ℝ) ≤ ratio S T := by
  have hVpos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hT.card_pos (card_le_univ T))
  have hS1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hS.card_pos
  have hTle : (T.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ T)
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  unfold ratio
  rw [show (1 : ℝ) / Real.sqrt (Fintype.card V : ℝ) = Real.sqrt (1 / (Fintype.card V : ℝ)) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  refine Real.sqrt_le_sqrt ?_
  exact div_le_div₀ (by positivity) hS1 hTpos hTle

/-- For nonempty `S, T ⊆ V`, `ratio S T ≤ √|V|`. -/
theorem ratio_le_sqrt_card {S T : Finset V} (hT : T.Nonempty) :
    ratio S T ≤ Real.sqrt (Fintype.card V : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T.card := Nat.one_le_cast.mpr hT.card_pos
  have hSle : (S.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ S)
  unfold ratio
  refine Real.sqrt_le_sqrt ?_
  exact (div_le_self (by positivity) hT1).trans hSle

end Finite

end Papers.arxiv_2509_21729
