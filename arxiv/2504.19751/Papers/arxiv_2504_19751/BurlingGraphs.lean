module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Koutsoutis, Kilian Krause, Chun-Hung
   Liu, Mirza Redzic, Torsten Ueckerdt, "On the Relation Between Treewidth, Tree-Independence
   Number, and Tree-Chromatic Number of Graphs", arXiv:2504.19751,
   https://arxiv.org/abs/2504.19751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily
public import PaperLib.Combinatorics.GraphMinor.TreeParameters
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Burling Graphs, Star Forests, and Walczak's Weight Lemma

This module formalizes Section 3 (`sec:solution`, lines 471--516) of Koutsoutis--Krause--Liu--
Redzic--Ueckerdt (arXiv:2504.19751), verified under standard Lean axioms:

1. **Burling sequence `(G_n, S_n)`**: 1-based vertex types `BurlingVertex n`, stable-set index
   types `BurlingStableIdx n`, Burling graphs `burlingGraph n`, canonical stable sets
   `burlingStableSet n` / `burlingStableSets n`, independence, nonemptiness, injectivity, exact
   cardinalities `2 ^ (2 ^ (n - 1) - 1)`, and edge existence for `2 ≤ n`.
2. **Star forests**: 2-colorability `isStarForest_colorable_two` on canonical
   `SimpleGraph.IsStarForest` (imported from
   `PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily`).
3. **Tree-chromatic number**: `exists_isTreeDecomposition_starForest_burlingGraph` (with leaf bags
   `S ∪ Q ∪ {v_{S,Q}}`), `treeChromaticNum_burlingGraph_le_two`, and
   `treeChromaticNum_burlingGraph`.
4. **Walczak's weight lemma**: `exists_weight_burlingGraph` and `exists_weight_burlingGraph_real`,
   proved directly by induction with `∀ v, 1 ≤ w v`.

## Main declarations

* `Papers.arxiv_2504_19751.BurlingVertex`, `Papers.arxiv_2504_19751.BurlingStableIdx`,
  `Papers.arxiv_2504_19751.burlingGraph`, `Papers.arxiv_2504_19751.burlingStableSet`,
  `Papers.arxiv_2504_19751.burlingStableSets`, `Papers.arxiv_2504_19751.card_burlingStableSets`.
* `Papers.arxiv_2504_19751.isStarForest_colorable_two`.
* `Papers.arxiv_2504_19751.exists_isTreeDecomposition_starForest_burlingGraph`,
  `Papers.arxiv_2504_19751.treeChromaticNum_burlingGraph_le_two`,
  `Papers.arxiv_2504_19751.treeChromaticNum_burlingGraph`.
* `Papers.arxiv_2504_19751.exists_weight_burlingGraph`,
  `Papers.arxiv_2504_19751.exists_weight_burlingGraph_real`.

## Source correspondence

* Burling sequence $(G_n, \mathcal{S}_n)$ (`main.tex:473-479`) — `burlingGraph`,
  `burlingStableSets`.
* Star forests (`main.tex:484-485`) — `SimpleGraph.IsStarForest`, `isStarForest_colorable_two`.
* `\label{lemma:Burling-treex}` (`main.tex:487-489`) —
  `exists_isTreeDecomposition_starForest_burlingGraph`, `treeChromaticNum_burlingGraph_le_two`.
* `\label{lemma:Burling-frac}` (`main.tex:514-516`) — `exists_weight_burlingGraph`,
  `exists_weight_burlingGraph_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19751

open SimpleGraph

/-! ### 1. Burling Sequence `(G_n, S_n)` -/

section BurlingSequence

/-- Auxiliary `0`-based index type for the canonical stable-set family `S_{k+1}`. -/
@[expose] def BurlingStableIdxAux : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × BurlingStableIdxAux k × BurlingStableIdxAux k

/-- Auxiliary `0`-based vertex type for the Burling graph `G_{k+1}`. -/
@[expose] def BurlingVertexAux : ℕ → Type
  | 0 => Unit
  | k + 1 => BurlingVertexAux k ⊕ (BurlingStableIdxAux k × BurlingVertexAux k) ⊕
      (BurlingStableIdxAux k × BurlingStableIdxAux k)

instance instFintypeBurlingStableIdxAux : ∀ k : ℕ, Fintype (BurlingStableIdxAux k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => let _ := instFintypeBurlingStableIdxAux k
    inferInstanceAs (Fintype (Bool × BurlingStableIdxAux k × BurlingStableIdxAux k))

instance instDecidableEqBurlingStableIdxAux : ∀ k : ℕ, DecidableEq (BurlingStableIdxAux k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => let _ := instDecidableEqBurlingStableIdxAux k
    inferInstanceAs (DecidableEq (Bool × BurlingStableIdxAux k × BurlingStableIdxAux k))

instance instNonemptyBurlingStableIdxAux : ∀ k : ℕ, Nonempty (BurlingStableIdxAux k)
  | 0 => ⟨()⟩
  | k + 1 => let _ := instNonemptyBurlingStableIdxAux k
    ⟨(false, Classical.arbitrary _, Classical.arbitrary _)⟩

instance instFintypeBurlingVertexAux : ∀ k : ℕ, Fintype (BurlingVertexAux k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => let _ := instFintypeBurlingVertexAux k; let _ := instFintypeBurlingStableIdxAux k
    inferInstanceAs (Fintype (BurlingVertexAux k ⊕ (BurlingStableIdxAux k × BurlingVertexAux k) ⊕
      (BurlingStableIdxAux k × BurlingStableIdxAux k)))

instance instDecidableEqBurlingVertexAux : ∀ k : ℕ, DecidableEq (BurlingVertexAux k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => let _ := instDecidableEqBurlingVertexAux k
    let _ := instDecidableEqBurlingStableIdxAux k
    inferInstanceAs (DecidableEq (BurlingVertexAux k ⊕
      (BurlingStableIdxAux k × BurlingVertexAux k) ⊕
      (BurlingStableIdxAux k × BurlingStableIdxAux k)))

instance instNonemptyBurlingVertexAux : ∀ k : ℕ, Nonempty (BurlingVertexAux k)
  | 0 => ⟨()⟩
  | k + 1 => let _ := instNonemptyBurlingVertexAux k; ⟨Sum.inl (Classical.arbitrary _)⟩

/-- `1`-based index type for the canonical stable-set family `S_n` (`n ≥ 1`). -/
@[expose] def BurlingStableIdx (n : ℕ) : Type := BurlingStableIdxAux (n - 1)

/-- `1`-based vertex type for the Burling graph `G_n` (`n ≥ 1`). -/
@[expose] def BurlingVertex (n : ℕ) : Type := BurlingVertexAux (n - 1)

/-- Definitional expansion of `BurlingStableIdx`. -/
lemma burlingStableIdx_def (n : ℕ) : BurlingStableIdx n = BurlingStableIdxAux (n - 1) := rfl

/-- Definitional expansion of `BurlingVertex`. -/
lemma burlingVertex_def (n : ℕ) : BurlingVertex n = BurlingVertexAux (n - 1) := rfl

instance instFintypeBurlingStableIdx (n : ℕ) : Fintype (BurlingStableIdx n) :=
  instFintypeBurlingStableIdxAux (n - 1)
instance instDecidableEqBurlingStableIdx (n : ℕ) : DecidableEq (BurlingStableIdx n) :=
  instDecidableEqBurlingStableIdxAux (n - 1)
instance instNonemptyBurlingStableIdx (n : ℕ) : Nonempty (BurlingStableIdx n) :=
  instNonemptyBurlingStableIdxAux (n - 1)
instance instFintypeBurlingVertex (n : ℕ) : Fintype (BurlingVertex n) :=
  instFintypeBurlingVertexAux (n - 1)
instance instDecidableEqBurlingVertex (n : ℕ) : DecidableEq (BurlingVertex n) :=
  instDecidableEqBurlingVertexAux (n - 1)
instance instNonemptyBurlingVertex (n : ℕ) : Nonempty (BurlingVertex n) :=
  instNonemptyBurlingVertexAux (n - 1)

private def vInl {k : ℕ} (x : BurlingVertexAux k) : BurlingVertexAux (k + 1) := .inl x
private def vCopy {k : ℕ} (S : BurlingStableIdxAux k) (y : BurlingVertexAux k) :
    BurlingVertexAux (k + 1) := .inr (.inl (S, y))
private def vApex {k : ℕ} (S Q : BurlingStableIdxAux k) :
    BurlingVertexAux (k + 1) := .inr (.inr (S, Q))
private def idxMk {k : ℕ} (b : Bool) (S Q : BurlingStableIdxAux k) :
    BurlingStableIdxAux (k + 1) := (b, S, Q)

private lemma vInl_eq_iff {k : ℕ} {x y : BurlingVertexAux k} : vInl x = vInl y ↔ x = y :=
  ⟨fun h ↦ Sum.inl.inj h, congrArg vInl⟩
private lemma vCopy_eq_iff {k : ℕ} {S₁ S₂ : BurlingStableIdxAux k}
    {y₁ y₂ : BurlingVertexAux k} : vCopy S₁ y₁ = vCopy S₂ y₂ ↔ S₁ = S₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma vApex_eq_iff {k : ℕ} {S₁ S₂ Q₁ Q₂ : BurlingStableIdxAux k} :
    vApex S₁ Q₁ = vApex S₂ Q₂ ↔ S₁ = S₂ ∧ Q₁ = Q₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma vInl_ne_vCopy {k : ℕ} {x y : BurlingVertexAux k} {S : BurlingStableIdxAux k} :
    vInl x ≠ vCopy S y := fun h ↦ by cases h
private lemma vInl_ne_vApex {k : ℕ} {x : BurlingVertexAux k} {S Q : BurlingStableIdxAux k} :
    vInl x ≠ vApex S Q := fun h ↦ by cases h
private lemma vCopy_ne_vApex {k : ℕ} {S₁ S₂ Q : BurlingStableIdxAux k}
    {y : BurlingVertexAux k} : vCopy S₁ y ≠ vApex S₂ Q := fun h ↦ by cases h

private lemma vertexSucc_decomp {k : ℕ} (u : BurlingVertexAux (k + 1)) :
    (∃ x, vInl x = u) ∨ (∃ S y, vCopy S y = u) ∨ (∃ S Q, vApex S Q = u) := by
  rcases u with x | ⟨S, y⟩ | ⟨S, Q⟩
  exacts [Or.inl ⟨x, rfl⟩, Or.inr (Or.inl ⟨S, y, rfl⟩), Or.inr (Or.inr ⟨S, Q, rfl⟩)]

private lemma idxSucc_decomp {k : ℕ} (i : BurlingStableIdxAux (k + 1)) :
    ∃ b S Q, idxMk b S Q = i := by rcases i with ⟨b, S, Q⟩; exact ⟨b, S, Q, rfl⟩

/-- Auxiliary `0`-based canonical stable set indexed by `i : BurlingStableIdxAux k`. -/
def burlingStableSetAux : (k : ℕ) → BurlingStableIdxAux k → Finset (BurlingVertexAux k)
  | 0, _ => Finset.univ
  | k + 1, (false, S, Q) =>
    (burlingStableSetAux k S).image vInl ∪ (burlingStableSetAux k Q).image (vCopy S)
  | k + 1, (true, S, Q) =>
    insert (vApex S Q) ((burlingStableSetAux k S).image vInl)

private lemma mem_burlingStableSetAux_false (k : ℕ) (S Q : BurlingStableIdxAux k)
    (u : BurlingVertexAux (k + 1)) :
    u ∈ burlingStableSetAux (k + 1) (idxMk false S Q) ↔
      (∃ x ∈ burlingStableSetAux k S, vInl x = u) ∨
        (∃ y ∈ burlingStableSetAux k Q, vCopy S y = u) := by
  change u ∈ (burlingStableSetAux k S).image vInl ∪
    (burlingStableSetAux k Q).image (vCopy S) ↔ _; simp

private lemma mem_burlingStableSetAux_true (k : ℕ) (S Q : BurlingStableIdxAux k)
    (u : BurlingVertexAux (k + 1)) :
    u ∈ burlingStableSetAux (k + 1) (idxMk true S Q) ↔
      u = vApex S Q ∨ (∃ x ∈ burlingStableSetAux k S, vInl x = u) := by
  change u ∈ insert (vApex S Q) ((burlingStableSetAux k S).image vInl) ↔ _; simp

/-- Auxiliary `0`-based Burling graph `G_{k+1}` on `BurlingVertexAux k`. -/
def burlingGraphAux : (k : ℕ) → SimpleGraph (BurlingVertexAux k)
  | 0 => ⊥
  | k + 1 =>
    { Adj := fun u v ↦ match u, v with
        | .inl x, .inl y => (burlingGraphAux k).Adj x y
        | .inr (.inl (S₁, x)), .inr (.inl (S₂, y)) => S₁ = S₂ ∧ (burlingGraphAux k).Adj x y
        | .inr (.inl (S₁, x)), .inr (.inr (S₂, Q)) => S₁ = S₂ ∧ x ∈ burlingStableSetAux k Q
        | .inr (.inr (S₁, Q)), .inr (.inl (S₂, x)) => S₁ = S₂ ∧ x ∈ burlingStableSetAux k Q
        | _, _ => False
      symm := ⟨fun u v h ↦ by
        rcases u with x | ⟨S₁, x⟩ | ⟨S₁, Q₁⟩ <;> rcases v with y | ⟨S₂, y⟩ | ⟨S₂, Q₂⟩ <;>
          simp only at h ⊢
        exacts [h.symm, ⟨h.1.symm, h.2.symm⟩, ⟨h.1.symm, h.2⟩, ⟨h.1.symm, h.2⟩]⟩
      loopless := ⟨fun u h ↦ by
        rcases u with x | ⟨S, x⟩ | ⟨S, Q⟩ <;> simp only at h
        exacts [(burlingGraphAux k).loopless.irrefl x h,
          (burlingGraphAux k).loopless.irrefl x h.2]⟩ }

private lemma adj_vInl_vInl {k : ℕ} (x y : BurlingVertexAux k) :
    (burlingGraphAux (k + 1)).Adj (vInl x) (vInl y) ↔ (burlingGraphAux k).Adj x y := Iff.rfl
private lemma adj_vCopy_vCopy {k : ℕ} (S₁ S₂ : BurlingStableIdxAux k)
    (x y : BurlingVertexAux k) : (burlingGraphAux (k + 1)).Adj (vCopy S₁ x) (vCopy S₂ y) ↔
      S₁ = S₂ ∧ (burlingGraphAux k).Adj x y := Iff.rfl
private lemma adj_vCopy_vApex {k : ℕ} (S₁ S₂ Q : BurlingStableIdxAux k)
    (x : BurlingVertexAux k) : (burlingGraphAux (k + 1)).Adj (vCopy S₁ x) (vApex S₂ Q) ↔
      S₁ = S₂ ∧ x ∈ burlingStableSetAux k Q := Iff.rfl
private lemma adj_vApex_vCopy {k : ℕ} (S₁ S₂ Q : BurlingStableIdxAux k)
    (x : BurlingVertexAux k) : (burlingGraphAux (k + 1)).Adj (vApex S₁ Q) (vCopy S₂ x) ↔
      S₁ = S₂ ∧ x ∈ burlingStableSetAux k Q := Iff.rfl

/-- `1`-based Burling graph `G_n` (`n ≥ 1`). -/
def burlingGraph (n : ℕ) : SimpleGraph (BurlingVertex n) := burlingGraphAux (n - 1)

/-- Definitional expansion of `burlingGraph`. -/
lemma burlingGraph_def (n : ℕ) : burlingGraph n = burlingGraphAux (n - 1) := by
  unfold burlingGraph; rfl

/-- `1`-based canonical stable set indexed by `i : BurlingStableIdx n` (`n ≥ 1`). -/
def burlingStableSet (n : ℕ) (i : BurlingStableIdx n) : Finset (BurlingVertex n) :=
  burlingStableSetAux (n - 1) i

/-- Definitional expansion of `burlingStableSet`. -/
lemma burlingStableSet_def (n : ℕ) (i : BurlingStableIdx n) :
    burlingStableSet n i = burlingStableSetAux (n - 1) i := by
  unfold burlingStableSet; rfl

/-- `1`-based collection `S_n` of canonical stable sets of `G_n` (`n ≥ 1`). -/
def burlingStableSets (n : ℕ) : Finset (Finset (BurlingVertex n)) :=
  Finset.univ.image (burlingStableSet n)

/-- Definitional expansion of `burlingStableSets`. -/
lemma burlingStableSets_def (n : ℕ) :
    burlingStableSets n = Finset.univ.image (burlingStableSet n) := by
  unfold burlingStableSets; rfl

/-- Membership characterization for `burlingStableSets`. -/
@[simp, grind =]
lemma mem_burlingStableSets_iff {n : ℕ} {S : Finset (BurlingVertex n)} :
    S ∈ burlingStableSets n ↔ ∃ i : BurlingStableIdx n, burlingStableSet n i = S := by
  rw [burlingStableSets_def, Finset.mem_image]; simp

private lemma burlingStableSetAux_isIndepSet :
    ∀ (k : ℕ) (i : BurlingStableIdxAux k),
      (burlingGraphAux k).IsIndepSet (burlingStableSetAux k i : Set (BurlingVertexAux k))
  | 0, _ => fun _ _ _ _ _ hadj ↦ hadj
  | k + 1, i => by
    obtain ⟨b, S, Q, rfl⟩ := idxSucc_decomp i
    have ihS := burlingStableSetAux_isIndepSet k S
    have ihQ := burlingStableSetAux_isIndepSet k Q
    intro u hu v hv hne hadj; cases b
    · rw [Finset.mem_coe, mem_burlingStableSetAux_false] at hu hv
      rcases hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
        rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> try exact hadj.elim
      · exact ihS hx hy (fun h ↦ hne (congrArg vInl h)) ((adj_vInl_vInl x y).mp hadj)
      · exact ihQ hx hy (fun h ↦ hne (congrArg (vCopy S) h)) ((adj_vCopy_vCopy S S x y).mp hadj).2
    · rw [Finset.mem_coe, mem_burlingStableSetAux_true] at hu hv
      rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨y, hy, rfl⟩ <;>
        try exact hadj.elim
      exact ihS hx hy (fun h ↦ hne (congrArg vInl h)) ((adj_vInl_vInl x y).mp hadj)

/-- Every canonical set `burlingStableSet n i` is an independent set in `burlingGraph n`. -/
theorem burlingStableSet_isIndepSet (n : ℕ) (i : BurlingStableIdx n) :
    (burlingGraph n).IsIndepSet (burlingStableSet n i : Set (BurlingVertex n)) :=
  burlingStableSetAux_isIndepSet (n - 1) i

private lemma burlingStableSetAux_nonempty :
    ∀ (k : ℕ) (i : BurlingStableIdxAux k), (burlingStableSetAux k i).Nonempty
  | 0, _ => ⟨Classical.arbitrary _, Finset.mem_univ _⟩
  | k + 1, i => by
    obtain ⟨b, S, Q, rfl⟩ := idxSucc_decomp i; cases b
    · obtain ⟨x, hx⟩ := burlingStableSetAux_nonempty k S
      exact ⟨vInl x, (mem_burlingStableSetAux_false k S Q _).mpr (Or.inl ⟨x, hx, rfl⟩)⟩
    · exact ⟨vApex S Q, (mem_burlingStableSetAux_true k S Q _).mpr (Or.inl rfl)⟩

/-- Every canonical stable set `burlingStableSet n i` is nonempty. -/
theorem burlingStableSet_nonempty (n : ℕ) (i : BurlingStableIdx n) :
    (burlingStableSet n i).Nonempty :=
  burlingStableSetAux_nonempty (n - 1) i

private lemma vApex_not_mem_false {k : ℕ} (S Q S' Q' : BurlingStableIdxAux k) :
    vApex S' Q' ∉ burlingStableSetAux (k + 1) (idxMk false S Q) := by
  rw [mem_burlingStableSetAux_false]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩); exacts [vInl_ne_vApex h, vCopy_ne_vApex h]

private lemma burlingStableSetAux_injective :
    ∀ (k : ℕ), Function.Injective (burlingStableSetAux k)
  | 0, i₁, i₂, _ =>
    (inferInstanceAs (Subsingleton Unit) : Subsingleton (BurlingStableIdxAux 0)).elim i₁ i₂
  | k + 1, i₁, i₂, h => by
    obtain ⟨b₁, S₁, Q₁, rfl⟩ := idxSucc_decomp i₁
    obtain ⟨b₂, S₂, Q₂, rfl⟩ := idxSucc_decomp i₂
    have ih := burlingStableSetAux_injective k
    cases b₁ <;> cases b₂
    · have hS : S₁ = S₂ := ih <| Finset.ext fun x ↦ by
        have hx := Finset.ext_iff.mp h (vInl x)
        simp only [mem_burlingStableSetAux_false, vInl_eq_iff, vInl_ne_vCopy.symm] at hx
        simpa using hx
      subst hS
      have hQ : Q₁ = Q₂ := ih <| Finset.ext fun y ↦ by
        have hy := Finset.ext_iff.mp h (vCopy S₁ y)
        simp only [mem_burlingStableSetAux_false, vInl_ne_vCopy, vCopy_eq_iff] at hy
        simpa using hy
      subst hQ; rfl
    · exact (vApex_not_mem_false _ _ _ _ (h ▸ (mem_burlingStableSetAux_true k S₂ Q₂ _).mpr
        (Or.inl rfl))).elim
    · exact (vApex_not_mem_false _ _ _ _ (h.symm ▸ (mem_burlingStableSetAux_true k S₁ Q₁ _).mpr
        (Or.inl rfl))).elim
    · rcases (mem_burlingStableSetAux_true k S₂ Q₂ _).mp
        (h.symm ▸ (mem_burlingStableSetAux_true k S₁ Q₁ _).mpr (Or.inl rfl)) with h' | ⟨_, _, h'⟩
      · obtain ⟨rfl, rfl⟩ := vApex_eq_iff.mp h'; rfl
      · exact absurd h' vInl_ne_vApex

/-- Distinct indices in `BurlingStableIdx n` produce distinct stable sets in `burlingGraph n`. -/
theorem burlingStableSet_injective (n : ℕ) : Function.Injective (burlingStableSet n) :=
  burlingStableSetAux_injective (n - 1)

private lemma two_pow_succ_sub_one (k : ℕ) : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

private lemma card_burlingStableIdxAux :
    ∀ k : ℕ, Fintype.card (BurlingStableIdxAux k) = 2 ^ (2 ^ k - 1)
  | 0 => Fintype.card_eq_one_iff.mpr ⟨(), fun x ↦
      (inferInstanceAs (Subsingleton Unit) : Subsingleton (BurlingStableIdxAux 0)).elim x _⟩
  | k + 1 => by
    have ih := card_burlingStableIdxAux k
    change Fintype.card (Bool × BurlingStableIdxAux k × BurlingStableIdxAux k) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih, two_pow_succ_sub_one,
      ← pow_add, ← two_mul, ← pow_succ']

/-- The number of canonical stable sets of `G_n` (`n ≥ 1`) is `2 ^ (2 ^ (n - 1) - 1)`. -/
theorem card_burlingStableIdx (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (BurlingStableIdx n) = 2 ^ (2 ^ (n - 1) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact card_burlingStableIdxAux k

/-- The canonical family `burlingStableSets n` (`n ≥ 1`) has cardinality
`2 ^ (2 ^ (n - 1) - 1)`. -/
theorem card_burlingStableSets (n : ℕ) (hn : 1 ≤ n) :
    (burlingStableSets n).card = 2 ^ (2 ^ (n - 1) - 1) := by
  rw [burlingStableSets_def, Finset.card_image_of_injective _ (burlingStableSet_injective n),
    Finset.card_univ, card_burlingStableIdx n hn]

/-- For every `n ≥ 2`, the Burling graph `burlingGraph n` contains at least one edge. -/
theorem exists_adj_burlingGraph (n : ℕ) (hn : 2 ≤ n) :
    ∃ u v : BurlingVertex n, (burlingGraph n).Adj u v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let S : BurlingStableIdxAux k := Classical.arbitrary _
  let Q : BurlingStableIdxAux k := Classical.arbitrary _
  obtain ⟨x, hx⟩ := burlingStableSetAux_nonempty k Q
  exact ⟨vCopy S x, vApex S Q, (adj_vCopy_vApex S S Q x).mpr ⟨rfl, hx⟩⟩

end BurlingSequence

/-! ### 2. Star Forests -/

section StarForest

/-- Every star forest is `2`-colorable. -/
theorem isStarForest_colorable_two {V : Type*} {G : SimpleGraph V} (hG : G.IsStarForest) :
    G.Colorable 2 := by
  classical
  rw [SimpleGraph.colorable_iff_forall_connectedComponent]
  intro c
  obtain ⟨r, hr⟩ := SimpleGraph.isStarForest_iff.mp hG c
  refine ⟨Coloring.mk (fun v ↦ if v = r then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  change c.toSimpleGraph.Adj u v at hadj
  rw [hr, SimpleGraph.starGraph_adj] at hadj
  obtain ⟨hne, hur | hvr⟩ := hadj
  · have hv : v ≠ r := hur ▸ hne.symm; simp [hur, hv]
  · have hu : u ≠ r := hvr ▸ hne; simp [hu, hvr]

private lemma walk_right_of_no_cross {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) {u v : (A ∪ B : Set V)}
    (p : (G.induce (A ∪ B)).Walk u v) (hu : u.1 ∈ B) :
    ∃ hv : v.1 ∈ B, (G.induce B).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  induction p with
  | nil => exact ⟨hu, Reachable.rfl⟩
  | @cons x y _ hadj _ ih =>
    have hy : y.1 ∈ B := y.2.elim (fun h ↦ (hAB y.1 h x.1 hu hadj.symm).elim) id
    obtain ⟨hv, hr⟩ := ih hy
    have hadjB : (G.induce B).Adj ⟨x.1, hu⟩ ⟨y.1, hy⟩ := hadj
    exact ⟨hv, hadjB.reachable.trans hr⟩

private lemma isStarForest_induce_union_isolated {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hB : (G.induce B).IsStarForest) : (G.induce (A ∪ B)).IsStarForest := by
  rw [SimpleGraph.isStarForest_iff]
  intro c; obtain ⟨x, hx⟩ := c.nonempty_supp
  rcases x.2 with hxA | hxB
  · have hsub : Subsingleton c.supp := ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ ↦ by
      have huniq : ∀ w : (A ∪ B : Set V), w ∈ c.supp → w = x := fun w hw ↦ by
        obtain ⟨q⟩ := c.reachable_of_mem_supp hx hw
        cases q with
        | nil => rfl
        | @cons _ b _ hadj' _ =>
          exfalso; rcases b.2 with hbA | hbB
          exacts [hA hxA hbA (Subtype.coe_ne_coe.mpr hadj'.ne) hadj', hAB x.1 hxA b.1 hbB hadj']
      exact Subtype.ext ((huniq y hy).trans (huniq z hz).symm)⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    ext u v
    simp [hsub.elim u v]
  · let c' := (G.induce B).connectedComponentMk ⟨x.1, hxB⟩
    have hwr := fun {y} (hy : y ∈ c.supp) ↦
      walk_right_of_no_cross hAB (c.reachable_of_mem_supp hx hy).some hxB
    have hmc' : ∀ {y} (hy : y ∈ c.supp), (⟨y.1, (hwr hy).1⟩ : B) ∈ c'.supp := fun hy ↦
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr (hwr hy).2).symm
    have hmc : ∀ {y : B}, y ∈ c'.supp → (⟨y.1, Or.inr y.2⟩ : (A ∪ B : Set V)) ∈ c.supp := by
      intro y hy; rw [ConnectedComponent.mem_supp_iff] at hy ⊢
      have hr' : (G.induce (A ∪ B)).Reachable x ⟨y.1, Or.inr y.2⟩ :=
        (ConnectedComponent.exact hy.symm).map (G.induceHomOfLE Set.subset_union_right).toHom
      rw [← (ConnectedComponent.mem_supp_iff _ _).mp hx]
      exact (ConnectedComponent.eq.mpr hr').symm
    let e : c'.toSimpleGraph ≃g c.toSimpleGraph :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y.1, Or.inr y.2⟩, hmc hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y.1, (hwr hy).1⟩, hmc' hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    obtain ⟨r', hr'⟩ := SimpleGraph.isStarForest_iff.mp hB c'
    have hst : ∀ a b, c'.toSimpleGraph.Adj a b ↔ (SimpleGraph.starGraph r').Adj a b := fun a b ↦ by
      rw [hr']
    refine ⟨e r', ?_⟩
    ext u v
    rw [← e.symm.map_rel_iff, hst, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
    simp [e.symm.injective.eq_iff, e.symm_apply_eq]

end StarForest

/-! ### 3. Tree-Chromatic Number of Burling Graphs (`lemma:Burling-treex`) -/

section BurlingTreeChromatic

private def AttachVert (I₀ : Type) {ι : Type} (J : ι → Type) : List ι → Type
  | [] => I₀
  | i :: l => AttachVert I₀ J l ⊕ J i

private instance instFintypeAttachVert (I₀ : Type) [Fintype I₀] {ι : Type} (J : ι → Type)
    [∀ i, Fintype (J i)] : ∀ l : List ι, Fintype (AttachVert I₀ J l)
  | [] => inferInstanceAs (Fintype I₀)
  | i :: l => let _ := instFintypeAttachVert I₀ J l
    inferInstanceAs (Fintype (AttachVert I₀ J l ⊕ J i))

private def attachBase {I₀ : Type} {ι : Type} {J : ι → Type} :
    ∀ (l : List ι), I₀ → AttachVert I₀ J l
  | [], t₀ => t₀
  | _ :: l, t₀ => Sum.inl (attachBase l t₀)

private def attachGraph {I₀ : Type} (T₀ : SimpleGraph I₀) {ι : Type} {J : ι → Type}
    (T : ∀ i, SimpleGraph (J i)) (a : ι → I₀) (b : ∀ i, J i) :
    ∀ (l : List ι), SimpleGraph (AttachVert I₀ J l)
  | [] => T₀
  | i :: l => attachTree (attachGraph T₀ T a b l) (T i) (attachBase l (a i)) (b i)

private def attachBag {I₀ V : Type} (X₀ : I₀ → Set V) {ι : Type} {J : ι → Type}
    (Y : ∀ i, J i → Set V) : ∀ (l : List ι), AttachVert I₀ J l → Set V
  | [], t₀ => X₀ t₀
  | i :: l, u => Sum.elim (attachBag X₀ Y l) (Y i) u

private lemma isTree_attachGraph {I₀ : Type} {T₀ : SimpleGraph I₀} (hT₀ : T₀.IsTree)
    {ι : Type} {J : ι → Type} {T : ∀ i, SimpleGraph (J i)} (hT : ∀ i, (T i).IsTree)
    (a : ι → I₀) (b : ∀ i, J i) (l : List ι) : (attachGraph T₀ T a b l).IsTree := by
  induction l with | nil => exact hT₀ | cons i l ih => exact isTree_attachTree ih (hT i) _ (b i)

private lemma attachBag_attachBase {I₀ V : Type} (X₀ : I₀ → Set V) {ι : Type} {J : ι → Type}
    (Y : ∀ i, J i → Set V) (l : List ι) (t₀ : I₀) :
    attachBag X₀ Y l (attachBase l t₀) = X₀ t₀ := by
  induction l with | nil => rfl | cons _ _ ih => exact ih

private lemma exists_attachBag_eq_of_mem {I₀ V : Type} (X₀ : I₀ → Set V) {ι : Type}
    {J : ι → Type} (Y : ∀ i, J i → Set V) {l : List ι} {i : ι} (hi : i ∈ l) (t : J i) :
    ∃ u : AttachVert I₀ J l, attachBag X₀ Y l u = Y i t := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact ⟨.inr t, rfl⟩
    · obtain ⟨u, hu⟩ := ih hi'; exact ⟨.inl u, hu⟩

private lemma attachBag_eq_cases {I₀ V : Type} (X₀ : I₀ → Set V) {ι : Type} {J : ι → Type}
    (Y : ∀ i, J i → Set V) (l : List ι) (u : AttachVert I₀ J l) :
    (∃ t₀, attachBag X₀ Y l u = X₀ t₀) ∨
      (∃ i ∈ l, ∃ t : J i, attachBag X₀ Y l u = Y i t) := by
  induction l with
  | nil => exact Or.inl ⟨u, rfl⟩
  | cons i l ih =>
    rcases u with u | v
    · exact (ih u).imp id fun ⟨j, hj, t, ht⟩ ↦ ⟨j, List.mem_cons_of_mem i hj, t, ht⟩
    · exact Or.inr ⟨i, List.mem_cons_self, v, rfl⟩

private lemma preconnected_fiber_attachGraph {I₀ V : Type} {T₀ : SimpleGraph I₀}
    {X₀ : I₀ → Set V} {ι : Type} {J : ι → Type} {T : ∀ i, SimpleGraph (J i)}
    {a : ι → I₀} {b : ∀ i, J i} {Y : ∀ i, J i → Set V}
    (hF₀ : ∀ v : V, (T₀.induce {t₀ | v ∈ X₀ t₀}).Preconnected)
    (hF : ∀ i, ∀ v : V, ((T i).induce {t | v ∈ Y i t}).Preconnected)
    (hbridge : ∀ i, ∀ v : V, (∃ t, v ∈ Y i t) →
      ((∃ t₀, v ∈ X₀ t₀) ∨ ∃ j, j ≠ i ∧ ∃ t', v ∈ Y j t') → v ∈ X₀ (a i) ∧ v ∈ Y i (b i))
    {l : List ι} (hl : l.Nodup) (v : V) :
    ((attachGraph T₀ T a b l).induce {u | v ∈ attachBag X₀ Y l u}).Preconnected := by
  induction l with
  | nil => exact hF₀ v
  | cons i l' ih =>
    obtain ⟨hnot, hl'⟩ := List.nodup_cons.mp hl
    change ((attachTree (attachGraph T₀ T a b l') (T i) (attachBase l' (a i)) (b i)).induce
      {u | v ∈ Sum.elim (attachBag X₀ Y l') (Y i) u}).Preconnected
    rw [preconnected_induce_attachTree_iff]; refine ⟨ih hl', hF i v, ?_⟩
    rintro ⟨u, hu⟩ ⟨t, ht⟩
    have hv_other : (∃ t₀, v ∈ X₀ t₀) ∨ ∃ j, j ≠ i ∧ ∃ t', v ∈ Y j t' := by
      rcases attachBag_eq_cases X₀ Y l' u with ⟨t₀, ht₀⟩ | ⟨j, hj, t', ht'⟩
      exacts [Or.inl ⟨t₀, ht₀ ▸ hu⟩, Or.inr ⟨j, fun hji ↦ hnot (hji ▸ hj), t', ht' ▸ hu⟩]
    obtain ⟨ha, hb⟩ := hbridge i v ⟨t, ht⟩ hv_other
    exact ⟨by simp [attachBag_attachBase, ha], hb⟩

private lemma preconnected_induce_empty {I : Type*} {T : SimpleGraph I} {s : Set I}
    (hs : ∀ t, t ∉ s) : (T.induce s).Preconnected := fun ⟨t, ht⟩ _ ↦ absurd ht (hs t)

private lemma isStarForest_induce_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f) (hadj : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y))
    {s : Set V} (hs : (G.induce s).IsStarForest) : (H.induce (f '' s)).IsStarForest := by
  classical
  exact (SimpleGraph.Iso.isStarForest_iff
    ({ toFun := fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩⟩
       invFun := fun ⟨z, hz⟩ ↦ ⟨Classical.choose hz, (Classical.choose_spec hz).1⟩
       left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
         (hf (Classical.choose_spec (⟨x, hx, rfl⟩ : ∃ w ∈ s, f w = f x)).2)
       right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Classical.choose_spec hz).2
       map_rel_iff' := fun {a b} ↦ (hadj a.1 b.1).symm } :
      G.induce s ≃g H.induce (f '' s))).mp hs

private lemma exists_treeDecomp_burlingGraphAux_succ {k m : ℕ} (hm : 0 < m)
    {T : SimpleGraph (Fin m)} {X : Fin m → Set (BurlingVertexAux k)}
    (hTD : (burlingGraphAux k).IsTreeDecomposition T X)
    (hstar : ∀ t : Fin m, ((burlingGraphAux k).induce (X t)).IsStarForest)
    (hcov : ∀ i : BurlingStableIdxAux k, ∃ t : Fin m,
      (burlingStableSetAux k i : Set (BurlingVertexAux k)) ⊆ X t) :
    ∃ (m' : ℕ) (_ : 0 < m') (T' : SimpleGraph (Fin m'))
      (X' : Fin m' → Set (BurlingVertexAux (k + 1))),
      (burlingGraphAux (k + 1)).IsTreeDecomposition T' X' ∧
      (∀ t : Fin m', ((burlingGraphAux (k + 1)).induce (X' t)).IsStarForest) ∧
      (∀ i : BurlingStableIdxAux (k + 1), ∃ t : Fin m',
        (burlingStableSetAux (k + 1) i : Set (BurlingVertexAux (k + 1))) ⊆ X' t) := by
  classical
  let r₀ : Fin m := ⟨0, hm⟩
  let l : List (BurlingStableIdxAux k) := (Finset.univ : Finset (BurlingStableIdxAux k)).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  have hl_mem : ∀ S, S ∈ l := fun S ↦ Finset.mem_toList.mpr (Finset.mem_univ S)
  let Sset : BurlingStableIdxAux k → Set (BurlingVertexAux k) := fun i ↦
    (burlingStableSetAux k i : Set _)
  let tPick : BurlingStableIdxAux k → Fin m := fun i ↦ Classical.choose (hcov i)
  have htPick : ∀ i, Sset i ⊆ X (tPick i) := fun i ↦ Classical.choose_spec (hcov i)
  let J_S : Type := AttachVert (Fin m) (fun _ : BurlingStableIdxAux k ↦ Unit) l
  let T_S : SimpleGraph J_S :=
    attachGraph T (fun _ : BurlingStableIdxAux k ↦ (⊥ : SimpleGraph Unit)) tPick (fun _ ↦ ()) l
  have hT_S : T_S.IsTree :=
    isTree_attachGraph hTD.isTree (fun _ ↦ IsTree.of_subsingleton) tPick (fun _ ↦ ()) l
  let X_S_base : BurlingStableIdxAux k → Fin m → Set (BurlingVertexAux (k + 1)) := fun S t ↦
    vInl '' Sset S ∪ vCopy S '' X t
  let Y_S_leaf : BurlingStableIdxAux k → BurlingStableIdxAux k → Unit →
      Set (BurlingVertexAux (k + 1)) := fun S Q _ ↦
    vInl '' Sset S ∪ (vCopy S '' Sset Q ∪ {vApex S Q})
  let Y_S : BurlingStableIdxAux k → J_S → Set (BurlingVertexAux (k + 1)) := fun S ↦
    attachBag (X_S_base S) (Y_S_leaf S) l
  have hXb_inl : ∀ {S t x}, vInl x ∈ X_S_base S t ↔ x ∈ Sset S := fun {S t x} ↦ by
    simp [X_S_base, vInl_eq_iff, vInl_ne_vCopy.symm]
  have hXb_copy : ∀ {S t S' y}, vCopy S' y ∈ X_S_base S t ↔ S' = S ∧ y ∈ X t :=
    fun {S t S' y} ↦ by simp [X_S_base, vInl_ne_vCopy, vCopy_eq_iff]; tauto
  have hXb_apex : ∀ {S t S' Q}, vApex S' Q ∉ X_S_base S t := by
    simp [X_S_base, vInl_ne_vApex, vCopy_ne_vApex]
  have hYl_inl : ∀ {S Q x}, vInl x ∈ Y_S_leaf S Q () ↔ x ∈ Sset S := fun {S Q x} ↦ by
    simp [Y_S_leaf, vInl_eq_iff, vInl_ne_vCopy.symm, vInl_ne_vApex]
  have hYl_copy : ∀ {S Q S' y}, vCopy S' y ∈ Y_S_leaf S Q () ↔ S' = S ∧ y ∈ Sset Q :=
    fun {S Q S' y} ↦ by simp [Y_S_leaf, vInl_ne_vCopy, vCopy_eq_iff, vCopy_ne_vApex]; tauto
  have hYl_apex : ∀ {S Q S' Q'}, vApex S' Q' ∈ Y_S_leaf S Q () ↔ S' = S ∧ Q' = Q :=
    fun {S Q S' Q'} ↦ by simp [Y_S_leaf, vInl_ne_vApex, vCopy_ne_vApex, vApex_eq_iff]
  have h_inl_ind : ∀ S, (burlingGraphAux (k + 1)).IsIndepSet (vInl '' Sset S) := by
    rintro S _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact burlingStableSetAux_isIndepSet k S hx hy (fun h ↦ hne (congrArg vInl h))
      ((adj_vInl_vInl x y).mp hadj)
  have hstar_X_S_base : ∀ S t, ((burlingGraphAux (k + 1)).induce (X_S_base S t)).IsStarForest :=
    fun S t ↦ isStarForest_induce_union_isolated (h_inl_ind S)
      (by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hadj; exact hadj.elim)
      (isStarForest_induce_image (vCopy S) (fun _ _ h ↦ (vCopy_eq_iff.mp h).2)
        (fun a b ↦ ((adj_vCopy_vCopy S S a b).trans (and_iff_right rfl)).symm) (hstar t))
  have hstar_Y_S_leaf : ∀ S Q,
      ((burlingGraphAux (k + 1)).induce (Y_S_leaf S Q ())).IsStarForest := fun S Q ↦ by
    refine isStarForest_induce_union_isolated (h_inl_ind S)
      (by rintro _ ⟨x, _, rfl⟩ _ (⟨y, _, rfl⟩ | rfl) hadj <;> exact hadj.elim) ?_
    have hstar_eq : (burlingGraphAux (k + 1)).induce (vCopy S '' Sset Q ∪ {vApex S Q}) =
        SimpleGraph.starGraph ⟨vApex S Q, Or.inr rfl⟩ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj, ne_eq, Subtype.mk.injEq]
      rcases hu with ⟨x, hx, rfl⟩ | rfl <;> rcases hv with ⟨y, hy, rfl⟩ | rfl
      · exact ⟨fun hadj ↦ (burlingStableSetAux_isIndepSet k Q hx hy hadj.2.ne hadj.2).elim,
          by rintro ⟨_, h | h⟩ <;> exact absurd (congrArg Subtype.val h) vCopy_ne_vApex⟩
      · simp [adj_vCopy_vApex, vCopy_ne_vApex, Finset.mem_coe.mp hx]
      · simp [adj_vApex_vCopy, vCopy_ne_vApex.symm, Finset.mem_coe.mp hy]
      · simp
    rw [hstar_eq]
    exact SimpleGraph.isStarForest_starGraph _
  have hYS_cases : ∀ S t,
      (∃ t₀, Y_S S t = X_S_base S t₀) ∨ (∃ Q, Y_S S t = Y_S_leaf S Q ()) := fun S t ↦
    (attachBag_eq_cases (X_S_base S) (Y_S_leaf S) l t).imp id fun ⟨Q, _, ⟨⟩, h⟩ ↦ ⟨Q, h⟩
  have hYS_inl : ∀ {S t x}, vInl x ∈ Y_S S t → x ∈ Sset S := fun {S t x} hx ↦
    (hYS_cases S t).elim (fun ⟨_, ht⟩ ↦ hXb_inl.mp (ht ▸ hx)) fun ⟨_, hQ⟩ ↦ hYl_inl.mp (hQ ▸ hx)
  have hYS_copy : ∀ {S t S' y}, vCopy S' y ∈ Y_S S t → S' = S := fun {S t S' y} hy ↦
    (hYS_cases S t).elim (fun ⟨_, ht⟩ ↦ (hXb_copy.mp (ht ▸ hy)).1)
      fun ⟨_, hQ⟩ ↦ (hYl_copy.mp (hQ ▸ hy)).1
  have hYS_apex : ∀ {S t S' Q}, vApex S' Q ∈ Y_S S t → S' = S := fun {S t S' Q} hq ↦
    (hYS_cases S t).elim (fun ⟨_, ht⟩ ↦ absurd (ht ▸ hq) hXb_apex)
      fun ⟨_, hQ⟩ ↦ (hYl_apex.mp (hQ ▸ hq)).1
  have hF_S : ∀ S (v : BurlingVertexAux (k + 1)),
      (T_S.induce {u | v ∈ Y_S S u}).Preconnected := fun S v ↦ by
    refine preconnected_fiber_attachGraph ?_ (fun Q w ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ↦ Reachable.rfl)
      ?_ hl_nodup v
    · intro w; rcases vertexSucc_decomp w with ⟨x, rfl⟩ | ⟨S', y, rfl⟩ | ⟨S', Q', rfl⟩
      · by_cases hx : x ∈ Sset S
        · rw [show {t : Fin m | vInl x ∈ X_S_base S t} = Set.univ from
            Set.eq_univ_of_forall fun t ↦ hXb_inl.mpr hx]
          exact fun a b ↦ (hTD.isTree.connected a.1 b.1).map
            ({ toFun := fun z ↦ ⟨z, trivial⟩, map_rel' := id } : T →g T.induce Set.univ)
        · exact preconnected_induce_empty fun t h ↦ hx (hXb_inl.mp h)
      · rcases eq_or_ne S' S with rfl | hne
        · rw [show {t : Fin m | vCopy S' y ∈ X_S_base S' t} = {t : Fin m | y ∈ X t} from
            Set.ext fun t ↦ by simp [hXb_copy]]
          exact hTD.preconnected_fiber y
        · exact preconnected_induce_empty fun t h ↦ hne (hXb_copy.mp h).1
      · exact preconnected_induce_empty fun t h ↦ hXb_apex h
    · intro Q w ⟨_, hwQ⟩ hwOther
      rcases vertexSucc_decomp w with ⟨x, rfl⟩ | ⟨S', y, rfl⟩ | ⟨S', Q', rfl⟩
      · have hx := hYl_inl.mp hwQ; exact ⟨hXb_inl.mpr hx, hYl_inl.mpr hx⟩
      · obtain ⟨rfl, hyQ⟩ := hYl_copy.mp hwQ
        exact ⟨hXb_copy.mpr ⟨rfl, htPick Q hyQ⟩, hYl_copy.mpr ⟨rfl, hyQ⟩⟩
      · exfalso; obtain ⟨rfl, rfl⟩ := hYl_apex.mp hwQ
        exact hwOther.elim (fun ⟨_, ht₀⟩ ↦ hXb_apex ht₀)
          fun ⟨_, hne, _, hQ''⟩ ↦ hne (hYl_apex.mp hQ'').2.symm
  let I_next := AttachVert (Fin m) (fun _ : BurlingStableIdxAux k ↦ J_S) l
  let X_base : Fin m → Set (BurlingVertexAux (k + 1)) := fun t ↦ vInl '' X t
  let b_S : J_S := attachBase l r₀
  let T_next : SimpleGraph I_next := attachGraph T (fun _ ↦ T_S) tPick (fun _ ↦ b_S) l
  let X_next : I_next → Set (BurlingVertexAux (k + 1)) := attachBag X_base Y_S l
  have hX_base : ∀ t, X_next (attachBase l t) = X_base t := attachBag_attachBase X_base Y_S l
  have hYS_base : ∀ S t, Y_S S (attachBase l t) = X_S_base S t :=
    fun S ↦ attachBag_attachBase (X_S_base S) (Y_S_leaf S) l
  have hX_Y : ∀ S t, ∃ u, X_next u = Y_S S t :=
    fun S t ↦ exists_attachBag_eq_of_mem X_base Y_S (hl_mem S) t
  have hb_S_mem : ∀ S, vInl '' Sset S ⊆ Y_S S b_S := fun S ↦
    (hYS_base S r₀).symm ▸ Set.subset_union_left
  have hstar_next : ∀ u : I_next, ((burlingGraphAux (k + 1)).induce (X_next u)).IsStarForest :=
    fun u ↦ by
      dsimp only [X_next]
      rcases attachBag_eq_cases X_base Y_S l u with ⟨t₀, ht₀⟩ | ⟨S, _, t, ht⟩
      · rw [ht₀]; exact isStarForest_induce_image vInl (fun _ _ h ↦ vInl_eq_iff.mp h)
          (fun a b ↦ (adj_vInl_vInl a b).symm) (hstar t₀)
      · exact (hYS_cases S t).elim (fun ⟨t₀, ht₀⟩ ↦ (ht₀ ▸ ht) ▸ hstar_X_S_base S t₀)
          fun ⟨Q, hQ⟩ ↦ (hQ ▸ ht) ▸ hstar_Y_S_leaf S Q
  have hcov_S_next : ∀ S Q : BurlingStableIdxAux k, ∃ u : I_next, Y_S_leaf S Q () ⊆ X_next u :=
    fun S Q ↦ by
      obtain ⟨t, ht⟩ := exists_attachBag_eq_of_mem (X_S_base S) (Y_S_leaf S) (hl_mem Q) ()
      obtain ⟨u, hu⟩ := hX_Y S t
      exact ⟨u, by rw [hu]; dsimp only [Y_S]; rw [ht]⟩
  have hTD_next : (burlingGraphAux (k + 1)).IsTreeDecomposition T_next X_next := by
    refine ⟨isTree_attachGraph hTD.isTree (fun _ ↦ hT_S) tPick (fun _ ↦ b_S) l, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases vertexSucc_decomp v with ⟨x, rfl⟩ | ⟨S, y, rfl⟩ | ⟨S, Q, rfl⟩
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex x
        exact ⟨attachBase l t, (hX_base t).symm ▸ ⟨x, ht, rfl⟩⟩
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex y
        obtain ⟨u, hu⟩ := hX_Y S (attachBase l t)
        exact ⟨u, (hYS_base S t ▸ hu).symm ▸ Or.inr ⟨y, ht, rfl⟩⟩
      · obtain ⟨u, hu⟩ := hcov_S_next S Q; exact ⟨u, hu (Or.inr (Or.inr rfl))⟩
    · intro v₁ v₂ hadj
      rcases vertexSucc_decomp v₁ with ⟨x, rfl⟩ | ⟨S₁, x, rfl⟩ | ⟨S₁, Q₁, rfl⟩ <;>
        rcases vertexSucc_decomp v₂ with ⟨y, rfl⟩ | ⟨S₂, y, rfl⟩ | ⟨S₂, Q₂, rfl⟩ <;>
        try exact hadj.elim
      · obtain ⟨t, hx, hy⟩ := hTD.exists_bag_of_adj ((adj_vInl_vInl x y).mp hadj)
        exact ⟨attachBase l t, (hX_base t).symm ▸ ⟨x, hx, rfl⟩,
          (hX_base t).symm ▸ ⟨y, hy, rfl⟩⟩
      · obtain ⟨rfl, hadj'⟩ := (adj_vCopy_vCopy S₁ S₂ x y).mp hadj
        obtain ⟨t, hx, hy⟩ := hTD.exists_bag_of_adj hadj'
        obtain ⟨u, hu⟩ := hX_Y S₁ (attachBase l t)
        exact ⟨u, (hYS_base S₁ t ▸ hu).symm ▸ Or.inr ⟨x, hx, rfl⟩,
          (hYS_base S₁ t ▸ hu).symm ▸ Or.inr ⟨y, hy, rfl⟩⟩
      · obtain ⟨rfl, hx⟩ := (adj_vCopy_vApex S₁ S₂ Q₂ x).mp hadj
        obtain ⟨u, hu⟩ := hcov_S_next S₁ Q₂
        exact ⟨u, hu (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hu (Or.inr (Or.inr rfl))⟩
      · obtain ⟨rfl, hy⟩ := (adj_vApex_vCopy S₁ S₂ Q₁ y).mp hadj
        obtain ⟨u, hu⟩ := hcov_S_next S₁ Q₁
        exact ⟨u, hu (Or.inr (Or.inr rfl)), hu (Or.inr (Or.inl ⟨y, hy, rfl⟩))⟩
    · intro v; refine preconnected_fiber_attachGraph ?_ hF_S ?_ hl_nodup v
      · intro w; rcases vertexSucc_decomp w with ⟨x, rfl⟩ | ⟨S, y, rfl⟩ | ⟨S, Q, rfl⟩
        · rw [show {t : Fin m | vInl x ∈ X_base t} = {t : Fin m | x ∈ X t} from
            Set.ext fun t ↦ by simp [X_base, vInl_eq_iff]]
          exact hTD.preconnected_fiber x
        · exact preconnected_induce_empty fun t ⟨_, _, he⟩ ↦ vInl_ne_vCopy he
        · exact preconnected_induce_empty fun t ⟨_, _, he⟩ ↦ vInl_ne_vApex he
      · intro S w ⟨t, hwt⟩ hwOther
        rcases vertexSucc_decomp w with ⟨x, rfl⟩ | ⟨S', y, rfl⟩ | ⟨S', Q, rfl⟩
        · have hx := hYS_inl hwt; exact ⟨⟨x, htPick S hx, rfl⟩, hb_S_mem S ⟨x, hx, rfl⟩⟩
        · exfalso; obtain rfl := hYS_copy hwt
          rcases hwOther with ⟨_, ⟨_, _, he⟩⟩ | ⟨_, hne, _, ht'⟩
          exacts [vInl_ne_vCopy he, hne (hYS_copy ht').symm]
        · exfalso; obtain rfl := hYS_apex hwt
          rcases hwOther with ⟨_, ⟨_, _, he⟩⟩ | ⟨_, hne, _, ht'⟩
          exacts [vInl_ne_vApex he, hne (hYS_apex ht').symm]
  let σ : Fin (Fintype.card I_next) ≃ I_next := (Fintype.equivFin I_next).symm
  refine ⟨Fintype.card I_next, Fintype.card_pos_iff.mpr ⟨attachBase l r₀⟩,
    T_next.comap σ, X_next ∘ σ, hTD_next.comap_treeIso { toEquiv := σ, map_rel_iff' := Iff.rfl },
    fun t ↦ hstar_next (σ t), fun i ↦ ?_⟩
  obtain ⟨b, S, Q, rfl⟩ := idxSucc_decomp i; obtain ⟨u, hu⟩ := hcov_S_next S Q
  refine ⟨σ.symm u, fun v hv ↦ ?_⟩; rw [Function.comp_apply, σ.apply_symm_apply]
  cases b
  · rcases (mem_burlingStableSetAux_false k S Q v).mp (Finset.mem_coe.mp hv) with
      ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [hu (Or.inl ⟨x, hx, rfl⟩), hu (Or.inr (Or.inl ⟨y, hy, rfl⟩))]
  · rcases (mem_burlingStableSetAux_true k S Q v).mp (Finset.mem_coe.mp hv) with
      rfl | ⟨x, hx, rfl⟩
    exacts [hu (Or.inr (Or.inr rfl)), hu (Or.inl ⟨x, hx, rfl⟩)]

private lemma exists_treeDecomp_burlingGraphAux :
    ∀ k : ℕ, ∃ (m : ℕ) (_ : 0 < m) (T : SimpleGraph (Fin m))
      (X : Fin m → Set (BurlingVertexAux k)),
      (burlingGraphAux k).IsTreeDecomposition T X ∧
      (∀ t : Fin m, ((burlingGraphAux k).induce (X t)).IsStarForest) ∧
      (∀ i : BurlingStableIdxAux k, ∃ t : Fin m,
        (burlingStableSetAux k i : Set (BurlingVertexAux k)) ⊆ X t)
  | 0 => by
    refine ⟨1, Nat.zero_lt_one, ⊥, fun _ ↦ Set.univ,
      (burlingGraphAux 0).isTreeDecomposition_trivial, fun _ ↦ ?_,
      fun _ ↦ ⟨0, Set.subset_univ _⟩⟩
    have hbot : (burlingGraphAux 0).induce (Set.univ : Set (BurlingVertexAux 0)) = ⊥ := by
      ext ⟨u, _⟩ ⟨v, _⟩; exact Iff.rfl
    rw [hbot]
    exact SimpleGraph.isStarForest_bot
  | k + 1 => by
    obtain ⟨_, hm, _, _, hTD, hstar, hcov⟩ := exists_treeDecomp_burlingGraphAux k
    exact exists_treeDecomp_burlingGraphAux_succ hm hTD hstar hcov

/-- Every Burling graph `burlingGraph n` (`n ≥ 1`) admits a tree decomposition in which every bag
induces a star forest and every member of `burlingStableSets n` is contained in some bag. -/
theorem exists_isTreeDecomposition_starForest_burlingGraph (n : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Set (BurlingVertex n)),
      (burlingGraph n).IsTreeDecomposition T X ∧
      (∀ t : Fin m, ((burlingGraph n).induce (X t)).IsStarForest) ∧
      (∀ S ∈ burlingStableSets n, ∃ t : Fin m, (S : Set (BurlingVertex n)) ⊆ X t) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, _, T, X, hTD, hstar, hcov⟩ := exists_treeDecomp_burlingGraphAux k
  exact ⟨m, T, X, hTD, hstar, fun S hS ↦
    let ⟨i, hi⟩ := mem_burlingStableSets_iff.mp hS; hi ▸ hcov i⟩

/-- Every Burling graph `burlingGraph n` (`n ≥ 1`) has tree-chromatic number at most `2`. -/
theorem treeChromaticNum_burlingGraph_le_two (n : ℕ) (hn : 1 ≤ n) :
    (burlingGraph n).treeChromaticNum ≤ 2 := by
  obtain ⟨m, T, X, hTD, hstar, _⟩ := exists_isTreeDecomposition_starForest_burlingGraph n hn
  rw [SimpleGraph.treeChromaticNum_le_iff, SimpleGraph.hasTreeChromaticNumLe_iff]
  exact ⟨m, T, X, hTD, fun t ↦ isStarForest_colorable_two (hstar t)⟩

/-- Every Burling graph `burlingGraph n` (`n ≥ 2`) has tree-chromatic number equal to `2`. -/
theorem treeChromaticNum_burlingGraph (n : ℕ) (hn : 2 ≤ n) :
    (burlingGraph n).treeChromaticNum = 2 := by
  refine le_antisymm (treeChromaticNum_burlingGraph_le_two n (by omega)) ?_
  obtain ⟨u, v, hadj⟩ := exists_adj_burlingGraph n hn
  exact SimpleGraph.two_le_treeChromaticNum_of_adj hadj

end BurlingTreeChromatic

/-! ### 4. Walczak's Weight Lemma (`lemma:Burling-frac`) -/

section WalczakWeight

private def burlingM (k : ℕ) : ℕ := 2 ^ (2 ^ k - 1)
private lemma burlingM_zero : burlingM 0 = 1 := by simp [burlingM]
private lemma burlingM_pos (k : ℕ) : 0 < burlingM k := Nat.two_pow_pos _
private lemma burlingM_succ (k : ℕ) : burlingM (k + 1) = 2 * (burlingM k * burlingM k) := by
  rw [burlingM, two_pow_succ_sub_one, burlingM, ← pow_add, ← two_mul, ← pow_succ']

private lemma card_burlingStableIdxAux_eq_M (k : ℕ) :
    Fintype.card (BurlingStableIdxAux k) = burlingM k := card_burlingStableIdxAux k

private lemma sum_burlingVertexAux_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : BurlingVertexAux (k + 1) → M) :
    (∑ v : BurlingVertexAux (k + 1), f v) =
      (∑ x : BurlingVertexAux k, f (vInl x)) +
        (∑ S : BurlingStableIdxAux k, ∑ y : BurlingVertexAux k, f (vCopy S y)) +
        (∑ S : BurlingStableIdxAux k, ∑ Q : BurlingStableIdxAux k, f (vApex S Q)) := by
  let e : BurlingVertexAux (k + 1) ≃ BurlingVertexAux k ⊕
      (BurlingStableIdxAux k × BurlingVertexAux k) ⊕
      (BurlingStableIdxAux k × BurlingStableIdxAux k) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun v ↦ f (e.symm v)) (fun _ ↦ rfl), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, add_assoc]; rfl

private lemma sum_burlingStableIdxAux_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : BurlingStableIdxAux (k + 1) → M) :
    (∑ i : BurlingStableIdxAux (k + 1), f i) =
      ∑ S : BurlingStableIdxAux k, ((∑ Q : BurlingStableIdxAux k, f (idxMk false S Q)) +
        (∑ Q : BurlingStableIdxAux k, f (idxMk true S Q))) := by
  let e : BurlingStableIdxAux (k + 1) ≃
      Bool × BurlingStableIdxAux k × BurlingStableIdxAux k := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun i ↦ f (e.symm i)) (fun _ ↦ rfl), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]; rw [add_comm, ← Finset.sum_add_distrib]; rfl

private def burlingWeightAux : (k : ℕ) → BurlingVertexAux k → ℕ
  | 0, _ => 1
  | k + 1, .inl x => burlingM k * burlingWeightAux k x
  | k + 1, .inr (.inl (_, y)) => burlingWeightAux k y
  | _ + 1, .inr (.inr (_, _)) => 1

private lemma wInl (k : ℕ) (x : BurlingVertexAux k) :
    burlingWeightAux (k + 1) (vInl x) = burlingM k * burlingWeightAux k x := rfl
private lemma wCopy (k : ℕ) (S : BurlingStableIdxAux k) (y : BurlingVertexAux k) :
    burlingWeightAux (k + 1) (vCopy S y) = burlingWeightAux k y := rfl
private lemma wApex (k : ℕ) (S Q : BurlingStableIdxAux k) :
    burlingWeightAux (k + 1) (vApex S Q) = 1 := rfl

private lemma one_le_burlingWeightAux :
    ∀ (k : ℕ) (v : BurlingVertexAux k), 1 ≤ burlingWeightAux k v
  | 0, _ => le_rfl
  | k + 1, .inl x => Nat.mul_pos (burlingM_pos k) (one_le_burlingWeightAux k x)
  | k + 1, .inr (.inl (_, y)) => one_le_burlingWeightAux k y
  | _ + 1, .inr (.inr (_, _)) => le_rfl

private lemma two_mul_sum_burlingWeightAux :
    ∀ k : ℕ, 2 * ∑ v : BurlingVertexAux k, burlingWeightAux k v = (k + 2) * burlingM k
  | 0 => by change 2 * ∑ _ : Unit, 1 = (0 + 2) * burlingM 0; simp [burlingM_zero]
  | k + 1 => by
    have ih := two_mul_sum_burlingWeightAux k
    rw [sum_burlingVertexAux_succ]
    simp only [wInl, wCopy, wApex, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_burlingStableIdxAux_eq_M, smul_eq_mul, burlingM_succ]
    rw [mul_add, mul_add, mul_left_comm 2 (burlingM k), ih]; ring

private lemma walczak_invariant_aux :
    ∀ (k : ℕ) (I : Finset (BurlingVertexAux k)),
      (burlingGraphAux k).IsIndepSet (I : Set (BurlingVertexAux k)) →
      (∑ v ∈ I, burlingWeightAux k v) +
        (Finset.univ.filter (fun i : BurlingStableIdxAux k ↦
          Disjoint I (burlingStableSetAux k i))).card ≤ burlingM k
  | 0, I, _ => by
    change (∑ _ ∈ I, 1) + (Finset.univ.filter fun _ : Unit ↦ Disjoint I Finset.univ).card ≤ 1
    rcases Finset.eq_empty_or_nonempty I with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hI : I = Finset.univ := Finset.eq_univ_of_forall fun y ↦
        (inferInstanceAs (Subsingleton Unit) : Subsingleton (BurlingVertexAux 0)).elim y x₀ ▸ hx₀
      subst hI; simp [show Fintype.card (BurlingVertexAux 0) = 1 from rfl,
        Finset.ne_empty_of_mem hx₀]
  | k + 1, I, hI => by
    have ih := walczak_invariant_aux k
    let I₀ := Finset.univ.filter (fun x : BurlingVertexAux k ↦ vInl x ∈ I)
    let IS : BurlingStableIdxAux k → Finset (BurlingVertexAux k) := fun S ↦
      Finset.univ.filter (fun y ↦ vCopy S y ∈ I)
    let QHit : BurlingStableIdxAux k → Finset (BurlingStableIdxAux k) := fun S ↦
      Finset.univ.filter (fun Q ↦ vApex S Q ∈ I)
    let DS : BurlingStableIdxAux k → Finset (BurlingStableIdxAux k) := fun S ↦
      Finset.univ.filter (fun Q ↦ Disjoint (IS S) (burlingStableSetAux k Q))
    have hI₀_ind : (burlingGraphAux k).IsIndepSet (I₀ : Set (BurlingVertexAux k)) :=
      fun _ hx _ hy hne hadj ↦ hI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (fun h ↦ hne (vInl_eq_iff.mp h)) ((adj_vInl_vInl _ _).mp hadj)
    have hIS_ind : ∀ S, (burlingGraphAux k).IsIndepSet (IS S : Set (BurlingVertexAux k)) :=
      fun S _ hx _ hy hne hadj ↦ hI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (fun h ↦ hne (vCopy_eq_iff.mp h).2) ((adj_vCopy_vCopy S S _ _).mpr ⟨rfl, hadj⟩)
    have hQHit_sub_DS : ∀ S, QHit S ⊆ DS S := fun S Q hQ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun y hy hyQ ↦
        hI (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hQ).2 vCopy_ne_vApex
          ((adj_vCopy_vApex S S Q y).mpr ⟨rfl, hyQ⟩)⟩
    have hsum_split : (∑ v ∈ I, burlingWeightAux (k + 1) v) =
        burlingM k * (∑ x ∈ I₀, burlingWeightAux k x) +
          ∑ S : BurlingStableIdxAux k, ((∑ y ∈ IS S, burlingWeightAux k y) + (QHit S).card) := by
      rw [← show Finset.univ.filter (· ∈ I) = I from by ext; simp, Finset.sum_filter,
        sum_burlingVertexAux_succ]
      simp only [wInl, wCopy, wApex]
      rw [show (∑ x, if vInl x ∈ I then burlingM k * burlingWeightAux k x else 0) =
          burlingM k * ∑ x ∈ I₀, burlingWeightAux k x by
            rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.univ) (p := fun x ↦ vInl x ∈ I)],
        Finset.sum_congr rfl (fun S _ ↦ (Finset.sum_filter _ _).symm :
          ∀ S ∈ Finset.univ, (∑ y, if vCopy S y ∈ I then burlingWeightAux k y else 0) =
            ∑ y ∈ IS S, burlingWeightAux k y),
        Finset.sum_congr rfl (fun S _ ↦ (Finset.card_filter _ _).symm :
          ∀ S ∈ Finset.univ, (∑ Q, if vApex S Q ∈ I then 1 else 0) = (QHit S).card),
        Finset.sum_add_distrib, add_assoc]
    have hdisj_false_iff : ∀ S Q : BurlingStableIdxAux k,
        Disjoint I (burlingStableSetAux (k + 1) (idxMk false S Q)) ↔
          Disjoint I₀ (burlingStableSetAux k S) ∧ Disjoint (IS S) (burlingStableSetAux k Q) := by
      intro S Q
      simp only [Finset.disjoint_right, mem_burlingStableSetAux_false, Finset.mem_filter,
        Finset.mem_univ, true_and, I₀, IS]
      exact ⟨fun h ↦ ⟨fun x hx ↦ h (Or.inl ⟨x, hx, rfl⟩), fun y hy ↦ h (Or.inr ⟨y, hy, rfl⟩)⟩,
        by rintro ⟨h1, h2⟩ u (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩); exacts [h1 hx, h2 hy]⟩
    have hdisj_true_iff : ∀ S Q : BurlingStableIdxAux k,
        Disjoint I (burlingStableSetAux (k + 1) (idxMk true S Q)) ↔
          Disjoint I₀ (burlingStableSetAux k S) ∧ Q ∉ QHit S := by
      intro S Q
      simp only [Finset.disjoint_right, mem_burlingStableSetAux_true, Finset.mem_filter,
        Finset.mem_univ, true_and, I₀, QHit]
      exact ⟨fun h ↦ ⟨fun x hx ↦ h (Or.inr ⟨x, hx, rfl⟩), h (Or.inl rfl)⟩,
        by rintro ⟨h1, h2⟩ u (rfl | ⟨x, hx, rfl⟩); exacts [h2, h1 hx]⟩
    have hdisj_card : (Finset.univ.filter (fun i : BurlingStableIdxAux (k + 1) ↦
          Disjoint I (burlingStableSetAux (k + 1) i))).card =
        ∑ S : BurlingStableIdxAux k, if Disjoint I₀ (burlingStableSetAux k S) then
          (DS S).card + (burlingM k - (QHit S).card) else 0 := by
      rw [Finset.card_filter, sum_burlingStableIdxAux_succ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : Disjoint I₀ (burlingStableSetAux k S)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h),
          show (∑ Q, if Disjoint I (burlingStableSetAux (k + 1) (idxMk false S Q)) then 1
              else 0) = (DS S).card from by
            simp only [hdisj_false_iff, hS, true_and, DS]; rw [Finset.card_filter]]
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ QHit S)
        rw [show Finset.univ.filter (· ∈ QHit S) = QHit S from by ext; simp,
          Finset.card_univ, card_burlingStableIdxAux_eq_M] at hpart
        rw [show (∑ Q, if Disjoint I (burlingStableSetAux (k + 1) (idxMk true S Q)) then 1
            else 0) = (Finset.univ.filter (· ∉ QHit S)).card from by
          simp only [hdisj_true_iff, hS, true_and]; rw [Finset.card_filter]]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
        simp [hdisj_false_iff, hdisj_true_iff, hS]
    have hsum_contrib : (∑ S : BurlingStableIdxAux k,
        (((∑ y ∈ IS S, burlingWeightAux k y) + (QHit S).card) +
          if Disjoint I₀ (burlingStableSetAux k S) then
            (DS S).card + (burlingM k - (QHit S).card) else 0)) ≤
        burlingM k * burlingM k + burlingM k *
          (Finset.univ.filter (fun S ↦ Disjoint I₀ (burlingStableSetAux k S))).card := by
      refine (Finset.sum_le_sum (g := fun S ↦
          burlingM k + if Disjoint I₀ (burlingStableSetAux k S) then burlingM k else 0)
          fun S _ ↦ ?_).trans_eq ?_
      · have hWS : (∑ y ∈ IS S, burlingWeightAux k y) + (DS S).card ≤ burlingM k :=
          ih (IS S) (hIS_ind S)
        have hqd := Finset.card_le_card (hQHit_sub_DS S)
        have hqM : (QHit S).card ≤ burlingM k :=
          (Finset.card_le_univ _).trans_eq (card_burlingStableIdxAux_eq_M k)
        split_ifs <;> omega
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_burlingStableIdxAux_eq_M, smul_eq_mul, Finset.card_filter, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_; split_ifs <;> simp
    let c₀ := (Finset.univ.filter (fun S ↦ Disjoint I₀ (burlingStableSetAux k S))).card
    have hstep := (Nat.add_le_add_left hsum_contrib
      (burlingM k * ∑ x ∈ I₀, burlingWeightAux k x)).trans_eq
      (show burlingM k * (∑ x ∈ I₀, burlingWeightAux k x) +
          (burlingM k * burlingM k + burlingM k * c₀) =
        burlingM k * ((∑ x ∈ I₀, burlingWeightAux k x) + c₀) +
          burlingM k * burlingM k by ring)
    rw [hsum_split, hdisj_card, add_assoc, ← Finset.sum_add_distrib]
    exact hstep.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih I₀ hI₀_ind)) _).trans
      (le_of_eq (by rw [burlingM_succ]; ring)))

/-- **Walczak's Lemma**: for every `k ≥ 1`, there exists a positive integer weight function
`w : BurlingVertex k → ℕ` whose total weight satisfies
`2 * ∑ v, w v = (k + 1) * 2 ^ (2 ^ (k - 1) - 1)` and such that every independent set `I` of
`burlingGraph k` has weight at most `2 ^ (2 ^ (k - 1) - 1)`. -/
theorem exists_weight_burlingGraph (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : BurlingVertex k → ℕ,
      (∀ v, 1 ≤ w v) ∧ (2 * ∑ v : BurlingVertex k, w v = (k + 1) * 2 ^ (2 ^ (k - 1) - 1)) ∧
      (∀ I : Finset (BurlingVertex k),
        (burlingGraph k).IsIndepSet (I : Set (BurlingVertex k)) →
        ∑ v ∈ I, w v ≤ 2 ^ (2 ^ (k - 1) - 1)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨burlingWeightAux k', one_le_burlingWeightAux k', two_mul_sum_burlingWeightAux k',
    fun I hI ↦ (Nat.le_add_right _ _).trans (walczak_invariant_aux k' I hI)⟩

/-- Real-valued total-weight formulation of Walczak's Lemma for Burling graphs. -/
theorem exists_weight_burlingGraph_real (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : BurlingVertex k → ℕ, (∀ v, 1 ≤ w v) ∧
      (∑ v : BurlingVertex k, (w v : ℝ) = ((k : ℝ) + 1) / 2 * (2 : ℝ) ^ (2 ^ (k - 1) - 1)) ∧
      (∀ I : Finset (BurlingVertex k),
        (burlingGraph k).IsIndepSet (I : Set (BurlingVertex k)) →
        ∑ v ∈ I, w v ≤ 2 ^ (2 ^ (k - 1) - 1)) := by
  obtain ⟨w, hpos, hsum, hind⟩ := exists_weight_burlingGraph k hk
  have : (2 : ℝ) * ∑ v : BurlingVertex k, (w v : ℝ) =
      ((k : ℝ) + 1) * (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by exact_mod_cast hsum
  exact ⟨w, hpos, by linarith, hind⟩

end WalczakWeight

end Papers.arxiv_2504_19751
