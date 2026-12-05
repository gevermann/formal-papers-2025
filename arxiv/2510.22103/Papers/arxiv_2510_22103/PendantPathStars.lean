module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22103.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Largest Independent $r$-Stars on Pendant Path Graphs

This module formalizes Remark 9 of Carrion, Fuentes, Joseph, and Nappo (`arXiv:2510.22103v1`,
Section 4 `\label{sec5}`, citing De Silva, Dionne, Dunkelberg, and Harris, 2023, Theorem 5)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Base-to-pendant star dominance (`card_indepStar_pendantGraph_inl_le_inr`)**: for any finite
   simple graph `G`, every base `r`-star `indepStar (pendantGraph G) r (Sum.inl i)` has cardinality
   at most `indepStar (pendantGraph G) r (Sum.inr i)`.
2. **Independence-polynomial recurrence for $P_m^*$**: establishes the recurrence
   `pendantPathPoly (m + 2) = (1 + X) * pendantPathPoly (m + 1) + X * (1 + X) * pendantPathPoly m`
   counting `indepFinsets (pendantPathGraph m) s` and factors
   `#(indepStar (pendantPathGraph n) (s + 1) (Sum.inr i))`.
3. **Maximality at $p_2$ and $p_{n-1}$**: proves unconditionally for `2 ≤ n` and every `r : ℕ`
   that `maxIndepStarCard (pendantPathGraph n) r` is attained at $p_2$ (`Sum.inr ⟨1, _⟩`) and
   equally at $p_{n-1}$ (`Sum.inr ⟨n - 2, _⟩`).

## Main declarations

- `Papers.arxiv_2510_22103.card_indepStar_pendantGraph_inl_le_inr`
- `Papers.arxiv_2510_22103.pendantPathGraphRevIso`,
  `Papers.arxiv_2510_22103.pendantPathGraphRevIso_apply`
- `Papers.arxiv_2510_22103.card_indepStar_pendantPathGraph_le_second`,
  `Papers.arxiv_2510_22103.card_indepStar_pendantPathGraph_second_eq_penultimate`,
  `Papers.arxiv_2510_22103.maxIndepStarCard_pendantPathGraph_eq_second`,
  `Papers.arxiv_2510_22103.maxIndepStarCard_pendantPathGraph_eq_penultimate`

## Source correspondence

From `arXiv:2510.22103` (`arXiv:2510.22103v1`, Section 4 `\label{sec5}`, Remark 9).

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

/-! ### 1. Largest `r`-stars on `pendantPathGraph n` -/

section LargestStar

/-- In the pendant graph `pendantGraph G` of any finite simple graph `G`, the `r`-star centered at
a base vertex `Sum.inl i` has cardinality at most the `r`-star centered at its attached pendant
vertex `Sum.inr i`. -/
theorem card_indepStar_pendantGraph_inl_le_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (i : V) :
    #(indepStar (pendantGraph G) r (Sum.inl i)) ≤ #(indepStar (pendantGraph G) r (Sum.inr i)) := by
  refine SimpleGraph.card_indepStar_le_of_adj_unique_adj
    ((G.coronaK1_adj_inl_inr i i).mpr rfl)
    ⟨Sum.inl i, (G.coronaK1_adj_inr_inl i i).mpr rfl, ?_⟩ r
  rintro (j | j) hj
  · exact congrArg Sum.inl ((G.coronaK1_adj_inr_inl i j).mp hj).symm
  · exact (G.not_coronaK1_adj_inr_inr i j hj).elim

private def pendantGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    pendantGraph G ≃g pendantGraph H where
  toEquiv := Equiv.sumCongr e.toEquiv e.toEquiv
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [e.map_adj_iff, e.injective.eq_iff]

/-- The reversal graph automorphism of `pendantPathGraph n` sending `Sum.inl i` to `Sum.inl i.rev`
and `Sum.inr i` to `Sum.inr i.rev`. -/
def pendantPathGraphRevIso (n : ℕ) : pendantPathGraph n ≃g pendantPathGraph n :=
  pendantGraphIso (TauCeti.pathGraphRevIso n)

/-- Explicit action of `pendantPathGraphRevIso` on vertices of `pendantPathGraph n`. -/
@[simp, grind =]
theorem pendantPathGraphRevIso_apply (n : ℕ) (x : Fin n ⊕ Fin n) :
    pendantPathGraphRevIso n x = Sum.map Fin.rev Fin.rev x := by
  cases x <;> simp [pendantPathGraphRevIso, pendantGraphIso, TauCeti.pathGraphRevIso_apply]

/-- Erasing `v` bijects `indepStar G (s + 1) v` onto the `s`-independent sets avoiding `v` and all
neighbors of `v`. -/
private lemma card_indepStar_succ_eq_filter_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (v : V) :
    #(indepStar G (s + 1) v) =
      #((indepFinsets G s).filter (fun B ↦ ∀ y ∈ B, y ≠ v ∧ ¬ G.Adj v y)) := by
  classical
  refine Finset.card_bij (fun A _ ↦ A.erase v) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
    (fun B hB ↦ ?_)
  · obtain ⟨hA_ind, hvA⟩ := SimpleGraph.mem_indepStar_iff.mp hA
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨⟨hA_ind.isIndepSet.mono (by intro x hx; exact Finset.mem_of_mem_erase hx), ?_⟩, ?_⟩
    · have hcard := Finset.card_erase_add_one hvA
      have hAs := hA_ind.card_eq
      omega
    · intro y hy
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      have hyv : y ≠ v := Finset.ne_of_mem_erase hy
      exact ⟨hyv, fun hadj ↦ hA_ind.isIndepSet hvA hyA hyv.symm hadj⟩
  · have hv₁ : v ∈ A₁ := (SimpleGraph.mem_indepStar_iff.mp hA₁).2
    have hv₂ : v ∈ A₂ := (SimpleGraph.mem_indepStar_iff.mp hA₂).2
    have hins := congrArg (insert v) heq
    rwa [Finset.insert_erase hv₁, Finset.insert_erase hv₂] at hins
  · obtain ⟨hBs, hBavoid⟩ := Finset.mem_filter.mp hB
    have hB_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hBs
    have hvB : v ∉ B := fun hv ↦ (hBavoid v hv).1 rfl
    refine ⟨insert v B, ?_, Finset.erase_insert hvB⟩
    rw [SimpleGraph.mem_indepStar_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v B⟩
    · intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · exact hxy rfl
      · exact (hBavoid y hyB).2 hadj
      · exact (hBavoid x hxB).2 hadj.symm
      · exact hB_ind.isIndepSet hxB hyB hxy hadj
    · rw [Finset.card_insert_of_notMem hvB, hB_ind.card_eq]

/-- Product decomposition for `s`-independent sets supported in a vertex predicate `P` that splits
into two vertex-disjoint induced subgraphs `G₁` and `G₂` with no cross edges. -/
private lemma card_indepFinsets_filter_split {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁]
    [Fintype V₂] [DecidableEq V] (G : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (P : V → Prop) [DecidablePred P]
    (f₁ : V₁ → V) (hf₁ : Function.Injective f₁)
    (f₂ : V₂ → V) (hf₂ : Function.Injective f₂)
    (he₁P : ∀ a, P (f₁ a)) (he₂P : ∀ b, P (f₂ b))
    (hcov : ∀ x, P x → (∃ a, f₁ a = x) ∨ (∃ b, f₂ b = x))
    (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (hadj₁ : ∀ a a', G.Adj (f₁ a) (f₁ a') ↔ G₁.Adj a a')
    (hadj₂ : ∀ b b', G.Adj (f₂ b) (f₂ b') ↔ G₂.Adj b b')
    (hcross : ∀ a b, ¬ G.Adj (f₁ a) (f₂ b)) (s : ℕ) :
    #((indepFinsets G s).filter (fun A ↦ ∀ x ∈ A, P x)) =
      ∑ p ∈ Finset.antidiagonal s, #(indepFinsets G₁ p.1) * #(indepFinsets G₂ p.2) := by
  classical
  let e₁ : V₁ ↪ V := ⟨f₁, hf₁⟩
  let e₂ : V₂ ↪ V := ⟨f₂, hf₂⟩
  let T := (Finset.antidiagonal s).sigma (fun p ↦ indepFinsets G₁ p.1 ×ˢ indepFinsets G₂ p.2)
  have hTcard : #T =
      ∑ p ∈ Finset.antidiagonal s, #(indepFinsets G₁ p.1) * #(indepFinsets G₂ p.2) := by
    simp [T, Finset.card_sigma, Finset.card_product]
  rw [← hTcard]
  symm
  refine Finset.card_bij (fun q _ ↦ q.2.1.map e₁ ∪ q.2.2.map e₂) (fun q hq ↦ ?_)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun A hA ↦ ?_)
  · obtain ⟨hp, hAB⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hAB
    have hA₁_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hA₁
    have hA₂_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hA₂
    have hdisj_map : Disjoint (q.2.1.map e₁) (q.2.2.map e₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, _, hab⟩ := Finset.mem_map.mp hx₂
      exact hdisj a b hab.symm
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hy₁
        exact hA₁_ind.isIndepSet ha ha' (fun h ↦ hxy (congrArg e₁ h)) ((hadj₁ a a').mp hadj)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy₂
        exact hcross a b hadj
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx₂
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy₁
        exact hcross a b hadj.symm
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx₂
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hy₂
        exact hA₂_ind.isIndepSet hb hb' (fun h ↦ hxy (congrArg e₂ h)) ((hadj₂ b b').mp hadj)
    · rw [Finset.card_union_of_disjoint hdisj_map, Finset.card_map, Finset.card_map,
        hA₁_ind.card_eq, hA₂_ind.card_eq, Finset.mem_antidiagonal.mp hp]
    · intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
        exact he₁P a
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx₂
        exact he₂P b
  · obtain ⟨_, hAB₁⟩ := Finset.mem_sigma.mp hq₁
    obtain ⟨hA₁_1, hA₁_2⟩ := Finset.mem_product.mp hAB₁
    obtain ⟨_, hAB₂⟩ := Finset.mem_sigma.mp hq₂
    obtain ⟨hA₂_1, hA₂_2⟩ := Finset.mem_product.mp hAB₂
    have heq₁ : q₁.2.1 = q₂.2.1 := by
      ext a
      have hmem := congrArg (fun S ↦ e₁ a ∈ S) heq
      simp only [Finset.mem_union, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        at hmem
      have hn₁ : ¬ ∃ b ∈ q₁.2.2, e₂ b = e₁ a := fun ⟨b, _, hb⟩ ↦ hdisj a b hb.symm
      have hn₂ : ¬ ∃ b ∈ q₂.2.2, e₂ b = e₁ a := fun ⟨b, _, hb⟩ ↦ hdisj a b hb.symm
      simpa [hn₁, hn₂] using hmem
    have heq₂ : q₁.2.2 = q₂.2.2 := by
      ext b
      have hmem := congrArg (fun S ↦ e₂ b ∈ S) heq
      simp only [Finset.mem_union, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        at hmem
      have hn₁ : ¬ ∃ a ∈ q₁.2.1, e₁ a = e₂ b := fun ⟨a, _, ha⟩ ↦ hdisj a b ha
      have hn₂ : ¬ ∃ a ∈ q₂.2.1, e₁ a = e₂ b := fun ⟨a, _, ha⟩ ↦ hdisj a b ha
      simpa [hn₁, hn₂] using hmem
    have hp₁ : q₁.1.1 = q₂.1.1 := by
      rw [← (SimpleGraph.mem_indepSetsOfCard_iff.mp hA₁_1).card_eq,
        ← (SimpleGraph.mem_indepSetsOfCard_iff.mp hA₂_1).card_eq, heq₁]
    have hp₂ : q₁.1.2 = q₂.1.2 := by
      rw [← (SimpleGraph.mem_indepSetsOfCard_iff.mp hA₁_2).card_eq,
        ← (SimpleGraph.mem_indepSetsOfCard_iff.mp hA₂_2).card_eq, heq₂]
    rcases q₁ with ⟨p₁, A₁, A₂⟩
    rcases q₂ with ⟨p₂, B₁, B₂⟩
    dsimp only at heq₁ heq₂ hp₁ hp₂
    have hp : p₁ = p₂ := Prod.ext hp₁ hp₂
    subst hp heq₁ heq₂
    rfl
  · obtain ⟨hAs, hAP⟩ := Finset.mem_filter.mp hA
    have hA_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hAs
    let A₁ : Finset V₁ := Finset.univ.filter (fun a ↦ e₁ a ∈ A)
    let A₂ : Finset V₂ := Finset.univ.filter (fun b ↦ e₂ b ∈ A)
    have hunion : A₁.map e₁ ∪ A₂.map e₂ = A := by
      ext x
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
      · intro hxA
        rcases hcov x (hAP x hxA) with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨a, hxA, rfl⟩
        · exact Or.inr ⟨b, hxA, rfl⟩
    have hdisj_map : Disjoint (A₁.map e₁) (A₂.map e₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, _, hab⟩ := Finset.mem_map.mp hx₂
      exact hdisj a b hab.symm
    have hcard_sum : #A₁ + #A₂ = s := by
      rw [← Finset.card_map e₁, ← Finset.card_map e₂, ← Finset.card_union_of_disjoint hdisj_map,
        hunion, hA_ind.card_eq]
    have hA₁_mem : A₁ ∈ indepFinsets G₁ #A₁ := by
      rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨fun a ha a' ha' hne hadj ↦ ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at ha ha'
      exact hA_ind.isIndepSet ha.2 ha'.2 (hf₁.ne hne) ((hadj₁ a a').mpr hadj)
    have hA₂_mem : A₂ ∈ indepFinsets G₂ #A₂ := by
      rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨fun b hb b' hb' hne hadj ↦ ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      exact hA_ind.isIndepSet hb.2 hb'.2 (hf₂.ne hne) ((hadj₂ b b').mpr hadj)
    exact ⟨⟨(#A₁, #A₂), (A₁, A₂)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hcard_sum,
      Finset.mem_product.mpr ⟨hA₁_mem, hA₂_mem⟩⟩, hunion⟩

/-- The independence polynomial of `pendantPathGraph m` in `Polynomial ℕ`, defined by its linear
recurrence with coefficients `1 + X` and `X * (1 + X)`. -/
private noncomputable def pendantPathPoly : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => 1 + 2 * Polynomial.X
  | m + 2 =>
    (1 + Polynomial.X) * pendantPathPoly (m + 1) +
      Polynomial.X * (1 + Polynomial.X) * pendantPathPoly m

private lemma card_indepFinsets_bot_unit (s : ℕ) :
    #(indepFinsets (⊥ : SimpleGraph Unit) s) = (1 + Polynomial.X : Polynomial ℕ).coeff s := by
  rcases s with _ | _ | s
  · simp [SimpleGraph.indepSetsOfCard_zero]
  · have heq : indepFinsets (⊥ : SimpleGraph Unit) 1 = {{()}} := by
      ext A
      rw [mem_indepFinsets_one, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
    simp [heq, Polynomial.coeff_one, Polynomial.coeff_X]
  · have hemp : indepFinsets (⊥ : SimpleGraph Unit) (s + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hcard := (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).card_eq
      have hle : #A ≤ Fintype.card Unit := Finset.card_le_univ A
      simp only [Fintype.card_unit] at hle
      omega
    simp [hemp, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma card_indepFinsets_pendantPathGraph_zero (s : ℕ) :
    #(indepFinsets (pendantPathGraph 0) s) = (pendantPathPoly 0).coeff s := by
  rcases s with _ | s
  · simp [pendantPathPoly, SimpleGraph.indepSetsOfCard_zero]
  · have hemp : indepFinsets (pendantPathGraph 0) (s + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hcard := (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).card_eq
      have hle : #A ≤ 0 := by simpa using Finset.card_le_univ A
      omega
    simp [pendantPathPoly, hemp, Polynomial.coeff_one]

private lemma card_indepFinsets_pendantPathGraph_one (s : ℕ) :
    #(indepFinsets (pendantPathGraph 1) s) = (pendantPathPoly 1).coeff s := by
  rcases s with _ | _ | s
  · simp [pendantPathPoly, SimpleGraph.indepSetsOfCard_zero]
  · have heq : indepFinsets (pendantPathGraph 1) 1 =
        (Finset.univ : Finset (Fin 1 ⊕ Fin 1)).image (fun v ↦ {v}) := by
      ext A
      rw [mem_indepFinsets_one, Finset.mem_image]
      simp [eq_comm]
    have hcoeff : (pendantPathPoly 1).coeff 1 = 2 := by
      simp [pendantPathPoly, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, hcoeff]
    decide
  · have hemp : indepFinsets (pendantPathGraph 1) (s + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hA_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hA
      have hcard := hA_ind.card_eq
      have hle : #A ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ A
      have hfintype : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by decide
      have hA2 : #A = Fintype.card (Fin 1 ⊕ Fin 1) := by omega
      have huniv : A = Finset.univ := Finset.eq_univ_of_card A hA2
      exact hA_ind.isIndepSet (huniv ▸ Finset.mem_univ (Sum.inl 0))
        (huniv ▸ Finset.mem_univ (Sum.inr 0)) (by simp)
        (((SimpleGraph.pathGraph 1).coronaK1_adj_inl_inr 0 0).mpr rfl)
    have hcoeff : (pendantPathPoly 1).coeff (s + 2) = 0 := by
      simp [pendantPathPoly, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [hemp, Finset.card_empty, hcoeff]

/-- Every coefficient `(pendantPathPoly m).coeff s` counts the `s`-element independent sets of
`pendantPathGraph m`. -/
private theorem card_indepFinsets_pendantPathGraph :
    ∀ (m s : ℕ), #(indepFinsets (pendantPathGraph m) s) = (pendantPathPoly m).coeff s
  | 0, s => card_indepFinsets_pendantPathGraph_zero s
  | 1, s => card_indepFinsets_pendantPathGraph_one s
  | m + 2, s => by
    classical
    let G := pendantPathGraph (m + 2)
    let u : Fin (m + 2) ⊕ Fin (m + 2) := Sum.inl (Fin.last (m + 1))
    have hpart := Finset.card_filter_add_card_filter_not
      (s := indepFinsets G s) (fun A ↦ u ∈ A)
    have hstar_filter : (indepFinsets G s).filter (fun A ↦ u ∈ A) = indepStar G s u := by
      ext A
      simp [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.mem_indepStar_iff]
    rw [hstar_filter] at hpart
    have hnotMem :
        (indepFinsets G s).filter (fun A ↦ u ∉ A) =
          (indepFinsets G s).filter (fun A ↦ ∀ x ∈ A, x ≠ u) := by
      ext A
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun hu x hx hxu ↦ hu (hxu ▸ hx), fun hall hu ↦ hall u hu rfl⟩
    have hout_card :
        #((indepFinsets G s).filter (fun A ↦ ∀ x ∈ A, x ≠ u)) =
          ((1 + Polynomial.X) * pendantPathPoly (m + 1)).coeff s := by
      rw [card_indepFinsets_filter_split G (⊥ : SimpleGraph Unit) (pendantPathGraph (m + 1))
        (fun x ↦ x ≠ u)
        (fun _ ↦ Sum.inr (Fin.last (m + 1))) (fun _ _ _ ↦ rfl)
        (Sum.map Fin.castSucc Fin.castSucc)
        (Sum.map_injective.mpr ⟨Fin.castSucc_injective _, Fin.castSucc_injective _⟩)
        (fun _ ↦ by simp [u])
        (fun b ↦ by cases b <;> simp [u, Fin.ext_iff, Fin.val_castSucc]; omega)
        (fun x hx ↦ by
          rcases x with i | i
          · have hlt : i.val < m + 1 := by
              have hne : i.val ≠ m + 1 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
              omega
            exact Or.inr ⟨Sum.inl ⟨i.val, hlt⟩, rfl⟩
          · by_cases hi : i.val = m + 1
            · exact Or.inl ⟨(), congrArg Sum.inr (Fin.ext hi.symm)⟩
            · exact Or.inr ⟨Sum.inr ⟨i.val, by omega⟩, rfl⟩)
        (fun _ b ↦ by cases b <;> simp [Fin.ext_iff, Fin.val_castSucc]; omega)
        (fun _ _ ↦ by simp [G])
        (fun b b' ↦ by
          cases b <;> cases b' <;>
            simp [G, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.val_castSucc])
        (fun _ b ↦ by cases b <;> simp [G, Fin.ext_iff, Fin.val_castSucc]; omega),
        Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [card_indepFinsets_bot_unit, card_indepFinsets_pendantPathGraph (m + 1)]
    have hin_card :
        #(indepStar G s u) =
          (Polynomial.X * (1 + Polynomial.X) * pendantPathPoly m).coeff s := by
      rcases s with _ | s'
      · simp [SimpleGraph.indepStar_zero, mul_assoc]
      · rw [card_indepStar_succ_eq_filter_avoid G s' u]
        let fFin : Fin m → Fin (m + 2) := fun j ↦ ⟨j.val, by omega⟩
        have hfFin : Function.Injective fFin :=
          fun _ _ h ↦ Fin.ext (by simpa [fFin, Fin.ext_iff] using h)
        rw [card_indepFinsets_filter_split G (⊥ : SimpleGraph Unit) (pendantPathGraph m)
          (fun y ↦ y ≠ u ∧ ¬ G.Adj u y)
          (fun _ ↦ Sum.inr ⟨m, by omega⟩) (fun _ _ _ ↦ rfl)
          (Sum.map fFin fFin) (Sum.map_injective.mpr ⟨hfFin, hfFin⟩)
          (fun _ ↦ by simp [G, u, Fin.ext_iff])
          (fun b ↦ by
            cases b <;> simp [G, fFin, u, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega)
          (fun y hy ↦ by
            rcases y with i | i
            · simp only [G, u, ne_eq, Sum.inl.injEq, SimpleGraph.coronaK1_adj_inl_inl,
                SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.val_last] at hy
              exact Or.inr ⟨Sum.inl ⟨i.val, by omega⟩, rfl⟩
            · simp only [G, u, ne_eq, reduceCtorEq, not_false_eq_true,
                SimpleGraph.coronaK1_adj_inl_inr, Fin.ext_iff, Fin.val_last, true_and] at hy
              by_cases hi : i.val = m
              · exact Or.inl ⟨(), congrArg Sum.inr (Fin.ext hi.symm)⟩
              · exact Or.inr ⟨Sum.inr ⟨i.val, by omega⟩, rfl⟩)
          (fun _ b ↦ by cases b <;> simp [fFin, Fin.ext_iff]; omega)
          (fun _ _ ↦ by simp [G])
          (fun b b' ↦ by
            cases b <;> cases b' <;> simp [G, fFin, SimpleGraph.pathGraph_adj, Fin.ext_iff])
          (fun _ b ↦ by cases b <;> simp [G, fFin, Fin.ext_iff]; omega)]
        rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [card_indepFinsets_bot_unit, card_indepFinsets_pendantPathGraph m]
    rw [← hpart, hnotMem, hin_card, hout_card]
    simp [pendantPathPoly, add_comm]

/-- For every pendant vertex `Sum.inr i` of `pendantPathGraph n`, the `(s + 1)`-star cardinality
factors as the `s`-th coefficient of `pendantPathPoly i.val * pendantPathPoly (n - 1 - i.val)`. -/
private theorem card_indepStar_pendantPathGraph_inr_succ {n : ℕ} (s : ℕ) (i : Fin n) :
    #(indepStar (pendantPathGraph n) (s + 1) (Sum.inr i)) =
      (pendantPathPoly i.val * pendantPathPoly (n - 1 - i.val)).coeff s := by
  classical
  let G := pendantPathGraph n
  rw [card_indepStar_succ_eq_filter_avoid G s (Sum.inr i)]
  let fL : Fin i.val → Fin n := fun a ↦ ⟨a.val, by omega⟩
  have hfL : Function.Injective fL := fun _ _ h ↦ Fin.ext (by simpa [fL, Fin.ext_iff] using h)
  let fR : Fin (n - 1 - i.val) → Fin n := fun b ↦ ⟨i.val + 1 + b.val, by omega⟩
  have hfR : Function.Injective fR :=
    fun _ _ h ↦ Fin.ext (by simp only [fR, Fin.ext_iff] at h; omega)
  rw [card_indepFinsets_filter_split G (pendantPathGraph i.val)
    (pendantPathGraph (n - 1 - i.val))
    (fun y ↦ y ≠ Sum.inr i ∧ ¬ G.Adj (Sum.inr i) y)
    (Sum.map fL fL) (Sum.map_injective.mpr ⟨hfL, hfL⟩)
    (Sum.map fR fR) (Sum.map_injective.mpr ⟨hfR, hfR⟩)
    (fun a ↦ by cases a <;> simp [G, fL, Fin.ext_iff] <;> omega)
    (fun b ↦ by cases b <;> simp [G, fR, Fin.ext_iff] <;> omega)
    (fun y hy ↦ by
      rcases y with j | j
      · simp only [G, ne_eq, reduceCtorEq, not_false_eq_true, SimpleGraph.coronaK1_adj_inr_inl,
          Fin.ext_iff, true_and] at hy
        by_cases hlt : j.val < i.val
        · exact Or.inl ⟨Sum.inl ⟨j.val, hlt⟩, rfl⟩
        · exact Or.inr ⟨Sum.inl ⟨j.val - (i.val + 1), by omega⟩,
            congrArg Sum.inl (Fin.ext (by dsimp [fR]; omega))⟩
      · simp only [G, ne_eq, Sum.inr.injEq, Fin.ext_iff, SimpleGraph.not_coronaK1_adj_inr_inr,
          not_false_eq_true, and_true] at hy
        by_cases hlt : j.val < i.val
        · exact Or.inl ⟨Sum.inr ⟨j.val, hlt⟩, rfl⟩
        · exact Or.inr ⟨Sum.inr ⟨j.val - (i.val + 1), by omega⟩,
            congrArg Sum.inr (Fin.ext (by dsimp [fR]; omega))⟩)
    (fun a b ↦ by cases a <;> cases b <;> simp [fL, fR, Fin.ext_iff] <;> omega)
    (fun a a' ↦ by
      cases a <;> cases a' <;> simp [G, fL, SimpleGraph.pathGraph_adj, Fin.ext_iff])
    (fun b b' ↦ by
      cases b <;> cases b' <;> simp [G, fR, SimpleGraph.pathGraph_adj, Fin.ext_iff]; omega)
    (fun a b ↦ by
      cases a <;> cases b <;> simp [G, fL, fR, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega),
    Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [card_indepFinsets_pendantPathGraph, card_indepFinsets_pendantPathGraph]

private lemma pendantPathPoly_add_two (m : ℕ) :
    pendantPathPoly (m + 2) =
      (1 + Polynomial.X) * pendantPathPoly (m + 1) +
        Polynomial.X * (1 + Polynomial.X) * pendantPathPoly m := rfl

private lemma pendantPathPoly_one_mul_one :
    pendantPathPoly 1 * pendantPathPoly 1 = pendantPathPoly 2 + Polynomial.X ^ 2 := by
  simp only [pendantPathPoly]
  ring

private lemma pendantPathPoly_one_mul_add_two (k : ℕ) :
    pendantPathPoly 1 * pendantPathPoly (k + 2) =
      pendantPathPoly (k + 3) + Polynomial.X ^ 2 * (1 + Polynomial.X) * pendantPathPoly k := by
  rw [pendantPathPoly_add_two (k + 1), pendantPathPoly_add_two k]
  dsimp [pendantPathPoly]
  ring

private lemma exists_pendantPathPoly_one_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    ∃ d : Polynomial ℕ, pendantPathPoly 1 * pendantPathPoly (m - 1) = pendantPathPoly m + d := by
  rcases m with _ | _ | _ | k
  · omega
  · exact ⟨0, by simp [pendantPathPoly]⟩
  · exact ⟨Polynomial.X ^ 2, pendantPathPoly_one_mul_one⟩
  · exact ⟨Polynomial.X ^ 2 * (1 + Polynomial.X) * pendantPathPoly k,
      pendantPathPoly_one_mul_add_two k⟩

private lemma exists_pendantPathPoly_one_mul_succ_add :
    ∀ a b : ℕ, ∃ d : Polynomial ℕ,
      pendantPathPoly 1 * pendantPathPoly (a + b + 1) =
        pendantPathPoly (a + 1) * pendantPathPoly (b + 1) + d
  | 0, b => ⟨0, by simp⟩
  | 1, 0 => ⟨0, by ring⟩
  | 1, k + 1 => by
    obtain ⟨d₀, hd₀⟩ := exists_pendantPathPoly_one_mul_pred (m := k + 2) (by omega)
    refine ⟨Polynomial.X * (1 + Polynomial.X) * d₀, ?_⟩
    have hstep : pendantPathPoly (1 + (k + 1) + 1) =
        (1 + Polynomial.X) * pendantPathPoly (k + 2) +
          Polynomial.X * (1 + Polynomial.X) * pendantPathPoly (k + 1) := by
      rw [show 1 + (k + 1) + 1 = (k + 1) + 2 by omega, pendantPathPoly_add_two]
    have hp2 : pendantPathPoly 2 =
        (1 + Polynomial.X) * pendantPathPoly 1 + Polynomial.X * (1 + Polynomial.X) := by
      simp [pendantPathPoly]
    calc pendantPathPoly 1 * pendantPathPoly (1 + (k + 1) + 1)
        = (1 + Polynomial.X) * pendantPathPoly 1 * pendantPathPoly (k + 2) +
            Polynomial.X * (1 + Polynomial.X) * (pendantPathPoly 1 * pendantPathPoly (k + 1)) := by
          rw [hstep]; ring
      _ = pendantPathPoly 2 * pendantPathPoly (k + 2) +
            Polynomial.X * (1 + Polynomial.X) * d₀ := by
          rw [show (k + 2) - 1 = k + 1 by omega] at hd₀
          rw [hd₀, hp2]
          ring
  | a + 2, b => by
    obtain ⟨d₁, hd₁⟩ := exists_pendantPathPoly_one_mul_succ_add a b
    obtain ⟨d₂, hd₂⟩ := exists_pendantPathPoly_one_mul_succ_add (a + 1) b
    refine ⟨(1 + Polynomial.X) * d₂ + Polynomial.X * (1 + Polynomial.X) * d₁, ?_⟩
    have hrecL : pendantPathPoly (a + 2 + b + 1) =
        (1 + Polynomial.X) * pendantPathPoly (a + 1 + b + 1) +
          Polynomial.X * (1 + Polynomial.X) * pendantPathPoly (a + b + 1) := by
      rw [show a + 2 + b + 1 = (a + b + 1) + 2 by omega,
        show a + 1 + b + 1 = (a + b + 1) + 1 by omega, pendantPathPoly_add_two]
    calc pendantPathPoly 1 * pendantPathPoly (a + 2 + b + 1)
        = (1 + Polynomial.X) * (pendantPathPoly 1 * pendantPathPoly (a + 1 + b + 1)) +
            Polynomial.X * (1 + Polynomial.X) *
              (pendantPathPoly 1 * pendantPathPoly (a + b + 1)) := by
          rw [hrecL]; ring
      _ = pendantPathPoly (a + 3) * pendantPathPoly (b + 1) +
            ((1 + Polynomial.X) * d₂ + Polynomial.X * (1 + Polynomial.X) * d₁) := by
          rw [hd₂, hd₁, pendantPathPoly_add_two (a + 1)]; ring

private lemma exists_pendantPathPoly_one_mul_dominates {a b : ℕ} (hab : 1 ≤ a + b) :
    ∃ d : Polynomial ℕ,
      pendantPathPoly 1 * pendantPathPoly (a + b - 1) = pendantPathPoly a * pendantPathPoly b + d :=
  match a, b with
  | 0, b => by
    obtain ⟨d, hd⟩ := exists_pendantPathPoly_one_mul_pred (m := b) (by omega)
    exact ⟨d, by simpa [pendantPathPoly] using hd⟩
  | a + 1, 0 => by
    obtain ⟨d, hd⟩ := exists_pendantPathPoly_one_mul_pred (m := a + 1) (by omega)
    exact ⟨d, by simpa [pendantPathPoly] using hd⟩
  | a + 1, b + 1 => by
    obtain ⟨d, hd⟩ := exists_pendantPathPoly_one_mul_succ_add a b
    exact ⟨d, by simpa [show a + 1 + (b + 1) - 1 = a + b + 1 by omega] using hd⟩

/-- For `2 ≤ n` and every `r : ℕ`, every `r`-star of `pendantPathGraph n` has cardinality at most
the `r`-star centered at the second pendant vertex `Sum.inr ⟨1, _⟩` ($p_2$). -/
theorem card_indepStar_pendantPathGraph_le_second {n : ℕ} (hn : 2 ≤ n) (r : ℕ)
    (v : Fin n ⊕ Fin n) :
    #(indepStar (pendantPathGraph n) r v) ≤
      #(indepStar (pendantPathGraph n) r (Sum.inr ⟨1, by omega⟩)) := by
  have hpendant : ∀ i : Fin n,
      #(indepStar (pendantPathGraph n) r (Sum.inr i)) ≤
        #(indepStar (pendantPathGraph n) r (Sum.inr ⟨1, by omega⟩)) := by
    intro i
    rcases r with _ | s
    · simp [SimpleGraph.indepStar_zero]
    · rw [card_indepStar_pendantPathGraph_inr_succ, card_indepStar_pendantPathGraph_inr_succ]
      dsimp only
      obtain ⟨d, hd⟩ := exists_pendantPathPoly_one_mul_dominates
        (a := i.val) (b := n - 1 - i.val) (by omega)
      rw [show i.val + (n - 1 - i.val) - 1 = n - 1 - 1 by omega] at hd
      have hcoeff := congrArg (fun P : Polynomial ℕ ↦ P.coeff s) hd
      simp only [Polynomial.coeff_add] at hcoeff
      omega
  rcases v with i | i
  · exact (card_indepStar_pendantGraph_inl_le_inr (SimpleGraph.pathGraph n) r i).trans (hpendant i)
  · exact hpendant i

/-- For `2 ≤ n` and every `r : ℕ`, the `r`-stars of `pendantPathGraph n` centered at the second
pendant vertex `Sum.inr ⟨1, _⟩` ($p_2$) and at the penultimate pendant vertex
`Sum.inr ⟨n - 2, _⟩` ($p_{n-1}$) have equal cardinality. -/
theorem card_indepStar_pendantPathGraph_second_eq_penultimate {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    #(indepStar (pendantPathGraph n) r (Sum.inr ⟨1, by omega⟩)) =
      #(indepStar (pendantPathGraph n) r (Sum.inr ⟨n - 2, by omega⟩)) := by
  have himg : pendantPathGraphRevIso n (Sum.inr ⟨1, by omega⟩) = Sum.inr ⟨n - 2, by omega⟩ := by
    simp [Fin.ext_iff, Fin.val_rev]
  rw [← himg]
  exact SimpleGraph.Iso.card_indepStar (pendantPathGraphRevIso n) r _

/-- For `2 ≤ n` and every `r : ℕ`, the maximum `r`-star cardinality of `pendantPathGraph n` equals
the cardinality of the `r`-star centered at `Sum.inr ⟨1, _⟩` ($p_2$). -/
theorem maxIndepStarCard_pendantPathGraph_eq_second {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    maxIndepStarCard (pendantPathGraph n) r =
      #(indepStar (pendantPathGraph n) r (Sum.inr ⟨1, by omega⟩)) := by
  refine le_antisymm ?_ (card_indepStar_le_maxIndepStarCard (pendantPathGraph n) r _)
  rw [maxIndepStarCard_def]
  exact Finset.sup_le fun v _ ↦ card_indepStar_pendantPathGraph_le_second hn r v

/-- For `2 ≤ n` and every `r : ℕ`, the maximum `r`-star cardinality of `pendantPathGraph n` also
equals the cardinality of the `r`-star centered at `Sum.inr ⟨n - 2, _⟩` ($p_{n-1}$). -/
theorem maxIndepStarCard_pendantPathGraph_eq_penultimate {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    maxIndepStarCard (pendantPathGraph n) r =
      #(indepStar (pendantPathGraph n) r (Sum.inr ⟨n - 2, by omega⟩)) := by
  rw [maxIndepStarCard_pendantPathGraph_eq_second hn r,
    card_indepStar_pendantPathGraph_second_eq_penultimate hn r]

end LargestStar

end Papers.arxiv_2510_22103
