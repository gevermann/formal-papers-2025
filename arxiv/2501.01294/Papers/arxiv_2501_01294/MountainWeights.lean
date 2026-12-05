module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2501_01294.Conglomerates

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01294.Inequalities
import Papers.arxiv_2501_01294.LocalLemmas

/-!
# Mountain Vertex Weights, Link Unions, and Conglomerate Weight Sums

Vertex-weight double counting, minimal-counterexample degree reduction, link-union local estimates,
boundary-vertex weight gain, and total conglomerate weight bounds from Section 5 (`main.tex`,
lines 1576–1982) of
Reiher and Schülke (*Minimum degree in simplicial complexes*, `arXiv:2501.01294v1`).
-/

public section

namespace Papers.arxiv_2501_01294

open Finset

/-- Validity of a mountain tuple `(V, 𝔅, f)`: all edges of every `𝔅 τ` lie in `V`, every `x ∈ V` has
combined degree `f x + ∑ τ, (𝔅 τ).degree x ≥ 2 ^ d - m`, and secondary edges have `#F < d`. -/
def IsMountainTupleValid {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t] (d m : ℕ)
    (V : Finset α) (𝔅 : Fin t → Mountain α) (f : α → ℕ) : Prop :=
  (∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) ∧
    (∀ x ∈ V, 2 ^ d - m ≤ f x + ∑ τ : Fin t, (𝔅 τ).degree x) ∧
    (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F < d)

/-- Definitional unfolding of `IsMountainTupleValid`. -/
theorem isMountainTupleValid_def {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t] (d m : ℕ)
    (V : Finset α) (𝔅 : Fin t → Mountain α) (f : α → ℕ) :
    IsMountainTupleValid d m V 𝔅 f ↔ (∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) ∧
      (∀ x ∈ V, 2 ^ d - m ≤ f x + ∑ τ : Fin t, (𝔅 τ).degree x) ∧
      (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F < d) := by rfl

/-- Characterization of `IsMountainTupleValid` via `SetLike` mountain membership. -/
@[simp] theorem isMountainTupleValid_iff {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t]
    {d m : ℕ} {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} :
    IsMountainTupleValid d m V 𝔅 f ↔ (∀ τ : Fin t, ∀ F ∈ 𝔅 τ, F ⊆ V) ∧
      (∀ x ∈ V, 2 ^ d - m ≤ f x + ∑ τ : Fin t, (𝔅 τ).degree x) ∧
      (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ 𝔅 τ, #F < d) := by rfl

/-- Every edge of every mountain in a valid tuple is contained in `V`. -/
theorem IsMountainTupleValid.subset_of_mem {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t] {d m : ℕ}
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (h : IsMountainTupleValid d m V 𝔅 f)
    (τ : Fin t) {F : Finset α} (hF : F ∈ (𝔅 τ).edges) : F ⊆ V := h.1 τ F hF

/-- Every vertex `x ∈ V` in a valid tuple satisfies `2 ^ d - m ≤ f x + ∑ τ, (𝔅 τ).degree x`. -/
theorem IsMountainTupleValid.degree_ge {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t] {d m : ℕ}
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (h : IsMountainTupleValid d m V 𝔅 f)
    {x : α} (hx : x ∈ V) : 2 ^ d - m ≤ f x + ∑ τ : Fin t, (𝔅 τ).degree x := h.2.1 x hx

/-- Every edge in a secondary mountain `𝔅 τ` (`τ ≠ 0`) has cardinality strictly less than `d`. -/
theorem IsMountainTupleValid.card_lt {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t] {d m : ℕ}
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (h : IsMountainTupleValid d m V 𝔅 f)
    {τ : Fin t} (hτ : τ ≠ 0) {F : Finset α} (hF : F ∈ (𝔅 τ).edges) : #F < d := h.2.2 τ hτ F hF

/-- Pair degree `μ(x) = f(x) + ∑ τ, #{y ∈ V : {x, y} ∈ (𝔅 τ).edges}` of a vertex `x`. -/
def mountainPairDeg {α : Type*} [DecidableEq α] {t : ℕ} (V : Finset α) (𝔅 : Fin t → Mountain α)
    (f : α → ℕ) (x : α) : ℕ :=
  f x + ∑ τ : Fin t, #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 τ).edges))

/-- Definitional unfolding of `mountainPairDeg`. -/
theorem mountainPairDeg_def {α : Type*} [DecidableEq α] {t : ℕ} (V : Finset α)
    (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α) : mountainPairDeg V 𝔅 f x =
      f x + ∑ τ : Fin t, #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 τ).edges)) := by rfl

/-- Vertex weight `k(x) = 1 + f(x) / 2 + ∑ τ, (𝔅 τ).weight x` in a mountain tuple. -/
noncomputable def mountainVertexWeight {α : Type*} [DecidableEq α] {t : ℕ}
    (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α) : ℝ :=
  1 + (f x : ℝ) / 2 + ∑ τ : Fin t, (𝔅 τ).weight x

/-- Definitional unfolding of `mountainVertexWeight`. -/
theorem mountainVertexWeight_def {α : Type*} [DecidableEq α] {t : ℕ} (𝔅 : Fin t → Mountain α)
    (f : α → ℕ) (x : α) :
    mountainVertexWeight 𝔅 f x = 1 + (f x : ℝ) / 2 + ∑ τ : Fin t, (𝔅 τ).weight x := by rfl

/-- Total mountain objective `(∑ τ, #(𝔅 τ).edges) + ∑_{x ∈ V} (f(x) / 2 + 1)`. -/
noncomputable def mountainObjective {α : Type*} {t : ℕ} (V : Finset α) (𝔅 : Fin t → Mountain α)
    (f : α → ℕ) : ℝ := (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) + ∑ x ∈ V, ((f x : ℝ) / 2 + 1)

/-- Definitional unfolding of `mountainObjective`. -/
theorem mountainObjective_def {α : Type*} {t : ℕ} (V : Finset α) (𝔅 : Fin t → Mountain α)
    (f : α → ℕ) : mountainObjective V 𝔅 f =
      (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) + ∑ x ∈ V, ((f x : ℝ) / 2 + 1) := by rfl

/-- Double-counting identity `∑_{x ∈ V} k(x) = mountainObjective V 𝔅 f` for edges in `V`. -/
theorem sum_mountainVertexWeight_eq_mountainObjective {α : Type*} [DecidableEq α] {t : ℕ}
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ}
    (hV : ∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) :
    ∑ x ∈ V, mountainVertexWeight 𝔅 f x = mountainObjective V 𝔅 f := by
  simp only [mountainVertexWeight_def, mountainObjective_def, sum_add_distrib]
  have hw : ∑ x ∈ V, ∑ τ : Fin t, (𝔅 τ).weight x = ∑ τ : Fin t, (#(𝔅 τ).edges : ℝ) := by
    rw [sum_comm]; exact sum_congr rfl fun τ _ ↦ (𝔅 τ).sum_weight_eq_card_edges (hV τ)
  linarith

private lemma sum_update_zero {α β : Type*} [AddCommMonoid β] {t : ℕ} [NeZero t]
    (𝔅 : Fin t → α) (a : α) (g : α → β) : ∑ τ : Fin t, g (Function.update 𝔅 0 a τ) =
      g a + ∑ τ ∈ (univ : Finset (Fin t)).erase 0, g (𝔅 τ) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin t)), Function.update_self]
  exact congrArg (g a + ·) (sum_congr rfl fun τ hτ ↦
    by rw [Function.update_of_ne (mem_erase.mp hτ).1])

/-- In a valid mountain tuple violating the target objective bound with `#(𝔅 0).edges` minimal,
every inclusion-maximal edge `M ∈ (𝔅 0).edges` contains at least three vertices `x` with
`(𝔅 0).degree x ≤ 2 ^ d - m`. -/
theorem three_le_filter_degree_le_of_minimal {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hvalid : IsMountainTupleValid d m V 𝔅 f)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    (hmin : ∀ (𝔅' : Fin t → Mountain α) (f' : α → ℕ),
      #(𝔅' 0).edges < #(𝔅 0).edges → IsMountainTupleValid d m V 𝔅' f' →
        ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤ mountainObjective V 𝔅' f')
    {M : Finset α} (hM : M ∈ (𝔅 0).edges) (hmax : ∀ F ∈ (𝔅 0).edges, M ⊆ F → F = M) :
    3 ≤ #(M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m)) := by
  set M' := M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m); by_contra hlt3
  let 𝔅₀' := (𝔅 0).eraseMaximal M (fun _ hF hsub ↦ hmax _ hF hsub)
  let 𝔅' : Fin t → Mountain α := Function.update 𝔅 0 𝔅₀'
  let f' : α → ℕ := fun x ↦ if x ∈ M' then f x + 1 else f x
  have hdeg_er : ∀ x, 𝔅₀'.degree x = if x ∈ M then (𝔅 0).degree x - 1 else (𝔅 0).degree x := by
    intro x; rw [show 𝔅₀'.degree x = #(((𝔅 0).edges.erase M).filter (x ∈ ·)) from rfl,
      filter_erase, Mountain.degree_def]
    split_ifs with hxM
    · have := card_erase_add_one (mem_filter.mpr ⟨hM, hxM⟩ : M ∈ (𝔅 0).edges.filter (x ∈ ·)); omega
    · exact congrArg card (erase_eq_of_notMem fun h ↦ hxM (mem_filter.mp h).2)
  have hvalid' : IsMountainTupleValid d m V 𝔅' f' := by
    refine ⟨fun τ F hF ↦ ?_, fun x hxV ↦ ?_, fun τ hτ F hF ↦ ?_⟩
    · by_cases hτ : τ = 0
      · subst hτ; simp only [𝔅', 𝔅₀', Function.update_self, Mountain.edges_eraseMaximal] at hF
        exact hvalid.subset_of_mem 0 (erase_subset M _ hF)
      · simp only [𝔅', Function.update_of_ne hτ] at hF; exact hvalid.subset_of_mem τ hF
    · have := add_sum_erase (univ : Finset (Fin t)) (fun τ ↦ (𝔅 τ).degree x) (mem_univ 0)
      have := hvalid.degree_ge hxV; rw [sum_update_zero 𝔅 𝔅₀' (·.degree x), hdeg_er x]
      by_cases hxM : x ∈ M <;> by_cases hxM' : x ∈ M'
      · have := Mountain.degree_def (𝔅 0) x ▸ card_pos.mpr ⟨M, mem_filter.mpr ⟨hM, hxM⟩⟩
        simp only [f', hxM, hxM', ↓reduceIte]; omega
      · have : ¬ (𝔅 0).degree x ≤ 2 ^ d - m := fun hle ↦ hxM' (mem_filter.mpr ⟨hxM, hle⟩)
        simp only [hxM, ↓reduceIte]; omega
      · exact absurd (filter_subset _ M hxM') hxM
      · simp only [f', hxM, hxM', ↓reduceIte]; omega
    · simp only [𝔅', Function.update_of_ne hτ] at hF; exact hvalid.card_lt hτ hF
  have hmin_le := hmin 𝔅' f' (by simp [𝔅', 𝔅₀', card_erase_lt_of_mem hM]) hvalid'
  have hsum_edges : (∑ τ : Fin t, (#(𝔅' τ).edges : ℝ)) = (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) - 1 := by
    rw [sum_update_zero 𝔅 𝔅₀' (fun B ↦ (#B.edges : ℝ)),
      ← add_sum_erase _ (fun τ : Fin t ↦ (#(𝔅 τ).edges : ℝ)) (mem_univ 0)]
    have : (#𝔅₀'.edges : ℝ) + 1 = (#(𝔅 0).edges : ℝ) := by exact_mod_cast card_erase_add_one hM
    linarith
  have hfilt : V.filter (· ∈ M') = M' := filter_mem_eq_inter.trans
    (inter_eq_right.mpr fun x h ↦ hvalid.subset_of_mem 0 hM (filter_subset _ M h))
  have hsum_f : ∑ x ∈ V, ((f' x : ℝ) / 2 + 1) = (∑ x ∈ V, ((f x : ℝ) / 2 + 1)) + (#M' : ℝ) / 2 := by
    have hpt : ∀ x ∈ V, ((f' x : ℝ) / 2 + 1) =
        ((f x : ℝ) / 2 + 1) + if x ∈ M' then (1 : ℝ) / 2 else 0 := fun x _ ↦ by
      dsimp only [f']; split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← sum_filter, hfilt, sum_const, nsmul_eq_mul]; ring
  have hM'_le : (#M' : ℝ) ≤ 2 := by exact_mod_cast (by omega : #M' ≤ 2)
  rw [mountainObjective_def] at hobj hmin_le; linarith

/-- In a valid mountain tuple with `3 ≤ m` violating the target objective bound with `#(𝔅 0).edges`
minimal, every edge of `𝔅 0` has cardinality at most `d`. -/
theorem card_le_of_mem_of_minimal {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hm : 3 ≤ m)
    (hvalid : IsMountainTupleValid d m V 𝔅 f)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    (hmin : ∀ (𝔅' : Fin t → Mountain α) (f' : α → ℕ),
      #(𝔅' 0).edges < #(𝔅 0).edges → IsMountainTupleValid d m V 𝔅' f' →
        ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤ mountainObjective V 𝔅' f')
    {F : Finset α} (hF : F ∈ (𝔅 0).edges) : #F ≤ d := (𝔅 0).card_le_of_three_le_filter_degree_le hm
  (fun _ hM hmax ↦ three_le_filter_degree_le_of_minimal hvalid hobj hmin hM hmax) hF

private abbrev LinkV (α : Type*) (t n : ℕ) := (Fin t × α) ⊕ Fin n
private def linkInEmb {α : Type*} {t n : ℕ} (τ : Fin t) : α ↪ LinkV α t n :=
  ⟨fun y ↦ Sum.inl (τ, y), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
private lemma injOn_erase_filter {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (x : α) :
    Set.InjOn (fun F : Finset α ↦ F.erase x) ↑(E.filter (x ∈ ·)) := fun F₁ h₁ F₂ h₂ hEq ↦ by
  rw [mem_coe, mem_filter] at h₁ h₂
  rw [← insert_erase h₁.2, show F₁.erase x = F₂.erase x from hEq, insert_erase h₂.2]
private def linkPiece {α : Type*} [DecidableEq α] {t : ℕ} (𝔅 : Fin t → Mountain α) (f : α → ℕ)
    (x : α) (τ : Fin t) : Finset (Finset (LinkV α t (f x))) :=
  ((𝔅 τ).edges.filter (x ∈ ·)).image (fun F ↦ (F.erase x).map (linkInEmb τ))
private def linkUnionComplex {α : Type*} [DecidableEq α] {t : ℕ} (𝔅 : Fin t → Mountain α)
    (f : α → ℕ) (x : α) : FinSimplicialComplex (LinkV α t (f x)) where
  edges := insert ∅ (((univ : Finset (Fin t)).biUnion (linkPiece 𝔅 f x)) ∪
    (univ : Finset (Fin (f x))).image (fun i ↦ ({Sum.inr i} : Finset (LinkV α t (f x)))))
  nonempty := ⟨∅, mem_insert_self _ _⟩
  down_closed S S' hS hsub := by
    by_cases hS' : S' = ∅; · exact hS' ▸ mem_insert_self _ _
    rcases mem_insert.mp hS with rfl | hS; · exact absurd (subset_empty.mp hsub) hS'
    refine mem_insert_of_mem ?_; rcases mem_union.mp hS with h1 | h2
    · obtain ⟨τ, _, hSτ⟩ := mem_biUnion.mp h1; obtain ⟨F, hF, rfl⟩ := mem_image.mp hSτ
      rw [mem_filter] at hF; let T' := (F.erase x).filter (fun y ↦ linkInEmb τ y ∈ S')
      have hmapT' : T'.map (linkInEmb τ) = S' := by
        ext z; simp only [T', mem_map, mem_filter]; exact ⟨fun ⟨_, ⟨_, hz⟩, hEq⟩ ↦ hEq ▸ hz,
          fun hz ↦ let ⟨y, hy, hEq⟩ := mem_map.mp (hsub hz); ⟨y, ⟨hy, hEq ▸ hz⟩, hEq⟩⟩
      have hT'ne : T'.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hS' (by simp [← hmapT', h0])
      have hxT' : x ∉ T' := fun hx ↦ notMem_erase x F (filter_subset _ _ hx)
      have hinsF := (𝔅 τ).down_closed hF.1 (insert_subset hF.2 ((filter_subset _ _).trans
        (erase_subset x F))) (by rw [card_insert_of_notMem hxT']; have := hT'ne.card_pos; omega)
      exact mem_union_left _ (mem_biUnion.mpr ⟨τ, mem_univ τ, mem_image.mpr ⟨insert x T',
        mem_filter.mpr ⟨hinsF, mem_insert_self x T'⟩, by rw [erase_insert hxT', hmapT']⟩⟩)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h2; obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hS'
      exact Subset.antisymm hsub (singleton_subset_iff.mpr ((mem_singleton.mp (hsub hz)) ▸ hz)) ▸
        mem_union_right _ (mem_image_of_mem _ (mem_univ i))
private lemma linkUnionComplex_spec {α : Type*} [DecidableEq α] {t : ℕ} {V : Finset α}
    (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α) (hV : ∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) :
    #(linkUnionComplex 𝔅 f x).edges = 1 + f x + ∑ τ : Fin t, (𝔅 τ).degree x ∧
      ∑ S ∈ (linkUnionComplex 𝔅 f x).edges, (1 : ℝ) / ((#S : ℝ) + 1) = mountainVertexWeight 𝔅 f x ∧
      #(linkUnionComplex 𝔅 f x).vertices = mountainPairDeg V 𝔅 f x := by
  have hne_lp : ∀ τ {S : Finset (LinkV α t (f x))}, S ∈ linkPiece 𝔅 f x τ →
      S.Nonempty ∧ ∀ z ∈ S, ∃ y : α, z = Sum.inl (τ, y) := fun τ _ hS ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hS; rw [mem_filter] at hF
    have := (𝔅 τ).two_le_card hF.1; have := card_erase_add_one hF.2
    exact ⟨card_pos.mp (by rw [card_map]; omega),
      fun _ hz ↦ let ⟨y, _, e⟩ := mem_map.mp hz; ⟨y, e.symm⟩⟩
  have hpdisj : (Set.univ : Set (Fin t)).PairwiseDisjoint (linkPiece 𝔅 f x) := fun _ _ _ _ h ↦
    disjoint_left.mpr fun S h1 h2 ↦ by
      obtain ⟨⟨z, hz⟩, hz1⟩ := hne_lp _ h1; obtain ⟨_, hy₁⟩ := hz1 z hz
      obtain ⟨_, hy₂⟩ := (hne_lp _ h2).2 z hz
      exact h (Prod.mk.inj (Sum.inl.inj (hy₁.symm.trans hy₂))).1
  have hdisj12 : Disjoint ((univ : Finset (Fin t)).biUnion (linkPiece 𝔅 f x))
      ((univ : Finset (Fin (f x))).image (fun i ↦ ({Sum.inr i} : Finset (LinkV α t (f x))))) :=
    disjoint_left.mpr fun S h1 h2 ↦ by
      obtain ⟨_, _, hSτ⟩ := mem_biUnion.mp h1; obtain ⟨⟨z, hz⟩, hz1⟩ := hne_lp _ hSτ
      obtain ⟨_, rfl⟩ := hz1 z hz; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      exact Sum.inl_ne_inr (mem_singleton.mp (hEq ▸ hz))
  have hnot0 : (∅ : Finset (LinkV α t (f x))) ∉ ((univ : Finset (Fin t)).biUnion
      (linkPiece 𝔅 f x)) ∪ (univ : Finset (Fin (f x))).image (fun i ↦ {Sum.inr i}) := by
    intro h; rcases mem_union.mp h with h1 | h2
    · obtain ⟨_, _, hS⟩ := mem_biUnion.mp h1; exact (hne_lp _ hS).1.ne_empty rfl
    · obtain ⟨i, _, hEq⟩ := mem_image.mp h2; exact singleton_ne_empty (Sum.inr i) hEq
  have hinj_m : ∀ τ : Fin t, Set.InjOn (fun F : Finset α ↦ (F.erase x).map (linkInEmb (n := f x) τ))
      ↑((𝔅 τ).edges.filter (x ∈ ·)) := fun τ _ h₁ _ h₂ e ↦
    injOn_erase_filter _ x h₁ h₂ (map_injective _ e)
  have hinj_s : Function.Injective (fun i : Fin (f x) ↦ ({Sum.inr i} : Finset (LinkV α t (f x)))) :=
    fun _ _ h ↦ Sum.inr.inj (singleton_injective h)
  let V₁ : Fin t → Finset (LinkV α t (f x)) := fun τ ↦
    (V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 τ).edges)).map (linkInEmb τ)
  let V₂ : Finset (LinkV α t (f x)) := (univ : Finset (Fin (f x))).map ⟨Sum.inr, Sum.inr_injective⟩
  have hverts : (linkUnionComplex 𝔅 f x).vertices = (univ : Finset (Fin t)).biUnion V₁ ∪ V₂ := by
    ext z; rw [← FinSimplicialComplex.singleton_mem_iff_mem_vertices]
    change {z} ∈ insert ∅ _ ↔ _; rw [mem_insert, mem_union, mem_union]
    simp only [singleton_ne_empty, false_or]; rcases z with ⟨τ, y⟩ | i
    · refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) (fun h2 ↦ ?_), fun h ↦ ?_⟩
      · obtain ⟨_, _, hSτ'⟩ := mem_biUnion.mp h1; obtain ⟨F, hF, hEq⟩ := mem_image.mp hSτ'
        rw [mem_filter] at hF; obtain ⟨y', hy', hy'Eq⟩ := mem_map.mp (hEq ▸ mem_singleton_self _)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hy'Eq.symm)
        have hT : F.erase x = {y} := map_injective (linkInEmb τ) (by rw [hEq]; rfl)
        exact Or.inl (mem_biUnion.mpr ⟨τ, mem_univ τ, mem_map.mpr ⟨y, mem_filter.mpr
          ⟨hV τ F hF.1 (erase_subset x F hy'), by rw [← insert_erase hF.2, hT] at hF; exact hF.1⟩,
          rfl⟩⟩)
      · obtain ⟨_, _, hEq⟩ := mem_image.mp h2; exact absurd (singleton_injective hEq) Sum.inr_ne_inl
      · rcases h with h1 | h2
        · obtain ⟨_, _, hzτ'⟩ := mem_biUnion.mp h1; obtain ⟨y', hy', hEq⟩ := mem_map.mp hzτ'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hEq.symm); rw [mem_filter] at hy'
          have hyx : x ≠ y := fun hxy ↦ by subst hxy; have := (𝔅 τ).two_le_card hy'.2; simp at this
          exact Or.inl (mem_biUnion.mpr ⟨τ, mem_univ τ, mem_image.mpr ⟨{x, y}, mem_filter.mpr
            ⟨hy'.2, mem_insert_self x {y}⟩, by rw [erase_insert (notMem_singleton.mpr hyx)]; rfl⟩⟩)
        · obtain ⟨_, _, hEq⟩ := mem_map.mp h2; exact absurd hEq.symm Sum.inl_ne_inr
    · exact ⟨fun _ ↦ Or.inr (mem_map.mpr ⟨i, mem_univ i, rfl⟩),
        fun _ ↦ Or.inr (mem_image_of_mem _ (mem_univ i))⟩
  have hpdisjV : (Set.univ : Set (Fin t)).PairwiseDisjoint V₁ := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_map.mp h1; obtain ⟨_, _, hEq⟩ := mem_map.mp h2
      exact hne (Prod.mk.inj (Sum.inl.inj hEq)).1.symm
  have hdisjV : Disjoint ((univ : Finset (Fin t)).biUnion V₁) V₂ :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, hz1⟩ := mem_biUnion.mp h1; obtain ⟨_, _, rfl⟩ := mem_map.mp hz1
      obtain ⟨_, _, hEq⟩ := mem_map.mp h2; exact Sum.inl_ne_inr hEq.symm
  refine ⟨?_, ?_, ?_⟩
  · change #(insert ∅ _) = _; rw [card_insert_of_notMem hnot0, card_union_of_disjoint hdisj12,
      card_biUnion (by simpa using hpdisj), card_image_of_injective _ hinj_s, card_univ,
      Fintype.card_fin, sum_congr rfl fun τ _ ↦ show #(linkPiece 𝔅 f x τ) = (𝔅 τ).degree x from
        by rw [linkPiece, card_image_of_injOn (hinj_m τ), Mountain.degree_def]]; omega
  · change ∑ S ∈ insert ∅ _, _ = _; rw [sum_insert hnot0, sum_union hdisj12,
      sum_biUnion (by simpa using hpdisj), sum_image (fun _ _ _ _ h ↦ hinj_s h),
      sum_congr rfl fun τ _ ↦ show ∑ S ∈ linkPiece 𝔅 f x τ, (1 : ℝ) / ((#S : ℝ) + 1) =
        (𝔅 τ).weight x from by
          rw [linkPiece, sum_image (hinj_m τ), Mountain.weight_def]
          exact sum_congr rfl fun F hF ↦ by
            rw [card_map, ← card_erase_add_one (mem_filter.mp hF).2, Nat.cast_add, Nat.cast_one],
      mountainVertexWeight_def]; norm_num [sum_const, mul_one_div]; ring
  · rw [hverts, card_union_of_disjoint hdisjV, card_biUnion (by simpa using hpdisjV),
      mountainPairDeg_def]; simp only [V₁, V₂, card_map, card_univ, Fintype.card_fin]; omega
private lemma linkUnionComplex_layer_pred {α : Type*} [DecidableEq α] {d t : ℕ} [NeZero t]
    (hd : 4 ≤ d) (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α)
    (hcard : ∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F < d) :
    #((linkUnionComplex 𝔅 f x).edges.filter (#· = d - 1)) =
      #((𝔅 0).edges.filter (fun F ↦ x ∈ F ∧ #F = d)) := by
  have heq : (linkUnionComplex 𝔅 f x).edges.filter (#· = d - 1) = ((𝔅 0).edges.filter
      (fun F ↦ x ∈ F ∧ #F = d)).image (fun F ↦ (F.erase x).map (linkInEmb 0)) := by
    ext S; simp only [mem_filter, mem_image]; refine ⟨fun ⟨hS, hcS⟩ ↦ ?_, ?_⟩
    · change S ∈ insert ∅ _ at hS; rcases mem_insert.mp hS with rfl | hS; · simp at hcS; omega
      rcases mem_union.mp hS with h1 | h2
      · obtain ⟨τ, _, hSτ⟩ := mem_biUnion.mp h1; obtain ⟨F, hF, rfl⟩ := mem_image.mp hSτ
        rw [mem_filter] at hF; rw [card_map] at hcS; have := card_erase_add_one hF.2
        by_cases hτ0 : τ = 0; · subst hτ0; exact ⟨F, ⟨hF.1, hF.2, by omega⟩, rfl⟩
        · have := hcard τ hτ0 F hF.1; omega
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h2; simp at hcS; omega
    · rintro ⟨F, ⟨hF, hxF, hcF⟩, rfl⟩; have := card_erase_add_one hxF
      exact ⟨mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr ⟨0, mem_univ 0,
        mem_image_of_mem _ (mem_filter.mpr ⟨hF, hxF⟩)⟩)), by rw [card_map]; omega⟩
  rw [heq, card_image_of_injOn fun F₁ h₁ F₂ h₂ hEq ↦ by
    rw [mem_coe, mem_filter] at h₁ h₂
    exact injOn_erase_filter (𝔅 0).edges x (mem_coe.mpr (mem_filter.mpr ⟨h₁.1, h₁.2.1⟩))
      (mem_coe.mpr (mem_filter.mpr ⟨h₂.1, h₂.2.1⟩)) (map_injective (linkInEmb 0) hEq)]
private lemma card_linkUnionComplex_lt {α : Type*} [DecidableEq α] {d t : ℕ} [NeZero t]
    (hd : 2 ≤ d) (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α)
    (hcard0 : ∀ F ∈ (𝔅 0).edges, x ∈ F → #F ≤ d)
    (hcard : ∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F < d)
    {S : Finset (LinkV α t (f x))} (hS : S ∈ (linkUnionComplex 𝔅 f x).edges) : #S < d := by
  change S ∈ insert ∅ _ at hS; rcases mem_insert.mp hS with rfl | hS; · simp; omega
  rcases mem_union.mp hS with h1 | h2
  · obtain ⟨τ, _, hSτ⟩ := mem_biUnion.mp h1; obtain ⟨F, hF, rfl⟩ := mem_image.mp hSτ
    rw [mem_filter] at hF; rw [card_map]; have := card_erase_add_one hF.2
    by_cases hτ0 : τ = 0; · subst hτ0; have := hcard0 F hF.1 hF.2; omega
    · have := hcard τ hτ0 F hF.1; omega
  · obtain ⟨_, _, rfl⟩ := mem_image.mp h2; simp; omega
private lemma le_two_pow_sub_two_nat {d : ℕ} (hd : 4 ≤ d) : d ≤ 2 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => decide | succ k _ ih => rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.pow_succ']; omega
private lemma four_mul_le_two_pow {d : ℕ} (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by
  have := le_two_pow_sub_two_nat hd
  have : 4 * 2 ^ (d - 2) = 2 ^ d := by conv_rhs => rw [show d = 2 + (d - 2) by omega, Nat.pow_add]
  omega
private lemma card_powersetCard_pred_eq {α : Type*} {d : ℕ} (hd : 2 ≤ d)
    (V : Finset α) (hV : #V = d) : #(V.powersetCard (d - 1)) = d := by
  rw [card_powersetCard, hV, ← Nat.choose_symm (by omega : d - 1 ≤ d),
    show d - (d - 1) = 1 by omega, Nat.choose_one_right]
private lemma card_filter_lt_pred_le {α : Type*} [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (𝒜 : FinSimplicialComplex α) (hV : #𝒜.vertices = d) :
    #(𝒜.edges.filter (#· < d - 1)) ≤ 2 ^ d - 1 - d := by
  have hsub : 𝒜.edges.filter (#· < d - 1) ⊆
      (𝒜.vertices.powerset.erase 𝒜.vertices) \ 𝒜.vertices.powersetCard (d - 1) := fun S hS ↦ by
    obtain ⟨hS_mem, hlt⟩ := mem_filter.mp hS
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun hEq ↦ by rw [hEq, hV] at hlt; omega,
      mem_powerset.mpr (𝒜.subset_vertices_of_mem hS_mem)⟩,
      fun hc ↦ by have := (mem_powersetCard.mp hc).2; omega⟩
  have hsub_er : 𝒜.vertices.powersetCard (d - 1) ⊆ 𝒜.vertices.powerset.erase 𝒜.vertices :=
    fun S hS ↦ mem_erase.mpr ⟨fun hEq ↦ by
      have := (mem_powersetCard.mp hS).2; rw [hEq, hV] at this; omega,
      mem_powerset.mpr (mem_powersetCard.mp hS).1⟩
  exact (card_le_card hsub).trans_eq (by rw [card_sdiff_of_subset hsub_er,
    card_erase_of_mem (mem_powerset_self _), card_powerset, hV, card_powersetCard_pred_eq hd _ hV])
private lemma degree_le_two_pow_pair_sub_one {α : Type*} [DecidableEq α] {V : Finset α}
    {𝔅₀ : Mountain α} {x : α} (hV0 : ∀ F ∈ 𝔅₀.edges, F ⊆ V) :
    𝔅₀.degree x ≤ 2 ^ #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₀.edges)) - 1 := by
  set N := V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₀.edges)
  have hsub : (𝔅₀.edges.filter (x ∈ ·)).image (·.erase x) ⊆ N.powerset.erase ∅ := fun T hT ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hT; rw [mem_filter] at hF
    have h2 := 𝔅₀.two_le_card hF.1; have hc := card_erase_add_one hF.2
    have hFN := subset_insert_neighbors_of_mem hV0 hF.1 hF.2
    exact mem_erase.mpr ⟨(card_pos.mp (by omega)).ne_empty, mem_powerset.mpr fun y hy ↦
      (mem_insert.mp (hFN (erase_subset x F hy))).resolve_left (mem_erase.mp hy).1⟩
  rw [Mountain.degree_def, ← card_image_of_injOn (injOn_erase_filter _ x)]
  · exact (card_le_card hsub).trans_eq
      (by rw [card_erase_of_mem (empty_mem_powerset N), card_powerset])

private lemma pairDeg_concentration {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} {x : α} (hd : 4 ≤ d) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) (hx : x ∈ V) (hle : mountainPairDeg V 𝔅 f x ≤ d) :
    mountainPairDeg V 𝔅 f x = d ∧ f x = 0 ∧ (∀ τ : Fin t, τ ≠ 0 → (𝔅 τ).degree x = 0) ∧
      2 ^ d - m ≤ (𝔅 0).degree x ∧ #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 0).edges)) = d := by
  let n : Fin t ⊕ Fin (f x) → ℕ :=
    Sum.elim (fun τ ↦ #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 τ).edges))) (fun _ ↦ 1)
  have hsum_n : ∑ j : Fin t ⊕ Fin (f x), n j = mountainPairDeg V 𝔅 f x := by
    rw [Fintype.sum_sum_type, mountainPairDeg_def]; simp [n, add_comm]
  have hpow_n : 2 ^ d - d ≤ ∑ j : Fin t ⊕ Fin (f x), (2 ^ n j - 1) := by
    rw [Fintype.sum_sum_type]
    have hdeg_le : ∑ τ : Fin t, (𝔅 τ).degree x ≤ ∑ τ : Fin t, (2 ^ n (Sum.inl τ) - 1) :=
      sum_le_sum fun τ _ ↦ degree_le_two_pow_pair_sub_one (hvalid.1 τ)
    have hfx_sum : ∑ j : Fin (f x), (2 ^ n (Sum.inr j) - 1) = f x := by simp [n]
    have := hvalid.degree_ge hx; omega
  obtain ⟨τ₀ | i₀, -, hj₀_eq, hj₀_zero⟩ := exists_eq_of_sum_two_pow_sub_one_ge_finset
    ⟨Sum.inl 0, mem_univ _⟩ (by omega) (hsum_n ▸ hle) hpow_n
  · have hfx0 : f x = 0 := by
      by_contra hne0
      have := hj₀_zero (Sum.inr ⟨0, Nat.pos_of_ne_zero hne0⟩) (mem_univ _) Sum.inr_ne_inl
      simp [n] at this
    have hdeg_other : ∀ τ : Fin t, τ ≠ τ₀ → (𝔅 τ).degree x = 0 := fun τ hne ↦ by
      have hn0 := hj₀_zero (Sum.inl τ) (mem_univ _) (fun h ↦ hne (Sum.inl.inj h))
      have hle0 := degree_le_two_pow_pair_sub_one (x := x) (hvalid.1 τ)
      change (𝔅 τ).degree x ≤ 2 ^ n (Sum.inl τ) - 1 at hle0; rw [hn0] at hle0; omega
    have hdeg_τ₀ : 2 ^ d - m ≤ (𝔅 τ₀).degree x := by
      have hbase := hvalid.degree_ge hx
      rw [sum_eq_single τ₀ (fun τ _ ↦ hdeg_other τ) (fun h ↦ absurd (mem_univ _) h)] at hbase; omega
    have hmu_eq : mountainPairDeg V 𝔅 f x = d := by
      rw [← hsum_n]; exact (sum_eq_single (Sum.inl τ₀) (fun j _ hne ↦ hj₀_zero j (mem_univ j) hne)
        (fun h ↦ absurd (mem_univ _) h)).trans hj₀_eq
    have hτ₀_eq : τ₀ = 0 := by
      by_contra hτ₀_ne; have hdeg0 := hdeg_other 0 (Ne.symm hτ₀_ne)
      have hno0 : ∀ F ∈ (𝔅 0).edges, x ∉ F := fun F hF hxF ↦ by
        have : 0 < (𝔅 0).degree x := card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, hxF⟩⟩; omega
      obtain ⟨_, _, h𝒜_verts⟩ := linkUnionComplex_spec 𝔅 f x hvalid.1
      set 𝒜 := linkUnionComplex 𝔅 f x
      have hfilt_all : 𝒜.edges.filter (#· < d - 1) = 𝒜.edges := filter_eq_self.mpr fun S hS ↦ by
        have := card_linkUnionComplex_lt (by omega) 𝔅 f x (fun F hF hxF ↦ absurd hxF (hno0 F hF))
          hvalid.2.2 hS
        have hne : #S ≠ d - 1 := fun hc ↦ by
          have hpos : 0 < #(𝒜.edges.filter (#· = d - 1)) :=
            card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hc⟩⟩
          rw [linkUnionComplex_layer_pred hd 𝔅 f x hvalid.2.2] at hpos; obtain ⟨F, hF⟩ :=
            card_pos.mp hpos; exact hno0 F (mem_filter.mp hF).1 (mem_filter.mp hF).2.1
        omega
      have := hfilt_all ▸ card_filter_lt_pred_le (by omega) 𝒜 (h𝒜_verts.trans hmu_eq)
      have := four_mul_le_two_pow hd; have := hvalid.degree_ge hx; omega
    subst hτ₀_eq; exact ⟨hmu_eq, hfx0, hdeg_other, hdeg_τ₀, hj₀_eq⟩
  · simp [n] at hj₀_eq; omega

/-- For `4 ≤ d`, `m ≤ d`, and any valid mountain tuple `(V, 𝔅, f)`, every vertex `x ∈ V` satisfies
`d ≤ mountainPairDeg V 𝔅 f x`. -/
theorem d_le_mountainPairDeg {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t] {V : Finset α}
    {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hd : 4 ≤ d) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) {x : α} (hx : x ∈ V) :
    d ≤ mountainPairDeg V 𝔅 f x := by
  by_contra hlt; have := (pairDeg_concentration hd hmd hvalid hx (by omega)).1; omega

/-- If `x ∈ V` satisfies `mountainPairDeg V 𝔅 f x = d` (`4 ≤ d`, `m ≤ d`), then `f x = 0`, every
secondary mountain `𝔅 τ` (`τ ≠ 0`) has `(𝔅 τ).degree x = 0`, `2 ^ d - m ≤ (𝔅 0).degree x`, and `x`
lies in exactly `d` pair edges of `𝔅 0` inside `V`. -/
theorem eq_zero_and_degree_ge_of_mountainPairDeg_eq {α : Type*} [DecidableEq α] {d m t : ℕ}
    [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hd : 4 ≤ d) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) {x : α} (hx : x ∈ V)
    (hmu : mountainPairDeg V 𝔅 f x = d) :
    f x = 0 ∧ (∀ τ : Fin t, τ ≠ 0 → (𝔅 τ).degree x = 0) ∧ 2 ^ d - m ≤ (𝔅 0).degree x ∧
      #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ (𝔅 0).edges)) = d :=
  (pairDeg_concentration hd hmd hvalid hx hmu.le).2

/-- If `x ∈ V` satisfies `mountainPairDeg V 𝔅 f x = d` and all edges of `𝔅 0` have cardinality at
most `d` (`4 ≤ d`, `m ≤ d`), then there exist `r ≤ s ≤ m - 2` with `2 ^ r ≤ m - 1` and `#((𝔅 0)`
`d`-edges through `x) = d - s` giving both refined and coarse lower bounds on `k(x)`. -/
theorem exists_weight_ge_of_mountainPairDeg_eq {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hd : 4 ≤ d) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) (hcard0 : ∀ F ∈ (𝔅 0).edges, #F ≤ d)
    {x : α} (hx : x ∈ V) (hmu : mountainPairDeg V 𝔅 f x = d) :
    ∃ r s : ℕ, r ≤ s ∧ s ≤ m - 2 ∧ 2 ^ r ≤ m - 1 ∧
      #((𝔅 0).edges.filter (fun F ↦ x ∈ F ∧ #F = d)) = d - s ∧
      ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) -
          ((s : ℝ) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ))) ≤
        mountainVertexWeight 𝔅 f x ∧ ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) -
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / (4 * (d : ℝ)) ≤ mountainVertexWeight 𝔅 f x := by
  set 𝒜 := linkUnionComplex 𝔅 f x
  obtain ⟨h𝒜_edges, h𝒜_sum, h𝒜_verts⟩ := linkUnionComplex_spec 𝔅 f x hvalid.1
  have hlayer_eq := linkUnionComplex_layer_pred hd 𝔅 f x hvalid.2.2
  have hV_eq : #𝒜.vertices = d := h𝒜_verts.trans hmu
  have hcard_ge : 2 ^ d - m + 1 ≤ #𝒜.edges := by
    change _ ≤ #(linkUnionComplex 𝔅 f x).edges; rw [h𝒜_edges]; have := hvalid.degree_ge hx; omega
  have hlow_le := card_filter_lt_pred_le (by omega) 𝒜 hV_eq
  have hsplit_e : 𝒜.edges.filter (fun S ↦ ¬ #S = d - 1) = 𝒜.edges.filter (#· < d - 1) :=
    filter_congr fun S hS ↦ by
      have := card_linkUnionComplex_lt (by omega) 𝔅 f x (fun F hF _ ↦ hcard0 F hF) hvalid.2.2 hS
      omega
  have hp_e := card_filter_add_card_filter_not (s := 𝒜.edges) (p := (#· = d - 1))
  have hk_le_d : #(𝒜.edges.filter (#· = d - 1)) ≤ d := (card_le_card fun S hS ↦ mem_powersetCard.mpr
    ⟨𝒜.subset_vertices_of_mem (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩).trans_eq
      (card_powersetCard_pred_eq (by omega) 𝒜.vertices hV_eq)
  set s := d - #(𝒜.edges.filter (#· = d - 1))
  have hk_eq : #(𝒜.edges.filter (#· = d - 1)) = d - s := by omega
  have hs_le_m : s + 2 ≤ m := by have := four_mul_le_two_pow hd; rw [hsplit_e] at hp_e; omega
  obtain ⟨r, hrs, h2r, hloc⟩ :=
    sum_inv_card_add_one_ge_of_card_vertices_eq (s := s) (by omega) hs_le_m 𝒜 hV_eq hcard_ge hk_eq
  rw [h𝒜_sum] at hloc; refine ⟨r, s, hrs, by omega, h2r, hlayer_eq.symm.trans hk_eq, hloc, ?_⟩
  have hr_le_d3 : r + 3 ≤ d := by
    by_contra hgt; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : d - 2 ≤ r)
    have := le_two_pow_sub_two_nat hd; omega
  have hm_sub : (0 : ℝ) ≤ (m : ℝ) - 2 - (s : ℝ) := by
    linarith [show (s : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast hs_le_m]
  have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
  have := div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by norm_num : (0 : ℝ) < 4) hd_r
  have := div_le_div_of_nonneg_left hm_sub (by norm_num : (0 : ℝ) < 4)
    (by linarith [show (r : ℝ) + 3 ≤ (d : ℝ) by exact_mod_cast hr_le_d3] : (4 : ℝ) ≤ d + 1 - r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hdiff : ((m : ℝ) - 2) / ((d : ℝ) + 1) + ((d : ℝ) - 2) * ((d : ℝ) - 3) / (4 * (d : ℝ)) -
      ((m : ℝ) - 2) / 4 = ((d : ℝ) - 3) * (((d : ℝ) - (m : ℝ)) * (d : ℝ) + ((d : ℝ) - 2)) /
        (4 * (d : ℝ) * ((d : ℝ) + 1)) := by field_simp; ring
  have hq : (0 : ℝ) ≤ ((d : ℝ) - 3) * (((d : ℝ) - (m : ℝ)) * (d : ℝ) + ((d : ℝ) - 2)) /
      (4 * (d : ℝ) * ((d : ℝ) + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  have hid : ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) - ((m : ℝ) - 2) / ((d : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) := by field_simp; ring
  linarith

/-- If `x ∈ V` satisfies `d + 1 ≤ mountainPairDeg V 𝔅 f x` (`3 ≤ m ≤ d`), then
`(2 ^ (d + 1) - m) / (d + 1) ≤ mountainVertexWeight 𝔅 f x`. -/
theorem mountainVertexWeight_ge_of_lt_mountainPairDeg {α : Type*} [DecidableEq α] {d m t : ℕ}
    [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hm : 3 ≤ m) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) {x : α} (hx : x ∈ V)
    (hmu : d + 1 ≤ mountainPairDeg V 𝔅 f x) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ mountainVertexWeight 𝔅 f x := by
  obtain ⟨h𝒜_edges, h𝒜_sum, h𝒜_verts⟩ := linkUnionComplex_spec 𝔅 f x hvalid.1
  exact h𝒜_sum ▸ sum_inv_card_add_one_ge_of_card_vertices_gt hm hmd (linkUnionComplex 𝔅 f x)
    (h𝒜_verts.symm ▸ hmu) (by rw [h𝒜_edges]; have := hvalid.degree_ge hx; omega)

/-- If `x ∈ V` satisfies `d + 1 ≤ mountainPairDeg V 𝔅 f x`, `s ≤ m - 2`, and `x` lies in `d - s - 1`
edges of `𝔅 0` of cardinality `d` (`4 ≤ d`, `3 ≤ m ≤ d`), then there exists `r ≤ s + 1` with
`2 ^ r ≤ m` satisfying the refined lower bound on `mountainVertexWeight 𝔅 f x`. -/
theorem exists_mountainVertexWeight_ge_of_lt_mountainPairDeg {α : Type*} [DecidableEq α]
    {d m s t : ℕ} [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d) (hs : s ≤ m - 2)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) {x : α} (hx : x ∈ V)
    (hmu : d + 1 ≤ mountainPairDeg V 𝔅 f x)
    (hlayer : #((𝔅 0).edges.filter (fun F ↦ x ∈ F ∧ #F = d)) = d - s - 1) :
    ∃ r : ℕ, r ≤ s + 1 ∧ 2 ^ r ≤ m ∧ ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) -
        (((s : ℝ) + 1) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2) ≤
      mountainVertexWeight 𝔅 f x := by
  obtain ⟨h𝒜_edges, h𝒜_sum, h𝒜_verts⟩ := linkUnionComplex_spec 𝔅 f x hvalid.1
  exact h𝒜_sum ▸ exists_sum_inv_card_add_one_ge_of_card_vertices_gt hm hmd hs
    (linkUnionComplex 𝔅 f x) (h𝒜_verts.symm ▸ hmu)
    (by rw [h𝒜_edges]; have := hvalid.degree_ge hx; omega)
    ((linkUnionComplex_layer_pred hd 𝔅 f x hvalid.2.2).trans hlayer)

private def restrictMountain {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (K : Finset α) :
    Mountain α where
  edges := K.powerset ∩ 𝔅₁.edges; two_le_card _ h := 𝔅₁.two_le_card (mem_inter.mp h).2
  down_closed _ _ hF hsub h2 := mem_inter.mpr
    ⟨mem_powerset.mpr (hsub.trans (mem_powerset.mp (mem_inter.mp hF).1)),
      𝔅₁.down_closed (mem_inter.mp hF).2 hsub h2⟩

/-- For any conglomerate `K` (`4 ≤ d`, `1 ≤ m ≤ d`) and vertex `x ∈ K`, the edge weights of `𝔅₁`
inside `K` at `x` satisfy `(2 ^ (d + 1) - 1) / (d + 1) - (2 * d - 2) / 3 ≤ 1 + ∑ 1 / |F|`. -/
theorem IsConglomerate.one_add_sum_inv_card_ge {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K : Finset α} (hd : 4 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hK : IsConglomerate d m V 𝔅₁ K) {x : α} (hx : x ∈ K) :
    ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) - (2 * (d : ℝ) - 2) / 3 ≤
      1 + ∑ F ∈ (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges, (1 : ℝ) / (#F : ℝ) := by
  let 𝔅_K := restrictMountain 𝔅₁ K
  have hfilt : 𝔅_K.edges.filter (x ∈ ·) = (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges := by
    ext F; simp only [𝔅_K, restrictMountain, mem_filter, mem_inter]; tauto
  have hcard_link : 2 ^ d - 2 * d + 2 ≤ #(𝔅_K.link x).edges := by
    rw [𝔅_K.card_edges_link, Mountain.degree_def, hfilt]
    have := hK.card_filter_mem_inter_ge hm hx; have := four_mul_le_two_pow hd; omega
  have hsum := sum_inv_card_add_one_ge_simple hd (𝔅_K.link x) hcard_link
  rwa [𝔅_K.sum_link_eq_weight x, Mountain.weight_def, hfilt] at hsum

private lemma one_add_weight_zero_le_mountainVertexWeight {α : Type*} [DecidableEq α] {t : ℕ}
    [NeZero t] (𝔅 : Fin t → Mountain α) (f : α → ℕ) (x : α) :
    1 + (𝔅 0).weight x ≤ mountainVertexWeight 𝔅 f x := by
  rw [mountainVertexWeight_def]; have h0 := single_le_sum (f := fun τ : Fin t ↦ (𝔅 τ).weight x)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) (mem_univ 0)
  linarith [show (0 : ℝ) ≤ (f x : ℝ) / 2 by positivity]

/-- If `K` is a conglomerate, `D ∈ (𝔅 0).edges` has `#D = d` and `¬ D ⊆ K`, then every vertex
`x ∈ D ∩ K` satisfies `(2 ^ (d + 1) - 1) / (d + 1) + 1 / 2 ≤ mountainVertexWeight 𝔅 f x`. -/
theorem IsConglomerate.mountainVertexWeight_ge_of_mem_inter {α : Type*} [DecidableEq α]
    {d m t : ℕ} [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} {K D : Finset α}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hmax3 : ∀ M ∈ (𝔅 0).edges, (∀ F ∈ (𝔅 0).edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V (𝔅 0) K) (hD : D ∈ (𝔅 0).edges) (hDcard : #D = d) (hnot : ¬ D ⊆ K)
    {x : α} (hx : x ∈ D ∩ K) :
    ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) + 1 / 2 ≤ mountainVertexWeight 𝔅 f x := by
  obtain ⟨hxD, hxK⟩ := mem_inter.mp hx
  have h3_sdiff : 3 ≤ #(D \ K) := hK.three_le_card_sdiff hd hm hmd hmax3 hD hDcard hnot
  set ℰ_in := (K.powerset.filter (x ∈ ·)) ∩ (𝔅 0).edges
  set ℰ_out₂ := (D \ K).image (fun u ↦ ({x, u} : Finset α))
  set P₃ := (D.erase x).powersetCard 2 \ ((D ∩ K).erase x).powersetCard 2
  set ℰ_out₃ := P₃.image (insert x)
  have hcard_out₂ : ∀ A ∈ ℰ_out₂, #A = 2 ∧ ¬ A ⊆ K ∧ A ∈ (𝔅 0).edges ∧ x ∈ A := fun A hA ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hA; obtain ⟨huD, huK⟩ := mem_sdiff.mp hu
    have hc2 : #({x, u} : Finset α) = 2 := card_pair fun hEq ↦ huK (hEq ▸ hxK)
    exact ⟨hc2, fun hsub ↦ huK (hsub (mem_insert_of_mem (mem_singleton_self u))),
      (𝔅 0).down_closed hD (fun v hv ↦ (mem_insert.mp hv).elim (· ▸ hxD)
        fun h ↦ (mem_singleton.mp h) ▸ huD) hc2.ge, mem_insert_self x {u}⟩
  have hcard_out₃ : ∀ A ∈ ℰ_out₃, #A = 3 ∧ ¬ A ⊆ K ∧ A ∈ (𝔅 0).edges ∧ x ∈ A := fun A hA ↦ by
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hA; obtain ⟨hPD, hnotPK⟩ := mem_sdiff.mp hP
    obtain ⟨hPsub, hcP⟩ := mem_powersetCard.mp hPD; have hxP : x ∉ P := fun h ↦
      notMem_erase x D (hPsub h)
    exact ⟨by rw [card_insert_of_notMem hxP, hcP], fun hsubK ↦ hnotPK
      (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_inter (hPsub.trans (erase_subset x D))
        ((subset_insert x P).trans hsubK), hxP⟩, hcP⟩),
      (𝔅 0).down_closed hD (insert_subset hxD (hPsub.trans (erase_subset x D)))
        (by rw [card_insert_of_notMem hxP, hcP]; omega), mem_insert_self x P⟩
  have hd_23 : Disjoint ℰ_out₂ ℰ_out₃ := disjoint_left.mpr fun A h2 h3 ↦ by
    have := (hcard_out₂ A h2).1; have := (hcard_out₃ A h3).1; omega
  have hd_in_out : Disjoint ℰ_in (ℰ_out₂ ∪ ℰ_out₃) := disjoint_right.mpr fun A hout hin ↦ by
    have hAK := mem_powerset.mp (mem_filter.mp (mem_inter.mp hin).1).1
    exact (mem_union.mp hout).elim (fun h2 ↦ (hcard_out₂ A h2).2.1 hAK)
      (fun h3 ↦ (hcard_out₃ A h3).2.1 hAK)
  have hall_sub : ℰ_in ∪ (ℰ_out₂ ∪ ℰ_out₃) ⊆ (𝔅 0).edges.filter (x ∈ ·) := fun A hA ↦
    (mem_union.mp hA).elim (fun hin ↦ mem_filter.mpr
      ⟨(mem_inter.mp hin).2, (mem_filter.mp (mem_inter.mp hin).1).2⟩) fun hout ↦
      (mem_union.mp hout).elim (fun h2 ↦ mem_filter.mpr (hcard_out₂ A h2).2.2)
        (fun h3 ↦ mem_filter.mpr (hcard_out₃ A h3).2.2)
  have hinj₂ : Set.InjOn (fun u : α ↦ ({x, u} : Finset α)) ↑(D \ K) := fun u₁ h₁ u₂ h₂ hEq ↦ by
    rw [mem_coe, mem_sdiff] at h₁ h₂
    have hEr := congrArg (·.erase x) (show ({x, u₁} : Finset α) = {x, u₂} from hEq)
    rw [erase_insert (notMem_singleton.mpr fun h : x = u₁ ↦ h₁.2 (h ▸ hxK)),
      erase_insert (notMem_singleton.mpr fun h : x = u₂ ↦ h₂.2 (h ▸ hxK))] at hEr
    exact singleton_injective hEr
  have hinj₃ : Set.InjOn (insert x) (P₃ : Set (Finset α)) := fun P₁ h₁ P₂ h₂ hEq ↦ by
    rw [mem_coe, mem_sdiff, mem_powersetCard] at h₁ h₂
    have hEr := congrArg (·.erase x) (show insert x P₁ = insert x P₂ from hEq)
    rwa [erase_insert (fun h ↦ notMem_erase x D (h₁.1.1 h)),
      erase_insert (fun h ↦ notMem_erase x D (h₂.1.1 h))] at hEr
  have hsum₂ : (3 : ℝ) / 2 ≤ ∑ A ∈ ℰ_out₂, (1 : ℝ) / (#A : ℝ) := by
    rw [sum_congr rfl fun A hA ↦ by rw [(hcard_out₂ A hA).1], sum_const,
      card_image_of_injOn hinj₂, nsmul_eq_mul]; push_cast
    linarith [show (3 : ℝ) ≤ (#(D \ K) : ℝ) by exact_mod_cast h3_sdiff]
  have hP₃_ge : 2 * d - 5 ≤ #P₃ := by
    rw [card_sdiff_of_subset (powersetCard_mono (erase_subset_erase x inter_subset_left)),
      card_powersetCard, card_powersetCard, card_erase_of_mem hxD, hDcard, card_erase_of_mem hx]
    have := card_inter_add_card_sdiff D K
    have hch_le : (#(D ∩ K) - 1).choose 2 ≤ (d - 4).choose 2 := Nat.choose_le_choose 2 (by omega)
    rcases eq_or_lt_of_le hd with rfl | hd5; · norm_num at hch_le ⊢; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hd5 : 5 ≤ d)
    have hc : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n ↦ by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have h1 : (5 + j - 1).choose 2 = (5 + j - 4).choose 2 + (3 * j + 6) := by
      rw [show 5 + j - 1 = j + 4 by omega, show 5 + j - 4 = j + 1 by omega,
        hc (j + 3), hc (j + 2), hc (j + 1)]; ring
    change 2 * (5 + j) - 5 ≤ (5 + j - 1).choose 2 - (#(D ∩ K) - 1).choose 2
    rw [show Nat.succ 4 + j = 5 + j by omega] at hch_le; omega
  have hsum₃ : (2 * (d : ℝ) - 5) / 3 ≤ ∑ A ∈ ℰ_out₃, (1 : ℝ) / (#A : ℝ) := by
    rw [sum_congr rfl fun A hA ↦ by rw [(hcard_out₃ A hA).1], sum_const,
      card_image_of_injOn hinj₃, nsmul_eq_mul]
    have h1 : ((2 * d - 5 : ℕ) : ℝ) ≤ (#P₃ : ℝ) := by exact_mod_cast hP₃_ge
    rw [Nat.cast_sub (by omega : 5 ≤ 2 * d)] at h1; push_cast at h1 ⊢; linarith
  have hin_ge := hK.one_add_sum_inv_card_ge hd (by omega) hmd hxK
  have hw_ge : ∑ A ∈ ℰ_in, (1 : ℝ) / (#A : ℝ) + ∑ A ∈ ℰ_out₂, (1 : ℝ) / (#A : ℝ) +
      ∑ A ∈ ℰ_out₃, (1 : ℝ) / (#A : ℝ) ≤ (𝔅 0).weight x := by
    rw [add_assoc, ← sum_union hd_23, ← sum_union hd_in_out, Mountain.weight_def]
    exact sum_le_sum_of_subset_of_nonneg hall_sub (fun _ _ _ ↦ by positivity)
  linarith [one_add_weight_zero_le_mountainVertexWeight 𝔅 f x]

private lemma sum_mountainVertexWeight_ge_no_d_pair {α : Type*} [DecidableEq α] {d m t : ℕ}
    [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} {K Q : Finset α} (hd : 4 ≤ d)
    (hm : 3 ≤ m) (hmd : m ≤ d) (hvalid : IsMountainTupleValid d m V 𝔅 f)
    (hmax3 : ∀ M ∈ (𝔅 0).edges, (∀ F ∈ (𝔅 0).edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V (𝔅 0) K) (hcard0 : ∀ F ∈ (𝔅 0).edges, #F ≤ d)
    (hinj_er : Set.InjOn (K.erase ·) (K : Set α))
    (himg_in : (K \ Q).image (K.erase ·) = K.powersetCard d ∩ (𝔅 0).edges)
    (hQ_sub_K : Q ⊆ K) (hpart_K : #Q + #(K \ Q) = d + 1)
    (hmu_KQ : ∀ x ∈ K \ Q, d + 1 ≤ mountainPairDeg V 𝔅 f x) :
    (2 : ℝ) ^ (d + 1) - (m : ℝ) ≤ ∑ x ∈ K, mountainVertexWeight 𝔅 f x := by
  by_cases hall_avg :
      ∀ z ∈ K, ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ mountainVertexWeight 𝔅 f z
  · have hsum := sum_le_sum hall_avg; rw [sum_const, hK.card_eq, nsmul_eq_mul] at hsum
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have := mul_div_cancel₀ ((2 : ℝ) ^ (d + 1) - (m : ℝ)) hd1_pos.ne'; push_cast at hsum; linarith
  push Not at hall_avg; obtain ⟨z₀, hz₀K, hz₀_lt⟩ := hall_avg
  have hz₀_mu : mountainPairDeg V 𝔅 f z₀ = d := by
    have := d_le_mountainPairDeg hd hmd hvalid (hK.subset hz₀K); by_contra hne
    exact not_le.mpr hz₀_lt
      (mountainVertexWeight_ge_of_lt_mountainPairDeg hm hmd hvalid (hK.subset hz₀K) (by omega))
  have hz₀Q : z₀ ∈ Q := by by_contra hnotQ; have := hmu_KQ z₀ (mem_sdiff.mpr ⟨hz₀K, hnotQ⟩); omega
  have hQ_pos : 1 ≤ #Q := card_pos.mpr ⟨z₀, hz₀Q⟩; set s := #Q - 1
  have hKQ_ge : d - m + 2 ≤ #(K \ Q) := by
    have := hK.card_powersetCard_inter_ge hd hmd hcard0
    rwa [← himg_in, card_image_of_injOn (hinj_er.mono sdiff_subset)] at this
  have hs_le : s ≤ m - 2 := by omega
  set r' := maxExpBound s (m - 1); set r := maxExpBound (s + 1) m
  let c₂ : ℝ := ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1)
  let A_val : ℝ := (s : ℝ) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r' : ℝ))
  let B_val : ℝ :=
    ((s : ℝ) + 1) / (d : ℝ) + ((m : ℝ) - 2 - (s : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2
  have hr'_le := maxExpBound_le_left s (m - 1); have hr_le := maxExpBound_le_left (s + 1) m
  have hm_sub : (0 : ℝ) ≤ (m : ℝ) - 2 - (s : ℝ) := by
    linarith [show (s : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast (by omega : s + 2 ≤ m)]
  have hden'_pos : (0 : ℝ) < (d : ℝ) + 1 - (r' : ℝ) := by
    linarith [show (r' : ℝ) ≤ (d : ℝ) by exact_mod_cast (by omega : r' ≤ d)]
  have hden_pos : (0 : ℝ) < (d : ℝ) + 1 - (r : ℝ) := by
    linarith [show (r : ℝ) ≤ (d : ℝ) by exact_mod_cast (by omega : r ≤ d)]
  have hd_count_inside : ∀ x ∈ K, (∀ D ∈ (𝔅 0).edges, x ∈ D → #D = d → D ⊆ K) →
      #((𝔅 0).edges.filter (fun D ↦ x ∈ D ∧ #D = d)) = if x ∈ Q then d - s else d - s - 1 :=
    fun x hxK hall_in ↦ by
      have hfilt_eq : (𝔅 0).edges.filter (fun D ↦ x ∈ D ∧ #D = d) =
          ((K \ Q).filter (· ≠ x)).image (K.erase ·) := by
        ext D; simp only [mem_filter, mem_image]; refine ⟨fun ⟨hDB, hxD, hcD⟩ ↦ ?_, ?_⟩
        · obtain ⟨y, hyKQ, rfl⟩ := mem_image.mp (himg_in.symm ▸
            mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hall_in D hDB hxD hcD, hcD⟩, hDB⟩)
          exact ⟨y, ⟨hyKQ, (mem_erase.mp hxD).1.symm⟩, rfl⟩
        · rintro ⟨y, ⟨hyKQ, hyx⟩, rfl⟩
          obtain ⟨hcd, hB⟩ := mem_inter.mp (himg_in ▸ mem_image_of_mem _ hyKQ)
          exact ⟨hB, mem_erase.mpr ⟨hyx.symm, hxK⟩, (mem_powersetCard.mp hcd).2⟩
      rw [hfilt_eq, card_image_of_injOn (hinj_er.mono ((filter_subset _ _).trans sdiff_subset))]
      split_ifs with hxQ
      · have heq : (K \ Q).filter (· ≠ x) = K \ Q :=
          filter_eq_self.mpr fun y hy hEq ↦ (mem_sdiff.mp hy).2 (hEq ▸ hxQ)
        rw [heq]; omega
      · have hf : (K \ Q).filter (· ≠ x) = (K \ Q).erase x := by ext y; simp [mem_erase, and_comm]
        rw [hf, card_erase_of_mem (mem_sdiff.mpr ⟨hxK, hxQ⟩)]; omega
  have hbd_out : ∀ {x : α}, x ∈ K → (∃ D ∈ (𝔅 0).edges, x ∈ D ∧ #D = d ∧ ¬ D ⊆ K) →
      c₂ + 1 / 2 ≤ mountainVertexWeight 𝔅 f x := fun {x} hxK ⟨D, hDB, hxD, hcD, hnotDK⟩ ↦ by
    have hbig := hK.mountainVertexWeight_ge_of_mem_inter (f := f) hd hm hmd hmax3 hDB hcD
      hnotDK (mem_inter.mpr ⟨hxD, hxK⟩)
    dsimp [c₂]; linarith [div_le_div_of_nonneg_right (by linarith : (2 : ℝ) ^ (d + 1) - 2 ≤
      (2 : ℝ) ^ (d + 1) - 1) (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
  have hgt_step : ∀ {x : α} (s' : ℕ), x ∈ K → s' ≤ s → d + 1 ≤ mountainPairDeg V 𝔅 f x →
      #((𝔅 0).edges.filter (fun D ↦ x ∈ D ∧ #D = d)) = d - s' - 1 → c₂ -
        (((s' : ℝ) + 1) / (d : ℝ) + ((m : ℝ) - 2 - (s' : ℝ)) / ((d : ℝ) + 1 - (r : ℝ)) - 1 / 2) ≤
        mountainVertexWeight 𝔅 f x := fun {x} s' hxK hs' hmu hcnt ↦ by
    obtain ⟨r₁, _, h2r₁, hloc₁⟩ := exists_mountainVertexWeight_ge_of_lt_mountainPairDeg
      hd hm hmd (hs'.trans hs_le) hvalid (hK.subset hxK) hmu hcnt
    have hr₁_le_r : r₁ ≤ r := maxExpBound_le_of_le (by omega) (by omega) h2r₁
    have hm_sub' : (0 : ℝ) ≤ (m : ℝ) - 2 - (s' : ℝ) := by
      linarith [show (s' : ℝ) ≤ (s : ℝ) by exact_mod_cast hs']
    have hmono := div_le_div_of_nonneg_left hm_sub' hden_pos (by
      linarith [show (r₁ : ℝ) ≤ (r : ℝ) by exact_mod_cast hr₁_le_r] : (d : ℝ) + 1 - r ≤ d + 1 - r₁)
    dsimp [c₂]; linarith
  have hQ_bound : ∀ x ∈ Q, c₂ - A_val ≤ mountainVertexWeight 𝔅 f x := fun x hxQ ↦ by
    have hxK : x ∈ K := hQ_sub_K hxQ
    by_cases hexD : ∃ D ∈ (𝔅 0).edges, x ∈ D ∧ #D = d ∧ ¬ D ⊆ K
    · have : (0 : ℝ) ≤ A_val := by dsimp [A_val]; positivity
      linarith [hbd_out hxK hexD]
    push Not at hexD; have hcnt := hd_count_inside x hxK hexD; simp only [hxQ, ↓reduceIte] at hcnt
    rcases eq_or_lt_of_le (d_le_mountainPairDeg hd hmd hvalid (hK.subset hxK)) with hmu | hmu
    · obtain ⟨r₁, s₁, hr₁s₁, _, h2r₁, hcnt₁, hloc₁, _⟩ :=
        exists_weight_ge_of_mountainPairDeg_eq hd hmd hvalid hcard0 (hK.subset hxK) hmu.symm
      obtain rfl : s₁ = s := by omega
      have hr₁_le : r₁ ≤ r' := maxExpBound_le_of_le (by omega) hr₁s₁ h2r₁
      have hmono := div_le_div_of_nonneg_left hm_sub hden'_pos (by
        linarith [show (r₁ : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr₁_le] :
          (d : ℝ) + 1 - r' ≤ d + 1 - r₁)
      dsimp [c₂, A_val]; linarith
    · have hxz₀ : x ≠ z₀ := fun hEq ↦ by subst hEq; omega
      have hQ2 : 2 ≤ #Q := (card_pair hxz₀).symm ▸ card_le_card (fun u hu ↦
        (mem_insert.mp hu).elim (· ▸ hxQ) (fun h ↦ mem_singleton.mp h ▸ hz₀Q))
      have hloc₁ := hgt_step (s - 1) hxK (by omega) hmu (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one,
        show ((s : ℝ) - 1 + 1) / (d : ℝ) = (s : ℝ) / (d : ℝ) by ring,
        show (m : ℝ) - 2 - ((s : ℝ) - 1) = (m : ℝ) - 1 - (s : ℝ) by ring] at hloc₁
      have hdmq1 := dmqrr_first hm hmd hs_le; dsimp [A_val, r', r] at hdmq1 ⊢; linarith
  have hKQ_bound : ∀ x ∈ K \ Q, c₂ - B_val ≤ mountainVertexWeight 𝔅 f x := fun x hxKQ ↦ by
    obtain ⟨hxK, hxnotQ⟩ := mem_sdiff.mp hxKQ
    by_cases hexD : ∃ D ∈ (𝔅 0).edges, x ∈ D ∧ #D = d ∧ ¬ D ⊆ K
    · have : -(1 / 2 : ℝ) ≤ B_val := by
        have := add_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1) (Nat.cast_nonneg d))
          (div_nonneg hm_sub hden_pos.le)
        dsimp [B_val]; linarith
      linarith [hbd_out hxK hexD]
    push Not at hexD; have hcnt := hd_count_inside x hxK hexD
    simp only [hxnotQ, ↓reduceIte] at hcnt; exact hgt_step s hxK le_rfl (hmu_KQ x hxKQ) hcnt
  have hsumQ := sum_le_sum hQ_bound; have hsumKQ := sum_le_sum hKQ_bound
  rw [sum_const, show #Q = s + 1 by omega, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsumQ
  rw [sum_const, show #(K \ Q) = d - s by omega,
    nsmul_eq_mul, Nat.cast_sub (by omega : s ≤ d)] at hsumKQ
  have hsplit_sum : ∑ x ∈ K, mountainVertexWeight 𝔅 f x =
      (∑ x ∈ Q, mountainVertexWeight 𝔅 f x) + ∑ x ∈ K \ Q, mountainVertexWeight 𝔅 f x := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hQ_sub_K]
  have hdmq2 := dmqrr_second hm hmd hs_le; dsimp [A_val, B_val, r', r] at hsumQ hsumKQ hdmq2
  have htot_base : ((s : ℝ) + 1) * c₂ + ((d : ℝ) - s) * c₂ = (2 : ℝ) ^ (d + 1) - 2 := by
    dsimp [c₂]; have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    field_simp; ring
  linarith

/-- Every `(d, m)`-conglomerate `K` (`4 ≤ d`, `3 ≤ m ≤ d`) in a valid mountain tuple satisfying the
inclusion-maximal low-degree condition satisfies
`(2 ^ (d + 1) - m) ≤ ∑_{x ∈ K} mountainVertexWeight 𝔅 f x`. -/
theorem IsConglomerate.sum_mountainVertexWeight_ge {α : Type*} [DecidableEq α]
    {d m t : ℕ} [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} {K : Finset α}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d) (hvalid : IsMountainTupleValid d m V 𝔅 f)
    (hmax3 : ∀ M ∈ (𝔅 0).edges, (∀ F ∈ (𝔅 0).edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V (𝔅 0) K) :
    (2 : ℝ) ^ (d + 1) - (m : ℝ) ≤ ∑ x ∈ K, mountainVertexWeight 𝔅 f x := by
  have hcard0 : ∀ F ∈ (𝔅 0).edges, #F ≤ d :=
    fun _ hF ↦ (𝔅 0).card_le_of_three_le_filter_degree_le hm hmax3 hF
  set Q := K.filter (fun x ↦ K.erase x ∉ (𝔅 0).edges)
  have hpow_d_eq : K.powersetCard d = K.image (K.erase ·) := by
    ext D; simp only [mem_powersetCard, mem_image]; refine ⟨fun ⟨hDK, hcD⟩ ↦ ?_, ?_⟩
    · obtain ⟨y, hy_eq⟩ := card_eq_one.mp
        (by rw [card_sdiff_of_subset hDK, hK.card_eq, hcD]; omega : #(K \ D) = 1)
      obtain ⟨hyK, hyD⟩ := mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)
      refine ⟨y, hyK, (eq_of_subset_of_card_le (subset_erase.mpr ⟨hDK, hyD⟩) ?_).symm⟩
      rw [card_erase_of_mem hyK, hK.card_eq, Nat.add_sub_cancel, hcD]
    · rintro ⟨y, hyK, rfl⟩
      exact ⟨erase_subset y K, by rw [card_erase_of_mem hyK, hK.card_eq, Nat.add_sub_cancel]⟩
  have hinj_er : Set.InjOn (K.erase ·) (K : Set α) := fun x _ y hy hEq ↦ by
    dsimp only at hEq; by_contra hxy; exact notMem_erase y K (hEq ▸ mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
  have himg_in : (K \ Q).image (K.erase ·) = K.powersetCard d ∩ (𝔅 0).edges := by
    ext D; rw [mem_inter, hpow_d_eq]; simp only [Q, mem_image, mem_sdiff, mem_filter]
    exact ⟨fun ⟨y, ⟨hyK, hyB⟩, h⟩ ↦ ⟨⟨y, hyK, h⟩, h ▸ by tauto⟩,
      fun ⟨⟨y, hyK, h⟩, hyB⟩ ↦ ⟨y, ⟨hyK, fun ⟨_, hn⟩ ↦ hn (h.symm ▸ hyB)⟩, h⟩⟩
  have hQ_sub_K : Q ⊆ K := filter_subset _ K
  have hpart_K : #Q + #(K \ Q) = d + 1 := by
    have := card_sdiff_add_card_eq_card hQ_sub_K; rw [hK.card_eq] at this; omega
  have hd_pow2 : 8 * d ≤ 2 ^ (d + 1) := by have := four_mul_le_two_pow hd; rw [Nat.pow_succ']; omega
  by_cases hex_d : ∃ x ∈ K \ Q, mountainPairDeg V 𝔅 f x = d
  · obtain ⟨x, hxKQ, hmu_x⟩ := hex_d; obtain ⟨hxK, hxnotQ⟩ := mem_sdiff.mp hxKQ
    have hKer_in : K.erase x ∈ (𝔅 0).edges := by by_contra h; exact hxnotQ (mem_filter.mpr ⟨hxK, h⟩)
    obtain ⟨_, _, _, hpair_x⟩ :=
      eq_zero_and_degree_ge_of_mountainPairDeg_eq hd hmd hvalid (hK.subset hxK) hmu_x
    have hK_eq := hK.eq_insert_neighbors hd (by omega) hmd hpair_x hxK
    let 𝔅_K := restrictMountain (𝔅 0) K
    have hin_eq : 𝔅_K.edges.filter (x ∈ ·) = (𝔅 0).edges.filter (x ∈ ·) := by
      ext F; simp only [𝔅_K, restrictMountain, mem_filter, mem_inter, mem_powerset]
      exact ⟨fun ⟨⟨_, hFB⟩, hxF⟩ ↦ ⟨hFB, hxF⟩, fun ⟨hFB, hxF⟩ ↦
        ⟨⟨hK_eq ▸ subset_insert_neighbors_of_mem (hvalid.1 0) hFB hxF, hFB⟩, hxF⟩⟩
    have hout_sub : (K.erase x).powerset.filter (2 ≤ #·) ⊆ 𝔅_K.edges.filter (x ∉ ·) := fun A hA ↦ by
      obtain ⟨hAsub, h2⟩ := mem_filter.mp hA; rw [mem_powerset] at hAsub
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (hAsub.trans (erase_subset x K)),
        (𝔅 0).down_closed hKer_in hAsub h2⟩, fun hxA ↦ notMem_erase x K (hAsub hxA)⟩
    have hout_card : #((K.erase x).powerset.filter (2 ≤ #·)) = 2 ^ d - (d + 1) := by
      have hp := card_filter_add_card_filter_not (s := (K.erase x).powerset) (p := (2 ≤ #·))
      have hle1 : (K.erase x).powerset.filter (fun A ↦ ¬ 2 ≤ #A) =
          insert ∅ ((K.erase x).image (fun y ↦ ({y} : Finset α))) := by
        ext A; simp only [mem_filter, mem_powerset, not_le, mem_insert, mem_image]
        refine ⟨fun ⟨hA, hlt⟩ ↦ (by omega : #A = 0 ∨ #A = 1).imp card_eq_zero.mp fun h1 ↦
          let ⟨y, hy⟩ := card_eq_one.mp h1; ⟨y, singleton_subset_iff.mp (hy ▸ hA), hy.symm⟩, ?_⟩
        rintro (rfl | ⟨y, hy, rfl⟩); · exact ⟨empty_subset _, by simp⟩
        · exact ⟨singleton_subset_iff.mpr hy, by simp⟩
      rw [hle1, card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective,
        card_powerset, card_erase_of_mem hxK, hK.card_eq, Nat.add_sub_cancel] at hp; omega
    have hcard_BK : 2 ^ (d + 1) - d - m - 1 ≤ #𝔅_K.edges := by
      have hp := card_filter_add_card_filter_not (s := 𝔅_K.edges) (p := (x ∈ ·))
      rw [hin_eq, ← Mountain.degree_def] at hp; have h2 := hout_card ▸ card_le_card hout_sub
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
      omega
    have hsum_BK : ∑ z ∈ K, (1 + 𝔅_K.weight z) ≤ ∑ z ∈ K, mountainVertexWeight 𝔅 f z :=
      sum_le_sum fun z _ ↦ by
        have hw : 𝔅_K.weight z ≤ (𝔅 0).weight z := sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ inter_subset_right) (fun _ _ _ ↦ by positivity)
        linarith [one_add_weight_zero_le_mountainVertexWeight 𝔅 f z]
    rw [sum_add_distrib, sum_const, hK.card_eq, nsmul_eq_mul, mul_one,
      𝔅_K.sum_weight_eq_card_edges (fun _ hF ↦ mem_powerset.mp (mem_inter.mp hF).1)] at hsum_BK
    have h1 : ((2 ^ (d + 1) - d - m - 1 : ℕ) : ℝ) ≤ (#𝔅_K.edges : ℝ) := by exact_mod_cast hcard_BK
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h1
    push_cast at h1 hsum_BK; linarith
  · push Not at hex_d
    exact sum_mountainVertexWeight_ge_no_d_pair hd hm hmd hvalid hmax3 hK hcard0 hinj_er himg_in
      hQ_sub_K hpart_K fun x hx ↦ by
        have := d_le_mountainPairDeg hd hmd hvalid (hK.subset (sdiff_subset hx))
        have := hex_d x hx; omega

end Papers.arxiv_2501_01294
