module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11760.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Universal Existence of AR-Labelings and the AR-Index

Formalizes the concluding results from Section 7 of Manattu and Lakshmanan S
(`arXiv:2502.11760`) under standard Lean axioms: pairwise distinct subset sums for sets of
powers of two, the existence of an AR-labeling on every finite (or edge-countable) simple
graph via binary powers, attainment and sharp upper and lower bounds for the AR-index
`ARI(G)`, the characterization of AR-graphs by `ARI(G) = m(G)`, and the infinite family of
star graphs `K_{1, n}` (`n > 2`) that are not AR-graphs.

## Main declarations

- `Papers.arxiv_2502_11760.distinctSubsetSums_image_two_pow`: Any finite set of powers of
  two `I.image (2 ^ ·)` has pairwise distinct subset sums.
- `Papers.arxiv_2502_11760.isARLabeling_two_pow_comp`: Composing any injective edge map
  `φ : G.edgeSet → ℕ` with `(2 ^ ·)` yields an AR-labeling of `G`.
- `Papers.arxiv_2502_11760.exists_isARLabeling_of_countable`,
  `Papers.arxiv_2502_11760.exists_isARLabeling`: Every simple graph with countably (hence
  finitely) many edges admits an AR-labeling.
- `Papers.arxiv_2502_11760.exists_isARLabelingWithBound_ite_two_pow`,
  `Papers.arxiv_2502_11760.exists_isARLabelingWithBound_two_pow`: Every finite-edge graph
  with `m ≥ 1` edges admits an AR-labeling bounded by `2 ^ (m - 1)` (`0` when `m = 0`).
- `Papers.arxiv_2502_11760.arIndex_nonempty`,
  `Papers.arxiv_2502_11760.exists_isARLabelingWithBound_arIndex`,
  `Papers.arxiv_2502_11760.arIndex_le_of_isARLabelingWithBound`: Nonemptiness, attainment,
  and minimality of `arIndex G`.
- `Papers.arxiv_2502_11760.arIndex_bounds`: For `1 ≤ #G.edgeFinset`,
  `#G.edgeFinset ≤ arIndex G ∧ arIndex G ≤ 2 ^ (#G.edgeFinset - 1)`.
- `Papers.arxiv_2502_11760.arIndex_eq_zero_iff`: `arIndex G = 0 ↔ #G.edgeFinset = 0`.
- `Papers.arxiv_2502_11760.isARGraph_iff_arIndex_eq`: A finite-edge graph `G` is an AR-graph
  if and only if `arIndex G = #G.edgeFinset`.
- `Papers.arxiv_2502_11760.not_distinctSubsetSums_Icc_of_two_lt`,
  `Papers.arxiv_2502_11760.not_isARGraph_completeBipartiteGraph_one`,
  `Papers.arxiv_2502_11760.lt_arIndex_completeBipartiteGraph_one`: For `2 < n`, the star
  graph `completeBipartiteGraph (Fin 1) (Fin n)` is not an AR-graph and satisfies
  `n < arIndex (completeBipartiteGraph (Fin 1) (Fin n))`.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:484`: Non-AR-graph star family `K_{1, n}` for `n > 2`
  (`not_isARGraph_completeBipartiteGraph_one`).
- `An_Edge_Labeling_arxiv.tex:485-491`: Universal existence of AR-labelings via powers of two
  (`distinctSubsetSums_image_two_pow`, `exists_isARLabeling`,
  `exists_isARLabelingWithBound_two_pow`).
- `An_Edge_Labeling_arxiv.tex:494-498`: Well-definedness, bounds `m(G) ≤ ARI(G) ≤ 2^{m - 1}`,
  and AR-graph characterization `ARI(G) = m(G)` (`arIndex_nonempty`,
  `exists_isARLabelingWithBound_arIndex`, `arIndex_bounds`, `isARGraph_iff_arIndex_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Distinct subset sums for powers of two -/

private lemma sum_two_pow_range_lt (k : ℕ) : (∑ j ∈ range k, 2 ^ j) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

private lemma sum_two_pow_lt_of_forall_lt {J : Finset ℕ} {k : ℕ}
    (hJ : ∀ j ∈ J, j < k) : (∑ j ∈ J, 2 ^ j) < 2 ^ k := by
  have hsub : J ⊆ range k := fun j hj ↦ mem_range.mpr (hJ j hj)
  have hle : (∑ j ∈ J, 2 ^ j) ≤ ∑ j ∈ range k, 2 ^ j :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  exact lt_of_le_of_lt hle (sum_two_pow_range_lt k)

private lemma sum_two_pow_disjoint_max_absurd {A' B' : Finset ℕ}
    (hdisj : Disjoint A' B') (hsum : (∑ i ∈ A', 2 ^ i) ≤ ∑ i ∈ B', 2 ^ i)
    {k : ℕ} (hk : k ∈ A') (hmax : ∀ j ∈ B', j ≤ k) : False := by
  have hlt : ∀ j ∈ B', j < k := fun j hj ↦
    lt_of_le_of_ne (hmax j hj) fun heq ↦ Finset.disjoint_left.mp hdisj hk (heq ▸ hj)
  have hB : (∑ j ∈ B', 2 ^ j) < 2 ^ k := sum_two_pow_lt_of_forall_lt hlt
  have hA : 2 ^ k ≤ ∑ i ∈ A', 2 ^ i := by
    have hle := sum_le_sum_of_subset_of_nonneg (f := (2 ^ ·))
      (singleton_subset_iff.mpr hk) fun _ _ _ ↦ Nat.zero_le _
    simpa using hle
  omega

private lemma sum_two_pow_inj {A B : Finset ℕ}
    (hsum : (∑ i ∈ A, 2 ^ i) = ∑ i ∈ B, 2 ^ i) : A = B := by
  classical
  by_contra hne_eq
  have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    rcases union_eq_empty.mp hemp with ⟨hAB, hBA⟩
    exact hne_eq (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hAB)
      (sdiff_eq_empty_iff_subset.mp hBA))
  have hA : (∑ i ∈ A \ B, 2 ^ i) + ∑ i ∈ A ∩ B, 2 ^ i = ∑ i ∈ A, 2 ^ i := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have hB : (∑ i ∈ B \ A, 2 ^ i) + ∑ i ∈ A ∩ B, 2 ^ i = ∑ i ∈ B, 2 ^ i := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
  have hsum' : (∑ i ∈ A \ B, 2 ^ i) = ∑ i ∈ B \ A, 2 ^ i := by omega
  let k := ((A \ B) ∪ (B \ A)).max' hne
  rcases mem_union.mp (max'_mem _ hne) with hk | hk
  · exact sum_two_pow_disjoint_max_absurd disjoint_sdiff_sdiff hsum'.le hk
      (fun j hj ↦ le_max' _ _ (mem_union_right _ hj))
  · exact sum_two_pow_disjoint_max_absurd disjoint_sdiff_sdiff.symm hsum'.ge hk
      (fun j hj ↦ le_max' _ _ (mem_union_left _ hj))

/-- Any finite set of powers of two `I.image (2 ^ ·)` has pairwise distinct subset sums. -/
theorem distinctSubsetSums_image_two_pow (I : Finset ℕ) :
    DistinctSubsetSums (I.image (2 ^ ·)) := by
  have hpow_inj : Function.Injective (2 ^ · : ℕ → ℕ) :=
    Nat.pow_right_injective (by decide : 2 ≤ 2)
  have hfilter : ∀ U ⊆ I.image (2 ^ ·),
      U = (I.filter fun i ↦ 2 ^ i ∈ U).image (2 ^ ·) ∧
        (∑ x ∈ U, x) = ∑ i ∈ I.filter (fun i ↦ 2 ^ i ∈ U), 2 ^ i := by
    intro U hU
    have hU_eq : U = (I.filter fun i ↦ 2 ^ i ∈ U).image (2 ^ ·) := by
      ext x
      simp only [mem_image, mem_filter]
      exact ⟨fun hx ↦ let ⟨i, hi, heq⟩ := mem_image.mp (hU hx); ⟨i, ⟨hi, heq ▸ hx⟩, heq⟩,
        fun ⟨_, ⟨_, hx⟩, heq⟩ ↦ heq ▸ hx⟩
    exact ⟨hU_eq, by conv_lhs => rw [hU_eq, sum_image (fun _ _ _ _ h ↦ hpow_inj h)]⟩
  rw [distinctSubsetSums_iff]
  intro S hS T hT hsum
  obtain ⟨hS_eq, hsumS⟩ := hfilter S hS
  obtain ⟨hT_eq, hsumT⟩ := hfilter T hT
  have hIST : I.filter (fun i ↦ 2 ^ i ∈ S) = I.filter (fun i ↦ 2 ^ i ∈ T) :=
    sum_two_pow_inj (hsumS.symm.trans (hsum.trans hsumT))
  rw [hS_eq, hT_eq, hIST]

/-! ### Existence of AR-labelings via powers of two -/

/-- Composing any injective edge map `φ : G.edgeSet → ℕ` with `(2 ^ ·)` produces an
AR-labeling of `G`. -/
theorem isARLabeling_two_pow_comp {V : Type*} (G : SimpleGraph V)
    {φ : G.edgeSet → ℕ} (hφ : Function.Injective φ) :
    IsARLabeling G (fun e ↦ 2 ^ φ e) := by
  have hpow_inj : Function.Injective (2 ^ · : ℕ → ℕ) :=
    Nat.pow_right_injective (by decide : 2 ≤ 2)
  refine isARLabeling_def.mpr ⟨hpow_inj.comp hφ, fun v ↦ isARVertex_def.mpr ?_⟩
  intro S T hsum
  let ψ : {e : Sym2 V // e ∈ G.incidenceSet v} ↪ ℕ :=
    ⟨fun e ↦ φ ⟨e.1, G.incidenceSet_subset v e.2⟩,
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj (hφ hab))⟩
  have hsum' : (∑ i ∈ S.map ψ, 2 ^ i) = ∑ i ∈ T.map ψ, 2 ^ i := by
    rw [sum_map, sum_map]
    exact hsum
  exact Finset.map_injective ψ (sum_two_pow_inj hsum')

/-- Every simple graph with a countable edge set admits an AR-labeling. -/
theorem exists_isARLabeling_of_countable {V : Type*} (G : SimpleGraph V)
    [Countable G.edgeSet] : ∃ f : G.EdgeLabeling ℕ, IsARLabeling G f := by
  obtain ⟨φ, hφ⟩ := exists_injective_nat G.edgeSet
  exact ⟨(fun e ↦ 2 ^ φ e : G.EdgeLabeling ℕ), isARLabeling_two_pow_comp G hφ⟩

/-- Every simple graph with finitely many edges admits an AR-labeling. -/
theorem exists_isARLabeling {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ, IsARLabeling G f :=
  exists_isARLabeling_of_countable G

/-- Every simple graph with finitely many edges admits an AR-labeling bounded by `0` when the
graph is edgeless and by `2 ^ (#G.edgeFinset - 1)` when `#G.edgeFinset ≥ 1`. -/
theorem exists_isARLabelingWithBound_ite_two_pow {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ,
      IsARLabelingWithBound G f
        (if #G.edgeFinset = 0 then 0 else 2 ^ (#G.edgeFinset - 1)) := by
  let eqv : G.edgeSet ≃ Fin #G.edgeFinset :=
    (Fintype.equivFin G.edgeSet).trans (finCongr G.card_edgeSet)
  let f : G.EdgeLabeling ℕ := fun e ↦ 2 ^ (eqv e).val
  refine ⟨f, ?_⟩
  rw [isARLabelingWithBound_def]
  refine ⟨isARLabeling_two_pow_comp G (Fin.val_injective.comp eqv.injective), fun e ↦ ?_⟩
  have hlt : (eqv e).val < #G.edgeFinset := (eqv e).isLt
  have hne : #G.edgeFinset ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne]
  exact ⟨Nat.one_le_two_pow,
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (eqv e).val ≤ #G.edgeFinset - 1)⟩

/-- Every simple graph with `m = #G.edgeFinset ≥ 1` edges admits an AR-labeling into
`{1, ..., 2 ^ (m - 1)}` obtained by assigning distinct powers of two `1, 2, ..., 2 ^ (m - 1)`
to its edges. -/
theorem exists_isARLabelingWithBound_two_pow {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (hm : 1 ≤ #G.edgeFinset) :
    ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f (2 ^ (#G.edgeFinset - 1)) := by
  obtain ⟨f, hf⟩ := exists_isARLabelingWithBound_ite_two_pow G
  have hne : #G.edgeFinset ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne] at hf
  exact ⟨f, hf⟩

/-! ### Attainment, bounds, and AR-graph characterization for the AR-index -/

/-- For any finite-edge simple graph `G`, the set of upper bounds `k` admitting an AR-labeling
into `{1, ..., k}` is nonempty. -/
theorem arIndex_nonempty {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f k}.Nonempty := by
  cases nonempty_fintype G.edgeSet
  obtain ⟨f, hf⟩ := exists_isARLabelingWithBound_ite_two_pow G
  exact ⟨_, f, hf⟩

/-- Every finite-edge simple graph `G` admits an AR-labeling realizing its AR-index
`arIndex G`. -/
theorem exists_isARLabelingWithBound_arIndex {V : Type*} (G : SimpleGraph V)
    [Finite G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f (arIndex G) := by
  rw [arIndex_eq_sInf]
  exact Nat.sInf_mem (arIndex_nonempty G)

/-- Any valid upper bound `k` for an AR-labeling of `G` is at least `arIndex G`. -/
theorem arIndex_le_of_isARLabelingWithBound {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} {k : ℕ} (hf : IsARLabelingWithBound G f k) :
    arIndex G ≤ k := by
  rw [arIndex_eq_sInf]
  exact Nat.sInf_le ⟨f, hf⟩

/-- Fundamental bounds on the AR-index of a nonempty-edge finite graph `G`:
`#G.edgeFinset ≤ arIndex G ∧ arIndex G ≤ 2 ^ (#G.edgeFinset - 1)`. -/
theorem arIndex_bounds {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (hm : 1 ≤ #G.edgeFinset) :
    #G.edgeFinset ≤ arIndex G ∧ arIndex G ≤ 2 ^ (#G.edgeFinset - 1) := by
  refine ⟨card_edgeFinset_le_arIndex G (arIndex_nonempty G), ?_⟩
  obtain ⟨f, hf⟩ := exists_isARLabelingWithBound_two_pow G hm
  exact arIndex_le_of_isARLabelingWithBound hf

/-- The AR-index of a finite-edge graph is zero if and only if the graph has no edges. -/
theorem arIndex_eq_zero_iff {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    arIndex G = 0 ↔ #G.edgeFinset = 0 := by
  constructor
  · intro h0
    have hle := card_edgeFinset_le_arIndex G (arIndex_nonempty G)
    omega
  · intro h0
    obtain ⟨f, hf⟩ := exists_isARLabelingWithBound_ite_two_pow G
    rw [h0] at hf
    simp only [↓reduceIte] at hf
    exact Nat.le_zero.mp (arIndex_le_of_isARLabelingWithBound hf)

/-- A finite-edge simple graph `G` is an AR-graph if and only if its AR-index equals its edge
count `#G.edgeFinset`. -/
theorem isARGraph_iff_arIndex_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsARGraph G ↔ arIndex G = #G.edgeFinset := by
  rw [isARGraph_def]
  constructor
  · rintro ⟨f, hf⟩
    exact le_antisymm (arIndex_le_of_isARLabelingWithBound hf)
      (card_edgeFinset_le_arIndex G (arIndex_nonempty G))
  · intro heq
    obtain ⟨f, hf⟩ := exists_isARLabelingWithBound_arIndex G
    rw [heq] at hf
    exact ⟨f, hf⟩

/-! ### Stars `K_{1, n}` (`n > 2`) are not AR-graphs -/

/-- For `2 < n`, the integer interval `Icc 1 n` does not have distinct subset sums because
`{1, 2}` and `{3}` are distinct subsets with equal sum `3`. -/
theorem not_distinctSubsetSums_Icc_of_two_lt {n : ℕ} (hn : 2 < n) :
    ¬ DistinctSubsetSums (Icc 1 n) := by
  intro h
  have h12 : ({1, 2} : Finset ℕ) ⊆ Icc 1 n := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    omega
  have h3 : ({3} : Finset ℕ) ⊆ Icc 1 n := by
    intro x hx
    simp only [mem_singleton] at hx
    rw [mem_Icc]
    omega
  have heq := distinctSubsetSums_iff.mp h {1, 2} h12 {3} h3 (by decide)
  have hmem : (1 : ℕ) ∈ ({3} : Finset ℕ) := heq ▸ (by decide : (1 : ℕ) ∈ ({1, 2} : Finset ℕ))
  exact absurd hmem (by decide)

/-- Adjacency in `completeBipartiteGraph V W` is constructively decidable from sum-side tags. -/
scoped instance instDecidableRelCompleteBipartiteGraph (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private lemma card_edgeFinset_completeBipartiteGraph_one (n : ℕ) :
    #(completeBipartiteGraph (Fin 1) (Fin n)).edgeFinset = n := by
  let eFun : Fin n → (completeBipartiteGraph (Fin 1) (Fin n)).edgeSet :=
    fun i ↦ ⟨s(Sum.inl (0 : Fin 1), Sum.inr i), by simp⟩
  have hinj : Function.Injective eFun := by
    intro i j hij
    simpa using Subtype.mk.inj hij
  have hsurj : Function.Surjective eFun := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      cases u with
      | inl a =>
        cases v with
        | inl b => simp at he
        | inr b =>
          refine ⟨b, Subtype.ext ?_⟩
          rw [Subsingleton.elim a 0]
      | inr b =>
        cases v with
        | inl a =>
          refine ⟨b, Subtype.ext ?_⟩
          rw [Subsingleton.elim a 0]
          exact Sym2.eq_swap
        | inr c => simp at he
  rw [← card_edgeSet, ← Fintype.card_congr (Equiv.ofBijective eFun ⟨hinj, hsurj⟩),
    Fintype.card_fin]

/-- For `2 < n`, the star graph `completeBipartiteGraph (Fin 1) (Fin n)` ($K_{1, n}$) is not
an AR-graph: all `n` edges are incident on the center vertex `Sum.inl 0`, forcing its incident
label set under any `{1, ..., n}`-bounded injective labeling to equal `Icc 1 n`, where
`1 + 2 = 3` violates `DistinctSubsetSums`. -/
theorem not_isARGraph_completeBipartiteGraph_one {n : ℕ} (hn : 2 < n) :
    ¬ IsARGraph (completeBipartiteGraph (Fin 1) (Fin n)) := by
  intro hG
  let G := completeBipartiteGraph (Fin 1) (Fin n)
  obtain ⟨f, hf⟩ := isARGraph_def.mp hG
  obtain ⟨hf_ar, hf_bnd⟩ := isARLabelingWithBound_def.mp hf
  obtain ⟨hf_inj, hf_vert⟩ := isARLabeling_def.mp hf_ar
  let g : Fin n → ℕ := fun i ↦ f ⟨s(Sum.inl (0 : Fin 1), Sum.inr i), by simp⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    simpa using Subtype.mk.inj (hf_inj hij)
  have hL : DistinctSubsetSums
      ((univ : Finset (G.neighborSet (Sum.inl (0 : Fin 1)))).image
        fun w ↦ f ⟨s(Sum.inl (0 : Fin 1), w.1), w.2⟩) :=
    (isARVertex_iff_neighborLabels hf_inj).mp (hf_vert (Sum.inl (0 : Fin 1)))
  have hg_sub : univ.image g ⊆
      (univ : Finset (G.neighborSet (Sum.inl (0 : Fin 1)))).image
        fun w ↦ f ⟨s(Sum.inl (0 : Fin 1), w.1), w.2⟩ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨Sum.inr i, by simp [G]⟩, mem_univ _, rfl⟩
  have hM : DistinctSubsetSums (univ.image g) := hL.subset hg_sub
  have hM_eq : univ.image g = Icc 1 n := by
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      have hb := hf_bnd ⟨s(Sum.inl (0 : Fin 1), Sum.inr i), by simp⟩
      rw [card_edgeFinset_completeBipartiteGraph_one] at hb
      exact mem_Icc.mpr hb
    · rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin, Nat.card_Icc]
      omega
  rw [hM_eq] at hM
  exact not_distinctSubsetSums_Icc_of_two_lt hn hM

/-- For `2 < n`, the AR-index of the star graph `completeBipartiteGraph (Fin 1) (Fin n)`
strictly exceeds its edge count `n`. -/
theorem lt_arIndex_completeBipartiteGraph_one {n : ℕ} (hn : 2 < n) :
    n < arIndex (completeBipartiteGraph (Fin 1) (Fin n)) := by
  have hcard := card_edgeFinset_completeBipartiteGraph_one n
  have hle := card_edgeFinset_le_arIndex (completeBipartiteGraph (Fin 1) (Fin n))
    (arIndex_nonempty _)
  have hne : arIndex (completeBipartiteGraph (Fin 1) (Fin n)) ≠
      #(completeBipartiteGraph (Fin 1) (Fin n)).edgeFinset :=
    mt (isARGraph_iff_arIndex_eq _).mpr (not_isARGraph_completeBipartiteGraph_one hn)
  omega

end Papers.arxiv_2502_11760
