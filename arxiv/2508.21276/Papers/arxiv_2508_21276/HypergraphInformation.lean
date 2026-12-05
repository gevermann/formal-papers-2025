module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.HypergraphFourierBasis
public import Papers.arxiv_2508_21276.InformationGenerators

/-!
# Hypergraph Adjacency and Divergence-Free Information Generators

Formalization of the first part of Section 4.2 of Mark Van Raamsdonk, *Finite entropy sums in
quantum field theory* (`arXiv:2508.21276v1`): `α`-odd and `I_E`-adjacent collections of disjoint
vertex subsets, the parity-split intersection criterion for `I_E`-adjacency (together with a
concrete `m = 3` counterexample to the duplicate-parity typo in clause `ii`), and exact
characterization of the divergence-free mutual and tripartite information generators in `𝒯_H`.

## Main declarations

* `Papers.arxiv_2508_21276.IsAlphaOdd`, `Papers.arxiv_2508_21276.IsEvenIntersectionAdjacent`,
  `Papers.arxiv_2508_21276.IsPairEvenAdj`, and `Papers.arxiv_2508_21276.IsTripleEvenAdj`.
* `Papers.arxiv_2508_21276.isEvenIntersectionAdjacent_iff_even_or_odd`,
  `Papers.arxiv_2508_21276.exists_odd_family_evenIntersectionAdjacent`,
  `Papers.arxiv_2508_21276.isPairEvenAdj_iff_exists_intersection`, and
  `Papers.arxiv_2508_21276.isTripleEvenAdj_iff_exists_intersection_fourth`.
* `Papers.arxiv_2508_21276.hypergraphSkeletonGraph`, `Papers.arxiv_2508_21276.fourierCoeffDiff`,
  `Papers.arxiv_2508_21276.hypergraphInfoGeneratorSet`,
  `Papers.arxiv_2508_21276.hypergraphInfoSubspace`, and
  `Papers.arxiv_2508_21276.hypergraphInfoGeneratorSet_eq_inter`.

## Source correspondence

* Section 4.2, Definition (`main.tex:630–632`): `IsAlphaOdd`, `IsEvenIntersectionAdjacent`,
  `IsPairEvenAdj`, `IsTripleEvenAdj`.
* Section 4.2, Proposition (`\label{prop:adjacent}`, `main.tex:634–645`):
  `isEvenIntersectionAdjacent_iff_even_or_odd`, `exists_odd_family_evenIntersectionAdjacent`.
* Section 4.2, Definition (`\label{def:H4}`, `main.tex:647–655`), Proposition
  (`\label{thm:Möbius2}`, `main.tex:657–674`), and Remarks (`main.tex:676–681`):
  `hypergraphSkeletonGraph`, `fourierCoeffDiff`, `hypergraphInfoGeneratorSet`,
  `hypergraphInfoSubspace`, `hypergraphInfoGeneratorSet_eq_inter`,
  `isPairEvenAdj_iff_exists_intersection`, `isTripleEvenAdj_iff_exists_intersection_fourth`.

## Formalization Notes

* In Proposition 4.6 (`\label{prop:adjacent}`, `main.tex:639`), condition `ii)` repeats
  `"$m$ is even"` in place of `"$m$ is odd"`. `exists_odd_family_evenIntersectionAdjacent` gives a
  3-region counterexample on `Fin 4`, and `isEvenIntersectionAdjacent_iff_even_or_odd` proves the
  repaired equivalence. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_21276

section EvenIntersectionAdjacency

/-- Predicate stating that an indexed collection `σ : ι → Finset V` is `α`-odd: every `σ i ∩ α`
has odd cardinality. -/
def IsAlphaOdd {V ι : Type*} (α : Finset V) (σ : ι → Finset V) : Prop := by
  classical exact ∀ i : ι, Odd (σ i ∩ α).card

@[simp]
theorem isAlphaOdd_iff {V ι : Type*} [DecidableEq V] (α : Finset V) (σ : ι → Finset V) :
    IsAlphaOdd α σ ↔ ∀ i : ι, Odd (σ i ∩ α).card := by
  unfold IsAlphaOdd
  exact Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› ▸ Iff.rfl

/-- Predicate stating that an indexed collection `σ : ι → Finset V` is `I_E`-adjacent for a
hypergraph `H`: it is `α`-odd for some `α ∈ evenIntersectionSubsets H`. -/
def IsEvenIntersectionAdjacent {V ι : Type*} [Fintype V]
    (H : Hypergraph V) (σ : ι → Finset V) : Prop :=
  ∃ α ∈ evenIntersectionSubsets H, IsAlphaOdd α σ

@[simp]
theorem isEvenIntersectionAdjacent_iff {V ι : Type*} [Fintype V]
    (H : Hypergraph V) (σ : ι → Finset V) :
    IsEvenIntersectionAdjacent H σ ↔ ∃ α ∈ evenIntersectionSubsets H, IsAlphaOdd α σ :=
  Iff.rfl

private lemma odd_sum_of_odd_card {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hod : Odd (Fintype.card ι)) (hf : ∀ i : ι, Odd (f i)) :
    Odd (∑ i : ι, f i) := by
  rw [Nat.odd_iff] at hod ⊢
  rw [Finset.sum_nat_mod]
  have hmod : ∀ i : ι, f i % 2 = 1 := fun i ↦ Nat.odd_iff.mp (hf i)
  simp_rw [hmod]
  simpa [Finset.card_univ] using hod

/-- Parity-split intersection criterion for `I_E`-adjacency of a nonempty finite family of
pairwise disjoint vertex subsets `σ : ι → Finset V`: `σ` is `I_E`-adjacent if and only if either
`|ι|` is even and some `I ∈ hypergraphIntersections H` meets every `σ i`, or `|ι|` is odd and some
`I ∈ hypergraphIntersections H` meets every `σ i` together with a subset `τ` disjoint from every
`σ i`. -/
theorem isEvenIntersectionAdjacent_iff_even_or_odd {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] (H : Hypergraph V) {σ : ι → Finset V}
    (hdisj : Pairwise (Function.onFun Disjoint σ)) :
    IsEvenIntersectionAdjacent H σ ↔
      (Even (Fintype.card ι) ∧
        ∃ I ∈ hypergraphIntersections H, ∀ i : ι, (σ i ∩ I).Nonempty) ∨
      (Odd (Fintype.card ι) ∧
        ∃ I ∈ hypergraphIntersections H, ∃ τ : Finset V,
          (∀ i : ι, Disjoint (σ i) τ) ∧ (∀ i : ι, (σ i ∩ I).Nonempty) ∧
            (τ ∩ I).Nonempty) := by
  constructor
  · rintro ⟨α, hα, hodd⟩
    rw [isAlphaOdd_iff] at hodd
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hαne : α.Nonempty := by
      rcases hodd i₀ with ⟨k, hk⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (σ i₀ ∩ α).card)
      exact ⟨v, (Finset.mem_inter.mp hv).2⟩
    obtain ⟨I, hI, hαI⟩ := subset_intersection_of_mem_evenIntersectionSubsets_of_nonempty hα hαne
    have hαeven : Even α.card := even_card_of_mem_evenIntersectionSubsets hα
    have hmeet : ∀ i : ι, (σ i ∩ I).Nonempty := fun i ↦ by
      rcases hodd i with ⟨k, hk⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (σ i ∩ α).card)
      exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hαI (Finset.mem_inter.mp hv).2⟩⟩
    rcases Nat.even_or_odd (Fintype.card ι) with hev | hod
    · exact Or.inl ⟨hev, I, hI, hmeet⟩
    · refine Or.inr ⟨hod, I, hI, ?_⟩
      let U : Finset V := Finset.univ.biUnion fun i ↦ σ i ∩ α
      have hUsub : U ⊆ α := Finset.biUnion_subset.mpr fun i _ ↦ Finset.inter_subset_right
      have hUcard : U.card = ∑ i : ι, (σ i ∩ α).card :=
        Finset.card_biUnion fun i _ j _ hij ↦
          (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
      have hUodd : Odd U.card := hUcard ▸ odd_sum_of_odd_card hod hodd
      have hnot : ¬(α ⊆ U) := fun hsub ↦ by
        have heq : U = α := Finset.Subset.antisymm hUsub hsub
        exact (Nat.not_even_iff_odd.mpr hUodd) (heq ▸ hαeven)
      obtain ⟨v, hvα, hvU⟩ := Finset.not_subset.mp hnot
      refine ⟨{v}, fun i ↦ Finset.disjoint_singleton_right.mpr fun hvi ↦ hvU ?_, hmeet,
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hαI hvα⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hvi, hvα⟩⟩
  · rintro (⟨hev, I, hI, hmeet⟩ | ⟨hod, I, hI, τ, hdτ, hmeet, hτI⟩)
    · let x : ι → V := fun i ↦ (hmeet i).choose
      have hx : ∀ i : ι, x i ∈ σ i ∧ x i ∈ I :=
        fun i ↦ Finset.mem_inter.mp (hmeet i).choose_spec
      have hx_inj : Function.Injective x := fun i j hij ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hx i).1 (hij ▸ (hx j).1)
      let α : Finset V := Finset.univ.image x
      have hαcard : α.card = Fintype.card ι := by
        rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ]
      have hαI : α ⊆ I := fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (hx i).2
      refine ⟨α, (mem_evenIntersectionSubsets_iff H α).mpr
        (Or.inr ⟨hαcard ▸ hev, I, hI, hαI⟩), (isAlphaOdd_iff α σ).mpr fun i ↦ ?_⟩
      have hinter : σ i ∩ α = {x i} := by
        ext y; simp only [Finset.mem_inter, α, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun ⟨hyσ, j, hyx⟩ ↦ ?_, fun hy ↦ ⟨hy ▸ (hx i).1, i, hy.symm⟩⟩
        by_cases hji : j = i
        · exact hyx ▸ hji ▸ rfl
        · exact False.elim (Finset.disjoint_left.mp (hdisj hji) (hx j).1 (hyx ▸ hyσ))
      rw [hinter, Finset.card_singleton]; exact odd_one
    · let x : ι → V := fun i ↦ (hmeet i).choose
      have hx : ∀ i : ι, x i ∈ σ i ∧ x i ∈ I :=
        fun i ↦ Finset.mem_inter.mp (hmeet i).choose_spec
      have hx_inj : Function.Injective x := fun i j hij ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hx i).1 (hij ▸ (hx j).1)
      let z : V := hτI.choose
      have hz : z ∈ τ ∧ z ∈ I := Finset.mem_inter.mp hτI.choose_spec
      have hz_not_σ : ∀ i : ι, z ∉ σ i :=
        fun i hzi ↦ Finset.disjoint_left.mp (hdτ i) hzi hz.1
      have hz_not_img : z ∉ Finset.univ.image x := fun hmem ↦ by
        obtain ⟨i, _, hxi⟩ := Finset.mem_image.mp hmem
        exact hz_not_σ i (hxi ▸ (hx i).1)
      let α : Finset V := insert z (Finset.univ.image x)
      have hαcard : α.card = Fintype.card ι + 1 := by
        rw [Finset.card_insert_of_notMem hz_not_img,
          Finset.card_image_of_injective _ hx_inj, Finset.card_univ, add_comm]
      have hαI : α ⊆ I := Finset.insert_subset_iff.mpr ⟨hz.2, fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (hx i).2⟩
      refine ⟨α, (mem_evenIntersectionSubsets_iff H α).mpr
        (Or.inr ⟨hαcard ▸ hod.add_one, I, hI, hαI⟩), (isAlphaOdd_iff α σ).mpr fun i ↦ ?_⟩
      have hinter : σ i ∩ α = {x i} := by
        ext y; simp only [Finset.mem_inter, α, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hyσ, hy⟩ ↦ ?_, fun hy ↦ ⟨hy ▸ (hx i).1, Or.inr ⟨i, hy.symm⟩⟩⟩
        rcases hy with rfl | ⟨j, hyx⟩
        · exact False.elim (hz_not_σ i hyσ)
        · by_cases hji : j = i
          · exact hyx ▸ hji ▸ rfl
          · exact False.elim (Finset.disjoint_left.mp (hdisj hji) (hx j).1 (hyx ▸ hyσ))
      rw [hinter, Finset.card_singleton]; exact odd_one

/-- Four-vertex single-edge hypergraph on `Fin 4` modeling four regions meeting at one corner. -/
def fourWayHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Concrete counterexample on `Fin 4` with `m = 3` pairwise disjoint nonempty regions: the triple
`![{0}, {1}, {2}]` is `I_E`-adjacent in `fourWayHypergraph`, even though `m = 3` is odd so neither
branch of the unedited duplicate-even disjunction holds. -/
theorem exists_odd_family_evenIntersectionAdjacent :
    ∃ (H : Hypergraph (Fin 4)) (σ : Fin 3 → Finset (Fin 4)),
      Pairwise (Function.onFun Disjoint σ) ∧
      (∀ i : Fin 3, (σ i).Nonempty) ∧
      IsEvenIntersectionAdjacent H σ ∧
      ¬Even (Fintype.card (Fin 3)) := by
  let σ : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2}]
  refine ⟨fourWayHypergraph, σ, ?_, ?_, ?_, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [σ, Function.onFun]
  · intro i
    fin_cases i <;> simp [σ]
  · refine ⟨Finset.univ, ?_, (isAlphaOdd_iff Finset.univ σ).mpr ?_⟩
    · rw [mem_evenIntersectionSubsets_iff]
      refine Or.inr ⟨by decide, Finset.univ, ?_, Finset.Subset.rfl⟩
      rw [mem_hypergraphIntersections_iff]
      exact ⟨by decide, by simp [fourWayHypergraph]⟩
    · intro i
      fin_cases i <;> decide

/-- Pairwise `I_E`-adjacency predicate for two vertex subsets `σ, τ : Finset V`. -/
def IsPairEvenAdj {V : Type*} [Fintype V] (H : Hypergraph V) (σ τ : Finset V) : Prop := by
  classical exact ∃ α ∈ evenIntersectionSubsets H, Odd (σ ∩ α).card ∧ Odd (τ ∩ α).card

@[simp]
theorem isPairEvenAdj_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (σ τ : Finset V) :
    IsPairEvenAdj H σ τ ↔
      ∃ α ∈ evenIntersectionSubsets H, Odd (σ ∩ α).card ∧ Odd (τ ∩ α).card := by
  unfold IsPairEvenAdj
  exact Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› ▸ Iff.rfl

/-- Equivalence between `IsPairEvenAdj H σ τ` and `IsEvenIntersectionAdjacent H ![σ, τ]`. -/
theorem isPairEvenAdj_iff_fin2 {V : Type*} [Fintype V]
    (H : Hypergraph V) (σ τ : Finset V) :
    IsPairEvenAdj H σ τ ↔ IsEvenIntersectionAdjacent H ![σ, τ] := by
  classical
  simp only [isPairEvenAdj_iff, isEvenIntersectionAdjacent_iff, isAlphaOdd_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Mutual-information specialization: disjoint vertex subsets `σ` and `τ` are `I_E`-adjacent if
and only if some intersection `I ∈ hypergraphIntersections H` meets both `σ` and `τ`. -/
theorem isPairEvenAdj_iff_exists_intersection {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) {σ τ : Finset V} (hdisj : Disjoint σ τ) :
    IsPairEvenAdj H σ τ ↔
      ∃ I ∈ hypergraphIntersections H, (σ ∩ I).Nonempty ∧ (τ ∩ I).Nonempty := by
  rw [isPairEvenAdj_iff_fin2]
  have hp : Pairwise (Function.onFun Disjoint ![σ, τ]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hij rfl)
  rw [isEvenIntersectionAdjacent_iff_even_or_odd H hp]
  have hev : Even (Fintype.card (Fin 2)) := by decide
  have hnod : ¬Odd (Fintype.card (Fin 2)) := by decide
  simp only [hev, hnod, true_and, false_and, or_false, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Three-subset `I_E`-adjacency predicate for `σ, τ, υ : Finset V`. -/
def IsTripleEvenAdj {V : Type*} [Fintype V]
    (H : Hypergraph V) (σ τ υ : Finset V) : Prop := by
  classical
  exact ∃ α ∈ evenIntersectionSubsets H,
    Odd (σ ∩ α).card ∧ Odd (τ ∩ α).card ∧ Odd (υ ∩ α).card

@[simp]
theorem isTripleEvenAdj_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (σ τ υ : Finset V) :
    IsTripleEvenAdj H σ τ υ ↔
      ∃ α ∈ evenIntersectionSubsets H,
        Odd (σ ∩ α).card ∧ Odd (τ ∩ α).card ∧ Odd (υ ∩ α).card := by
  unfold IsTripleEvenAdj
  exact Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› ▸ Iff.rfl

/-- Equivalence between `IsTripleEvenAdj H σ τ υ` and `IsEvenIntersectionAdjacent H ![σ, τ, υ]`. -/
theorem isTripleEvenAdj_iff_fin3 {V : Type*} [Fintype V]
    (H : Hypergraph V) (σ τ υ : Finset V) :
    IsTripleEvenAdj H σ τ υ ↔ IsEvenIntersectionAdjacent H ![σ, τ, υ] := by
  classical
  simp only [isTripleEvenAdj_iff, isEvenIntersectionAdjacent_iff, isAlphaOdd_iff,
    Fin.forall_fin_succ, IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ,
    and_true]

/-- Tripartite-information specialization: pairwise disjoint vertex subsets `σ, τ, υ` are
`I_E`-adjacent if and only if some intersection `I ∈ hypergraphIntersections H` meets each of
`σ, τ, υ` as well as a fourth subset `w` disjoint from `σ, τ, υ`. -/
theorem isTripleEvenAdj_iff_exists_intersection_fourth {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) {σ τ υ : Finset V}
    (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    IsTripleEvenAdj H σ τ υ ↔
      ∃ I ∈ hypergraphIntersections H,
        (σ ∩ I).Nonempty ∧ (τ ∩ I).Nonempty ∧ (υ ∩ I).Nonempty ∧
          ∃ w : Finset V, Disjoint σ w ∧ Disjoint τ w ∧ Disjoint υ w ∧ (w ∩ I).Nonempty := by
  rw [isTripleEvenAdj_iff_fin3]
  have hp : Pairwise (Function.onFun Disjoint ![σ, τ, υ]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hστ
    · exact hσυ
    · exact hστ.symm
    · exact False.elim (hij rfl)
    · exact hτυ
    · exact hσυ.symm
    · exact hτυ.symm
    · exact False.elim (hij rfl)
  rw [isEvenIntersectionAdjacent_iff_even_or_odd H hp]
  have hnev : ¬Even (Fintype.card (Fin 3)) := by decide
  have hod : Odd (Fintype.card (Fin 3)) := by decide
  simp only [hnev, hod, false_and, true_and, false_or, Fin.forall_fin_succ,
    IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
  refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, ⟨hd1, hd2, hd3⟩, ⟨hm1, hm2, hm3⟩, hwI⟩
    exact ⟨hm1, hm2, hm3, w, hd1, hd2, hd3, hwI⟩
  · rintro ⟨hm1, hm2, hm3, w, hd1, hd2, hd3, hwI⟩
    exact ⟨w, ⟨hd1, hd2, hd3⟩, ⟨hm1, hm2, hm3⟩, hwI⟩

end EvenIntersectionAdjacency

section HypergraphInformationGenerators

/-- The 2-section simple graph `G = (V, H₂)` of a hypergraph `H`, with an edge between distinct
vertices `u` and `v` whenever `({u, v} : Set V) ∈ H.edgeSet`. -/
def hypergraphSkeletonGraph {V : Type*} (H : Hypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Set V) ∈ H.edgeSet
  symm := ⟨fun u v h ↦ ⟨h.1.symm, Set.pair_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem hypergraphSkeletonGraph_adj {V : Type*} (H : Hypergraph V) (u v : V) :
    (hypergraphSkeletonGraph H).Adj u v ↔ u ≠ v ∧ ({u, v} : Set V) ∈ H.edgeSet :=
  Iff.rfl

/-- Every edge of `hypergraphSkeletonGraph H` belongs to `evenIntersectionSubsets H`. -/
theorem edgeVertices_mem_evenIntersectionSubsets_skeleton {V : Type*} [Fintype V]
    (H : Hypergraph V) {e : Sym2 V} (he : e ∈ (hypergraphSkeletonGraph H).edgeSet) :
    edgeVertices e ∈ evenIntersectionSubsets H := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨huv, hmem⟩ := he
    rw [edgeVertices_sym2, mem_evenIntersectionSubsets_iff]
    refine Or.inr ⟨by rw [Finset.card_pair huv]; exact even_two, {u, v}, ?_, Finset.Subset.rfl⟩
    rw [mem_hypergraphIntersections_iff]
    exact ⟨by rw [Finset.card_pair huv], by simpa using hmem⟩

/-- Inclusion `𝒯_H ≤ 𝒯_G` for `G = hypergraphSkeletonGraph H`. -/
theorem hypergraphSafeSubspace_le_safeSubspace_skeleton {V : Type*} [Fintype V]
    (H : Hypergraph V) :
    hypergraphSafeSubspace H ≤ safeSubspace (hypergraphSkeletonGraph H) := by
  intro T hT
  rw [mem_safeSubspace_iff_fourierCoeff]
  intro e
  exact (mem_hypergraphSafeSubspace_iff_fourierCoeff H T).mp hT (edgeVertices e.1)
    (edgeVertices_mem_evenIntersectionSubsets_skeleton H e.2)

/-- Non-`I_E`-adjacent disjoint subsets cannot be joined by an edge of `hypergraphSkeletonGraph H`.
-/
theorem not_adj_skeleton_of_not_isPairEvenAdj {V : Type*} [Fintype V]
    (H : Hypergraph V) {σ τ : Finset V} (hdisj : Disjoint σ τ)
    (hnadj : ¬IsPairEvenAdj H σ τ) {u v : V} (hu : u ∈ σ) (hv : v ∈ τ) :
    ¬(hypergraphSkeletonGraph H).Adj u v := by
  classical
  intro hadj
  apply hnadj
  rw [isPairEvenAdj_iff]
  have hmem : ({u, v} : Finset V) ∈ evenIntersectionSubsets H := by
    have he := edgeVertices_mem_evenIntersectionSubsets_skeleton H (e := s(u, v)) hadj
    rwa [edgeVertices_sym2] at he
  refine ⟨{u, v}, hmem, ?_, ?_⟩
  · have hvnot : v ∉ σ := Finset.disjoint_right.mp hdisj hv
    have hinter : σ ∩ {u, v} = {u} := by
      ext x; by_cases hxu : x = u <;> simp [hxu, hu, hvnot]
    rw [hinter, Finset.card_singleton]; exact odd_one
  · have hunot : u ∉ τ := Finset.disjoint_left.mp hdisj hu
    have hinter : τ ∩ {u, v} = {v} := by
      ext x; by_cases hxv : x = v <;> simp [hxv, hv, hunot]
    rw [hinter, Finset.card_singleton]; exact odd_one

/-- Linear Fourier-coefficient difference functional `Δ_α(T) = T̂(α) - T̂(∅)`. -/
noncomputable def fourierCoeffDiff {V : Type*} [Fintype V] (α : Finset V) :
    EuclideanSpace ℝ (Finset V) →ₗ[ℝ] ℝ where
  toFun T := fourierCoeff T α - fourierCoeff T ∅
  map_add' T₁ T₂ := by simp only [fourierCoeff_add]; ring
  map_smul' c T := by simp only [fourierCoeff_smul, RingHom.id_apply]; ring

/-- Definitional expansion of `fourierCoeffDiff`. -/
theorem fourierCoeffDiff_def {V : Type*} [Fintype V]
    (α : Finset V) (T : EuclideanSpace ℝ (Finset V)) :
    fourierCoeffDiff α T = fourierCoeff T α - fourierCoeff T ∅ := by
  rfl

@[simp]
theorem fourierCoeffDiff_apply {V : Type*} [Fintype V]
    (α : Finset V) (T : EuclideanSpace ℝ (Finset V)) :
    fourierCoeffDiff α T = fourierCoeff T α - fourierCoeff T ∅ := by
  rfl

/-- Characterization of `hypergraphSafeSubspace H` by `Δ_α(T) = 0` for all `α ∈ I_E`. -/
theorem mem_hypergraphSafeSubspace_iff_fourierCoeffDiff {V : Type*} [Fintype V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphSafeSubspace H ↔
      ∀ α ∈ evenIntersectionSubsets H, fourierCoeffDiff α T = 0 := by
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeff]
  exact forall₂_congr fun _ _ ↦ sub_eq_zero.symm

/-- Vanishing `Δ_α(T₀) = 0` on the empty-set information vector. -/
theorem fourierCoeffDiff_emptyInfoVec {V : Type*} [Fintype V] (α : Finset V) :
    fourierCoeffDiff α (emptyInfoVec (V := V)) = 0 := by
  classical simp [emptyInfoVec_def]

/-- Vanishing `Δ_α(T_σ) = 0` on every complement-difference vector `T_σ` when `|α|` is even. -/
theorem fourierCoeffDiff_complDiffVec {V : Type*} [Fintype V]
    {α : Finset V} (hα : Even α.card) (σ : Finset V) :
    fourierCoeffDiff α (complDiffVec σ) = 0 := by
  classical
  rw [fourierCoeffDiff_def, complDiffVec_def, fourierCoeff_sub, fourierCoeff_sub,
    fourierCoeff_indicatorBasis, fourierCoeff_indicatorBasis,
    fourierCoeff_indicatorBasis, fourierCoeff_indicatorBasis]
  have hcard : (α ∩ σ).card + (α ∩ σᶜ).card = α.card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
  have hpow : (-1 : ℝ) ^ (α ∩ σ).card = (-1 : ℝ) ^ (α ∩ σᶜ).card := by
    rcases Nat.even_or_odd (α ∩ σ).card with h1 | h1 <;>
      rcases Nat.even_or_odd (α ∩ σᶜ).card with h2 | h2
    · rw [h1.neg_one_pow, h2.neg_one_pow]
    · exfalso
      rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩; rcases hα with ⟨k, hk⟩; omega
    · exfalso
      rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩; rcases hα with ⟨k, hk⟩; omega
    · rw [h1.neg_one_pow, h2.neg_one_pow]
  simp only [Finset.empty_inter, Finset.card_empty, pow_zero, hpow]
  ring

/-- Product formula `Δ_α(T_{σ, τ}) = -2^{-|V|} (1 - (-1)^{|α ∩ σ|})(1 - (-1)^{|α ∩ τ|})` for
disjoint subsets `σ, τ`. -/
theorem fourierCoeffDiff_mutualInfoVec {V : Type*} [Fintype V] [DecidableEq V]
    (α : Finset V) {σ τ : Finset V} (hdisj : Disjoint σ τ) :
    fourierCoeffDiff α (mutualInfoVec σ τ) =
      -(2 : ℝ)⁻¹ ^ Fintype.card V *
        (1 - (-1 : ℝ) ^ (α ∩ σ).card) * (1 - (-1 : ℝ) ^ (α ∩ τ).card) := by
  rw [fourierCoeffDiff_def, mutualInfoVec_def]
  simp only [fourierCoeff_sub, fourierCoeff_add, fourierCoeff_indicatorBasis,
    Finset.empty_inter, Finset.card_empty, pow_zero, mul_one]
  have hunion : (α ∩ (σ ∪ τ)).card = (α ∩ σ).card + (α ∩ τ).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
  rw [hunion, pow_add]
  ring

/-- Product formula
`Δ_α(T_{σ, τ, υ}) = -2^{-|V|} (1 - (-1)^{|α ∩ σ|})(1 - (-1)^{|α ∩ τ|})(1 - (-1)^{|α ∩ υ|})` for
pairwise disjoint subsets `σ, τ, υ`. -/
theorem fourierCoeffDiff_tripartiteInfoVec {V : Type*} [Fintype V] [DecidableEq V]
    (α : Finset V) {σ τ υ : Finset V}
    (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    fourierCoeffDiff α (tripartiteInfoVec σ τ υ) =
      -(2 : ℝ)⁻¹ ^ Fintype.card V *
        (1 - (-1 : ℝ) ^ (α ∩ σ).card) * (1 - (-1 : ℝ) ^ (α ∩ τ).card) *
          (1 - (-1 : ℝ) ^ (α ∩ υ).card) := by
  rw [fourierCoeffDiff_def, tripartiteInfoVec_def]
  simp only [fourierCoeff_add, fourierCoeff_sub, fourierCoeff_indicatorBasis,
    Finset.empty_inter, Finset.card_empty, pow_zero, mul_one]
  have h12 : (α ∩ (σ ∪ τ)).card = (α ∩ σ).card + (α ∩ τ).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hστ.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have h13 : (α ∩ (σ ∪ υ)).card = (α ∩ σ).card + (α ∩ υ).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hσυ.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have h23 : (α ∩ (τ ∪ υ)).card = (α ∩ τ).card + (α ∩ υ).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hτυ.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have h123 : (α ∩ (σ ∪ τ ∪ υ)).card = (α ∩ σ).card + (α ∩ τ).card + (α ∩ υ).card := by
    have hd : Disjoint (σ ∪ τ) υ := Finset.disjoint_union_left.mpr ⟨hσυ, hτυ⟩
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hd.mono Finset.inter_subset_right Finset.inter_subset_right), h12]
  rw [h12, h13, h23, h123, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

private lemma one_sub_neg_one_pow_eq_zero_iff (n : ℕ) :
    (1 : ℝ) - (-1 : ℝ) ^ n = 0 ↔ ¬Odd n := by
  rcases Nat.even_or_odd n with hev | hod
  · simp [hev.neg_one_pow, Nat.not_odd_iff_even.mpr hev]
  · simp [hod.neg_one_pow, hod]

/-- For disjoint `σ, τ`, `mutualInfoVec σ τ ∈ hypergraphSafeSubspace H` holds if and only if
`σ` and `τ` are not `I_E`-adjacent. -/
theorem mutualInfoVec_mem_hypergraphSafeSubspace_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) {σ τ : Finset V} (hdisj : Disjoint σ τ) :
    mutualInfoVec σ τ ∈ hypergraphSafeSubspace H ↔ ¬IsPairEvenAdj H σ τ := by
  classical
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeffDiff, isPairEvenAdj_iff, not_exists]
  refine forall_congr' fun α ↦ ?_
  rw [not_and, fourierCoeffDiff_mutualInfoVec α hdisj, Finset.inter_comm α σ,
    Finset.inter_comm α τ]
  refine imp_congr_right fun _ ↦ ?_
  have hne : -(2 : ℝ)⁻¹ ^ Fintype.card V ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [mul_assoc, mul_eq_zero, or_iff_right hne, mul_eq_zero, one_sub_neg_one_pow_eq_zero_iff,
    one_sub_neg_one_pow_eq_zero_iff]
  tauto

/-- For pairwise disjoint `σ, τ, υ`, `tripartiteInfoVec σ τ υ ∈ hypergraphSafeSubspace H` holds if
and only if `σ, τ, υ` are not `I_E`-adjacent. -/
theorem tripartiteInfoVec_mem_hypergraphSafeSubspace_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) {σ τ υ : Finset V}
    (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    tripartiteInfoVec σ τ υ ∈ hypergraphSafeSubspace H ↔ ¬IsTripleEvenAdj H σ τ υ := by
  classical
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeffDiff, isTripleEvenAdj_iff, not_exists]
  refine forall_congr' fun α ↦ ?_
  rw [not_and, fourierCoeffDiff_tripartiteInfoVec α hστ hσυ hτυ, Finset.inter_comm α σ,
    Finset.inter_comm α τ, Finset.inter_comm α υ]
  refine imp_congr_right fun _ ↦ ?_
  have hne : -(2 : ℝ)⁻¹ ^ Fintype.card V ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [mul_assoc, mul_assoc, mul_eq_zero, or_iff_right hne, mul_eq_zero, mul_eq_zero,
    one_sub_neg_one_pow_eq_zero_iff, one_sub_neg_one_pow_eq_zero_iff,
    one_sub_neg_one_pow_eq_zero_iff]
  tauto

/-- The four-family hypergraph information generator set of `H`: `T₀`, all complement differences
`T_σ`, mutual informations `T_{σ, τ}` of disjoint non-`I_E`-adjacent pairs, and tripartite
informations `T_{σ, τ, υ}` of pairwise disjoint non-`I_E`-adjacent triples. -/
def hypergraphInfoGeneratorSet {V : Type*} [Fintype V] (H : Hypergraph V) :
    Set (EuclideanSpace ℝ (Finset V)) :=
  {T | T = emptyInfoVec ∨
    (∃ σ : Finset V, T = complDiffVec σ) ∨
    (∃ σ τ : Finset V, Disjoint σ τ ∧ ¬IsPairEvenAdj H σ τ ∧ T = mutualInfoVec σ τ) ∨
    (∃ σ τ υ : Finset V, Disjoint σ τ ∧ Disjoint σ υ ∧ Disjoint τ υ ∧
      ¬IsTripleEvenAdj H σ τ υ ∧ T = tripartiteInfoVec σ τ υ)}

@[simp]
theorem mem_hypergraphInfoGeneratorSet_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphInfoGeneratorSet H ↔
      T = emptyInfoVec ∨
      (∃ σ : Finset V, T = complDiffVec σ) ∨
      (∃ σ τ : Finset V, Disjoint σ τ ∧ ¬IsPairEvenAdj H σ τ ∧ T = mutualInfoVec σ τ) ∨
      (∃ σ τ υ : Finset V, Disjoint σ τ ∧ Disjoint σ υ ∧ Disjoint τ υ ∧
        ¬IsTripleEvenAdj H σ τ υ ∧ T = tripartiteInfoVec σ τ υ) :=
  Iff.rfl

/-- The hypergraph information subspace `𝒯_H^*` spanned by `hypergraphInfoGeneratorSet H`. -/
noncomputable def hypergraphInfoSubspace {V : Type*} [Fintype V] (H : Hypergraph V) :
    Submodule ℝ (EuclideanSpace ℝ (Finset V)) :=
  Submodule.span ℝ (hypergraphInfoGeneratorSet H)

/-- Definitional expansion of `hypergraphInfoSubspace`. -/
theorem hypergraphInfoSubspace_def {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphInfoSubspace H = Submodule.span ℝ (hypergraphInfoGeneratorSet H) := by
  rfl

/-- Exact characterization of the hypergraph information generators: they are precisely the
codimension-one information generators of `hypergraphSkeletonGraph H` that belong to
`hypergraphSafeSubspace H`. -/
theorem hypergraphInfoGeneratorSet_eq_inter {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphInfoGeneratorSet H =
      infoGeneratorSet (hypergraphSkeletonGraph H) ∩
        (hypergraphSafeSubspace H : Set (EuclideanSpace ℝ (Finset V))) := by
  ext T
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_hypergraphInfoGeneratorSet_iff,
    mem_infoGeneratorSet_iff]
  constructor
  · rintro (rfl | ⟨σ, rfl⟩ | ⟨σ, τ, hd, hnadj, rfl⟩ | ⟨σ, τ, υ, h12, h13, h23, hnadj, rfl⟩)
    · exact ⟨Or.inl rfl, (mem_hypergraphSafeSubspace_iff_fourierCoeffDiff H _).mpr
        fun α _ ↦ fourierCoeffDiff_emptyInfoVec α⟩
    · exact ⟨Or.inr (Or.inl ⟨σ, rfl⟩), (mem_hypergraphSafeSubspace_iff_fourierCoeffDiff H _).mpr
        fun α hα ↦ fourierCoeffDiff_complDiffVec (even_card_of_mem_evenIntersectionSubsets hα) σ⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨σ, τ, hd,
        fun u hu v hv ↦ not_adj_skeleton_of_not_isPairEvenAdj H hd hnadj hu hv, rfl⟩)),
        (mutualInfoVec_mem_hypergraphSafeSubspace_iff H hd).mpr hnadj⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨σ, τ, υ, h12, h13, h23, rfl⟩)),
        (tripartiteInfoVec_mem_hypergraphSafeSubspace_iff H h12 h13 h23).mpr hnadj⟩
  · rintro ⟨hgen, hsafe⟩
    rcases hgen with rfl | ⟨σ, rfl⟩ | ⟨σ, τ, hd, _, rfl⟩ | ⟨σ, τ, υ, h12, h13, h23, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨σ, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨σ, τ, hd,
        (mutualInfoVec_mem_hypergraphSafeSubspace_iff H hd).mp hsafe, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨σ, τ, υ, h12, h13, h23,
        (tripartiteInfoVec_mem_hypergraphSafeSubspace_iff H h12 h13 h23).mp hsafe, rfl⟩))

/-- Inclusion `𝒯_H^* ≤ 𝒯_H` of the hypergraph information span inside `hypergraphSafeSubspace H`.
-/
theorem hypergraphInfoSubspace_le_hypergraphSafeSubspace {V : Type*} [Fintype V]
    (H : Hypergraph V) :
    hypergraphInfoSubspace H ≤ hypergraphSafeSubspace H := by
  rw [hypergraphInfoSubspace_def, Submodule.span_le, hypergraphInfoGeneratorSet_eq_inter]
  exact Set.inter_subset_right

end HypergraphInformationGenerators

end Papers.arxiv_2508_21276
