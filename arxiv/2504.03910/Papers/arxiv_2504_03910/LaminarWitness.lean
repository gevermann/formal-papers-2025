module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03910.Defs

import Mathlib.Tactic.Tauto

/-!
# Laminar Witness Families for Pliable Set Families (BCGI Lemma)

Self-contained proof under standard Lean axioms of Lemma `l:witness` (BCGI, `main.tex:392-395`):
every inclusion-minimal edge cover `I` of a pliable set family `ℱ` admits a laminar witness
family `ℒ ⊆ ℱ` with `#ℒ = #I`.

## Main definitions
* `IsLaminar`: pairwise nested-or-disjoint family (`Finset.NestedOrDisjoint` from
  `TauCeti.Data.Finset.Laminar`).
* `IsWitnessFamily`: family `ℒ ⊆ ℱ` with `#ℒ = #I` containing a witness set for each `e ∈ I`.

## Main results
* `exists_laminar_witnessFamily`: Lemma `l:witness` (`main.tex:392-395`).
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*}

/-- A set family `ℒ` is **laminar** if any two sets in `ℒ` are disjoint or nested
(`main.tex:383`), expressed directly via `Finset.NestedOrDisjoint` from
`TauCeti.Data.Finset.Laminar`. -/
def IsLaminar (ℒ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℒ, ∀ B ∈ ℒ, Finset.NestedOrDisjoint A B

/-- A set family `ℒ ⊆ ℱ` is a **witness family** for `I` if `#ℒ = #I` and every `e ∈ I` has a
witness set `S ∈ ℒ` with $\delta_I(S) = \{e\}$ (`main.tex:387-388`). -/
def IsWitnessFamily (ends : E → Sym2 V) (I : Finset E)
    (ℱ ℒ : Finset (Finset V)) : Prop :=
  ℒ ⊆ ℱ ∧ #ℒ = #I ∧ ∀ e ∈ I, ∃ S ∈ ℒ, IsWitnessSet ends I ℱ e S

/-- Semantic characterization of `IsLaminar`. -/
theorem isLaminar_iff {ℒ : Finset (Finset V)} :
    IsLaminar ℒ ↔ ∀ A ∈ ℒ, ∀ B ∈ ℒ, Finset.NestedOrDisjoint A B := by rfl

/-- Any two sets in a laminar family are nested or disjoint. -/
theorem IsLaminar.nestedOrDisjoint {ℒ : Finset (Finset V)} (h : IsLaminar ℒ)
    {A B : Finset V} (hA : A ∈ ℒ) (hB : B ∈ ℒ) : Finset.NestedOrDisjoint A B := by
  exact h A hA B hB

/-- Semantic characterization of `IsWitnessFamily`. -/
theorem isWitnessFamily_iff {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ : Finset (Finset V)} :
    IsWitnessFamily ends I ℱ ℒ ↔
      ℒ ⊆ ℱ ∧ #ℒ = #I ∧ ∀ e ∈ I, ∃ S ∈ ℒ, IsWitnessSet ends I ℱ e S := by rfl

/-- A witness family is a subset of `ℱ`. -/
theorem IsWitnessFamily.subset {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ : Finset (Finset V)}
    (h : IsWitnessFamily ends I ℱ ℒ) : ℒ ⊆ ℱ := by exact h.1

/-- A witness family has the same cardinality as `I`. -/
theorem IsWitnessFamily.card_eq {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ : Finset (Finset V)}
    (h : IsWitnessFamily ends I ℱ ℒ) : #ℒ = #I := by exact h.2.1

/-- Every edge `e ∈ I` has a witness set in a witness family. -/
theorem IsWitnessFamily.exists_witness {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ : Finset (Finset V)}
    (h : IsWitnessFamily ends I ℱ ℒ) {e : E} (he : e ∈ I) :
    ∃ S ∈ ℒ, IsWitnessSet ends I ℱ e S := by exact h.2.2 e he

/-- Witness sets of distinct edges are distinct. -/
theorem IsWitnessSet.ne_of_edge_ne {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    {e f : E} {S T : Finset V}
    (hS : IsWitnessSet ends I ℱ e S) (hT : IsWitnessSet ends I ℱ f T) (hne : e ≠ f) :
    S ≠ T := by
  intro hST
  rw [hST] at hS
  have h1 : ({e} : Finset E) = {f} := hS.cutEdges_eq.symm.trans hT.cutEdges_eq
  exact hne (Finset.singleton_injective h1)

/-- If `¬ T ⊆ S` and `U` is nested-or-disjoint with both `S` and `T`, then `S \ T` is
nested-or-disjoint with `U`. -/
private theorem nestedOrDisjoint_sdiff [DecidableEq V] {S T U : Finset V}
    (hnTS : ¬ T ⊆ S) (hSU : Finset.NestedOrDisjoint S U) (hTU : Finset.NestedOrDisjoint T U) :
    Finset.NestedOrDisjoint (S \ T) U := by
  rw [Finset.nestedOrDisjoint_def] at hSU hTU ⊢
  rcases hSU with h1 | h2 | h3
  · exact Or.inl (sdiff_subset.trans h1)
  · rcases hTU with h4 | h5 | h6
    · exact False.elim (hnTS (h4.trans h2))
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxS hxU ↦
        (mem_sdiff.mp hxS).2 (h5 hxU)))
    · exact Or.inr (Or.inl fun x hxU ↦ mem_sdiff.mpr ⟨h2 hxU, Finset.disjoint_right.mp h6 hxU⟩)
  · exact Or.inr (Or.inr (h3.mono_left sdiff_subset))

/-- If `¬ NestedOrDisjoint S T`, then `S ∩ T` is nonempty and neither `S ⊆ T` nor `T ⊆ S`. -/
private theorem conflict_props [DecidableEq V] {S T : Finset V}
    (h : ¬ Finset.NestedOrDisjoint S T) :
    (S ∩ T).Nonempty ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S := by
  rw [Finset.nestedOrDisjoint_def] at h
  push Not at h
  refine ⟨?_, h.1, h.2.1⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  exact h.2.2 (Finset.disjoint_iff_inter_eq_empty.mpr hemp)

/-- Every set in `{S ∩ T, S ∪ T, S \ T, T \ S}` is nested-or-disjoint with both `S` and `T`. -/
private theorem nestedOrDisjoint_four_self [DecidableEq V] (S T : Finset V) :
    (Finset.NestedOrDisjoint (S ∩ T) S ∧ Finset.NestedOrDisjoint (S ∩ T) T) ∧
    (Finset.NestedOrDisjoint (S ∪ T) S ∧ Finset.NestedOrDisjoint (S ∪ T) T) ∧
    (Finset.NestedOrDisjoint (S \ T) S ∧ Finset.NestedOrDisjoint (S \ T) T) ∧
    (Finset.NestedOrDisjoint (T \ S) S ∧ Finset.NestedOrDisjoint (T \ S) T) := by
  refine ⟨⟨.of_subset inter_subset_left, .of_subset inter_subset_right⟩,
    ⟨.of_superset subset_union_left, .of_superset subset_union_right⟩,
    ⟨.of_subset sdiff_subset, .of_disjoint disjoint_sdiff_self_left⟩,
    ⟨.of_disjoint disjoint_sdiff_self_left, .of_subset sdiff_subset⟩⟩

/-- Every set in `{S ∩ T, S ∪ T, S \ T, T \ S}` preserves `NestedOrDisjoint` with any `U` that
is nested-or-disjoint with both `S` and `T` (when `¬ NestedOrDisjoint S T`). -/
private theorem nestedOrDisjoint_four_of_both [DecidableEq V] {S T U : Finset V}
    (hconf : ¬ Finset.NestedOrDisjoint S T)
    (hSU : Finset.NestedOrDisjoint S U) (hTU : Finset.NestedOrDisjoint T U) :
    Finset.NestedOrDisjoint (S ∩ T) U ∧
    Finset.NestedOrDisjoint (S ∪ T) U ∧
    Finset.NestedOrDisjoint (S \ T) U ∧
    Finset.NestedOrDisjoint (T \ S) U := by
  obtain ⟨hinter, hnST, hnTS⟩ := conflict_props hconf
  exact ⟨hSU.inter hTU, hSU.union hinter hTU,
    nestedOrDisjoint_sdiff hnTS hSU hTU,
    nestedOrDisjoint_sdiff hnST hTU hSU⟩

/-- Helper: if `S` and `T` are witness sets for edges `e, f` in `I`, then for any
`X ∈ {S ∩ T, S ∪ T, S \ T, T \ S}`, `cutEdges ends I X ⊆ {e, f}`. -/
private theorem cutEdges_four_subset_pair [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)} {e f : E} {S T : Finset V}
    (hS : IsWitnessSet ends I ℱ e S) (hT : IsWitnessSet ends I ℱ f T) :
    ∀ X, (X = S ∩ T ∨ X = S ∪ T ∨ X = S \ T ∨ X = T \ S) →
      cutEdges ends I X ⊆ {e, f} := by
  intro X hX g hg
  obtain ⟨hgI, hgc⟩ := mem_cutEdges.mp hg
  have hor : (ends g).Crosses (S : Set V) ∨ (ends g).Crosses (T : Set V) := by
    by_contra h
    push Not at h
    have h4 := not_crosses_four_of_not_crosses h.1 h.2
    rcases hX with rfl | rfl | rfl | rfl
    · exact h4.1 hgc
    · exact h4.2.1 hgc
    · exact h4.2.2.1 hgc
    · exact h4.2.2.2 hgc
  rcases hor with hS' | hT'
  · have hgS : g ∈ cutEdges ends I S := mem_cutEdges.mpr ⟨hgI, hS'⟩
    rw [hS.cutEdges_eq, mem_singleton] at hgS
    simp [hgS]
  · have hgT : g ∈ cutEdges ends I T := mem_cutEdges.mpr ⟨hgI, hT'⟩
    rw [hT.cutEdges_eq, mem_singleton] at hgT
    simp [hgT]

/-- Quadrant uncrossing for two non-laminar witness sets `S` (for `e`) and `T` (for `f ≠ e`)
in a pliable family `ℱ` covered by `I`. -/
private theorem witness_uncross_cases [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hcov : CoversFamily ends I ℱ)
    {e f : E} {S T : Finset V} (hne : e ≠ f)
    (hS : IsWitnessSet ends I ℱ e S) (hT : IsWitnessSet ends I ℱ f T)
    {u v : V} (he : ends e = s(u, v)) (huS : u ∈ S) (hvS : v ∉ S) :
    ((u ∉ T ∧ v ∉ T) ∧
      ((IsWitnessSet ends I ℱ e (S ∪ T) ∨ IsWitnessSet ends I ℱ e (S \ T)) ∨
       (IsWitnessSet ends I ℱ f (S ∩ T) ∨ IsWitnessSet ends I ℱ f (T \ S)))) ∨
    ((u ∈ T ∧ v ∈ T) ∧
      ((IsWitnessSet ends I ℱ e (S ∩ T) ∨ IsWitnessSet ends I ℱ e (T \ S)) ∨
       (IsWitnessSet ends I ℱ f (S ∪ T) ∨ IsWitnessSet ends I ℱ f (S \ T)))) := by
  classical
  have heI : e ∈ I := hS.edge_mem
  have hfI : f ∈ I := hT.edge_mem
  obtain ⟨a, haT, b, hbT, hf⟩ := sym2_crosses_coe_iff.mp hT.crosses
  have he_notT : ¬ (ends e).Crosses (T : Set V) := by
    intro hc
    have : e ∈ cutEdges ends I T := mem_cutEdges.mpr ⟨heI, hc⟩
    rw [hT.cutEdges_eq, mem_singleton] at this
    exact hne this
  have hf_notS : ¬ (ends f).Crosses (S : Set V) := by
    intro hc
    have : f ∈ cutEdges ends I S := mem_cutEdges.mpr ⟨hfI, hc⟩
    rw [hS.cutEdges_eq, mem_singleton] at this
    exact hne this.symm
  rw [he, Sym2.crosses_mk_iff] at he_notT
  rw [hf, Sym2.crosses_mk_iff] at hf_notS
  simp only [Finset.mem_coe] at he_notT hf_notS
  have he_side : (u ∉ T ∧ v ∉ T) ∨ (u ∈ T ∧ v ∈ T) := by tauto
  have hf_side : (a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b ∉ S) := by tauto
  have h24 := atLeastTwoOfFour_iff.mp (hℱ.two_of_four S hS.mem_family T hT.mem_family)
  have mk_cut_eq : ∀ X, (X = S ∩ T ∨ X = S ∪ T ∨ X = S \ T ∨ X = T \ S) →
      ∀ x : E, (x = e ∨ x = f) → (ends x).Crosses (X : Set V) →
      (∀ y : E, (y = e ∨ y = f) → y ≠ x → ¬ (ends y).Crosses (X : Set V)) →
      cutEdges ends I X = {x} := by
    intro X hX x hx hcx hnc
    ext g
    rw [mem_cutEdges, mem_singleton]
    constructor
    · intro hg
      have hgpf := cutEdges_four_subset_pair hS hT X hX (mem_cutEdges.mpr hg)
      simp only [mem_insert, mem_singleton] at hgpf
      by_contra hne_gx
      exact hnc g hgpf hne_gx hg.2
    · rintro rfl
      rcases hx with rfl | rfl
      · exact ⟨heI, hcx⟩
      · exact ⟨hfI, hcx⟩
  have mk_not_mem : ∀ X, (X = S ∩ T ∨ X = S ∪ T ∨ X = S \ T ∨ X = T \ S) →
      ¬ (ends e).Crosses (X : Set V) → ¬ (ends f).Crosses (X : Set V) → X ∉ ℱ := by
    intro X hX hne_e hne_f hXℱ
    obtain ⟨g, hgI, hgc⟩ := covers_iff.mp (coversFamily_iff.mp hcov X hXℱ)
    have hgpf := cutEdges_four_subset_pair hS hT X hX (mem_cutEdges.mpr ⟨hgI, hgc⟩)
    simp only [mem_insert, mem_singleton] at hgpf
    rcases hgpf with rfl | rfl
    · exact hne_e hgc
    · exact hne_f hgc
  rcases he_side with ⟨huT, hvT⟩ | ⟨huT, hvT⟩
  · left
    refine ⟨⟨huT, hvT⟩, ?_⟩
    rcases hf_side with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
    · -- Case 3: u, v ∉ T and a, b ∈ S
      have he_cup : (ends e).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huS, hvS, hvT]
      have hf_cup : ¬ (ends f).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have he_cap : ¬ (ends e).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_cap : (ends f).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, haT, hbT]
      have he_ts : ¬ (ends e).Crosses ((T \ S : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_ts : ¬ (ends f).Crosses ((T \ S : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have hts_not : T \ S ∉ ℱ :=
        mk_not_mem (T \ S) (Or.inr (Or.inr (Or.inr rfl))) he_ts hf_ts
      have hor : S ∪ T ∈ ℱ ∨ S ∩ T ∈ ℱ := by tauto
      rcases hor with hcup | hcap
      · left; left
        refine isWitnessSet_iff.mpr
          ⟨hcup, mk_cut_eq (S ∪ T) (Or.inr (Or.inl rfl)) e (Or.inl rfl) he_cup ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact False.elim (hyne rfl)
        · exact hf_cup
      · right; left
        refine isWitnessSet_iff.mpr
          ⟨hcap, mk_cut_eq (S ∩ T) (Or.inl rfl) f (Or.inr rfl) hf_cap ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact he_cap
        · exact False.elim (hyne rfl)
    · -- Case 4: u, v ∉ T and a, b ∉ S
      have he_st : (ends e).Crosses ((S \ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huS, huT, hvS]
      have hf_st : ¬ (ends f).Crosses ((S \ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have he_ts : ¬ (ends e).Crosses ((T \ S : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_ts : (ends f).Crosses ((T \ S : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haT, haS, hbT]
      have he_cap : ¬ (ends e).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_cap : ¬ (ends f).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have hcap_not : S ∩ T ∉ ℱ :=
        mk_not_mem (S ∩ T) (Or.inl rfl) he_cap hf_cap
      have hor : S \ T ∈ ℱ ∨ T \ S ∈ ℱ := by tauto
      rcases hor with hst | hts
      · left; right
        refine isWitnessSet_iff.mpr
          ⟨hst, mk_cut_eq (S \ T) (Or.inr (Or.inr (Or.inl rfl))) e (Or.inl rfl) he_st ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact False.elim (hyne rfl)
        · exact hf_st
      · right; right
        refine isWitnessSet_iff.mpr
          ⟨hts, mk_cut_eq (T \ S) (Or.inr (Or.inr (Or.inr rfl))) f (Or.inr rfl) hf_ts ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact he_ts
        · exact False.elim (hyne rfl)
  · right
    refine ⟨⟨huT, hvT⟩, ?_⟩
    rcases hf_side with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
    · -- Case 1: u, v ∈ T and a, b ∈ S
      have he_ts : (ends e).Crosses ((T \ S : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huS, hvS, hvT]
      have hf_ts : ¬ (ends f).Crosses ((T \ S : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have he_st : ¬ (ends e).Crosses ((S \ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_st : (ends f).Crosses ((S \ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haT, hbS, hbT]
      have he_cup : ¬ (ends e).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_cup : ¬ (ends f).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have hcup_not : S ∪ T ∉ ℱ :=
        mk_not_mem (S ∪ T) (Or.inr (Or.inl rfl)) he_cup hf_cup
      have hor : T \ S ∈ ℱ ∨ S \ T ∈ ℱ := by tauto
      rcases hor with hts | hst
      · left; right
        refine isWitnessSet_iff.mpr
          ⟨hts, mk_cut_eq (T \ S) (Or.inr (Or.inr (Or.inr rfl))) e (Or.inl rfl) he_ts ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact False.elim (hyne rfl)
        · exact hf_ts
      · right; right
        refine isWitnessSet_iff.mpr
          ⟨hst, mk_cut_eq (S \ T) (Or.inr (Or.inr (Or.inl rfl))) f (Or.inr rfl) hf_st ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact he_st
        · exact False.elim (hyne rfl)
    · -- Case 2: u, v ∈ T and a, b ∉ S
      have he_cap : (ends e).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huS, huT, hvS]
      have hf_cap : ¬ (ends f).Crosses ((S ∩ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have he_cup : ¬ (ends e).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_cup : (ends f).Crosses ((S ∪ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haT, hbS, hbT]
      have he_st : ¬ (ends e).Crosses ((S \ T : Finset V) : Set V) := by
        rw [he, Sym2.crosses_mk_iff]; simp [huT, hvT]
      have hf_st : ¬ (ends f).Crosses ((S \ T : Finset V) : Set V) := by
        rw [hf, Sym2.crosses_mk_iff]; simp [haS, hbS]
      have hst_not : S \ T ∉ ℱ :=
        mk_not_mem (S \ T) (Or.inr (Or.inr (Or.inl rfl))) he_st hf_st
      have hor : S ∩ T ∈ ℱ ∨ S ∪ T ∈ ℱ := by tauto
      rcases hor with hcap | hcup
      · left; left
        refine isWitnessSet_iff.mpr
          ⟨hcap, mk_cut_eq (S ∩ T) (Or.inl rfl) e (Or.inl rfl) he_cap ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact False.elim (hyne rfl)
        · exact hf_cap
      · right; left
        refine isWitnessSet_iff.mpr
          ⟨hcup, mk_cut_eq (S ∪ T) (Or.inr (Or.inl rfl)) f (Or.inr rfl) hf_cup ?_⟩
        intro y hy hyne; rcases hy with rfl | rfl
        · exact he_cup
        · exact False.elim (hyne rfl)

/-- Helper: replacing a witness `T ∈ ℒ'` (for `f ∈ I'`) by another witness `T'` (for `f`)
yields a witness family for `I'` of the same cardinality. -/
private theorem witness_replace [DecidableEq V]
    {ends : E → Sym2 V} {I I' : Finset E} {ℱ ℒ' : Finset (Finset V)}
    (hℒ'sub : ℒ' ⊆ ℱ) (hℒ'card : #ℒ' = #I')
    (hℒ'wit : ∀ g ∈ I', ∃ U ∈ ℒ', IsWitnessSet ends I ℱ g U)
    {f : E} {T T' : Finset V} (hf : f ∈ I') (hTℒ : T ∈ ℒ')
    (hTwit : IsWitnessSet ends I ℱ f T) (hT'wit : IsWitnessSet ends I ℱ f T') :
    let ℒ'' := insert T' (ℒ'.erase T)
    ℒ'' ⊆ ℱ ∧ #ℒ'' = #I' ∧ (∀ g ∈ I', ∃ U ∈ ℒ'', IsWitnessSet ends I ℱ g U) ∧
    (∀ U ∈ ℒ', ∃ g ∈ I', IsWitnessSet ends I ℱ g U) := by
  classical
  have hbij : ∀ U ∈ ℒ', ∃ g ∈ I', IsWitnessSet ends I ℱ g U := by
    let pick : E → Finset V := fun g ↦
      if h : g ∈ I' then (hℒ'wit g h).choose else ∅
    have hpick_mem : ∀ g ∈ I', pick g ∈ ℒ' := fun g hg ↦ by
      simp only [pick, hg, ↓reduceDIte]
      exact (hℒ'wit g hg).choose_spec.1
    have hpick_wit : ∀ g ∈ I', IsWitnessSet ends I ℱ g (pick g) := fun g hg ↦ by
      simp only [pick, hg, ↓reduceDIte]
      exact (hℒ'wit g hg).choose_spec.2
    have hpick_inj : Set.InjOn pick (I' : Set E) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
      by_contra hne
      exact IsWitnessSet.ne_of_edge_ne (hpick_wit g₁ hg₁) (hpick_wit g₂ hg₂) hne heq
    have himg_eq : I'.image pick = ℒ' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro U hU
        obtain ⟨g, hg, rfl⟩ := mem_image.mp hU
        exact hpick_mem g hg
      · rw [Finset.card_image_of_injOn hpick_inj, hℒ'card]
    intro U hU
    rw [← himg_eq] at hU
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hU
    exact ⟨g, hg, hpick_wit g hg⟩
  have hT'_notMem : T' ∉ ℒ'.erase T := by
    intro hmem
    have hT'ne : T' ≠ T := (mem_erase.mp hmem).1
    have hT'ℒ : T' ∈ ℒ' := (mem_erase.mp hmem).2
    let edgeOf : Finset V → E := fun U ↦
      if h : U ∈ ℒ' then (hbij U h).choose else f
    have hedge_mem : ∀ U ∈ ℒ', edgeOf U ∈ I' := fun U hU ↦ by
      simp only [edgeOf, hU, ↓reduceDIte]
      exact (hbij U hU).choose_spec.1
    have hedge_cut : ∀ U ∈ ℒ', cutEdges ends I U = {edgeOf U} := fun U hU ↦ by
      simp only [edgeOf, hU, ↓reduceDIte]
      exact (hbij U hU).choose_spec.2.cutEdges_eq
    have hedge_surj : ℒ'.image edgeOf = I' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro g hg
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hg
        exact hedge_mem U hU
      · refine Finset.card_le_card fun g hg ↦ ?_
        obtain ⟨U, hU, hw⟩ := hℒ'wit g hg
        refine mem_image.mpr ⟨U, hU, ?_⟩
        exact Finset.singleton_injective ((hedge_cut U hU).symm.trans hw.cutEdges_eq)
    have hedge_inj : Set.InjOn edgeOf (ℒ' : Set (Finset V)) := by
      have hcard_eq : #(ℒ'.image edgeOf) = #ℒ' := by rw [hedge_surj, hℒ'card]
      exact Finset.injOn_of_card_image_eq hcard_eq
    have heT : edgeOf T = f :=
      Finset.singleton_injective ((hedge_cut T hTℒ).symm.trans hTwit.cutEdges_eq)
    have heT' : edgeOf T' = f :=
      Finset.singleton_injective ((hedge_cut T' hT'ℒ).symm.trans hT'wit.cutEdges_eq)
    exact hT'ne (hedge_inj hT'ℒ hTℒ (heT'.trans heT.symm))
  refine ⟨?_, ?_, ?_, hbij⟩
  · intro U hU
    rcases mem_insert.mp hU with rfl | hUe
    · exact hT'wit.mem_family
    · exact hℒ'sub (mem_erase.mp hUe).2
  · rw [Finset.card_insert_of_notMem hT'_notMem, Finset.card_erase_of_mem hTℒ, hℒ'card]
    have hpos : 0 < #I' := Finset.card_pos.mpr ⟨f, hf⟩
    omega
  · intro g hg
    by_cases hgf : g = f
    · subst hgf
      exact ⟨T', mem_insert_self _ _, hT'wit⟩
    · obtain ⟨U, hU, hw⟩ := hℒ'wit g hg
      have hUT : U ≠ T := IsWitnessSet.ne_of_edge_ne hw hTwit hgf
      exact ⟨U, mem_insert_of_mem (mem_erase.mpr ⟨hUT, hU⟩), hw⟩

/-- Number of sets in `ℒ'` that are not nested-or-disjoint with `S`. -/
private noncomputable def conflictCount (ℒ' : Finset (Finset V)) (S : Finset V) : ℕ := by
  classical
  exact #(ℒ'.filter fun T ↦ ¬ Finset.NestedOrDisjoint S T)

/-- Extending a laminar witness family for `I' ⊆ I` by one more edge `e ∈ I \ I'`. -/
private theorem extend_laminar_witness [Fintype V] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {I I' : Finset E} {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hcov : CoversFamily ends I ℱ)
    {e : E} (heI' : e ∉ I') :
    ∀ (k : ℕ) (ℒ' : Finset (Finset V)) (S : Finset V),
      IsLaminar ℒ' →
      ℒ' ⊆ ℱ → #ℒ' = #I' →
      (∀ g ∈ I', ∃ U ∈ ℒ', IsWitnessSet ends I ℱ g U) →
      IsWitnessSet ends I ℱ e S →
      conflictCount ℒ' S ≤ k →
      ∃ ℒ : Finset (Finset V), IsLaminar ℒ ∧ ℒ ⊆ ℱ ∧ #ℒ = #(insert e I') ∧
        ∀ g ∈ insert e I', ∃ U ∈ ℒ, IsWitnessSet ends I ℱ g U := by
  classical
  intro k
  induction k with
  | zero =>
    intro ℒ' S hlam hsub hcard hwit hSwit hk
    have hno : ∀ T ∈ ℒ', Finset.NestedOrDisjoint S T := by
      intro T hT
      by_contra hconf
      have hmem : T ∈ ℒ'.filter fun T ↦ ¬ Finset.NestedOrDisjoint S T :=
        mem_filter.mpr ⟨hT, hconf⟩
      have hpos : 0 < conflictCount ℒ' S := by
        simpa only [conflictCount] using Finset.card_pos.mpr ⟨T, hmem⟩
      omega
    have hSnot : S ∉ ℒ' := by
      intro hSℒ'
      let pick : E → Finset V := fun g ↦
        if h : g ∈ I' then (hwit g h).choose else ∅
      have hpick_mem : ∀ g ∈ I', pick g ∈ ℒ' := fun g hg ↦ by
        simp only [pick, hg, ↓reduceDIte]; exact (hwit g hg).choose_spec.1
      have hpick_wit : ∀ g ∈ I', IsWitnessSet ends I ℱ g (pick g) := fun g hg ↦ by
        simp only [pick, hg, ↓reduceDIte]; exact (hwit g hg).choose_spec.2
      have hpick_inj : Set.InjOn pick (I' : Set E) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
        by_contra hne
        exact IsWitnessSet.ne_of_edge_ne (hpick_wit g₁ hg₁) (hpick_wit g₂ hg₂) hne heq
      have himg_eq : I'.image pick = ℒ' := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro U hU; obtain ⟨g, hg, rfl⟩ := mem_image.mp hU; exact hpick_mem g hg
        · rw [Finset.card_image_of_injOn hpick_inj, hcard]
      rw [← himg_eq] at hSℒ'
      obtain ⟨g, hgI', hgp⟩ := mem_image.mp hSℒ'
      have hge : g ≠ e := fun h ↦ heI' (h ▸ hgI')
      exact IsWitnessSet.ne_of_edge_ne (hpick_wit g hgI') hSwit hge hgp
    refine ⟨insert S ℒ', ?_, ?_, ?_, ?_⟩
    · intro A hA B hB
      rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB with rfl | hB'
      · exact .of_subset Subset.rfl
      · exact hno B hB'
      · exact (hno A hA').symm
      · exact hlam A hA' B hB'
    · intro U hU
      rcases mem_insert.mp hU with rfl | hU'
      · exact hSwit.mem_family
      · exact hsub hU'
    · rw [Finset.card_insert_of_notMem hSnot, Finset.card_insert_of_notMem heI', hcard]
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg'
      · exact ⟨S, mem_insert_self _ _, hSwit⟩
      · obtain ⟨U, hU, hUwit⟩ := hwit g hg'
        exact ⟨U, mem_insert_of_mem hU, hUwit⟩
  | succ k ih =>
    intro ℒ' S hlam hsub hcard hwit hSwit hk
    let B := ℒ'.filter fun T ↦ ¬ Finset.NestedOrDisjoint S T
    have hBcard : #B = conflictCount ℒ' S := by
      simp only [conflictCount, B]
    by_cases hBemp : B = ∅
    · refine ih ℒ' S hlam hsub hcard hwit hSwit ?_
      rw [← hBcard, hBemp, Finset.card_empty]
      exact Nat.zero_le k
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBemp
      obtain ⟨u, huS, v, hvS, heuv⟩ := sym2_crosses_coe_iff.mp hSwit.crosses
      have hbij : ∀ T ∈ ℒ', ∃ f ∈ I', IsWitnessSet ends I ℱ f T := by
        let pick : E → Finset V := fun g ↦
          if h : g ∈ I' then (hwit g h).choose else ∅
        have hpick_mem : ∀ g ∈ I', pick g ∈ ℒ' := fun g hg ↦ by
          simp only [pick, hg, ↓reduceDIte]; exact (hwit g hg).choose_spec.1
        have hpick_wit : ∀ g ∈ I', IsWitnessSet ends I ℱ g (pick g) := fun g hg ↦ by
          simp only [pick, hg, ↓reduceDIte]; exact (hwit g hg).choose_spec.2
        have hpick_inj : Set.InjOn pick (I' : Set E) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
          by_contra hne
          exact IsWitnessSet.ne_of_edge_ne (hpick_wit g₁ hg₁) (hpick_wit g₂ hg₂) hne heq
        have himg_eq : I'.image pick = ℒ' := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro U hU; obtain ⟨g, hg, rfl⟩ := mem_image.mp hU; exact hpick_mem g hg
          · rw [Finset.card_image_of_injOn hpick_inj, hcard]
        intro T hT
        rw [← himg_eq] at hT
        obtain ⟨f, hfI', rfl⟩ := mem_image.mp hT
        exact ⟨f, hfI', hpick_wit f hfI'⟩
      have hdrop_S : ∀ T ∈ B, ∀ S',
          (S' = S ∩ T ∨ S' = S ∪ T ∨ S' = S \ T ∨ S' = T \ S) →
          conflictCount ℒ' S' ≤ k := by
        intro T hTB S' hS'
        have hTℒ' : T ∈ ℒ' := (mem_filter.mp hTB).1
        have hconf : ¬ Finset.NestedOrDisjoint S T := (mem_filter.mp hTB).2
        have hsubB : (ℒ'.filter fun U ↦ ¬ Finset.NestedOrDisjoint S' U) ⊂ B := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨T, hTB, ?_⟩
            simp only [mem_filter, not_and, not_not]
            intro _
            have h4 := nestedOrDisjoint_four_self S T
            rcases hS' with rfl | rfl | rfl | rfl
            · exact h4.1.2
            · exact h4.2.1.2
            · exact h4.2.2.1.2
            · exact h4.2.2.2.2
          · intro U hU
            obtain ⟨hUℒ', hUnod⟩ := mem_filter.mp hU
            refine mem_filter.mpr ⟨hUℒ', fun hSU ↦ hUnod ?_⟩
            have hTU : Finset.NestedOrDisjoint T U := hlam T hTℒ' U hUℒ'
            have h4 := nestedOrDisjoint_four_of_both hconf hSU hTU
            rcases hS' with rfl | rfl | rfl | rfl
            · exact h4.1
            · exact h4.2.1
            · exact h4.2.2.1
            · exact h4.2.2.2
        have hlt := Finset.card_lt_card hsubB
        have hcc : conflictCount ℒ' S' = #(ℒ'.filter fun U ↦ ¬ Finset.NestedOrDisjoint S' U) := by
          simp only [conflictCount]
        omega
      have hdrop_T : ∀ T ∈ B, ∀ T',
          Finset.NestedOrDisjoint S T' →
          conflictCount (insert T' (ℒ'.erase T)) S ≤ k := by
        intro T hTB T' hST'
        have hsub' : ((insert T' (ℒ'.erase T)).filter fun U ↦ ¬ Finset.NestedOrDisjoint S U) ⊆
            B.erase T := by
          intro U hU
          obtain ⟨hUins, hUconf⟩ := mem_filter.mp hU
          rcases mem_insert.mp hUins with rfl | hUe
          · exact False.elim (hUconf hST')
          · exact mem_erase.mpr ⟨(mem_erase.mp hUe).1,
              mem_filter.mpr ⟨(mem_erase.mp hUe).2, hUconf⟩⟩
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem hTB] at hle
        have hcc : conflictCount (insert T' (ℒ'.erase T)) S =
            #((insert T' (ℒ'.erase T)).filter fun U ↦ ¬ Finset.NestedOrDisjoint S U) := by
          simp only [conflictCount]
        omega
      let B_out := B.filter fun T ↦ u ∉ T ∧ v ∉ T
      by_cases hBout : B_out.Nonempty
      · obtain ⟨T, hTBout, hTmin⟩ := Finset.exists_min_image B_out Finset.card hBout
        have hTB : T ∈ B := (mem_filter.mp hTBout).1
        have hTuv : u ∉ T ∧ v ∉ T := (mem_filter.mp hTBout).2
        have hTℒ' : T ∈ ℒ' := (mem_filter.mp hTB).1
        have hconf : ¬ Finset.NestedOrDisjoint S T := (mem_filter.mp hTB).2
        obtain ⟨f, hfI', hTwit⟩ := hbij T hTℒ'
        have hnef : e ≠ f := fun h ↦ heI' (h ▸ hfI')
        rcases witness_uncross_cases hℱ hcov hnef hSwit hTwit heuv huS hvS with
          ⟨_, hcaseA⟩ | ⟨⟨huT, _⟩, _⟩
        · rcases hcaseA with (hcup | hst) | (hcap | hts)
          · exact ih ℒ' (S ∪ T) hlam hsub hcard hwit hcup
              (hdrop_S T hTB (S ∪ T) (Or.inr (Or.inl rfl)))
          · exact ih ℒ' (S \ T) hlam hsub hcard hwit hst
              (hdrop_S T hTB (S \ T) (Or.inr (Or.inr (Or.inl rfl))))
          · have hrep := witness_replace hsub hcard hwit hfI' hTℒ' hTwit hcap
            have hlam'' : IsLaminar (insert (S ∩ T) (ℒ'.erase T)) := by
              have hpair : ∀ U ∈ ℒ'.erase T, Finset.NestedOrDisjoint (S ∩ T) U := by
                intro U hUe
                have hUT : U ≠ T := (mem_erase.mp hUe).1
                have hUℒ' : U ∈ ℒ' := (mem_erase.mp hUe).2
                have hTU := hlam T hTℒ' U hUℒ'
                rw [Finset.nestedOrDisjoint_def] at hTU
                rcases hTU with h1 | h2 | h3
                · exact .of_subset (inter_subset_right.trans h1)
                · have hUnotB : U ∉ B := by
                    intro hUB
                    have hUout : U ∈ B_out :=
                      mem_filter.mpr ⟨hUB, fun hu ↦ hTuv.1 (h2 hu), fun hv ↦ hTuv.2 (h2 hv)⟩
                    exact hUT (Finset.eq_of_subset_of_card_le h2 (hTmin U hUout))
                  have hSU : Finset.NestedOrDisjoint S U := by
                    by_contra hc; exact hUnotB (mem_filter.mpr ⟨hUℒ', hc⟩)
                  exact hSU.inter (.of_superset h2)
                · exact .of_disjoint (h3.mono_left inter_subset_right)
              intro A hA B' hB'
              rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB' with rfl | hB''
              · exact .of_subset Subset.rfl
              · exact hpair B' hB''
              · exact (hpair A hA').symm
              · exact hlam A (mem_erase.mp hA').2 B' (mem_erase.mp hB'').2
            exact ih (insert (S ∩ T) (ℒ'.erase T)) S hlam'' hrep.1 hrep.2.1 hrep.2.2.1 hSwit
              (hdrop_T T hTB (S ∩ T) (nestedOrDisjoint_four_self S T).1.1.symm)
          · have hrep := witness_replace hsub hcard hwit hfI' hTℒ' hTwit hts
            have hlam'' : IsLaminar (insert (T \ S) (ℒ'.erase T)) := by
              have hpair : ∀ U ∈ ℒ'.erase T, Finset.NestedOrDisjoint (T \ S) U := by
                intro U hUe
                have hUT : U ≠ T := (mem_erase.mp hUe).1
                have hUℒ' : U ∈ ℒ' := (mem_erase.mp hUe).2
                have hTU := hlam T hTℒ' U hUℒ'
                rw [Finset.nestedOrDisjoint_def] at hTU
                rcases hTU with h1 | h2 | h3
                · exact .of_subset (sdiff_subset.trans h1)
                · have hUnotB : U ∉ B := by
                    intro hUB
                    have hUout : U ∈ B_out :=
                      mem_filter.mpr ⟨hUB, fun hu ↦ hTuv.1 (h2 hu), fun hv ↦ hTuv.2 (h2 hv)⟩
                    exact hUT (Finset.eq_of_subset_of_card_le h2 (hTmin U hUout))
                  have hSU : Finset.NestedOrDisjoint S U := by
                    by_contra hc; exact hUnotB (mem_filter.mpr ⟨hUℒ', hc⟩)
                  exact (nestedOrDisjoint_four_of_both hconf hSU (.of_superset h2)).2.2.2
                · exact .of_disjoint (h3.mono_left sdiff_subset)
              intro A hA B' hB'
              rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB' with rfl | hB''
              · exact .of_subset Subset.rfl
              · exact hpair B' hB''
              · exact (hpair A hA').symm
              · exact hlam A (mem_erase.mp hA').2 B' (mem_erase.mp hB'').2
            exact ih (insert (T \ S) (ℒ'.erase T)) S hlam'' hrep.1 hrep.2.1 hrep.2.2.1 hSwit
              (hdrop_T T hTB (T \ S) (nestedOrDisjoint_four_self S T).2.2.2.1.symm)
        · exact False.elim (hTuv.1 huT)
      · have hBall_in : ∀ T ∈ B, u ∈ T ∧ v ∈ T := by
          intro T hTB
          have hTℒ' : T ∈ ℒ' := (mem_filter.mp hTB).1
          obtain ⟨f, hfI', hTwit⟩ := hbij T hTℒ'
          have hnef : e ≠ f := fun h ↦ heI' (h ▸ hfI')
          rcases witness_uncross_cases hℱ hcov hnef hSwit hTwit heuv huS hvS with
            ⟨huv, _⟩ | ⟨huv, _⟩
          · exact False.elim (hBout ⟨T, mem_filter.mpr ⟨hTB, huv⟩⟩)
          · exact huv
        obtain ⟨T, hTB, hTmax⟩ := Finset.exists_max_image B Finset.card hBne
        have hTℒ' : T ∈ ℒ' := (mem_filter.mp hTB).1
        have hconf : ¬ Finset.NestedOrDisjoint S T := (mem_filter.mp hTB).2
        have hTuv : u ∈ T ∧ v ∈ T := hBall_in T hTB
        obtain ⟨f, hfI', hTwit⟩ := hbij T hTℒ'
        have hnef : e ≠ f := fun h ↦ heI' (h ▸ hfI')
        have hBsubT : ∀ U ∈ B, U ⊆ T := by
          intro U hUB
          have hUT := hlam U (mem_filter.mp hUB).1 T hTℒ'
          rw [Finset.nestedOrDisjoint_def] at hUT
          rcases hUT with h1 | h2 | h3
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2 (hTmax U hUB)) ▸ Subset.rfl
          · exact False.elim (Finset.disjoint_left.mp h3 (hBall_in U hUB).1 hTuv.1)
        rcases witness_uncross_cases hℱ hcov hnef hSwit hTwit heuv huS hvS with
          ⟨⟨huT, _⟩, _⟩ | ⟨_, hcaseB⟩
        · exact False.elim (huT hTuv.1)
        · rcases hcaseB with (hcap | hts) | (hcup | hst)
          · exact ih ℒ' (S ∩ T) hlam hsub hcard hwit hcap
              (hdrop_S T hTB (S ∩ T) (Or.inl rfl))
          · exact ih ℒ' (T \ S) hlam hsub hcard hwit hts
              (hdrop_S T hTB (T \ S) (Or.inr (Or.inr (Or.inr rfl))))
          · have hrep := witness_replace hsub hcard hwit hfI' hTℒ' hTwit hcup
            have hlam'' : IsLaminar (insert (S ∪ T) (ℒ'.erase T)) := by
              have hpair : ∀ U ∈ ℒ'.erase T, Finset.NestedOrDisjoint (S ∪ T) U := by
                intro U hUe
                have hUℒ' : U ∈ ℒ' := (mem_erase.mp hUe).2
                by_cases hUB : U ∈ B
                · exact .of_superset ((hBsubT U hUB).trans subset_union_right)
                · have hSU : Finset.NestedOrDisjoint S U := by
                    by_contra hc; exact hUB (mem_filter.mpr ⟨hUℒ', hc⟩)
                  exact (nestedOrDisjoint_four_of_both hconf hSU (hlam T hTℒ' U hUℒ')).2.1
              intro A hA B' hB'
              rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB' with rfl | hB''
              · exact .of_subset Subset.rfl
              · exact hpair B' hB''
              · exact (hpair A hA').symm
              · exact hlam A (mem_erase.mp hA').2 B' (mem_erase.mp hB'').2
            exact ih (insert (S ∪ T) (ℒ'.erase T)) S hlam'' hrep.1 hrep.2.1 hrep.2.2.1 hSwit
              (hdrop_T T hTB (S ∪ T) (nestedOrDisjoint_four_self S T).2.1.1.symm)
          · have hrep := witness_replace hsub hcard hwit hfI' hTℒ' hTwit hst
            have hlam'' : IsLaminar (insert (S \ T) (ℒ'.erase T)) := by
              have hpair : ∀ U ∈ ℒ'.erase T, Finset.NestedOrDisjoint (S \ T) U := by
                intro U hUe
                have hUℒ' : U ∈ ℒ' := (mem_erase.mp hUe).2
                by_cases hUB : U ∈ B
                · exact .of_disjoint (Finset.disjoint_left.mpr fun x hxS hxU ↦
                    (mem_sdiff.mp hxS).2 (hBsubT U hUB hxU))
                · have hSU : Finset.NestedOrDisjoint S U := by
                    by_contra hc; exact hUB (mem_filter.mpr ⟨hUℒ', hc⟩)
                  exact (nestedOrDisjoint_four_of_both hconf hSU (hlam T hTℒ' U hUℒ')).2.2.1
              intro A hA B' hB'
              rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB' with rfl | hB''
              · exact .of_subset Subset.rfl
              · exact hpair B' hB''
              · exact (hpair A hA').symm
              · exact hlam A (mem_erase.mp hA').2 B' (mem_erase.mp hB'').2
            exact ih (insert (S \ T) (ℒ'.erase T)) S hlam'' hrep.1 hrep.2.1 hrep.2.2.1 hSwit
              (hdrop_T T hTB (S \ T) (nestedOrDisjoint_four_self S T).2.2.1.1.symm)

/-- Helper: build a laminar witness family for any subset `I' ⊆ I` inside an inclusion-minimal
cover `I` of a pliable family `ℱ`. -/
private theorem exists_laminar_witnessFamily_subset [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hmin : IsMinimalCover ends I ℱ) :
    ∀ I' : Finset E, I' ⊆ I →
      ∃ ℒ : Finset (Finset V), IsLaminar ℒ ∧ ℒ ⊆ ℱ ∧ #ℒ = #I' ∧
        ∀ e ∈ I', ∃ S ∈ ℒ, IsWitnessSet ends I ℱ e S := by
  classical
  have hcov : CoversFamily ends I ℱ := hmin.coversFamily
  have hwit_all : ∀ e ∈ I, ∃ S, IsWitnessSet ends I ℱ e S :=
    (isMinimalCover_iff_exists_witnessSet.mp hmin).2
  intro I'
  induction I' using Finset.induction with
  | empty =>
    intro _
    exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.empty_subset _, rfl,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert e I' heI' ih =>
    intro hsub
    have heI : e ∈ I := hsub (mem_insert_self e I')
    have hI'sub : I' ⊆ I := (Finset.subset_insert e I').trans hsub
    obtain ⟨ℒ', hlam', hsub', hcard', hwit'⟩ := ih hI'sub
    obtain ⟨S, hSwit⟩ := hwit_all e heI
    have hle : conflictCount ℒ' S ≤ #ℒ' := by
      simp only [conflictCount]
      exact Finset.card_filter_le _ _
    exact extend_laminar_witness hℱ hcov heI' #ℒ' ℒ' S hlam' hsub' hcard' hwit' hSwit hle

/-- Lemma `l:witness` (BCGI, `main.tex:392-395`): every inclusion-minimal cover `I` of a pliable
set family `ℱ` admits a laminar witness family `ℒ ⊆ ℱ` for `I`. -/
theorem exists_laminar_witnessFamily [Fintype V] [DecidableEq V]
    {ends : E → Sym2 V} {I : Finset E} {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hmin : IsMinimalCover ends I ℱ) :
    ∃ ℒ : Finset (Finset V), IsLaminar ℒ ∧ IsWitnessFamily ends I ℱ ℒ := by
  obtain ⟨ℒ, hlam, hsub, hcard, hwit⟩ := exists_laminar_witnessFamily_subset hℱ hmin I Subset.rfl
  exact ⟨ℒ, hlam, hsub, hcard, hwit⟩

end Papers.arxiv_2504_03910
