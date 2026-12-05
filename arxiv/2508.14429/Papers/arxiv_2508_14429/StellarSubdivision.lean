module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.WithTopBot
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
public import Papers.arxiv_2508_14429.CriticalComplex

import Mathlib.Data.Finset.Powerset

/-!
# Maximal-Simplex Stellar Subdivision, Inverse Coarsening, and Homology Invariance

This module formalizes the mathematical core of Benchmark P2 (`1 → 4` tetrahedral stellar
subdivision and its exact inverse coarsening) from Section 3.3 of Anqiao Ouyang, *Morse-based
Modular Homology for Evolving Simplicial Complexes* (`arXiv:2508.14429`, `main.tex:872-986`).

Building directly on TauCeti's `PreAbstractSimplicialComplex.stellarSubdivision`, we lift starring
of a maximal simplex `τ ∈ K` (of cardinality `≥ 2`, in particular a tetrahedron with `|τ| = 4`)
at a fresh barycentric vertex `⊥ : WithBot ι` to `AbstractSimplicialComplex (WithBot ι)`, define
its exact inverse coarsening `coarsenMaximal`, compute exact simplex-count and Euler-characteristic
deltas, and prove **general homology and Betti-number invariance** over any coefficient ring `R`
(and field `F`) using Forman's discrete Morse homology isomorphism (`morseHomologyIso`).

## Main definitions

* `Papers.arxiv_2508_14429.IsMaximalFace`: maximality predicate for a face `τ ∈ K`.
* `Papers.arxiv_2508_14429.stellarSubdivide`: stellar subdivision of `K` at a face `τ ∈ K` with
  `|τ| ≥ 2`, adding the fresh vertex `⊥ : WithBot ι`.
* `Papers.arxiv_2508_14429.coarsenMaximal`: exact inverse coarsening merging the star of `⊥` back
  into `τ`.
* `Papers.arxiv_2508_14429.stellarMorseMatching`: explicit acyclic discrete Morse matching on
  `stellarSubdivide K τ` with no V-paths of length `≥ 2`, leaving critical faces in bijection with
  the faces of `K`.

## Main results

* `coarsenMaximal_stellarSubdivide`: exact round-trip `coarsenMaximal (stellarSubdivide K τ) τ = K`
  (`main.tex:954-958`).
* `stellarSubdivide_simplexCount_tetrahedron`: exact `1 → 4` tetrahedral deltas
  (`Δn₀ = +1`, `Δn₁ = +4`, `Δn₂ = +6`, `Δn₃ = +3`, `Δn_k = 0` for `k ≥ 4`, `Δχ = 0`).
* `stellarSubdivide_homologyIso`: `H_k(stellarSubdivide K τ; R) ≅ H_k(K; R)` for every degree `k`
  and coefficient ring `R` (`main.tex:959-962`).
* `stellarSubdivide_betti_eq`: `β_k(stellarSubdivide K τ; F) = β_k(K; F)` for every `k` and field
  `F` (`main.tex:961`).
-/

public section

noncomputable section

open CategoryTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2508_14429

universe u v

/-! ### Maximal-Simplex Stellar Subdivision and Inverse Coarsening (`main.tex:954-959`) -/

section Combinatorics

variable {ι : Type u}

/-- A face `τ` of `K` is **maximal** if `τ ∈ K` and no strictly larger face of `K` contains `τ`. -/
abbrev IsMaximalFace (K : AbstractSimplicialComplex ι) (τ : Finset ι) : Prop :=
  τ ∈ K ∧ ∀ s ∈ K, τ ⊆ s → s = τ

private theorem bot_notMem_image_some [DecidableEq ι] (s : Finset ι) :
    (⊥ : WithBot ι) ∉ s.image WithBot.some := by
  simp

private theorem image_some_subset_iff [DecidableEq ι] {s t : Finset ι} :
    s.image WithBot.some ⊆ t.image WithBot.some ↔ s ⊆ t :=
  Finset.image_subset_image_iff WithBot.coe_injective

private theorem image_some_eq_iff [DecidableEq ι] {s t : Finset ι} :
    s.image WithBot.some = t.image WithBot.some ↔ s = t :=
  (Finset.image_injective WithBot.coe_injective).eq_iff

private theorem erase_image_some [DecidableEq ι] (s : Finset ι) (x : ι) :
    (s.image WithBot.some).erase (x : WithBot ι) = (s.erase x).image WithBot.some := by
  ext y
  cases y with
  | bot => simp
  | coe z => simp

private theorem mem_map_some_iff [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {ω : Finset (WithBot ι)} :
    ω ∈ K.toPreAbstractSimplicialComplex.map WithBot.some ↔
      ∃ s ∈ K, s.image WithBot.some = ω :=
  PreAbstractSimplicialComplex.mem_map_iff

/-- **Stellar subdivision** of `K : AbstractSimplicialComplex ι` at a face `τ ∈ K` with
`2 ≤ τ.card`, introducing the fresh barycentric vertex `⊥ : WithBot ι` (`main.tex:956`). -/
def stellarSubdivide [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (τ : Finset ι) (hτ : τ ∈ K) (hcard : 2 ≤ τ.card) :
    AbstractSimplicialComplex (WithBot ι) where
  toPreAbstractSimplicialComplex :=
    (K.toPreAbstractSimplicialComplex.map WithBot.some).stellarSubdivision
      (τ.image WithBot.some) ⊥
  singleton_mem v := by
    cases v with
    | bot =>
      change ({⊥} : Finset (WithBot ι)) ∈
        (K.toPreAbstractSimplicialComplex.map WithBot.some).stellarSubdivision
          (τ.image WithBot.some) ⊥
      rw [PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff]
      exact (mem_map_some_iff K).mpr ⟨τ, hτ, rfl⟩
    | coe x =>
      change ({(x : WithBot ι)} : Finset (WithBot ι)) ∈
        (K.toPreAbstractSimplicialComplex.map WithBot.some).stellarSubdivision
          (τ.image WithBot.some) ⊥
      have hne : (⊥ : WithBot ι) ∉ ({(x : WithBot ι)} : Finset (WithBot ι)) := by simp
      rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hne]
      refine ⟨(mem_map_some_iff K).mpr ⟨{x}, K.singleton_mem x, by simp⟩, fun hsub => ?_⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ WithBot.coe_injective, Finset.card_singleton] at hle
      omega

/-- Exact face characterization of `stellarSubdivide K τ` when `τ` is maximal in `K`:
a set `ω : Finset (WithBot ι)` is a face iff either `ω = s.image some` for some `s ∈ K` with
`s ≠ τ`, or `ω = insert ⊥ (ρ.image some)` for some strict subset `ρ ⊂ τ`. -/
theorem mem_stellarSubdivide_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) (ω : Finset (WithBot ι)) :
    ω ∈ stellarSubdivide K τ hmax.1 hcard ↔
      (∃ s ∈ K, s ≠ τ ∧ ω = s.image WithBot.some) ∨
      (∃ ρ : Finset ι, ρ ⊂ τ ∧ ω = insert ⊥ (ρ.image WithBot.some)) := by
  change ω ∈ (K.toPreAbstractSimplicialComplex.map WithBot.some).stellarSubdivision
    (τ.image WithBot.some) ⊥ ↔ _
  by_cases hbot : (⊥ : WithBot ι) ∈ ω
  · have herase : ω = insert ⊥ (ω.erase ⊥) := (Finset.insert_erase hbot).symm
    have hnot : (⊥ : WithBot ι) ∉ ω.erase ⊥ := Finset.notMem_erase ⊥ ω
    rw [herase, PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hnot]
    constructor
    · rintro ⟨hnsub, hunion⟩
      obtain ⟨u, huK, huimg⟩ := (mem_map_some_iff K).mp hunion
      have hτu : τ ⊆ u := by
        rw [← image_some_subset_iff, huimg]
        exact Finset.subset_union_right
      have hu_eq : u = τ := hmax.2 u huK hτu
      rw [hu_eq] at huimg
      have hsub_img : ω.erase ⊥ ⊆ τ.image WithBot.some := by
        rw [huimg]
        exact Finset.subset_union_left
      let ρ : Finset ι := τ.filter fun x => (x : WithBot ι) ∈ ω.erase ⊥
      have hρimg : ρ.image WithBot.some = ω.erase ⊥ := by
        ext y
        simp only [ρ, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, hxτ, rfl⟩ := Finset.mem_image.mp (hsub_img hy)
          exact ⟨x, ⟨hxτ, hy⟩, rfl⟩
      have hρss : ρ ⊂ τ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hnsub ?_⟩
        rw [← hρimg, heq]
      exact Or.inr ⟨ρ, hρss, by rw [hρimg]⟩
    · rintro (⟨s, _, _, heq⟩ | ⟨ρ, hρss, heq⟩)
      · have hmem : (⊥ : WithBot ι) ∈ s.image WithBot.some := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        exact (bot_notMem_image_some s hmem).elim
      · have heq' : ω.erase ⊥ = ρ.image WithBot.some := by
          have := congrArg (fun t => t.erase ⊥) heq
          simpa [Finset.erase_insert hnot, Finset.erase_insert (bot_notMem_image_some ρ)] using this
        rw [heq']
        refine ⟨fun hsub => hρss.ne (Finset.Subset.antisymm hρss.subset
          (image_some_subset_iff.mp hsub)), ?_⟩
        refine (mem_map_some_iff K).mpr ⟨τ, hmax.1, ?_⟩
        rw [← Finset.image_union, Finset.union_eq_right.mpr hρss.subset]
  · rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hbot]
    constructor
    · rintro ⟨hmem, hnsub⟩
      obtain ⟨s, hsK, rfl⟩ := (mem_map_some_iff K).mp hmem
      refine Or.inl ⟨s, hsK, fun heq => hnsub (by rw [heq]), rfl⟩
    · rintro (⟨s, hsK, hne, rfl⟩ | ⟨ρ, _, rfl⟩)
      · refine ⟨(mem_map_some_iff K).mpr ⟨s, hsK, rfl⟩, fun hsub => ?_⟩
        exact hne (hmax.2 s hsK (image_some_subset_iff.mp hsub))
      · exact (hbot (Finset.mem_insert_self ⊥ _)).elim

/-- **Inverse coarsening** of a stellar subdivision at `τ`: retains all faces avoiding `⊥` and
restores `τ` whenever the cone `⊥ * ∂τ` is present (`main.tex:957`). -/
def coarsenMaximal [DecidableEq ι] (S : AbstractSimplicialComplex (WithBot ι))
    (τ : Finset ι) (hcard : 2 ≤ τ.card) : AbstractSimplicialComplex ι where
  faces := {s | s.image WithBot.some ∈ S ∨
    (s = τ ∧ ∀ ρ : Finset ι, ρ ⊂ τ → insert ⊥ (ρ.image WithBot.some) ∈ S)}
  isRelLowerSet_faces := by
    rintro s (hs | ⟨hs_eq, hcone⟩)
    · refine ⟨Finset.image_nonempty.mp (S.isRelLowerSet_faces hs).1, fun {t} hts htne => ?_⟩
      exact Or.inl ((S.isRelLowerSet_faces hs).2 (Finset.image_subset_image hts)
        (htne.image WithBot.some))
    · subst s
      refine ⟨Finset.card_pos.mp (by omega), fun {t} htt htne => ?_⟩
      by_cases heq : t = τ
      · exact Or.inr ⟨heq, hcone⟩
      · have hss : t ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨htt, heq⟩
        have hmem := hcone t hss
        exact Or.inl ((S.isRelLowerSet_faces hmem).2 (Finset.subset_insert _ _)
          (htne.image WithBot.some))
  singleton_mem v := by
    left
    rw [Finset.image_singleton]
    exact S.singleton_mem (v : WithBot ι)

/-- Exact round-trip identity (`main.tex:954-958`): coarsening `stellarSubdivide K τ` back along a
maximal simplex `τ` recovers `K` identically. -/
theorem coarsenMaximal_stellarSubdivide [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) :
    coarsenMaximal (stellarSubdivide K τ hmax.1 hcard) τ hcard = K := by
  ext s
  change (s.image WithBot.some ∈ stellarSubdivide K τ hmax.1 hcard ∨
    (s = τ ∧ ∀ ρ : Finset ι, ρ ⊂ τ →
      insert ⊥ (ρ.image WithBot.some) ∈ stellarSubdivide K τ hmax.1 hcard)) ↔ s ∈ K
  constructor
  · rintro (himg | ⟨rfl, _⟩)
    · rcases (mem_stellarSubdivide_iff hmax hcard _).mp himg with
        ⟨s', hs'K, _, heq⟩ | ⟨ρ, _, heq⟩
      · rwa [image_some_eq_iff.mp heq]
      · have : (⊥ : WithBot ι) ∈ s.image WithBot.some := by
          rw [heq]; exact Finset.mem_insert_self _ _
        exact (bot_notMem_image_some s this).elim
    · exact hmax.1
  · intro hsK
    by_cases hst : s = τ
    · refine Or.inr ⟨hst, fun ρ hρss => ?_⟩
      exact (mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inr ⟨ρ, hρss, rfl⟩)
    · exact Or.inl ((mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inl ⟨s, hsK, hst, rfl⟩))

/-! ### Exact Simplex-Count and Euler-Characteristic Deltas (`main.tex:897-904`) -/

/-- Exact simplex count of `stellarSubdivide K τ` in every degree `k` for a maximal simplex `τ`
with `2 ≤ τ.card`:
* for `k + 1 < τ.card`: `n_k(S) = n_k(K) + C(|τ|, k)`,
* for `k + 1 = τ.card`: `n_k(S) = n_k(K) + |τ| - 1` (1 simplex replaced by `|τ|` simplices),
* for `k + 1 > τ.card`: `n_k(S) = n_k(K)`. -/
theorem stellarSubdivide_simplexCount [DecidableEq ι] [Finite ι]
    {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) (k : ℕ) :
    simplexCount (stellarSubdivide K τ hmax.1 hcard) k +
        (if τ.card = k + 1 then 1 else 0) =
      simplexCount K k + (if k < τ.card then τ.card.choose k else 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S := stellarSubdivide K τ hmax.1 hcard
  have : Fintype (AbstractSimplicialComplex.RealizationCell K k) := Fintype.ofFinite _
  have : Fintype (AbstractSimplicialComplex.RealizationCell S k) := Fintype.ofFinite _
  rw [simplexCount_eq_card, simplexCount_eq_card]
  let oldSet : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => s ∈ K ∧ s.card = k + 1
  let newSet : Finset (Finset (WithBot ι)) :=
    Finset.univ.filter fun ω : Finset (WithBot ι) => ω ∈ S ∧ ω.card = k + 1
  have hcardK : Fintype.card (AbstractSimplicialComplex.RealizationCell K k) = oldSet.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun c => ⟨c.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1.2, c.2⟩⟩
        invFun := fun s => ⟨⟨s.1, (Finset.mem_filter.mp s.2).2.1⟩, (Finset.mem_filter.mp s.2).2.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  have hcardS : Fintype.card (AbstractSimplicialComplex.RealizationCell S k) = newSet.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun c => ⟨c.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1.2, c.2⟩⟩
        invFun := fun s => ⟨⟨s.1, (Finset.mem_filter.mp s.2).2.1⟩, (Finset.mem_filter.mp s.2).2.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  rw [hcardK, hcardS]
  let partOld : Finset (Finset (WithBot ι)) := (oldSet.erase τ).image (Finset.image WithBot.some)
  let partNew : Finset (Finset (WithBot ι)) :=
    (if k < τ.card then τ.powersetCard k else ∅).image fun ρ => insert ⊥ (ρ.image WithBot.some)
  have hdecomp : newSet = partOld ∪ partNew := by
    ext ω
    simp only [newSet, partOld, partNew, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase, oldSet]
    rw [mem_stellarSubdivide_iff hmax hcard ω]
    constructor
    · rintro ⟨(⟨s, hsK, hne, rfl⟩ | ⟨ρ, hρss, rfl⟩), hωcard⟩
      · left
        refine ⟨s, ⟨hne, hsK, ?_⟩, rfl⟩
        simpa [Finset.card_image_of_injective _ WithBot.coe_injective] using hωcard
      · right
        have hρcard : ρ.card = k := by
          rw [Finset.card_insert_of_notMem (bot_notMem_image_some ρ),
            Finset.card_image_of_injective _ WithBot.coe_injective] at hωcard
          omega
        have hlt : k < τ.card := by
          have := Finset.card_lt_card hρss
          omega
        refine ⟨ρ, ?_, rfl⟩
        simp only [hlt, ↓reduceIte, Finset.mem_powersetCard]
        exact ⟨hρss.subset, hρcard⟩
    · rintro (⟨s, ⟨hne, hsK, hscard⟩, rfl⟩ | ⟨ρ, hρ, rfl⟩)
      · exact ⟨Or.inl ⟨s, hsK, hne, rfl⟩, by
          rw [Finset.card_image_of_injective _ WithBot.coe_injective, hscard]⟩
      · by_cases hlt : k < τ.card
        · simp only [hlt, ↓reduceIte, Finset.mem_powersetCard] at hρ
          have hss : ρ ⊂ τ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hρ.1, fun h => by rw [h] at hρ; omega⟩
          refine ⟨Or.inr ⟨ρ, hss, rfl⟩, ?_⟩
          rw [Finset.card_insert_of_notMem (bot_notMem_image_some ρ),
            Finset.card_image_of_injective _ WithBot.coe_injective, hρ.2]
        · simp [hlt] at hρ
  have hdisj : Disjoint partOld partNew := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨ρ, _, heq⟩ := Finset.mem_image.mp h2
    have hmem : (⊥ : WithBot ι) ∈ s.image WithBot.some := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    exact bot_notMem_image_some s hmem
  have hcardOld : partOld.card = (oldSet.erase τ).card :=
    Finset.card_image_of_injective _ (Finset.image_injective WithBot.coe_injective)
  have hcardNew : partNew.card = if k < τ.card then τ.card.choose k else 0 := by
    have hinj :
        Function.Injective fun ρ : Finset ι => insert (⊥ : WithBot ι) (ρ.image WithBot.some) := by
      intro ρ₁ ρ₂ h
      have h1 := congrArg (fun t => t.erase ⊥) h
      simp only [Finset.erase_insert (bot_notMem_image_some _)] at h1
      exact image_some_eq_iff.mp h1
    rw [Finset.card_image_of_injective _ hinj]
    split_ifs with hlt
    · exact Finset.card_powersetCard k τ
    · rfl
  have herase : (oldSet.erase τ).card + (if τ.card = k + 1 then 1 else 0) = oldSet.card := by
    by_cases htk : τ.card = k + 1
    · have hmem : τ ∈ oldSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax.1, htk⟩
      simp only [htk, ↓reduceIte]
      exact Finset.card_erase_add_one hmem
    · have hnot : τ ∉ oldSet := fun h => htk (Finset.mem_filter.mp h).2.2
      simp only [htk, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hnot]
  rw [hdecomp, Finset.card_union_of_disjoint hdisj, hcardOld, hcardNew]
  omega

/-- **P2 `1 → 4` tetrahedral simplex-count deltas** (`main.tex:897-904`, `main.tex:954-962`):
subdividing a maximal tetrahedron (`|τ| = 4`) changes simplex counts by
`Δn₀ = +1`, `Δn₁ = +4`, `Δn₂ = +6`, `Δn₃ = +3`, `Δn_k = 0` (`k ≥ 4`), and preserves `χ(K)` for
every `d ≥ 3`. -/
theorem stellarSubdivide_simplexCount_tetrahedron [DecidableEq ι] [Finite ι]
    {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : τ.card = 4) :
    let S := stellarSubdivide K τ hmax.1 (by omega)
    simplexCount S 0 = simplexCount K 0 + 1 ∧
    simplexCount S 1 = simplexCount K 1 + 4 ∧
    simplexCount S 2 = simplexCount K 2 + 6 ∧
    simplexCount S 3 = simplexCount K 3 + 3 ∧
    (∀ k ≥ 4, simplexCount S k = simplexCount K k) ∧
    (∀ d ≥ 3, eulerCharacteristic S d = eulerCharacteristic K d) := by
  have h2 : 2 ≤ τ.card := by omega
  have h0 := stellarSubdivide_simplexCount hmax h2 0
  have h1 := stellarSubdivide_simplexCount hmax h2 1
  have h2' := stellarSubdivide_simplexCount hmax h2 2
  have h3 := stellarSubdivide_simplexCount hmax h2 3
  have hc0 : (4 : ℕ).choose 0 = 1 := by decide
  have hc1 : (4 : ℕ).choose 1 = 4 := by decide
  have hc2 : (4 : ℕ).choose 2 = 6 := by decide
  have hc3 : (4 : ℕ).choose 3 = 4 := by decide
  rw [hcard] at h0 h1 h2' h3
  have hn0 : simplexCount (stellarSubdivide K τ hmax.1 h2) 0 = simplexCount K 0 + 1 := by
    simp only [hc0] at h0; norm_num at h0; omega
  have hn1 : simplexCount (stellarSubdivide K τ hmax.1 h2) 1 = simplexCount K 1 + 4 := by
    simp only [hc1] at h1; norm_num at h1; omega
  have hn2 : simplexCount (stellarSubdivide K τ hmax.1 h2) 2 = simplexCount K 2 + 6 := by
    simp only [hc2] at h2'; norm_num at h2'; omega
  have hn3 : simplexCount (stellarSubdivide K τ hmax.1 h2) 3 = simplexCount K 3 + 3 := by
    simp only [hc3] at h3; norm_num at h3; omega
  have hge4 : ∀ k ≥ 4, simplexCount (stellarSubdivide K τ hmax.1 h2) k = simplexCount K k := by
    intro k hk
    have hk' := stellarSubdivide_simplexCount hmax h2 k
    rw [hcard] at hk'
    have hne : ¬ (4 = k + 1) := by omega
    have hlt : ¬ (k < 4) := by omega
    simp only [hne, hlt, ↓reduceIte, add_zero] at hk'
    exact hk'
  refine ⟨hn0, hn1, hn2, hn3, hge4, fun d hd => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero =>
    simp only [add_zero, eulerCharacteristic_succ, eulerCharacteristic_zero, hn0, hn1, hn2, hn3]
    push_cast; ring
  | succ m ih =>
    rw [← Nat.add_assoc, eulerCharacteristic_succ, eulerCharacteristic_succ, ih (by omega),
      hge4 (3 + m + 1) (by omega)]

end Combinatorics

/-! ### Acyclic Discrete Morse Matching and Homology Invariance (`main.tex:959-962`) -/

section HomologyInvariance

variable {ι : Type u} [LinearOrder ι]

private theorem range_vertexEmbedding {κ : Type u} [LinearOrder κ]
    {K : AbstractSimplicialComplex κ} {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell K k) :
    Set.range c.vertexEmbedding = (c.1.1 : Set κ) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe, ← c.image_vertexEmbedding, Finset.mem_image,
    Finset.mem_univ, true_and]

private theorem vertexEmbedding_eq_of_val_eq {κ : Type u} [LinearOrder κ]
    {K L : AbstractSimplicialComplex κ} {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell K k)
    (d : AbstractSimplicialComplex.RealizationCell L k) (h : c.1.1 = d.1.1) :
    c.vertexEmbedding = d.vertexEmbedding := by
  ext i
  have himg : Set.range c.vertexEmbedding = Set.range d.vertexEmbedding := by
    rw [range_vertexEmbedding, range_vertexEmbedding, h]
  exact congrFun ((c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
    d.strictMono_vertexEmbedding).mp himg) i

private theorem incidenceSign_eq_one_or_neg_one {κ : Type u} [LinearOrder κ]
    {K : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    {τ σ : TauCeti.SetLike.Face K} (h : IsCodimOneFace τ σ) :
    incidenceSign R σ τ = 1 ∨ incidenceSign R σ τ = -1 := by
  let σ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ + 1) :=
    ⟨σ, by have := card_eq_faceDim_add_one τ; have := h.2; omega⟩
  let τ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ) :=
    ⟨τ, card_eq_faceDim_add_one τ⟩
  rw [incidenceSign_eq_boundaryCell R σ' τ']
  obtain ⟨j, hj⟩ := (σ'.exists_face_eq_iff_subset τ').mpr h.1
  rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  rcases Nat.even_or_odd (j : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [hr, ← two_mul, pow_mul]; simp
  · right; rw [hr, pow_add, pow_mul]; simp

private theorem incidenceSign_comm {κ : Type u} [LinearOrder κ]
    {K : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    {τ σ : TauCeti.SetLike.Face K} (h : IsCodimOneFace τ σ) (z : R) :
    incidenceSign R σ τ * z = z * incidenceSign R σ τ := by
  rcases incidenceSign_eq_one_or_neg_one R h with h' | h' <;> simp [h']

private theorem incidenceSign_eq_of_val_eq {κ : Type u} [LinearOrder κ]
    {K L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    {σ₁ τ₁ : TauCeti.SetLike.Face K} {σ₂ τ₂ : TauCeti.SetLike.Face L}
    (hσ : σ₁.1 = σ₂.1) (hτ : τ₁.1 = τ₂.1) :
    incidenceSign R σ₁ τ₁ = incidenceSign R σ₂ τ₂ := by
  by_cases hcod : IsCodimOneFace τ₁ σ₁
  · have hcod2 : IsCodimOneFace τ₂ σ₂ := ⟨by rw [← hτ, ← hσ]; exact hcod.1,
      by rw [← hτ, ← hσ]; exact hcod.2⟩
    let σ₁' : AbstractSimplicialComplex.RealizationCell K (faceDim τ₁ + 1) :=
      ⟨σ₁, by have := card_eq_faceDim_add_one τ₁; have := hcod.2; omega⟩
    let τ₁' : AbstractSimplicialComplex.RealizationCell K (faceDim τ₁) :=
      ⟨τ₁, card_eq_faceDim_add_one τ₁⟩
    let σ₂' : AbstractSimplicialComplex.RealizationCell L (faceDim τ₁ + 1) :=
      ⟨σ₂, by have := card_eq_faceDim_add_one τ₁; rw [← hσ]; have := hcod.2; omega⟩
    let τ₂' : AbstractSimplicialComplex.RealizationCell L (faceDim τ₁) :=
      ⟨τ₂, by rw [← hτ]; exact card_eq_faceDim_add_one τ₁⟩
    rw [incidenceSign_eq_boundaryCell R σ₁' τ₁', incidenceSign_eq_boundaryCell R σ₂' τ₂']
    obtain ⟨j, hj⟩ := (σ₁'.exists_face_eq_iff_subset τ₁').mpr hcod.1
    have hj2 : σ₂'.face j = τ₂' := by
      apply Subtype.ext; apply Subtype.ext
      have hjv := congrArg (fun c => c.1.1) hj
      rw [AbstractSimplicialComplex.RealizationCell.face_val] at hjv ⊢
      rw [← vertexEmbedding_eq_of_val_eq σ₁' σ₂' hσ, ← hσ, ← hτ]
      exact hjv
    rw [← hj, ← hj2, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  · have hcod2 : ¬ IsCodimOneFace τ₂ σ₂ := fun h =>
      hcod ⟨by rw [hτ, hσ]; exact h.1, by rw [hτ, hσ]; exact h.2⟩
    rw [incidenceSign_eq_zero_of_not_codimOne R hcod,
      incidenceSign_eq_zero_of_not_codimOne R hcod2]

private theorem incidenceSign_image_some {K : AbstractSimplicialComplex ι}
    {S : AbstractSimplicialComplex (WithBot ι)} (R : Type v) [Ring R]
    {σ τ : TauCeti.SetLike.Face K} {σ' τ' : TauCeti.SetLike.Face S}
    (hσ : σ'.1 = σ.1.image WithBot.some) (hτ : τ'.1 = τ.1.image WithBot.some) :
    incidenceSign R σ' τ' = incidenceSign R σ τ := by
  have hcardσ : σ'.1.card = σ.1.card := by
    rw [hσ, Finset.card_image_of_injective _ WithBot.coe_injective]
  have hcardτ : τ'.1.card = τ.1.card := by
    rw [hτ, Finset.card_image_of_injective _ WithBot.coe_injective]
  by_cases hcod : IsCodimOneFace τ σ
  · have hcod' : IsCodimOneFace τ' σ' :=
      ⟨by rw [hτ, hσ]; exact Finset.image_subset_image hcod.1, by omega⟩
    let σc : AbstractSimplicialComplex.RealizationCell K (faceDim τ + 1) :=
      ⟨σ, by have := card_eq_faceDim_add_one τ; have := hcod.2; omega⟩
    let τc : AbstractSimplicialComplex.RealizationCell K (faceDim τ) :=
      ⟨τ, card_eq_faceDim_add_one τ⟩
    let σc' : AbstractSimplicialComplex.RealizationCell S (faceDim τ + 1) :=
      ⟨σ', by have := card_eq_faceDim_add_one τ; have := hcod.2; omega⟩
    let τc' : AbstractSimplicialComplex.RealizationCell S (faceDim τ) :=
      ⟨τ', by rw [hcardτ]; exact card_eq_faceDim_add_one τ⟩
    rw [incidenceSign_eq_boundaryCell R σc' τc', incidenceSign_eq_boundaryCell R σc τc]
    have hvemb : ∀ i, σc'.vertexEmbedding i = WithBot.some (σc.vertexEmbedding i) := by
      have hmono2 : StrictMono (WithBot.some ∘ σc.vertexEmbedding) :=
        WithBot.coe_strictMono.comp σc.strictMono_vertexEmbedding
      have hr : Set.range σc'.vertexEmbedding = Set.range (WithBot.some ∘ σc.vertexEmbedding) := by
        rw [range_vertexEmbedding, Set.range_comp, range_vertexEmbedding, hσ, Finset.coe_image]
      exact fun i => congrFun ((σc'.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
        hmono2).mp hr) i
    obtain ⟨j, hj⟩ := (σc.exists_face_eq_iff_subset τc).mpr hcod.1
    have hj' : σc'.face j = τc' := by
      apply Subtype.ext; apply Subtype.ext
      have hjv := congrArg (fun c => c.1.1) hj
      rw [AbstractSimplicialComplex.RealizationCell.face_val] at hjv ⊢
      rw [hvemb j]
      change σ'.1.erase (WithBot.some (σc.vertexEmbedding j)) = τ'.1
      rw [hσ, hτ, erase_image_some]
      exact congrArg (Finset.image WithBot.some) hjv
    rw [← hj, ← hj', TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  · have hcod' : ¬ IsCodimOneFace τ' σ' := fun h =>
      hcod ⟨image_some_subset_iff.mp (by rw [← hτ, ← hσ]; exact h.1), by omega⟩
    rw [incidenceSign_eq_zero_of_not_codimOne R hcod,
      incidenceSign_eq_zero_of_not_codimOne R hcod']

/-- Explicit acyclic **discrete Morse matching** on `stellarSubdivide K τ`: for a chosen vertex
`a ∈ τ`, pairs `(ω, insert (some a) ω)` for every `ω ∈ S` with `⊥ ∈ ω`, `some a ∉ ω`, and
`ω ≠ insert ⊥ ((τ.erase a).image some)`. Every V-path has length `≤ 1`, and the critical faces are
`{s.image some | s ∈ K, s ≠ τ} ∪ {insert ⊥ ((τ.erase a).image some)}`. -/
def stellarMorseMatching {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) (a : ι) :
    DiscreteMorseMatching (stellarSubdivide K τ hmax.1 hcard) where
  pairs := {p | (⊥ : WithBot ι) ∈ p.1.1 ∧ (a : WithBot ι) ∉ p.1.1 ∧
    p.2.1 = insert (a : WithBot ι) p.1.1}
  codim_one := by
    rintro x y ⟨_, hax, hy⟩
    refine ⟨by rw [hy]; exact Finset.subset_insert _ _, ?_⟩
    rw [hy, Finset.card_insert_of_notMem hax]
  unique_upper := by
    rintro x y₁ y₂ ⟨_, _, hy₁⟩ ⟨_, _, hy₂⟩
    exact Subtype.ext (hy₁.trans hy₂.symm)
  unique_lower := by
    rintro x₁ x₂ y ⟨_, ha₁, hy₁⟩ ⟨_, ha₂, hy₂⟩
    apply Subtype.ext
    have h := congrArg (fun s => s.erase (a : WithBot ι)) (hy₁.symm.trans hy₂)
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
  disjoint_lower_upper := by
    rintro x y z ⟨_, _, hy⟩ ⟨_, hay, _⟩
    exact hay (by rw [hy]; exact Finset.mem_insert_self _ _)
  acyclic x h := by
    have hstep_dead : ∀ u v : TauCeti.SetLike.Face (stellarSubdivide K τ hmax.1 hcard),
        VStep (fun p q : TauCeti.SetLike.Face (stellarSubdivide K τ hmax.1 hcard) =>
          (⊥ : WithBot ι) ∈ p.1 ∧ (a : WithBot ι) ∉ p.1 ∧ q.1 = insert (a : WithBot ι) p.1)
          u v →
        ¬ ((⊥ : WithBot ι) ∈ v.1 ∧ (a : WithBot ι) ∉ v.1) := by
      rintro u v ⟨σ, ⟨_, hau, hσ⟩, ⟨hvσ, hcardv⟩, hvu⟩ ⟨_, hav⟩
      have hvsub : v.1 ⊆ u.1 := by
        intro z hz
        rcases Finset.mem_insert.mp (hσ ▸ hvσ hz) with rfl | hzu
        · exact (hav hz).elim
        · exact hzu
      have hcard_eq : v.1.card = u.1.card := by
        rw [hσ, Finset.card_insert_of_notMem hau] at hcardv; omega
      exact hvu (Subtype.ext (Finset.eq_of_subset_of_card_le hvsub hcard_eq.ge))
    have hhead : ∀ {p q : TauCeti.SetLike.Face (stellarSubdivide K τ hmax.1 hcard)},
        Relation.TransGen (VStep fun r s =>
          (⊥ : WithBot ι) ∈ r.1 ∧ (a : WithBot ι) ∉ r.1 ∧
            s.1 = insert (a : WithBot ι) r.1) p q →
        (⊥ : WithBot ι) ∈ p.1 ∧ (a : WithBot ι) ∉ p.1 := by
      intro p q hpq
      induction hpq with
      | single h1 => exact ⟨h1.choose_spec.1.1, h1.choose_spec.1.2.1⟩
      | tail _ _ ih => exact ih
    cases h with
    | single hs => exact hstep_dead x x hs ⟨hs.choose_spec.1.1, hs.choose_spec.1.2.1⟩
    | tail h1 hs => exact hstep_dead _ x hs (hhead h1)

private theorem isCritical_stellarMorseMatching_iff {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card)
    {a : ι} (ha : a ∈ τ)
    (ω : TauCeti.SetLike.Face (stellarSubdivide K τ hmax.1 hcard)) :
    IsCritical (stellarMorseMatching hmax hcard a) ω ↔
      (⊥ : WithBot ι) ∉ ω.1 ∨ ω.1 = insert ⊥ ((τ.erase a).image WithBot.some) := by
  let S := stellarSubdivide K τ hmax.1 hcard
  let V := stellarMorseMatching hmax hcard a
  constructor
  · intro ⟨hno_up, hno_lo⟩
    by_cases hbot : (⊥ : WithBot ι) ∈ ω.1
    · right
      rcases (mem_stellarSubdivide_iff hmax hcard ω.1).mp ω.2 with
        ⟨s, _, _, heq⟩ | ⟨ρ, hρss, hωeq⟩
      · exact (bot_notMem_image_some s (heq ▸ hbot)).elim
      · by_cases haρ : a ∈ ρ
        · exfalso
          let ρ' := ρ.erase a
          have hρ'ss : ρ' ⊂ τ := (Finset.erase_subset a ρ).trans_ssubset hρss
          have hmem' : insert (⊥ : WithBot ι) (ρ'.image WithBot.some) ∈ S :=
            (mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inr ⟨ρ', hρ'ss, rfl⟩)
          have hmatch : V.matchRel ⟨insert ⊥ (ρ'.image WithBot.some), hmem'⟩ ω := by
            refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
            · simp [ρ']
            · rw [hωeq, Finset.insert_comm, ← Finset.image_insert, Finset.insert_erase haρ]
          exact hno_lo ⟨insert ⊥ (ρ'.image WithBot.some), hmem'⟩ hmatch
        · by_cases heq : ρ = τ.erase a
          · rw [hωeq, heq]
          · exfalso
            have hins_ne : insert a ρ ≠ τ := fun h => heq (by
              have := congrArg (fun t => t.erase a) h
              simpa [Finset.erase_insert haρ] using this)
            have hins_ss : insert a ρ ⊂ τ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset ha hρss.subset, hins_ne⟩
            have hmem' : insert (⊥ : WithBot ι) ((insert a ρ).image WithBot.some) ∈ S :=
              (mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inr ⟨insert a ρ, hins_ss, rfl⟩)
            have hmatch : V.matchRel ω ⟨insert ⊥ ((insert a ρ).image WithBot.some), hmem'⟩ := by
              refine ⟨hbot, ?_, ?_⟩
              · rw [hωeq]; simp [haρ]
              · change insert (⊥ : WithBot ι) ((insert a ρ).image WithBot.some) =
                  insert (a : WithBot ι) ω.1
                rw [hωeq, Finset.image_insert, Finset.insert_comm]
            exact hno_up ⟨insert ⊥ ((insert a ρ).image WithBot.some), hmem'⟩ hmatch
    · exact Or.inl hbot
  · rintro (hbot | hωeq)
    · refine ⟨fun σ h => hbot h.1, fun τ' h => ?_⟩
      exact hbot (by rw [h.2.2]; exact Finset.mem_insert_of_mem h.1)
    · refine ⟨fun σ h => ?_, fun τ' h => ?_⟩
      · rcases (mem_stellarSubdivide_iff hmax hcard σ.1).mp σ.2 with
          ⟨s, _, _, heq⟩ | ⟨ρ, hρss, hσeq⟩
        · exact bot_notMem_image_some s (heq ▸ (h.2.2 ▸ Finset.mem_insert_of_mem h.1))
        · have hσeq' : σ.1 = insert ⊥ (τ.image WithBot.some) := by
            rw [h.2.2, hωeq, Finset.insert_comm, ← Finset.image_insert, Finset.insert_erase ha]
          have h1 := congrArg (fun t => t.erase (⊥ : WithBot ι)) (hσeq.symm.trans hσeq')
          simp only [Finset.erase_insert (bot_notMem_image_some _)] at h1
          exact hρss.ne (image_some_eq_iff.mp h1)
      · have ha_mem : (a : WithBot ι) ∈ ω.1 := by rw [h.2.2]; exact Finset.mem_insert_self _ _
        rw [hωeq] at ha_mem
        simp at ha_mem

private def starCritFace {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) {a : ι} (ha : a ∈ τ) :
    TauCeti.SetLike.Face (stellarSubdivide K τ hmax.1 hcard) :=
  ⟨insert ⊥ ((τ.erase a).image WithBot.some),
    (mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inr ⟨τ.erase a, Finset.erase_ssubset ha, rfl⟩)⟩

private theorem starCritFace_card {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) {a : ι} (ha : a ∈ τ) :
    (starCritFace hmax hcard ha).1.card = τ.card := by
  dsimp [starCritFace]
  rw [Finset.card_insert_of_notMem (bot_notMem_image_some _),
    Finset.card_image_of_injective _ WithBot.coe_injective, Finset.card_erase_of_mem ha]
  omega

/-- Because `stellarMorseMatching` admits no V-path of length `≥ 2`, `(δ ∘ h₀)^2 = 0`. -/
private theorem stellar_morseDelta_mul_morseH0_sq
    {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card) (a : ι)
    (R : Type v) [Ring R] :
    (morseDelta (stellarSubdivide K τ hmax.1 hcard) (stellarMorseMatching hmax hcard a) R *
      morseH0 (stellarSubdivide K τ hmax.1 hcard) (stellarMorseMatching hmax hcard a) R) ^ 2 =
      0 := by
  classical
  let S := stellarSubdivide K τ hmax.1 hcard
  let V := stellarMorseMatching hmax hcard a
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  ext y
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply]
  have hstep_no_h0 : ∀ u z : TauCeti.SetLike.Face S,
      ((morseDelta S V R * morseH0 S V R) (Finsupp.single u 1)) z ≠ 0 →
      morseH0 S V R (Finsupp.single z 1) = 0 := by
    intro u z hz
    rw [mul_apply_eq_comp] at hz
    by_cases hl : ∃ σ, V.matchRel u σ
    · obtain ⟨σ, hσ⟩ := hl
      rw [morseH0_single_of_match S V R hσ, map_smul, Finsupp.smul_apply, smul_eq_mul] at hz
      have hδne : (morseDelta S V R (Finsupp.single σ 1)) z ≠ 0 := fun h0 => hz (by simp [h0])
      rw [morseDelta_apply, Finsupp.sub_apply, totalBoundary_single_apply,
        morseD0_single_of_match S V R hσ, Finsupp.smul_apply, smul_eq_mul] at hδne
      have hzu : z ≠ u := by
        intro heq; subst heq; simp at hδne
      rw [Finsupp.single_eq_of_ne hzu, mul_zero, sub_zero] at hδne
      have hcod : IsCodimOneFace z σ := by
        by_contra hncod
        exact hδne (incidenceSign_eq_zero_of_not_codimOne R hncod)
      apply morseH0_single_of_not_lower S V R
      intro ω hω
      have hσ' : (⊥ : WithBot ι) ∈ u.1 ∧ (a : WithBot ι) ∉ u.1 ∧
          σ.1 = insert (a : WithBot ι) u.1 := hσ
      have hω' : (⊥ : WithBot ι) ∈ z.1 ∧ (a : WithBot ι) ∉ z.1 ∧
          ω.1 = insert (a : WithBot ι) z.1 := hω
      have hzsub : z.1 ⊆ u.1 := by
        intro v hv
        rcases Finset.mem_insert.mp (hσ'.2.2 ▸ hcod.1 hv) with rfl | hvu
        · exact (hω'.2.1 hv).elim
        · exact hvu
      have hceq : z.1.card = u.1.card := by
        have := hcod.2
        rw [hσ'.2.2, Finset.card_insert_of_notMem hσ'.2.1] at this; omega
      exact hzu (Subtype.ext (Finset.eq_of_subset_of_card_le hzsub hceq.ge))
    · rw [morseH0_single_of_not_lower S V R (fun σ hσ => hl ⟨σ, hσ⟩), map_zero,
        Finsupp.zero_apply] at hz
      exact (hz rfl).elim
  rw [sq, mul_apply_eq_comp]
  set v := (morseDelta S V R * morseH0 S V R) (Finsupp.single x 1)
  have hv_eq : v = ∑ z ∈ v.support, v z • Finsupp.single z 1 := by
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun z _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hv_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_apply_eq_comp,
    hstep_no_h0 x z (Finsupp.mem_support_iff.mp hz), map_zero, Finsupp.zero_apply, mul_zero]

/-- Two-term diamond sign identity from `∂²(Ω) = 0` on `⊤` for distinct vertices `u ≠ v` of `Ω`:
`ε(Ω, Ω \ {u}) * ε(Ω \ {u}, Ω \ {u, v}) + ε(Ω, Ω \ {v}) * ε(Ω \ {v}, Ω \ {u, v}) = 0`. -/
private theorem incidenceSign_diamond {κ : Type u} [LinearOrder κ] (R : Type v) [Ring R]
    (Ω : Finset κ) {u v : κ} (hu : u ∈ Ω) (hv : v ∈ Ω) (huv : u ≠ v) (hcard : 3 ≤ Ω.card) :
    let top := (⊤ : AbstractSimplicialComplex κ)
    let fΩ : TauCeti.SetLike.Face top := ⟨Ω, Finset.card_pos.mp (by omega)⟩
    let fu : TauCeti.SetLike.Face top := ⟨Ω.erase u, Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hu]; omega)⟩
    let fv : TauCeti.SetLike.Face top := ⟨Ω.erase v, Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv]; omega)⟩
    let fuv : TauCeti.SetLike.Face top := ⟨(Ω.erase u).erase v, Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu]; omega)⟩
    incidenceSign R fΩ fu * incidenceSign R fu fuv +
      incidenceSign R fΩ fv * incidenceSign R fv fuv = 0 := by
  classical
  let top := (⊤ : AbstractSimplicialComplex κ)
  let fΩ : TauCeti.SetLike.Face top := ⟨Ω, Finset.card_pos.mp (by omega)⟩
  let fu : TauCeti.SetLike.Face top := ⟨Ω.erase u, Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu]; omega)⟩
  let fv : TauCeti.SetLike.Face top := ⟨Ω.erase v, Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hv]; omega)⟩
  let fuv : TauCeti.SetLike.Face top := ⟨(Ω.erase u).erase v, Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu]; omega)⟩
  have hsq := LinearMap.congr_fun (totalBoundary_comp_totalBoundary top R) (Finsupp.single fΩ 1)
  have heval := congrArg (fun x : TotalChain top R => x fuv) hsq
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
    Finsupp.zero_apply] at heval
  set b := totalBoundary top R (Finsupp.single fΩ 1)
  have hb_eq : b = ∑ s ∈ b.support, b s • Finsupp.single s 1 := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hb_eq, map_sum, Finsupp.finsetSum_apply] at heval
  have hterm : ∀ s ∈ b.support,
      (totalBoundary top R (b s • Finsupp.single s 1)) fuv =
        incidenceSign R fΩ s * incidenceSign R s fuv := by
    intro s _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, totalBoundary_single_apply,
      totalBoundary_single_apply]
  rw [Finset.sum_congr rfl hterm] at heval
  have hsupp_eq : ∀ s : TauCeti.SetLike.Face top,
      incidenceSign R fΩ s * incidenceSign R s fuv ≠ 0 → s = fu ∨ s = fv := by
    intro s hs
    have hcod1 : IsCodimOneFace s fΩ := by
      by_contra h; exact hs (by rw [incidenceSign_eq_zero_of_not_codimOne R h, zero_mul])
    have hcod2 : IsCodimOneFace fuv s := by
      by_contra h; exact hs (by rw [incidenceSign_eq_zero_of_not_codimOne R h, mul_zero])
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hcod1.1]; have := hcod1.2; omega : 0 < (Ω \ s.1).card)
    have hwΩ : w ∈ Ω := (Finset.mem_sdiff.mp hw).1
    have hws : w ∉ s.1 := (Finset.mem_sdiff.mp hw).2
    have hseq : s.1 = Ω.erase w := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hcod1.1, hws⟩)
      have h1 : Ω.card = s.1.card + 1 := hcod1.2
      rw [Finset.card_erase_of_mem hwΩ]; omega
    have hwuv : w ∉ (Ω.erase u).erase v := fun hmem => hws (hcod2.1 hmem)
    by_cases hwu : w = u
    · left; exact Subtype.ext (by rw [hseq, hwu])
    · by_cases hwv : w = v
      · right; exact Subtype.ext (by rw [hseq, hwv])
      · exact (hwuv (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwΩ⟩⟩)).elim
  have hfu_ne_fv : fu ≠ fv := by
    intro h
    have hval : Ω.erase u = Ω.erase v := congrArg Subtype.val h
    have hmem : v ∈ Ω.erase v := hval ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hsum_eq :
      ∑ s ∈ b.support, incidenceSign R fΩ s * incidenceSign R s fuv =
        incidenceSign R fΩ fu * incidenceSign R fu fuv +
          incidenceSign R fΩ fv * incidenceSign R fv fuv := by
    have h1 : ∑ s ∈ b.support, incidenceSign R fΩ s * incidenceSign R s fuv =
        ∑ s ∈ b.support ∪ {fu, fv}, incidenceSign R fΩ s * incidenceSign R s fuv := by
      refine Finset.sum_subset Finset.subset_union_left fun s _ hnot => ?_
      have hb0 : b s = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [← totalBoundary_single_apply top R fΩ s]
      change b s * _ = 0
      rw [hb0, zero_mul]
    rw [h1]
    have h2 : ∑ s ∈ b.support ∪ {fu, fv}, incidenceSign R fΩ s * incidenceSign R s fuv =
        ∑ s ∈ ({fu, fv} : Finset (TauCeti.SetLike.Face top)),
          incidenceSign R fΩ s * incidenceSign R s fuv := by
      symm
      refine Finset.sum_subset Finset.subset_union_right fun s _ hnot => ?_
      by_contra hne
      rcases hsupp_eq s hne with rfl | rfl <;> exact hnot (by simp)
    rw [h2, Finset.sum_pair hfu_ne_fv]
  dsimp only
  rw [← hsum_eq]
  exact heval

/-- **General Homology Invariance under Maximal-Simplex Stellar Subdivision** (`main.tex:959-962`):
for any finite abstract simplicial complex `K`, maximal simplex `τ ∈ K` with `2 ≤ τ.card`, ring
`R`, and degree `k`, starring `τ` preserves simplicial homology:
`H_k(stellarSubdivide K τ; R) ≅ H_k(K; R)`. -/
def stellarSubdivide_homologyIso [Finite ι] {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card)
    (R : Type v) [Ring R] (k : ℕ) :
    simplicialHomology (stellarSubdivide K τ hmax.1 hcard) R k ≅
      simplicialHomology K R k := by
  classical
  have hne : τ.Nonempty := Finset.card_pos.mp (by omega)
  let a : ι := τ.min' hne
  have ha : a ∈ τ := Finset.min'_mem τ hne
  let S := stellarSubdivide K τ hmax.1 hcard
  let V := stellarMorseMatching hmax hcard a
  let top := (⊤ : AbstractSimplicialComplex (WithBot ι))
  let Ω : Finset (WithBot ι) := insert ⊥ (τ.image WithBot.some)
  have hΩcard : 3 ≤ Ω.card := by
    rw [Finset.card_insert_of_notMem (bot_notMem_image_some τ),
      Finset.card_image_of_injective _ WithBot.coe_injective]
    omega
  let fΩ : TauCeti.SetLike.Face top := ⟨Ω, Finset.card_pos.mp (by omega)⟩
  let fτimg : TauCeti.SetLike.Face top := ⟨τ.image WithBot.some,
    (Finset.card_pos.mp (by omega)).image WithBot.some⟩
  let fτ' : TauCeti.SetLike.Face top := ⟨(starCritFace hmax hcard ha).1,
    Finset.insert_nonempty _ _⟩
  let sgn : R := - (incidenceSign R fΩ fτ' * incidenceSign R fΩ fτimg)
  have hcod_τimg : IsCodimOneFace fτimg fΩ :=
    ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (bot_notMem_image_some τ)⟩
  have hcod_τ' : IsCodimOneFace fτ' fΩ := by
    have hτ'eq : fτ'.1 = Ω.erase (a : WithBot ι) := by
      dsimp [fτ', starCritFace, Ω]
      rw [Finset.erase_insert_of_ne (by simp), erase_image_some]
    have haΩ : (a : WithBot ι) ∈ Ω := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    refine ⟨by rw [hτ'eq]; exact Finset.erase_subset _ _, ?_⟩
    change Ω.card = fτ'.1.card + 1
    rw [hτ'eq, Finset.card_erase_of_mem haΩ]; omega
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp only [sgn]
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (incidenceSign R fΩ fτimg),
      incidenceSign_comm R hcod_τimg, mul_assoc, incidenceSign_mul_self R hcod_τimg, mul_one,
      incidenceSign_mul_self R hcod_τ']
  have hcell_map : ∀ n (c : AbstractSimplicialComplex.RealizationCell K n),
      ∃ d : CriticalCell S V n,
        (c.1.1 ≠ τ → d.1.1.1 = c.1.1.image WithBot.some) ∧
        (c.1.1 = τ → d.1.1 = starCritFace hmax hcard ha) := by
    intro n c
    by_cases hcτ : c.1.1 = τ
    · have hcard' : (starCritFace hmax hcard ha).1.card = n + 1 := by
        rw [starCritFace_card, ← hcτ, c.2]
      have hcrit : IsCritical V (starCritFace hmax hcard ha) :=
        (isCritical_stellarMorseMatching_iff hmax hcard ha _).mpr (Or.inr rfl)
      exact ⟨⟨⟨starCritFace hmax hcard ha, hcard'⟩, hcrit⟩,
        fun h => (h hcτ).elim, fun _ => rfl⟩
    · have hmem : c.1.1.image WithBot.some ∈ S :=
        (mem_stellarSubdivide_iff hmax hcard _).mpr (Or.inl ⟨c.1.1, c.1.2, hcτ, rfl⟩)
      have hcard' : (c.1.1.image WithBot.some).card = n + 1 := by
        rw [Finset.card_image_of_injective _ WithBot.coe_injective, c.2]
      have hcrit : IsCritical V ⟨c.1.1.image WithBot.some, hmem⟩ :=
        (isCritical_stellarMorseMatching_iff hmax hcard ha _).mpr
          (Or.inl (bot_notMem_image_some c.1.1))
      exact ⟨⟨⟨⟨c.1.1.image WithBot.some, hmem⟩, hcard'⟩, hcrit⟩,
        fun _ => rfl, fun h => (hcτ h).elim⟩
  let toCrit : ∀ n, AbstractSimplicialComplex.RealizationCell K n → CriticalCell S V n :=
    fun n c => Classical.choose (hcell_map n c)
  have htoCrit_ne : ∀ n (c : AbstractSimplicialComplex.RealizationCell K n),
      c.1.1 ≠ τ → (toCrit n c).1.1.1 = c.1.1.image WithBot.some :=
    fun n c h => (Classical.choose_spec (hcell_map n c)).1 h
  have htoCrit_eq : ∀ n (c : AbstractSimplicialComplex.RealizationCell K n),
      c.1.1 = τ → (toCrit n c).1.1 = starCritFace hmax hcard ha :=
    fun n c h => (Classical.choose_spec (hcell_map n c)).2 h
  have hcell_inv : ∀ n (d : CriticalCell S V n),
      ∃ c : AbstractSimplicialComplex.RealizationCell K n, toCrit n c = d := by
    intro n d
    rcases (isCritical_stellarMorseMatching_iff hmax hcard ha d.1.1).mp d.2 with hbot | hdτ'
    · rcases (mem_stellarSubdivide_iff hmax hcard d.1.1.1).mp d.1.1.2 with
        ⟨s, hsK, hne, hdeq⟩ | ⟨ρ, _, hdeq⟩
      · have hscard : s.card = n + 1 := by
          have := d.1.2
          rw [hdeq, Finset.card_image_of_injective _ WithBot.coe_injective] at this
          exact this
        refine ⟨⟨⟨s, hsK⟩, hscard⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
        rw [htoCrit_ne n ⟨⟨s, hsK⟩, hscard⟩ hne, hdeq]
      · exact (hbot (hdeq ▸ Finset.mem_insert_self _ _)).elim
    · have hτcard : τ.card = n + 1 := by
        have := d.1.2; rw [hdτ'] at this
        have hst := starCritFace_card hmax hcard ha; dsimp [starCritFace] at hst; omega
      refine ⟨⟨⟨τ, hmax.1⟩, hτcard⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      rw [htoCrit_eq n ⟨⟨τ, hmax.1⟩, hτcard⟩ rfl]
      exact hdτ'.symm
  have htoCrit_inj : ∀ n, Function.Injective (toCrit n) := by
    intro n c₁ c₂ heq
    by_cases h1 : c₁.1.1 = τ <;> by_cases h2 : c₂.1.1 = τ
    · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
    · have hval := congrArg (fun d : CriticalCell S V n => d.1.1.1) heq
      rw [htoCrit_eq n c₁ h1, htoCrit_ne n c₂ h2] at hval
      exact (bot_notMem_image_some c₂.1.1 (hval ▸ Finset.mem_insert_self _ _)).elim
    · have hval := congrArg (fun d : CriticalCell S V n => d.1.1.1) heq
      rw [htoCrit_ne n c₁ h1, htoCrit_eq n c₂ h2] at hval
      exact (bot_notMem_image_some c₁.1.1 (hval.symm ▸ Finset.mem_insert_self _ _)).elim
    · have hval := congrArg (fun d : CriticalCell S V n => d.1.1.1) heq
      rw [htoCrit_ne n c₁ h1, htoCrit_ne n c₂ h2] at hval
      exact Subtype.ext (Subtype.ext (image_some_eq_iff.mp hval))
  let cellEquiv : ∀ n, AbstractSimplicialComplex.RealizationCell K n ≃ CriticalCell S V n :=
    fun n => Equiv.ofBijective (toCrit n) ⟨htoCrit_inj n, hcell_inv n⟩
  let φ : ∀ n, TauCeti.OrderedSimplicialChain K R n →ₗ[R] CriticalChain S V R n := fun n =>
    Finsupp.linearCombination R fun c =>
      (if c.1.1 = τ then sgn else (1 : R)) • Finsupp.single (cellEquiv n c) 1
  let ψ : ∀ n, CriticalChain S V R n →ₗ[R] TauCeti.OrderedSimplicialChain K R n := fun n =>
    Finsupp.linearCombination R fun d =>
      (if ((cellEquiv n).symm d).1.1 = τ then sgn else (1 : R)) •
        Finsupp.single ((cellEquiv n).symm d) 1
  have hψφ : ∀ n, ψ n ∘ₗ φ n = LinearMap.id := by
    intro n
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      φ, ψ, Finsupp.linearCombination_single, map_smul, Equiv.symm_apply_apply, smul_smul]
    split_ifs <;> simp [hsgn_sq]
  have hφψ : ∀ n, φ n ∘ₗ ψ n = LinearMap.id := by
    intro n
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      φ, ψ, Finsupp.linearCombination_single, map_smul, Equiv.apply_symm_apply, smul_smul]
    split_ifs <;> simp [hsgn_sq]
  have hcomm : ∀ n,
      criticalBoundary S V R n ∘ₗ φ (n + 1) =
        φ n ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R n := by
    intro n
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    ext d
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      TauCeti.OrderedSimplicialChain.boundary_single_one]
    have hφc : φ (n + 1) (Finsupp.single c 1) =
        (if c.1.1 = τ then sgn else (1 : R)) • Finsupp.single (cellEquiv (n + 1) c) 1 := by
      simp [φ]
    rw [hφc, map_smul, Finsupp.smul_apply, smul_eq_mul]
    set c₀ := (cellEquiv n).symm d
    have hd_eq : d = cellEquiv n c₀ := ((cellEquiv n).apply_symm_apply d).symm
    have hRHS : (φ n (TauCeti.OrderedSimplicialChain.boundaryCell R c)) d =
        (if c₀.1.1 = τ then sgn else (1 : R)) *
          TauCeti.OrderedSimplicialChain.boundaryCell R c c₀ := by
      have hbd_sum : TauCeti.OrderedSimplicialChain.boundaryCell R c =
          ∑ x ∈ (TauCeti.OrderedSimplicialChain.boundaryCell R c).support,
            (TauCeti.OrderedSimplicialChain.boundaryCell R c x) • Finsupp.single x 1 := by
        conv_lhs => rw [← Finsupp.sum_single (TauCeti.OrderedSimplicialChain.boundaryCell R c)]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun x _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [hbd_sum]
      rw [map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ x ∈ (TauCeti.OrderedSimplicialChain.boundaryCell R c).support,
          (φ n (TauCeti.OrderedSimplicialChain.boundaryCell R c x • Finsupp.single x 1)) d =
            if x = c₀ then
              (TauCeti.OrderedSimplicialChain.boundaryCell R c x) *
                (if x.1.1 = τ then sgn else (1 : R))
            else 0 := by
        intro x _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        simp only [φ, Finsupp.linearCombination_single, one_smul, Finsupp.smul_apply, smul_eq_mul]
        by_cases hxc : x = c₀
        · subst hxc; simp [hd_eq]
        · simp only [hxc, ↓reduceIte]
          have hne : d ≠ cellEquiv n x := fun h =>
            hxc ((cellEquiv n).injective (hd_eq.symm.trans h)).symm
          rw [Finsupp.single_eq_of_ne hne, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun x =>
        TauCeti.OrderedSimplicialChain.boundaryCell R c x *
          (if x.1.1 = τ then sgn else (1 : R)))]
      by_cases hmem : c₀ ∈ (TauCeti.OrderedSimplicialChain.boundaryCell R c).support
      · simp only [hmem, ↓reduceIte]
        by_cases hc₀τ : c₀.1.1 = τ
        · exfalso
          have hnot0 := Finsupp.mem_support_iff.mp hmem
          have hsub : c₀.1.1 ⊆ c.1.1 := by
            by_contra hns
            exact hnot0 (TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R
              c c₀ hns)
          have hceq := hmax.2 c.1.1 c.1.2 (hc₀τ ▸ hsub)
          have h1 := c.2; have h0 := c₀.2; rw [hceq, ← hc₀τ] at h1; omega
        · simp [hc₀τ]
      · simp only [hmem, ↓reduceIte]
        rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    rw [hRHS]
    have hc₀_ne_τ : c₀.1.1 ≠ τ ∨ TauCeti.OrderedSimplicialChain.boundaryCell R c c₀ = 0 := by
      by_cases hc₀τ : c₀.1.1 = τ
      · right
        apply TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R c c₀
        intro hsub
        have hceq := hmax.2 c.1.1 c.1.2 (hc₀τ ▸ hsub)
        have h1 := c.2; have h0 := c₀.2; rw [hceq, ← hc₀τ] at h1; omega
      · exact Or.inl hc₀τ
    have hcrit_eval :
        criticalBoundary S V R n (Finsupp.single (cellEquiv (n + 1) c) 1) d =
          (morseDelta S V R (Finsupp.single (cellEquiv (n + 1) c).1.1 1)) d.1.1 -
            ((morseDelta S V R * morseH0 S V R)
              (morseDelta S V R (Finsupp.single (cellEquiv (n + 1) c).1.1 1))) d.1.1 := by
      rw [criticalBoundary_single_apply_eq_vpath_sum]
      set N := Nat.card (TauCeti.SetLike.Face S)
      have hNge2 : 2 ≤ N := by
        have : Fintype (TauCeti.SetLike.Face S) := Fintype.ofFinite _
        rw [show N = Fintype.card (TauCeti.SetLike.Face S) from Nat.card_eq_fintype_card]
        have h1 : (⟨{⊥}, S.singleton_mem ⊥⟩ : TauCeti.SetLike.Face S) ≠
            ⟨{(a : WithBot ι)}, S.singleton_mem (a : WithBot ι)⟩ := by
          intro h; have := congrArg Subtype.val h; simp at this
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, h1⟩
      have hsplit : Finset.range N = Finset.range 2 ∪ Finset.Ico 2 N := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 N) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finsupp.add_apply]
      have htail0 :
          (∑ j ∈ Finset.Ico 2 N,
            ((-(morseDelta S V R * morseH0 S V R)) ^ j)
              (morseDelta S V R (Finsupp.single (cellEquiv (n + 1) c).1.1 1))) d.1.1 = 0 := by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
        rw [neg_pow, pow_add (morseDelta S V R * morseH0 S V R),
          stellar_morseDelta_mul_morseH0_sq hmax hcard a R, zero_mul,
          mul_zero, LinearMap.zero_apply, Finsupp.zero_apply]
      rw [htail0, add_zero, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        one_apply_eq_self, LinearMap.neg_apply, Finsupp.add_apply, Finsupp.neg_apply,
        sub_eq_add_neg]
    rw [hcrit_eval, morseDelta_apply,
      morseD0_single_of_not_upper S V R (cellEquiv (n + 1) c).2.2, sub_zero,
      ← incidenceSign_eq_boundaryCell R c c₀]
    by_cases hcτ : c.1.1 = τ
    · simp only [hcτ, ↓reduceIte]
      have hce_eq : (cellEquiv (n + 1) c).1.1 = starCritFace hmax hcard ha :=
        htoCrit_eq (n + 1) c hcτ
      rw [hce_eq]
      by_cases hc₀_sub : c₀.1.1 ⊆ τ
      · have hc₀_ne : c₀.1.1 ≠ τ := fun h => by
          have h1 := c.2; have h0 := c₀.2; rw [hcτ, ← h] at h1; omega
        simp only [hc₀_ne, ↓reduceIte, one_mul]
        have hd_val : d.1.1.1 = c₀.1.1.image WithBot.some := by
          rw [hd_eq]; exact htoCrit_ne n c₀ hc₀_ne
        have hdiff_card : (τ \ c₀.1.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hc₀_sub, ← hcτ, c.2, c₀.2]; omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have huτ : u ∈ τ := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
        have huc₀ : u ∉ c₀.1.1 := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
        have hc₀_erase : c₀.1.1 = τ.erase u := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hc₀_sub, huc₀⟩)
          rw [Finset.card_erase_of_mem huτ, ← hcτ, c.2, c₀.2]; omega
        set tb := totalBoundary S R (Finsupp.single (starCritFace hmax hcard ha) 1)
        have htb_sum : tb = ∑ s ∈ tb.support, tb s • Finsupp.single s 1 := by
          conv_lhs => rw [← Finsupp.sum_single tb]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hterm_s : ∀ s : TauCeti.SetLike.Face S,
            ((morseDelta S V R * morseH0 S V R) (tb s • Finsupp.single s 1)) d.1.1 =
              if h : ∃ σ, V.matchRel s σ then
                let σ := Classical.choose h
                incidenceSign R (starCritFace hmax hcard ha) s *
                  incidenceSign R σ s * incidenceSign R σ d.1.1
              else 0 := by
          intro s
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_apply_eq_comp]
          split_ifs with hex
          · set σ := Classical.choose hex
            have hσ : V.matchRel s σ := Classical.choose_spec hex
            have hds : d.1.1 ≠ s := fun heq =>
              bot_notMem_image_some c₀.1.1 (hd_val ▸ (heq ▸ hσ.1))
            rw [morseH0_single_of_match S V R hσ, map_smul, Finsupp.smul_apply, smul_eq_mul,
              morseDelta_apply, Finsupp.sub_apply, totalBoundary_single_apply S R σ d.1.1,
              morseD0_single_of_match S V R hσ, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne hds, mul_zero, sub_zero]
            have htb_s : tb s = incidenceSign R (starCritFace hmax hcard ha) s :=
              totalBoundary_single_apply S R _ s
            rw [htb_s, mul_assoc]
          · rw [morseH0_single_of_not_lower S V R (fun σ hσ => hex ⟨σ, hσ⟩), map_zero,
              Finsupp.zero_apply, mul_zero]
        have hLHS_step :
            ((morseDelta S V R * morseH0 S V R) tb) d.1.1 =
              ∑ s ∈ tb.support,
                if h : ∃ σ, V.matchRel s σ then
                  incidenceSign R (starCritFace hmax hcard ha) s *
                    incidenceSign R (Classical.choose h) s *
                      incidenceSign R (Classical.choose h) d.1.1
                else 0 := by
          conv_lhs => rw [htb_sum]
          rw [map_sum, Finsupp.finsetSum_apply]
          exact Finset.sum_congr rfl fun s _ => hterm_s s
        rw [hLHS_step, totalBoundary_single_apply]
        have hΩ_bot : Ω.erase ⊥ = fτimg.1 := Finset.erase_insert (bot_notMem_image_some τ)
        have hΩ_a : Ω.erase (a : WithBot ι) = fτ'.1 := by
          dsimp [Ω, fτ', starCritFace]
          rw [Finset.erase_insert_of_ne (by simp), erase_image_some]
        let fd_top : TauCeti.SetLike.Face top := ⟨d.1.1.1, (S.isRelLowerSet_faces d.1.1.2).1⟩
        have hbridgeK : incidenceSign R c.1 c₀.1 = incidenceSign R fτimg fd_top :=
          (incidenceSign_image_some (K := K) (S := top) R (σ := c.1) (τ := c₀.1)
            (σ' := fτimg) (τ' := fd_top) (by dsimp [fτimg]; rw [hcτ]) hd_val).symm
        by_cases hua : u = a
        · have hsum0 :
              ∑ s ∈ tb.support,
                (if h : ∃ σ, V.matchRel s σ then
                  incidenceSign R (starCritFace hmax hcard ha) s *
                    incidenceSign R (Classical.choose h) s *
                      incidenceSign R (Classical.choose h) d.1.1
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            split_ifs with hex
            · set σ := Classical.choose hex
              have hσ : V.matchRel s σ := Classical.choose_spec hex
              have hnot_cod : ¬ IsCodimOneFace d.1.1 σ := by
                intro hcod
                have hsub1 : (τ.erase a).image WithBot.some ⊆ σ.1 := by
                  rw [← hua, ← hc₀_erase, ← hd_val]; exact hcod.1
                have haσ : (a : WithBot ι) ∈ σ.1 := by
                  rw [hσ.2.2]; exact Finset.mem_insert_self _ _
                have hbotσ : (⊥ : WithBot ι) ∈ σ.1 := by
                  rw [hσ.2.2]; exact Finset.mem_insert_of_mem hσ.1
                have hΩsub : Ω ⊆ σ.1 := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hbotσ
                  · obtain ⟨y, hyτ, rfl⟩ := Finset.mem_image.mp hx'
                    by_cases hya : y = a
                    · rwa [hya]
                    · exact hsub1 (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hya, hyτ⟩))
                have hle := Finset.card_le_card hΩsub
                have hΩc : Ω.card = τ.card + 1 := by
                  dsimp [Ω]
                  rw [Finset.card_insert_of_notMem (bot_notMem_image_some τ),
                    Finset.card_image_of_injective _ WithBot.coe_injective]
                have hσc : σ.1.card = τ.card := by
                  have h1 := hcod.2
                  rw [hd_val, Finset.card_image_of_injective _ WithBot.coe_injective,
                    hc₀_erase, Finset.card_erase_of_mem huτ] at h1
                  omega
                omega
              rw [incidenceSign_eq_zero_of_not_codimOne R hnot_cod, mul_zero]
            · rfl
          rw [hsum0, sub_zero, hbridgeK,
            incidenceSign_eq_of_val_eq (K := S) (L := top) R (σ₂ := fτ') (τ₂ := fd_top) rfl rfl]
          have hΩ_bota : (Ω.erase ⊥).erase (a : WithBot ι) = fd_top.1 := by
            rw [hΩ_bot, hd_val, hc₀_erase, hua]
            exact erase_image_some τ a
          have hd_top := incidenceSign_diamond R Ω (u := ⊥) (v := (a : WithBot ι))
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)) (by simp) hΩcard
          have hd1 : incidenceSign R fΩ fτimg * incidenceSign R fτimg fd_top +
              incidenceSign R fΩ fτ' * incidenceSign R fτ' fd_top = 0 := by
            dsimp only at hd_top
            rw [← hd_top]
            congr 1
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_bot.symm)
                (incidenceSign_eq_of_val_eq R hΩ_bot.symm hΩ_bota.symm)
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_a.symm)
                (incidenceSign_eq_of_val_eq R hΩ_a.symm hΩ_bota.symm)
          have hneg_eq : incidenceSign R fΩ fτ' * incidenceSign R fτ' fd_top =
              - (incidenceSign R fΩ fτimg * incidenceSign R fτimg fd_top) :=
            eq_neg_of_add_eq_zero_right hd1
          dsimp only [sgn]
          rw [incidenceSign_comm R hcod_τ', neg_mul, mul_assoc, hneg_eq, mul_neg, neg_neg,
            ← mul_assoc, incidenceSign_mul_self R hcod_τimg, one_mul]
        · let ρu : Finset (WithBot ι) := insert ⊥ (((τ.erase a).erase u).image WithBot.some)
          let σu : Finset (WithBot ι) := insert ⊥ ((τ.erase u).image WithBot.some)
          have hρu_mem : ρu ∈ S := (mem_stellarSubdivide_iff hmax hcard _).mpr
            (Or.inr ⟨(τ.erase a).erase u,
              (Finset.erase_subset u _).trans_ssubset (Finset.erase_ssubset ha), rfl⟩)
          have hσu_mem : σu ∈ S := (mem_stellarSubdivide_iff hmax hcard _).mpr
            (Or.inr ⟨τ.erase u, Finset.erase_ssubset huτ, rfl⟩)
          let fρu : TauCeti.SetLike.Face S := ⟨ρu, hρu_mem⟩
          let fσu : TauCeti.SetLike.Face S := ⟨σu, hσu_mem⟩
          have hmatch_u : V.matchRel fρu fσu := by
            refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
            · simp only [fρu, ρu, Finset.mem_insert, Finset.mem_image, WithBot.coe_eq_coe,
                Finset.mem_erase, not_or, not_exists, not_and]
              exact ⟨by simp, fun x hx heq => hx.2.1 heq⟩
            · dsimp [fσu, σu, fρu, ρu]
              rw [Finset.insert_comm, ← Finset.image_insert, Finset.erase_right_comm,
                Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hua, ha⟩)]
          have huniq_s : ∀ s : TauCeti.SetLike.Face S,
              (∃ σ, V.matchRel s σ) →
              IsCodimOneFace s (starCritFace hmax hcard ha) →
              (∀ σ, V.matchRel s σ → IsCodimOneFace d.1.1 σ) →
              s = fρu := by
            intro s ⟨σ, hσ⟩ _ hcod_d
            have hcd := hcod_d σ hσ
            have hs_eq : s.1 = σ.1.erase (a : WithBot ι) := by
              rw [hσ.2.2, Finset.erase_insert hσ.2.1]
            have hσ_eq : σ.1 = σu := by
              have hsub : σu ⊆ σ.1 := by
                refine Finset.insert_subset (by rw [hσ.2.2]; exact Finset.mem_insert_of_mem hσ.1)
                  ?_
                rw [← hc₀_erase, ← hd_val]; exact hcd.1
              have hsc : σ.1.card = σu.card := by
                have h1 := hcd.2; rw [hd_val, hc₀_erase] at h1
                dsimp [σu]; rw [Finset.card_insert_of_notMem (bot_notMem_image_some _), h1]
              exact (Finset.eq_of_subset_of_card_le hsub hsc.le).symm
            apply Subtype.ext
            rw [hs_eq, hσ_eq]
            dsimp [σu, fρu, ρu]
            rw [Finset.erase_insert_of_ne (by simp), erase_image_some, Finset.erase_right_comm]
          have hsum_single :
              ∑ s ∈ tb.support,
                (if h : ∃ σ, V.matchRel s σ then
                  incidenceSign R (starCritFace hmax hcard ha) s *
                    incidenceSign R (Classical.choose h) s *
                      incidenceSign R (Classical.choose h) d.1.1
                else 0) =
              incidenceSign R (starCritFace hmax hcard ha) fρu *
                incidenceSign R fσu fρu * incidenceSign R fσu d.1.1 := by
            by_cases h0 : incidenceSign R (starCritFace hmax hcard ha) fρu = 0
            · rw [h0, zero_mul, zero_mul]
              refine Finset.sum_eq_zero fun s _ => ?_
              split_ifs with hex
              · set σ := Classical.choose hex
                have hσ : V.matchRel s σ := Classical.choose_spec hex
                by_cases hcs : IsCodimOneFace s (starCritFace hmax hcard ha)
                · by_cases hcd : IsCodimOneFace d.1.1 σ
                  · rw [huniq_s s hex hcs (fun σ' hσ' => by rw [V.unique_upper hσ' hσ]; exact hcd),
                      h0, zero_mul, zero_mul]
                  · rw [incidenceSign_eq_zero_of_not_codimOne R hcd, mul_zero]
                · rw [incidenceSign_eq_zero_of_not_codimOne R hcs, zero_mul, zero_mul]
              · rfl
            · have hmem : fρu ∈ tb.support := by
                rw [Finsupp.mem_support_iff, totalBoundary_single_apply]; exact h0
              rw [Finset.sum_eq_single fρu]
              · have hex : ∃ σ, V.matchRel fρu σ := ⟨fσu, hmatch_u⟩
                simp only [hex, ↓reduceDIte]
                rw [V.unique_upper (Classical.choose_spec hex) hmatch_u]
              · intro s _ hsne
                split_ifs with hex
                · set σ := Classical.choose hex
                  have hσ : V.matchRel s σ := Classical.choose_spec hex
                  by_cases hcs : IsCodimOneFace s (starCritFace hmax hcard ha)
                  · by_cases hcd : IsCodimOneFace d.1.1 σ
                    · exact (hsne (huniq_s s hex hcs fun σ' hσ' => by
                        rw [V.unique_upper hσ' hσ]; exact hcd)).elim
                    · rw [incidenceSign_eq_zero_of_not_codimOne R hcd, mul_zero]
                  · rw [incidenceSign_eq_zero_of_not_codimOne R hcs, zero_mul, zero_mul]
                · rfl
              · intro hnot; exact (hnot hmem).elim
          have hfirst0 : incidenceSign R (starCritFace hmax hcard ha) d.1.1 = 0 := by
            apply incidenceSign_eq_zero_of_not_codimOne R
            intro hcod
            have ha_mem : (a : WithBot ι) ∈ d.1.1.1 := by
              rw [hd_val, hc₀_erase]
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hua, ha⟩)
            have ha_not : (a : WithBot ι) ∉ (starCritFace hmax hcard ha).1 := by
              dsimp [starCritFace]; simp
            exact ha_not (hcod.1 ha_mem)
          rw [hsum_single, hfirst0, zero_sub, hbridgeK]
          let fσu_top : TauCeti.SetLike.Face top := ⟨σu, Finset.insert_nonempty _ _⟩
          let fρu_top : TauCeti.SetLike.Face top := ⟨ρu, Finset.insert_nonempty _ _⟩
          have hΩ_u : Ω.erase (u : WithBot ι) = σu := by
            dsimp [Ω, σu]
            rw [Finset.erase_insert_of_ne (by simp), erase_image_some]
          have hΩ_botu : (Ω.erase ⊥).erase (u : WithBot ι) = fd_top.1 := by
            rw [hΩ_bot, hd_val, hc₀_erase]
            exact erase_image_some τ u
          have hΩ_au : (Ω.erase (a : WithBot ι)).erase (u : WithBot ι) = ρu := by
            rw [hΩ_a]; dsimp [fτ', starCritFace, ρu]
            rw [Finset.erase_insert_of_ne (by simp), erase_image_some]
          have hdia1 := incidenceSign_diamond R Ω (u := ⊥) (v := (u : WithBot ι))
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huτ)) (by simp) hΩcard
          have hdia2 := incidenceSign_diamond R Ω (u := (a : WithBot ι)) (v := (u : WithBot ι))
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huτ))
            (by simpa [WithBot.coe_eq_coe] using Ne.symm hua) hΩcard
          have heq1 : incidenceSign R fΩ fτimg * incidenceSign R fτimg fd_top +
              incidenceSign R fΩ fσu_top * incidenceSign R fσu_top fd_top = 0 := by
            dsimp only at hdia1
            rw [← hdia1]
            congr 1
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_bot.symm)
                (incidenceSign_eq_of_val_eq R hΩ_bot.symm hΩ_botu.symm)
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_u.symm)
                (incidenceSign_eq_of_val_eq R hΩ_u.symm hΩ_botu.symm)
          have heq2 : incidenceSign R fΩ fτ' * incidenceSign R fτ' fρu_top +
              incidenceSign R fΩ fσu_top * incidenceSign R fσu_top fρu_top = 0 := by
            dsimp only at hdia2
            rw [← hdia2]
            congr 1
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_a.symm)
                (incidenceSign_eq_of_val_eq R hΩ_a.symm hΩ_au.symm)
            · exact congrArg₂ (· * ·) (incidenceSign_eq_of_val_eq R rfl hΩ_u.symm)
                (incidenceSign_eq_of_val_eq R hΩ_u.symm hΩ_au.symm)
          have hcod_ρu : IsCodimOneFace fρu_top fσu_top := by
            refine ⟨?_, ?_⟩
            · dsimp [fρu_top, fσu_top, ρu, σu]
              refine Finset.insert_subset_insert _ (Finset.image_subset_image ?_)
              rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _
            · dsimp [fρu_top, fσu_top, ρu, σu]
              rw [Finset.card_insert_of_notMem (bot_notMem_image_some _),
                Finset.card_insert_of_notMem (bot_notMem_image_some _),
                Finset.card_image_of_injective _ WithBot.coe_injective,
                Finset.card_image_of_injective _ WithBot.coe_injective,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hua, huτ⟩),
                Finset.card_erase_of_mem ha, Finset.card_erase_of_mem huτ]; omega
          rw [incidenceSign_eq_of_val_eq (K := S) (L := top) R (σ₂ := fτ') (τ₂ := fρu_top) rfl rfl,
            incidenceSign_eq_of_val_eq (K := S) (L := top) R (σ₂ := fσu_top) (τ₂ := fρu_top) rfl
              rfl,
            incidenceSign_eq_of_val_eq (K := S) (L := top) R (σ₂ := fσu_top) (τ₂ := fd_top) rfl rfl]
          have hstep2 : incidenceSign R fτ' fρu_top * incidenceSign R fσu_top fρu_top =
              - (incidenceSign R fΩ fτ' * incidenceSign R fΩ fσu_top) := by
            have h1 := eq_neg_of_add_eq_zero_left heq2
            have h2 := congrArg (fun t => incidenceSign R fΩ fτ' * t *
              incidenceSign R fσu_top fρu_top) h1
            rw [← mul_assoc (incidenceSign R fΩ fτ'), incidenceSign_mul_self R hcod_τ', one_mul,
              mul_neg, neg_mul, mul_assoc (incidenceSign R fΩ fτ'),
              mul_assoc (incidenceSign R fΩ fσu_top), incidenceSign_mul_self R hcod_ρu,
              mul_one] at h2
            exact h2
          have hstep1 : incidenceSign R fΩ fσu_top * incidenceSign R fσu_top fd_top =
              - (incidenceSign R fΩ fτimg * incidenceSign R fτimg fd_top) :=
            eq_neg_of_add_eq_zero_right heq1
          dsimp only [sgn]
          rw [neg_mul_neg, hstep2, neg_mul, mul_neg,
            mul_assoc (incidenceSign R fΩ fτ') (incidenceSign R fΩ fσu_top),
            hstep1, mul_neg, mul_neg, neg_neg,
            ← mul_assoc (incidenceSign R fΩ fτ' * incidenceSign R fΩ fτimg),
            mul_assoc (incidenceSign R fΩ fτ') (incidenceSign R fΩ fτimg),
            incidenceSign_comm R hcod_τimg (incidenceSign R fΩ fτ'),
            ← mul_assoc (incidenceSign R fΩ fτ') (incidenceSign R fΩ fτ'),
            incidenceSign_mul_self R hcod_τ', one_mul,
            ← mul_assoc (incidenceSign R fΩ fτimg),
            incidenceSign_mul_self R hcod_τimg, one_mul]
      · have hK0 : incidenceSign R c.1 c₀.1 = 0 :=
          incidenceSign_eq_zero_of_not_codimOne R fun h => hc₀_sub (hcτ ▸ h.1)
        rw [hK0, mul_zero]
        have hd_val : d.1.1.1 = c₀.1.1.image WithBot.some := by
          rw [hd_eq]; exact htoCrit_ne n c₀ fun h => hc₀_sub (by rw [h])
        have h1 : totalBoundary S R (Finsupp.single (starCritFace hmax hcard ha) 1) d.1.1 = 0 := by
          rw [totalBoundary_single_apply]
          apply incidenceSign_eq_zero_of_not_codimOne R
          intro hcod
          apply hc₀_sub; intro x hx
          have hx' : (x : WithBot ι) ∈ (starCritFace hmax hcard ha).1 :=
            hcod.1 (hd_val ▸ Finset.mem_image_of_mem _ hx)
          dsimp [starCritFace] at hx'
          rcases Finset.mem_insert.mp hx' with hbot | himg
          · simp at hbot
          · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            rw [← WithBot.coe_injective hyx]; exact (Finset.mem_erase.mp hy).2
        have h2 : ((morseDelta S V R * morseH0 S V R)
            (totalBoundary S R (Finsupp.single (starCritFace hmax hcard ha) 1))) d.1.1 = 0 := by
          set tb := totalBoundary S R (Finsupp.single (starCritFace hmax hcard ha) 1)
          have htb_sum : tb = ∑ s ∈ tb.support, tb s • Finsupp.single s 1 := by
            conv_lhs => rw [← Finsupp.sum_single tb]
            rw [Finsupp.sum]
            refine Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [htb_sum, map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_apply_eq_comp]
          by_cases hex : ∃ σ, V.matchRel s σ
          · obtain ⟨σ, hσ⟩ := hex
            have hds : d.1.1 ≠ s := fun heq =>
              bot_notMem_image_some c₀.1.1 (hd_val ▸ (heq ▸ hσ.1))
            rw [morseH0_single_of_match S V R hσ, map_smul, Finsupp.smul_apply, smul_eq_mul,
              morseDelta_apply, Finsupp.sub_apply, totalBoundary_single_apply S R σ d.1.1,
              morseD0_single_of_match S V R hσ, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne hds, mul_zero, sub_zero]
            have hnot_cod : ¬ IsCodimOneFace d.1.1 σ := by
              intro hcod
              have hs_sub : s.1 ⊆ (starCritFace hmax hcard ha).1 := by
                by_contra hns
                have htb0 : tb s = 0 := by
                  rw [totalBoundary_single_apply]
                  exact incidenceSign_eq_zero_of_not_codimOne R fun h => hns h.1
                exact Finsupp.mem_support_iff.mp hs htb0
              apply hc₀_sub; intro x hx
              rcases Finset.mem_insert.mp (hσ.2.2 ▸ hcod.1 (hd_val ▸ Finset.mem_image_of_mem _ hx))
                with hxa | hxs
              · rw [WithBot.coe_injective hxa]; exact ha
              · have hx' := hs_sub hxs
                dsimp [starCritFace] at hx'
                rcases Finset.mem_insert.mp hx' with hbot | himg
                · simp at hbot
                · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
                  rw [← WithBot.coe_injective hyx]; exact (Finset.mem_erase.mp hy).2
            rw [incidenceSign_eq_zero_of_not_codimOne R hnot_cod, mul_zero, mul_zero]
          · rw [morseH0_single_of_not_lower S V R (fun σ hσ => hex ⟨σ, hσ⟩), map_zero,
              Finsupp.zero_apply, mul_zero]
        rw [h1, h2, sub_self, mul_zero]
    · simp only [hcτ, ↓reduceIte, one_mul]
      have hce_val : (cellEquiv (n + 1) c).1.1.1 = c.1.1.image WithBot.some :=
        htoCrit_ne (n + 1) c hcτ
      have hH_zero : morseH0 S V R
          (totalBoundary S R (Finsupp.single (cellEquiv (n + 1) c).1.1 1)) = 0 := by
        set tb := totalBoundary S R (Finsupp.single (cellEquiv (n + 1) c).1.1 1)
        have htb_sum : tb = ∑ s ∈ tb.support, tb s • Finsupp.single s 1 := by
          conv_lhs => rw [← Finsupp.sum_single tb]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [htb_sum, map_sum]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [map_smul]
        have hnbot : (⊥ : WithBot ι) ∉ s.1 := by
          have hsub : s.1 ⊆ (cellEquiv (n + 1) c).1.1.1 := by
            by_contra hns
            have h0 : tb s = 0 := by
              rw [totalBoundary_single_apply]
              exact incidenceSign_eq_zero_of_not_codimOne R fun h => hns h.1
            exact Finsupp.mem_support_iff.mp hs h0
          intro hbot
          exact bot_notMem_image_some c.1.1 (hce_val ▸ hsub hbot)
        rw [morseH0_single_of_not_lower S V R (fun σ hσ => hnbot hσ.1), smul_zero]
      rw [mul_apply_eq_comp, hH_zero, map_zero, Finsupp.zero_apply, sub_zero,
        totalBoundary_single_apply]
      rcases hc₀_ne_τ with hc₀_ne | hK0
      · simp only [hc₀_ne, ↓reduceIte, one_mul]
        have hd_val : d.1.1.1 = c₀.1.1.image WithBot.some := by
          rw [hd_eq]; exact htoCrit_ne n c₀ hc₀_ne
        exact incidenceSign_image_some R hce_val hd_val
      · rw [← incidenceSign_eq_boundaryCell R c c₀] at hK0
        rw [hK0, mul_zero]
        by_cases hc₀τ : c₀.1.1 = τ
        · have hd_val : d.1.1 = starCritFace hmax hcard ha := by
            rw [hd_eq]; exact htoCrit_eq n c₀ hc₀τ
          apply incidenceSign_eq_zero_of_not_codimOne R
          intro hcod
          exact bot_notMem_image_some c.1.1
            (hce_val ▸ hcod.1 (hd_val ▸ Finset.mem_insert_self _ _))
        · have hd_val : d.1.1.1 = c₀.1.1.image WithBot.some := by
            rw [hd_eq]; exact htoCrit_ne n c₀ hc₀τ
          rw [incidenceSign_image_some R hce_val hd_val, hK0]
  let chainIso : TauCeti.orderedSimplicialChainComplex K R ≅ criticalChainComplex S V R :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        eqToIso (TauCeti.orderedSimplicialChainComplex_X R n) ≪≫
          (LinearEquiv.ofLinearMap (φ n) (ψ n) (hφψ n) (hψφ n)).toModuleIso ≪≫
          (eqToIso (criticalChainComplex_X S V R n)).symm)
      (fun i j hij => by
        have hij' : j + 1 = i := hij
        subst hij'
        simp only [TauCeti.orderedSimplicialChainComplex_d, criticalChainComplex_d,
          Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv,
          LinearEquiv.toModuleIso_hom, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        change eqToHom _ ≫ ModuleCat.ofHom (φ (j + 1)) ≫
            ModuleCat.ofHom (criticalBoundary S V R j) ≫ eqToHom _ =
          eqToHom _ ≫ ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R j) ≫
            ModuleCat.ofHom (φ j) ≫ eqToHom _
        rw [← Category.assoc (ModuleCat.ofHom (φ (j + 1))),
          ← Category.assoc (ModuleCat.ofHom
            (TauCeti.OrderedSimplicialChain.boundary (K := K) R j)),
          ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, hcomm j])
  exact (morseHomologyIso S V R k) ≪≫
    (HomologicalComplex.homologyFunctor _ _ k).mapIso chainIso.symm

/-- **Betti-Number Invariance under Maximal-Simplex Stellar Subdivision** (`main.tex:961`):
for any finite complex `K`, maximal simplex `τ ∈ K` with `2 ≤ τ.card`, field `F`, and degree `k`,
`β_k(stellarSubdivide K τ; F) = β_k(K; F)`. -/
theorem stellarSubdivide_betti_eq [Finite ι] {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hmax : IsMaximalFace K τ) (hcard : 2 ≤ τ.card)
    (F : Type v) [Field F] (k : ℕ) :
    simplicialBetti (stellarSubdivide K τ hmax.1 hcard) F k = simplicialBetti K F k := by
  rw [simplicialBetti_eq_chainComplexBetti_of_iso _ F (stellarSubdivide_homologyIso hmax hcard F k)]
  exact (simplicialBetti_eq_chainComplexBetti_of_iso K F (Iso.refl _)).symm

end HomologyInvariance

end Papers.arxiv_2508_14429
