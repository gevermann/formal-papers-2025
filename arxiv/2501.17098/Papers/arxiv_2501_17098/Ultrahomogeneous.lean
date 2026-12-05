module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures

import PaperLib.SetTheory.Descriptive.CantorEngelking
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Ultrahomogeneous and Maximal Measures on the Cantor Space

This module formalizes Section 3 (`\ref{sec:good-ultra}`) of Doucha, Kwietniak, Malicki, and
Niemiec (`arXiv:2501.17098`):

1. **Definition 3.2 (`\label{dfn:ultrahomo}`)**: partial `μ`-isomorphisms
   (`IsPartialMeasureIso`), ultrahomogeneous measures (`IsUltrahomogeneousMeasure`), and maximal
   measures (`IsMaximalMeasure`) on the Cantor space `2^ℕ`.
2. **Proposition 3.3 (`\label{prop:fraissemeasure}`)**: for every group-like set `V ⊆ [0, 1]`,
   the category `\mathcal{F}_V` (`MeasPartition V`) is countable, directed, and has amalgamation,
   and its Fraïssé inverse limit defines a full, maximal, ultrahomogeneous Borel probability
   measure on `2^ℕ` with clopen values set `V`.
3. **Akin's uniqueness theorem** (Akin 1999, Theorem 2.9(a)) and **Theorem 3.4 / Theorem A
   (`\label{thm:fraisseisgood}`)**: a full Borel probability measure on `2^ℕ` is maximal and
   ultrahomogeneous if and only if it is good.
-/

namespace Papers.arxiv_2501_17098

open Filter Function MeasureTheory Topology Set
open scoped ENNReal NNReal Topology

@[expose] public section

section Definitions

/-- **Definition 3.2** (`\label{dfn:ultrahomo}`): A bijection `f : P.cells ≃ R.cells` between two
clopen partitions of `2^ℕ` is a **partial `μ`-isomorphism** if `μ(x) = μ(f x)` for every cell
`x ∈ P.cells`. -/
def IsPartialMeasureIso (μ : ProbabilityMeasure CantorSpace) (P R : ClopenPartition)
    (f : P.cells ≃ R.cells) : Prop :=
  ∀ p : P.cells, μ (p.1 : Set CantorSpace) = μ ((f p).1 : Set CantorSpace)

@[simp]
theorem isPartialMeasureIso_def (μ : ProbabilityMeasure CantorSpace) (P R : ClopenPartition)
    (f : P.cells ≃ R.cells) :
    IsPartialMeasureIso μ P R f ↔
      ∀ p : P.cells, μ (p.1 : Set CantorSpace) = μ ((f p).1 : Set CantorSpace) :=
  Iff.rfl

/-- **Definition 3.2** (`\label{dfn:ultrahomo}`): A full Borel probability measure `μ` on `2^ℕ` is
**ultrahomogeneous** if every partial `μ`-isomorphism `f : P.cells ≃ R.cells` extends to a
measure-preserving homeomorphism `φ ∈ Homeo(2^ℕ, μ)` satisfying `φ '' x = f x` for all `x ∈ P`. -/
def IsUltrahomogeneousMeasure (μ : ProbabilityMeasure CantorSpace) : Prop :=
  Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧
    ∀ (P R : ClopenPartition) (f : P.cells ≃ R.cells),
      IsPartialMeasureIso μ P R f →
        ∃ φ : MeasurePreservingHomeo μ,
          ∀ p : P.cells, (φ.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
            ((f p).1 : Set CantorSpace)

/-- **Definition 3.2** (`\label{dfn:ultrahomo}`): A Borel probability measure `μ` on `2^ℕ` is
**maximal** if every finite tuple `v_1, ..., v_n` of positive elements of `V_μ` summing to `1`
is realized as the measures of a clopen partition of `2^ℕ`, and `V_μ` is closed under `|v - w|`. -/
def IsMaximalMeasure (μ : ProbabilityMeasure CantorSpace) : Prop :=
  (∀ (n : ℕ) (v : Fin n → ℝ), 0 < n →
      (∀ i : Fin n, v i ∈ clopenValuesSet μ ∧ 0 < v i) →
      (∑ i : Fin n, v i = 1) →
      ∃ (P : ClopenPartition) (e : Fin n ≃ P.cells),
        ∀ i : Fin n, ((μ ((e i).1 : Set CantorSpace) : ℝ≥0) : ℝ) = v i) ∧
    (∀ v ∈ clopenValuesSet μ, ∀ w ∈ clopenValuesSet μ, |v - w| ∈ clopenValuesSet μ)

/-- Pushforward of a `ProbabilityMeasure CantorSpace` along a homeomorphism
`φ : CantorSpace ≃ₜ CantorSpace`. -/
noncomputable def mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    (μ : ProbabilityMeasure CantorSpace) : ProbabilityMeasure CantorSpace :=
  μ.map (φ : CantorSpace → CantorSpace)

private lemma homeomorph_symm_image_eq_preimage (φ : CantorSpace ≃ₜ CantorSpace)
    (s : Set CantorSpace) :
    (φ.symm : CantorSpace → CantorSpace) '' s = (φ : CantorSpace → CantorSpace) ⁻¹' s := by
  ext x
  simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hys, rfl⟩; simpa using hys, fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩⟩

private lemma homeomorph_image_eq_symm_preimage (φ : CantorSpace ≃ₜ CantorSpace)
    (s : Set CantorSpace) :
    (φ : CantorSpace → CantorSpace) '' s = (φ.symm : CantorSpace → CantorSpace) ⁻¹' s := by
  ext x
  simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hys, rfl⟩; simpa using hys, fun hx ↦ ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩

@[simp]
lemma mapHomeomorph_apply (φ : CantorSpace ≃ₜ CantorSpace)
    (μ : ProbabilityMeasure CantorSpace) (U : TopologicalSpace.Clopens CantorSpace) :
    mapHomeomorph φ μ (U : Set CantorSpace) =
      μ ((φ.symm '' (U : Set CantorSpace))) := by
  rw [mapHomeomorph, ProbabilityMeasure.map_apply _ φ.continuous.aemeasurable
    U.isClopen.isClosed.measurableSet, homeomorph_symm_image_eq_preimage]

lemma clopenValuesSet_mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    (μ : ProbabilityMeasure CantorSpace) :
    clopenValuesSet (mapHomeomorph φ μ) = clopenValuesSet μ := by
  ext r
  simp only [clopenValuesSet_def, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, rfl⟩
    refine ⟨⟨φ.symm '' (U : Set CantorSpace), ?_⟩, ?_⟩
    · rw [homeomorph_symm_image_eq_preimage]
      exact U.isClopen.preimage φ.continuous
    · simp
  · rintro ⟨U, rfl⟩
    let U' : TopologicalSpace.Clopens CantorSpace :=
      ⟨φ '' (U : Set CantorSpace), by
        rw [homeomorph_image_eq_symm_preimage]
        exact U.isClopen.preimage φ.symm.continuous⟩
    refine ⟨U', ?_⟩
    rw [mapHomeomorph_apply]
    have hsymm_img : (φ.symm : CantorSpace → CantorSpace) '' (U' : Set CantorSpace) =
        (U : Set CantorSpace) := by
      ext x
      simp only [U', TopologicalSpace.Clopens.coe_mk, mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hyU, rfl⟩, rfl⟩; simpa using hyU,
        fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
    rw [hsymm_img]

lemma isOpenPosMeasure_mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace)) :
    Measure.IsOpenPosMeasure
      ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hcoe : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
      (μ : Measure CantorSpace).map φ :=
    ProbabilityMeasure.toMeasure_map μ
  rw [hcoe, Measure.map_apply φ.continuous.measurable hUo.measurableSet]
  exact (hUo.preimage φ.continuous).measure_ne_zero (μ : Measure CantorSpace)
    (hUne.preimage φ.surjective)

lemma isMaximalMeasure_mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    {μ : ProbabilityMeasure CantorSpace} (hmax : IsMaximalMeasure μ) :
    IsMaximalMeasure (mapHomeomorph φ μ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n v hn hv hsum
    rw [clopenValuesSet_mapHomeomorph] at hv
    obtain ⟨P, e, he⟩ := hmax.1 n v hn hv hsum
    let mapClopen : TopologicalSpace.Clopens CantorSpace → TopologicalSpace.Clopens CantorSpace :=
      fun U ↦ ⟨(φ : CantorSpace → CantorSpace) '' (U : Set CantorSpace), by
        rw [homeomorph_image_eq_symm_preimage]
        exact U.isClopen.preimage φ.symm.continuous⟩
    have hinj_cl : Function.Injective mapClopen := by
      intro U₁ U₂ h
      apply TopologicalSpace.Clopens.ext
      have hset : (φ : CantorSpace → CantorSpace) '' (U₁ : Set CantorSpace) =
          (φ : CantorSpace → CantorSpace) '' (U₂ : Set CantorSpace) :=
        congrArg (fun C : TopologicalSpace.Clopens CantorSpace ↦ (C : Set CantorSpace)) h
      exact φ.injective.image_injective hset
    let P' : ClopenPartition :=
      { cells := P.cells.image mapClopen
        nonempty_cells := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact (P.nonempty_cells p hp).image _
        pairwiseDisjoint := by
          intro q₁ hq₁ q₂ hq₂ hne
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
          have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg mapClopen h)
          exact (P.pairwiseDisjoint hp₁ hp₂ hpne).image φ.injective.injOn
            (subset_univ _) (subset_univ _)
        iUnion_eq_univ := by
          ext x
          simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
          obtain ⟨p, hxp, -⟩ := P.existsUnique_mem (φ.symm x)
          refine ⟨mapClopen p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩,
            ⟨φ.symm x, hxp, φ.apply_symm_apply x⟩⟩ }
    let eCell : P.cells ≃ P'.cells :=
      { toFun := fun p ↦ ⟨mapClopen p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
        invFun := fun q ↦
          let hq : q.1 ∈ P.cells.image mapClopen := q.2
          ⟨(Finset.mem_image.mp hq).choose, (Finset.mem_image.mp hq).choose_spec.1⟩
        left_inv := fun p ↦ Subtype.ext <| hinj_cl <|
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)).choose_spec.2
        right_inv := fun q ↦ by
          let hq : q.1 ∈ P.cells.image mapClopen := q.2
          exact Subtype.ext (Finset.mem_image.mp hq).choose_spec.2 }
    refine ⟨P', e.trans eCell, fun i ↦ ?_⟩
    have hset : (((e.trans eCell) i).1 : Set CantorSpace) =
        (φ : CantorSpace → CantorSpace) '' ((e i).1 : Set CantorSpace) := rfl
    rw [mapHomeomorph_apply, hset]
    have hsymm_img : (φ.symm : CantorSpace → CantorSpace) ''
        ((φ : CantorSpace → CantorSpace) '' ((e i).1 : Set CantorSpace)) =
        ((e i).1 : Set CantorSpace) := by
      ext x
      simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
        fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
    rw [hsymm_img]
    exact he i
  · rw [clopenValuesSet_mapHomeomorph]
    exact hmax.2

lemma isUltrahomogeneousMeasure_mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    {μ : ProbabilityMeasure CantorSpace} (hult : IsUltrahomogeneousMeasure μ) :
    IsUltrahomogeneousMeasure (mapHomeomorph φ μ) := by
  classical
  refine ⟨isOpenPosMeasure_mapHomeomorph φ hult.1, ?_⟩
  intro P R f hf
  let pullClopen : TopologicalSpace.Clopens CantorSpace → TopologicalSpace.Clopens CantorSpace :=
    fun U ↦ ⟨(φ.symm : CantorSpace → CantorSpace) '' (U : Set CantorSpace), by
      rw [homeomorph_symm_image_eq_preimage]
      exact U.isClopen.preimage φ.continuous⟩
  have hinj_pull : Function.Injective pullClopen := by
    intro U₁ U₂ h
    apply TopologicalSpace.Clopens.ext
    have hset : (φ.symm : CantorSpace → CantorSpace) '' (U₁ : Set CantorSpace) =
        (φ.symm : CantorSpace → CantorSpace) '' (U₂ : Set CantorSpace) :=
      congrArg (fun C : TopologicalSpace.Clopens CantorSpace ↦ (C : Set CantorSpace)) h
    exact φ.symm.injective.image_injective hset
  let pullPart (Q : ClopenPartition) : ClopenPartition :=
    { cells := Q.cells.image pullClopen
      nonempty_cells := by
        intro c hc
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
        exact (Q.nonempty_cells q hq).image _
      pairwiseDisjoint := by
        intro c₁ hc₁ c₂ hc₂ hne
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hc₂
        have hqne : q₁ ≠ q₂ := fun h ↦ hne (congrArg pullClopen h)
        exact (Q.pairwiseDisjoint hq₁ hq₂ hqne).image φ.symm.injective.injOn
          (subset_univ _) (subset_univ _)
      iUnion_eq_univ := by
        ext x
        simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem (φ x)
        refine ⟨pullClopen q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩,
          ⟨φ x, hxq, φ.symm_apply_apply x⟩⟩ }
  let eP (Q : ClopenPartition) : Q.cells ≃ (pullPart Q).cells :=
    { toFun := fun q ↦ ⟨pullClopen q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩
      invFun := fun c ↦
        let hc : c.1 ∈ Q.cells.image pullClopen := c.2
        ⟨(Finset.mem_image.mp hc).choose, (Finset.mem_image.mp hc).choose_spec.1⟩
      left_inv := fun q ↦ Subtype.ext <| hinj_pull <|
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩)).choose_spec.2
      right_inv := fun c ↦ by
        let hc : c.1 ∈ Q.cells.image pullClopen := c.2
        exact Subtype.ext (Finset.mem_image.mp hc).choose_spec.2 }
  let f' : (pullPart P).cells ≃ (pullPart R).cells :=
    (eP P).symm.trans (f.trans (eP R))
  have hf' : IsPartialMeasureIso μ (pullPart P) (pullPart R) f' := by
    intro c
    have hc_eq : (c.1 : Set CantorSpace) =
        (φ.symm : CantorSpace → CantorSpace) '' (((eP P).symm c).1 : Set CantorSpace) :=
      congrArg (fun C : TopologicalSpace.Clopens CantorSpace ↦ (C : Set CantorSpace))
        ((Finset.mem_image.mp c.2).choose_spec.2).symm
    have hfc_eq : ((f' c).1 : Set CantorSpace) =
        (φ.symm : CantorSpace → CantorSpace) '' ((f ((eP P).symm c)).1 : Set CantorSpace) := rfl
    have h1 := hf ((eP P).symm c)
    rw [mapHomeomorph_apply φ μ ((eP P).symm c),
      mapHomeomorph_apply φ μ (f ((eP P).symm c))] at h1
    rw [hc_eq, hfc_eq]
    exact h1
  obtain ⟨ψ, hψ⟩ := hult.2 (pullPart P) (pullPart R) f' hf'
  let ψ' : CantorSpace ≃ₜ CantorSpace := φ.symm.trans (ψ.1.trans φ)
  have hψ'_pres : ψ' ∈ MeasurePreservingHomeo (mapHomeomorph φ μ) := by
    rw [mem_measurePreservingHomeo_iff]
    have hcoe_nu : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (μ : Measure CantorSpace).map φ :=
      ProbabilityMeasure.toMeasure_map μ
    rw [hcoe_nu]
    refine ⟨ψ'.continuous.measurable, ?_⟩
    rw [Measure.map_map ψ'.continuous.measurable φ.continuous.measurable]
    have hcomp : (ψ' : CantorSpace → CantorSpace) ∘ (φ : CantorSpace → CantorSpace) =
        (φ : CantorSpace → CantorSpace) ∘ (ψ.1 : CantorSpace → CantorSpace) := by
      ext x; simp [ψ']
    rw [hcomp, ← Measure.map_map φ.continuous.measurable ψ.1.continuous.measurable]
    congr 1
    exact (mem_measurePreservingHomeo_iff.mp ψ.2).map_eq
  refine ⟨⟨ψ', hψ'_pres⟩, fun p ↦ ?_⟩
  have hstep := hψ (eP P p)
  have heP_symm : (eP P).symm (eP P p) = p := (eP P).symm_apply_apply p
  have hf'_eq : f' (eP P p) = eP R (f p) := by simp [f', heP_symm]
  rw [hf'_eq] at hstep
  ext x
  simp only [ψ', Homeomorph.trans_apply, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hyp, rfl⟩
    have hy_pull : φ.symm y ∈ ((eP P p).1 : Set CantorSpace) := ⟨y, hyp, rfl⟩
    have hmem : ψ.1 (φ.symm y) ∈ ((eP R (f p)).1 : Set CantorSpace) := by
      rw [← hstep]
      exact ⟨φ.symm y, hy_pull, rfl⟩
    rcases hmem with ⟨z, hzR, hz_eq⟩
    have hz_app : φ (ψ.1 (φ.symm y)) = z := by
      rw [← hz_eq, φ.apply_symm_apply]
    rwa [hz_app]
  · intro hx
    have hx_pull : φ.symm x ∈ ((eP R (f p)).1 : Set CantorSpace) := ⟨x, hx, rfl⟩
    rw [← hstep] at hx_pull
    rcases hx_pull with ⟨w, hw_pull, hw_eq⟩
    rcases hw_pull with ⟨y, hyp, rfl⟩
    refine ⟨y, hyp, ?_⟩
    rw [hw_eq, φ.apply_symm_apply]

/-- The trivial 1-cell clopen partition `{⊤}` of `2^ℕ`. -/
def trivialClopenPartition : ClopenPartition where
  cells := {⊤}
  nonempty_cells _ hc := by
    rw [Finset.mem_singleton] at hc
    subst hc
    exact ⟨fun _ ↦ false, mem_univ _⟩
  pairwiseDisjoint _ hc₁ _ hc₂ hne :=
    absurd ((Finset.mem_singleton.mp hc₁).trans (Finset.mem_singleton.mp hc₂).symm) hne
  iUnion_eq_univ := by simp

/-- The trivial 1-cell object of `\mathcal{F}_V` with weight `1`. -/
def trivialMeasPartition (V : Set ℝ) (hV : IsGroupLike V) : MeasPartition V where
  P := trivialClopenPartition
  val _ := 1
  mem_V _ := hV.one_mem
  pos _ := zero_lt_one
  sum_eq_one := by
    change ∑ _ : ({⊤} : Finset (TopologicalSpace.Clopens CantorSpace)), (1 : ℝ) = 1
    simp

end Definitions

section FraisseCategoryProperties

/-- Every clopen subset of `CantorSpace` containing a point `x` contains a basic cylinder
`PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i)`. -/
private lemma exists_wordCylinder_subset_clopen {U : TopologicalSpace.Clopens CantorSpace}
    {x : CantorSpace} (hxU : x ∈ (U : Set CantorSpace)) :
    ∃ n : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) ⊆ (U : Set CantorSpace) := by
  have hnhds : (U : Set CantorSpace) ∈ 𝓝 x := U.isClopen.isOpen.mem_nhds hxU
  rw [nhds_pi] at hnhds
  obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
  let n : ℕ := hI.toFinset.sup id + 1
  refine ⟨n, fun z hz ↦ ht_sub fun i hi ↦ ?_⟩
  simp only [PiNat.wordCylinder_eq_iInter, mem_iInter, mem_preimage, mem_singleton_iff,
    List.length_ofFn, List.getElem_ofFn] at hz
  have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
  rw [hz i hin]
  exact mem_of_mem_nhds (ht_mem i)

/-- Every nonempty clopen subset `U` of `2^ℕ` splits into two nonempty disjoint clopen subsets
`c0, c1` whose union is `U`. -/
lemma exists_split_clopen {U : TopologicalSpace.Clopens CantorSpace}
    (hU : (U : Set CantorSpace).Nonempty) :
    ∃ c0 c1 : TopologicalSpace.Clopens CantorSpace,
      (c0 : Set CantorSpace).Nonempty ∧ (c1 : Set CantorSpace).Nonempty ∧
      Disjoint (c0 : Set CantorSpace) (c1 : Set CantorSpace) ∧
      (c0 : Set CantorSpace) ∪ (c1 : Set CantorSpace) = (U : Set CantorSpace) := by
  obtain ⟨x, hxU⟩ := hU
  obtain ⟨n, hcyl⟩ := exists_wordCylinder_subset_clopen hxU
  let w0 : List Bool := (List.ofFn fun i : Fin n ↦ x i) ++ [false]
  let w1 : List Bool := (List.ofFn fun i : Fin n ↦ x i) ++ [true]
  let c0 : TopologicalSpace.Clopens CantorSpace :=
    ⟨PiNat.wordCylinder w0, PiNat.isClopen_wordCylinder w0⟩
  let c1 : TopologicalSpace.Clopens CantorSpace := U \ c0
  have hc0_sub_cyl : (c0 : Set CantorSpace) ⊆
      PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) := by
    intro z hz
    simp only [c0, w0, TopologicalSpace.Clopens.coe_mk, PiNat.wordCylinder_eq_iInter,
      mem_iInter, mem_preimage, mem_singleton_iff, List.length_append, List.length_ofFn,
      List.length_singleton] at hz ⊢
    intro i hi
    have h1 := hz i (Nat.lt_succ_of_lt hi)
    have hlen : i < (List.ofFn fun i : Fin n ↦ x i).length := by
      simp only [List.length_ofFn]
      exact hi
    rw [List.getElem_append_left hlen, List.getElem_ofFn] at h1
    rw [List.getElem_ofFn]
    exact h1
  have hc0_sub : (c0 : Set CantorSpace) ⊆ (U : Set CantorSpace) := hc0_sub_cyl.trans hcyl
  have hc0_ne : (c0 : Set CantorSpace).Nonempty := PiNat.wordCylinder_nonempty w0
  have hc1_ne : (c1 : Set CantorSpace).Nonempty := by
    obtain ⟨y, hy⟩ := PiNat.wordCylinder_nonempty w1
    simp only [w1, PiNat.wordCylinder_eq_iInter, mem_iInter, mem_preimage, mem_singleton_iff,
      List.length_append, List.length_ofFn, List.length_singleton] at hy
    refine ⟨y, hcyl ?_, ?_⟩
    · simp only [PiNat.wordCylinder_eq_iInter, mem_iInter, mem_preimage, mem_singleton_iff,
        List.length_ofFn, List.getElem_ofFn]
      intro i hi
      have h1 := hy i (Nat.lt_succ_of_lt hi)
      have hlen : i < (List.ofFn fun i : Fin n ↦ x i).length := by
        simp only [List.length_ofFn]
        exact hi
      rw [List.getElem_append_left hlen, List.getElem_ofFn] at h1
      exact h1
    · intro hy0
      simp only [c0, w0, TopologicalSpace.Clopens.coe_mk, PiNat.wordCylinder_eq_iInter,
        mem_iInter, mem_preimage, mem_singleton_iff, List.length_append, List.length_ofFn,
        List.length_singleton] at hy0
      have hfalse := hy0 n (Nat.lt_succ_self n)
      have htrue := hy n (Nat.lt_succ_self n)
      simp only [List.length_ofFn, le_refl, List.getElem_append_right, Nat.sub_self,
        List.getElem_singleton] at hfalse htrue
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
  refine ⟨c0, c1, hc0_ne, hc1_ne, disjoint_sdiff_self_right, union_sdiff_cancel hc0_sub⟩

/-- Partition any nonempty clopen set `U ⊆ 2^ℕ` into `n ≥ 1` nonempty pairwise-disjoint clopen
subsets indexed by `Fin n`. -/
lemma exists_clopen_subpartition_fin {U : TopologicalSpace.Clopens CantorSpace}
    (hU : (U : Set CantorSpace).Nonempty) :
    ∀ {n : ℕ} (_ : 0 < n), ∃ part : Fin n → TopologicalSpace.Clopens CantorSpace,
      (∀ i, (part i : Set CantorSpace).Nonempty) ∧
      Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
      (⋃ i, (part i : Set CantorSpace)) = (U : Set CantorSpace)
  | 0, hn => absurd hn (Nat.not_lt_zero 0)
  | 1, _ =>
    ⟨fun _ ↦ U, fun _ ↦ hU, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp⟩
  | n + 2, _ => by
    obtain ⟨c0, c1, hc0_ne, hc1_ne, hdisj01, hunion01⟩ := exists_split_clopen hU
    obtain ⟨part, hne, hdisj, hunion⟩ := exists_clopen_subpartition_fin hc1_ne (Nat.succ_pos n)
    let f : Fin (n + 2) → TopologicalSpace.Clopens CantorSpace :=
      Fin.cases c0 part
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ hne j) i
      exact hc0_ne
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j hij
        revert hij
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro hij; exact absurd rfl hij
        · intro _
          have hsub : (part j' : Set CantorSpace) ⊆ (c1 : Set CantorSpace) := by
            rw [← hunion]
            exact subset_iUnion (fun k ↦ (part k : Set CantorSpace)) j'
          exact hdisj01.mono_right hsub
      · intro j hij
        revert hij
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro _
          have hsub : (part i' : Set CantorSpace) ⊆ (c1 : Set CantorSpace) := by
            rw [← hunion]
            exact subset_iUnion (fun k ↦ (part k : Set CantorSpace)) i'
          exact (hdisj01.mono_right hsub).symm
        · intro hij
          exact hdisj fun h ↦ hij (congrArg Fin.succ h)
    · ext x
      simp only [f, mem_iUnion]
      rw [← hunion01, ← hunion, mem_union, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact Or.inl
        · exact fun hi ↦ Or.inr ⟨i', hi⟩
      · rintro (hx0 | ⟨i', hxi'⟩)
        · exact ⟨0, hx0⟩
        · exact ⟨i'.succ, hxi'⟩

/-- Partition any nonempty clopen set `U ⊆ 2^ℕ` into nonempty pairwise-disjoint clopen subsets
indexed by any finite nonempty type `ι`. -/
lemma exists_clopen_subpartition {U : TopologicalSpace.Clopens CantorSpace}
    (hU : (U : Set CantorSpace).Nonempty) (ι : Type*) [Finite ι] [Nonempty ι] :
    ∃ part : ι → TopologicalSpace.Clopens CantorSpace,
      (∀ i, (part i : Set CantorSpace).Nonempty) ∧
      Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
      (⋃ i, (part i : Set CantorSpace)) = (U : Set CantorSpace) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨part, hne, hdisj, hunion⟩ :=
    exists_clopen_subpartition_fin hU (Fintype.card_pos (α := ι))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun i ↦ part (e i), fun i ↦ hne (e i),
    fun i j hij ↦ hdisj (e.injective.ne hij), ?_⟩
  rw [← hunion]
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩

/-- Construct a `ClopenPartition` of `2^ℕ` whose cells are indexed by any finite nonempty type
`ι`. -/
lemma exists_clopenPartition_equiv_fintype (ι : Type*) [Finite ι] [Nonempty ι] :
    ∃ (P : ClopenPartition) (_ : ι ≃ P.cells), True := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨part, hne, hdisj, hunion⟩ :=
    exists_clopen_subpartition (U := ⊤) ⟨fun _ ↦ false, mem_univ _⟩ ι
  have hinj : Function.Injective part := by
    intro i j hij
    by_contra hne_ij
    have hd := hdisj hne_ij
    dsimp only [onFun] at hd
    rw [hij, disjoint_self, Set.bot_eq_empty] at hd
    obtain ⟨x, hx⟩ := hne j
    rw [hd] at hx
    exact hx
  let P : ClopenPartition :=
    { cells := Finset.univ.image part
      nonempty_cells := by
        intro c hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
        exact hne i
      pairwiseDisjoint := by
        intro c₁ hc₁ c₂ hc₂ hne_c
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc₂
        exact hdisj fun hij ↦ hne_c (congrArg part hij)
      iUnion_eq_univ := by
        ext x
        simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        have hx : x ∈ ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) := trivial
        rw [← hunion] at hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨part i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩ }
  let e : ι ≃ P.cells :=
    { toFun := fun i ↦ ⟨part i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun c ↦
        let hc : c.1 ∈ Finset.univ.image part := c.2
        (Finset.mem_image.mp hc).choose
      left_inv := fun i ↦ hinj
        (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun c ↦ by
        let hc : c.1 ∈ Finset.univ.image part := c.2
        exact Subtype.ext (Finset.mem_image.mp hc).choose_spec.2 }
  exact ⟨P, e, trivial⟩

/-- **Proposition 3.3 (`\label{prop:fraissemeasure}`, part 1)**: For every group-like set `V`,
the set of objects of `\mathcal{F}_V` (`MeasPartition V`) is countable. -/
theorem countable_measPartition {V : Set ℝ} (hV : IsGroupLike V) :
    Countable (MeasPartition V) := by
  classical
  have hcnt_clopens : Countable (TopologicalSpace.Clopens CantorSpace) := by
    have hsurj : ∃ f : Finset (List Bool) → TopologicalSpace.Clopens CantorSpace,
        Function.Surjective f := by
      refine ⟨fun S ↦ ⟨⋃ w ∈ S, PiNat.wordCylinder w, by
        induction S using Finset.induction_on with
        | empty => simp [isClopen_empty]
        | @insert a S _ ih =>
          rw [Finset.set_biUnion_insert]
          exact (PiNat.isClopen_wordCylinder a).union ih⟩, fun U ↦ ?_⟩
      let W := { w : List Bool // PiNat.wordCylinder w ⊆ (U : Set CantorSpace) }
      have hcov : (U : Set CantorSpace) ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := by
        intro x hxU
        obtain ⟨n, hcyl⟩ := exists_wordCylinder_subset_clopen hxU
        refine mem_iUnion.mpr ⟨⟨List.ofFn fun i : Fin n ↦ x i, hcyl⟩, ?_⟩
        simp only [PiNat.wordCylinder_eq_iInter, mem_iInter, mem_preimage, mem_singleton_iff,
          List.length_ofFn, List.getElem_ofFn]
        exact fun _ _ ↦ trivial
      obtain ⟨S, hS_cov⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
        (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
      refine ⟨S.image Subtype.val, TopologicalSpace.Clopens.ext ?_⟩
      ext z
      simp only [TopologicalSpace.Clopens.coe_mk, Finset.mem_image, mem_iUnion, exists_prop]
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨_, ⟨w, hwS, rfl⟩, hzw⟩
        exact w.2 hzw
      · obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cov hz)
        exact ⟨w.1, ⟨w, hwS, rfl⟩, hzw⟩
    obtain ⟨f, hf⟩ := hsurj
    exact hf.countable
  have _ : Countable (TopologicalSpace.Clopens CantorSpace) := hcnt_clopens
  have _ : Countable V := hV.countable
  let encode : MeasPartition V → Finset (TopologicalSpace.Clopens CantorSpace × V) :=
    fun A ↦ Finset.univ.image (fun p : A.P.cells ↦ (p.1, ⟨A.val p, A.mem_V p⟩))
  refine Function.Injective.countable (f := encode) fun A B hAB ↦ ?_
  have hcells : A.P = B.P := by
    ext c
    have hcA : c ∈ A.P.cells ↔ ∃ v : V, (c, v) ∈ encode A := by
      simp only [encode, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      refine ⟨fun hc ↦ ⟨⟨A.val ⟨c, hc⟩, A.mem_V ⟨c, hc⟩⟩, ⟨c, hc⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨v, p, rfl, -⟩
      exact p.2
    have hcB : c ∈ B.P.cells ↔ ∃ v : V, (c, v) ∈ encode B := by
      simp only [encode, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      refine ⟨fun hc ↦ ⟨⟨B.val ⟨c, hc⟩, B.mem_V ⟨c, hc⟩⟩, ⟨c, hc⟩, rfl, rfl⟩, ?_⟩
      rintro ⟨v, p, rfl, -⟩
      exact p.2
    rw [hcA, hAB, ← hcB]
  rcases A with ⟨PA, valA, memVA, posA, sumA⟩
  rcases B with ⟨PB, valB, memVB, posB, sumB⟩
  dsimp only at hcells
  subst hcells
  congr 1
  funext p
  have hmem : (p.1, (⟨valA p, memVA p⟩ : V)) ∈ encode ⟨PA, valB, memVB, posB, sumB⟩ := by
    rw [← hAB]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
  have hpq : q = p := Subtype.ext (Prod.mk.inj hq).1
  subst hpq
  have hval : (⟨valA q, memVA q⟩ : V) = ⟨valB q, memVB q⟩ := (Prod.mk.inj hq).2.symm
  exact congrArg Subtype.val hval

/-- Every object `A : MeasPartition V` admits a unique morphism to `trivialMeasPartition V hV`. -/
def toTrivialMeasPartition {V : Set ℝ} (hV : IsGroupLike V) (A : MeasPartition V) :
    MeasPartitionHom A (trivialMeasPartition V hV) where
  toFun _ := ⟨⊤, Finset.mem_singleton.mpr rfl⟩
  surjective q := by
    obtain ⟨x, hx, -⟩ := A.P.existsUnique_mem (fun _ ↦ false)
    refine ⟨x, Subtype.ext ?_⟩
    have hq : q.1 = ⊤ := Finset.mem_singleton.mp q.2
    exact hq.symm
  sum_fiber_eq q := by
    classical
    have hq : q = ⟨⊤, Finset.mem_singleton.mpr rfl⟩ := Subtype.ext (Finset.mem_singleton.mp q.2)
    subst hq
    simp only [trivialMeasPartition]
    exact A.sum_eq_one.symm

/-- **Proposition 3.3 (`\label{prop:fraissemeasure}`, part 2)**: For every group-like set `V`,
the category `\mathcal{F}_V` (`MeasPartition V`) has amalgamation. -/
theorem amalgamation_measPartition {V : Set ℝ} (hV : IsGroupLike V)
    (E₁ E₂ F : MeasPartition V) (f₁ : MeasPartitionHom E₁ F) (f₂ : MeasPartitionHom E₂ F) :
    ∃ (G : MeasPartition V) (p₁ : MeasPartitionHom G E₁) (p₂ : MeasPartitionHom G E₂),
      f₁.comp p₁ = f₂.comp p₂ := by
  classical
  let S₁ (t : F.P.cells) : Finset E₁.P.cells :=
    Finset.univ.filter (fun p : E₁.P.cells ↦ f₁.toFun p = t)
  let S₂ (t : F.P.cells) : Finset E₂.P.cells :=
    Finset.univ.filter (fun q : E₂.P.cells ↦ f₂.toFun q = t)
  have hS₁_mem (t : F.P.cells) (u : E₁.P.cells) : u ∈ S₁ t ↔ f₁.toFun u = t := by simp [S₁]
  have hS₂_mem (t : F.P.cells) (v : E₂.P.cells) : v ∈ S₂ t ↔ f₂.toFun v = t := by simp [S₂]
  have hS₁_pos : ∀ t : F.P.cells, 0 < (S₁ t).card := by
    intro t
    obtain ⟨p, hp⟩ := f₁.surjective t
    exact Finset.card_pos.mpr ⟨p, (hS₁_mem t p).mpr hp⟩
  have hS₂_pos : ∀ t : F.P.cells, 0 < (S₂ t).card := by
    intro t
    obtain ⟨q, hq⟩ := f₂.surjective t
    exact Finset.card_pos.mpr ⟨q, (hS₂_mem t q).mpr hq⟩
  let e₁ (t : F.P.cells) : Fin (S₁ t).card ≃ S₁ t := (Finset.equivFin (S₁ t)).symm
  let e₂ (t : F.P.cells) : Fin (S₂ t).card ≃ S₂ t := (Finset.equivFin (S₂ t)).symm
  have hcommon : ∀ t : F.P.cells,
      ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ)
        (g₁ : Fin m → Fin (S₁ t).card) (g₂ : Fin m → Fin (S₂ t).card),
        (∀ s, z s ∈ V ∧ 0 < z s) ∧
        (∀ i, E₁.val (e₁ t i).1 = ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ s = i), z s) ∧
        (∀ j, E₂.val (e₂ t j).1 = ∑ s ∈ Finset.univ.filter (fun s ↦ g₂ s = j), z s) := by
    intro t
    refine hV.exists_common_partition (hS₁_pos t) (hS₂_pos t)
      (fun i ↦ E₁.val (e₁ t i).1) (fun i ↦ ⟨E₁.mem_V _, E₁.pos _⟩)
      (fun j ↦ E₂.val (e₂ t j).1) (fun j ↦ ⟨E₂.mem_V _, E₂.pos _⟩) ?_
    have hsum1 : (∑ i : Fin (S₁ t).card, E₁.val (e₁ t i).1) = F.val t := by
      rw [(e₁ t).sum_comp (fun x : S₁ t ↦ E₁.val x.1), Finset.sum_coe_sort (S₁ t) E₁.val]
      exact (f₁.sum_fiber_filter_eq t).symm
    have hsum2 : (∑ j : Fin (S₂ t).card, E₂.val (e₂ t j).1) = F.val t := by
      rw [(e₂ t).sum_comp (fun x : S₂ t ↦ E₂.val x.1), Finset.sum_coe_sort (S₂ t) E₂.val]
      exact (f₂.sum_fiber_filter_eq t).symm
    rw [hsum1, hsum2]
  choose m hm_pos z g₁ g₂ hz_prop hg₁_sum hg₂_sum using hcommon
  let ι := Σ t : F.P.cells, Fin (m t)
  have hF_ne : Nonempty F.P.cells := by
    obtain ⟨t, -⟩ := F.P.existsUnique_mem (fun _ ↦ false)
    exact ⟨t⟩
  have hι_ne : Nonempty ι := by
    obtain ⟨t₀⟩ := hF_ne
    exact ⟨⟨t₀, ⟨0, hm_pos t₀⟩⟩⟩
  obtain ⟨PG, eG, -⟩ := exists_clopenPartition_equiv_fintype ι
  have hsigma_eq : ∀ (t₁ t₂ : F.P.cells) (h : t₁ = t₂) (s : Fin (m t₁)),
      (⟨t₂, h ▸ s⟩ : ι) = ⟨t₁, s⟩ := by
    rintro t₁ _ rfl s; rfl
  have he₁_eq : ∀ (t₁ t₂ : F.P.cells) (h : t₁ = t₂) (s : Fin (m t₁)),
      (e₁ t₂ (g₁ t₂ (h ▸ s))).1 = (e₁ t₁ (g₁ t₁ s)).1 := by
    rintro t₁ _ rfl s; rfl
  have he₂_eq : ∀ (t₁ t₂ : F.P.cells) (h : t₁ = t₂) (s : Fin (m t₁)),
      (e₂ t₂ (g₂ t₂ (h ▸ s))).1 = (e₂ t₁ (g₂ t₁ s)).1 := by
    rintro t₁ _ rfl s; rfl
  let G : MeasPartition V :=
    { P := PG
      val := fun c ↦ z (eG.symm c).1 (eG.symm c).2
      mem_V := fun c ↦ (hz_prop (eG.symm c).1 (eG.symm c).2).1
      pos := fun c ↦ (hz_prop (eG.symm c).1 (eG.symm c).2).2
      sum_eq_one := by
        rw [← eG.sum_comp (fun c : PG.cells ↦ z (eG.symm c).1 (eG.symm c).2)]
        rw [Fintype.sum_sigma]
        have hfiber_sum : ∀ t : F.P.cells, (∑ s : Fin (m t), z t s) = F.val t := by
          intro t
          have h1 : (∑ s : Fin (m t), z t s) =
              ∑ i : Fin (S₁ t).card, ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ t s = i), z t s :=
            (Finset.sum_fiberwise Finset.univ (g₁ t) (z t)).symm
          have h2 : (∑ i : Fin (S₁ t).card,
              ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ t s = i), z t s) =
              ∑ i : Fin (S₁ t).card, E₁.val (e₁ t i).1 :=
            Finset.sum_congr rfl fun i _ ↦ (hg₁_sum t i).symm
          rw [h1, h2, (e₁ t).sum_comp (fun x : S₁ t ↦ E₁.val x.1),
            Finset.sum_coe_sort (S₁ t) E₁.val]
          exact (f₁.sum_fiber_filter_eq t).symm
        have h3 : (∑ x : F.P.cells, ∑ y : Fin (m x),
            z (eG.symm (eG ⟨x, y⟩)).1 (eG.symm (eG ⟨x, y⟩)).2) = ∑ x : F.P.cells, F.val x := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have h4 : (∑ y : Fin (m t), z (eG.symm (eG ⟨t, y⟩)).1 (eG.symm (eG ⟨t, y⟩)).2) =
              ∑ y : Fin (m t), z t y :=
            Finset.sum_congr rfl fun s _ ↦ by rw [eG.symm_apply_apply]
          exact h4.trans (hfiber_sum t)
        rw [h3]
        exact F.sum_eq_one }
  let p₁ : MeasPartitionHom G E₁ :=
    { toFun := fun c ↦ (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).1
      surjective := by
        intro u
        let t := f₁.toFun u
        have hu_mem : u ∈ S₁ t := (hS₁_mem t u).mpr rfl
        let i : Fin (S₁ t).card := (e₁ t).symm ⟨u, hu_mem⟩
        have hpos_u : 0 < E₁.val u := E₁.pos u
        have hsum_u := hg₁_sum t i
        have hei : (e₁ t i).1 = u := congrArg Subtype.val ((e₁ t).apply_symm_apply ⟨u, hu_mem⟩)
        rw [hei] at hsum_u
        have hne_fib : (Finset.univ.filter (fun s : Fin (m t) ↦ g₁ t s = i)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hsum_u
          linarith
        obtain ⟨s, hs⟩ := hne_fib
        rw [Finset.mem_filter] at hs
        refine ⟨eG ⟨t, s⟩, ?_⟩
        change (e₁ (eG.symm (eG ⟨t, s⟩)).1
          (g₁ (eG.symm (eG ⟨t, s⟩)).1 (eG.symm (eG ⟨t, s⟩)).2)).1 = u
        rw [eG.symm_apply_apply, hs.2, hei]
      sum_fiber_eq := by
        intro u
        let t := f₁.toFun u
        have hu_mem : u ∈ S₁ t := (hS₁_mem t u).mpr rfl
        let i : Fin (S₁ t).card := (e₁ t).symm ⟨u, hu_mem⟩
        have hei : (e₁ t i).1 = u := congrArg Subtype.val ((e₁ t).apply_symm_apply ⟨u, hu_mem⟩)
        have hsum_u := hg₁_sum t i
        rw [hei] at hsum_u
        refine hsum_u.trans ((Finset.sum_bij (t := Finset.univ.filter
          (fun c : PG.cells ↦ (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).1 = u))
          (g := G.val) (fun s _ ↦ eG ⟨t, s⟩) ?_ ?_ ?_ ?_).trans ?_)
        · intro s hs
          rw [Finset.mem_filter] at hs ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eG.symm_apply_apply, hs.2, hei]
        · intro s₁ _ s₂ _ h
          exact Sigma.mk.inj_iff.mp (eG.injective h) |>.2 |> eq_of_heq
        · intro c hc
          rw [Finset.mem_filter] at hc
          rcases hc with ⟨-, hc_eq⟩
          have ht_eq : (eG.symm c).1 = t := by
            have h1 := (hS₁_mem (eG.symm c).1
              (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).1).mp
              (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).2
            rw [hc_eq] at h1
            exact h1.symm
          have hidx_eq : eG.symm c = ⟨t, ht_eq ▸ (eG.symm c).2⟩ :=
            (hsigma_eq (eG.symm c).1 t ht_eq (eG.symm c).2).symm
          refine ⟨ht_eq ▸ (eG.symm c).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · apply (e₁ t).injective
            apply Subtype.ext
            rw [hei, ← hc_eq]
            exact he₁_eq (eG.symm c).1 t ht_eq (eG.symm c).2
          · rw [← hidx_eq, eG.apply_symm_apply]
        · intro s _
          dsimp only [G]
          rw [eG.symm_apply_apply]
        · convert Finset.sum_filter _ _ }
  let p₂ : MeasPartitionHom G E₂ :=
    { toFun := fun c ↦ (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).1
      surjective := by
        intro v
        let t := f₂.toFun v
        have hv_mem : v ∈ S₂ t := (hS₂_mem t v).mpr rfl
        let j : Fin (S₂ t).card := (e₂ t).symm ⟨v, hv_mem⟩
        have hpos_v : 0 < E₂.val v := E₂.pos v
        have hsum_v := hg₂_sum t j
        have hej : (e₂ t j).1 = v := congrArg Subtype.val ((e₂ t).apply_symm_apply ⟨v, hv_mem⟩)
        rw [hej] at hsum_v
        have hne_fib : (Finset.univ.filter (fun s : Fin (m t) ↦ g₂ t s = j)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hsum_v
          linarith
        obtain ⟨s, hs⟩ := hne_fib
        rw [Finset.mem_filter] at hs
        refine ⟨eG ⟨t, s⟩, ?_⟩
        change (e₂ (eG.symm (eG ⟨t, s⟩)).1
          (g₂ (eG.symm (eG ⟨t, s⟩)).1 (eG.symm (eG ⟨t, s⟩)).2)).1 = v
        rw [eG.symm_apply_apply, hs.2, hej]
      sum_fiber_eq := by
        intro v
        let t := f₂.toFun v
        have hv_mem : v ∈ S₂ t := (hS₂_mem t v).mpr rfl
        let j : Fin (S₂ t).card := (e₂ t).symm ⟨v, hv_mem⟩
        have hej : (e₂ t j).1 = v := congrArg Subtype.val ((e₂ t).apply_symm_apply ⟨v, hv_mem⟩)
        have hsum_v := hg₂_sum t j
        rw [hej] at hsum_v
        refine hsum_v.trans ((Finset.sum_bij (t := Finset.univ.filter
          (fun c : PG.cells ↦ (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).1 = v))
          (g := G.val) (fun s _ ↦ eG ⟨t, s⟩) ?_ ?_ ?_ ?_).trans ?_)
        · intro s hs
          rw [Finset.mem_filter] at hs ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eG.symm_apply_apply, hs.2, hej]
        · intro s₁ _ s₂ _ h
          exact Sigma.mk.inj_iff.mp (eG.injective h) |>.2 |> eq_of_heq
        · intro c hc
          rw [Finset.mem_filter] at hc
          rcases hc with ⟨-, hc_eq⟩
          have ht_eq : (eG.symm c).1 = t := by
            have h1 := (hS₂_mem (eG.symm c).1
              (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).1).mp
              (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).2
            rw [hc_eq] at h1
            exact h1.symm
          have hidx_eq : eG.symm c = ⟨t, ht_eq ▸ (eG.symm c).2⟩ :=
            (hsigma_eq (eG.symm c).1 t ht_eq (eG.symm c).2).symm
          refine ⟨ht_eq ▸ (eG.symm c).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · apply (e₂ t).injective
            apply Subtype.ext
            rw [hej, ← hc_eq]
            exact he₂_eq (eG.symm c).1 t ht_eq (eG.symm c).2
          · rw [← hidx_eq, eG.apply_symm_apply]
        · intro s _
          dsimp only [G]
          rw [eG.symm_apply_apply]
        · convert Finset.sum_filter _ _ }
  refine ⟨G, p₁, p₂, ?_⟩
  apply MeasPartitionHom.ext
  intro c
  simp only [MeasPartitionHom.comp_toFun, p₁, p₂]
  have h1 := (hS₁_mem (eG.symm c).1
    (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).1).mp
    (e₁ (eG.symm c).1 (g₁ (eG.symm c).1 (eG.symm c).2)).2
  have h2 := (hS₂_mem (eG.symm c).1
    (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).1).mp
    (e₂ (eG.symm c).1 (g₂ (eG.symm c).1 (eG.symm c).2)).2
  exact h1.trans h2.symm

/-- **Proposition 3.3 (`\label{prop:fraissemeasure}`, part 3)**: For every group-like set `V`,
the category `\mathcal{F}_V` (`MeasPartition V`) is directed. -/
theorem directed_measPartition {V : Set ℝ} (hV : IsGroupLike V)
    (E₁ E₂ : MeasPartition V) :
    ∃ (G : MeasPartition V) (_ : MeasPartitionHom G E₁) (_ : MeasPartitionHom G E₂), True := by
  obtain ⟨G, p₁, p₂, -⟩ := amalgamation_measPartition hV E₁ E₂ (trivialMeasPartition V hV)
    (toTrivialMeasPartition hV E₁) (toTrivialMeasPartition hV E₂)
  exact ⟨G, p₁, p₂, trivial⟩

end FraisseCategoryProperties

end

end Papers.arxiv_2501_17098

