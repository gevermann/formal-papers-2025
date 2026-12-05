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

public import PaperLib.MeasureTheory.Constructions.Basic
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2501_17098.Preliminaries
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Topology.MetricSpace.Polish

/-!
# Good Measures on the Cantor Space, Clopen Partitions, and the Category $\mathcal{F}_V$

This module formalizes the foundational definitions and first results of Section 3
(`\label{sec:good-ultra}`) of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Canonical carriers on the Cantor space**:
   - `CantorSpace := ℕ → Bool` (`2^ℕ`).
   - `MeasurePreservingHomeo μ`: the Polish topological group $\mathrm{Homeo}(2^{\mathbb{N}}, \mu)$
     of $\mu$-preserving homeomorphisms of the Cantor space, realized as a closed subgroup of
     `CantorSpace ≃ₜ CantorSpace` equipped with Arens's bilateral compact-open topology.
   - `clopenValuesSet μ`: the set $V_\mu \subseteq [0, 1]$ of values attained by $\mu$ on clopen
     subsets of $2^{\mathbb{N}}$.
2. **Subset condition and good measures**:
   - `HasSubsetCondition μ`: whenever $A, B \subseteq 2^{\mathbb{N}}$ are clopen with
     $\mu(A) < \mu(B)$, there exists a clopen subset $W \subseteq B$ with $\mu(W) = \mu(A)$.
   - `IsGoodMeasure μ`: full (`Measure.IsOpenPosMeasure`), nonatomic (`NullSingletonClass`), and
     satisfying `HasSubsetCondition μ`.
   - **Proposition 3.1** (`\label{PN-good-nonatomic}`,
     `isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition`): every full Borel probability
     measure on $2^{\mathbb{N}}$ satisfying the subset condition is automatically nonatomic, hence
     good.
   - **Akin's Proposition 2.4** (`isGroupLike_clopenValuesSet`): for every good measure $\mu$,
     `clopenValuesSet μ` is group-like (`IsGroupLike`).
3. **Clopen partitions $\mathcal{P}$ and the category $\mathcal{F}_V$**:
   - `ClopenPartition` ($\mathcal{P}$): finite partitions of $2^{\mathbb{N}}$ into nonempty clopen
     sets, with refinement morphisms (`ClopenPartition.Refines`) and common refinements
     (`ClopenPartition.sup`).
   - `MeasPartition V` ($\mathcal{F}_V$): pairs $(P, \mu)$ where $P \in \mathcal{P}$ and $\mu$ is a
     strictly positive $V$-valued probability weight on $P$, with surjective weight-pushforward
     morphisms (`MeasPartitionHom`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2501_17098

/-! ### 1. Cantor Space, Clopen Values Set, and Measure-Preserving Homeomorphisms -/

/-- Canonical carrier for the Cantor space `2^ℕ`. -/
abbrev CantorSpace : Type := ℕ → Bool

/-- The set `V_μ ⊆ [0, 1]` of measures of clopen subsets of `2^ℕ`. -/
def clopenValuesSet (μ : ProbabilityMeasure CantorSpace) : Set ℝ :=
  { r : ℝ | ∃ U : TopologicalSpace.Clopens CantorSpace,
    ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) = r }

/-- Definitional unfolding of `clopenValuesSet`. -/
lemma clopenValuesSet_def (μ : ProbabilityMeasure CantorSpace) :
    clopenValuesSet μ =
      { r : ℝ | ∃ U : TopologicalSpace.Clopens CantorSpace,
        ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) = r } :=
  rfl

@[simp]
lemma mem_clopenValuesSet_iff {μ : ProbabilityMeasure CantorSpace} {r : ℝ} :
    r ∈ clopenValuesSet μ ↔
      ∃ U : TopologicalSpace.Clopens CantorSpace, ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) = r :=
  Iff.rfl

lemma apply_clopens_mem_clopenValuesSet (μ : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) :
    ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) ∈ clopenValuesSet μ :=
  ⟨U, rfl⟩

lemma zero_mem_clopenValuesSet (μ : ProbabilityMeasure CantorSpace) :
    (0 : ℝ) ∈ clopenValuesSet μ := by
  refine ⟨⊥, ?_⟩
  simp

lemma one_mem_clopenValuesSet (μ : ProbabilityMeasure CantorSpace) :
    (1 : ℝ) ∈ clopenValuesSet μ := by
  refine ⟨⊤, ?_⟩
  simp

lemma clopenValuesSet_subset_Icc (μ : ProbabilityMeasure CantorSpace) :
    clopenValuesSet μ ⊆ Icc 0 1 := by
  rintro _ ⟨U, rfl⟩
  exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.mpr (μ.apply_le_one _)⟩

/-- The subgroup `Homeo(2^ℕ, μ)` of `μ`-preserving homeomorphisms of `CantorSpace`. -/
def MeasurePreservingHomeo (μ : ProbabilityMeasure CantorSpace) :
    Subgroup (CantorSpace ≃ₜ CantorSpace) where
  carrier := { φ : CantorSpace ≃ₜ CantorSpace |
    MeasurePreserving φ (μ : Measure CantorSpace) (μ : Measure CantorSpace) }
  mul_mem' {φ ψ} hφ hψ := hφ.comp hψ
  one_mem' := MeasurePreserving.id _
  inv_mem' {φ} hφ :=
    ⟨φ.symm.measurable, by
      calc
        Measure.map φ.symm (μ : Measure CantorSpace)
            = Measure.map φ.symm (Measure.map φ (μ : Measure CantorSpace)) := by
                rw [hφ.map_eq]
        _ = Measure.map (φ.symm ∘ φ) (μ : Measure CantorSpace) := by
                rw [Measure.map_map φ.symm.measurable φ.measurable]
        _ = (μ : Measure CantorSpace) := by simp⟩

lemma mem_measurePreservingHomeo_iff {μ : ProbabilityMeasure CantorSpace}
    {φ : CantorSpace ≃ₜ CantorSpace} :
    φ ∈ MeasurePreservingHomeo μ ↔
      MeasurePreserving φ (μ : Measure CantorSpace) (μ : Measure CantorSpace) :=
  Iff.rfl

private lemma top_cantorSpace_eq_generateFrom_wordCylinder :
    (inferInstance : TopologicalSpace CantorSpace) =
      TopologicalSpace.generateFrom (Set.range (PiNat.wordCylinder (α := Bool))) := by
  refine le_antisymm (le_generateFrom ?_) ?_
  · rintro _ ⟨w, rfl⟩
    exact PiNat.isOpen_wordCylinder w
  · intro U hUo
    have hU_eq : U = ⋃ (w : List Bool) (_ : PiNat.wordCylinder w ⊆ U), PiNat.wordCylinder w := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun hxU ↦ ?_, fun ⟨w, hwU, hxw⟩ ↦ hwU hxw⟩
      have hnhds : U ∈ 𝓝 x := hUo.mem_nhds hxU
      rw [nhds_pi] at hnhds
      obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
      let n : ℕ := hI.toFinset.sup id + 1
      let w : List Bool := List.ofFn fun i : Fin n ↦ x i
      refine ⟨w, fun z hz ↦ ht_sub fun i hi ↦ ?_, ?_⟩
      · rw [PiNat.mem_wordCylinder_iff] at hz
        have hin : i < w.length := by
          rw [List.length_ofFn]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
        have hzi := hz i hin
        simp only [w, List.getElem_ofFn] at hzi
        rw [hzi]
        exact mem_of_mem_nhds (ht_mem i)
      · rw [PiNat.mem_wordCylinder_iff]
        intro i hi
        simp only [w, List.getElem_ofFn]
    rw [hU_eq]
    refine @isOpen_iUnion _ _ (TopologicalSpace.generateFrom _)
      (fun w : List Bool ↦ ⋃ (_ : PiNat.wordCylinder w ⊆ U), PiNat.wordCylinder w) fun w ↦ ?_
    refine @isOpen_iUnion _ _ (TopologicalSpace.generateFrom _)
      (fun _ : PiNat.wordCylinder w ⊆ U ↦ PiNat.wordCylinder w) fun _ ↦ ?_
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨w, rfl⟩

private lemma borel_cantorSpace_eq_generateFrom_wordCylinder :
    (inferInstance : MeasurableSpace CantorSpace) =
      MeasurableSpace.generateFrom (Set.range (PiNat.wordCylinder (α := Bool))) := by
  rw [BorelSpace.measurable_eq (α := CantorSpace)]
  exact borel_eq_generateFrom_of_subbasis top_cantorSpace_eq_generateFrom_wordCylinder

private lemma isPiSystem_range_wordCylinder :
    IsPiSystem (Set.range (PiNat.wordCylinder (α := Bool))) := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ ⟨y, hyv, hyw⟩
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hyv hyw with hvw | hwv
  · exact ⟨w, (inter_eq_right.mpr hvw.wordCylinder_subset).symm⟩
  · exact ⟨v, (inter_eq_left.mpr hwv.wordCylinder_subset).symm⟩

/-- A homeomorphism `φ` of `CantorSpace` preserves `μ` iff `μ (φ ⁻¹' U) = μ U` for every clopen
set `U`. -/
lemma mem_measurePreservingHomeo_iff_forall_clopens {μ : ProbabilityMeasure CantorSpace}
    {φ : CantorSpace ≃ₜ CantorSpace} :
    φ ∈ MeasurePreservingHomeo μ ↔
      ∀ U : TopologicalSpace.Clopens CantorSpace,
        (μ : Measure CantorSpace) (φ ⁻¹' (U : Set CantorSpace)) =
          (μ : Measure CantorSpace) (U : Set CantorSpace) := by
  rw [mem_measurePreservingHomeo_iff]
  refine ⟨fun hφ U ↦ hφ.measure_preimage U.isClopen.isClosed.measurableSet.nullMeasurableSet,
    fun hcl ↦ ?_⟩
  refine ⟨φ.measurable, ?_⟩
  refine ext_of_generate_finite (μ := Measure.map φ (μ : Measure CantorSpace))
    (ν := (μ : Measure CantorSpace)) (Set.range (PiNat.wordCylinder (α := Bool)))
    borel_cantorSpace_eq_generateFrom_wordCylinder isPiSystem_range_wordCylinder ?_ (by simp)
  rintro _ ⟨w, rfl⟩
  rw [Measure.map_apply φ.measurable (PiNat.measurableSet_wordCylinder w)]
  exact hcl ⟨PiNat.wordCylinder w, PiNat.isClopen_wordCylinder w⟩

/-- `Homeo(2^ℕ, μ)` is a closed subgroup of `Homeo(2^ℕ)`. -/
theorem isClosed_measurePreservingHomeo (μ : ProbabilityMeasure CantorSpace) :
    IsClosed (MeasurePreservingHomeo μ : Set (CantorSpace ≃ₜ CantorSpace)) := by
  have heq : (MeasurePreservingHomeo μ : Set (CantorSpace ≃ₜ CantorSpace)) =
      ⋂ U : TopologicalSpace.Clopens CantorSpace,
        { φ : CantorSpace ≃ₜ CantorSpace |
          (μ : Measure CantorSpace) (φ ⁻¹' (U : Set CantorSpace)) =
            (μ : Measure CantorSpace) (U : Set CantorSpace) } := by
    ext φ
    simp [mem_measurePreservingHomeo_iff_forall_clopens]
  rw [heq]
  refine isClosed_iInter fun U ↦ ?_
  refine isClosed_iff_clusterPt.mpr fun φ hcl ↦ ?_
  let A : Set CantorSpace := φ ⁻¹' (U : Set CantorSpace)
  let B : Set CantorSpace := φ ⁻¹' (U : Set CantorSpace)ᶜ
  have hA_comp : IsCompact A := (U.isClopen.isClosed.preimage φ.continuous).isCompact
  have hB_comp : IsCompact B :=
    ((isClosed_compl_iff.mpr U.isClopen.isOpen).preimage φ.continuous).isCompact
  let N : Set (CantorSpace ≃ₜ CantorSpace) :=
    { ψ : CantorSpace ≃ₜ CantorSpace | MapsTo ψ A (U : Set CantorSpace) } ∩
      { ψ : CantorSpace ≃ₜ CantorSpace | MapsTo ψ B (U : Set CantorSpace)ᶜ }
  have hNo : IsOpen N :=
    (Homeomorph.isOpen_setOf_mapsTo hA_comp U.isClopen.isOpen).inter
      (Homeomorph.isOpen_setOf_mapsTo hB_comp (isOpen_compl_iff.mpr U.isClopen.isClosed))
  have hφN : φ ∈ N := ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  obtain ⟨ψ, hψN, hψ_mem⟩ :=
    (clusterPt_iff_nonempty.mp hcl) (U := N)
      (V := { ψ : CantorSpace ≃ₜ CantorSpace |
        (μ : Measure CantorSpace) (ψ ⁻¹' (U : Set CantorSpace)) =
          (μ : Measure CantorSpace) (U : Set CantorSpace) })
      (hNo.mem_nhds hφN) (Filter.mem_principal_self _)
  have hpre_eq : ψ ⁻¹' (U : Set CantorSpace) = φ ⁻¹' (U : Set CantorSpace) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hψN.1 hx⟩
    by_contra hnx
    exact hψN.2 hnx hx
  change (μ : Measure CantorSpace) (φ ⁻¹' (U : Set CantorSpace)) =
    (μ : Measure CantorSpace) (U : Set CantorSpace)
  rw [← hpre_eq]
  exact hψ_mem

private lemma isClopen_biUnion_wordCylinder (S : Finset (List Bool)) :
    IsClopen (⋃ w ∈ S, PiNat.wordCylinder w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isClopen_empty]
  | insert w S _ ih =>
    have heq : (⋃ v ∈ insert w S, PiNat.wordCylinder v) =
        PiNat.wordCylinder w ∪ (⋃ v ∈ S, PiNat.wordCylinder v) := by
      ext x; simp
    rw [heq]
    exact (PiNat.isClopen_wordCylinder w).union ih

private lemma countable_clopens_cantorSpace :
    Countable (TopologicalSpace.Clopens CantorSpace) := by
  have hsurj : ∃ f : Finset (List Bool) → TopologicalSpace.Clopens CantorSpace,
      Function.Surjective f := by
    refine ⟨fun S ↦ ⟨⋃ w ∈ S, PiNat.wordCylinder w, isClopen_biUnion_wordCylinder S⟩, fun U ↦ ?_⟩
    let W := { w : List Bool // PiNat.wordCylinder w ⊆ (U : Set CantorSpace) }
    have hcov : (U : Set CantorSpace) ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := by
      intro x hxU
      have hnhds : (U : Set CantorSpace) ∈ 𝓝 x := U.isClopen.isOpen.mem_nhds hxU
      rw [nhds_pi] at hnhds
      obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
      let n : ℕ := hI.toFinset.sup id + 1
      let w : List Bool := List.ofFn fun i : Fin n ↦ x i
      have hw_sub : PiNat.wordCylinder w ⊆ (U : Set CantorSpace) := by
        intro z hz
        refine ht_sub fun i hi ↦ ?_
        rw [PiNat.mem_wordCylinder_iff] at hz
        have hin : i < w.length := by
          rw [List.length_ofFn]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
        have hzi := hz i hin
        simp only [w, List.getElem_ofFn] at hzi
        rw [hzi]
        exact mem_of_mem_nhds (ht_mem i)
      refine mem_iUnion.mpr ⟨⟨w, hw_sub⟩, ?_⟩
      rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      simp only [w, List.getElem_ofFn]
    obtain ⟨S, hS_cov⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
      (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
    refine ⟨S.image Subtype.val, TopologicalSpace.Clopens.ext ?_⟩
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · simp only [TopologicalSpace.Clopens.coe_mk, Finset.mem_image, mem_iUnion, exists_prop] at hz
      rcases hz with ⟨_, ⟨w, _, rfl⟩, hzw⟩
      exact w.2 hzw
    · obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cov hz)
      simp only [TopologicalSpace.Clopens.coe_mk, Finset.mem_image, mem_iUnion, exists_prop]
      exact ⟨w.1, ⟨w, hwS, rfl⟩, hzw⟩
  obtain ⟨f, hf⟩ := hsurj
  exact hf.countable

private instance instDiscreteTopologyContinuousMapCantorBool :
    DiscreteTopology C(CantorSpace, Bool) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  let K₀ : Set CantorSpace := g ⁻¹' {false}
  let K₁ : Set CantorSpace := g ⁻¹' {true}
  have hK₀ : IsCompact K₀ :=
    ((isClosed_discrete {false}).preimage g.continuous).isCompact
  have hK₁ : IsCompact K₁ :=
    ((isClosed_discrete {true}).preimage g.continuous).isCompact
  have heq : ({g} : Set C(CantorSpace, Bool)) =
      { h : C(CantorSpace, Bool) | MapsTo h K₀ {false} } ∩
        { h : C(CantorSpace, Bool) | MapsTo h K₁ {true} } := by
    ext h
    simp only [mem_singleton_iff, mem_inter_iff, Set.mem_ofPred_eq, MapsTo, mem_preimage, K₀, K₁]
    refine ⟨by rintro rfl; exact ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    ext x
    cases hgx : g x
    · exact h0 hgx
    · exact h1 hgx
  rw [heq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK₀ (isOpen_discrete _)).inter
    (ContinuousMap.isOpen_setOfPred_mapsTo hK₁ (isOpen_discrete _))

private noncomputable instance instPolishSpaceContinuousMapCantorBool :
    PolishSpace C(CantorSpace, Bool) := by
  classical
  have hcnt : Countable C(CantorSpace, Bool) := by
    have : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantorSpace
    refine Function.Injective.countable (f := fun g : C(CantorSpace, Bool) ↦
      (⟨g ⁻¹' {true}, (isClopen_discrete {true}).preimage g.continuous⟩ :
        TopologicalSpace.Clopens CantorSpace)) fun g₁ g₂ h ↦ ?_
    ext x
    have hset : g₁ ⁻¹' {true} = g₂ ⁻¹' {true} := congrArg SetLike.coe h
    have hx : x ∈ g₁ ⁻¹' {true} ↔ x ∈ g₂ ⁻¹' {true} := by rw [hset]
    simp only [mem_preimage, mem_singleton_iff] at hx
    cases hg1 : g₁ x <;> cases hg2 : g₂ x <;> simp_all
  let _ : Encodable C(CantorSpace, Bool) := Encodable.ofCountable _
  let e : C(CantorSpace, Bool) ≃ Set.range (Encodable.encode : C(CantorSpace, Bool) → ℕ) :=
    Equiv.ofInjective Encodable.encode Encodable.encode_injective
  have _ : PolishSpace (Set.range (Encodable.encode : C(CantorSpace, Bool) → ℕ)) :=
    (isClosed_discrete _).polishSpace
  have htop : (inferInstance : TopologicalSpace C(CantorSpace, Bool)) =
      TopologicalSpace.induced e inferInstance := by
    ext s
    simp only [isOpen_induced_iff]
    exact ⟨fun _ ↦ ⟨e '' s,
      ⟨Subtype.val '' (e '' s), isOpen_discrete _, Subtype.val_injective.preimage_image _⟩,
      e.preimage_image s⟩, fun _ ↦ isOpen_discrete _⟩
  convert e.polishSpace_induced

private instance instPolishSpaceContinuousMapCantor :
    PolishSpace C(CantorSpace, CantorSpace) := by
  let e : C(CantorSpace, CantorSpace) ≃ (ℕ → C(CantorSpace, Bool)) :=
    (ContinuousMap.piEquiv (A := CantorSpace) (X := fun _ : ℕ ↦ Bool)).symm
  have hind : IsInducing e := by
    rw [isInducing_iff]
    refine le_antisymm ?_ ?_
    · rw [← continuous_iff_le_induced]
      exact continuous_pi fun i ↦ ContinuousMap.continuous_postcomp (ContinuousMap.eval i)
    · refine le_generateFrom ?_
      rintro _ ⟨K, hK, V, hV, rfl⟩
      rw [isOpen_induced_iff]
      have hopen_pre : IsOpen[TopologicalSpace.induced e inferInstance]
          { f : C(CantorSpace, CantorSpace) | MapsTo f K V } := by
        rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.induced e inferInstance)]
        intro f hf
        let W := { w : List Bool // PiNat.wordCylinder w ⊆ V }
        have hcov : f '' K ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := by
          rintro _ ⟨x, hxK, rfl⟩
          have hnhds : V ∈ 𝓝 (f x) := hV.mem_nhds (hf hxK)
          rw [nhds_pi] at hnhds
          obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
          let n : ℕ := hI.toFinset.sup id + 1
          let w : List Bool := List.ofFn fun i : Fin n ↦ f x i
          have hw_sub : PiNat.wordCylinder w ⊆ V := by
            intro z hz
            refine ht_sub fun i hi ↦ ?_
            rw [PiNat.mem_wordCylinder_iff] at hz
            have hin : i < w.length := by
              rw [List.length_ofFn]
              exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
            have hzi := hz i hin
            simp only [w, List.getElem_ofFn] at hzi
            rw [hzi]
            exact mem_of_mem_nhds (ht_mem i)
          refine mem_iUnion.mpr ⟨⟨w, hw_sub⟩, ?_⟩
          rw [PiNat.mem_wordCylinder_iff]
          intro i hi
          simp only [w, List.getElem_ofFn]
        obtain ⟨S, hS_cov⟩ := (hK.image f.continuous).elim_finite_subcover
          (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
        let N : ℕ := S.sup (fun w : W ↦ w.1.length)
        let O : Set (ℕ → C(CantorSpace, Bool)) :=
          ⋂ k ∈ Finset.range N, { g | g k = e f k }
        have hOo : IsOpen O := by
          rw [isOpen_pi_iff]
          intro g hg
          refine ⟨Finset.range N, fun k ↦ {e f k}, fun k hk ↦
            ⟨isOpen_discrete _, mem_iInter₂.mp hg k hk⟩, ?_⟩
          intro h hh
          simp only [O, mem_iInter]
          intro k hk
          exact hh k hk
        rw [nhds_induced]
        refine Filter.mem_comap.mpr ⟨O, hOo.mem_nhds (by simp [O]), fun h hh x hxK ↦ ?_⟩
        obtain ⟨w, hwS, hfxw⟩ := mem_iUnion₂.mp (hS_cov ⟨x, hxK, rfl⟩)
        refine w.2 ?_
        rw [PiNat.mem_wordCylinder_iff] at hfxw ⊢
        intro i hi
        have hiN : i ∈ Finset.range N :=
          Finset.mem_range.mpr (lt_of_lt_of_le hi
            (Finset.le_sup (f := fun w : W ↦ w.1.length) hwS))
        have hki := mem_iInter₂.mp hh i hiN
        have hval := congrArg (fun g : C(CantorSpace, Bool) ↦ g x) hki
        exact hval.trans (hfxw i hi)
      rwa [isOpen_induced_iff] at hopen_pre
  have hce : IsClosedEmbedding e :=
    { toIsInducing := hind
      injective := e.injective
      isClosed_range := e.surjective.range_eq.symm ▸ isClosed_univ }
  exact hce.polishSpace

/-- `Homeo(2^ℕ)` is a Polish topological group. -/
theorem polishSpace_homeoCantorSpace : PolishSpace (CantorSpace ≃ₜ CantorSpace) :=
  Homeomorph.isClosedEmbedding_bilateralEmbedding.polishSpace

/-- `Homeo(2^ℕ, μ)` is a Polish topological group for every Borel probability measure `μ`. -/
instance instPolishSpaceMeasurePreservingHomeo (μ : ProbabilityMeasure CantorSpace) :
    PolishSpace (MeasurePreservingHomeo μ) :=
  let _ : PolishSpace (CantorSpace ≃ₜ CantorSpace) := polishSpace_homeoCantorSpace
  (isClosed_measurePreservingHomeo μ).polishSpace

/-! ### 2. Subset Condition, Good Measures, Proposition 3.1, and Akin's Proposition 2.4 -/

/-- A Borel probability measure `μ` on `2^ℕ` satisfies the **subset condition** if whenever `A, B`
are clopen subsets with `μ(A) < μ(B)`, there exists a clopen subset `W ⊆ B` with `μ(W) = μ(A)`. -/
def HasSubsetCondition (μ : ProbabilityMeasure CantorSpace) : Prop :=
  ∀ A B : TopologicalSpace.Clopens CantorSpace,
    ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ) < ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ) →
      ∃ W : TopologicalSpace.Clopens CantorSpace,
        (W : Set CantorSpace) ⊆ (B : Set CantorSpace) ∧
          μ (W : Set CantorSpace) = μ (A : Set CantorSpace)

/-- Definitional unfolding of `HasSubsetCondition`. -/
lemma hasSubsetCondition_def (μ : ProbabilityMeasure CantorSpace) :
    HasSubsetCondition μ ↔
      ∀ A B : TopologicalSpace.Clopens CantorSpace,
        ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ) < ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ) →
          ∃ W : TopologicalSpace.Clopens CantorSpace,
            (W : Set CantorSpace) ⊆ (B : Set CantorSpace) ∧
              μ (W : Set CantorSpace) = μ (A : Set CantorSpace) :=
  Iff.rfl

/-- A Borel probability measure `μ` on `2^ℕ` is **good** if it is full (`Measure.IsOpenPosMeasure`),
nonatomic (`NullSingletonClass`), and satisfies the subset condition (`HasSubsetCondition`). -/
def IsGoodMeasure (μ : ProbabilityMeasure CantorSpace) : Prop :=
  Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧
    NullSingletonClass (μ : Measure CantorSpace) ∧
    HasSubsetCondition μ

/-- Definitional unfolding of `IsGoodMeasure`. -/
lemma isGoodMeasure_def (μ : ProbabilityMeasure CantorSpace) :
    IsGoodMeasure μ ↔
      Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧
        NullSingletonClass (μ : Measure CantorSpace) ∧
        HasSubsetCondition μ :=
  Iff.rfl

/-- Helper: every point `x ∈ CantorSpace` has a neighborhood basis of clopen cylinder sets
`PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i)`. -/
private lemma exists_clopen_nhds_measure_lt {μ : ProbabilityMeasure CantorSpace}
    (x : CantorSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : TopologicalSpace.Clopens CantorSpace,
      x ∈ (U : Set CantorSpace) ∧
        ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) <
          ((μ {x} : ℝ≥0) : ℝ) + ε := by
  let C : ℕ → Set CantorSpace := fun n ↦ PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i)
  have hC_meas : ∀ n, MeasurableSet (C n) :=
    fun n ↦ PiNat.measurableSet_wordCylinder _
  have hC_anti : Antitone C := by
    intro m n hmn z hz
    simp only [C, PiNat.mem_wordCylinder_iff, List.length_ofFn, List.getElem_ofFn] at hz ⊢
    intro i hi
    exact hz i (lt_of_lt_of_le hi hmn)
  have hC_iInter : (⋂ n : ℕ, C n) = {x} := by
    ext z
    simp only [C, mem_iInter, PiNat.mem_wordCylinder_iff, List.length_ofFn,
      List.getElem_ofFn, mem_singleton_iff]
    refine ⟨fun h ↦ funext fun i ↦ h (i + 1) i (Nat.lt_succ_self i), ?_⟩
    rintro rfl n i _
    rfl
  have htend : Tendsto (fun n ↦ (μ : Measure CantorSpace) (C n)) atTop
      (𝓝 ((μ : Measure CantorSpace) (⋂ n : ℕ, C n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hC_meas n).nullMeasurableSet) hC_anti
      ⟨0, measure_ne_top _ _⟩
  rw [hC_iInter] at htend
  have htend_real : Tendsto (fun n ↦ ((μ (C n) : ℝ≥0) : ℝ)) atTop
      (𝓝 (((μ {x} : ℝ≥0) : ℝ))) := by
    have h1 :=
      (ENNReal.continuousAt_toReal
        (measure_ne_top (μ : Measure CantorSpace) {x})).tendsto.comp htend
    have h2 : (ENNReal.toReal ∘ fun n ↦ (μ : Measure CantorSpace) (C n)) =
        fun n ↦ ((μ (C n) : ℝ≥0) : ℝ) := by
      ext n
      rw [Function.comp_apply, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ENNReal.coe_toReal]
    rw [h2, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] at h1
    exact h1
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.mp htend_real).2 (((μ {x} : ℝ≥0) : ℝ) + ε) (lt_add_of_pos_right _ hε)).exists
  refine ⟨⟨C n, PiNat.isClopen_wordCylinder _⟩, ?_, hn⟩
  simp [C, PiNat.mem_wordCylinder_iff]

/-- **Proposition 3.1** (`\label{PN-good-nonatomic}`): Every full Borel probability measure on
`2^ℕ` satisfying the subset condition is automatically nonatomic, hence good. -/
theorem noAtoms_of_isOpenPosMeasure_and_hasSubsetCondition
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hsub : HasSubsetCondition μ) :
    NullSingletonClass (μ : Measure CantorSpace) := by
  refine ⟨fun x ↦ ?_⟩
  by_contra hx_ne
  let c : ℝ := ((μ {x} : ℝ≥0) : ℝ)
  have hc_pos : 0 < c := by
    have hne0 : (μ {x} : ℝ≥0) ≠ 0 := by
      intro h0
      apply hx_ne
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h0, ENNReal.coe_zero]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne0)
  -- Construct `y : CantorSpace` with `μ {y} = 0` by repeatedly choosing the lighter half-cylinder
  have hex_y : ∃ y : CantorSpace, (μ : Measure CantorSpace) {y} = 0 := by
    have hstep : ∀ w : List Bool, ∃ b : Bool,
        ((μ (PiNat.wordCylinder (w ++ [b])) : ℝ≥0) : ℝ) ≤
          ((μ (PiNat.wordCylinder w) : ℝ≥0) : ℝ) / 2 := by
      intro w
      have hdisj : Disjoint (PiNat.wordCylinder (w ++ [false]))
          (PiNat.wordCylinder (w ++ [true])) := by
        rw [PiNat.disjoint_wordCylinder_iff]
        rintro (h | h)
        · have := h.eq_of_length_le (by simp)
          simp at this
        · have := h.eq_of_length_le (by simp)
          simp at this
      have hunion : PiNat.wordCylinder (w ++ [false]) ∪ PiNat.wordCylinder (w ++ [true]) =
          PiNat.wordCylinder w := by
        rw [← PiNat.iUnion_wordCylinder_append_singleton w]
        ext z
        simp [Bool.exists_bool]
      have hsum : (μ : Measure CantorSpace) (PiNat.wordCylinder w) =
          (μ : Measure CantorSpace) (PiNat.wordCylinder (w ++ [false])) +
            (μ : Measure CantorSpace) (PiNat.wordCylinder (w ++ [true])) := by
        rw [← hunion]
        exact measure_union hdisj (PiNat.measurableSet_wordCylinder _)
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ENNReal.coe_add, ENNReal.coe_inj] at hsum
      have hsum_real : ((μ (PiNat.wordCylinder w) : ℝ≥0) : ℝ) =
          ((μ (PiNat.wordCylinder (w ++ [false])) : ℝ≥0) : ℝ) +
            ((μ (PiNat.wordCylinder (w ++ [true])) : ℝ≥0) : ℝ) := by
        exact_mod_cast hsum
      rcases le_total ((μ (PiNat.wordCylinder (w ++ [false])) : ℝ≥0) : ℝ)
          ((μ (PiNat.wordCylinder (w ++ [true])) : ℝ≥0) : ℝ) with hle | hge
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by linarith⟩
    choose next hnext using hstep
    let pref : ℕ → List Bool := Nat.rec [] fun _ w ↦ w ++ [next w]
    have hpref_len : ∀ n, (pref n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [pref, ih]
    let y : CantorSpace := fun n ↦ next (pref n)
    have hy_mem : ∀ n, y ∈ PiNat.wordCylinder (pref n) := by
      intro n
      induction n with
      | zero => simp [pref, PiNat.wordCylinder_nil]
      | succ n ih =>
        rw [PiNat.mem_wordCylinder_iff] at ih ⊢
        intro i hi
        have hi' : i < n + 1 := by simpa [hpref_len] using hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · change y i = (pref n ++ [next (pref n)])[i]
          rw [List.getElem_append_left (by simp [hpref_len, hlt])]
          exact ih i (by simp [hpref_len, hlt])
        · subst heq
          change y i = (pref i ++ [next (pref i)])[i]
          have hlen : (pref i).length = i := hpref_len i
          simp [y, hlen]
    have hbound : ∀ n, ((μ (PiNat.wordCylinder (pref n)) : ℝ≥0) : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp [pref, PiNat.wordCylinder_nil]
      | succ n ih =>
        have h1 := hnext (pref n)
        have h2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
        linarith
    refine ⟨y, ?_⟩
    have hy_le : ∀ n, ((μ {y} : ℝ≥0) : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have hle : (μ : Measure CantorSpace) {y} ≤
          (μ : Measure CantorSpace) (PiNat.wordCylinder (pref n)) :=
        measure_mono (singleton_subset_iff.mpr (hy_mem n))
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe] at hle
      exact (NNReal.coe_le_coe.mpr hle).trans (hbound n)
    have hy_nonpos : ((μ {y} : ℝ≥0) : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall hy_le)
    have hy_nn0 : (μ {y} : ℝ≥0) = 0 :=
      le_antisymm (NNReal.coe_le_coe.mp (by simpa using hy_nonpos)) bot_le
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hy_nn0, ENNReal.coe_zero]
  obtain ⟨y, hy0⟩ := hex_y
  have hy0_real : ((μ {y} : ℝ≥0) : ℝ) = 0 := by
    have hy0_nn : (μ {y} : ℝ≥0) = 0 := by
      rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hy0,
        ENNReal.coe_zero]
    simp [hy0_nn]
  obtain ⟨V, hyV, hV_lt⟩ := exists_clopen_nhds_measure_lt (μ := μ) y hc_pos
  rw [hy0_real, zero_add] at hV_lt
  have hV_pos : 0 < ((μ (V : Set CantorSpace) : ℝ≥0) : ℝ) := by
    have hne0 : (μ : Measure CantorSpace) (V : Set CantorSpace) ≠ 0 :=
      hfull.open_pos _ V.isClopen.isOpen ⟨y, hyV⟩
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
  obtain ⟨U, hxU, hU_lt⟩ := exists_clopen_nhds_measure_lt (μ := μ) x hV_pos
  have hc_le_U : c ≤ ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) := by
    have hle : (μ : Measure CantorSpace) {x} ≤ (μ : Measure CantorSpace) (U : Set CantorSpace) :=
      measure_mono (singleton_subset_iff.mpr hxU)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe] at hle
    exact NNReal.coe_le_coe.mpr hle
  obtain ⟨W, hWU, hWV⟩ := hsub V U (hV_lt.trans_le hc_le_U)
  have hx_not_W : x ∉ (W : Set CantorSpace) := by
    intro hxW
    have hle : (μ : Measure CantorSpace) {x} ≤ (μ : Measure CantorSpace) (W : Set CantorSpace) :=
      measure_mono (singleton_subset_iff.mpr hxW)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe] at hle
    have hle' : c ≤ ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hle
    have hWV_real : ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) =
        ((μ (V : Set CantorSpace) : ℝ≥0) : ℝ) :=
      congrArg NNReal.toReal hWV
    linarith
  have hW_sub_diff : (W : Set CantorSpace) ⊆ (U : Set CantorSpace) \ {x} :=
    subset_sdiff.mpr ⟨hWU, disjoint_singleton_right.mpr hx_not_W⟩
  have hW_le_diff : (μ : Measure CantorSpace) (W : Set CantorSpace) ≤
      (μ : Measure CantorSpace) ((U : Set CantorSpace) \ {x}) :=
    measure_mono hW_sub_diff
  rw [measure_sdiff (singleton_subset_iff.mpr hxU) (measurableSet_singleton x).nullMeasurableSet
    (measure_ne_top _ _)] at hW_le_diff
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hW_le_diff
  have hW_le_real : ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) ≤
      ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) - c := by
    have hnn : (μ (W : Set CantorSpace) : ℝ≥0) ≤ μ (U : Set CantorSpace) - μ {x} := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_sub]
      exact hW_le_diff
    have hsub_le : μ {x} ≤ μ (U : Set CantorSpace) := by
      rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact measure_mono (singleton_subset_iff.mpr hxU)
    have := NNReal.coe_le_coe.mpr hnn
    rwa [NNReal.coe_sub hsub_le] at this
  have hWV_real : ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) =
      ((μ (V : Set CantorSpace) : ℝ≥0) : ℝ) :=
    congrArg NNReal.toReal hWV
  linarith

/-- **Proposition 3.1** (`\label{PN-good-nonatomic}`): Fullness plus the subset condition implies
`IsGoodMeasure`. -/
theorem isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hsub : HasSubsetCondition μ) :
    IsGoodMeasure μ :=
  ⟨hfull, noAtoms_of_isOpenPosMeasure_and_hasSubsetCondition hfull hsub, hsub⟩

/-- **Akin's Proposition 2.4** (Akin 1999): For every good measure `μ` on `2^ℕ`, its set of clopen
values `clopenValuesSet μ` is group-like (`IsGroupLike`). -/
theorem isGroupLike_clopenValuesSet {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) :
    IsGroupLike (clopenValuesSet μ) := by
  rcases hgood with ⟨hfull, hnoatom, hsub⟩
  have hcnt_clopens : Countable (TopologicalSpace.Clopens CantorSpace) :=
    countable_clopens_cantorSpace
  have hcnt_V : (clopenValuesSet μ).Countable := by
    have hsub_range : clopenValuesSet μ ⊆
        Set.range (fun U : TopologicalSpace.Clopens CantorSpace ↦
          ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ)) := by
      rintro r ⟨U, rfl⟩
      exact ⟨U, rfl⟩
    exact (Set.countable_range _).mono hsub_range
  have hinf_V : (clopenValuesSet μ).Infinite := by
    have hbisect : ∀ U : TopologicalSpace.Clopens CantorSpace,
        0 < ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) →
          ∃ W : TopologicalSpace.Clopens CantorSpace,
            0 < ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) ∧
              ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) <
                ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) := by
      intro U hU_pos
      have hU_ne : (U : Set CantorSpace).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at hU_pos
      obtain ⟨x, hxU⟩ := hU_ne
      have hx0 : (μ : Measure CantorSpace) {x} = 0 := measure_singleton x
      have hx0_real : ((μ {x} : ℝ≥0) : ℝ) = 0 := by
        have hx0_nn : (μ {x} : ℝ≥0) = 0 := by
          rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hx0,
            ENNReal.coe_zero]
        simp [hx0_nn]
      obtain ⟨V, hxV, hV_lt⟩ := exists_clopen_nhds_measure_lt (μ := μ) x hU_pos
      rw [hx0_real, zero_add] at hV_lt
      refine ⟨U ⊓ V, ?_, ?_⟩
      · have hne0 : (μ : Measure CantorSpace)
            ((U ⊓ V : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) ≠ 0 :=
          hfull.open_pos _ (U ⊓ V).isClopen.isOpen ⟨x, hxU, hxV⟩
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
      · have hle : (μ : Measure CantorSpace)
            ((U ⊓ V : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) ≤
              (μ : Measure CantorSpace) (V : Set CantorSpace) :=
          measure_mono inter_subset_right
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
          ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe] at hle
        exact (NNReal.coe_le_coe.mpr hle).trans_lt hV_lt
    choose step hstep_pos hstep_lt using hbisect
    let seq : ℕ → { U : TopologicalSpace.Clopens CantorSpace //
        0 < ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) } :=
      Nat.rec ⟨⊤, by simp⟩ fun _ prev ↦ ⟨step prev.1 prev.2, hstep_pos prev.1 prev.2⟩
    have hanti : StrictAnti (fun n ↦ ((μ ((seq n).1 : Set CantorSpace) : ℝ≥0) : ℝ)) :=
      strictAnti_nat_of_succ_lt fun n ↦ hstep_lt (seq n).1 (seq n).2
    exact Set.infinite_of_injective_forall_mem hanti.injective
      (fun n ↦ apply_clopens_mem_clopenValuesSet μ (seq n).1)
  have hcompl_val : ∀ A : TopologicalSpace.Clopens CantorSpace,
      ((μ ((Aᶜ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) : ℝ≥0) : ℝ) =
        1 - ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro A
    have hcompl : ((Aᶜ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) =
        (A : Set CantorSpace)ᶜ := rfl
    rw [hcompl]
    have hprob : (μ : Measure CantorSpace) (A : Set CantorSpace)ᶜ =
        1 - (μ : Measure CantorSpace) (A : Set CantorSpace) :=
      prob_compl_eq_one_sub A.isClopen.isClosed.measurableSet
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.coe_one,
      ← ENNReal.coe_sub, ENNReal.coe_inj] at hprob
    have hprob_real := congrArg NNReal.toReal hprob
    rw [NNReal.coe_sub (μ.apply_le_one _), NNReal.coe_one] at hprob_real
    exact hprob_real
  rw [isGroupLike_iff]
  refine ⟨zero_mem_clopenValuesSet μ, one_mem_clopenValuesSet μ, clopenValuesSet_subset_Icc μ,
    hcnt_V, hinf_V, ?_, ?_, ?_⟩
  · -- Closure under `1 - u`
    rintro u ⟨A, rfl⟩
    exact ⟨Aᶜ, hcompl_val A⟩
  · -- Closure under `v - u` when `u ≤ v`
    rintro u ⟨A, rfl⟩ v ⟨B, rfl⟩ huv
    rcases eq_or_lt_of_le huv with heq | hlt
    · rw [heq, sub_self]
      exact zero_mem_clopenValuesSet μ
    · obtain ⟨W, hWB, hWA⟩ := hsub A B hlt
      refine ⟨B \ W, ?_⟩
      have hdiff_set : ((B \ W : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) =
          (B : Set CantorSpace) \ (W : Set CantorSpace) := rfl
      rw [hdiff_set]
      have hmeas_diff : (μ : Measure CantorSpace) ((B : Set CantorSpace) \ (W : Set CantorSpace)) =
          (μ : Measure CantorSpace) (B : Set CantorSpace) -
            (μ : Measure CantorSpace) (W : Set CantorSpace) :=
        measure_sdiff hWB W.isClopen.isClosed.measurableSet.nullMeasurableSet (measure_ne_top _ _)
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ENNReal.coe_sub, ENNReal.coe_inj] at hmeas_diff
      have hWA_le : μ (W : Set CantorSpace) ≤ μ (B : Set CantorSpace) := by
        rw [hWA]
        exact NNReal.coe_le_coe.mp huv
      rw [hmeas_diff, NNReal.coe_sub hWA_le, hWA]
  · -- Closure under `u + v` when `u + v ≤ 1`
    rintro u ⟨A, rfl⟩ v ⟨B, rfl⟩ huv
    rcases eq_or_lt_of_le (le_sub_iff_add_le'.mpr huv) with heq | hlt
    · rw [heq]
      convert one_mem_clopenValuesSet μ using 1
      ring
    · rw [← hcompl_val A] at hlt
      obtain ⟨W, hWAc, hWB⟩ := hsub B Aᶜ hlt
      refine ⟨A ⊔ W, ?_⟩
      have hsup_set : ((A ⊔ W : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) =
          (A : Set CantorSpace) ∪ (W : Set CantorSpace) := rfl
      rw [hsup_set]
      have hdisj : Disjoint (A : Set CantorSpace) (W : Set CantorSpace) :=
        disjoint_compl_right.mono_right hWAc
      have hunion : (μ : Measure CantorSpace) ((A : Set CantorSpace) ∪ (W : Set CantorSpace)) =
          (μ : Measure CantorSpace) (A : Set CantorSpace) +
            (μ : Measure CantorSpace) (W : Set CantorSpace) :=
        measure_union hdisj W.isClopen.isClosed.measurableSet
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ENNReal.coe_add, ENNReal.coe_inj] at hunion
      rw [hunion, NNReal.coe_add, hWB]

/-! ### 3. Clopen Partitions $\mathcal{P}$ and the Category $\mathcal{F}_V$ -/

/-- A finite clopen partition `P ∈ \mathcal{P}` of `CantorSpace` into nonempty pairwise-disjoint
clopen sets. -/
structure ClopenPartition where
  /-- The finite collection of clopen cells. -/
  cells : Finset (TopologicalSpace.Clopens CantorSpace)
  /-- Every cell is nonempty. -/
  nonempty_cells : ∀ p ∈ cells, (p : Set CantorSpace).Nonempty
  /-- Distinct cells are disjoint. -/
  pairwiseDisjoint : (cells : Set (TopologicalSpace.Clopens CantorSpace)).PairwiseDisjoint
    (fun p ↦ (p : Set CantorSpace))
  /-- The union of all cells is `CantorSpace`. -/
  iUnion_eq_univ : (⋃ p ∈ cells, (p : Set CantorSpace)) = Set.univ

attribute [ext] ClopenPartition

/-- Every point `x ∈ CantorSpace` belongs to a unique cell of a `ClopenPartition`. -/
lemma ClopenPartition.existsUnique_mem (P : ClopenPartition) (x : CantorSpace) :
    ∃! p : P.cells, x ∈ (p.1 : Set CantorSpace) := by
  have hx : x ∈ (⋃ p ∈ P.cells, (p : Set CantorSpace)) := by
    rw [P.iUnion_eq_univ]; exact mem_univ x
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
  refine ⟨⟨p, hp⟩, hxp, fun ⟨q, hq⟩ hxq ↦ Subtype.ext ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint hp hq (Ne.symm hne)) hxp hxq

/-- A refinement morphism `π : R → Q` in `\mathcal{P}` (`R` refines `Q`). -/
structure ClopenPartition.Refines (R Q : ClopenPartition) where
  /-- The refinement map sending each cell of `R` to the unique cell of `Q` containing it. -/
  toFun : R.cells → Q.cells
  /-- Each cell of `R` is contained in its image cell in `Q`. -/
  subset : ∀ r : R.cells, (r.1 : Set CantorSpace) ⊆ ((toFun r).1 : Set CantorSpace)

lemma ClopenPartition.Refines.surjective {R Q : ClopenPartition} (π : R.Refines Q) :
    Function.Surjective π.toFun := by
  intro q
  obtain ⟨x, hxq⟩ := Q.nonempty_cells q.1 q.2
  obtain ⟨r, hxr, -⟩ := R.existsUnique_mem x
  refine ⟨r, Subtype.ext ?_⟩
  have hxq' : x ∈ ((π.toFun r).1 : Set CantorSpace) := π.subset r hxr
  by_contra hne
  exact Set.disjoint_left.mp (Q.pairwiseDisjoint (π.toFun r).2 q.2 hne) hxq' hxq

/-- Identity refinement on `P`. -/
def ClopenPartition.Refines.id (P : ClopenPartition) : P.Refines P where
  toFun := _root_.id
  subset _ := Subset.rfl

/-- Composition of refinement morphisms in `\mathcal{P}`. -/
def ClopenPartition.Refines.comp {S R Q : ClopenPartition}
    (π₁ : R.Refines Q) (π₂ : S.Refines R) : S.Refines Q where
  toFun := π₁.toFun ∘ π₂.toFun
  subset s := (π₂.subset s).trans (π₁.subset (π₂.toFun s))

/-- Common refinement `P ∨ Q` of two clopen partitions `P, Q ∈ \mathcal{P}`. -/
noncomputable def ClopenPartition.sup (P Q : ClopenPartition) : ClopenPartition where
  cells := by
    classical
    exact ((P.cells ×ˢ Q.cells).image (fun pq ↦ pq.1 ⊓ pq.2)).filter
      (fun c ↦ (c : Set CantorSpace).Nonempty)
  nonempty_cells := by
    classical
    intro _ hc
    exact (Finset.mem_filter.mp hc).2
  pairwiseDisjoint := by
    classical
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨⟨p₁, q₁⟩, hpq₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1
    obtain ⟨⟨p₂, q₂⟩, hpq₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1
    rw [Finset.mem_product] at hpq₁ hpq₂
    rw [Function.onFun, Set.disjoint_left]
    intro x ⟨hxp₁, hxq₁⟩ ⟨hxp₂, hxq₂⟩
    have hp_eq : p₁ = p₂ := by
      by_contra hpne
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hpq₁.1 hpq₂.1 hpne) hxp₁ hxp₂
    have hq_eq : q₁ = q₂ := by
      by_contra hqne
      exact Set.disjoint_left.mp (Q.pairwiseDisjoint hpq₁.2 hpq₂.2 hqne) hxq₁ hxq₂
    exact hne (by rw [hp_eq, hq_eq])
  iUnion_eq_univ := by
    classical
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨p, hxp, -⟩ := P.existsUnique_mem x
    obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x
    refine ⟨p.1 ⊓ q.1, ?_, hxp, hxq⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(p.1, q.1), Finset.mem_product.mpr ⟨p.2, q.2⟩, rfl⟩,
      ⟨x, hxp, hxq⟩⟩

lemma ClopenPartition.mem_sup_iff (P Q : ClopenPartition)
    (c : TopologicalSpace.Clopens CantorSpace) :
    c ∈ (P.sup Q).cells ↔
      (∃ p ∈ P.cells, ∃ q ∈ Q.cells, p ⊓ q = c) ∧ (c : Set CantorSpace).Nonempty := by
  classical
  dsimp only [ClopenPartition.sup]
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨pq, hpq, hinf⟩, hne⟩ ↦ ⟨⟨pq.1, (Finset.mem_product.mp hpq).1,
    pq.2, (Finset.mem_product.mp hpq).2, hinf⟩, hne⟩,
    fun ⟨⟨p, hp, q, hq, hinf⟩, hne⟩ ↦ ⟨⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hinf⟩, hne⟩⟩

/-- Left projection from the common refinement `P.sup Q` onto `P`. -/
noncomputable def ClopenPartition.refinesLeft (P Q : ClopenPartition) :
    (P.sup Q).Refines P where
  toFun c :=
    let ex := (ClopenPartition.mem_sup_iff P Q c.1).mp c.2 |>.1
    ⟨ex.choose, ex.choose_spec.1⟩
  subset c := by
    let ex := (ClopenPartition.mem_sup_iff P Q c.1).mp c.2 |>.1
    have hspec : ex.choose ⊓ ex.choose_spec.2.choose = c.1 :=
      ex.choose_spec.2.choose_spec.2
    have hsub : ((ex.choose ⊓ ex.choose_spec.2.choose : TopologicalSpace.Clopens CantorSpace) :
        Set CantorSpace) ⊆ (ex.choose : Set CantorSpace) :=
      inter_subset_left
    simpa only [hspec] using hsub

/-- Right projection from the common refinement `P.sup Q` onto `Q`. -/
noncomputable def ClopenPartition.refinesRight (P Q : ClopenPartition) :
    (P.sup Q).Refines Q where
  toFun c :=
    let ex := (ClopenPartition.mem_sup_iff P Q c.1).mp c.2 |>.1
    ⟨ex.choose_spec.2.choose, ex.choose_spec.2.choose_spec.1⟩
  subset c := by
    let ex := (ClopenPartition.mem_sup_iff P Q c.1).mp c.2 |>.1
    have hspec : ex.choose ⊓ ex.choose_spec.2.choose = c.1 :=
      ex.choose_spec.2.choose_spec.2
    have hsub : ((ex.choose ⊓ ex.choose_spec.2.choose : TopologicalSpace.Clopens CantorSpace) :
        Set CantorSpace) ⊆ (ex.choose_spec.2.choose : Set CantorSpace) :=
      inter_subset_right
    simpa only [hspec] using hsub

/-- An object `(P, μ)` of the category `\mathcal{F}_V`: a clopen partition `P` equipped with a
strictly positive `V`-valued probability distribution on `P.cells`. -/
structure MeasPartition (V : Set ℝ) where
  /-- The underlying clopen partition of `2^ℕ`. -/
  P : ClopenPartition
  /-- Strictly positive `V`-valued probability weights on the cells of `P`. -/
  val : P.cells → ℝ
  /-- Every cell weight lies in `V`. -/
  mem_V : ∀ p : P.cells, val p ∈ V
  /-- Every cell weight is strictly positive. -/
  pos : ∀ p : P.cells, 0 < val p
  /-- The cell weights sum to `1`. -/
  sum_eq_one : ∑ p : P.cells, val p = 1

/-- An `\mathcal{F}_V`-morphism from `(P_ν, ν)` to `(P_μ, μ)`: a surjection `f : P_ν → P_μ`
preserving cell weights via fiber sums (`μ(x) = ∑_{y ∈ f⁻¹(x)} ν(y)`). -/
structure MeasPartitionHom {V : Set ℝ} (A B : MeasPartition V) where
  /-- Underlying map on cells. -/
  toFun : A.P.cells → B.P.cells
  /-- Surjectivity onto `B.P.cells`. -/
  surjective : Function.Surjective toFun
  /-- Pushforward of weights along `toFun`. -/
  sum_fiber_eq : ∀ q : B.P.cells,
    B.val q =
      let _ := Classical.propDecidable
      ∑ p : A.P.cells, if toFun p = q then A.val p else 0

theorem MeasPartitionHom.sum_fiber_filter_eq {V : Set ℝ} {A B : MeasPartition V}
    (f : MeasPartitionHom A B) [DecidableEq B.P.cells] (q : B.P.cells) :
    B.val q = ∑ p ∈ Finset.univ.filter (fun p : A.P.cells ↦ f.toFun p = q), A.val p := by
  classical
  rw [f.sum_fiber_eq q, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : f.toFun p = q <;> simp [h]

@[ext]
theorem MeasPartitionHom.ext {V : Set ℝ} {A B : MeasPartition V}
    {f g : MeasPartitionHom A B} (h : ∀ p, f.toFun p = g.toFun p) : f = g := by
  cases f
  cases g
  congr
  funext p
  exact h p

/-- Identity `\mathcal{F}_V`-morphism. -/
def MeasPartitionHom.id {V : Set ℝ} (A : MeasPartition V) : MeasPartitionHom A A where
  toFun := _root_.id
  surjective := Function.surjective_id
  sum_fiber_eq q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

@[simp]
theorem MeasPartitionHom.id_toFun {V : Set ℝ} (A : MeasPartition V) (p : A.P.cells) :
    (MeasPartitionHom.id A).toFun p = p :=
  rfl

/-- Composition of `\mathcal{F}_V`-morphisms. -/
def MeasPartitionHom.comp {V : Set ℝ} {A B C : MeasPartition V}
    (g : MeasPartitionHom B C) (f : MeasPartitionHom A B) : MeasPartitionHom A C where
  toFun := g.toFun ∘ f.toFun
  surjective := g.surjective.comp f.surjective
  sum_fiber_eq r := by
    classical
    rw [g.sum_fiber_eq r]
    simp_rw [f.sum_fiber_eq, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (f.toFun p)]
    · by_cases h : g.toFun (f.toFun p) = r <;> simp [h]
    · intro x _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

@[simp]
theorem MeasPartitionHom.comp_toFun {V : Set ℝ} {A B C : MeasPartition V}
    (g : MeasPartitionHom B C) (f : MeasPartitionHom A B) (p : A.P.cells) :
    (g.comp f).toFun p = g.toFun (f.toFun p) :=
  rfl

/-- Predicate asserting that an `\mathcal{F}_V`-morphism `f : A → B` is induced by a geometric
clopen refinement `A.P.Refines B.P`. -/
def MeasPartitionHom.IsClopenRefinement {V : Set ℝ} {A B : MeasPartition V}
    (f : MeasPartitionHom A B) : Prop :=
  ∀ p : A.P.cells, (p.1 : Set CantorSpace) ⊆ ((f.toFun p).1 : Set CantorSpace)

/-- Restricting a full Borel probability measure `μ` with `V_μ ⊆ V` to a clopen partition `P`
produces an object of `\mathcal{F}_V`. -/
noncomputable def ProbabilityMeasure.toMeasPartition (μ : ProbabilityMeasure CantorSpace)
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace)) {V : Set ℝ}
    (hV : clopenValuesSet μ ⊆ V) (P : ClopenPartition) : MeasPartition V where
  P := P
  val p := ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ)
  mem_V p := hV ⟨p.1, rfl⟩
  pos p := by
    have hne0 : (μ : Measure CantorSpace) (p.1 : Set CantorSpace) ≠ 0 :=
      hfull.open_pos _ p.1.isClopen.isOpen (P.nonempty_cells p.1 p.2)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
  sum_eq_one := by
    have hdisj : (P.cells : Set (TopologicalSpace.Clopens CantorSpace)).PairwiseDisjoint
        (fun p ↦ (p : Set CantorSpace)) := P.pairwiseDisjoint
    have hunion : (μ : Measure CantorSpace) (⋃ p ∈ P.cells, (p : Set CantorSpace)) =
        ∑ p ∈ P.cells, (μ : Measure CantorSpace) (p : Set CantorSpace) :=
      measure_biUnion_finset hdisj (fun p _ ↦ p.isClopen.isClosed.measurableSet)
    rw [P.iUnion_eq_univ, measure_univ] at hunion
    have hunion_nn : (∑ p ∈ P.cells, μ (p : Set CantorSpace)) = 1 := by
      rw [← ENNReal.coe_inj]
      push_cast
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hunion.symm
    have hsum_attach : (∑ p : P.cells, ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ)) =
        ((∑ p ∈ P.cells, μ (p : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sum]
      exact Finset.sum_attach P.cells (fun p ↦ ((μ (p : Set CantorSpace) : ℝ≥0) : ℝ))
    rw [hsum_attach, hunion_nn, NNReal.coe_one]

end Papers.arxiv_2501_17098
