module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On Laplace transform on
   semitattices", arXiv:2512.06857, https://arxiv.org/abs/2512.06857v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SemicharacterLaplace
public import PaperLib.Topology.Algebra.LawsonSemilattice
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Topological Hit-and-Miss Laplace Transform and Inversion on Open-Compact Semilattices

This module formalizes Section 3 (including Sections 3.1 and 3.2) of A. R. Mirotin,
*On Laplace transform on semilattices* (`arXiv:2512.06857v1`), under standard Lean axioms,
together with formal counterexamples to three over-broad claims in the source preprint and an
infinite Cantor-space joint non-vacuity witness.

## Main declarations

- **Stone-spectrum and clopen-base open-compact semilattices**:
  - `stoneBooleanAlgebra_openCompactSemilattice`: Stone duality representation of Boolean algebras
    and bounded join-subsemilattices as open-compact semilattices on compact Hausdorff
    zero-dimensional Stone spaces.
  - `compactZeroDim_base_openCompactSemilattice`: generation of open-compact semilattices from
    open-and-compact bases on compact Hausdorff zero-dimensional spaces and embedding into the
    Vietoris hyperspace.
- **Hit-and-miss topology and Lawson semilattice structure**:
  - `hitMissSet_inter_eq`: finite intersection identity for basic hit-and-miss neighborhoods.
  - `hitMiss_isTopologicalBasis_and_t2`: topological basis and Hausdorff separation for the
    hit-and-miss topology on open-compact set semilattices.
  - `hitMiss_isLawsonSemilattice`: joint continuity of union, small semilattices, and point
    separation by continuous `[0, 1]`-valued min-semilattice homomorphisms.
- **Vietoris hyperspace comparison and local compactness**:
  - `hitMissTopology_le_vietoris`, `hitMissTopology_isInducing_vietoris_of_zeroDimensional`,
    `hitMissTopology_locallyCompact_of_zeroDimensional_isLocallyClosed`: comparison between the
    hit-and-miss topology and the Vietoris topology on compact subsets.
  - `remark_locallyC_locallyClosed_not_locallyCompact_counterexample`: counterexample showing that
    without zero-dimensionality of the underlying compact Hausdorff space, a locally closed
    open-compact semilattice in the Vietoris hyperspace need not be locally compact in the
    hit-and-miss topology.
- **Borel measurability of semicharacters and empty-support counterexample**:
  - `openCompactSemilattice_semicharacter_measurable_and_eq_supportIndicator`: Borel measurability
    and open-support indicator representation for all semicharacters on open-compact semilattices.
  - `prop_semichar_top_empty_support_counterexample`: counterexample showing that the indicator
    semicharacter supported on `∅` is a valid Borel measurable semicharacter not represented by
    any nonempty open support set.
- **Topological hit-and-miss Laplace inversion, uniqueness, and witnesses**:
  - `topological_laplace_inversion_theorem`: real and complex iterated difference-operator
    inversion formulas for finite Borel measures on open-compact semilattices.
  - `regular_borel_uniqueness_hitMissBasis`, `finite_regular_borel_uniqueness_laplace`:
    uniqueness of regular (and finite regular) Borel measures from basic hit-and-miss values and
    Laplace transforms.
  - `theorem_laplace_inverse_top_infinite_regular_counterexample`: counterexample showing that
    the inversion formula fails for infinite regular Borel measures due to non-integrability of
    support indicator semicharacters.
  - `theorem_laplace_inverse_top_empty_complement_witness`: witness showing that `F ∪ U₀` can
    equal `Set.univ` (leaving `(F ∪ U₀)ᶜ = ∅`), requiring evaluation at
    `supportIndicatorSemichar S ∅`.
  - `cantor_clopen_semilattice_joint_witness`: joint non-vacuity witness on the infinite Cantor
    space `(ℕ → Bool)` with a finite regular Borel measure and second-order difference inversion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2512_06857

/-! ### 1. Open-compact semilattice examples, hit-and-miss topology, and Lawson structure -/

section HitMissAndLawson

/-- Every Boolean algebra `B` has a compact Hausdorff zero-dimensional Stone spectrum
`StoneSpectrum B` whose clopen algebra is order-isomorphic to `B` via
`StoneSpectrum.clopensOrderIso B` (and consists of open-and-compact subsets), and every bounded
join-subsemilattice `L : Set B` maps via `StoneSpectrum.basicSet` to an
`IsOpenCompactSemilattice` order-isomorphic to `L` via `StoneSpectrum.subsemilatticeOrderIso L`. -/
theorem stoneBooleanAlgebra_openCompactSemilattice (B : Type*) [BooleanAlgebra B]
    (L : Set B) (hbot : (⊥ : B) ∈ L) (hsup : SupClosed L) :
    CompactSpace (StoneSpectrum B) ∧
      T2Space (StoneSpectrum B) ∧
      ZeroDimensionalSpace (StoneSpectrum B) ∧
      (∀ K : TopologicalSpace.Clopens (StoneSpectrum B),
        IsOpen (K : Set (StoneSpectrum B)) ∧ IsCompact (K : Set (StoneSpectrum B))) ∧
      (∃ e : B ≃o TopologicalSpace.Clopens (StoneSpectrum B),
        e = StoneSpectrum.clopensOrderIso B) ∧
      IsOpenCompactSemilattice (StoneSpectrum B) (StoneSpectrum.basicSet '' L) ∧
      (∃ e : L ≃o SetSemilattice (StoneSpectrum.basicSet '' L),
        e = StoneSpectrum.subsemilatticeOrderIso L) :=
  ⟨inferInstance, inferInstance, inferInstance,
    fun K ↦ ⟨K.isOpen, K.isClosed.isCompact⟩,
    ⟨StoneSpectrum.clopensOrderIso B, rfl⟩,
    StoneSpectrum.isOpenCompactSemilattice_image L hbot hsup,
    ⟨StoneSpectrum.subsemilatticeOrderIso L, rfl⟩⟩

/-- On a compact Hausdorff zero-dimensional space `M` with an open-and-compact topological basis
`B`, the join closure `supClosure (insert ∅ B₀)` of any subfamily `B₀ ⊆ B` is an
`IsOpenCompactSemilattice M` embedding into `TopologicalSpace.Compacts M` via
`TopologicalSpace.WithHitMiss.toCompacts`, and `supClosure (insert ∅ B)` equals the family of all
clopen subsets of `M`. -/
theorem compactZeroDim_base_openCompactSemilattice
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ZeroDimensionalSpace M]
    (B : Set (Set M)) (hB : TopologicalSpace.IsTopologicalBasis B)
    (hB_open : ∀ U ∈ B, IsOpen U) (hB_comp : ∀ U ∈ B, IsCompact U)
    (B₀ : Set (Set M)) (hB₀ : B₀ ⊆ B) :
    ∃ hS : IsOpenCompactSemilattice M (supClosure (insert (∅ : Set M) B₀)),
      Topology.IsEmbedding (@TopologicalSpace.WithHitMiss.toCompacts
        M _ (supClosure (insert (∅ : Set M) B₀)) hS) ∧
      supClosure (insert (∅ : Set M) B) = {U : Set M | IsClopen U} := by
  have hS : IsOpenCompactSemilattice M (supClosure (insert (∅ : Set M) B₀)) :=
    isOpenCompactSemilattice_supClosure B₀ (fun U hU ↦ hB_open U (hB₀ hU))
      (fun U hU ↦ hB_comp U (hB₀ hU))
  exact ⟨hS,
    ⟨@TopologicalSpace.isInducing_toCompacts_of_zeroDimensional
        M _ _ (supClosure (insert (∅ : Set M) B₀)) hS,
      @TopologicalSpace.WithHitMiss.toCompacts_injective
        M _ (supClosure (insert (∅ : Set M) B₀)) hS⟩,
    supClosure_insert_empty_eq_setOf_isClopen B hB
      fun U hU ↦ ⟨(hB_comp U hU).isClosed, hB_open U hU⟩⟩

/-- Intersection of two basic hit-and-miss sets combines miss sets by union and hit tuples by
`Fin.append`. -/
theorem hitMissSet_inter_eq {M : Type*} (S : Set (Set M)) (F₁ F₂ : Set M) {m n : ℕ}
    (U₁ : Fin m → Set M) (U₂ : Fin n → Set M) :
    TopologicalSpace.hitMissSet S F₁ U₁ ∩ TopologicalSpace.hitMissSet S F₂ U₂ =
      TopologicalSpace.hitMissSet S (F₁ ∪ F₂) (Fin.append U₁ U₂) :=
  TopologicalSpace.hitMissSet_inter S F₁ F₂ U₁ U₂

/-- For an open-compact semilattice `S` on a Hausdorff space `M`,
`TopologicalSpace.hitMissBasis M S` is a topological basis of a Hausdorff topology on
`TopologicalSpace.WithHitMiss (SetSemilattice S)`. -/
theorem hitMiss_isTopologicalBasis_and_t2 (M : Type*) [TopologicalSpace M] [T2Space M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S] :
    TopologicalSpace.IsTopologicalBasis (TopologicalSpace.hitMissBasis M S) ∧
      T2Space (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
  ⟨TopologicalSpace.isTopologicalBasis_hitMissBasis M S,
    TopologicalSpace.t2Space_withHitMiss⟩

/-- Endowed with the hit-and-miss topology, `TopologicalSpace.WithHitMiss (SetSemilattice S)` is a
Hausdorff topological semilattice with small semilattices whose points are separated by continuous
homomorphisms into `UnitIntervalMin`. -/
theorem hitMiss_isLawsonSemilattice (M : Type*) [TopologicalSpace M] [T2Space M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S] :
    T2Space (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      ContinuousSup (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      ContinuousMul (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      TopologicalSpace.HasSmallSemilattices
        (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      (∀ x y : TopologicalSpace.WithHitMiss (SetSemilattice S), x ≠ y →
        ∃ f : TopologicalSpace.WithHitMiss (SetSemilattice S) →ₜ* UnitIntervalMin,
          f x ≠ f y) :=
  ⟨TopologicalSpace.t2Space_withHitMiss,
    TopologicalSpace.continuousSup_withHitMiss,
    TopologicalSpace.continuousMul_withHitMiss,
    TopologicalSpace.hasSmallSemilattices_withHitMiss,
    fun _ _ hxy ↦ TopologicalSpace.exists_continuous_unitIntervalMin_hom_ne hxy⟩

end HitMissAndLawson

/-! ### 2. Vietoris comparison and local compactness counterexample -/

section VietorisAndCounterexample3

/-- The hit-and-miss topology on `TopologicalSpace.WithHitMiss (SetSemilattice S)` is coarser than
the subspace topology induced by `TopologicalSpace.WithHitMiss.toCompacts` from the Vietoris
topology on `TopologicalSpace.Compacts M`. -/
theorem hitMissTopology_le_vietoris (M : Type*) [TopologicalSpace M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S] :
    TopologicalSpace.induced (TopologicalSpace.WithHitMiss.toCompacts (M := M) (S := S))
        inferInstance ≤
      TopologicalSpace.instTopologicalSpaceWithHitMiss M S :=
  TopologicalSpace.induced_toCompacts_le_hitMissTopology

/-- When `M` is zero-dimensional, `TopologicalSpace.WithHitMiss.toCompacts` is a topological
inducing map into `TopologicalSpace.Compacts M`. -/
theorem hitMissTopology_isInducing_vietoris_of_zeroDimensional (M : Type*) [TopologicalSpace M]
    [ZeroDimensionalSpace M] (S : Set (Set M)) [IsOpenCompactSemilattice M S] :
    Topology.IsInducing (TopologicalSpace.WithHitMiss.toCompacts (M := M) (S := S)) :=
  TopologicalSpace.isInducing_toCompacts_of_zeroDimensional

/-- When `M` is locally compact and zero-dimensional, and the image of
`TopologicalSpace.WithHitMiss.toCompacts` is locally closed in `TopologicalSpace.Compacts M`, the
hit-and-miss space `TopologicalSpace.WithHitMiss (SetSemilattice S)` is locally compact. -/
theorem hitMissTopology_locallyCompact_of_zeroDimensional_isLocallyClosed
    (M : Type*) [TopologicalSpace M] [LocallyCompactSpace M] [ZeroDimensionalSpace M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S]
    {U F : Set (TopologicalSpace.Compacts M)} (hU : IsOpen U) (hF : IsClosed F)
    (hrange : Set.range (TopologicalSpace.WithHitMiss.toCompacts (M := M) (S := S)) = U ∩ F) :
    LocallyCompactSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
  TopologicalSpace.locallyCompactSpace_withHitMiss_of_isLocallyClosed hU hF hrange

private abbrev Erratum3Point : Type :=
  {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ // ∀ n : ℕ, p.2 = (n : OnePoint ℕ) → p.1.1 ≤ 1 / 2}

private lemma erratum3_compact_t2 : CompactSpace Erratum3Point ∧ T2Space Erratum3Point := by
  have hclosed : IsClosed
      {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ |
        ∀ n : ℕ, p.2 = (n : OnePoint ℕ) → p.1.1 ≤ 1 / 2} := by
    have heq :
        {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ |
          ∀ n : ℕ, p.2 = (n : OnePoint ℕ) → p.1.1 ≤ 1 / 2} =
          ⋂ n : ℕ, ({p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ | p.2 = (n : OnePoint ℕ)}ᶜ ∪
            {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ | p.1.1 ≤ 1 / 2}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      exact forall_congr' fun n ↦ imp_iff_not_or
    rw [heq]
    refine isClosed_iInter fun n ↦ IsClosed.union ?_ ?_
    · have hopen_sing : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
        (OnePoint.isOpen_iff_of_notMem (OnePoint.coe_ne_infty n).symm).mpr (isOpen_discrete _)
      have hpre :
          {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ | p.2 = (n : OnePoint ℕ)} =
            Prod.snd ⁻¹' {(n : OnePoint ℕ)} := rfl
      rw [hpre]
      exact (hopen_sing.preimage continuous_snd).isClosed_compl
    · have hpre :
          {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ | p.1.1 ≤ 1 / 2} =
            (fun p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ ↦ p.1.1) ⁻¹' Set.Iic (1 / 2 : ℝ) := rfl
      rw [hpre]
      exact isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
  exact ⟨isCompact_iff_compactSpace.mp hclosed.isCompact, inferInstance⟩

private def erratum3Slice (n : ℕ) : Set Erratum3Point :=
  {p : Erratum3Point | p.1.2 = (n : OnePoint ℕ)}

private lemma isClopen_erratum3Slice (n : ℕ) : IsClopen (erratum3Slice n) := by
  have hpre : erratum3Slice n = (fun p : Erratum3Point ↦ p.1.2) ⁻¹' {(n : OnePoint ℕ)} := rfl
  have hcont : Continuous (fun p : Erratum3Point ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hopen : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    (OnePoint.isOpen_iff_of_notMem (OnePoint.coe_ne_infty n).symm).mpr (isOpen_discrete _)
  rw [hpre]
  exact ⟨isClosed_singleton.preimage hcont, hopen.preimage hcont⟩

private lemma erratum3Slice_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (erratum3Slice m) (erratum3Slice n) := by
  rw [Set.disjoint_left]
  intro p hm hn
  exact hmn (OnePoint.coe_injective (hm.symm.trans hn))

private def erratum3SlicePoint (n : ℕ) : Erratum3Point :=
  ⟨(⟨0, le_rfl, zero_le_one⟩, (n : OnePoint ℕ)), fun _ _ ↦ by norm_num⟩

private lemma erratum3SlicePoint_mem (n : ℕ) : erratum3SlicePoint n ∈ erratum3Slice n := by
  simp [erratum3Slice, erratum3SlicePoint]

private def erratum3Semilattice : Set (Set Erratum3Point) :=
  {A : Set Erratum3Point | (∃ J : Finset ℕ, A = ⋃ n ∈ J, erratum3Slice n) ∨ A = Set.univ}

private lemma erratum3_isOpenCompact :
    IsOpenCompactSemilattice Erratum3Point erratum3Semilattice where
  empty_mem := Or.inl ⟨∅, by simp⟩
  union_mem := by
    rintro A B (⟨J₁, rfl⟩ | rfl) (⟨J₂, rfl⟩ | rfl)
    · refine Or.inl ⟨J₁ ∪ J₂, ?_⟩
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
      refine ⟨by rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩) <;> exact ⟨i, by tauto, hp⟩, ?_⟩
      rintro ⟨i, hi | hi, hp⟩
      · exact Or.inl ⟨i, hi, hp⟩
      · exact Or.inr ⟨i, hi, hp⟩
    · exact Or.inr (Set.union_univ _)
    · exact Or.inr (Set.univ_union _)
    · exact Or.inr (Set.univ_union _)
  isOpen_of_mem := by
    rintro A (⟨J, rfl⟩ | rfl)
    · exact isOpen_biUnion fun n _ ↦ (isClopen_erratum3Slice n).isOpen
    · exact isOpen_univ
  isCompact_of_mem := by
    have _ : CompactSpace Erratum3Point := erratum3_compact_t2.1
    rintro A (⟨J, rfl⟩ | rfl)
    · exact J.finite_toSet.isCompact_biUnion fun n _ ↦ (isClopen_erratum3Slice n).isClosed.isCompact
    · exact isCompact_univ

private lemma erratum3_locallyClosed_range :
    let _ : IsOpenCompactSemilattice Erratum3Point erratum3Semilattice := erratum3_isOpenCompact
    ∃ (U F : Set (TopologicalSpace.Compacts Erratum3Point)),
      IsOpen U ∧ IsClosed F ∧
        Set.range (TopologicalSpace.WithHitMiss.toCompacts
          (M := Erratum3Point) (S := erratum3Semilattice)) = U ∩ F := by
  intro _
  have _ : CompactSpace Erratum3Point := erratum3_compact_t2.1
  have _ : T2Space Erratum3Point := erratum3_compact_t2.2
  let V₁ : Set Erratum3Point := {p : Erratum3Point | (1 / 2 : ℝ) < p.1.1.1}
  let F_infty_low : Set Erratum3Point :=
    {p : Erratum3Point | p.1.2 = OnePoint.infty ∧ p.1.1.1 ≤ 1 / 2}
  have hcont_x : Continuous (fun p : Erratum3Point ↦ p.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hcont_y : Continuous (fun p : Erratum3Point ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hV₁_open : IsOpen V₁ := isOpen_Ioi.preimage hcont_x
  have hFinf_closed : IsClosed F_infty_low :=
    (OnePoint.isClosed_infty.preimage hcont_y).inter
      ((isClosed_Iic (a := (1 / 2 : ℝ))).preimage hcont_x)
  let U : Set (TopologicalSpace.Compacts Erratum3Point) :=
    {K | ((K : Set Erratum3Point) ∩ V₁).Nonempty} ∪
      {K | (K : Set Erratum3Point) ⊆ F_infty_lowᶜ}
  let F : Set (TopologicalSpace.Compacts Erratum3Point) :=
    closure (Set.range (TopologicalSpace.WithHitMiss.toCompacts
      (M := Erratum3Point) (S := erratum3Semilattice)))
  have hU_open : IsOpen U :=
    (TopologicalSpace.Compacts.isOpen_inter_nonempty_of_isOpen hV₁_open).union
      (TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hFinf_closed.isOpen_compl)
  refine ⟨U, F, hU_open, isClosed_closure, Set.Subset.antisymm ?_ ?_⟩
  · rintro K ⟨A, rfl⟩
    refine ⟨?_, subset_closure ⟨A, rfl⟩⟩
    rcases A.coe_mem with ⟨J, hA⟩ | hA
    · right
      intro p hp
      have hp' : p ∈ ⋃ n ∈ J, erratum3Slice n := hA ▸ hp
      obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hp'
      intro hFinf
      exact OnePoint.coe_ne_infty n (hn.symm.trans hFinf.1)
    · left
      let p_top : Erratum3Point :=
        ⟨(⟨1, zero_le_one, le_rfl⟩, OnePoint.infty),
          fun n h ↦ False.elim (OnePoint.coe_ne_infty n h.symm)⟩
      refine ⟨p_top, ?_, ?_⟩
      · rw [TopologicalSpace.WithHitMiss.coe_toCompacts, hA]
        trivial
      · change (1 / 2 : ℝ) < (1 : ℝ)
        norm_num
  · rintro K ⟨hKU, hKF⟩
    have hV₁_univ : ∀ A : TopologicalSpace.WithHitMiss (SetSemilattice erratum3Semilattice),
        ((A : Set Erratum3Point) ∩ V₁).Nonempty → (A : Set Erratum3Point) = Set.univ := by
      intro A ⟨p, hpA, hpV₁⟩
      rcases A.coe_mem with ⟨J, hA⟩ | hA
      · rw [hA] at hpA
        obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hpA
        exact False.elim (not_le_of_gt hpV₁ (p.2 n hn))
      · exact hA
    by_cases hKV₁ : ((K : Set Erratum3Point) ∩ V₁).Nonempty
    · have hK_eq : K = ⟨Set.univ, isCompact_univ⟩ := by
        by_contra hne
        have hsub_ne : (K : Set Erratum3Point) ≠ Set.univ := fun h ↦
          hne (TopologicalSpace.Compacts.ext h)
        obtain ⟨q, hqK⟩ := not_forall.mp fun hall ↦ hsub_ne (Set.eq_univ_of_forall hall)
        let W : Set (TopologicalSpace.Compacts Erratum3Point) :=
          {L | ((L : Set Erratum3Point) ∩ V₁).Nonempty} ∩
            {L | (L : Set Erratum3Point) ⊆ {q}ᶜ}
        have hW_open : IsOpen W :=
          (TopologicalSpace.Compacts.isOpen_inter_nonempty_of_isOpen hV₁_open).inter
            (TopologicalSpace.Compacts.isOpen_subsets_of_isOpen
              isClosed_singleton.isOpen_compl)
        have hKW : K ∈ W := ⟨hKV₁, fun x hx hxq ↦ hqK (hxq ▸ hx)⟩
        obtain ⟨L, ⟨hLV₁, hLq⟩, A, rfl⟩ := mem_closure_iff.mp hKF W hW_open hKW
        have hAuniv : (A : Set Erratum3Point) = Set.univ := hV₁_univ A hLV₁
        have hqA : q ∈ (A : Set Erratum3Point) := hAuniv ▸ Set.mem_univ q
        exact hLq hqA rfl
      exact ⟨TopologicalSpace.toHitMiss ⟨Set.univ, Or.inr rfl⟩,
        TopologicalSpace.Compacts.ext (congrArg SetLike.coe hK_eq.symm)⟩
    · have hK_compl : (K : Set Erratum3Point) ⊆ F_infty_lowᶜ := hKU.resolve_left hKV₁
      have hK_cov : (K : Set Erratum3Point) ⊆ ⋃ n : ℕ, erratum3Slice n := by
        intro p hpK
        have hp_le : p.1.1.1 ≤ 1 / 2 := not_lt.mp fun hgt ↦ hKV₁ ⟨p, hpK, hgt⟩
        have hp_ne_inf : p.1.2 ≠ OnePoint.infty := fun hinf ↦ hK_compl hpK ⟨hinf, hp_le⟩
        obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hp_ne_inf
        exact Set.mem_iUnion.mpr ⟨n, hn.symm⟩
      obtain ⟨J₀, hJ₀⟩ := K.isCompact.elim_finite_subcover erratum3Slice
        (fun n ↦ (isClopen_erratum3Slice n).isOpen) hK_cov
      classical
      let J : Finset ℕ := J₀.filter fun n ↦ ((K : Set Erratum3Point) ∩ erratum3Slice n).Nonempty
      have hsub₁ : (K : Set Erratum3Point) ⊆ ⋃ n ∈ J, erratum3Slice n := by
        intro p hpK
        obtain ⟨n, hnJ₀, hpn⟩ := Set.mem_iUnion₂.mp (hJ₀ hpK)
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnJ₀, ⟨p, hpK, hpn⟩⟩, hpn⟩
      have hsub₂ : (⋃ n ∈ J, erratum3Slice n) ⊆ (K : Set Erratum3Point) := by
        intro q hq
        obtain ⟨n, hnJ, hqn⟩ := Set.mem_iUnion₂.mp hq
        have hn_ne : ((K : Set Erratum3Point) ∩ erratum3Slice n).Nonempty :=
          (Finset.mem_filter.mp hnJ).2
        by_contra hqK
        let W : Set (TopologicalSpace.Compacts Erratum3Point) :=
          {L | ((L : Set Erratum3Point) ∩ erratum3Slice n).Nonempty} ∩
            {L | (L : Set Erratum3Point) ⊆ {q}ᶜ}
        have hW_open : IsOpen W :=
          (TopologicalSpace.Compacts.isOpen_inter_nonempty_of_isOpen
            (isClopen_erratum3Slice n).isOpen).inter
            (TopologicalSpace.Compacts.isOpen_subsets_of_isOpen
              isClosed_singleton.isOpen_compl)
        have hKW : K ∈ W := ⟨hn_ne, fun x hx hxq ↦ hqK (hxq ▸ hx)⟩
        obtain ⟨L, ⟨hLn, hLq⟩, A, rfl⟩ := mem_closure_iff.mp hKF W hW_open hKW
        have hA_ne_univ : (A : Set Erratum3Point) ≠ Set.univ := fun hAuniv ↦
          hLq (by rw [TopologicalSpace.WithHitMiss.coe_toCompacts, hAuniv]; trivial) rfl
        rcases A.coe_mem with ⟨I, hA⟩ | hAuniv
        · obtain ⟨p, hpA, hpn⟩ := hLn
          rw [TopologicalSpace.WithHitMiss.coe_toCompacts, hA] at hpA
          obtain ⟨m, hmI, hpm⟩ := Set.mem_iUnion₂.mp hpA
          have hmn : m = n := by
            by_contra hne
            exact Set.disjoint_left.mp (erratum3Slice_disjoint hne) hpm hpn
          have hqA : q ∈ (A : Set Erratum3Point) := by
            rw [hA]
            exact Set.mem_iUnion₂.mpr ⟨n, hmn ▸ hmI, hqn⟩
          exact hLq hqA rfl
        · exact hA_ne_univ hAuniv
      have hKeq : (K : Set Erratum3Point) = ⋃ n ∈ J, erratum3Slice n :=
        Set.Subset.antisymm hsub₁ hsub₂
      exact ⟨TopologicalSpace.toHitMiss ⟨⋃ n ∈ J, erratum3Slice n, Or.inl ⟨J, rfl⟩⟩,
        TopologicalSpace.Compacts.ext hKeq.symm⟩

private lemma erratum3_exists_slice_inter_of_isClopen {W : Set Erratum3Point}
    (hW : IsClopen W) (hne : W.Nonempty) : ∃ n : ℕ, (erratum3Slice n ∩ W).Nonempty := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hxW⟩ := hne
  have hx_inf : x.1.2 = OnePoint.infty := by
    cases hx : x.1.2 using OnePoint.rec with
    | infty => rfl
    | coe n =>
        exfalso
        have hmem : x ∈ erratum3Slice n ∩ W := ⟨hx, hxW⟩
        rw [hno n] at hmem
        exact hmem
  let γ : Set.Icc (0 : ℝ) 1 → Erratum3Point :=
    fun t ↦ ⟨(t, OnePoint.infty), fun n h ↦ False.elim (OnePoint.coe_ne_infty n h.symm)⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hpre_clopen : IsClopen (γ ⁻¹' W) := hW.preimage hγ_cont
  have hx_pre : x.1.1 ∈ γ ⁻¹' W := by
    have hγx : γ x.1.1 = x := Subtype.ext (Prod.ext rfl hx_inf.symm)
    simpa [Set.mem_preimage, hγx] using hxW
  have _ : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hpre_univ : γ ⁻¹' W = Set.univ := hpre_clopen.eq_univ ⟨x.1.1, hx_pre⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hp₀W : γ t₀ ∈ W := by
    change t₀ ∈ γ ⁻¹' W
    rw [hpre_univ]
    trivial
  obtain ⟨O, hO_open, hWO⟩ := isOpen_induced_iff.mp hW.isOpen
  have hp₀O : (t₀, OnePoint.infty) ∈ O := by
    rw [← hWO] at hp₀W
    exact hp₀W
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, ht₀O₁, hinfO₂, hprodO⟩ :=
    isOpen_prod_iff.mp hO_open t₀ OnePoint.infty hp₀O
  have hcomp_compl : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' O₂)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinfO₂).mp hO₂_open).2
  have hfin_compl : (((↑) : ℕ → OnePoint ℕ) ⁻¹' O₂)ᶜ.Finite :=
    hcomp_compl.finite_of_discrete
  have hne_pre : (((↑) : ℕ → OnePoint ℕ) ⁻¹' O₂).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty] at hfin_compl
    exact Set.infinite_univ hfin_compl
  obtain ⟨n, hnO₂⟩ := hne_pre
  have hqnW : erratum3SlicePoint n ∈ W := by
    rw [← hWO]
    exact hprodO ⟨ht₀O₁, hnO₂⟩
  have hmem : erratum3SlicePoint n ∈ erratum3Slice n ∩ W := ⟨erratum3SlicePoint_mem n, hqnW⟩
  rw [hno n] at hmem
  exact hmem

private lemma erratum3_not_locallyCompact :
    let _ : IsOpenCompactSemilattice Erratum3Point erratum3Semilattice := erratum3_isOpenCompact
    ¬ LocallyCompactSpace (TopologicalSpace.WithHitMiss (SetSemilattice erratum3Semilattice)) := by
  intro _ hLC
  classical
  let A_univ : TopologicalSpace.WithHitMiss (SetSemilattice erratum3Semilattice) :=
    TopologicalSpace.toHitMiss ⟨Set.univ, Or.inr rfl⟩
  obtain ⟨𝒦, h𝒦_comp, h𝒦_nhds⟩ := exists_compact_mem_nhds A_univ
  obtain ⟨B, hB, hA_univ_B, hB𝒦⟩ :=
    (TopologicalSpace.isTopologicalBasis_hitMissBasis
      Erratum3Point erratum3Semilattice).mem_nhds_iff.mp h𝒦_nhds
  obtain ⟨E, k, G, _, hG_clopen, rfl⟩ := hB
  rw [TopologicalSpace.mem_hitMissSet_iff] at hA_univ_B
  have hE_empty : E = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    Set.disjoint_left.mp hA_univ_B.1 (by simp [A_univ]) hx
  subst hE_empty
  have hG_ne : ∀ i : Fin k, (G i).Nonempty := fun i ↦ by
    simpa [A_univ] using hA_univ_B.2 i
  choose n hn using fun i ↦ erratum3_exists_slice_inter_of_isClopen (hG_clopen i) (hG_ne i)
  let I₀ : Finset ℕ := Finset.univ.image n
  let p : ℕ := I₀.sup id + 1
  let 𝒰 : Option (Finset ℕ) →
      Set (TopologicalSpace.WithHitMiss (SetSemilattice erratum3Semilattice)) :=
    fun o ↦ match o with
      | none => TopologicalSpace.hitMissSet erratum3Semilattice ∅ ![erratum3Slice p]
      | some I =>
          TopologicalSpace.hitMissSet erratum3Semilattice (⋃ m ∈ I, erratum3Slice m)ᶜ Fin.elim0
  have h𝒰_open : ∀ o, IsOpen (𝒰 o) := by
    rintro (_ | I)
    · exact TopologicalSpace.isOpen_hitMissSet isClosed_empty
        (fun i ↦ by fin_cases i; exact isClopen_erratum3Slice p)
    · exact TopologicalSpace.isOpen_hitMissSet
        (isOpen_biUnion fun m _ ↦ (isClopen_erratum3Slice m).isOpen).isClosed_compl
        (fun i ↦ Fin.elim0 i)
  have h𝒦_cov : 𝒦 ⊆ ⋃ o, 𝒰 o := by
    intro A _
    rcases A.coe_mem with ⟨I, hA⟩ | hA
    · refine Set.mem_iUnion.mpr ⟨some I, ?_⟩
      rw [TopologicalSpace.mem_hitMissSet_iff]
      refine ⟨?_, fun i ↦ Fin.elim0 i⟩
      rw [hA]
      exact disjoint_compl_right
    · refine Set.mem_iUnion.mpr ⟨none, ?_⟩
      rw [TopologicalSpace.mem_hitMissSet_iff]
      refine ⟨disjoint_bot_right, fun i ↦ ?_⟩
      fin_cases i
      refine ⟨erratum3SlicePoint p, ?_, erratum3SlicePoint_mem p⟩
      rw [hA]
      trivial
  obtain ⟨t, ht⟩ := h𝒦_comp.elim_finite_subcover 𝒰 h𝒰_open h𝒦_cov
  let T : Finset (Finset ℕ) := t.biUnion Option.toFinset
  let m : ℕ := max p (T.sup fun I ↦ I.sup id) + 1
  have hpm : p < m := by omega
  have hm_notMem : ∀ I ∈ T, m ∉ I := by
    intro I hIT hmI
    have h1 : m ≤ I.sup id := Finset.le_sup (f := id) hmI
    have h2 : I.sup id ≤ T.sup (fun I ↦ I.sup id) := Finset.le_sup (f := fun I ↦ I.sup id) hIT
    omega
  let J_m : Finset ℕ := insert m I₀
  let A_m : TopologicalSpace.WithHitMiss (SetSemilattice erratum3Semilattice) :=
    TopologicalSpace.toHitMiss ⟨⋃ r ∈ J_m, erratum3Slice r, Or.inl ⟨J_m, rfl⟩⟩
  have hAm_mem : A_m ∈ TopologicalSpace.hitMissSet erratum3Semilattice ∅ G := by
    rw [TopologicalSpace.mem_hitMissSet_iff]
    refine ⟨disjoint_bot_right, fun i ↦ ?_⟩
    obtain ⟨y, hy_slice, hy_G⟩ := hn i
    refine ⟨y, ?_, hy_G⟩
    exact Set.mem_iUnion₂.mpr ⟨n i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem n
      (Finset.mem_univ i)), hy_slice⟩
  have hAm_𝒦 : A_m ∈ 𝒦 := hB𝒦 hAm_mem
  obtain ⟨o, hot, hAmo⟩ := Set.mem_iUnion₂.mp (ht hAm_𝒦)
  cases o with
  | none =>
      rw [TopologicalSpace.mem_hitMissSet_iff] at hAmo
      obtain ⟨z, hzAm, hzp⟩ := hAmo.2 0
      obtain ⟨r, hrJm, hzr⟩ := Set.mem_iUnion₂.mp hzAm
      have hrp : r = p := by
        by_contra hne
        exact Set.disjoint_left.mp (erratum3Slice_disjoint hne) hzr hzp
      subst hrp
      rcases Finset.mem_insert.mp hrJm with hpm_eq | hpI₀
      · omega
      · have hle : p ≤ I₀.sup id := Finset.le_sup (f := id) hpI₀
        omega
  | some I =>
      have hIT : I ∈ T := Finset.mem_biUnion.mpr ⟨some I, hot, by simp⟩
      rw [TopologicalSpace.mem_hitMissSet_iff] at hAmo
      have hsub : (A_m : Set Erratum3Point) ⊆ ⋃ r ∈ I, erratum3Slice r :=
        Set.disjoint_compl_right_iff_subset.mp hAmo.1
      have hqm : erratum3SlicePoint m ∈ (A_m : Set Erratum3Point) :=
        Set.mem_iUnion₂.mpr ⟨m, Finset.mem_insert_self m I₀, erratum3SlicePoint_mem m⟩
      obtain ⟨r, hrI, hqr⟩ := Set.mem_iUnion₂.mp (hsub hqm)
      have hmr : m = r := by
        by_contra hne
        exact Set.disjoint_left.mp (erratum3Slice_disjoint hne) (erratum3SlicePoint_mem m) hqr
      exact hm_notMem I hIT (hmr ▸ hrI)

/-- Counterexample showing that a locally closed open-compact semilattice in the Vietoris
hyperspace `TopologicalSpace.Compacts M` need not be locally compact in the hit-and-miss topology
when `M` is compact Hausdorff but not zero-dimensional. -/
theorem remark_locallyC_locallyClosed_not_locallyCompact_counterexample :
    let M : Type :=
      {p : Set.Icc (0 : ℝ) 1 × OnePoint ℕ // ∀ n : ℕ, p.2 = (n : OnePoint ℕ) → p.1.1 ≤ 1 / 2}
    let S : Set (Set M) :=
      {A : Set M |
        (∃ J : Finset ℕ, A = ⋃ n ∈ J, {p : M | p.1.2 = (n : OnePoint ℕ)}) ∨ A = Set.univ}
    CompactSpace M ∧
      T2Space M ∧
      LocallyCompactSpace M ∧
      (∃ hS : IsOpenCompactSemilattice M S,
        ∃ (U F : Set (TopologicalSpace.Compacts M)),
          IsOpen U ∧ IsClosed F ∧
            Set.range (@TopologicalSpace.WithHitMiss.toCompacts M _ S hS) = U ∩ F) ∧
      ¬ LocallyCompactSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := by
  intro M S
  have _ : CompactSpace M := erratum3_compact_t2.1
  have _ : T2Space M := erratum3_compact_t2.2
  refine ⟨erratum3_compact_t2.1, erratum3_compact_t2.2, inferInstance,
    ⟨erratum3_isOpenCompact, erratum3_locallyClosed_range⟩,
    erratum3_not_locallyCompact⟩

end VietorisAndCounterexample3

/-! ### 3. Borel measurability of semicharacters and empty-support counterexample -/

section SemicharactersAndCounterexample1

/-- Every semicharacter `ψ` on `TopologicalSpace.WithHitMiss (SetSemilattice S)` (for an
open-compact semilattice `S` on a topological space `M`) is Borel measurable and coincides with
`TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (supportSet ψ)` for the open set
`supportSet ψ`; conversely, `TopologicalSpace.WithHitMiss.supportIndicatorSemichar S U` is Borel
measurable for every open set `U ⊆ M`. -/
theorem openCompactSemilattice_semicharacter_measurable_and_eq_supportIndicator
    {M : Type*} [TopologicalSpace M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S]
    [MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    [OpensMeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))] :
    (∀ ψ : Semicharacter (TopologicalSpace.WithHitMiss (SetSemilattice S)),
      Measurable (ψ : TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ) ∧
        IsOpen (TopologicalSpace.WithHitMiss.supportSet ψ) ∧
        ψ = TopologicalSpace.WithHitMiss.supportIndicatorSemichar S
          (TopologicalSpace.WithHitMiss.supportSet ψ)) ∧
    (∀ U : Set M, IsOpen U →
      Measurable (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S U :
        TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ)) :=
  ⟨fun ψ ↦ ⟨TopologicalSpace.WithHitMiss.measurable_semicharacter ψ,
      TopologicalSpace.WithHitMiss.isOpen_supportSet ψ,
      TopologicalSpace.WithHitMiss.eq_supportIndicatorSemichar ψ⟩,
    fun _ hU ↦ TopologicalSpace.WithHitMiss.measurable_supportIndicatorSemichar hU⟩

/-- Counterexample showing that the support indicator semicharacter supported on `∅` is a valid
Borel measurable semicharacter that does not coincide with
`TopologicalSpace.WithHitMiss.supportIndicatorSemichar S U` for any nonempty subset `U`. -/
theorem prop_semichar_top_empty_support_counterexample :
    let S : Set (Set Bool) := Set.univ
    let _ : IsOpenCompactSemilattice Bool S :=
      { empty_mem := trivial
        union_mem := fun _ _ _ _ ↦ trivial
        isOpen_of_mem := fun _ _ ↦ isOpen_discrete _
        isCompact_of_mem := fun A _ ↦ Set.toFinite A |>.isCompact }
    let _ : MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := borel _
    let _ : BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := ⟨rfl⟩
    let ψ₀ : Semicharacter (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (∅ : Set Bool)
    CompactSpace Bool ∧
      T2Space Bool ∧
      IsOpenCompactSemilattice Bool S ∧
      Measurable (ψ₀ : TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ) ∧
      ∀ U : Set Bool, U.Nonempty →
        ψ₀ ≠ TopologicalSpace.WithHitMiss.supportIndicatorSemichar S U := by
  intro S hS _ _ ψ₀
  refine ⟨inferInstance, inferInstance, hS,
    TopologicalSpace.WithHitMiss.measurable_supportIndicatorSemichar isOpen_empty,
    fun U hU heq ↦ ?_⟩
  classical
  let A : TopologicalSpace.WithHitMiss (SetSemilattice S) :=
    TopologicalSpace.toHitMiss ⟨U, trivial⟩
  have h0 : ψ₀ A = 0 := by
    simp [ψ₀, A, hU.not_subset_empty]
  have h1 : TopologicalSpace.WithHitMiss.supportIndicatorSemichar S U A = 1 := by
    simp [A]
  have hval := congrArg (fun ψ : Semicharacter (TopologicalSpace.WithHitMiss (SetSemilattice S)) ↦
    ψ A) heq
  rw [h0, h1] at hval
  exact zero_ne_one hval

end SemicharactersAndCounterexample1

/-! ### 4. Topological Laplace inversion, uniqueness, infinite counterexample, and Cantor witness -/

section InversionUniquenessAndCounterexample2

/-- **Topological Hit-and-Miss Laplace Inversion Theorem** (real and complex forms): for any finite
Borel measure `μ` on `TopologicalSpace.WithHitMiss (SetSemilattice S)`, any closed subset
`F ⊆ M`, and any finite tuple `U : Fin n → Set M` of clopen subsets of `M`, the measure of
`TopologicalSpace.hitMissSet S F U` is given by the `n`-fold iterated difference operator applied
to `K ↦ measureLaplaceTransform μ (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)`. -/
theorem topological_laplace_inversion_theorem
    {M : Type*} [TopologicalSpace M]
    (S : Set (Set M)) [IsOpenCompactSemilattice M S]
    [MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    [BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    (μ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S))) [IsFiniteMeasure μ]
    {F : Set M} (hF : IsClosed F) {n : ℕ} {U : Fin n → Set M} (hU : ∀ i, IsClopen (U i)) :
    μ.real (TopologicalSpace.hitMissSet S F U) =
      (-1 : ℝ) ^ n *
        Set.iterDiffOp U
          (fun K ↦ (measureLaplaceTransform μ
            (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)).re) F ∧
      ((μ.real (TopologicalSpace.hitMissSet S F U) : ℝ) : ℂ) =
        (-1 : ℂ) ^ n *
          Set.iterDiffOp U
            (fun K ↦ measureLaplaceTransform μ
              (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)) F :=
  ⟨topological_laplace_inversion_real μ hF hU, topological_laplace_inversion μ hF hU⟩

/-- Two regular Borel measures on `TopologicalSpace.WithHitMiss (SetSemilattice S)` that agree on
all basic hit-and-miss sets `TopologicalSpace.hitMissSet S F U` (`F` closed, `U i` clopen) are
equal. -/
theorem regular_borel_uniqueness_hitMissBasis
    {M : Type*} [TopologicalSpace M] (S : Set (Set M))
    [MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    [BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    (μ₁ μ₂ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)))
    [Measure.Regular μ₁] [Measure.Regular μ₂]
    (heq : ∀ (F : Set M) (n : ℕ) (U : Fin n → Set M), IsClosed F → (∀ i, IsClopen (U i)) →
      μ₁ (TopologicalSpace.hitMissSet S F U) = μ₂ (TopologicalSpace.hitMissSet S F U)) :
    μ₁ = μ₂ :=
  measure_eq_of_hitMissSet_eq μ₁ μ₂ heq

/-- Two finite regular Borel measures on `TopologicalSpace.WithHitMiss (SetSemilattice S)` whose
Laplace transforms agree on all `TopologicalSpace.WithHitMiss.supportIndicatorSemichar S V` (`V`
open) are equal. -/
theorem finite_regular_borel_uniqueness_laplace
    {M : Type*} [TopologicalSpace M] (S : Set (Set M))
    [IsOpenCompactSemilattice M S]
    [MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    [BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S))]
    (μ₁ μ₂ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [Measure.Regular μ₁] [Measure.Regular μ₂]
    (hL : ∀ V : Set M, IsOpen V →
      measureLaplaceTransform μ₁ (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S V) =
        measureLaplaceTransform μ₂ (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S V)) :
    μ₁ = μ₂ :=
  measure_eq_of_laplaceTransform_eq μ₁ μ₂ hL

private def erratum2Semilattice : Set (Set (OnePoint ℕ)) :=
  {A : Set (OnePoint ℕ) | A.Finite ∧ OnePoint.infty ∉ A}

private lemma erratum2_isOpenCompact :
    IsOpenCompactSemilattice (OnePoint ℕ) erratum2Semilattice where
  empty_mem := ⟨Set.finite_empty, Set.notMem_empty OnePoint.infty⟩
  union_mem := fun _ _ hA hB ↦ ⟨hA.1.union hB.1, fun h ↦ h.elim hA.2 hB.2⟩
  isOpen_of_mem := fun _ hA ↦ (OnePoint.isOpen_iff_of_notMem hA.2).mpr (isOpen_discrete _)
  isCompact_of_mem := fun _ hA ↦ hA.1.isCompact

private lemma erratum2_discreteTopology :
    let _ : IsOpenCompactSemilattice (OnePoint ℕ) erratum2Semilattice := erratum2_isOpenCompact
    DiscreteTopology (TopologicalSpace.WithHitMiss (SetSemilattice erratum2Semilattice)) := by
  intro _
  rw [discreteTopology_iff_isOpen_singleton]
  intro A
  have hAfin : (A : Set (OnePoint ℕ)).Finite := A.coe_mem.1
  let e := hAfin.toFinset.equivFin
  let G : Fin hAfin.toFinset.card → Set (OnePoint ℕ) := fun i ↦ {(e.symm i).1}
  have hG_clopen : ∀ i, IsClopen (G i) := fun i ↦ by
    have hmem : (e.symm i).1 ∈ (A : Set (OnePoint ℕ)) := hAfin.mem_toFinset.mp (e.symm i).2
    have hne : OnePoint.infty ≠ (e.symm i).1 := fun hinf ↦ A.coe_mem.2 (hinf ▸ hmem)
    exact @IsOpenCompactSemilattice.isClopen_of_mem (OnePoint ℕ) _ _ erratum2Semilattice
      erratum2_isOpenCompact _ ⟨Set.finite_singleton _, hne⟩
  have hAopen : IsOpen (A : Set (OnePoint ℕ)) :=
    IsOpenCompactSemilattice.isOpen_of_mem A.coe_mem
  have hsing : ({A} : Set (TopologicalSpace.WithHitMiss (SetSemilattice erratum2Semilattice))) =
      TopologicalSpace.hitMissSet erratum2Semilattice (A : Set (OnePoint ℕ))ᶜ G := by
    ext B
    rw [Set.mem_singleton_iff, TopologicalSpace.mem_hitMissSet_iff,
      Set.disjoint_compl_right_iff_subset]
    refine ⟨?_, fun ⟨hBA, hhit⟩ ↦
        TopologicalSpace.WithHitMiss.ext_setSemilattice (Set.Subset.antisymm hBA fun x hxA ↦ ?_)⟩
    · rintro rfl
      refine ⟨Set.Subset.rfl, fun i ↦ ⟨(e.symm i).1, ?_, rfl⟩⟩
      exact hAfin.mem_toFinset.mp (e.symm i).2
    · obtain ⟨y, hyB, hyG⟩ := hhit (e ⟨x, hAfin.mem_toFinset.mpr hxA⟩)
      have hyx : y = x := by
        simpa [G] using hyG
      exact hyx ▸ hyB
  rw [hsing]
  exact TopologicalSpace.isOpen_hitMissSet hAopen.isClosed_compl hG_clopen

/-- Counterexample showing that the topological Laplace inversion formula fails for infinite regular
Borel measures: on `OnePoint ℕ` with the finite-support open-compact semilattice, the countable
Dirac sum `μ` is a regular Borel measure with `μ.real (hitMissSet S F ![U₀]) = 1`, while
`supportIndicatorSemichar S Fᶜ` is not `μ`-integrable and the Bochner-integral difference formula
evaluates to `0`. -/
theorem theorem_laplace_inverse_top_infinite_regular_counterexample :
    let S : Set (Set (OnePoint ℕ)) :=
      {A : Set (OnePoint ℕ) | A.Finite ∧ OnePoint.infty ∉ A}
    let _ : IsOpenCompactSemilattice (OnePoint ℕ) S :=
      { empty_mem := ⟨Set.finite_empty, Set.notMem_empty OnePoint.infty⟩
        union_mem := fun _ _ hA hB ↦ ⟨hA.1.union hB.1, fun h ↦ h.elim hA.2 hB.2⟩
        isOpen_of_mem := fun _ hA ↦ (OnePoint.isOpen_iff_of_notMem hA.2).mpr (isOpen_discrete _)
        isCompact_of_mem := fun _ hA ↦ hA.1.isCompact }
    let _ : MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := borel _
    let _ : BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := ⟨rfl⟩
    let a : ℕ → TopologicalSpace.WithHitMiss (SetSemilattice S) := fun k ↦
      TopologicalSpace.toHitMiss
        ⟨{((0 : ℕ) : OnePoint ℕ), ((k + 1 : ℕ) : OnePoint ℕ)}, ⟨Set.toFinite _, by simp⟩⟩
    let μ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      Measure.sum fun k : ℕ ↦ Measure.dirac (a k)
    let F : Set (OnePoint ℕ) := {((2 : ℕ) : OnePoint ℕ)}
    let U₀ : Set (OnePoint ℕ) := {((1 : ℕ) : OnePoint ℕ)}
    CompactSpace (OnePoint ℕ) ∧
      T2Space (OnePoint ℕ) ∧
      IsOpenCompactSemilattice (OnePoint ℕ) S ∧
      IsClosed F ∧
      IsClopen U₀ ∧
      U₀.Nonempty ∧
      Fᶜ.Nonempty ∧
      (F ∪ U₀)ᶜ.Nonempty ∧
      Measure.Regular μ ∧
      μ.real (TopologicalSpace.hitMissSet S F ![U₀]) = 1 ∧
      ¬ Integrable (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Fᶜ :
        TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ) μ ∧
      (-1 : ℝ) ^ 1 *
        Set.iterDiffOp ![U₀]
          (fun K ↦ (measureLaplaceTransform μ
            (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)).re) F = 0 := by
  intro S hS _ _ a μ F U₀
  classical
  have _ : IsOpenCompactSemilattice (OnePoint ℕ) S := hS
  have _ : DiscreteTopology (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
    erratum2_discreteTopology
  have _ : MeasurableSingletonClass (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
    ⟨fun x ↦ (isOpen_discrete {x}).measurableSet⟩
  have hU₀_clopen : IsClopen U₀ :=
    @IsOpenCompactSemilattice.isClopen_of_mem (OnePoint ℕ) _ _ S hS U₀
      ⟨Set.finite_singleton _, by simp [U₀]⟩
  have hFc_ne : Fᶜ.Nonempty := ⟨OnePoint.infty, by simp [F]⟩
  have hFUc_ne : (F ∪ U₀)ᶜ.Nonempty := ⟨OnePoint.infty, by simp [F, U₀]⟩
  have ha_inj : Function.Injective a := by
    intro k₁ k₂ h
    have hset : ({((0 : ℕ) : OnePoint ℕ), ((k₁ + 1 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) =
        {((0 : ℕ) : OnePoint ℕ), ((k₂ + 1 : ℕ) : OnePoint ℕ)} :=
      congrArg (fun z : TopologicalSpace.WithHitMiss (SetSemilattice S) ↦ (z : Set (OnePoint ℕ))) h
    have hmem : ((k₁ + 1 : ℕ) : OnePoint ℕ) ∈
        ({((0 : ℕ) : OnePoint ℕ), ((k₂ + 1 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      rw [← hset]
      simp
    rcases hmem with h0 | h12
    · exact False.elim (Nat.succ_ne_zero k₁ (OnePoint.coe_injective h0))
    · exact Nat.succ_inj.mp (OnePoint.coe_injective h12)
  have hloc : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl, ?_⟩⟩
    rw [Measure.sum_apply _ (measurableSet_singleton x)]
    by_cases hx : ∃ k₀ : ℕ, a k₀ = x
    · obtain ⟨k₀, rfl⟩ := hx
      have hsingle :
          (∑' k : ℕ, Measure.dirac (a k) {a k₀}) = Measure.dirac (a k₀) {a k₀} := by
        refine tsum_eq_single k₀ fun k hk ↦ ?_
        rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem]
        simp [ha_inj.ne hk]
      rw [hsingle]
      simp
    · push Not at hx
      have hzero : (∑' k : ℕ, Measure.dirac (a k) {x}) = 0 :=
        tsum_eq_zero_iff.mpr fun k ↦ by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem]
          exact hx k
      rw [hzero]
      exact ENNReal.zero_lt_top
  have _ : ∀ x : TopologicalSpace.WithHitMiss (SetSemilattice S),
      Measure.InnerRegular (Measure.dirac x) := fun x ↦ ⟨fun s hs r hr ↦ by
    by_cases hx : x ∈ s
    · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
        hx] using hr
    · simp [Measure.dirac_apply' _ hs, hx] at hr⟩
  have _ : Measure.OuterRegular μ :=
    ⟨fun A _ _ hr ↦ ⟨A, Set.Subset.rfl, isOpen_discrete A, hr⟩⟩
  have hreg : Measure.Regular μ :=
    { outerRegular := Measure.OuterRegular.outerRegular
      innerRegular := fun U hU ↦ Measure.InnerRegular.innerRegular hU.measurableSet }
  have hhit_iff : ∀ k : ℕ, a k ∈ TopologicalSpace.hitMissSet S F ![U₀] ↔ k = 0 := by
    intro k
    rw [TopologicalSpace.mem_hitMissSet_iff]
    refine ⟨fun ⟨_, hhit⟩ ↦ ?_, ?_⟩
    · obtain ⟨y, hy_ak, hy_U₀⟩ := hhit 0
      have hy1 : y = ((1 : ℕ) : OnePoint ℕ) := by
        simpa [U₀] using hy_U₀
      subst hy1
      have hmem : ((1 : ℕ) : OnePoint ℕ) ∈
          ({((0 : ℕ) : OnePoint ℕ), ((k + 1 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) := hy_ak
      rcases hmem with h0 | h1
      · exact False.elim (Nat.one_ne_zero (OnePoint.coe_injective h0))
      · exact Nat.succ_inj.mp (OnePoint.coe_injective h1).symm
    · rintro rfl
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [Set.disjoint_left]
        intro y hy_a0 hy_F
        have hy2 : y = ((2 : ℕ) : OnePoint ℕ) := by
          simpa [F] using hy_F
        subst hy2
        rcases hy_a0 with h0 | h1
        · exact absurd (OnePoint.coe_injective h0) (by decide)
        · exact absurd (OnePoint.coe_injective h1) (by decide)
      · fin_cases i
        exact ⟨((1 : ℕ) : OnePoint ℕ), by simp [a], by simp [U₀]⟩
  have hhit_meas : μ (TopologicalSpace.hitMissSet S F ![U₀]) = 1 := by
    have hm : MeasurableSet (TopologicalSpace.hitMissSet S F ![U₀]) :=
      (isOpen_discrete _).measurableSet
    rw [Measure.sum_apply _ hm]
    have hsingle :
        (∑' k : ℕ, Measure.dirac (a k) (TopologicalSpace.hitMissSet S F ![U₀])) =
          Measure.dirac (a 0) (TopologicalSpace.hitMissSet S F ![U₀]) := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem ((hhit_iff k).not.mpr hk)]
    rw [hsingle, Measure.dirac_apply' _ hm, Set.indicator_of_mem ((hhit_iff 0).mpr rfl)]
    simp
  have hhit_real : μ.real (TopologicalSpace.hitMissSet S F ![U₀]) = 1 := by
    simp [Measure.real, hhit_meas]
  have htop_of_tail :
      ∀ (E : Set (TopologicalSpace.WithHitMiss (SetSemilattice S))),
        (∀ n : ℕ, a (n + 2) ∈ E) → μ E = ⊤ := by
    intro E hE
    have hEm : MeasurableSet E := (isOpen_discrete _).measurableSet
    by_contra hne_top
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne_top
    have hle : (N : ℝ≥0∞) ≤ μ E := by
      rw [Measure.sum_apply _ hEm]
      have hinj : Function.Injective (fun n : ℕ ↦ n + 2) := fun _ _ h ↦ Nat.add_right_cancel h
      calc
        (N : ℝ≥0∞) = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
        _ = ∑ n ∈ Finset.range N, Measure.dirac (a (n + 2)) E := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Measure.dirac_apply' _ hEm, Set.indicator_of_mem (hE n)]
            simp
        _ = ∑ k ∈ (Finset.range N).image (fun n ↦ n + 2), Measure.dirac (a k) E :=
            (Finset.sum_image (f := fun k ↦ Measure.dirac (a k) E) fun x _ y _ h ↦ hinj h).symm
        _ ≤ ∑' k : ℕ, Measure.dirac (a k) E := sum_le_tsum _
    exact not_lt_of_ge hle hN
  have hnot_int_F :
      ¬ Integrable (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Fᶜ :
        TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ) μ := by
    let E₁ : Set (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      {A | (A : Set (OnePoint ℕ)) ⊆ Fᶜ}
    rw [TopologicalSpace.WithHitMiss.coe_supportIndicatorSemichar_eq_indicator,
      integrable_indicator_one_iff μ (isOpen_discrete _).measurableSet]
    have hE₁_top : μ E₁ = ⊤ := htop_of_tail E₁ fun n x hx hxF ↦ by
      have hx2 : x = ((2 : ℕ) : OnePoint ℕ) := by
        simpa [F] using hxF
      subst hx2
      rcases hx with h0 | h1
      · exact absurd (OnePoint.coe_injective h0) (by decide)
      · have h23 : (2 : ℕ) = n + 3 := OnePoint.coe_injective h1
        omega
    rw [hE₁_top]
    exact lt_irrefl ⊤
  have hnot_int_FU :
      ¬ Integrable (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (F ∪ U₀)ᶜ :
        TopologicalSpace.WithHitMiss (SetSemilattice S) → ℂ) μ := by
    let E₂ : Set (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      {A | (A : Set (OnePoint ℕ)) ⊆ (F ∪ U₀)ᶜ}
    rw [TopologicalSpace.WithHitMiss.coe_supportIndicatorSemichar_eq_indicator,
      integrable_indicator_one_iff μ (isOpen_discrete _).measurableSet]
    have hE₂_top : μ E₂ = ⊤ := htop_of_tail E₂ fun n x hx hxFU ↦ by
      rcases hxFU with hxF | hxU
      · have hx2 : x = ((2 : ℕ) : OnePoint ℕ) := by
          simpa [F] using hxF
        subst hx2
        rcases hx with h0 | h1
        · exact absurd (OnePoint.coe_injective h0) (by decide)
        · have h23 : (2 : ℕ) = n + 3 := OnePoint.coe_injective h1
          omega
      · have hx1 : x = ((1 : ℕ) : OnePoint ℕ) := by
          simpa [U₀] using hxU
        subst hx1
        rcases hx with h0 | h1
        · exact absurd (OnePoint.coe_injective h0) (by decide)
        · have h13 : (1 : ℕ) = n + 3 := OnePoint.coe_injective h1
          omega
    rw [hE₂_top]
    exact lt_irrefl ⊤
  have hL_F :
      measureLaplaceTransform μ
        (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Fᶜ) = 0 :=
    integral_undef hnot_int_F
  have hL_FU :
      measureLaplaceTransform μ
        (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (F ∪ U₀)ᶜ) = 0 :=
    integral_undef hnot_int_FU
  refine ⟨inferInstance, inferInstance, hS, isClosed_singleton, hU₀_clopen, ⟨_, rfl⟩,
    hFc_ne, hFUc_ne, hreg, hhit_real, hnot_int_F, ?_⟩
  simp only [Set.iterDiffOp_succ, Set.iterDiffOp_zero, Set.diffOp_apply, Matrix.cons_val_zero]
  rw [hL_FU, hL_F]
  simp

/-- Witness showing that even when `F` is closed and `U₀` is nonempty clopen, `F ∪ U₀` can equal
`Set.univ` (so `(F ∪ U₀)ᶜ = ∅`), requiring `f` in the topological inversion formula to be evaluated
at `supportIndicatorSemichar S ∅` (`1` for `μ = dirac ∅`). -/
theorem theorem_laplace_inverse_top_empty_complement_witness :
    let S : Set (Set Bool) := Set.univ
    let _ : IsOpenCompactSemilattice Bool S :=
      { empty_mem := trivial
        union_mem := fun _ _ _ _ ↦ trivial
        isOpen_of_mem := fun _ _ ↦ isOpen_discrete _
        isCompact_of_mem := fun A _ ↦ Set.toFinite A |>.isCompact }
    let _ : MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := borel _
    let _ : BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := ⟨rfl⟩
    let μ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      Measure.dirac (TopologicalSpace.toHitMiss ⟨(∅ : Set Bool), trivial⟩)
    let F : Set Bool := {false}
    let U₀ : Set Bool := {true}
    (F ∪ U₀)ᶜ = (∅ : Set Bool) ∧
      (measureLaplaceTransform μ
        (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (∅ : Set Bool))).re = 1 ∧
      μ.real (TopologicalSpace.hitMissSet S F ![U₀]) = 0 ∧
      (-1 : ℝ) ^ 1 *
        Set.iterDiffOp ![U₀]
          (fun K ↦ (measureLaplaceTransform μ
            (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)).re) F = 0 := by
  intro S hS _ _ μ F U₀
  classical
  have _ : IsOpenCompactSemilattice Bool S := hS
  have _ : MeasurableSingletonClass (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
    ⟨fun x ↦ isClosed_singleton.measurableSet⟩
  have hcompl : (F ∪ U₀)ᶜ = (∅ : Set Bool) := by
    ext b
    cases b <;> simp [F, U₀]
  have hL0 :
      (measureLaplaceTransform μ
        (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S (∅ : Set Bool))).re = 1 := by
    rw [TopologicalSpace.WithHitMiss.measureLaplaceTransform_supportIndicatorSemichar
        μ isOpen_empty,
      Complex.ofReal_re, Measure.real,
      Measure.dirac_apply' _
        (TopologicalSpace.WithHitMiss.isOpen_subset_setOf isOpen_empty).measurableSet,
      Set.indicator_of_mem (by simp)]
    simp
  have hnot :
      TopologicalSpace.toHitMiss ⟨(∅ : Set Bool), trivial⟩ ∉
        TopologicalSpace.hitMissSet S F ![U₀] := by
    rw [TopologicalSpace.mem_hitMissSet_iff]
    rintro ⟨_, hhit⟩
    obtain ⟨y, hy, _⟩ := hhit 0
    exact hy
  have hhit_open : IsOpen (TopologicalSpace.hitMissSet S F ![U₀]) :=
    TopologicalSpace.isOpen_hitMissSet (isClosed_discrete F)
      (fun i ↦ by fin_cases i; exact isClopen_discrete U₀)
  have hmeas : μ.real (TopologicalSpace.hitMissSet S F ![U₀]) = 0 := by
    rw [Measure.real, Measure.dirac_apply' _ hhit_open.measurableSet,
      Set.indicator_of_notMem hnot]
    simp
  have hthm := topological_laplace_inversion_real (M := Bool) (S := S) μ
    (isClosed_discrete F) (U := ![U₀])
    (fun i ↦ by fin_cases i; exact isClopen_discrete U₀) (F := F)
  exact ⟨hcompl, hL0, hmeas, hthm.symm.trans hmeas⟩

private lemma zeroDimensionalSpace_cantor : ZeroDimensionalSpace (ℕ → Bool) := by
  refine ZeroDimensionalSpace.of_hasBasis fun x ↦ ?_
  refine ⟨Finset ℕ, fun _ ↦ True, fun I ↦ {y : ℕ → Bool | ∀ i ∈ I, y i = x i}, ?_, ?_⟩
  · intro I _
    dsimp only
    rw [show {y : ℕ → Bool | ∀ i ∈ I, y i = x i} =
        ⋂ i : I, (fun y : ℕ → Bool ↦ y i.1) ⁻¹' {x i.1} by ext y; simp]
    exact isClopen_iInter_of_finite fun i ↦
      (isClopen_discrete {x i.1}).preimage (continuous_apply i.1)
  · have hpi : (Filter.pi fun i : ℕ ↦ pure (x i)).HasBasis
        (fun If : Set ℕ × (ℕ → Unit) ↦ If.1.Finite ∧ ∀ i ∈ If.1, True)
        (fun If ↦ If.1.pi fun i ↦ {x i}) :=
      Filter.hasBasis_pi fun i : ℕ ↦ Filter.hasBasis_pure (x i)
    have hpi' : (Filter.pi fun i : ℕ ↦ pure (x i)).HasBasis
        (fun _ : Finset ℕ ↦ True) (fun I ↦ {y : ℕ → Bool | ∀ i ∈ I, y i = x i}) := by
      refine hpi.to_hasBasis ?_ ?_
      · rintro ⟨I, _⟩ ⟨hIfin, _⟩
        exact ⟨hIfin.toFinset, trivial, fun y hy i hi ↦ hy i (hIfin.mem_toFinset.mpr hi)⟩
      · rintro J _
        exact ⟨⟨(J : Set ℕ), fun _ ↦ ()⟩, ⟨J.finite_toSet, fun _ _ ↦ trivial⟩,
          fun y hy i hi ↦ hy i hi⟩
    simpa [nhds_pi, nhds_discrete] using hpi'

/-- Infinite Cantor-space joint non-vacuity witness: on `ℕ → Bool` equipped with its clopen
semilattice `S = {U | IsClopen U}`, `TopologicalSpace.WithHitMiss (SetSemilattice S)` is a
Hausdorff topological semilattice with small semilattices, and the finite regular Borel measure
`μ = 2 • dirac x₁ + dirac x₂` satisfies both `μ.real (hitMissSet S F U) = 2` and the
second-order iterated difference inversion formula. -/
theorem cantor_clopen_semilattice_joint_witness :
    let S : Set (Set (ℕ → Bool)) := {U : Set (ℕ → Bool) | IsClopen U}
    let _ : IsOpenCompactSemilattice (ℕ → Bool) S :=
      { empty_mem := isClopen_empty
        union_mem := fun _ _ hA hB ↦ hA.union hB
        isOpen_of_mem := fun _ hA ↦ hA.isOpen
        isCompact_of_mem := fun _ hA ↦ hA.isClosed.isCompact }
    let _ : MeasurableSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := borel _
    let _ : BorelSpace (TopologicalSpace.WithHitMiss (SetSemilattice S)) := ⟨rfl⟩
    let A₀ : Set (ℕ → Bool) := {ω | ω 0 = false ∧ ω 1 = false}
    let A₁ : Set (ℕ → Bool) := {ω | ω 0 = false ∧ ω 1 = true}
    let A₂ : Set (ℕ → Bool) := {ω | ω 0 = true}
    let x₁ : TopologicalSpace.WithHitMiss (SetSemilattice S) :=
      TopologicalSpace.toHitMiss ⟨A₀ ∪ A₁,
        (((isClopen_discrete {false}).preimage (continuous_apply 0)).inter
          ((isClopen_discrete {false}).preimage (continuous_apply 1))).union
        (((isClopen_discrete {false}).preimage (continuous_apply 0)).inter
          ((isClopen_discrete {true}).preimage (continuous_apply 1)))⟩
    let x₂ : TopologicalSpace.WithHitMiss (SetSemilattice S) :=
      TopologicalSpace.toHitMiss ⟨A₀ ∪ A₂,
        (((isClopen_discrete {false}).preimage (continuous_apply 0)).inter
          ((isClopen_discrete {false}).preimage (continuous_apply 1))).union
        ((isClopen_discrete {true}).preimage (continuous_apply 0))⟩
    let μ : Measure (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
      (2 : ℝ≥0∞) • Measure.dirac x₁ + Measure.dirac x₂
    let F : Set (ℕ → Bool) := A₂
    let U : Fin 2 → Set (ℕ → Bool) := ![A₀, A₁]
    CompactSpace (ℕ → Bool) ∧
      T2Space (ℕ → Bool) ∧
      ZeroDimensionalSpace (ℕ → Bool) ∧
      Infinite (ℕ → Bool) ∧
      IsOpenCompactSemilattice (ℕ → Bool) S ∧
      T2Space (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      TopologicalSpace.HasSmallSemilattices (TopologicalSpace.WithHitMiss (SetSemilattice S)) ∧
      IsFiniteMeasure μ ∧
      Measure.Regular μ ∧
      IsClosed F ∧
      (∀ i : Fin 2, IsClopen (U i)) ∧
      μ.real (TopologicalSpace.hitMissSet S F U) = 2 ∧
      (-1 : ℝ) ^ 2 *
        Set.iterDiffOp U
          (fun K ↦ (measureLaplaceTransform μ
            (TopologicalSpace.WithHitMiss.supportIndicatorSemichar S Kᶜ)).re) F = 2 := by
  intro S hS _ _ A₀ A₁ A₂ x₁ x₂ μ F U
  have _ : IsOpenCompactSemilattice (ℕ → Bool) S := hS
  have _ : T2Space (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
    TopologicalSpace.t2Space_withHitMiss
  have _ : MeasurableSingletonClass (TopologicalSpace.WithHitMiss (SetSemilattice S)) :=
    ⟨fun x ↦ isClosed_singleton.measurableSet⟩
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have _ : ∀ x : TopologicalSpace.WithHitMiss (SetSemilattice S),
      Measure.InnerRegular (Measure.dirac x) := fun x ↦ ⟨fun s hs r hr ↦ by
    by_cases hx : x ∈ s
    · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
        hx] using hr
    · simp [Measure.dirac_apply' _ hs, hx] at hr⟩
  have hA₀ : IsClopen A₀ :=
    ((isClopen_discrete {false}).preimage (continuous_apply 0)).inter
      ((isClopen_discrete {false}).preimage (continuous_apply 1))
  have hA₁ : IsClopen A₁ :=
    ((isClopen_discrete {false}).preimage (continuous_apply 0)).inter
      ((isClopen_discrete {true}).preimage (continuous_apply 1))
  have hA₂ : IsClopen A₂ := (isClopen_discrete {true}).preimage (continuous_apply 0)
  have hU_clopen : ∀ i : Fin 2, IsClopen (U i) := fun i ↦ by
    fin_cases i
    · exact hA₀
    · exact hA₁
  have hx₁_mem : x₁ ∈ TopologicalSpace.hitMissSet S F U := by
    rw [TopologicalSpace.mem_hitMissSet_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro ω (⟨h0, _⟩ | ⟨h0, _⟩) h2 <;> simp_all [A₀, A₁, A₂, F]
    · fin_cases i
      · refine ⟨fun _ ↦ false, ?_, ?_⟩
        · left
          simp [A₀]
        · simp [U, A₀]
      · refine ⟨fun n ↦ if n = 1 then true else false, ?_, ?_⟩
        · right
          simp [A₁]
        · simp [U, A₁]
  have hx₂_notMem : x₂ ∉ TopologicalSpace.hitMissSet S F U := by
    rw [TopologicalSpace.mem_hitMissSet_iff]
    rintro ⟨hdisj, _⟩
    have hω : (fun _ : ℕ ↦ true) ∈ (x₂ : Set (ℕ → Bool)) := by
      right
      simp [A₂]
    exact Set.disjoint_left.mp hdisj hω (by simp [F, A₂])
  have hhit_open : IsOpen (TopologicalSpace.hitMissSet S F U) :=
    TopologicalSpace.isOpen_hitMissSet hA₂.isClosed hU_clopen
  have hmeas_enn : μ (TopologicalSpace.hitMissSet S F U) = 2 := by
    rw [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hhit_open.measurableSet,
      Measure.dirac_apply' _ hhit_open.measurableSet,
      Set.indicator_of_mem hx₁_mem, Set.indicator_of_notMem hx₂_notMem]
    simp
  have hmeas_real : μ.real (TopologicalSpace.hitMissSet S F U) = 2 := by
    rw [Measure.real, hmeas_enn]
    norm_num
  have hthm := topological_laplace_inversion_real (M := ℕ → Bool) (S := S) μ
    hA₂.isClosed (U := U) hU_clopen (F := F)
  exact ⟨inferInstance, inferInstance, zeroDimensionalSpace_cantor, inferInstance, hS,
    inferInstance, inferInstance, inferInstance, inferInstance, hA₂.isClosed, hU_clopen,
    hmeas_real, hthm.symm.trans hmeas_real⟩

end InversionUniquenessAndCounterexample2

end Papers.arxiv_2512_06857
