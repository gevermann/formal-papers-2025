module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Maps.Strict.Basic
public import Papers.arxiv_2502_01360.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Quotient Topology, Non-Injectivity Sources, and Overlap Algorithms

Formalization of the sound topological, homological, and algorithmic results of
`arXiv:2502.01360v4` ("A Quotient Homology Theory of Representation in Neural Networks", Kosio
Beshkov, TMLR 05/2026), together with verified counterexamples and repairs for Theorem B.2:

- **Theorem B.1 (`main.tex:452-454`)**: `isHomeomorph_rangeFactorization_iff_injective`,
  `evalPrefix_not_homeomorph_iff_not_injective`, `realize_not_homeomorph_iff_not_injective`.
- **Theorem B.2 (`main.tex:473-493`, `\label{Theorem: two sources}`)**:
  - Literal counterexamples & witnesses: `submanifoldHyperplanes`,
    `two_sources_literal_submanifold_counterexample` (embedded 1-manifold with
    `rank = dim M < n₀`),
    `two_sources_singleton_low_rank_witness` (singleton low-rank fiber),
    `two_sources_pairwiseInter_bug_witness`, and `two_sources_pairwiseInter_relu_witness`
    (concrete general-position `[1, 2, 1]` ReLU network witness for `R ∩ O \ (R ∩_pair O)`).
  - Repaired statements: `two_sources_repaired` (ambient rank `< width 0` covers all
    non-singleton fibers) and `two_sources_partition_repaired` (disjoint union equality).
- **Theorem 3.1 (`main.tex:212-215`, `\label{Homology decomp theorem}`)**:
  `rankOverlapSetoid`, `rankOverlapSetoid_eq_fiberSetoid`,
  `homology_determined_by_rank_and_overlap`.
- **Theorem B.3 (`main.tex:496-520`)**: `quotient_homeomorph_range_of_compact`,
  `range_homeomorph_quotient_of_compact`, `evalPrefix_image_homeomorph_quotient`,
  `realize_image_homeomorph_quotient`.
- **Corollary B.4 (`main.tex:522-527`)**: `homology_range_iso_quotient_of_compact`,
  `homology_realize_image_iso_quotient`.
- **Proposition (`main.tex:602-609`, `\label{Single layer overlaps}`)**:
  `singleLayer_overlapDecomposition_eq_empty`, `singleLayer_overlapSetoid_eq_bot`,
  `singleLayer_realize_overlapDecomposition_eq_empty`, `singleLayer_realize_overlapSetoid_eq_bot`.
- **Proposition C.1 (`main.tex:615-630`, `\label{proof:loc_affine}`)**:
  `local_layer_non_constant_affine`.
- **Section 3.1 & Algorithm 1 (`main.tex:193-201, 749-768`)**:
  `lp_feasibility_iff_mem_image`, `lp_feasibility_hPolyhedron_iff`,
  `algOneExactPair_eqvGen_eq_overlapSetoid`, `overlapSetoid_le_algOneCartesian_eqvGen`,
  `algOneCartesian_strictly_coarser_witness`, and `standing_hypotheses_nonvacuous`.

## Source correspondence

Compiled `main.tex`:
- Theorem 3.1 (`main.tex:212-215`, `\label{Homology decomp theorem}`): `rankOverlapSetoid`,
  `homology_determined_by_rank_and_overlap`.
- Theorem B.1 (`main.tex:452-454`): `evalPrefix_not_homeomorph_iff_not_injective`,
  `realize_not_homeomorph_iff_not_injective`.
- Theorem B.2 (`main.tex:473-493`, `\label{Theorem: two sources}`):
  `two_sources_literal_submanifold_counterexample`, `two_sources_singleton_low_rank_witness`,
  `two_sources_pairwiseInter_bug_witness`, `two_sources_pairwiseInter_relu_witness`,
  `two_sources_repaired`, `two_sources_partition_repaired`.
- Theorem B.3 (`main.tex:496-520`): `evalPrefix_image_homeomorph_quotient`,
  `realize_image_homeomorph_quotient`.
- Corollary B.4 (`main.tex:522-527`): `homology_realize_image_iso_quotient`.
- Proposition (`main.tex:602-609`, `\label{Single layer overlaps}`):
  `singleLayer_overlapDecomposition_eq_empty`, `singleLayer_overlapSetoid_eq_bot`,
  `singleLayer_realize_overlapDecomposition_eq_empty`, `singleLayer_realize_overlapSetoid_eq_bot`.
- Proposition C.1 (`main.tex:615-630`, `\label{proof:loc_affine}`):
  `local_layer_non_constant_affine`.
- Section 3.1 (`main.tex:193-201`) & Algorithm 1 (`main.tex:749-768`, `\label{alg:linprog}`):
  `lp_feasibility_iff_mem_image`, `lp_feasibility_hPolyhedron_iff`,
  `algOneExactPair_eqvGen_eq_overlapSetoid`, `overlapSetoid_le_algOneCartesian_eqvGen`,
  `algOneCartesian_strictly_coarser_witness`.

## Source notes

- Theorem B.2 (`main.tex:473-493`): `main.tex:474` excludes singleton classes
  `S = {[x] : |[x]| = 1}` and restricts `F = M / ~_Φ - S`, yet still compares affine rank to
  `dim M` rather than ambient dimension `n₀` (or restricted submanifold injectivity)
  (`two_sources_literal_submanifold_counterexample`), and `R_Φ` in `main.tex:474` must also
  intersect with `nonSingletonFiberPartition` to exclude singleton low-rank fibers
  (`two_sources_singleton_low_rank_witness`) as well as replacing `dim M` by ambient `width 0`
  (`two_sources_repaired`, `two_sources_partition_repaired`).
  Furthermore, `main.tex:489-492` subtracts `R_Φ ∩_pair O_Φ` from `R_Φ ∪ O_Φ`
  (`two_sources_pairwiseInter_bug_witness`, `two_sources_pairwiseInter_relu_witness`).
- Algorithm 1 (`main.tex:749-768`): `main.tex:763` adds the full Cartesian product `B_y × B_z`,
  which can identify pairs `(y, z)` with `Φ(y) ≠ Φ(z)` (`algOneCartesian_strictly_coarser_witness`),
  whereas filtering pairs to exact image equality `Φ(y) = Φ(z)` gives `overlapSetoid` under
  Union-Find (`algOneExactPair_eqvGen_eq_overlapSetoid`).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Set Topology
open scoped Manifold

namespace Papers.arxiv_2502_01360

open TauCeti.Neuromanifold

/-! ### 1. Theorem B.1, Theorem B.3, and Corollary B.4 (Compact Homeomorphisms & Homology) -/

section CompactQuotient

universe u v w

/-- General form of Theorem B.1 (`main.tex:452-454`): a continuous map from a compact
space onto its Hausdorff image is a homeomorphism if and only if it is injective. -/
theorem isHomeomorph_rangeFactorization_iff_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    IsHomeomorph (Set.rangeFactorization f) ↔ Function.Injective f := by
  constructor
  · intro h x₁ x₂ hfx
    have hinj := h.injective
    exact hinj (Subtype.ext hfx)
  · intro hinj
    have hbij : Function.Bijective (Set.rangeFactorization f) :=
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), Set.rangeFactorization_surjective⟩
    let e : X ≃ Set.range f := Equiv.ofBijective (Set.rangeFactorization f) hbij
    have he : Continuous e := hf.rangeFactorization
    let h : X ≃ₜ Set.range f := he.homeoOfEquivCompactToT2
    rw [isHomeomorph_iff_exists_homeomorph]
    exact ⟨h, rfl⟩

/-- Theorem B.1 (`main.tex:452-454`) for any prefix layer `k : Fin (L + 1)` of a ReLU MLP
on a compact subset `M ⊆ ℝ^{n₀}`: `Φ^k : M → Φ^k(M)` fails to be a homeomorphism if and only if
it fails to be injective on `M`. -/
theorem evalPrefix_not_homeomorph_iff_not_injective {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (k : Fin (L + 1))
    {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M) :
    (¬ ∃ h : M ≃ₜ Set.range (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k),
      (h : M → Set.range (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k)) =
        Set.rangeFactorization (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k)) ↔
      ¬ Function.Injective (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k) := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hcont : Continuous (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k) :=
    (continuous_evalPrefix width θ k).comp continuous_subtype_val
  rw [← isHomeomorph_iff_exists_homeomorph]
  exact not_congr (isHomeomorph_rangeFactorization_iff_injective hcont)

/-- Theorem B.1 (`main.tex:452-454`) for the full realization `Φ = Φ^L` on a compact
subset `M ⊆ ℝ^{n₀}`. -/
theorem realize_not_homeomorph_iff_not_injective {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M) :
    (¬ ∃ h : M ≃ₜ Set.range (fun x : M ↦ (reluSpec width).realize θ x.1),
      (h : M → Set.range (fun x : M ↦ (reluSpec width).realize θ x.1)) =
        Set.rangeFactorization (fun x : M ↦ (reluSpec width).realize θ x.1)) ↔
      ¬ Function.Injective (fun x : M ↦ (reluSpec width).realize θ x.1) := by
  have h : (fun x : M ↦ (reluSpec width).realize θ x.1) =
      fun x : M ↦ (reluSpec width).evalPrefix θ x.1 (Fin.last L) :=
    funext fun x ↦ MLPSpec.realize_def (reluSpec width) θ x.1
  exact h.symm ▸ evalPrefix_not_homeomorph_iff_not_injective width θ (Fin.last L) hM

/-- General form of Theorem B.3 (`main.tex:496-520`): for any continuous map `f : X → Y`
from a compact space `X` into a Hausdorff space `Y`, the quotient `X / ~_f` is homeomorphic to
`Set.range f`, commuting with `Quotient.mk` and `Set.rangeFactorization`. -/
@[expose] def quotient_homeomorph_range_of_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    Quotient (fiberSetoid f) ≃ₜ Set.range f :=
  Homeomorph.quotientKerEquivRange (hf.isClosedMap.isStrictMap hf)

/-- Inverse direction of Theorem B.3: `Set.range f ≃ₜ Quotient (fiberSetoid f)`. -/
@[expose] def range_homeomorph_quotient_of_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    Set.range f ≃ₜ Quotient (fiberSetoid f) :=
  (quotient_homeomorph_range_of_compact hf).symm

theorem quotient_homeomorph_range_of_compact_mk {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    quotient_homeomorph_range_of_compact hf (Quotient.mk (fiberSetoid f) x) =
      Set.rangeFactorization f x :=
  rfl

theorem range_homeomorph_quotient_of_compact_comp {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    range_homeomorph_quotient_of_compact hf (Set.rangeFactorization f x) =
      Quotient.mk (fiberSetoid f) x := by
  rw [← quotient_homeomorph_range_of_compact_mk hf x]
  exact (quotient_homeomorph_range_of_compact hf).symm_apply_apply _

/-- Theorem B.3 (`main.tex:496-520`) for any ReLU MLP prefix `Φ^k` on a compact subset
`M ⊆ ℝ^{n₀}`: `Φ^k(M) ≃ₜ M / ~_{Φ^k}`. -/
def evalPrefix_image_homeomorph_quotient {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (k : Fin (L + 1))
    {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M) :
    Set.range (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k) ≃ₜ
      Quotient (fiberSetoid (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 k)) :=
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  range_homeomorph_quotient_of_compact
    ((continuous_evalPrefix width θ k).comp continuous_subtype_val)

/-- Theorem B.3 (`main.tex:496-520`) for the full ReLU MLP realization `Φ` on a compact
subset `M ⊆ ℝ^{n₀}`: `Φ(M) ≃ₜ M / ~_Φ`. -/
def realize_image_homeomorph_quotient {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M) :
    Set.range (fun x : M ↦ (reluSpec width).realize θ x.1) ≃ₜ
      Quotient (fiberSetoid (fun x : M ↦ (reluSpec width).realize θ x.1)) :=
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  range_homeomorph_quotient_of_compact
    ((continuous_realize width θ).comp continuous_subtype_val)

/-- General form of Corollary B.4 (`main.tex:522-527`): singular homology groups in any
degree `k` and any coefficient category `C` identify `H_k(f(X)) ≅ H_k(X / ~_f)`. -/
def homology_range_iso_quotient_of_compact {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (C : Type u) [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (k : ℕ) :
    ((singularHomologyFunctor.{w} C k).obj R).obj (TopCat.of (Set.range f)) ≅
      ((singularHomologyFunctor.{w} C k).obj R).obj (TopCat.of (Quotient (fiberSetoid f))) :=
  ((singularHomologyFunctor.{w} C k).obj R).mapIso
    (TopCat.isoOfHomeo (range_homeomorph_quotient_of_compact hf))

/-- Corollary B.4 (`main.tex:522-527`) for a ReLU MLP realization `Φ` on a compact subset
`M ⊆ ℝ^{n₀}`: `H_k(Φ(M); R) ≅ H_k(M / ~_Φ; R)` for every `k : ℕ`. -/
def homology_realize_image_iso_quotient {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M)
    (C : Type u) [Category.{v} C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    ((singularHomologyFunctor.{0} C k).obj R).obj
        (TopCat.of (Set.range (fun x : M ↦ (reluSpec width).realize θ x.1))) ≅
      ((singularHomologyFunctor.{0} C k).obj R).obj
        (TopCat.of (Quotient (fiberSetoid (fun x : M ↦ (reluSpec width).realize θ x.1)))) :=
  ((singularHomologyFunctor.{0} C k).obj R).mapIso
    (TopCat.isoOfHomeo (realize_image_homeomorph_quotient width θ hM))

end CompactQuotient

/-! ### 2. Theorem B.2 (Two Sources of Non-Injectivity): Counterexamples & Repairs -/

section TwoSources

/-- Layer-width specification `[2, 1]` for the embedded submanifold counterexample. -/
abbrev submanifoldWidth : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 2 else 1

/-- Parameters implementing `(x₀, x₁) ↦ ![x₀ + 1]` on `ℝ²`, whose supporting hyperplane `{x₀ = -1}`
is in strict general position. -/
def submanifoldParams : (reluSpec submanifoldWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(1 : ℝ), 0]], ![1])

/-- Supporting hyperplane arrangement `{p | p 0 = -1}` of `submanifoldParams` in `ℝ²`. -/
def submanifoldHyperplanes : Fin 1 → Set (Fin 2 → ℝ) :=
  fun _ ↦ affineHyperplane ![1, 0] (-1)

theorem submanifoldHyperplanes_def :
    submanifoldHyperplanes = fun _ : Fin 1 ↦ affineHyperplane ![1, 0] (-1) := by rfl

private theorem isGeneralPosition_submanifoldHyperplanes :
    IsGeneralPosition submanifoldHyperplanes := by
  rw [isGeneralPosition_def]
  intro s
  constructor
  · intro _
    have hsub : s = ∅ ∨ s = {0} := by
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
      · exact Or.inl rfl
      · right
        ext x
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0),
          fun hx ↦ (Finset.mem_singleton.mp hx) ▸ (Subsingleton.elim a 0) ▸ ha⟩
    rcases hsub with rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      have hv : vectorSpan ℝ (⋂ i ∈ (∅ : Finset (Fin 1)), submanifoldHyperplanes i) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨v, by simp, 0, by simp, by simp⟩
      rw [hv, finrank_top]
      simp
    · refine ⟨![-1, 0], ?_, ?_⟩
      · simp [submanifoldHyperplanes, mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_two]
      · let K : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 2))
        let base : Fin 2 → ℝ := ![-1, 0]
        have heqK : (⋂ i ∈ ({0} : Finset (Fin 1)), submanifoldHyperplanes i) =
            (fun v ↦ v + base) '' (K : Set (Fin 2 → ℝ)) := by
          ext p
          simp only [Finset.mem_singleton, iInter_iInter_eq_left, submanifoldHyperplanes,
            mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, zero_mul, add_zero, mem_image, SetLike.mem_coe]
          constructor
          · intro hp0
            refine ⟨p - base, ?_, sub_add_cancel p base⟩
            change p 0 - base 0 = 0
            simp [base, hp0]
          · rintro ⟨v, hv, rfl⟩
            change v 0 + base 0 = -1
            have hv0 : v 0 = 0 := hv
            simp [base, hv0]
        have hvecK : vectorSpan ℝ ((fun v ↦ v + base) '' (K : Set (Fin 2 → ℝ))) = K := by
          rw [vectorSpan_def]
          refine le_antisymm
            (Submodule.span_le.mpr fun _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦ ?_)
            fun v hv ↦ Submodule.subset_span
              ⟨v + base, ⟨v, hv, rfl⟩, base, ⟨0, K.zero_mem, zero_add base⟩, ?_⟩
          · change (a + base) - (b + base) = _ at h
            rw [← h, add_sub_add_right_eq_sub]
            exact K.sub_mem ha hb
          · change (v + base) - base = v
            exact add_sub_cancel_right v base
        rw [heqK, hvecK]
        let e : K ≃ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ v.1 1
            invFun := fun t ↦ ⟨![0, t], by simp [K]⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun v ↦ Subtype.ext (by
              ext i; fin_cases i
              · exact (show v.1 0 = 0 from v.2).symm
              · rfl)
            right_inv := fun _ ↦ rfl }
        rw [e.finrank_eq, Module.finrank_self]
        rfl
  · intro hs
    exfalso
    have hle : s.card ≤ 1 := by simpa using Finset.card_le_univ s
    omega

/-- Counterexample to the literal wording of Theorem B.2 (`main.tex:473-476`,
`\label{Theorem: two sources}`): even after excluding singleton classes `|[x]| = 1` and assuming
general-position supporting hyperplanes (`submanifoldHyperplanes`), comparing affine rank to
`dim M = 1` (instead of ambient dimension `n₀ = 2` or restricted tangent rank) fails on an
embedded 1-manifold with boundary `M = {0} × [-1, 1] ⊂ ℝ²` under `Φ(x₀, x₁) = ![x₀ + 1]`. -/
theorem two_sources_literal_submanifold_counterexample :
    let M : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1}
    let f : M → Fin 1 → ℝ :=
      fun x ↦ (reluSpec submanifoldWidth).evalPrefix submanifoldParams x.1 1
    let G : ((j : Fin 1) → Fin (submanifoldWidth ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec submanifoldWidth) submanifoldParams
        1 le_rfl M J}
    IsCompact M ∧
      Nonempty (M ≃ₜ Set.Icc (-1 : ℝ) 1) ∧
      (let _ : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
       IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-1 : ℝ) 1)) ∧
      IsGeneralPosition submanifoldHyperplanes ∧
      ∃ S ∈ nonSingletonFiberPartition f,
        S ∉ rankDecomposition submanifoldWidth submanifoldParams 1 le_rfl M 1 ∪
          overlapDecomposition f G := by
  intro M f G
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  refine ⟨?_, ⟨?_⟩, inferInstance, isGeneralPosition_submanifoldHyperplanes, ?_⟩
  · have heq : M = (fun t : ℝ ↦ ![0, t]) '' Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [M, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hp0, hp1⟩
        refine ⟨p 1, hp1, ?_⟩
        ext i; fin_cases i <;> simp [hp0]
      · rintro ⟨t, ht, rfl⟩
        simp [ht]
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  · exact
      { toFun := fun p ↦ ⟨p.1 1, p.2.2⟩
        invFun := fun t ↦ ⟨![0, t.1], rfl, t.2⟩
        left_inv := fun p ↦ Subtype.ext (by
          ext i
          fin_cases i
          · exact p.2.1.symm
          · rfl)
        right_inv := fun t ↦ Subtype.ext rfl
        continuous_toFun := (continuous_apply 1).comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  · have hf_val : ∀ p : M, f p = ![1] := by
      intro p
      change (reluSpec submanifoldWidth).evalPrefix submanifoldParams p.1 (0 : Fin 1).succ = ![1]
      rw [MLPSpec.evalPrefix_succ, MLPSpec.layerActivation_of_val_add_one_eq _ 0 rfl]
      simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
      ext i
      fin_cases i
      have hp0 := p.2.1
      change ((submanifoldParams 0).1 *ᵥ p.1 + (submanifoldParams 0).2) 0 = 1
      simpa [submanifoldParams, Matrix.vecHead] using hp0
    let p₀ : M := ⟨![0, 0], rfl, by norm_num⟩
    let p₁ : M := ⟨![0, 1], rfl, by norm_num⟩
    have hpne : p₀ ≠ p₁ := by
      intro h
      have := congrArg (fun p : M ↦ p.1 1) h
      norm_num [p₀, p₁] at this
    refine ⟨fiberClass f p₀,
      mem_nonSingletonFiberPartition_iff.mpr ⟨p₀, p₁, hpne, rfl, by simp [hf_val]⟩, ?_⟩
    rintro (hrank | hov)
    · rw [mem_rankDecomposition_iff] at hrank
      rcases hrank with ⟨x, J, _, _, hlt⟩
      let A := networkAffineMap submanifoldWidth submanifoldParams 1 le_rfl J
      have hAz : ∀ z, A z = Matrix.of ![![(1 : ℝ), 0]] *ᵥ z + ![1] := by
        intro z
        change networkAffineMap submanifoldWidth submanifoldParams (0 + 1) le_rfl J z = _
        rw [networkAffineMap_succ_last_apply, prefixAffineMap_zero]
        simp [submanifoldParams]
      have hT00 : A.contLinear.toLinearMap.toMatrix' 0 0 = 1 := by
        rw [LinearMap.toMatrix'_apply]
        have hd := (congrFun A.decomp (Pi.single 0 1)).symm
        have hd0 := congrFun hd 0
        change A.contLinear (Pi.single 0 1) 0 + A 0 0 = A (Pi.single 0 1) 0 at hd0
        have hval1 : A (Pi.single 0 1) 0 = 2 := by
          rw [hAz (Pi.single 0 1)]
          simp
          norm_num
        have hval2 : A 0 0 = 1 := by
          rw [hAz 0]
          simp
        rw [hval1, hval2] at hd0
        change A.contLinear (Pi.single 0 1) 0 = 1
        linarith
      have hrank1 : (1 : ℕ) ≤ A.contLinear.toLinearMap.toMatrix'.rank := by
        rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
        refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
          ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
        rw [Matrix.det_unique]
        change A.contLinear.toLinearMap.toMatrix' 0 0 ≠ 0
        rw [hT00]
        exact one_ne_zero
      change A.contLinear.toLinearMap.toMatrix'.rank < 1 at hlt
      omega
    · rw [mem_overlapDecomposition_iff] at hov
      rcases hov with ⟨x, _, hovx⟩
      rw [isOverlapPoint_iff_exists_ne] at hovx
      rcases hovx with ⟨J₁, J₂, hne, ⟨y₁, hy₁, _⟩, ⟨y₂, hy₂, _⟩⟩
      have hy₁' : globalCodeword (reluSpec submanifoldWidth) submanifoldParams 1 le_rfl y₁.1 = J₁ :=
        ((mem_globalCodewordSet_iff _ _ _ _ _ _).mp hy₁).2
      have hy₂' : globalCodeword (reluSpec submanifoldWidth) submanifoldParams 1 le_rfl y₂.1 = J₂ :=
        ((mem_globalCodewordSet_iff _ _ _ _ _ _).mp hy₂).2
      apply hne
      rw [← hy₁', ← hy₂']
      ext j r
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp only [globalCodeword_apply, localCodeword_apply]
      change codewordSign (f y₁ r) = codewordSign (f y₂ r)
      rw [hf_val y₁, hf_val y₂]

/-- Witness showing that ambient `rankDecomposition ... (width 0)` can contain singleton fiber
classes under general-position hyperplanes (`submanifoldHyperplanes`, on
`M = [-1, 1] × {0} ⊂ ℝ²` where `f(x₀, 0) = ![x₀ + 1]` is injective yet has ambient Jacobian rank
`1 < 2 = width 0`), so `two_sources_partition_repaired` intersects with
`nonSingletonFiberPartition` when writing `nonSingletonFiberPartition f = (R_ns \ O) ∪ O`. -/
theorem two_sources_singleton_low_rank_witness :
    let M : Set (Fin 2 → ℝ) := {p | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 0}
    let f : M → Fin 1 → ℝ :=
      fun x ↦ (reluSpec submanifoldWidth).evalPrefix submanifoldParams x.1 1
    IsGeneralPosition submanifoldHyperplanes ∧
      nonSingletonFiberPartition f = ∅ ∧
      ∃ S ∈ rankDecomposition submanifoldWidth submanifoldParams 1 le_rfl M 2,
        S ∉ nonSingletonFiberPartition f := by
  intro M f
  have hf_val : ∀ p : M, f p = ![p.1 0 + 1] := by
    intro p
    change (reluSpec submanifoldWidth).evalPrefix submanifoldParams p.1 (0 : Fin 1).succ = _
    rw [MLPSpec.evalPrefix_succ, MLPSpec.layerActivation_of_val_add_one_eq _ 0 rfl]
    simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
    ext i
    fin_cases i
    change ((submanifoldParams 0).1 *ᵥ p.1 + (submanifoldParams 0).2) 0 = p.1 0 + 1
    simp [submanifoldParams]
    rfl
  have hns : nonSingletonFiberPartition f = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_nonSingletonFiberPartition_iff] at hS
    rcases hS with ⟨x, y, hxy, _, hfxy⟩
    apply hxy
    apply Subtype.ext
    ext i
    fin_cases i
    · have h0 := congrFun hfxy 0
      rw [hf_val, hf_val] at h0
      simp only [Matrix.cons_val_zero] at h0
      change x.1 0 = y.1 0
      linarith
    · exact x.2.2.trans y.2.2.symm
  refine ⟨isGeneralPosition_submanifoldHyperplanes, hns,
    fiberClass f ⟨![0, 0], ⟨by norm_num, rfl⟩⟩, ?_, by rw [hns]; simp⟩
  rw [mem_rankDecomposition_iff]
  let p₀ : M := ⟨![0, 0], ⟨by norm_num, rfl⟩⟩
  let J₀ := globalCodeword (reluSpec submanifoldWidth) submanifoldParams 1 le_rfl p₀.1
  refine ⟨p₀, J₀, rfl, (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨p₀.2, rfl⟩, ?_⟩
  let A := networkAffineMap submanifoldWidth submanifoldParams 1 le_rfl J₀
  have hle : A.contLinear.toLinearMap.toMatrix'.rank ≤ 1 := by
    simpa [submanifoldWidth] using
      Matrix.rank_le_height A.contLinear.toLinearMap.toMatrix'
  change A.contLinear.toLinearMap.toMatrix'.rank < 2
  omega

/-- Witness showing that the literal subtraction `(R_Φ ∪ O_Φ) \ (R_Φ ∩_pair O_Φ)` in
`main.tex:489-492` drops classes belonging to both `R_Φ` and `O_Φ`. -/
theorem two_sources_pairwiseInter_bug_witness {α : Type*} (R O : Set (Set α)) (S : Set α)
    (hR : S ∈ R) (hO : S ∈ O) :
    S ∈ pairwiseInter R O ∧ S ∉ (R ∪ O) \ pairwiseInter R O := by
  have hinter : S ∈ pairwiseInter R O :=
    mem_pairwiseInter_iff.mpr ⟨S, hR, S, hO, (Set.inter_self S).symm⟩
  exact ⟨hinter, fun h ↦ h.2 hinter⟩

/-- Layer widths `[1, 2, 1]` for the concrete ReLU `R_Φ ∩ O_Φ` witness. -/
abbrev pairwiseInterWidth : Fin 3 → ℕ :=
  fun i ↦ if i.val = 1 then 2 else 1

/-- Parameters implementing `x ↦ max 0 x - 2 * max 0 (x - 1)` on `ℝ¹`. -/
def pairwiseInterParams : (reluSpec pairwiseInterWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(1 : ℝ)], ![1]], ![0, -1])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), -2]], ![0])

/-- Supporting hyperplanes `{x = 0}` and `{x = 1}` of `pairwiseInterParams` in `ℝ¹`. -/
def pairwiseInterHyperplanes : Fin 2 → Set (Fin 1 → ℝ) :=
  fun i ↦ if i = 0 then affineHyperplane ![1] 0 else affineHyperplane ![1] 1

private theorem isGeneralPosition_pairwiseInterHyperplanes :
    IsGeneralPosition pairwiseInterHyperplanes := by
  rw [isGeneralPosition_def]
  intro s
  constructor
  · intro hs
    have h1 : s.card ≤ 1 := hs
    rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨a, ha⟩
    have hsub : s = ∅ ∨ s = {0} ∨ s = {1} := by
      fin_cases a
      · exact Finset.subset_singleton_iff.mp ha |>.imp id Or.inl
      · rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rcases hsub with rfl | rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      have hv : vectorSpan ℝ (⋂ i ∈ (∅ : Finset (Fin 2)), pairwiseInterHyperplanes i) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨v, by simp, 0, by simp, by simp⟩
      rw [hv, finrank_top]
      simp
    · refine ⟨fun _ ↦ 0, by simp [pairwiseInterHyperplanes], ?_⟩
      have heq : (⋂ i ∈ ({0} : Finset (Fin 2)), pairwiseInterHyperplanes i) =
          {fun _ ↦ (0 : ℝ)} := by
        ext x
        simp only [Finset.mem_singleton, iInter_iInter_eq_left, pairwiseInterHyperplanes,
          ↓reduceIte, mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_one,
          Matrix.cons_val_zero, one_mul, mem_singleton_iff]
        exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
      rw [heq]
      simp [vectorSpan_singleton]
    · refine ⟨fun _ ↦ 1, by simp [pairwiseInterHyperplanes], ?_⟩
      have heq : (⋂ i ∈ ({1} : Finset (Fin 2)), pairwiseInterHyperplanes i) =
          {fun _ ↦ (1 : ℝ)} := by
        ext x
        simp only [Finset.mem_singleton, iInter_iInter_eq_left, pairwiseInterHyperplanes,
          (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mem_affineHyperplane_iff, dotProduct,
          Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, mem_singleton_iff]
        exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
      rw [heq]
      simp [vectorSpan_singleton]
  · intro hs
    have h0 : (0 : Fin 2) ∈ s := by
      by_contra hn
      have : s ⊆ {1} := fun i hi ↦ by fin_cases i <;> simp_all
      have := Finset.card_le_card this
      simp at this; omega
    have h1 : (1 : Fin 2) ∈ s := by
      by_contra hn
      have : s ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
      have := Finset.card_le_card this
      simp at this; omega
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hx0 := hx 0 h0
    have hx1 := hx 1 h1
    simp only [pairwiseInterHyperplanes, mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, one_mul, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hx0 hx1
    linarith

private theorem pairwiseInter_evalPrefix_one (x : Fin 1 → ℝ) :
    (reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x 1 =
      ![max 0 (x 0), max 0 (x 0 - 1)] := by
  have hact0 : (reluSpec pairwiseInterWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt pairwiseInterWidth 0 (by decide)
  change (reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x (0 : Fin 2).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;> simp [pairwiseInterParams, pairwiseInterWidth, Matrix.mulVec, dotProduct,
    sub_eq_add_neg]

private theorem pairwiseInter_realize_apply (x : Fin 1 → ℝ) :
    (reluSpec pairwiseInterWidth).realize pairwiseInterParams x 0 =
      max 0 (x 0) - 2 * max 0 (x 0 - 1) := by
  rw [MLPSpec.realize_succ]
  change ((pairwiseInterParams 1).1 *ᵥ
      (reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x 1 +
      (pairwiseInterParams 1).2) 0 = _
  rw [pairwiseInter_evalPrefix_one]
  simp [pairwiseInterParams]
  ring

/-- Concrete general-position ReLU witness showing that `R_Φ ∩ O_Φ` can be nonempty
(`main.tex:486-493`): on `M = [-2, 2] ⊂ ℝ¹`, the network `Φ(x) = max 0 x - 2 * max 0 (x - 1)`
maps `[-2, 0] ∪ {2}` to `0`, so `S = Φ⁻¹(0)` lies simultaneously in `nonSingletonFiberPartition`,
`rankDecomposition ... 1`, and `overlapDecomposition`, and is therefore wrongly dropped by
`(R_Φ ∪ O_Φ) \ (R_Φ ∩_pair O_Φ)`. -/
theorem two_sources_pairwiseInter_relu_witness :
    let M : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}
    let f : M → Fin 1 → ℝ := fun x ↦ (reluSpec pairwiseInterWidth).realize pairwiseInterParams x.1
    let G : ((j : Fin 2) → Fin (pairwiseInterWidth ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec pairwiseInterWidth) pairwiseInterParams
        2 le_rfl M J}
    let R := rankDecomposition pairwiseInterWidth pairwiseInterParams 2 le_rfl M 1
    let O := overlapDecomposition f G
    IsCompact M ∧
      Nonempty (M ≃ₜ Set.Icc (-2 : ℝ) 2) ∧
      (let _ : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
       IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-2 : ℝ) 2)) ∧
      IsGeneralPosition pairwiseInterHyperplanes ∧
      ∃ S ∈ nonSingletonFiberPartition f,
        S ∈ R ∧ S ∈ O ∧ S ∈ pairwiseInter R O ∧ S ∉ (R ∪ O) \ pairwiseInter R O := by
  intro M f G R O
  have : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  refine ⟨?_, ⟨?_⟩, inferInstance, isGeneralPosition_pairwiseInterHyperplanes, ?_⟩
  · have heq : M = (fun t : ℝ ↦ fun _ ↦ t) '' Set.Icc (-2 : ℝ) 2 := by
      ext x; simp only [M, mem_ofPred_eq, mem_image]
      exact ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩,
        fun ⟨t, ht, h⟩ ↦ h ▸ ht⟩
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  · exact
      { toFun := fun x ↦ ⟨x.1 0, x.2⟩
        invFun := fun t ↦ ⟨fun _ ↦ t.1, t.2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun t ↦ Subtype.ext rfl
        continuous_toFun := (continuous_apply 0).comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  · let x₀ : M := ⟨![-1], by simp [M]; norm_num⟩
    let x₁ : M := ⟨![2], by simp [M]⟩
    have hne : x₀ ≠ x₁ := by
      intro h
      have := congrArg (fun x : M ↦ x.1 0) h
      norm_num [x₀, x₁] at this
    have hf0 : f x₀ = ![0] := by
      ext r; fin_cases r
      change (reluSpec pairwiseInterWidth).realize pairwiseInterParams x₀.1 0 = 0
      rw [pairwiseInter_realize_apply]
      norm_num [x₀]
    have hf1 : f x₁ = ![0] := by
      ext r; fin_cases r
      change (reluSpec pairwiseInterWidth).realize pairwiseInterParams x₁.1 0 = 0
      rw [pairwiseInter_realize_apply]
      norm_num [x₁]
    have hfeq : f x₀ = f x₁ := hf0.trans hf1.symm
    let S := fiberClass f x₀
    have hS_ns : S ∈ nonSingletonFiberPartition f :=
      mem_nonSingletonFiberPartition_iff.mpr ⟨x₀, x₁, hne, rfl, hfeq⟩
    let J₀ := globalCodeword (reluSpec pairwiseInterWidth) pairwiseInterParams 2 le_rfl x₀.1
    let J₁ := globalCodeword (reluSpec pairwiseInterWidth) pairwiseInterParams 2 le_rfl x₁.1
    have hJ₀_0 : J₀ 0 = ![false, false] := by
      ext r
      dsimp only [J₀]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x₀.1 1 r) =
        _
      rw [pairwiseInter_evalPrefix_one]
      fin_cases r <;> simp [x₀]
    have hf_eval : f = fun x : M ↦
        (reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x.1 ⟨2, by omega⟩ :=
      funext fun x ↦
        (MLPSpec.realize_def (reluSpec pairwiseInterWidth) pairwiseInterParams x.1).trans rfl
    have hS_R : S ∈ R := by
      rw [mem_rankDecomposition_iff]
      refine ⟨x₀, J₀, ?_, (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨x₀.2, rfl⟩, ?_⟩
      · dsimp only [S]
        rw [hf_eval]
      · let A := networkAffineMap pairwiseInterWidth pairwiseInterParams 2 le_rfl J₀
        have hAz : ∀ z, A z = 0 := by
          intro z
          change networkAffineMap pairwiseInterWidth pairwiseInterParams (1 + 1) le_rfl J₀ z = 0
          rw [networkAffineMap_succ_last_apply, prefixAffineMap_succ_apply]
          have hdiag : diagBool ((fun j : Fin 1 ↦ J₀ j.castSucc) (Fin.last 0)) = 0 := by
            have hfalse : (fun j : Fin 1 ↦ J₀ j.castSucc) (Fin.last 0) = fun _ ↦ false := by
              ext r
              change J₀ 0 r = false
              rw [hJ₀_0]
              fin_cases r <;> rfl
            rw [diagBool_def, hfalse]
            simp
          rw [hdiag, Matrix.zero_mulVec, Matrix.mulVec_zero, zero_add]
          ext r
          fin_cases r
          rfl
        have hmat : A.contLinear.toLinearMap.toMatrix' = 0 := by
          ext i c
          rw [LinearMap.toMatrix'_apply]
          have hd := congrFun ((congrFun A.decomp (Pi.single c 1)).symm) i
          change A.contLinear (Pi.single c 1) i + A 0 i = A (Pi.single c 1) i at hd
          rw [hAz, hAz] at hd
          simpa using hd
        change A.contLinear.toLinearMap.toMatrix'.rank < 1
        rw [hmat, Matrix.rank_zero]
        exact Nat.one_pos
    have hJne : J₀ ≠ J₁ := by
      intro h
      have h00 := congrFun (congrFun h 0) 0
      rw [hJ₀_0] at h00
      dsimp only [J₁] at h00
      rw [globalCodeword_apply, localCodeword_apply] at h00
      change false =
          codewordSign ((reluSpec pairwiseInterWidth).evalPrefix pairwiseInterParams x₁.1 1 0)
        at h00
      rw [pairwiseInter_evalPrefix_one, eq_comm] at h00
      simp [x₁] at h00
      norm_num at h00
    have hS_O : S ∈ O := by
      rw [mem_overlapDecomposition_iff]
      refine ⟨x₀, rfl, (isOverlapPoint_iff_exists_ne f G x₀).mpr ?_⟩
      refine ⟨J₀, J₁, hJne,
        ⟨x₀, (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨x₀.2, rfl⟩, rfl⟩,
        ⟨x₁, (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨x₁.2, rfl⟩, hfeq.symm⟩⟩
    have hbug := two_sources_pairwiseInter_bug_witness R O S hS_R hS_O
    exact ⟨S, hS_ns, hS_R, hS_O, hbug.1, hbug.2⟩

/-- Repaired Theorem B.2 (`main.tex:473-493`, `\label{Theorem: two sources}`, ambient-rank
formulation): every non-singleton equivalence class `[x]` of `M` under `Φ^l` (`0 ≤ l ≤ L`) belongs
to either the ambient rank decomposition `R_Φ` (`Matrix.rank < width 0`) or the overlap
decomposition `O_Φ`. -/
theorem two_sources_repaired {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) :
    let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
      fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
    let G : ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J}
    nonSingletonFiberPartition f ⊆
      rankDecomposition width θ l hl M (width 0) ∪ overlapDecomposition f G := by
  intro f G S hS
  rw [mem_nonSingletonFiberPartition_iff] at hS
  rcases hS with ⟨x, y, hxy, rfl, hfxy⟩
  let Jx := globalCodeword (reluSpec width) θ l hl x.1
  by_cases hsame : ∀ z ∈ fiberClass f x, z.1 ∈ globalCodewordSet (reluSpec width) θ l hl M Jx
  · left
    rw [mem_rankDecomposition_iff]
    refine ⟨x, Jx, rfl, ?_, ?_⟩
    · rw [mem_globalCodewordSet_iff]; exact ⟨x.2, rfl⟩
    · have hxG : x.1 ∈ globalCodewordSet (reluSpec width) θ l hl univ Jx := by
        rw [mem_globalCodewordSet_iff]; exact ⟨mem_univ _, rfl⟩
      have hyG : y.1 ∈ globalCodewordSet (reluSpec width) θ l hl univ Jx := by
        have hsy := hsame y (mem_fiberClass_iff.mpr hfxy)
        rw [mem_globalCodewordSet_iff] at hsy ⊢
        exact ⟨mem_univ _, hsy.2⟩
      have heqx := evalPrefix_eq_networkAffineMap width θ l hl Jx hxG
      have heqy := evalPrefix_eq_networkAffineMap width θ l hl Jx hyG
      have haff : networkAffineMap width θ l hl Jx x.1 = networkAffineMap width θ l hl Jx y.1 := by
        rw [← heqx, ← heqy]
        exact hfxy
      let T := (networkAffineMap width θ l hl Jx).contLinear.toLinearMap
      have hnotinj : ¬ Function.Injective T.toMatrix'.mulVec := by
        intro hinj
        apply hxy
        apply Subtype.ext
        apply hinj
        rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
        have hlin_x : T x.1 + networkAffineMap width θ l hl Jx 0 =
            networkAffineMap width θ l hl Jx x.1 :=
          (congrFun (networkAffineMap width θ l hl Jx).decomp x.1).symm
        have hlin_y : T y.1 + networkAffineMap width θ l hl Jx 0 =
            networkAffineMap width θ l hl Jx y.1 :=
          (congrFun (networkAffineMap width θ l hl Jx).decomp y.1).symm
        exact add_right_cancel (hlin_x.trans (haff.trans hlin_y.symm))
      have hne : T.toMatrix'.rank ≠ Fintype.card (Fin (width 0)) := fun heq ↦
        hnotinj ((Matrix.rank_eq_card_iff_mulVec_injective _).mp heq)
      have hle : T.toMatrix'.rank ≤ width 0 := by
        simpa using Matrix.rank_le_width T.toMatrix'
      rw [Fintype.card_fin] at hne
      exact Nat.lt_of_le_of_ne hle hne
  · right
    push Not at hsame
    rcases hsame with ⟨z, hxz, hznot⟩
    let Jz := globalCodeword (reluSpec width) θ l hl z.1
    have hJne : Jx ≠ Jz := by
      intro heq
      apply hznot
      rw [mem_globalCodewordSet_iff]
      exact ⟨z.2, heq.symm⟩
    rw [mem_overlapDecomposition_iff]
    refine ⟨x, rfl, ?_⟩
    rw [isOverlapPoint_iff_exists_ne]
    refine ⟨Jx, Jz, hJne, ⟨x, ?_, rfl⟩, ⟨z, ?_, ?_⟩⟩
    · change x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M Jx
      rw [mem_globalCodewordSet_iff]; exact ⟨x.2, rfl⟩
    · change z.1 ∈ globalCodewordSet (reluSpec width) θ l hl M Jz
      rw [mem_globalCodewordSet_iff]; exact ⟨z.2, rfl⟩
    · exact (mem_fiberClass_iff.mp hxz).symm

/-- Disjoint-union form of repaired Theorem B.2 (`main.tex:489-492` repaired): intersecting
`rankDecomposition` with `nonSingletonFiberPartition` (excluding singleton low-rank fibers as well
as using ambient `width 0`) yields an exact disjoint union
`nonSingletonFiberPartition f = (R_ns \ O) ∪ O`. -/
theorem two_sources_partition_repaired {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) :
    let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
      fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
    let G : ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J}
    let R_ns := nonSingletonFiberPartition f ∩ rankDecomposition width θ l hl M (width 0)
    let O := overlapDecomposition f G
    nonSingletonFiberPartition f = (R_ns \ O) ∪ O ∧ Disjoint (R_ns \ O) O := by
  intro f G R_ns O
  constructor
  · ext S
    constructor
    · intro hS
      by_cases hSO : S ∈ O
      · exact Or.inr hSO
      · have h2 := two_sources_repaired width θ l hl M hS
        rcases h2 with hR | hO
        · exact Or.inl ⟨⟨hS, hR⟩, hSO⟩
        · exact absurd hO hSO
    · rintro (⟨⟨hS, _⟩, _⟩ | hO)
      · exact hS
      · rw [mem_overlapDecomposition_iff] at hO
        rcases hO with ⟨x, rfl, hx⟩
        rw [isOverlapPoint_iff_exists_ne] at hx
        rcases hx with ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
        have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J₁ := hy₁
        have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J₂ := hy₂
        rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
        have hyne : y₁ ≠ y₂ := by
          rintro rfl
          exact hne (hy₁'.2.symm.trans hy₂'.2)
        rw [mem_nonSingletonFiberPartition_iff]
        rcases eq_or_ne x y₁ with rfl | hxy₁
        · exact ⟨x, y₂, hyne, rfl, hy₂eq.symm⟩
        · exact ⟨x, y₁, hxy₁, rfl, hy₁eq.symm⟩
  · exact disjoint_sdiff_self_left

/-- Equivalence relation on `M` generated by the disjoint rank-and-overlap partition
`(R_ns \ O) ∪ O`. -/
def rankOverlapSetoid {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) : Setoid M :=
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
  let G : ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
    fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J}
  let R_ns := nonSingletonFiberPartition f ∩ rankDecomposition width θ l hl M (width 0)
  let O := overlapDecomposition f G
  { r := fun x y ↦ x = y ∨ ∃ S ∈ (R_ns \ O) ∪ O, x ∈ S ∧ y ∈ S
    iseqv := by
      let r : M → M → Prop := fun x y ↦ x = y ∨ ∃ S ∈ (R_ns \ O) ∪ O, x ∈ S ∧ y ∈ S
      have hpart := (two_sources_partition_repaired width θ l hl M).1
      have hr_iff : ∀ x y : M, r x y ↔ (fiberSetoid f).r x y := by
        intro x y
        constructor
        · rintro (rfl | ⟨S, hS, hxS, hyS⟩)
          · rfl
          · rw [← hpart, mem_nonSingletonFiberPartition_iff] at hS
            rcases hS with ⟨z, _, _, rfl, _⟩
            exact (mem_fiberClass_iff.mp hxS).symm.trans (mem_fiberClass_iff.mp hyS)
        · intro hxy
          rcases eq_or_ne x y with rfl | hne
          · exact Or.inl rfl
          · right
            refine ⟨fiberClass f x, ?_, mem_fiberClass_iff.mpr rfl, mem_fiberClass_iff.mpr hxy⟩
            rw [← hpart, mem_nonSingletonFiberPartition_iff]
            exact ⟨x, y, hne, rfl, hxy⟩
      refine ⟨fun x ↦ (hr_iff x x).mpr rfl, fun h ↦ (hr_iff _ _).mpr ((hr_iff _ _).mp h).symm,
        fun h₁ h₂ ↦ (hr_iff _ _).mpr (((hr_iff _ _).mp h₁).trans ((hr_iff _ _).mp h₂))⟩ }

/-- Equivalence between `rankOverlapSetoid` and `fiberSetoid` for any prefix evaluation `Φ^l`. -/
theorem rankOverlapSetoid_eq_fiberSetoid {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) :
    rankOverlapSetoid width θ l hl M =
      fiberSetoid (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩) := by
  ext x y
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
  have hpart := (two_sources_partition_repaired width θ l hl M).1
  change (x = y ∨ ∃ S ∈ _, x ∈ S ∧ y ∈ S) ↔ f x = f y
  constructor
  · rintro (rfl | ⟨S, hS, hxS, hyS⟩)
    · rfl
    · rw [← hpart, mem_nonSingletonFiberPartition_iff] at hS
      rcases hS with ⟨z, _, _, rfl, _⟩
      exact (mem_fiberClass_iff.mp hxS).symm.trans (mem_fiberClass_iff.mp hyS)
  · intro hxy
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl rfl
    · right
      refine ⟨fiberClass f x, ?_, mem_fiberClass_iff.mpr rfl, mem_fiberClass_iff.mpr hxy⟩
      rw [← hpart, mem_nonSingletonFiberPartition_iff]
      exact ⟨x, y, hne, rfl, hxy⟩

section HomologyDecomp

universe u v

/-- Theorem 3.1 (`main.tex:212-215`, `\label{Homology decomp theorem}`): on a compact subset
`M ⊆ ℝ^{n₀}`, the singular homology groups `H_k(Φ^l(M); R)` are canonically isomorphic to the
quotient homology groups `H_k(M / rankOverlapSetoid ...; R)` determined by `R_Φ` and `O_Φ`. -/
def homology_determined_by_rank_and_overlap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    {M : Set (Fin (width 0) → ℝ)} (hM : IsCompact M)
    (C : Type u) [Category.{v} C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    ((singularHomologyFunctor.{0} C k).obj R).obj
        (TopCat.of (Set.range (fun x : M ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩))) ≅
      ((singularHomologyFunctor.{0} C k).obj R).obj
        (TopCat.of (Quotient (rankOverlapSetoid width θ l hl M))) := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  rw [rankOverlapSetoid_eq_fiberSetoid]
  exact homology_range_iso_quotient_of_compact
    ((continuous_evalPrefix width θ ⟨l, by omega⟩).comp continuous_subtype_val) C R k

end HomologyDecomp

end TwoSources

/-! ### 3. Proposition (`\label{Single layer overlaps}`, `main.tex:602-609`) -/

section SingleLayer

private theorem singleLayer_not_isOverlapPoint {L : ℕ} (width : Fin (L + 1) → ℕ)
    (hl : 1 ≤ L) (θ : (reluSpec width).Parameters) (M : Set (Fin (width 0) → ℝ))
    (x : M) :
    let f : M → Fin (width ⟨1, by omega⟩) → ℝ :=
      fun z ↦ (reluSpec width).evalPrefix θ z.1 ⟨1, by omega⟩
    let G : ((j : Fin 1) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {z : M | z.1 ∈ globalCodewordSet (reluSpec width) θ 1 hl M J}
    ¬ IsOverlapPoint f G x := by
  intro f G hx
  rw [isOverlapPoint_iff_exists_ne] at hx
  rcases hx with ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
  have hf12 : f y₁ = f y₂ := hy₁eq.trans hy₂eq.symm
  have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec width) θ 1 hl M J₁ := hy₁
  have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec width) θ 1 hl M J₂ := hy₂
  rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
  have hcode : globalCodeword (reluSpec width) θ 1 hl y₁.1 =
      globalCodeword (reluSpec width) θ 1 hl y₂.1 := by
    funext j
    fin_cases j
    funext r
    rw [globalCodeword_apply, globalCodeword_apply, localCodeword_apply, localCodeword_apply]
    exact congrArg (fun v : Fin (width ⟨1, by omega⟩) → ℝ ↦ codewordSign (v r)) hf12
  exact hne (hy₁'.2.symm.trans (hcode.trans hy₂'.2))

/-- Proposition (`\label{Single layer overlaps}`, `main.tex:602-609`): the overlap decomposition
`O_Φ` at layer `l = 1 ≤ L` is empty because every global codeword at layer `1` is determined by
the activation signs of `Φ^1`, so points with the same output share a codeword. -/
theorem singleLayer_overlapDecomposition_eq_empty {L : ℕ} (width : Fin (L + 1) → ℕ)
    (hl : 1 ≤ L) (θ : (reluSpec width).Parameters) (M : Set (Fin (width 0) → ℝ)) :
    let f : M → Fin (width ⟨1, by omega⟩) → ℝ :=
      fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨1, by omega⟩
    let G : ((j : Fin 1) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec width) θ 1 hl M J}
    overlapDecomposition f G = ∅ := by
  intro f G
  rw [Set.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_overlapDecomposition_iff] at hS
  rcases hS with ⟨x, _, hx⟩
  exact singleLayer_not_isOverlapPoint width hl θ M x hx

/-- Equivalence-relation form of `singleLayer_overlapDecomposition_eq_empty` (`main.tex:602-609`):
for `l = 1 ≤ L`, `overlapSetoid f G` reduces to equality on `M`. -/
theorem singleLayer_overlapSetoid_eq_bot {L : ℕ} (width : Fin (L + 1) → ℕ)
    (hl : 1 ≤ L) (θ : (reluSpec width).Parameters) (M : Set (Fin (width 0) → ℝ))
    (x y : M) :
    let f : M → Fin (width ⟨1, by omega⟩) → ℝ :=
      fun z ↦ (reluSpec width).evalPrefix θ z.1 ⟨1, by omega⟩
    let G : ((j : Fin 1) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {z : M | z.1 ∈ globalCodewordSet (reluSpec width) θ 1 hl M J}
    (overlapSetoid f G).r x y ↔ x = y := by
  intro f G
  rw [overlapSetoid_iff]
  constructor
  · rintro (rfl | ⟨_, hx⟩)
    · rfl
    · exact absurd hx (singleLayer_not_isOverlapPoint width hl θ M x)
  · rintro rfl
    exact Or.inl rfl

/-- Full-realization specialization of Proposition (`\label{Single layer overlaps}`,
`main.tex:602-609`) for a single-layer (`L = 1`) ReLU MLP: `overlapDecomposition` is empty. -/
theorem singleLayer_realize_overlapDecomposition_eq_empty (width : Fin 2 → ℕ)
    (θ : (reluSpec width).Parameters) (M : Set (Fin (width 0) → ℝ)) :
    let f : M → Fin (width (Fin.last 1)) → ℝ := fun x ↦ (reluSpec width).realize θ x.1
    let G : ((j : Fin 1) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {x : M | x.1 ∈ globalCodewordSet (reluSpec width) θ 1 le_rfl M J}
    overlapDecomposition f G = ∅ := by
  intro f G
  have hf : f = fun x : M ↦ (reluSpec width).evalPrefix θ x.1 ⟨1, by omega⟩ :=
    funext fun x ↦ MLPSpec.realize_def (reluSpec width) θ x.1
  rw [hf]
  exact singleLayer_overlapDecomposition_eq_empty width le_rfl θ M

/-- Equivalence-relation form of `singleLayer_realize_overlapDecomposition_eq_empty`
(`main.tex:602-609`): for `L = 1`, `overlapSetoid` for `(reluSpec width).realize θ` reduces to
equality on `M`. -/
theorem singleLayer_realize_overlapSetoid_eq_bot (width : Fin 2 → ℕ)
    (θ : (reluSpec width).Parameters) (M : Set (Fin (width 0) → ℝ)) (x y : M) :
    let f : M → Fin (width (Fin.last 1)) → ℝ := fun z ↦ (reluSpec width).realize θ z.1
    let G : ((j : Fin 1) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
      fun J ↦ {z : M | z.1 ∈ globalCodewordSet (reluSpec width) θ 1 le_rfl M J}
    (overlapSetoid f G).r x y ↔ x = y := by
  intro f G
  have hf : f = fun z : M ↦ (reluSpec width).evalPrefix θ z.1 ⟨1, by omega⟩ :=
    funext fun z ↦ MLPSpec.realize_def (reluSpec width) θ z.1
  rw [hf]
  exact singleLayer_overlapSetoid_eq_bot width le_rfl θ M x y

end SingleLayer

/-! ### 4. Proposition C.1 (`\label{proof:loc_affine}`) -/

section LocalAffineFailure

/-- Layer-width specification `[1, 2, 1]` for the tent function `x ↦ 2 - |x|`, written in `· + 1`
form so `Fin (tentWidth i)` has canonical `0` instances for every `i`. -/
abbrev tentWidth : Fin 3 → ℕ :=
  fun i ↦ (if i.val = 1 then 1 else 0) + 1

/-- Parameters implementing the piecewise-affine tent `x ↦ 2 - max 0 x - max 0 (-x)`. -/
def tentParams : (reluSpec tentWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(1 : ℝ)], ![-1]], ![0, 0])
  | ⟨1, _⟩ => (Matrix.of ![![(-1 : ℝ), -1]], ![2])

private theorem tent_evalPrefix_one (x : Fin 1 → ℝ) :
    (reluSpec tentWidth).evalPrefix tentParams x 1 = ![max 0 (x 0), max 0 (-(x 0))] := by
  have hact0 : (reluSpec tentWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt tentWidth 0 (by decide)
  change (reluSpec tentWidth).evalPrefix tentParams x (0 : Fin 2).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;> simp [tentParams, tentWidth, Matrix.mulVec, dotProduct]

private theorem tent_realize_apply (x : Fin 1 → ℝ) :
    (reluSpec tentWidth).realize tentParams x 0 = 2 - max 0 (x 0) - max 0 (-(x 0)) := by
  rw [MLPSpec.realize_succ]
  have h1 : (reluSpec tentWidth).evalPrefix tentParams x 1 =
      ![max 0 (x 0), max 0 (-(x 0))] :=
    tent_evalPrefix_one x
  change ((tentParams 1).1 *ᵥ
    (reluSpec tentWidth).evalPrefix tentParams x 1 + (tentParams 1).2) 0 = _
  rw [h1]
  simp [tentParams]
  ring

private theorem tent_evalPrefix_one_apply (x : Fin 1 → ℝ) {k : Fin 3} (hk : k.val = 1)
    (r : Fin (tentWidth k)) :
    (reluSpec tentWidth).evalPrefix tentParams x k r =
      if r.val = 0 then max 0 (x 0) else max 0 (-(x 0)) := by
  cases k with
  | mk v hv =>
    simp only at hk
    subst hk
    have h1 := tent_evalPrefix_one x
    fin_cases r <;> simp [h1]

private theorem tent_evalPrefix_two_apply (x : Fin 1 → ℝ) {k : Fin 3} (hk : k.val = 2)
    (r : Fin (tentWidth k)) :
    (reluSpec tentWidth).evalPrefix tentParams x k r = 2 - max 0 (x 0) - max 0 (-(x 0)) := by
  cases k with
  | mk v hv =>
    simp only at hk
    subst hk
    have hr : r = 0 := by
      ext
      have hlt : r.val < 1 := r.isLt
      simp only [Fin.val_zero]
      omega
    subst hr
    have heq : (⟨2, hv⟩ : Fin 3) = Fin.last 2 := rfl
    rw [heq, ← MLPSpec.realize_def (reluSpec tentWidth) tentParams x]
    exact tent_realize_apply x

/-- Proposition C.1 (`main.tex:615-630`, `\label{proof:loc_affine}`): a single local layer
codeword region `L^l_J` can contain points belonging to different global codeword regions on which
the network applies distinct affine maps. -/
theorem local_layer_non_constant_affine :
    ∃ (L : ℕ) (width : Fin (L + 1) → ℕ) (θ : (reluSpec width).Parameters)
      (Jloc : Fin (width (Fin.last L)) → Bool) (x y : Fin (width 0) → ℝ),
      x ∈ localCodewordSet (reluSpec width) θ (Fin.last L)
        {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1} Jloc ∧
      y ∈ localCodewordSet (reluSpec width) θ (Fin.last L)
        {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1} Jloc ∧
      networkAffineMap width θ L le_rfl (globalCodeword (reluSpec width) θ L le_rfl x) ≠
        networkAffineMap width θ L le_rfl (globalCodeword (reluSpec width) θ L le_rfl y) := by
  let xneg : Fin 1 → ℝ := fun _ ↦ -(1 / 2)
  let xpos : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let xneg' : Fin 1 → ℝ := fun _ ↦ -1
  let xpos' : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨2, tentWidth, tentParams, fun _ ↦ true, xneg, xpos, ?_, ?_, ?_⟩
  · rw [mem_localCodewordSet_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num [xneg], funext fun r ↦ ?_⟩
    fin_cases r
    rw [localCodeword_apply, tent_evalPrefix_two_apply xneg rfl]
    norm_num [xneg]
  · rw [mem_localCodewordSet_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num [xpos], funext fun r ↦ ?_⟩
    fin_cases r
    rw [localCodeword_apply, tent_evalPrefix_two_apply xpos rfl]
    norm_num [xpos]
  · intro heq
    let Jneg := globalCodeword (reluSpec tentWidth) tentParams 2 le_rfl xneg
    let Jpos := globalCodeword (reluSpec tentWidth) tentParams 2 le_rfl xpos
    have hxneg' : xneg' ∈ globalCodewordSet (reluSpec tentWidth) tentParams 2 le_rfl univ Jneg := by
      rw [mem_globalCodewordSet_iff]
      refine ⟨mem_univ _, funext fun j ↦ funext fun r ↦ ?_⟩
      fin_cases j
      · dsimp only [Jneg]
        rw [globalCodeword_apply, globalCodeword_apply, localCodeword_apply, localCodeword_apply,
          tent_evalPrefix_one_apply xneg' rfl, tent_evalPrefix_one_apply xneg rfl]
        fin_cases r <;> simp only [one_ne_zero, ↓reduceIte, Fin.isValue, xneg', xneg]
        · norm_num
        · norm_num
          rw [codewordSign_eq_true.mpr (by norm_num), codewordSign_eq_true.mpr (by norm_num)]
      · fin_cases r
        dsimp only [Jneg]
        rw [globalCodeword_apply, globalCodeword_apply, localCodeword_apply, localCodeword_apply,
          tent_evalPrefix_two_apply xneg' rfl, tent_evalPrefix_two_apply xneg rfl]
        norm_num [xneg', xneg]
        rw [codewordSign_eq_true.mpr (by norm_num), codewordSign_eq_true.mpr (by norm_num)]
    have hxpos' : xpos' ∈ globalCodewordSet (reluSpec tentWidth) tentParams 2 le_rfl univ Jpos := by
      rw [mem_globalCodewordSet_iff]
      refine ⟨mem_univ _, funext fun j ↦ funext fun r ↦ ?_⟩
      fin_cases j
      · dsimp only [Jpos]
        rw [globalCodeword_apply, globalCodeword_apply, localCodeword_apply, localCodeword_apply,
          tent_evalPrefix_one_apply xpos' rfl, tent_evalPrefix_one_apply xpos rfl]
        fin_cases r <;> simp only [one_ne_zero, ↓reduceIte, Fin.isValue, xpos', xpos]
        · norm_num
          rw [codewordSign_eq_true.mpr (by norm_num), codewordSign_eq_true.mpr (by norm_num)]
        · norm_num
      · fin_cases r
        dsimp only [Jpos]
        rw [globalCodeword_apply, globalCodeword_apply, localCodeword_apply, localCodeword_apply,
          tent_evalPrefix_two_apply xpos' rfl, tent_evalPrefix_two_apply xpos rfl]
        norm_num [xpos', xpos]
        rw [codewordSign_eq_true.mpr (by norm_num), codewordSign_eq_true.mpr (by norm_num)]
    have hxn_self :
        xneg ∈ globalCodewordSet (reluSpec tentWidth) tentParams 2 le_rfl univ Jneg := by
      rw [mem_globalCodewordSet_iff]; exact ⟨mem_univ _, rfl⟩
    have hxp_self :
        xpos ∈ globalCodewordSet (reluSpec tentWidth) tentParams 2 le_rfl univ Jpos := by
      rw [mem_globalCodewordSet_iff]; exact ⟨mem_univ _, rfl⟩
    have hAn1 := evalPrefix_eq_networkAffineMap tentWidth tentParams 2 le_rfl Jneg hxn_self
    have hAn2 := evalPrefix_eq_networkAffineMap tentWidth tentParams 2 le_rfl Jneg hxneg'
    have hAp1 := evalPrefix_eq_networkAffineMap tentWidth tentParams 2 le_rfl Jpos hxp_self
    have hAp2 := evalPrefix_eq_networkAffineMap tentWidth tentParams 2 le_rfl Jpos hxpos'
    have hdiff : xpos' - xpos = xneg - xneg' := by
      ext i; fin_cases i; norm_num [xpos', xpos, xneg, xneg']
    let Aneg := networkAffineMap tentWidth tentParams 2 le_rfl Jneg
    let Apos := networkAffineMap tentWidth tentParams 2 le_rfl Jpos
    have heq' : Aneg = Apos := heq
    have hlin0 : (Apos xpos' - Apos xpos) 0 = (Apos xneg - Apos xneg') 0 := by
      have hvec : Aneg xpos' - Aneg xpos = Aneg xneg - Aneg xneg' := by
        have hdecomp : ∀ u v : Fin 1 → ℝ, Aneg u - Aneg v = Aneg.contLinear (u - v) := by
          intro u v
          have hdu := congrFun Aneg.decomp u
          have hdv := congrFun Aneg.decomp v
          change Aneg u = Aneg.contLinear u + Aneg 0 at hdu
          change Aneg v = Aneg.contLinear v + Aneg 0 at hdv
          rw [hdu, hdv, add_sub_add_right_eq_sub, ← map_sub]
        rw [hdecomp, hdecomp, hdiff]
      exact heq' ▸ congrFun hvec 0
    have h1' : Apos xneg 0 = 3 / 2 := by
      have h1 := congrFun hAn1 0
      rw [tent_evalPrefix_two_apply xneg rfl] at h1
      change _ = Aneg xneg 0 at h1
      rw [heq'] at h1
      norm_num [xneg] at h1
      exact h1.symm
    have h2' : Apos xneg' 0 = 1 := by
      have h2 := congrFun hAn2 0
      rw [tent_evalPrefix_two_apply xneg' rfl] at h2
      change _ = Aneg xneg' 0 at h2
      rw [heq'] at h2
      norm_num [xneg'] at h2
      exact h2.symm
    have h3' : Apos xpos 0 = 3 / 2 := by
      have h3 := congrFun hAp1 0
      rw [tent_evalPrefix_two_apply xpos rfl] at h3
      norm_num [xpos] at h3
      exact h3.symm
    have h4' : Apos xpos' 0 = 1 := by
      have h4 := congrFun hAp2 0
      rw [tent_evalPrefix_two_apply xpos' rfl] at h4
      norm_num [xpos'] at h4
      exact h4.symm
    simp only [Pi.sub_apply, h1', h2', h3', h4'] at hlin0
    norm_num at hlin0

end LocalAffineFailure

/-! ### 5. Section 3.1 LP Feasibility, Algorithm 1 Union-Find, and Standing Non-Vacuity -/

section LPAndAlgorithm1

/-- Feasibility equivalence for the Section 3.1 linear program (`main.tex:193-201`):
for regions `P₁, P₂` contained in global codeword cells `G^l_{J₁}` and `G^l_{J₂}` (`l ≤ L`) and
any `p ∈ P₁`, solving the affine feasibility constraint `Φ^l_{J₂}(x) = Φ^l_{J₁}(p)` over `x ∈ P₂`
is equivalent to membership `Φ^l(p) ∈ Φ^l '' P₂`. -/
theorem lp_feasibility_iff_mem_image {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J₁ J₂ : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {P₂ : Set (Fin (width 0) → ℝ)}
    (hP₂ : P₂ ⊆ globalCodewordSet (reluSpec width) θ l hl univ J₂)
    {p : Fin (width 0) → ℝ} (hp : p ∈ globalCodewordSet (reluSpec width) θ l hl univ J₁) :
    ({x ∈ P₂ | networkAffineMap width θ l hl J₂ x =
        networkAffineMap width θ l hl J₁ p}).Nonempty ↔
      (reluSpec width).evalPrefix θ p ⟨l, by omega⟩ ∈
        (fun y ↦ (reluSpec width).evalPrefix θ y ⟨l, by omega⟩) '' P₂ := by
  have hp_eq := evalPrefix_eq_networkAffineMap width θ l hl J₁ hp
  constructor
  · rintro ⟨x, hx, haff⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [evalPrefix_eq_networkAffineMap width θ l hl J₂ (hP₂ hx), hp_eq, haff]
  · rintro ⟨x, hx, heq⟩
    dsimp only at heq
    refine ⟨x, hx, ?_⟩
    rw [← evalPrefix_eq_networkAffineMap width θ l hl J₂ (hP₂ hx), ← hp_eq, heq]

/-- H-representation feasibility form (`main.tex:193-201`): when
`P₂ = hPolyhedron A₂ b₂ ∩ M` lies inside `G^l_{J₂}`, the LP constraints `A₂ *ᵥ x ≤ b₂`, `x ∈ M`,
`Φ^l_{J₂}(x) = Φ^l_{J₁}(p)` are feasible if and only if `Φ^l(p) ∈ Φ^l '' P₂`. -/
theorem lp_feasibility_hPolyhedron_iff {L m : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J₁ J₂ : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (A₂ : Matrix (Fin m) (Fin (width 0)) ℝ) (b₂ : Fin m → ℝ)
    (M : Set (Fin (width 0) → ℝ))
    (hP₂ : hPolyhedron A₂ b₂ ∩ M ⊆ globalCodewordSet (reluSpec width) θ l hl univ J₂)
    {p : Fin (width 0) → ℝ} (hp : p ∈ globalCodewordSet (reluSpec width) θ l hl univ J₁) :
    ({x | A₂ *ᵥ x ≤ b₂ ∧ x ∈ M ∧
        networkAffineMap width θ l hl J₂ x = networkAffineMap width θ l hl J₁ p}).Nonempty ↔
      (reluSpec width).evalPrefix θ p ⟨l, by omega⟩ ∈
        (fun y ↦ (reluSpec width).evalPrefix θ y ⟨l, by omega⟩) '' (hPolyhedron A₂ b₂ ∩ M) := by
  have hiff := lp_feasibility_iff_mem_image width θ l hl J₁ J₂ hP₂ hp
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨x, hAx, hxM, haff⟩
    exact ⟨x, ⟨hAx, hxM⟩, haff⟩
  · rintro ⟨x, ⟨hAx, hxM⟩, haff⟩
    exact ⟨x, hAx, hxM, haff⟩

/-- Exact pointwise cross-polyhedron overlap pair relation generated by inspecting pairs of
distinct regions `P_i ≠ P_j` and retaining points `(y, z) ∈ P_i × P_j` with `f y = f z`. -/
def algOneExactPair {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (y z : X) : Prop :=
  ∃ i j : ι, i ≠ j ∧ y ∈ G i ∧ z ∈ G j ∧ f y = f z

theorem algOneExactPair_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (y z : X) :
    algOneExactPair f G y z =
      (∃ i j : ι, i ≠ j ∧ y ∈ G i ∧ z ∈ G j ∧ f y = f z) := by rfl

/-- Exactness of Union-Find (`Relation.EqvGen`, modeling `UF(O)` in Algorithm 1,
`\label{alg:linprog}`, `main.tex:749-768`, line `765`) on `algOneExactPair`: over any
covering family `G`, the equivalence closure of exact cross-region overlap pairs equals
`overlapSetoid f G`. -/
theorem algOneExactPair_eqvGen_eq_overlapSetoid {X Y ι : Type*}
    (f : X → Y) (G : ι → Set X) (hcov : (⋃ i, G i) = Set.univ) (x y : X) :
    Relation.EqvGen (algOneExactPair f G) x y ↔ (overlapSetoid f G).r x y := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨i, j, hij, ha, hb, hfab⟩
      rw [overlapSetoid_iff]
      right
      refine ⟨hfab, (isOverlapPoint_iff_exists_ne f G a).mpr ?_⟩
      exact ⟨i, j, hij, ⟨a, ha, rfl⟩, ⟨b, hb, hfab.symm⟩⟩
    | refl a => exact (overlapSetoid f G).refl a
    | symm _ _ _ ih => exact (overlapSetoid f G).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (overlapSetoid f G).trans ih₁ ih₂
  · intro h
    rw [overlapSetoid_iff] at h
    rcases h with rfl | ⟨hxy, hov⟩
    · exact Relation.EqvGen.refl _
    · rw [isOverlapPoint_iff_exists_ne] at hov
      rcases hov with ⟨i₁, i₂, hne, ⟨z₁, hz₁, hfz₁⟩, ⟨z₂, hz₂, hfz₂⟩⟩
      have hx_mem : x ∈ ⋃ i, G i := hcov.symm ▸ mem_univ x
      have hy_mem : y ∈ ⋃ i, G i := hcov.symm ▸ mem_univ y
      obtain ⟨ix, hix⟩ := mem_iUnion.mp hx_mem
      obtain ⟨iy, hiy⟩ := mem_iUnion.mp hy_mem
      have hz12 : Relation.EqvGen (algOneExactPair f G) z₁ z₂ :=
        Relation.EqvGen.rel z₁ z₂ ⟨i₁, i₂, hne, hz₁, hz₂, hfz₁.trans hfz₂.symm⟩
      have hxz1 : Relation.EqvGen (algOneExactPair f G) x z₁ := by
        by_cases hxi₁ : ix = i₁
        · have hz1x : algOneExactPair f G x z₂ :=
            ⟨ix, i₂, hxi₁ ▸ hne, hix, hz₂, hfz₂.symm⟩
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hz1x) hz12.symm
        · exact Relation.EqvGen.rel x z₁ ⟨ix, i₁, hxi₁, hix, hz₁, hfz₁.symm⟩
      have hz1y : Relation.EqvGen (algOneExactPair f G) z₁ y := by
        by_cases hyi₁ : iy = i₁
        · have hz2y : algOneExactPair f G z₂ y :=
            ⟨i₂, iy, (hyi₁ ▸ hne).symm, hz₂, hiy, hfz₂.trans hxy⟩
          exact Relation.EqvGen.trans _ _ _ hz12 (Relation.EqvGen.rel _ _ hz2y)
        · exact Relation.EqvGen.rel z₁ y ⟨i₁, iy, fun h ↦ hyi₁ h.symm, hz₁, hiy, hfz₁.trans hxy⟩
      exact Relation.EqvGen.trans _ _ _ hxz1 hz1y

/-- Literal Cartesian-product pair relation `B_y × B_z` emitted per region pair `(P_i, P_j)` in
Algorithm 1 (`main.tex:763`, `\label{alg:linprog}`). -/
def algOneCartesian {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (y z : X) : Prop :=
  ∃ i j : ι, i ≠ j ∧ y ∈ G i ∧ z ∈ G j ∧ (∃ z' ∈ G j, f y = f z') ∧ (∃ y' ∈ G i, f y' = f z)

theorem algOneCartesian_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (y z : X) :
    algOneCartesian f G y z =
      (∃ i j : ι, i ≠ j ∧ y ∈ G i ∧ z ∈ G j ∧
        (∃ z' ∈ G j, f y = f z') ∧ (∃ y' ∈ G i, f y' = f z)) := by rfl

/-- Sound containment for Algorithm 1 (`main.tex:763-765`, `\label{alg:linprog}`): every overlap
equivalence pair `(x, y)` in `overlapSetoid f G` is identified by the Union-Find closure of
`algOneCartesian`. -/
theorem overlapSetoid_le_algOneCartesian_eqvGen {X Y ι : Type*}
    (f : X → Y) (G : ι → Set X) (hcov : (⋃ i, G i) = Set.univ) (x y : X)
    (hxy : (overlapSetoid f G).r x y) :
    Relation.EqvGen (algOneCartesian f G) x y := by
  have heqv := (algOneExactPair_eqvGen_eq_overlapSetoid f G hcov x y).mpr hxy
  clear hxy
  induction heqv with
  | rel a b hab =>
    rcases hab with ⟨i, j, hij, ha, hb, hfab⟩
    exact Relation.EqvGen.rel a b ⟨i, j, hij, ha, hb, ⟨b, hb, hfab⟩, ⟨a, ha, hfab⟩⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Witness (`main.tex:763`) that adding the full Cartesian product `B_y × B_z` can identify
points `y, z` with `f y ≠ f z`, making `Relation.EqvGen (algOneCartesian f G)` strictly coarser
than `overlapSetoid f G`. -/
theorem algOneCartesian_strictly_coarser_witness :
    let f : ℝ → ℝ := fun x ↦ |x|
    let G : Bool → Set ℝ := fun b ↦ if b then Set.Ioi 0 else Set.Iic 0
    Relation.EqvGen (algOneCartesian f G) (-1) 2 ∧ ¬ (overlapSetoid f G).r (-1) 2 := by
  intro f G
  constructor
  · refine Relation.EqvGen.rel (-1) 2 ⟨false, true, by decide, ?_, ?_, ?_, ?_⟩
    · simp [G]
    · simp [G]
    · refine ⟨1, by simp [G], ?_⟩; simp [f]
    · refine ⟨-2, by simp [G], ?_⟩; simp [f]
  · rw [overlapSetoid_iff]
    rintro (h | ⟨hfeq, _⟩)
    · norm_num at h
    · norm_num [f] at hfeq

/-- Non-vacuity witness confirming that a compact 1-manifold with boundary `M = [-1, 1]`, a ReLU
MLP, and an affine hyperplane arrangement in general position (`IsGeneralPosition`) exist jointly
without contradiction. -/
theorem standing_hypotheses_nonvacuous :
    let M : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let H : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ affineHyperplane ![1] (if i = 0 then 0 else 1)
    IsCompact M ∧
      Nonempty (M ≃ₜ Set.Icc (-1 : ℝ) 1) ∧
      (let _ : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
       IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-1 : ℝ) 1)) ∧
      IsGeneralPosition H := by
  intro M H
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  refine ⟨?_, ⟨?_⟩, inferInstance, ?_⟩
  · have heq : M = (fun t : ℝ ↦ fun _ ↦ t) '' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp only [M, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [heq]; exact isCompact_Icc.image (by fun_prop)
  · exact
      { toFun := fun x ↦ ⟨x.1 0, x.2⟩
        invFun := fun t ↦ ⟨fun _ ↦ t.1, t.2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun t ↦ Subtype.ext rfl
        continuous_toFun := (continuous_apply 0).comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  · rw [isGeneralPosition_def]
    intro s
    constructor
    · intro hs
      have hsub : s = ∅ ∨ s = {0} ∨ s = {1} := by
        have h1 : s.card ≤ 1 := hs
        rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨a, ha⟩
        fin_cases a
        · exact Finset.subset_singleton_iff.mp ha |>.imp id Or.inl
        · rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
      rcases hsub with rfl | rfl | rfl
      · refine ⟨0, by simp, ?_⟩
        have hv : vectorSpan ℝ (⋂ i ∈ (∅ : Finset (Fin 2)), H i) = ⊤ := by
          rw [eq_top_iff]
          intro v _
          rw [vectorSpan_def]
          exact Submodule.subset_span ⟨v, by simp, 0, by simp, by simp⟩
        rw [hv, finrank_top]
        simp
      · refine ⟨fun _ ↦ 0, ?_, ?_⟩
        · simp [H]
        · have heq : (⋂ i ∈ ({0} : Finset (Fin 2)), H i) = {fun _ ↦ (0 : ℝ)} := by
            ext x
            simp only [Finset.mem_singleton, iInter_iInter_eq_left, H, ↓reduceIte,
              mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
              one_mul, mem_singleton_iff]
            exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
          rw [heq]
          simp [vectorSpan_singleton]
      · refine ⟨fun _ ↦ 1, ?_, ?_⟩
        · simp [H]
        · have heq : (⋂ i ∈ ({1} : Finset (Fin 2)), H i) = {fun _ ↦ (1 : ℝ)} := by
            ext x
            simp only [Finset.mem_singleton, iInter_iInter_eq_left, H,
              (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mem_affineHyperplane_iff, dotProduct,
              Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, mem_singleton_iff]
            exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
          rw [heq]
          simp [vectorSpan_singleton]
    · intro hs
      have h0 : (0 : Fin 2) ∈ s := by
        by_contra hn
        have : s ⊆ {1} := fun i hi ↦ by fin_cases i <;> simp_all
        have := Finset.card_le_card this
        simp at this; omega
      have h1 : (1 : Fin 2) ∈ s := by
        by_contra hn
        have : s ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
        have := Finset.card_le_card this
        simp at this; omega
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hx
      have hx0 := hx 0 h0
      have hx1 := hx 1 h1
      simp only [H, mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
        one_mul, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hx0 hx1
      linarith

end LPAndAlgorithm1

end Papers.arxiv_2502_01360
