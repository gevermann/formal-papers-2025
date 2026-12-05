module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.FilterBasis

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Filter $\pi$-Bases, the Filter $\pi$-Property, and Paradigmatic Examples

This module formalizes Definition 1.1 and the paradigmatic examples from Section 1 of Tomasz
Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*,
`arXiv:2508.21242v1`:

1. **Finite-rank projections, $\mathcal{F}$-$\pi$-bases, and the $\mathcal{F}$-$\pi$-property**
   (`IsFiniteRankProjection`, `IsFilterPiBasis`, `HasFilterPiProperty`, `IsPiBasis`,
   `HasPiProperty`), together with filter monotonicity, continuous linear equivalence invariance,
   finite-dimensional witnesses, and automatic separability (`IsFilterPiBasis.separableSpace`,
   `HasFilterPiProperty.separableSpace`) over separable nontrivially normed fields.
2. **Paradigmatic examples**: spaces admitting an $\mathcal{F}$-basis with continuous coordinate
   functionals (`isFilterPiBasis_partialSumCLM_of_isFilterBasis`,
   `hasFilterPiProperty_of_isFilterBasis`,
   `hasFilterPiProperty_of_isFilterBasis_of_isAnalytic`), spaces with a `SchauderBasis`
   (`hasPiProperty_of_schauderBasis`), and spaces admitting a finite-dimensional decomposition
   (`IsFDD`, `IsFDD.isPiBasis_partialSumCLM`, `IsFDD.hasPiProperty_of_continuous`).

## Main declarations

- `Papers.arxiv_2508_21242.IsFiniteRankProjection`,
  `Papers.arxiv_2508_21242.IsFilterPiBasis`,
  `Papers.arxiv_2508_21242.HasFilterPiProperty`,
  `Papers.arxiv_2508_21242.IsPiBasis`,
  `Papers.arxiv_2508_21242.HasPiProperty`: finite-rank continuous projections, filter
  $\pi$-bases, and the filter and classical $\pi$-properties.
- `Papers.arxiv_2508_21242.IsFilterPiBasis.separableSpace`,
  `Papers.arxiv_2508_21242.HasFilterPiProperty.separableSpace`: automatic separability of
  spaces with a proper-filter $\pi$-basis.
- `Papers.arxiv_2508_21242.hasFilterPiProperty_of_isFilterBasis`,
  `Papers.arxiv_2508_21242.hasFilterPiProperty_of_isFilterBasis_of_isAnalytic`,
  `Papers.arxiv_2508_21242.hasPiProperty_of_schauderBasis`,
  `Papers.arxiv_2508_21242.IsFDD`,
  `Papers.arxiv_2508_21242.IsFDD.hasPiProperty_of_continuous`: filter-basis, Schauder-basis,
  and FDD examples.

## Source correspondence

- `Filter_pi_bases.tex`, Definition 1.1 (`\label{maindef}`, lines 124–133):
  `IsFiniteRankProjection`, `IsFilterPiBasis`, `HasFilterPiProperty`, `IsPiBasis`,
  `HasPiProperty`, `isPiBasis_iff_atTop`, `hasPiProperty_iff_atTop`,
  `IsFilterPiBasis.separableSpace`, `HasFilterPiProperty.separableSpace`.
- `Filter_pi_bases.tex`, Section 1 examples (lines 116, 134–152):
  `isFiniteRankProjection_partialSumCLM_of_isFilterBasis`,
  `isFilterPiBasis_partialSumCLM_of_isFilterBasis`, `hasFilterPiProperty_of_isFilterBasis`,
  `hasFilterPiProperty_of_isFilterBasis_of_isAnalytic`, `hasPiProperty_of_schauderBasis`,
  `IsFDD`, `IsFDD.isPiBasis_partialSumCLM`, `IsFDD.hasPiProperty_of_continuous`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace NormedSpace
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Finite-rank projections, filter $\pi$-bases, and the filter $\pi$-property -/

section BasicDefs

variable {𝕜 : Type*} [DivisionRing 𝕜]

section Topological

variable {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- A continuous linear endomorphism `P : X →L[𝕜] X` is a *finite-rank projection* if it is
idempotent (`P * P = P`) and its range is finite-dimensional over `𝕜`. -/
def IsFiniteRankProjection (P : X →L[𝕜] X) : Prop :=
  IsIdempotentElem P ∧ FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))

lemma isFiniteRankProjection_def (P : X →L[𝕜] X) :
    IsFiniteRankProjection P =
      (IsIdempotentElem P ∧ FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X))) := rfl

@[simp, grind =]
lemma isFiniteRankProjection_iff {P : X →L[𝕜] X} :
    IsFiniteRankProjection P ↔
      IsIdempotentElem P ∧ FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := Iff.rfl

/-- Every finite-rank projection is idempotent. -/
lemma IsFiniteRankProjection.isIdempotentElem {P : X →L[𝕜] X}
    (hP : IsFiniteRankProjection P) : IsIdempotentElem P := hP.1

/-- The range of a finite-rank projection is finite-dimensional. -/
lemma IsFiniteRankProjection.finiteDimensional_range {P : X →L[𝕜] X}
    (hP : IsFiniteRankProjection P) :
    FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := hP.2

/-- Pointwise idempotence `P (P x) = P x` of a finite-rank projection. -/
lemma IsFiniteRankProjection.apply_idem {P : X →L[𝕜] X}
    (hP : IsFiniteRankProjection P) (x : X) : P (P x) = P x :=
  DFunLike.congr_fun hP.1 x

/-- Every vector in the range of an idempotent operator is fixed by it. -/
lemma IsFiniteRankProjection.apply_of_mem_range {P : X →L[𝕜] X}
    (hP : IsFiniteRankProjection P) {x : X} (hx : x ∈ LinearMap.range (P : X →ₗ[𝕜] X)) :
    P x = x := by
  rcases hx with ⟨y, rfl⟩
  exact hP.apply_idem y

/-- The zero continuous linear endomorphism is a finite-rank projection. -/
theorem IsFiniteRankProjection.zero : IsFiniteRankProjection (0 : X →L[𝕜] X) := by
  refine ⟨IsIdempotentElem.zero, ?_⟩
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

/-- On a finite-dimensional space, the identity operator is a finite-rank projection. -/
theorem IsFiniteRankProjection.id_of_finiteDimensional [FiniteDimensional 𝕜 X] :
    IsFiniteRankProjection (ContinuousLinearMap.id 𝕜 X) := by
  refine ⟨IsIdempotentElem.one, ?_⟩
  rw [ContinuousLinearMap.coe_id, LinearMap.range_id]
  infer_instance

/-- Conjugating a finite-rank projection by a continuous linear equivalence yields a finite-rank
projection. -/
theorem IsFiniteRankProjection.conj {P : X →L[𝕜] X} (hP : IsFiniteRankProjection P)
    (e : X ≃L[𝕜] Y) :
    IsFiniteRankProjection ((e : X →L[𝕜] Y).comp (P.comp (e.symm : Y →L[𝕜] X))) := by
  have hidem : IsIdempotentElem ((e : X →L[𝕜] Y).comp (P.comp (e.symm : Y →L[𝕜] X))) := by
    ext y
    change e (P (e.symm (e (P (e.symm y))))) = e (P (e.symm y))
    rw [e.symm_apply_apply, hP.apply_idem]
  refine ⟨hidem, ?_⟩
  have hrange : LinearMap.range
      (((e : X →L[𝕜] Y).comp (P.comp (e.symm : Y →L[𝕜] X))) : Y →ₗ[𝕜] Y) =
      (LinearMap.range (P : X →ₗ[𝕜] X)).map (e : X →ₗ[𝕜] Y) := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe,
      Function.comp_apply, Submodule.mem_map]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨P (e.symm z), ⟨e.symm z, rfl⟩, hz⟩,
      fun ⟨w, ⟨x, hx⟩, hw⟩ ↦ ⟨e x, by simpa [hx] using hw⟩⟩
  rw [hrange]
  have := hP.2
  exact Module.Finite.map (LinearMap.range (P : X →ₗ[𝕜] X)) (e : X →ₗ[𝕜] Y)

end Topological

section SeminormedBasis

variable {X Y : Type*} [SeminormedAddCommGroup X] [Module 𝕜 X]
  [SeminormedAddCommGroup Y] [Module 𝕜 Y]

/-- A sequence of continuous linear endomorphisms `P : ℕ → X →L[𝕜] X` is an *`F`-$\pi$-basis* of
`X` along `F : Filter ℕ` if every `P n` is a finite-rank projection and `‖P n x - x‖ → 0` along
`F` for all `x : X`. -/
def IsFilterPiBasis (F : Filter ℕ) (P : ℕ → X →L[𝕜] X) : Prop :=
  (∀ n : ℕ, IsFiniteRankProjection (P n)) ∧
    ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ ‖P n x - x‖) F (𝓝 0)

lemma isFilterPiBasis_def (F : Filter ℕ) (P : ℕ → X →L[𝕜] X) :
    IsFilterPiBasis F P =
      ((∀ n : ℕ, IsFiniteRankProjection (P n)) ∧
        ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ ‖P n x - x‖) F (𝓝 0)) := rfl

@[simp, grind =]
lemma isFilterPiBasis_iff {F : Filter ℕ} {P : ℕ → X →L[𝕜] X} :
    IsFilterPiBasis F P ↔
      (∀ n : ℕ, IsFiniteRankProjection (P n)) ∧
        ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ ‖P n x - x‖) F (𝓝 0) := Iff.rfl

/-- Characterization of `IsFilterPiBasis` via strong-operator filter convergence `P n x → x`. -/
theorem isFilterPiBasis_iff_tendsto {F : Filter ℕ} {P : ℕ → X →L[𝕜] X} :
    IsFilterPiBasis F P ↔
      (∀ n : ℕ, IsFiniteRankProjection (P n)) ∧
        ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ P n x) F (𝓝 x) := by
  rw [isFilterPiBasis_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ tendsto_iff_norm_sub_tendsto_zero.symm

/-- Each term of an `F`-$\pi$-basis is a finite-rank projection. -/
lemma IsFilterPiBasis.isFiniteRankProjection {F : Filter ℕ} {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis F P) (n : ℕ) : IsFiniteRankProjection (P n) := hP.1 n

/-- Norm-error convergence `‖P n x - x‖ → 0` along `F` for an `F`-$\pi$-basis. -/
lemma IsFilterPiBasis.tendsto_norm_sub {F : Filter ℕ} {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis F P) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ ‖P n x - x‖) F (𝓝 0) := hP.2 x

/-- Pointwise convergence `P n x → x` along `F` for an `F`-$\pi$-basis. -/
lemma IsFilterPiBasis.tendsto {F : Filter ℕ} {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis F P) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ P n x) F (𝓝 x) :=
  (isFilterPiBasis_iff_tendsto.mp hP).2 x

/-- Filter monotonicity: any `G`-$\pi$-basis remains an `F`-$\pi$-basis for every finer filter
`F ≤ G`. -/
theorem IsFilterPiBasis.mono {F G : Filter ℕ} {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis G P) (hFG : F ≤ G) : IsFilterPiBasis F P :=
  ⟨hP.1, fun x ↦ (hP.2 x).mono_left hFG⟩

/-- Conjugating an `F`-$\pi$-basis of `X` by a continuous linear equivalence `e : X ≃L[𝕜] Y`
produces an `F`-$\pi$-basis of `Y`. -/
theorem IsFilterPiBasis.map {F : Filter ℕ} {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis F P) (e : X ≃L[𝕜] Y) :
    IsFilterPiBasis F (fun n : ℕ ↦ (e : X →L[𝕜] Y).comp ((P n).comp (e.symm : Y →L[𝕜] X))) := by
  refine isFilterPiBasis_iff_tendsto.mpr ⟨fun n ↦ (hP.1 n).conj e, fun y ↦ ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply] using e.continuous.continuousAt.tendsto.comp (hP.tendsto (e.symm y))

/-- A classical *$\pi$-basis* of `X` is an `Filter.cofinite`-$\pi$-basis (convergence along the
Fréchet filter of cofinite subsets of `ℕ`). -/
abbrev IsPiBasis (P : ℕ → X →L[𝕜] X) : Prop := IsFilterPiBasis Filter.cofinite P

/-- On `ℕ`, `IsPiBasis` coincides with `IsFilterPiBasis Filter.atTop`. -/
theorem isPiBasis_iff_atTop {P : ℕ → X →L[𝕜] X} :
    IsPiBasis (𝕜 := 𝕜) P ↔ IsFilterPiBasis (𝕜 := 𝕜) Filter.atTop P := by
  rw [IsPiBasis, Nat.cofinite_eq_atTop]

end SeminormedBasis

variable (𝕜) in
/-- A seminormed `𝕜`-module `X` has the *`F`-$\pi$-property* (`HasFilterPiProperty 𝕜 F X`) if it
admits an `F`-$\pi$-basis. -/
def HasFilterPiProperty (F : Filter ℕ) (X : Type*) [SeminormedAddCommGroup X] [Module 𝕜 X] : Prop :=
  ∃ P : ℕ → X →L[𝕜] X, IsFilterPiBasis F P

lemma hasFilterPiProperty_def {X : Type*} [SeminormedAddCommGroup X] [Module 𝕜 X] (F : Filter ℕ) :
    HasFilterPiProperty 𝕜 F X = (∃ P : ℕ → X →L[𝕜] X, IsFilterPiBasis F P) := rfl

@[simp, grind =]
lemma hasFilterPiProperty_iff {X : Type*} [SeminormedAddCommGroup X] [Module 𝕜 X] {F : Filter ℕ} :
    HasFilterPiProperty 𝕜 F X ↔ ∃ P : ℕ → X →L[𝕜] X, IsFilterPiBasis F P := Iff.rfl

/-- Filter monotonicity of `HasFilterPiProperty`: if `X` has the `G`-$\pi$-property and `F ≤ G`,
then `X` has the `F`-$\pi$-property. -/
theorem HasFilterPiProperty.mono {X : Type*} [SeminormedAddCommGroup X] [Module 𝕜 X]
    {F G : Filter ℕ} (h : HasFilterPiProperty 𝕜 G X) (hFG : F ≤ G) :
    HasFilterPiProperty 𝕜 F X :=
  let ⟨P, hP⟩ := h; ⟨P, hP.mono hFG⟩

/-- Every finite-dimensional seminormed space has the `F`-$\pi$-property along any filter `F`,
witnessed by the constant sequence of identity operators. -/
theorem HasFilterPiProperty.of_finiteDimensional (F : Filter ℕ) (X : Type*)
    [SeminormedAddCommGroup X] [Module 𝕜 X] [FiniteDimensional 𝕜 X] :
    HasFilterPiProperty 𝕜 F X :=
  ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 X, fun _ ↦ IsFiniteRankProjection.id_of_finiteDimensional,
    fun _ ↦ by simpa only [ContinuousLinearMap.id_apply, sub_self, norm_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)))⟩

variable (𝕜) in
/-- A seminormed `𝕜`-module `X` has the classical *$\pi$-property* (`HasPiProperty 𝕜 X`) if it has
the `Filter.cofinite`-$\pi$-property. -/
abbrev HasPiProperty (X : Type*) [SeminormedAddCommGroup X] [Module 𝕜 X] : Prop :=
  HasFilterPiProperty 𝕜 Filter.cofinite X

/-- On `ℕ`, `HasPiProperty` coincides with `HasFilterPiProperty 𝕜 Filter.atTop`. -/
theorem hasPiProperty_iff_atTop {X : Type*} [SeminormedAddCommGroup X] [Module 𝕜 X] :
    HasPiProperty 𝕜 X ↔ HasFilterPiProperty 𝕜 Filter.atTop X := by
  rw [HasPiProperty, Nat.cofinite_eq_atTop]

/-- Continuous linear equivalences preserve `HasFilterPiProperty`. -/
theorem hasFilterPiProperty_iff_of_continuousLinearEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    {F : Filter ℕ} (e : X ≃L[𝕜] Y) :
    HasFilterPiProperty 𝕜 F X ↔ HasFilterPiProperty 𝕜 F Y :=
  ⟨fun ⟨_, hP⟩ ↦ ⟨_, hP.map e⟩, fun ⟨_, hQ⟩ ↦ ⟨_, hQ.map e.symm⟩⟩

end BasicDefs

/-! ### Automatic separability and paradigmatic examples ($\mathcal{F}$-bases and FDDs) -/

section Separability

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace.SeparableSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any normed space over a separable nontrivially normed field admitting an `F`-$\pi$-basis along
a proper filter `F` (`[F.NeBot]`) is separable. -/
theorem IsFilterPiBasis.separableSpace {F : Filter ℕ} [F.NeBot] {P : ℕ → X →L[𝕜] X}
    (hP : IsFilterPiBasis F P) : TopologicalSpace.SeparableSpace X := by
  let R : ℕ → Submodule 𝕜 X := fun n ↦ LinearMap.range (P n : X →ₗ[𝕜] X)
  have hR_fin : ∀ n : ℕ, FiniteDimensional 𝕜 (R n) := fun n ↦ (hP.1 n).2
  let b : ∀ n : ℕ, Module.Basis (Fin (Module.finrank 𝕜 (R n))) 𝕜 (R n) :=
    fun n ↦ Module.finBasis 𝕜 (R n)
  let f : ∀ n : ℕ, (Fin (Module.finrank 𝕜 (R n)) → 𝕜) → X :=
    fun n c ↦ ∑ i : Fin (Module.finrank 𝕜 (R n)), c i • ((b n i : R n) : X)
  have hf_cont : ∀ n : ℕ, Continuous (f n) := fun n ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  choose D hDc hDd using
    fun n : ℕ ↦ TopologicalSpace.exists_countable_dense (Fin (Module.finrank 𝕜 (R n)) → 𝕜)
  let S : Set X := ⋃ n : ℕ, f n '' D n
  refine ⟨⟨S, Set.countable_iUnion fun n ↦ (hDc n).image (f n), fun x ↦ ?_⟩⟩
  refine isClosed_closure.mem_of_tendsto (hP.tendsto x) (Filter.Eventually.of_forall fun n ↦ ?_)
  let y : R n := ⟨P n x, ⟨x, rfl⟩⟩
  have hy : P n x = f n (fun i ↦ (b n).repr y i) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, f] using
      (congrArg Subtype.val ((b n).sum_repr y)).symm
  rw [hy]
  exact closure_mono (Set.subset_iUnion (fun m ↦ f m '' D m) n)
    (image_closure_subset_closure_image (hf_cont n)
      ⟨fun i ↦ (b n).repr y i, (hDd n).closure_eq ▸ trivial, rfl⟩)

/-- Any normed space over a separable nontrivially normed field having `HasFilterPiProperty 𝕜 F X`
for a proper filter `F` is separable. -/
theorem HasFilterPiProperty.separableSpace {F : Filter ℕ} [F.NeBot]
    (h : HasFilterPiProperty 𝕜 F X) : TopologicalSpace.SeparableSpace X :=
  let ⟨_, hP⟩ := h; hP.separableSpace

end Separability

section FilterBasisBridges

/-- For a free filter `F`, each continuous partial sum operator `hu.partialSumCLM hcont n` of an
`F`-basis `u` is a finite-rank projection. -/
theorem isFiniteRankProjection_partialSumCLM_of_isFilterBasis
    {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) (n : ℕ) :
    IsFiniteRankProjection (hu.partialSumCLM hcont n) :=
  ⟨hu.isIdempotentElem_partialSumCLM hF hcont n,
    hu.finiteDimensional_range_partialSumCLM hF hcont n⟩

/-- The partial sum projections `hu.partialSumCLM hcont` of a free-filter basis with continuous
coordinate functionals form an `F`-$\pi$-basis. -/
theorem isFilterPiBasis_partialSumCLM_of_isFilterBasis
    {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [ContinuousSMul 𝕜 X] {F : Filter ℕ} {u : ℕ → X}
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    IsFilterPiBasis F (hu.partialSumCLM hcont) := by
  refine ⟨isFiniteRankProjection_partialSumCLM_of_isFilterBasis hu hF hcont, fun x ↦ ?_⟩
  have hrem : (fun n : ℕ ↦ ‖hu.partialSumCLM hcont n x - x‖) =
      fun n : ℕ ↦ ‖hu.remainderCLM hcont n x‖ := by
    ext n; rw [hu.remainderCLM_apply hcont n x, norm_sub_rev]
  rw [hrem]
  simpa only [norm_zero] using (hu.tendsto_remainderCLM hcont x).norm

/-- Every space admitting a free-filter basis with continuous coordinate functionals has the
`F`-$\pi$-property. -/
theorem hasFilterPiProperty_of_isFilterBasis
    {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [ContinuousSMul 𝕜 X] {F : Filter ℕ} {u : ℕ → X}
    (hu : IsFilterBasis (𝕜 := 𝕜) F u) (hF : F.IsFree)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    HasFilterPiProperty 𝕜 F X :=
  ⟨hu.partialSumCLM hcont, isFilterPiBasis_partialSumCLM_of_isFilterBasis hu hF hcont⟩

/-- Every Banach space over `ℝ` or `ℂ` admitting an `F`-basis for a free analytic filter `F`
automatically has the `F`-$\pi$-property (without assuming coordinate continuity). -/
theorem hasFilterPiProperty_of_isFilterBasis_of_isAnalytic
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {F : Filter ℕ} {u : ℕ → X} (hu : IsFilterBasis (𝕜 := 𝕜) F u)
    (hF : F.IsFree) (hAn : F.IsAnalytic) :
    HasFilterPiProperty 𝕜 F X :=
  hasFilterPiProperty_of_isFilterBasis hu hF (hu.continuous_coordLinear_of_isAnalytic hF hAn)

/-- Every normed space admitting a classical `SchauderBasis` has the $\pi$-property. -/
theorem hasPiProperty_of_schauderBasis {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) :
    HasPiProperty 𝕜 X :=
  hasPiProperty_iff_atTop.mpr
    (hasFilterPiProperty_of_isFilterBasis b.isFilterBasis Filter.isFree_atTop
      b.continuous_coordLinear_isFilterBasis)

end FilterBasisBridges

section FDD

/-- A sequence of subspaces `G : ℕ → Submodule 𝕜 X` is a *finite-dimensional decomposition* (FDD)
of `X` if each `G n` is finite-dimensional and every `x : X` admits a unique sequence `y : ℕ → X`
with `y n ∈ G n` for all `n` whose partial sums `∑ n ∈ Finset.range N, y n` converge to `x`. -/
def IsFDD {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
    (G : ℕ → Submodule 𝕜 X) : Prop :=
  (∀ n : ℕ, FiniteDimensional 𝕜 (G n)) ∧
    ∀ x : X, ∃! y : ℕ → X,
      (∀ n : ℕ, y n ∈ G n) ∧
        Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, y n) Filter.atTop (𝓝 x)

lemma isFDD_def {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
    (G : ℕ → Submodule 𝕜 X) :
    IsFDD G =
      ((∀ n : ℕ, FiniteDimensional 𝕜 (G n)) ∧
        ∀ x : X, ∃! y : ℕ → X,
          (∀ n : ℕ, y n ∈ G n) ∧
            Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, y n) Filter.atTop (𝓝 x)) := rfl

@[simp, grind =]
lemma isFDD_iff {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
    {G : ℕ → Submodule 𝕜 X} :
    IsFDD G ↔
      (∀ n : ℕ, FiniteDimensional 𝕜 (G n)) ∧
        ∀ x : X, ∃! y : ℕ → X,
          (∀ n : ℕ, y n ∈ G n) ∧
            Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, y n) Filter.atTop (𝓝 x) := Iff.rfl

namespace IsFDD

section SubmoduleSum

variable {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]

private def fddSumSubmodule (G : ℕ → Submodule 𝕜 X) : ℕ → Submodule 𝕜 X
  | 0 => ⊥
  | N + 1 => fddSumSubmodule G N ⊔ G N

private lemma finiteDimensional_fddSumSubmodule {G : ℕ → Submodule 𝕜 X}
    (hG : ∀ n : ℕ, FiniteDimensional 𝕜 (G n)) :
    ∀ N : ℕ, FiniteDimensional 𝕜 (fddSumSubmodule G N)
  | 0 => by
      dsimp only [fddSumSubmodule]
      exact Module.Finite.iff_fg.mpr Submodule.fg_bot
  | N + 1 => by
      dsimp only [fddSumSubmodule]
      exact Module.Finite.iff_fg.mpr
        ((Module.Finite.iff_fg.mp (finiteDimensional_fddSumSubmodule hG N)).sup
          (Module.Finite.iff_fg.mp (hG N)))

private lemma le_fddSumSubmodule_of_lt (G : ℕ → Submodule 𝕜 X) {N n : ℕ} (hn : n < N) :
    G n ≤ fddSumSubmodule G N := by
  induction N with
  | zero => omega
  | succ N ih =>
    dsimp only [fddSumSubmodule]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (ih hlt).trans le_sup_left
    · exact le_sup_right

end SubmoduleSum

section Algebraic

variable {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  {G : ℕ → Submodule 𝕜 X}

/-- Every summand `G n` of an FDD is finite-dimensional. -/
lemma finiteDimensional (hG : IsFDD G) (n : ℕ) : FiniteDimensional 𝕜 (G n) := hG.1 n

/-- The unique decomposing sequence `y : ℕ → X` associated with `x : X` in an FDD `G`. -/
noncomputable def coordFun (hG : IsFDD G) (x : X) : ℕ → X :=
  Classical.choose (hG.2 x).exists

lemma coordFun_mem (hG : IsFDD G) (x : X) (n : ℕ) : hG.coordFun x n ∈ G n :=
  (Classical.choose_spec (hG.2 x).exists).1 n

lemma coordFun_tendsto (hG : IsFDD G) (x : X) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, hG.coordFun x n) Filter.atTop (𝓝 x) :=
  (Classical.choose_spec (hG.2 x).exists).2

lemma coordFun_unique (hG : IsFDD G) {x : X} {y : ℕ → X}
    (hy_mem : ∀ n : ℕ, y n ∈ G n)
    (hy_tendsto : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, y n) Filter.atTop (𝓝 x)) :
    y = hG.coordFun x :=
  (hG.2 x).unique ⟨hy_mem, hy_tendsto⟩ ⟨hG.coordFun_mem x, hG.coordFun_tendsto x⟩

lemma coordFun_of_mem (hG : IsFDD G) {j : ℕ} {v : X} (hv : v ∈ G j) (n : ℕ) :
    hG.coordFun v n = if n = j then v else 0 := by
  let y : ℕ → X := fun m ↦ if m = j then v else 0
  have hy_mem : ∀ m : ℕ, y m ∈ G m := fun m ↦ by
    by_cases hm : m = j
    · subst hm; simpa [y] using hv
    · simp [y, hm]
  have hev : ∀ᶠ N : ℕ in Filter.atTop, ∑ m ∈ Finset.range N, y m = v := by
    refine Filter.eventually_atTop.mpr ⟨j + 1, fun N hN ↦ ?_⟩
    simp only [y, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left_iff, not_lt]
    omega
  exact (congrFun (hG.coordFun_unique hy_mem
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))) n).symm

lemma coordFun_add [ContinuousAdd X] (hG : IsFDD G) (x z : X) :
    hG.coordFun (x + z) = hG.coordFun x + hG.coordFun z := by
  refine (hG.coordFun_unique (fun n ↦ Submodule.add_mem _ (hG.coordFun_mem x n)
    (hG.coordFun_mem z n)) ?_).symm
  simpa only [Pi.add_apply, Finset.sum_add_distrib] using
    (hG.coordFun_tendsto x).add (hG.coordFun_tendsto z)

lemma coordFun_smul [ContinuousConstSMul 𝕜 X] (hG : IsFDD G) (c : 𝕜) (x : X) :
    hG.coordFun (c • x) = c • hG.coordFun x := by
  refine (hG.coordFun_unique (fun n ↦ Submodule.smul_mem _ c (hG.coordFun_mem x n)) ?_).symm
  simpa only [Pi.smul_apply, Finset.smul_sum] using (hG.coordFun_tendsto x).const_smul c

/-- The `n`-th linear coordinate projection `X →ₗ[𝕜] X` onto `G n` associated with an FDD. -/
noncomputable def coordLinear [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hG : IsFDD G) (n : ℕ) : X →ₗ[𝕜] X where
  toFun x := hG.coordFun x n
  map_add' x z := congrFun (hG.coordFun_add x z) n
  map_smul' c x := congrFun (hG.coordFun_smul c x) n

@[simp, grind =]
lemma coordLinear_apply [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (hG : IsFDD G) (n : ℕ) (x : X) :
    hG.coordLinear n x = hG.coordFun x n := rfl

end Algebraic

section Projections

variable {𝕜 X : Type*} [DivisionRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [ContinuousConstSMul 𝕜 X] {G : ℕ → Submodule 𝕜 X}

/-- The `n`-th continuous coordinate projection `X →L[𝕜] X` of an FDD with continuous coordinate
maps. -/
noncomputable def coordCLM (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) (n : ℕ) : X →L[𝕜] X :=
  ⟨hG.coordLinear n, hcont n⟩

@[simp, grind =]
lemma coordCLM_apply (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) (n : ℕ) (x : X) :
    hG.coordCLM hcont n x = hG.coordLinear n x := rfl

/-- The `N`-th partial-sum projection `∑ n ∈ Finset.range N, hG.coordCLM hcont n` of an FDD. -/
noncomputable def partialSumCLM (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) (N : ℕ) : X →L[𝕜] X :=
  ∑ n ∈ Finset.range N, hG.coordCLM hcont n

@[simp, grind =]
lemma partialSumCLM_apply (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) (N : ℕ) (x : X) :
    hG.partialSumCLM hcont N x = ∑ n ∈ Finset.range N, hG.coordCLM hcont n x :=
  sum_apply (Finset.range N) (fun n ↦ hG.coordCLM hcont n) x

/-- Every partial-sum operator `hG.partialSumCLM hcont N` of an FDD with continuous coordinate maps
is a finite-rank projection. -/
theorem isFiniteRankProjection_partialSumCLM (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) (N : ℕ) :
    IsFiniteRankProjection (hG.partialSumCLM hcont N) := by
  refine ⟨?_, ?_⟩
  · ext x
    change hG.partialSumCLM hcont N (hG.partialSumCLM hcont N x) = hG.partialSumCLM hcont N x
    simp only [partialSumCLM_apply, coordCLM_apply, coordLinear_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hterm : ∀ n ∈ Finset.range N,
        hG.coordFun (hG.coordFun x n) m = if m = n then hG.coordFun x n else 0 :=
      fun n _ ↦ hG.coordFun_of_mem (hG.coordFun_mem x n) m
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hm]
  · have hle : LinearMap.range (hG.partialSumCLM hcont N : X →ₗ[𝕜] X) ≤ fddSumSubmodule G N := by
      rintro _ ⟨x, rfl⟩
      rw [ContinuousLinearMap.coe_coe, partialSumCLM_apply]
      exact Submodule.sum_mem _ fun n hn ↦
        le_fddSumSubmodule_of_lt G (Finset.mem_range.mp hn) (hG.coordFun_mem x n)
    have := finiteDimensional_fddSumSubmodule hG.1 N
    exact Submodule.finiteDimensional_of_le hle

/-- The partial-sum projections of an FDD with continuous coordinate maps form a classical
$\pi$-basis. -/
theorem isPiBasis_partialSumCLM (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) :
    IsPiBasis (hG.partialSumCLM hcont) := by
  rw [isPiBasis_iff_atTop, isFilterPiBasis_iff_tendsto]
  refine ⟨hG.isFiniteRankProjection_partialSumCLM hcont, fun x ↦ ?_⟩
  simpa only [partialSumCLM_apply, coordCLM_apply, coordLinear_apply] using hG.coordFun_tendsto x

/-- Any seminormed space admitting an FDD with continuous coordinate maps has the classical
$\pi$-property. -/
theorem hasPiProperty_of_continuous (hG : IsFDD G)
    (hcont : ∀ n : ℕ, Continuous (hG.coordLinear n)) :
    HasPiProperty 𝕜 X :=
  ⟨hG.partialSumCLM hcont, hG.isPiBasis_partialSumCLM hcont⟩

end Projections

end IsFDD

end FDD

end Papers.arxiv_2508_21242
