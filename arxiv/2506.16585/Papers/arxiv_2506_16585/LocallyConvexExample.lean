module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585,
https://arxiv.org/abs/2506.16585. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2506_16585.RightExact

/-!
# Topological Duals of Quotients of Hausdorff Locally Convex Spaces

This module establishes exactness of the transposed topological-dual sequence for a closed subspace
`M` of a Hausdorff locally convex space `E` over `𝕜 ∈ {ℝ, ℂ}` and constructs the weak* locally
convex isomorphism `WeakDual 𝕜 (E ⧸ M) ≃L[𝕜] weakDualOrthogonal 𝕜 M`, together with the
real-vs-complex characterization of continuous additive homomorphisms `E →ₜ+ 𝕜` and non-degenerate
`ℝ × ℝ` and `ℂ × ℂ` witnesses.

## Main declarations

All declarations below reside in `Papers.arxiv_2506_16585`:

* `strongDualToContinuousAddMonoidHom`, `injective_toContinuousAddMonoidHom`,
  `mem_range_toContinuousAddMonoidHom_iff`, `strongDualRealEquivContinuousAddMonoidHom`,
  `surjective_toContinuousAddMonoidHom_real`: relationship between the topological dual
  `StrongDual 𝕜 E` and the additive group `E →ₜ+ 𝕜` of continuous additive homomorphisms over `ℝ`
  and over general `[RCLike 𝕜]`.
* `complexConj_not_mem_range_strongDual`: witness showing that `ℂ` satisfies all standing
  hypotheses of Example 3.5 while complex conjugation belongs to `ℂ →ₜ+ ℂ` and not to the range
  of `StrongDual ℂ ℂ`.
* `t2Space_quotient_of_isClosed`, `locallyConvexSpace_quotient`, `isStrictMap_mkQL`,
  `exact_subtypeL_mkQL`, `surjective_mkQL`: quotient Hausdorff locally convex structure on
  `E ⧸ M`, strictness of `M.mkQL`, and exactness of `M →[subtypeL] E →[mkQL] E ⧸ M → 0`.
* `isDiagramExact_precomp_subtypeL_mkQL`, `isExact_precompAddHom_subtypeL_mkQL`,
  `isExact_precompAddHom_subtypeL_mkQL_forall`, `injective_precomp_mkQL`,
  `exact_precomp_mkQL_subtypeL`: contravariant additive-Hom exactness via right-exactness of
  strict surjections and deduced exactness of
  `0 → StrongDual 𝕜 (E ⧸ M) →[π^t] StrongDual 𝕜 E →[i^t] StrongDual 𝕜 M` over `[RCLike 𝕜]`.
* `strongDualOrthogonal`, `weakDualOrthogonal`, `ker_precomp_subtypeL_eq_strongDualOrthogonal`,
  `range_precomp_mkQL_eq_strongDualOrthogonal`, `strongDualQuotientEquivOrthogonal`: orthogonal
  submodule `M^⊥`, kernel/range identifications, and algebraic isomorphism
  `StrongDual 𝕜 (E ⧸ M) ≃ₗ[𝕜] strongDualOrthogonal 𝕜 M`.
* `instIsScalarTowerWeakDual`, `t2Space_weakDual_quotient`, `t2Space_weakDualOrthogonal`,
  `isClosed_weakDualOrthogonal`, `locallyConvexSpace_weakDual_quotient`,
  `locallyConvexSpace_weakDualOrthogonal`, `weakDualQuotientEquivOrthogonal`: scoped scalar-tower
  instance on `WeakDual`, Hausdorff locally convex weak* topology properties, and the topological
  linear isomorphism `WeakDual 𝕜 (E ⧸ M) ≃L[𝕜] weakDualOrthogonal 𝕜 M`.
* `example35_real_prod_witness` and `example35_complex_prod_witness`: non-degenerate
  intended-domain witnesses on `ℝ × ℝ` and `ℂ × ℂ` for
  `M = LinearMap.ker (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).toLinearMap`.

## Source correspondence

Formalizes Section 3, `\label{Example3.5}` (lines 601–628) of `arXiv:2506.16585` (2025-06-19,
`Article-Dinamerico.tex`):
* Claim `E' = Hom(E, 𝕜)` (lines 603–605): over `ℝ` (`strongDualRealEquivContinuousAddMonoidHom`,
  `surjective_toContinuousAddMonoidHom_real`), general characterization
  (`mem_range_toContinuousAddMonoidHom_iff`), and `ℂ` discrepancy
  (`complexConj_not_mem_range_strongDual`).
* Quotient locally convex Hausdorff structure and strictness of `π` (lines 605–609):
  `t2Space_quotient_of_isClosed`, `locallyConvexSpace_quotient`, `isStrictMap_mkQL`,
  `exact_subtypeL_mkQL`, `surjective_mkQL`.
* Dual transpose exactness via `\label{Theorem3.4}` (lines 609–618):
  `isDiagramExact_precomp_subtypeL_mkQL`, `isExact_precompAddHom_subtypeL_mkQL`,
  `isExact_precompAddHom_subtypeL_mkQL_forall`, `injective_precomp_mkQL`,
  `exact_precomp_mkQL_subtypeL`.
* Orthogonal `M^⊥` and vector space isomorphism (lines 618–624):
  `strongDualOrthogonal`, `ker_precomp_subtypeL_eq_strongDualOrthogonal`,
  `range_precomp_mkQL_eq_strongDualOrthogonal`, `strongDualQuotientEquivOrthogonal`.
* Weak* locally convex space isomorphism (lines 624–627):
  `t2Space_weakDual_quotient`, `t2Space_weakDualOrthogonal`, `isClosed_weakDualOrthogonal`,
  `locallyConvexSpace_weakDual_quotient`, `locallyConvexSpace_weakDualOrthogonal`,
  `weakDualQuotientEquivOrthogonal`.

## Formalization Notes

* Section 3, lines 604–605 states that for a Hausdorff locally convex space
  `E` over `𝕜` (`ℝ` or `ℂ`), one has `E' = Hom(E, 𝕜)` where `Hom(E, 𝕜)` denotes continuous
  additive group homomorphisms. Over `𝕜 = ℝ` this holds
  (`surjective_toContinuousAddMonoidHom_real`), since every continuous additive homomorphism
  between real topological vector spaces is `ℝ`-linear. Over `𝕜 = ℂ`, continuity and additivity
  yield only `ℝ`-linearity, not `ℂ`-linearity (`mem_range_toContinuousAddMonoidHom_iff`); for
  `E = ℂ`, complex conjugation `Complex.conjCLE` lies in `ℂ →ₜ+ ℂ` but outside `StrongDual ℂ ℂ`
  (`complexConj_not_mem_range_strongDual`). The remaining conclusions of Example 3.5 nevertheless
  hold over both `ℝ` and `ℂ`, because the continuous additive lift `(E ⧸ M) →ₜ+ 𝕜` supplied by
  Theorem 3.4 inherits `𝕜`-linearity from `φ ∈ StrongDual 𝕜 E` via the surjectivity and
  `𝕜`-linearity of `M.mkQL`.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

/-! ### Topological dual vs continuous additive homomorphisms and the `ℂ` erratum -/

section DualVsAddHom

/-- The canonical additive embedding sending a continuous `𝕜`-linear functional `ψ : StrongDual 𝕜 E`
to its underlying continuous additive homomorphism `E →ₜ+ 𝕜`. -/
@[expose]
def strongDualToContinuousAddMonoidHom (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    StrongDual 𝕜 E →+ (E →ₜ+ 𝕜) where
  toFun ψ := (ψ : E →ₜ+ 𝕜)
  map_zero' := ContinuousLinearMap.toContinuousAddMonoidHom_zero
  map_add' f g := ContinuousLinearMap.toContinuousAddMonoidHom_add f g

lemma strongDualToContinuousAddMonoidHom_def (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    ⇑(strongDualToContinuousAddMonoidHom 𝕜 E) = fun ψ : StrongDual 𝕜 E ↦ (ψ : E →ₜ+ 𝕜) :=
  rfl

@[simp, grind =]
lemma strongDualToContinuousAddMonoidHom_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (ψ : StrongDual 𝕜 E) (x : E) :
    strongDualToContinuousAddMonoidHom 𝕜 E ψ x = ψ x :=
  rfl

/-- The embedding `StrongDual 𝕜 E →+ (E →ₜ+ 𝕜)` is injective. -/
theorem injective_toContinuousAddMonoidHom (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    Function.Injective (strongDualToContinuousAddMonoidHom 𝕜 E) :=
  ContinuousLinearMap.toContinuousAddMonoidHom_injective

/-- A continuous additive homomorphism `φ : E →ₜ+ 𝕜` belongs to the range of `StrongDual 𝕜 E` if
and only if it is `𝕜`-homogeneous. -/
theorem mem_range_toContinuousAddMonoidHom_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (φ : E →ₜ+ 𝕜) :
    φ ∈ (strongDualToContinuousAddMonoidHom 𝕜 E).range ↔
      ∀ (c : 𝕜) (x : E), φ (c • x) = c * φ x := by
  constructor
  · rintro ⟨ψ, rfl⟩ c x
    exact ψ.map_smul c x
  · intro hsmul
    refine ⟨{ toLinearMap := { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
              cont := φ.continuous }, ?_⟩
    ext x
    rfl

/-- Over `ℝ`, the topological dual `StrongDual ℝ E` is additively isomorphic to the group
`E →ₜ+ ℝ` of continuous additive homomorphisms. -/
@[expose]
noncomputable def strongDualRealEquivContinuousAddMonoidHom (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] :
    StrongDual ℝ E ≃+ (E →ₜ+ ℝ) where
  toFun ψ := strongDualToContinuousAddMonoidHom ℝ E ψ
  invFun φ := φ.toAddMonoidHom.toRealLinearMap φ.continuous
  left_inv ψ := by
    ext x
    rfl
  right_inv φ := by
    ext x
    rfl
  map_add' f g := map_add (strongDualToContinuousAddMonoidHom ℝ E) f g

lemma strongDualRealEquivContinuousAddMonoidHom_def (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] :
    ⇑(strongDualRealEquivContinuousAddMonoidHom E) =
      strongDualToContinuousAddMonoidHom ℝ E :=
  rfl

@[simp, grind =]
lemma strongDualRealEquivContinuousAddMonoidHom_apply {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (ψ : StrongDual ℝ E) (x : E) :
    strongDualRealEquivContinuousAddMonoidHom E ψ x = ψ x :=
  rfl

@[simp, grind =]
lemma strongDualRealEquivContinuousAddMonoidHom_symm_apply {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (φ : E →ₜ+ ℝ) (x : E) :
    (strongDualRealEquivContinuousAddMonoidHom E).symm φ x = φ x :=
  rfl

/-- Over `ℝ`, the embedding `StrongDual ℝ E →+ (E →ₜ+ ℝ)` is surjective. -/
theorem surjective_toContinuousAddMonoidHom_real (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] :
    Function.Surjective (strongDualToContinuousAddMonoidHom ℝ E) :=
  (strongDualRealEquivContinuousAddMonoidHom E).surjective

/-- Counterexample to the claim `E' = Hom(E, 𝕜)` for `𝕜 = ℂ`: on the Hausdorff locally convex
`ℂ`-space `ℂ`, complex conjugation `Complex.conjCLE` defines a continuous additive homomorphism
`ℂ →ₜ+ ℂ` that does not lie in the image of `StrongDual ℂ ℂ`. -/
theorem complexConj_not_mem_range_strongDual :
    ∀ ψ : StrongDual ℂ ℂ,
      strongDualToContinuousAddMonoidHom ℂ ℂ ψ ≠ (Complex.conjCLE : ℂ →ₜ+ ℂ) := by
  intro ψ hψ
  have h1 : ψ 1 = (1 : ℂ) := by
    have hcongr1 := DFunLike.congr_fun hψ 1
    simpa using hcongr1
  have hi : ψ Complex.I = -Complex.I := by
    have hcongrI := DFunLike.congr_fun hψ Complex.I
    simpa using hcongrI
  have hlin : ψ Complex.I = Complex.I := by
    calc
      ψ Complex.I = ψ (Complex.I • (1 : ℂ)) := by simp
      _ = Complex.I * ψ 1 := ψ.map_smul Complex.I 1
      _ = Complex.I := by rw [h1, mul_one]
  have hneq : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  exact hneq (hlin.symm.trans hi)

/-- Standing-hypothesis witness for `complexConj_not_mem_range_strongDual`: `E = ℂ` over `𝕜 = ℂ`
with closed submodule `M = ⊥` satisfies all hypotheses of Example 3.5 (`T2Space ℂ`,
`IsTopologicalAddGroup ℂ`, `ContinuousSMul ℂ ℂ`, `LocallyConvexSpace ℝ ℂ`, and
`IsClosed ((⊥ : Submodule ℂ ℂ) : Set ℂ)`), yet `Complex.conjCLE : ℂ →ₜ+ ℂ` is not in the range
of `StrongDual ℂ ℂ`. -/
theorem complexConj_counterexample_witness :
    T2Space ℂ ∧ IsTopologicalAddGroup ℂ ∧ ContinuousSMul ℂ ℂ ∧
      LocallyConvexSpace ℝ ℂ ∧ IsClosed ((⊥ : Submodule ℂ ℂ) : Set ℂ) ∧
      ∀ ψ : StrongDual ℂ ℂ,
        strongDualToContinuousAddMonoidHom ℂ ℂ ψ ≠ (Complex.conjCLE : ℂ →ₜ+ ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, isClosed_singleton,
    complexConj_not_mem_range_strongDual⟩

end DualVsAddHom

/-! ### Quotient Hausdorff locally convex structure and strictness of `M.mkQL` -/

section QuotientSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The sequence `M →[subtypeL] E →[mkQL] E ⧸ M` is exact. -/
theorem exact_subtypeL_mkQL (M : Submodule 𝕜 E) : Function.Exact M.subtypeL M.mkQL :=
  LinearMap.exact_subtype_mkQ M

/-- The canonical quotient map `M.mkQL : E →L[𝕜] E ⧸ M` is surjective. -/
theorem surjective_mkQL (M : Submodule 𝕜 E) : Function.Surjective M.mkQL :=
  M.mkQ_surjective

variable [IsTopologicalAddGroup E]

/-- If `M` is a closed `𝕜`-submodule of a topological additive group `E` equipped with a
`𝕜`-module structure, then the quotient space `E ⧸ M` is Hausdorff. -/
theorem t2Space_quotient_of_isClosed (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E)) :
    T2Space (E ⧸ M) := by
  have : IsClosed (M : Set E) := hM
  have : T3Space (E ⧸ M) := M.t3_quotient_of_isClosed
  exact inferInstance

/-- The quotient `E ⧸ M` of a real locally convex topological additive group by a `𝕜`-submodule
`M` is locally convex over `ℝ`. -/
theorem locallyConvexSpace_quotient [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]
    (M : Submodule 𝕜 E) :
    LocallyConvexSpace ℝ (E ⧸ M) := by
  have hnhds : 𝓝 (0 : E ⧸ M) = Filter.map M.mkQ (𝓝 (0 : E)) := by
    refine le_antisymm ?_ ?_
    · simpa only [map_zero] using M.isOpenMap_mkQ.nhds_le (0 : E)
    · exact (M.mkQ.map_zero ▸ M.continuous_mkQ.continuousAt.tendsto :
        Filter.Tendsto M.mkQ (𝓝 0) (𝓝 0))
  have hbasis : (𝓝 (0 : E ⧸ M)).HasBasis
      (fun s : Set E ↦ s ∈ 𝓝 (0 : E) ∧ Convex ℝ s) (fun s ↦ M.mkQ '' s) := by
    rw [hnhds]
    exact (LocallyConvexSpace.convex_basis_zero ℝ E).map M.mkQ
  exact LocallyConvexSpace.ofBasisZero ℝ (E ⧸ M) _ _ hbasis fun s hs ↦
    hs.2.linear_image (M.mkQ.restrictScalars ℝ)

/-- The canonical quotient map `M.mkQL : E →L[𝕜] E ⧸ M` is a Bourbaki strict morphism. -/
theorem isStrictMap_mkQL (M : Submodule 𝕜 E) : IsStrictMap (M.mkQL : E → E ⧸ M) :=
  M.isOpenMap_mkQ.isStrictMap M.continuous_mkQ

end QuotientSpace

/-! ### Transpose exactness for topological duals -/

section DualExactness

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Contravariant continuous additive-Hom exactness induced by `M →[subtypeL] E →[mkQL] E ⧸ M → 0`
into `𝕜` via `ContinuousAddHom.isDiagramExact_precomp_of_isStrictMap`. -/
theorem isDiagramExact_precomp_subtypeL_mkQL (M : Submodule 𝕜 E) :
    IsDiagramExact
      (ContinuousAddHom.precomp 𝕜 (M.mkQL : E →ₜ+ E ⧸ M))
      (ContinuousAddHom.precomp 𝕜 (M.subtypeL : M →ₜ+ E))
      (fun _ ↦ 0) :=
  (ContinuousAddHom.isDiagramExact_precomp_of_isStrictMap
    (M.subtypeL : M →ₜ+ E) (M.mkQL : E →ₜ+ E ⧸ M)
    (isStrictMap_mkQL M) (exact_subtypeL_mkQL M) (surjective_mkQL M)).2.2 𝕜

/-- Additive homomorphism exactness of `0 → (E ⧸ M →ₜ+ 𝕜) →[π_*] (E →ₜ+ 𝕜) →[i_*] (M →ₜ+ 𝕜)`
deduced from `isDiagramExact_precomp_subtypeL_mkQL`. -/
theorem isExact_precompAddHom_subtypeL_mkQL (M : Submodule 𝕜 E) :
    Function.Injective (ContinuousAddHom.precompAddHom 𝕜 (M.mkQL : E →ₜ+ E ⧸ M)) ∧
      Function.Exact
        (ContinuousAddHom.precompAddHom 𝕜 (M.mkQL : E →ₜ+ E ⧸ M))
        (ContinuousAddHom.precompAddHom 𝕜 (M.subtypeL : M →ₜ+ E)) :=
  (ContinuousAddHom.isDiagramExact_precomp_iff_exact 𝕜
    (M.subtypeL : M →ₜ+ E) (M.mkQL : E →ₜ+ E ⧸ M)).mp
    (isDiagramExact_precomp_subtypeL_mkQL M)

/-- The transpose `π^t = M.mkQL.precomp 𝕜 : StrongDual 𝕜 (E ⧸ M) →L[𝕜] StrongDual 𝕜 E` is
injective, deduced from `isDiagramExact_precomp_subtypeL_mkQL`. -/
theorem injective_precomp_mkQL (M : Submodule 𝕜 E) :
    Function.Injective
      (M.mkQL.precomp 𝕜 : StrongDual 𝕜 (E ⧸ M) →L[𝕜] StrongDual 𝕜 E) := by
  intro ψ₁ ψ₂ hψ
  have hadd :
      ContinuousAddHom.precomp 𝕜 (M.mkQL : E →ₜ+ E ⧸ M)
          (strongDualToContinuousAddMonoidHom 𝕜 (E ⧸ M) ψ₁) =
        ContinuousAddHom.precomp 𝕜 (M.mkQL : E →ₜ+ E ⧸ M)
          (strongDualToContinuousAddMonoidHom 𝕜 (E ⧸ M) ψ₂) := by
    ext x
    rw [ContinuousAddHom.precomp_apply, ContinuousAddHom.precomp_apply]
    exact DFunLike.congr_fun hψ x
  exact injective_toContinuousAddMonoidHom 𝕜 (E ⧸ M)
    ((isDiagramExact_precomp_subtypeL_mkQL M).injective hadd)

/-- Over `[RCLike 𝕜]`, the transposed topological-dual sequence
`StrongDual 𝕜 (E ⧸ M) →[π^t] StrongDual 𝕜 E →[i^t] StrongDual 𝕜 M` is exact, deduced from
`isDiagramExact_precomp_subtypeL_mkQL` and `𝕜`-linearity inheritance. -/
theorem exact_precomp_mkQL_subtypeL (M : Submodule 𝕜 E) :
    Function.Exact
      (M.mkQL.precomp 𝕜 : StrongDual 𝕜 (E ⧸ M) →L[𝕜] StrongDual 𝕜 E)
      (M.subtypeL.precomp 𝕜 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 M) := by
  have hdiag := isDiagramExact_precomp_subtypeL_mkQL M
  intro φ
  constructor
  · intro hφ
    have hker :
        ContinuousAddHom.precomp 𝕜 (M.subtypeL : M →ₜ+ E)
          (strongDualToContinuousAddMonoidHom 𝕜 E φ) = 0 := by
      ext x
      rw [ContinuousAddHom.precomp_apply]
      exact DFunLike.congr_fun hφ x
    obtain ⟨ψ₀, hψ₀⟩ := hdiag.mem_range_iff.mpr hker
    have hψ₀_comp : ∀ x : E, ψ₀ (M.mkQL x) = φ x := fun x ↦ by
      have hpt := DFunLike.congr_fun hψ₀ x
      rw [ContinuousAddHom.precomp_apply] at hpt
      exact hpt
    have hψ₀_smul : ∀ (c : 𝕜) (q : E ⧸ M), ψ₀ (c • q) = c * ψ₀ q := by
      intro c q
      obtain ⟨x, rfl⟩ := surjective_mkQL M q
      calc
        ψ₀ (c • M.mkQL x) = ψ₀ (M.mkQL (c • x)) := by rw [← map_smul]
        _ = φ (c • x) := hψ₀_comp (c • x)
        _ = c * φ x := φ.map_smul c x
        _ = c * ψ₀ (M.mkQL x) := by rw [hψ₀_comp x]
    obtain ⟨ψ, hψ⟩ := (mem_range_toContinuousAddMonoidHom_iff ψ₀).mpr hψ₀_smul
    refine ⟨ψ, ?_⟩
    ext x
    have hpt := DFunLike.congr_fun hψ (M.mkQL x)
    rw [strongDualToContinuousAddMonoidHom_apply] at hpt
    simpa [ContinuousLinearMap.precomp_apply] using hpt.trans (hψ₀_comp x)
  · rintro ⟨ψ, rfl⟩
    have happ := hdiag.apply_eq (strongDualToContinuousAddMonoidHom 𝕜 (E ⧸ M) ψ)
    ext x
    have hpt := DFunLike.congr_fun happ x
    rw [ContinuousAddHom.precomp_apply, ContinuousAddHom.precomp_apply] at hpt
    simpa [ContinuousLinearMap.precomp_apply] using hpt

end DualExactness

section DualExactnessForall

/-- Arbitrary-universe specialization via `ContinuousAddHom.isDiagramExact_precomp_of_isStrictMap`:
for every commutative topological additive group `D`, the induced sequence
`0 → (E ⧸ M →ₜ+ D) →[π_*] (E →ₜ+ D) →[i_*] (M →ₜ+ D)` is exact. -/
theorem isExact_precompAddHom_subtypeL_mkQL_forall {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (M : Submodule 𝕜 E) :
    ∀ (D : Type*) [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D],
      Function.Injective (ContinuousAddHom.precompAddHom D (M.mkQL : E →ₜ+ E ⧸ M)) ∧
        Function.Exact
          (ContinuousAddHom.precompAddHom D (M.mkQL : E →ₜ+ E ⧸ M))
          (ContinuousAddHom.precompAddHom D (M.subtypeL : M →ₜ+ E)) := by
  intro D _ _ _
  exact (ContinuousAddHom.isDiagramExact_precomp_iff_exact D
    (M.subtypeL : M →ₜ+ E) (M.mkQL : E →ₜ+ E ⧸ M)).mp
    ((ContinuousAddHom.isDiagramExact_precomp_of_isStrictMap
      (M.subtypeL : M →ₜ+ E) (M.mkQL : E →ₜ+ E ⧸ M)
      (isStrictMap_mkQL M) (exact_subtypeL_mkQL M) (surjective_mkQL M)).2.2 D)

end DualExactnessForall

/-! ### Orthogonal `M^⊥` and algebraic isomorphism `StrongDual 𝕜 (E ⧸ M) ≃ₗ[𝕜] M^⊥` -/

section Orthogonal

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The orthogonal `M^⊥` of a submodule `M` inside `StrongDual 𝕜 E` with respect to the canonical
duality pairing. -/
@[expose]
def strongDualOrthogonal (M : Submodule 𝕜 E) : Submodule 𝕜 (StrongDual 𝕜 E) where
  carrier := {φ : StrongDual 𝕜 E | ∀ x ∈ M, φ x = 0}
  zero_mem' _ _ := rfl
  add_mem' {φ₁ φ₂} h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  smul_mem' c {φ} h x hx := by simp [h x hx]

lemma strongDualOrthogonal_def (M : Submodule 𝕜 E) :
    (strongDualOrthogonal 𝕜 M : Set (StrongDual 𝕜 E)) =
      {φ : StrongDual 𝕜 E | ∀ x ∈ M, φ x = 0} :=
  rfl

@[simp, grind =]
lemma mem_strongDualOrthogonal_iff (M : Submodule 𝕜 E) (φ : StrongDual 𝕜 E) :
    φ ∈ strongDualOrthogonal 𝕜 M ↔ ∀ x ∈ M, φ x = 0 :=
  Iff.rfl

/-- The orthogonal `M^⊥` of a submodule `M` inside the weak* dual `WeakDual 𝕜 E`. -/
@[expose]
def weakDualOrthogonal (M : Submodule 𝕜 E) : Submodule 𝕜 (WeakDual 𝕜 E) where
  carrier := {φ : WeakDual 𝕜 E | ∀ x ∈ M, φ x = 0}
  zero_mem' _ _ := rfl
  add_mem' {φ₁ φ₂} h₁ h₂ x hx := by
    change φ₁ x + φ₂ x = 0
    rw [h₁ x hx, h₂ x hx, add_zero]
  smul_mem' c {φ} h x hx := by
    change c * φ x = 0
    rw [h x hx, mul_zero]

lemma weakDualOrthogonal_def (M : Submodule 𝕜 E) :
    (weakDualOrthogonal 𝕜 M : Set (WeakDual 𝕜 E)) =
      {φ : WeakDual 𝕜 E | ∀ x ∈ M, φ x = 0} :=
  rfl

@[simp, grind =]
lemma mem_weakDualOrthogonal_iff (M : Submodule 𝕜 E) (φ : WeakDual 𝕜 E) :
    φ ∈ weakDualOrthogonal 𝕜 M ↔ ∀ x ∈ M, φ x = 0 :=
  Iff.rfl

/-- The kernel of `i^t = M.subtypeL.precomp 𝕜` equals `strongDualOrthogonal 𝕜 M`. -/
theorem ker_precomp_subtypeL_eq_strongDualOrthogonal (M : Submodule 𝕜 E) :
    LinearMap.ker (M.subtypeL.precomp 𝕜 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 M).toLinearMap =
      strongDualOrthogonal 𝕜 M := by
  ext φ
  simp [LinearMap.mem_ker, ContinuousLinearMap.ext_iff]

/-- Algebraic linear isomorphism `StrongDual 𝕜 (E ⧸ M) ≃ₗ[𝕜] strongDualOrthogonal 𝕜 M` induced
by `π^t = M.mkQL.precomp 𝕜`. -/
@[expose]
def strongDualQuotientEquivOrthogonal (M : Submodule 𝕜 E) :
    StrongDual 𝕜 (E ⧸ M) ≃ₗ[𝕜] strongDualOrthogonal 𝕜 M where
  toFun ψ :=
    ⟨M.mkQL.precomp 𝕜 ψ, (mem_strongDualOrthogonal_iff 𝕜 M _).mpr fun x hx ↦ by
      change ψ (Submodule.Quotient.mk x) = 0
      rw [Submodule.Quotient.mk_eq_zero M |>.mpr hx, map_zero]⟩
  invFun φ :=
    M.liftQL φ.1 fun x hx ↦
      LinearMap.mem_ker.mpr ((mem_strongDualOrthogonal_iff 𝕜 M φ.1).mp φ.2 x hx)
  left_inv ψ := by
    ext q
    obtain ⟨x, rfl⟩ := surjective_mkQL M q
    rfl
  right_inv φ := by
    ext x
    rfl
  map_add' ψ₁ ψ₂ := by
    ext x
    rfl
  map_smul' c ψ := by
    ext x
    rfl

lemma strongDualQuotientEquivOrthogonal_def (M : Submodule 𝕜 E)
    (ψ : StrongDual 𝕜 (E ⧸ M)) :
    (strongDualQuotientEquivOrthogonal 𝕜 M ψ : StrongDual 𝕜 E) = M.mkQL.precomp 𝕜 ψ :=
  rfl

@[simp, grind =]
lemma strongDualQuotientEquivOrthogonal_apply (M : Submodule 𝕜 E) (ψ : StrongDual 𝕜 (E ⧸ M)) :
    (strongDualQuotientEquivOrthogonal 𝕜 M ψ : StrongDual 𝕜 E) = M.mkQL.precomp 𝕜 ψ :=
  rfl

@[simp, grind =]
lemma strongDualQuotientEquivOrthogonal_symm_apply (M : Submodule 𝕜 E)
    (φ : strongDualOrthogonal 𝕜 M) (x : E) :
    (strongDualQuotientEquivOrthogonal 𝕜 M).symm φ (Submodule.Quotient.mk x) =
      (φ : StrongDual 𝕜 E) x :=
  rfl

lemma strongDualQuotientEquivOrthogonal_symm_mkQL (M : Submodule 𝕜 E)
    (φ : strongDualOrthogonal 𝕜 M) (x : E) :
    (strongDualQuotientEquivOrthogonal 𝕜 M).symm φ (M.mkQL x) = (φ : StrongDual 𝕜 E) x :=
  rfl

section IsTopologicalAddGroup

variable [IsTopologicalAddGroup E]

/-- The range of `π^t = M.mkQL.precomp 𝕜` equals `strongDualOrthogonal 𝕜 M`. -/
theorem range_precomp_mkQL_eq_strongDualOrthogonal (M : Submodule 𝕜 E) :
    LinearMap.range
        (M.mkQL.precomp 𝕜 : StrongDual 𝕜 (E ⧸ M) →L[𝕜] StrongDual 𝕜 E).toLinearMap =
      strongDualOrthogonal 𝕜 M := by
  ext φ
  rw [← ker_precomp_subtypeL_eq_strongDualOrthogonal 𝕜 M]
  simpa [LinearMap.mem_range, LinearMap.mem_ker] using
    (exact_precomp_mkQL_subtypeL M φ).symm

end IsTopologicalAddGroup

end Orthogonal

/-! ### Weak* locally convex structure and isomorphism `WeakDual 𝕜 (E ⧸ M) ≃L[𝕜] M^⊥` -/

section WeakStarIso

/-- Scalar tower `IsScalarTower R 𝕜 (WeakDual 𝕜 E)` inherited from `WeakBilin`. -/
scoped instance instIsScalarTowerWeakDual {R 𝕜 E : Type*} [CommSemiring 𝕜] [CommSemiring R]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [Module R 𝕜] [SMulCommClass 𝕜 R 𝕜] [ContinuousConstSMul R 𝕜]
    [IsScalarTower R 𝕜 𝕜] :
    IsScalarTower R 𝕜 (WeakDual 𝕜 E) :=
  WeakBilin.instIsScalarTower (topDualPairing 𝕜 E)

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- `WeakDual 𝕜 (E ⧸ M)` is Hausdorff. -/
theorem t2Space_weakDual_quotient (M : Submodule 𝕜 E) : T2Space (WeakDual 𝕜 (E ⧸ M)) :=
  inferInstance

/-- `weakDualOrthogonal 𝕜 M` equipped with the subspace topology from `WeakDual 𝕜 E` is
Hausdorff. -/
theorem t2Space_weakDualOrthogonal (M : Submodule 𝕜 E) : T2Space (weakDualOrthogonal 𝕜 M) :=
  inferInstance

/-- The orthogonal `weakDualOrthogonal 𝕜 M` is closed in the weak* topology on `WeakDual 𝕜 E`. -/
theorem isClosed_weakDualOrthogonal (M : Submodule 𝕜 E) :
    IsClosed (weakDualOrthogonal 𝕜 M : Set (WeakDual 𝕜 E)) := by
  have heq : (weakDualOrthogonal 𝕜 M : Set (WeakDual 𝕜 E)) =
      ⋂ x : M, (fun φ : WeakDual 𝕜 E ↦ φ x.1) ⁻¹' {(0 : 𝕜)} := by
    ext φ
    simp [Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_singleton.preimage (WeakDual.eval_continuous x.1)

/-- `WeakDual 𝕜 (E ⧸ M)` is a locally convex space over `ℝ`. -/
theorem locallyConvexSpace_weakDual_quotient (M : Submodule 𝕜 E) :
    LocallyConvexSpace ℝ (WeakDual 𝕜 (E ⧸ M)) :=
  WeakBilin.locallyConvexSpace

/-- `weakDualOrthogonal 𝕜 M` equipped with the subspace topology from `WeakDual 𝕜 E` is a locally
convex space over `ℝ`. -/
theorem locallyConvexSpace_weakDualOrthogonal (M : Submodule 𝕜 E) :
    LocallyConvexSpace ℝ (weakDualOrthogonal 𝕜 M) := by
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 E) := WeakBilin.locallyConvexSpace
  exact Topology.IsInducing.locallyConvexSpace
    (f := (weakDualOrthogonal 𝕜 M).subtype.restrictScalars ℝ) .subtypeVal

/-- Locally convex topological linear isomorphism `WeakDual 𝕜 (E ⧸ M) ≃L[𝕜] weakDualOrthogonal 𝕜 M`
induced by the transpose `π^t = M.mkQL.precomp 𝕜`. -/
@[expose]
noncomputable def weakDualQuotientEquivOrthogonal (M : Submodule 𝕜 E) :
    WeakDual 𝕜 (E ⧸ M) ≃L[𝕜] weakDualOrthogonal 𝕜 M where
  toFun ψ :=
    ⟨StrongDual.toWeakDual (M.mkQL.precomp 𝕜 ψ.toStrongDual),
      (mem_weakDualOrthogonal_iff 𝕜 M _).mpr fun x hx ↦ by
        change ψ (Submodule.Quotient.mk x) = 0
        rw [Submodule.Quotient.mk_eq_zero M |>.mpr hx, map_zero]⟩
  invFun φ :=
    StrongDual.toWeakDual
      (M.liftQL φ.1.toStrongDual fun x hx ↦
        LinearMap.mem_ker.mpr ((mem_weakDualOrthogonal_iff 𝕜 M φ.1).mp φ.2 x hx))
  left_inv ψ := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_mkQL M q
    rfl
  right_inv φ := by
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    rfl
  map_add' ψ₁ ψ₂ := by
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    rfl
  map_smul' c ψ := by
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
    change Continuous fun ψ : WeakDual 𝕜 (E ⧸ M) ↦ ψ (M.mkQL x)
    exact WeakDual.eval_continuous (M.mkQL x)
  continuous_invFun := by
    refine WeakDual.continuous_of_continuous_eval fun q ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_mkQL M q
    change Continuous fun φ : weakDualOrthogonal 𝕜 M ↦ (φ : WeakDual 𝕜 E) x
    exact (WeakDual.eval_continuous x).comp continuous_subtype_val

lemma weakDualQuotientEquivOrthogonal_def (M : Submodule 𝕜 E)
    (ψ : WeakDual 𝕜 (E ⧸ M)) :
    (weakDualQuotientEquivOrthogonal 𝕜 M ψ : WeakDual 𝕜 E) =
      StrongDual.toWeakDual (M.mkQL.precomp 𝕜 ψ.toStrongDual) :=
  rfl

@[simp, grind =]
lemma weakDualQuotientEquivOrthogonal_apply (M : Submodule 𝕜 E)
    (ψ : WeakDual 𝕜 (E ⧸ M)) (x : E) :
    (weakDualQuotientEquivOrthogonal 𝕜 M ψ : WeakDual 𝕜 E) x = ψ (M.mkQL x) :=
  rfl

@[simp, grind =]
lemma weakDualQuotientEquivOrthogonal_symm_apply (M : Submodule 𝕜 E)
    (φ : weakDualOrthogonal 𝕜 M) (x : E) :
    (weakDualQuotientEquivOrthogonal 𝕜 M).symm φ (Submodule.Quotient.mk x) =
      (φ : WeakDual 𝕜 E) x :=
  rfl

lemma weakDualQuotientEquivOrthogonal_symm_mkQL (M : Submodule 𝕜 E)
    (φ : weakDualOrthogonal 𝕜 M) (x : E) :
    (weakDualQuotientEquivOrthogonal 𝕜 M).symm φ (M.mkQL x) = (φ : WeakDual 𝕜 E) x :=
  rfl

end WeakStarIso

/-! ### Non-degenerate intended-domain witnesses on `ℝ × ℝ` and `ℂ × ℂ` -/

section Witnesses

private theorem example35_prod_witness_aux (𝕜 : Type*) [RCLike 𝕜] :
    let M : Submodule 𝕜 (𝕜 × 𝕜) := LinearMap.ker (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).toLinearMap
    IsClosed (M : Set (𝕜 × 𝕜)) ∧
      ((0, 1) ∈ M ∧ (1, 0) ∉ M) ∧
      T2Space ((𝕜 × 𝕜) ⧸ M) ∧
      LocallyConvexSpace ℝ ((𝕜 × 𝕜) ⧸ M) ∧
      IsStrictMap (M.mkQL : 𝕜 × 𝕜 → (𝕜 × 𝕜) ⧸ M) ∧
      Function.Exact M.subtypeL M.mkQL ∧
      Function.Surjective M.mkQL ∧
      Function.Injective (M.mkQL.precomp 𝕜 : StrongDual 𝕜 ((𝕜 × 𝕜) ⧸ M) →L[𝕜]
        StrongDual 𝕜 (𝕜 × 𝕜)) ∧
      Function.Exact (M.mkQL.precomp 𝕜 : StrongDual 𝕜 ((𝕜 × 𝕜) ⧸ M) →L[𝕜]
          StrongDual 𝕜 (𝕜 × 𝕜))
        (M.subtypeL.precomp 𝕜 : StrongDual 𝕜 (𝕜 × 𝕜) →L[𝕜] StrongDual 𝕜 M) ∧
      LinearMap.ker (M.subtypeL.precomp 𝕜 : StrongDual 𝕜 (𝕜 × 𝕜) →L[𝕜]
          StrongDual 𝕜 M).toLinearMap =
        strongDualOrthogonal 𝕜 M ∧
      LinearMap.range (M.mkQL.precomp 𝕜 : StrongDual 𝕜 ((𝕜 × 𝕜) ⧸ M) →L[𝕜]
          StrongDual 𝕜 (𝕜 × 𝕜)).toLinearMap =
        strongDualOrthogonal 𝕜 M ∧
      IsClosed (weakDualOrthogonal 𝕜 M : Set (WeakDual 𝕜 (𝕜 × 𝕜))) ∧
      T2Space (WeakDual 𝕜 ((𝕜 × 𝕜) ⧸ M)) ∧
      T2Space (weakDualOrthogonal 𝕜 M) ∧
      LocallyConvexSpace ℝ (WeakDual 𝕜 ((𝕜 × 𝕜) ⧸ M)) ∧
      LocallyConvexSpace ℝ (weakDualOrthogonal 𝕜 M) ∧
      Nonempty (WeakDual 𝕜 ((𝕜 × 𝕜) ⧸ M) ≃L[𝕜] weakDualOrthogonal 𝕜 M) := by
  dsimp only
  set M : Submodule 𝕜 (𝕜 × 𝕜) := LinearMap.ker (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).toLinearMap
  have hM_closed : IsClosed (M : Set (𝕜 × 𝕜)) := by
    have hpre : (M : Set (𝕜 × 𝕜)) = (ContinuousLinearMap.fst 𝕜 𝕜 𝕜) ⁻¹' {(0 : 𝕜)} := by
      ext p
      simp [M]
    rw [hpre]
    exact isClosed_singleton.preimage (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).continuous
  have hM_nondeg : (0, 1) ∈ M ∧ (1, 0) ∉ M := by
    simp [M]
  exact ⟨hM_closed, hM_nondeg,
    t2Space_quotient_of_isClosed M hM_closed,
    locallyConvexSpace_quotient M,
    isStrictMap_mkQL M,
    exact_subtypeL_mkQL M,
    surjective_mkQL M,
    injective_precomp_mkQL M,
    exact_precomp_mkQL_subtypeL M,
    ker_precomp_subtypeL_eq_strongDualOrthogonal 𝕜 M,
    range_precomp_mkQL_eq_strongDualOrthogonal 𝕜 M,
    isClosed_weakDualOrthogonal 𝕜 M,
    t2Space_weakDual_quotient 𝕜 M,
    t2Space_weakDualOrthogonal 𝕜 M,
    locallyConvexSpace_weakDual_quotient 𝕜 M,
    locallyConvexSpace_weakDualOrthogonal 𝕜 M,
    ⟨weakDualQuotientEquivOrthogonal 𝕜 M⟩⟩

/-- Non-degenerate real intended-domain witness for quotient topological duals on `E = ℝ × ℝ` and
`M = ker (fst : ℝ × ℝ →L[ℝ] ℝ)`. -/
theorem example35_real_prod_witness :
    let M : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
    IsClosed (M : Set (ℝ × ℝ)) ∧
      ((0, 1) ∈ M ∧ (1, 0) ∉ M) ∧
      T2Space ((ℝ × ℝ) ⧸ M) ∧
      LocallyConvexSpace ℝ ((ℝ × ℝ) ⧸ M) ∧
      IsStrictMap (M.mkQL : ℝ × ℝ → (ℝ × ℝ) ⧸ M) ∧
      Function.Exact M.subtypeL M.mkQL ∧
      Function.Surjective M.mkQL ∧
      Function.Injective (M.mkQL.precomp ℝ : StrongDual ℝ ((ℝ × ℝ) ⧸ M) →L[ℝ]
        StrongDual ℝ (ℝ × ℝ)) ∧
      Function.Exact (M.mkQL.precomp ℝ : StrongDual ℝ ((ℝ × ℝ) ⧸ M) →L[ℝ]
          StrongDual ℝ (ℝ × ℝ))
        (M.subtypeL.precomp ℝ : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ M) ∧
      LinearMap.ker (M.subtypeL.precomp ℝ : StrongDual ℝ (ℝ × ℝ) →L[ℝ]
          StrongDual ℝ M).toLinearMap =
        strongDualOrthogonal ℝ M ∧
      LinearMap.range (M.mkQL.precomp ℝ : StrongDual ℝ ((ℝ × ℝ) ⧸ M) →L[ℝ]
          StrongDual ℝ (ℝ × ℝ)).toLinearMap =
        strongDualOrthogonal ℝ M ∧
      IsClosed (weakDualOrthogonal ℝ M : Set (WeakDual ℝ (ℝ × ℝ))) ∧
      T2Space (WeakDual ℝ ((ℝ × ℝ) ⧸ M)) ∧
      T2Space (weakDualOrthogonal ℝ M) ∧
      LocallyConvexSpace ℝ (WeakDual ℝ ((ℝ × ℝ) ⧸ M)) ∧
      LocallyConvexSpace ℝ (weakDualOrthogonal ℝ M) ∧
      Nonempty (WeakDual ℝ ((ℝ × ℝ) ⧸ M) ≃L[ℝ] weakDualOrthogonal ℝ M) ∧
      Function.Surjective (strongDualToContinuousAddMonoidHom ℝ (ℝ × ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    example35_prod_witness_aux ℝ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    surjective_toContinuousAddMonoidHom_real (ℝ × ℝ)⟩

/-- Non-degenerate complex intended-domain witness for quotient topological duals on `E = ℂ × ℂ`
and `M = ker (fst : ℂ × ℂ →L[ℂ] ℂ)`, together with the failure of `E' = Hom(E, ℂ)`. -/
theorem example35_complex_prod_witness :
    let M : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (ContinuousLinearMap.fst ℂ ℂ ℂ).toLinearMap
    IsClosed (M : Set (ℂ × ℂ)) ∧
      ((0, 1) ∈ M ∧ (1, 0) ∉ M) ∧
      T2Space ((ℂ × ℂ) ⧸ M) ∧
      LocallyConvexSpace ℝ ((ℂ × ℂ) ⧸ M) ∧
      IsStrictMap (M.mkQL : ℂ × ℂ → (ℂ × ℂ) ⧸ M) ∧
      Function.Exact M.subtypeL M.mkQL ∧
      Function.Surjective M.mkQL ∧
      Function.Injective (M.mkQL.precomp ℂ : StrongDual ℂ ((ℂ × ℂ) ⧸ M) →L[ℂ]
        StrongDual ℂ (ℂ × ℂ)) ∧
      Function.Exact (M.mkQL.precomp ℂ : StrongDual ℂ ((ℂ × ℂ) ⧸ M) →L[ℂ]
          StrongDual ℂ (ℂ × ℂ))
        (M.subtypeL.precomp ℂ : StrongDual ℂ (ℂ × ℂ) →L[ℂ] StrongDual ℂ M) ∧
      LinearMap.ker (M.subtypeL.precomp ℂ : StrongDual ℂ (ℂ × ℂ) →L[ℂ]
          StrongDual ℂ M).toLinearMap =
        strongDualOrthogonal ℂ M ∧
      LinearMap.range (M.mkQL.precomp ℂ : StrongDual ℂ ((ℂ × ℂ) ⧸ M) →L[ℂ]
          StrongDual ℂ (ℂ × ℂ)).toLinearMap =
        strongDualOrthogonal ℂ M ∧
      IsClosed (weakDualOrthogonal ℂ M : Set (WeakDual ℂ (ℂ × ℂ))) ∧
      T2Space (WeakDual ℂ ((ℂ × ℂ) ⧸ M)) ∧
      T2Space (weakDualOrthogonal ℂ M) ∧
      LocallyConvexSpace ℝ (WeakDual ℂ ((ℂ × ℂ) ⧸ M)) ∧
      LocallyConvexSpace ℝ (weakDualOrthogonal ℂ M) ∧
      Nonempty (WeakDual ℂ ((ℂ × ℂ) ⧸ M) ≃L[ℂ] weakDualOrthogonal ℂ M) ∧
      (∀ ψ : StrongDual ℂ ℂ,
        strongDualToContinuousAddMonoidHom ℂ ℂ ψ ≠ (Complex.conjCLE : ℂ →ₜ+ ℂ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    example35_prod_witness_aux ℂ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    complexConj_not_mem_range_strongDual⟩

end Witnesses

end Papers.arxiv_2506_16585
