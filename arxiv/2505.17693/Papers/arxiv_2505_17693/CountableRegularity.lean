module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.SmoothZariskiTangent
public import PaperLib.Topology.Grassmannian.SubspaceBundle
public import TauCeti.Topology.VectorBundle.Complexification

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Papers.arxiv_2505_17693.GrassmannianCore
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# Countable $q$-Regularity and Complexified Tangent Distributions

This module formalizes the complexified tangent-bundle extension of the Grassmannian $q$-core on
general smooth manifolds together with Zaitsev-style countable $q$-regularity and its equivalence
with the vanishing of the Grassmannian $q$-core, from Gian Maria Dall'Ara, Samuele Mongodi, and
John N. Treuer, *The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693`). The canonical
$(1,0)$-bridge to CR distributions on embedded real submanifolds `M ⊆ V` is formalized separately in
`Papers.arxiv_2505_17693.CRDistributionLift`.

## Main declarations

- `Papers.arxiv_2505_17693.complexifyTangentSubmodule`,
  `Papers.arxiv_2505_17693.finrank_complexifyTangentSubmodule`,
  `Papers.arxiv_2505_17693.manifoldComplexZariskiTangent`,
  `Papers.arxiv_2505_17693.manifoldComplexSubmanifoldTangent`: complexification of real tangent
  submodules inside `ℂ ⊗[ℝ] TangentSpace I x` and complexified smooth Zariski / submanifold tangent
  spaces.
- `Papers.arxiv_2505_17693.manifoldComplexGrassmannianDerived`,
  `Papers.arxiv_2505_17693.manifoldComplexGrassmannianDerivedIter`,
  `Papers.arxiv_2505_17693.manifoldComplexGrassmannianCore`,
  `Papers.arxiv_2505_17693.manifoldComplexGrassmannianQCore`,
  `Papers.arxiv_2505_17693.univ_eq_union_manifoldComplexSupportDiff_union_support_qCore`,
  `Papers.arxiv_2505_17693.manifoldComplex_exists_local_submanifold_finrank_inter_lt`:
  Grassmannian $q$-core, transfinite decomposition, and local submanifold dimension bounds on
  `ℂ TM`.
- `Papers.arxiv_2505_17693.IsCountablyQRegular`,
  `Papers.arxiv_2505_17693.isCountablyQRegular_iff_manifoldComplexGrassmannianQCore_eq_empty`:
  countable $q$-regularity with respect to a closed complex distribution on `ℂ TM` and its
  equivalence with the vanishing of the Grassmannian $q$-core.

## Source correspondence

- `q_core.tex`, complexified tangent-bundle remark (`L224–226`),
  `\eqref{eq_decomp}`, `\label{pro_holdimlessq}`.
- `q_core.tex`, Section `\label{Zaitsev section}`, `\label{thm:countably_regular}`.

## Formalization Notes

None.
-/

public section

open Bundle Filter Function Module PaperLib Set Topology
open scoped ContDiff Manifold TauCeti.Complexification TensorProduct Topology

noncomputable section

namespace Papers.arxiv_2505_17693

local notation "ℂTBundle[" E ", " M ", " I "]" =>
  TotalSpace (TauCeti.Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x)
local notation "ℂGrBundle[" E ", " M ", " I ", " q "]" =>
  Grassmannian.SubspaceBundle ℂ q (TauCeti.Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x)

/-! ### 1. Complexification of real submodules and complexified tangent spaces -/

section SubmoduleComplexification

/-- The complexification `W^ℂ = {z ∈ ℂ ⊗[ℝ] X | re z ∈ W ∧ im z ∈ W}` of a real submodule
`W : Submodule ℝ X` inside the algebraic complexification `ℂ ⊗[ℝ] X`. -/
@[expose] def complexifyTangentSubmodule {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) : Submodule ℂ (ℂ ⊗[ℝ] X) where
  carrier := {z : ℂ ⊗[ℝ] X | TauCeti.realPart X z ∈ W ∧ TauCeti.imaginaryPart X z ∈ W}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simpa using W.add_mem ha.1 hb.1, by simpa using W.add_mem ha.2 hb.2⟩
  smul_mem' c _ hz :=
    ⟨by rw [TauCeti.realPart_smul]; exact W.sub_mem (W.smul_mem c.re hz.1) (W.smul_mem c.im hz.2),
     by rw [TauCeti.imaginaryPart_smul]
        exact W.add_mem (W.smul_mem c.re hz.2) (W.smul_mem c.im hz.1)⟩

/-- Carrier formula for `complexifyTangentSubmodule`. -/
theorem complexifyTangentSubmodule_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) : (complexifyTangentSubmodule W : Set (ℂ ⊗[ℝ] X)) =
      {z : ℂ ⊗[ℝ] X | TauCeti.realPart X z ∈ W ∧ TauCeti.imaginaryPart X z ∈ W} := rfl

@[simp, grind =]
theorem mem_complexifyTangentSubmodule_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    {W : Submodule ℝ X} {z : ℂ ⊗[ℝ] X} : z ∈ complexifyTangentSubmodule W ↔
      TauCeti.realPart X z ∈ W ∧ TauCeti.imaginaryPart X z ∈ W := Iff.rfl

/-- Inclusion monotonicity of `complexifyTangentSubmodule`. -/
theorem complexifyTangentSubmodule_mono {X : Type*} [AddCommGroup X] [Module ℝ X]
    {W₁ W₂ : Submodule ℝ X} (hW : W₁ ≤ W₂) :
    complexifyTangentSubmodule W₁ ≤ complexifyTangentSubmodule W₂ := fun _ hz ↦ ⟨hW hz.1, hW hz.2⟩

/-- The complexification of `W : Submodule ℝ X` coincides with the `ℂ`-linear span of the real
slice `(1 ⊗ₜ[ℝ] ·) '' W` inside `ℂ ⊗[ℝ] X`. -/
theorem complexifyTangentSubmodule_eq_span {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) : complexifyTangentSubmodule W =
      Submodule.span ℂ ((fun w : X ↦ (1 : ℂ) ⊗ₜ[ℝ] w) '' (W : Set X)) := by
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
  · let s₀ : Set (ℂ ⊗[ℝ] X) := (fun w : X ↦ (1 : ℂ) ⊗ₜ[ℝ] w) '' (W : Set X)
    have hre := Submodule.subset_span (R := ℂ) (s := s₀) ⟨TauCeti.realPart X z, hz.1, rfl⟩
    have him := Submodule.subset_span (R := ℂ) (s := s₀) ⟨TauCeti.imaginaryPart X z, hz.2, rfl⟩
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart X z,
      show Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart X z =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart X z) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.add_mem _ hre (Submodule.smul_mem _ Complex.I him)
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_complexifyTangentSubmodule_iff, TauCeti.realPart_one_tmul,
      TauCeti.imaginaryPart_tmul, Complex.one_im, zero_smul]
    exact ⟨hw, W.zero_mem⟩

private def tensorEquivComplexifyTangentSubmodule {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] complexifyTangentSubmodule W :=
  LinearEquiv.ofBijective
    ((W.subtype.baseChange ℂ).codRestrict (complexifyTangentSubmodule W) fun u ↦ by
      rw [mem_complexifyTangentSubmodule_iff, TauCeti.realPart_baseChange,
        TauCeti.imaginaryPart_baseChange]
      exact ⟨(TauCeti.realPart W u).2, (TauCeti.imaginaryPart W u).2⟩)
    ⟨fun u₁ u₂ hu ↦ by
      have hval : W.subtype.baseChange ℂ u₁ = W.subtype.baseChange ℂ u₂ := congrArg Subtype.val hu
      have hre := congrArg (TauCeti.realPart X) hval
      have him := congrArg (TauCeti.imaginaryPart X) hval
      rw [TauCeti.realPart_baseChange, TauCeti.realPart_baseChange] at hre
      rw [TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_baseChange] at him
      exact TauCeti.complexification_ext (W.injective_subtype hre) (W.injective_subtype him),
    fun ⟨z, hz⟩ ↦ ⟨(1 : ℂ) ⊗ₜ[ℝ] ⟨TauCeti.realPart X z, hz.1⟩ +
        Complex.I ⊗ₜ[ℝ] ⟨TauCeti.imaginaryPart X z, hz.2⟩, Subtype.ext <| by
      change W.subtype.baseChange ℂ _ = z
      rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart X z⟩⟩

/-- Complexifying a real submodule preserves dimension: the complex dimension of
`complexifyTangentSubmodule W` equals the real dimension of `W`. -/
theorem finrank_complexifyTangentSubmodule {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) :
    Module.finrank ℂ (complexifyTangentSubmodule W) = Module.finrank ℝ W := by
  rw [← (tensorEquivComplexifyTangentSubmodule W).finrank_eq, Module.finrank_baseChange]

/-- Finite complex dimensionality of `TauCeti.Complexification E` for finite-dimensional real `E`,
scoped to the paper namespace. -/
scoped instance instFiniteDimensionalComplexification {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℂ (TauCeti.Complexification E) :=
  Module.Finite.equiv (TauCeti.tensorEquivComplexification E)

end SubmoduleComplexification

/-! ### 2. Complexified tangent distributions and Grassmannian $q$-core on smooth manifolds -/

section ManifoldComplexCore

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Complexified smooth Zariski tangent subspace `ℂ T_x S ⊆ ℂ ⊗[ℝ] TangentSpace I x` of `S ⊆ M`. -/
@[expose] def manifoldComplexZariskiTangent (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  complexifyTangentSubmodule (Manifold.smoothZariskiTangentSubspace I S x)

/-- Defining formula for `manifoldComplexZariskiTangent`. -/
theorem manifoldComplexZariskiTangent_def (I : ModelWithCorners ℝ E H) (S : Set M) (x : M) :
    manifoldComplexZariskiTangent I S x =
      complexifyTangentSubmodule (Manifold.smoothZariskiTangentSubspace I S x) := rfl

@[simp, grind =]
theorem mem_manifoldComplexZariskiTangent_iff {I : ModelWithCorners ℝ E H} {S : Set M} {x : M}
    {z : ℂ ⊗[ℝ] TangentSpace I x} : z ∈ manifoldComplexZariskiTangent I S x ↔
      TauCeti.realPart (TangentSpace I x) z ∈ Manifold.smoothZariskiTangentSubspace I S x ∧
        TauCeti.imaginaryPart (TangentSpace I x) z ∈
          Manifold.smoothZariskiTangentSubspace I S x := Iff.rfl

/-- Complexified submanifold tangent subspace `ℂ T_x F ⊆ ℂ ⊗[ℝ] TangentSpace I x` of `F ⊆ M`. -/
@[expose] def manifoldComplexSubmanifoldTangent (I : ModelWithCorners ℝ E H) (F : Set M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  complexifyTangentSubmodule (Manifold.submanifoldTangentSubspace I F x)

/-- Defining formula for `manifoldComplexSubmanifoldTangent`. -/
theorem manifoldComplexSubmanifoldTangent_def (I : ModelWithCorners ℝ E H) (F : Set M) (x : M) :
    manifoldComplexSubmanifoldTangent I F x =
      complexifyTangentSubmodule (Manifold.submanifoldTangentSubspace I F x) := rfl

@[simp, grind =]
theorem mem_manifoldComplexSubmanifoldTangent_iff {I : ModelWithCorners ℝ E H} {F : Set M} {x : M}
    {z : ℂ ⊗[ℝ] TangentSpace I x} : z ∈ manifoldComplexSubmanifoldTangent I F x ↔
      TauCeti.realPart (TangentSpace I x) z ∈ Manifold.submanifoldTangentSubspace I F x ∧
        TauCeti.imaginaryPart (TangentSpace I x) z ∈
          Manifold.submanifoldTangentSubspace I F x := Iff.rfl

/-- For any closed subset `S ⊆ M`, the total space of `manifoldComplexZariskiTangent I S` is
closed in the complexified tangent bundle `ℂ TM`. -/
theorem isClosed_totalSpace_manifoldComplexZariskiTangent (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {S : Set M} (hS : IsClosed S) :
    IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ manifoldComplexZariskiTangent I S z.proj} := by
  have hreal := isClosed_totalSpace_smoothZariskiTangentSubspace I hS
  have hcont := (TauCeti.continuous_complexification_totalSpace_iff (F := E)
    (E := TangentSpace I (M := M))).mp
    (continuous_id : Continuous (id : ℂTBundle[E, M, I] → ℂTBundle[E, M, I]))
  exact (hreal.preimage hcont.1).inter (hreal.preimage hcont.2)

/-- Grassmannian derived set `ℱ' = ℱ ∩ Gr_q^ℂ(ℂ T S_ℱ)` of `ℱ` over `ℂ TM`. -/
@[expose] def manifoldComplexGrassmannianDerived (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) : Set ℂGrBundle[E, M, I, q] :=
  ℱ ∩ Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
    (manifoldComplexZariskiTangent I (Grassmannian.SubspaceBundle.support ℱ))

/-- Defining formula for `manifoldComplexGrassmannianDerived`. -/
theorem manifoldComplexGrassmannianDerived_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) : manifoldComplexGrassmannianDerived I q ℱ =
      ℱ ∩ Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
        (manifoldComplexZariskiTangent I (Grassmannian.SubspaceBundle.support ℱ)) := rfl

@[simp, grind =]
theorem mem_manifoldComplexGrassmannianDerived_iff {I : ModelWithCorners ℝ E H} {q : ℕ}
    (ℱ : Set ℂGrBundle[E, M, I, q]) (v : ℂGrBundle[E, M, I, q]) :
    v ∈ manifoldComplexGrassmannianDerived I q ℱ ↔ v ∈ ℱ ∧ v.subspace ≤
      manifoldComplexZariskiTangent I (Grassmannian.SubspaceBundle.support ℱ) v.proj := Iff.rfl

/-- Order endomorphism associated with `manifoldComplexGrassmannianDerived`. -/
@[expose] def manifoldComplexGrassmannianDerivedHom (I : ModelWithCorners ℝ E H) (q : ℕ) :
    Set ℂGrBundle[E, M, I, q] →o Set ℂGrBundle[E, M, I, q] where
  toFun := manifoldComplexGrassmannianDerived I q
  monotone' _ _ hℱ _ hv := ⟨hℱ hv.1, hv.2.trans (complexifyTangentSubmodule_mono
    (Manifold.smoothZariskiTangentSubspace_mono (image_mono hℱ) _))⟩

/-- Closedness preservation for `manifoldComplexGrassmannianDerived`. -/
theorem isClosed_manifoldComplexGrassmannianDerived (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {q : ℕ}
    {ℱ : Set ℂGrBundle[E, M, I, q]} (hℱ : IsClosed ℱ) :
    IsClosed (manifoldComplexGrassmannianDerived I q ℱ) :=
  hℱ.inter (Grassmannian.isClosed_inducedGrassmannian
    (isClosed_totalSpace_manifoldComplexZariskiTangent I
      (Grassmannian.SubspaceBundle.isClosed_support hℱ)))

/-- Transfinite sequence `ℱ^α` of complex Grassmannian derived sets on `ℂ TM`. -/
@[expose] def manifoldComplexGrassmannianDerivedIter (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) (α : Ordinal) : Set ℂGrBundle[E, M, I, q] :=
  OrdinalApprox.gfpApprox (manifoldComplexGrassmannianDerivedHom I q) ℱ α

/-- Defining formula for `manifoldComplexGrassmannianDerivedIter`. -/
theorem manifoldComplexGrassmannianDerivedIter_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) (α : Ordinal) :
    manifoldComplexGrassmannianDerivedIter I q ℱ α =
      OrdinalApprox.gfpApprox (manifoldComplexGrassmannianDerivedHom I q) ℱ α := rfl

@[simp]
theorem manifoldComplexGrassmannianDerivedIter_zero (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) :
    manifoldComplexGrassmannianDerivedIter I q ℱ 0 = ℱ :=
  OrdinalApprox.gfpApprox_zero (manifoldComplexGrassmannianDerivedHom I q)

@[simp]
theorem manifoldComplexGrassmannianDerivedIter_succ (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) (β : Ordinal) :
    manifoldComplexGrassmannianDerivedIter I q ℱ (β + 1) =
      manifoldComplexGrassmannianDerived I q (manifoldComplexGrassmannianDerivedIter I q ℱ β) :=
  OrdinalApprox.gfpApprox_add_one (manifoldComplexGrassmannianDerivedHom I q) inter_subset_left β

/-- Limit-ordinal intersection formula for `manifoldComplexGrassmannianDerivedIter`. -/
theorem manifoldComplexGrassmannianDerivedIter_of_isSuccLimit (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    manifoldComplexGrassmannianDerivedIter I q ℱ α =
      ⋂ β < α, manifoldComplexGrassmannianDerivedIter I q ℱ β :=
  gfpApprox_of_isSuccLimit_eq_iInter (manifoldComplexGrassmannianDerivedHom I q) ℱ hα

/-- Successor-ordinal intersection characterization `ℱ^(β + 1) = Gr_q^ℂ(ℂ T S_{ℱ^β}) ∩ ℱ` on
`ℂ TM`. -/
theorem manifoldComplexGrassmannianDerivedIter_succ_eq_inter (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) (β : Ordinal) :
    manifoldComplexGrassmannianDerivedIter I q ℱ (β + 1) =
      Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
        (manifoldComplexZariskiTangent I (Grassmannian.SubspaceBundle.support
          (manifoldComplexGrassmannianDerivedIter I q ℱ β))) ∩ ℱ :=
  gfpApprox_succ_eq_inter (manifoldComplexGrassmannianDerivedHom I q)
    (fun S ↦ Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
      (manifoldComplexZariskiTangent I S))
    (fun _ _ hS _ hv _ hw ↦
      complexifyTangentSubmodule_mono (Manifold.smoothZariskiTangentSubspace_mono hS _) (hv hw))
    (fun _ ↦ rfl) ℱ β

/-- Limit-ordinal intersection characterization `ℱ^α = (⋂ β < α, Gr_q^ℂ(ℂ T S_{ℱ^β})) ∩ ℱ` on
`ℂ TM`. -/
theorem manifoldComplexGrassmannianDerivedIter_limit_eq_iInter (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    manifoldComplexGrassmannianDerivedIter I q ℱ α =
      (⋂ β < α, Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
        (manifoldComplexZariskiTangent I (Grassmannian.SubspaceBundle.support
          (manifoldComplexGrassmannianDerivedIter I q ℱ β)))) ∩ ℱ :=
  gfpApprox_limit_eq_iInter (manifoldComplexGrassmannianDerivedHom I q)
    (fun S ↦ Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E)
      (manifoldComplexZariskiTangent I S))
    (fun _ _ hS _ hv _ hw ↦
      complexifyTangentSubmodule_mono (Manifold.smoothZariskiTangentSubspace_mono hS _) (hv hw))
    (fun _ ↦ rfl) ℱ hα

/-- Closedness of every transfinite iterate `manifoldComplexGrassmannianDerivedIter I q ℱ α` when
`ℱ` is closed. -/
theorem isClosed_manifoldComplexGrassmannianDerivedIter (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {q : ℕ}
    {ℱ : Set ℂGrBundle[E, M, I, q]} (hℱ : IsClosed ℱ) (α : Ordinal) :
    IsClosed (manifoldComplexGrassmannianDerivedIter I q ℱ α) :=
  gfpApprox_isClosed (manifoldComplexGrassmannianDerivedHom I q)
    (fun _ ↦ inter_subset_left) (fun _ ↦ isClosed_manifoldComplexGrassmannianDerived I) hℱ α

/-- Grassmannian core `ℭ(ℱ) = ⋂ α, ℱ^α` of `ℱ` over `ℂ TM`. -/
@[expose] def manifoldComplexGrassmannianCore (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) : Set ℂGrBundle[E, M, I, q] :=
  ⋂ α : Ordinal, manifoldComplexGrassmannianDerivedIter I q ℱ α

/-- Defining formula for `manifoldComplexGrassmannianCore`. -/
theorem manifoldComplexGrassmannianCore_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (ℱ : Set ℂGrBundle[E, M, I, q]) : manifoldComplexGrassmannianCore I q ℱ =
      ⋂ α : Ordinal, manifoldComplexGrassmannianDerivedIter I q ℱ α := rfl

@[simp, grind =]
theorem mem_manifoldComplexGrassmannianCore_iff {I : ModelWithCorners ℝ E H} {q : ℕ}
    (ℱ : Set ℂGrBundle[E, M, I, q]) (v : ℂGrBundle[E, M, I, q]) :
    v ∈ manifoldComplexGrassmannianCore I q ℱ ↔
      ∀ α : Ordinal, v ∈ manifoldComplexGrassmannianDerivedIter I q ℱ α := mem_iInter

/-- Grassmannian $q$-core `ℭ_q(𝒟) = ℭ(Gr_q^ℂ(𝒟))` of a complex tangent distribution `𝒟` on
`ℂ TM`. -/
@[expose] def manifoldComplexGrassmannianQCore (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) : Set ℂGrBundle[E, M, I, q] :=
  manifoldComplexGrassmannianCore I q
    (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟)

/-- Defining formula for `manifoldComplexGrassmannianQCore`. -/
theorem manifoldComplexGrassmannianQCore_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    manifoldComplexGrassmannianQCore I q 𝒟 = manifoldComplexGrassmannianCore I q
      (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) := rfl

@[simp, grind =]
theorem mem_manifoldComplexGrassmannianQCore_iff {I : ModelWithCorners ℝ E H} {q : ℕ}
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) (v : ℂGrBundle[E, M, I, q]) :
    v ∈ manifoldComplexGrassmannianQCore I q 𝒟 ↔ ∀ α : Ordinal,
      v ∈ manifoldComplexGrassmannianDerivedIter I q
        (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) α := mem_iInter

/-- Closedness of `manifoldComplexGrassmannianQCore I q 𝒟` when `𝒟` is closed in `ℂ TM`. -/
theorem isClosed_manifoldComplexGrassmannianQCore (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) :
    IsClosed (manifoldComplexGrassmannianQCore I q 𝒟) :=
  isClosed_iInter fun α ↦ isClosed_manifoldComplexGrassmannianDerivedIter I
    (Grassmannian.isClosed_inducedGrassmannian h𝒟) α

private lemma exists_stabilize_manifoldComplexQCore (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) :
    ∃ γ < Ordinal.omega 1,
      (∀ α ≥ γ, manifoldComplexGrassmannianDerivedIter I q
        (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) α =
        manifoldComplexGrassmannianDerivedIter I q
          (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) γ) ∧
      manifoldComplexGrassmannianQCore I q 𝒟 = manifoldComplexGrassmannianDerivedIter I q
        (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) γ := by
  let ℱ₀ := Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟
  obtain ⟨γ, hγ, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
    (manifoldComplexGrassmannianDerivedHom I q) ℱ₀ inter_subset_left
    (isClosed_manifoldComplexGrassmannianDerivedIter I
      (Grassmannian.isClosed_inducedGrassmannian h𝒟))
  refine ⟨γ, hγ, hstab, Subset.antisymm (iInter_subset _ γ) fun v hv ↦ mem_iInter.mpr fun α ↦ ?_⟩
  rcases le_total α γ with hαγ | hγα
  · exact OrdinalApprox.gfpApprox_anti_right (manifoldComplexGrassmannianDerivedHom I q)
      (x := ℱ₀) hαγ hv
  · rw [manifoldComplexGrassmannianDerivedIter_def, hstab α hγα]; exact hv

/-- At every point `p` in the support `S` of `manifoldComplexGrassmannianQCore I q 𝒟`, the fiber
intersection `𝒟 p ⊓ manifoldComplexZariskiTangent I S p` has complex dimension at least `q`. -/
theorem le_finrank_inter_manifoldComplexZariski_of_mem_support_qCore (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) {p : M}
    (hp : p ∈ Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟)) :
    q ≤ Module.finrank ℂ ↥(𝒟 p ⊓ manifoldComplexZariskiTangent I
      (Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟)) p) := by
  obtain ⟨γ, _, hstab, hcore⟩ := exists_stabilize_manifoldComplexQCore (q := q) I h𝒟
  obtain ⟨v, hv, hvp⟩ := hp
  have hv_succ : v ∈ manifoldComplexGrassmannianDerivedIter I q
      (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) (γ + 1) := by
    rw [hstab (γ + 1) (Order.le_succ γ), ← hcore]; exact hv
  rw [manifoldComplexGrassmannianDerivedIter_succ_eq_inter, ← hcore] at hv_succ
  rw [← Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff (F := TauCeti.Complexification E)
    (E := fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) (fun y : M ↦ 𝒟 y ⊓ manifoldComplexZariskiTangent I
      (Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟)) y) p]
  exact ⟨v, fun _ hw ↦ ⟨hv_succ.2 hw, hv_succ.1 hw⟩, hvp⟩

/-- The `α`-th support level `S_α` of a complex tangent distribution `𝒟` on `ℂ TM`. -/
@[expose] def manifoldComplexSupportLevel (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) (α : Ordinal) : Set M :=
  Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianDerivedIter I q
    (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) α)

/-- Defining formula for `manifoldComplexSupportLevel`. -/
theorem manifoldComplexSupportLevel_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) (α : Ordinal) :
    manifoldComplexSupportLevel I q 𝒟 α = Grassmannian.SubspaceBundle.support
      (manifoldComplexGrassmannianDerivedIter I q
        (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) α) := rfl

/-- At `α = 0`, `manifoldComplexSupportLevel I q 𝒟 0` is the support of
`Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟`. -/
@[simp]
theorem manifoldComplexSupportLevel_zero (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    manifoldComplexSupportLevel I q 𝒟 0 = Grassmannian.SubspaceBundle.support
      (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) := by
  rw [manifoldComplexSupportLevel_def, manifoldComplexGrassmannianDerivedIter_zero]

/-- Antitonicity of `manifoldComplexSupportLevel I q 𝒟` in the ordinal `α`. -/
theorem manifoldComplexSupportLevel_anti (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    Antitone (manifoldComplexSupportLevel I q 𝒟) := fun _ _ h ↦
  image_mono (OrdinalApprox.gfpApprox_anti_right (manifoldComplexGrassmannianDerivedHom I q) h)

/-- Closedness of each support level `manifoldComplexSupportLevel I q 𝒟 α` when `𝒟` is closed. -/
theorem isClosed_manifoldComplexSupportLevel (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) :
    IsClosed (manifoldComplexSupportLevel I q 𝒟 α) :=
  Grassmannian.SubspaceBundle.isClosed_support (isClosed_manifoldComplexGrassmannianDerivedIter I
    (Grassmannian.isClosed_inducedGrassmannian h𝒟) α)

/-- Each difference stratum `S_α \ S_{α+1}` of `manifoldComplexSupportLevel` is locally closed. -/
theorem isLocallyClosed_manifoldComplexSupportLevel_diff (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) : IsLocallyClosed
      (manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) :=
  ⟨(manifoldComplexSupportLevel I q 𝒟 (α + 1))ᶜ, manifoldComplexSupportLevel I q 𝒟 α,
    (isClosed_manifoldComplexSupportLevel I h𝒟 (α + 1)).isOpen_compl,
    isClosed_manifoldComplexSupportLevel I h𝒟 α, sdiff_eq_compl_inter⟩

/-- The set `A` of countable ordinals `α < Ordinal.omega 1` at which `S_α ≠ S_{α+1}` for a complex
distribution `𝒟` on `ℂ TM`. -/
@[expose] def manifoldComplexDiffOrdinals (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) : Set Ordinal :=
  {α < Ordinal.omega 1 |
    manifoldComplexSupportLevel I q 𝒟 α ≠ manifoldComplexSupportLevel I q 𝒟 (α + 1)}

/-- Defining formula for `manifoldComplexDiffOrdinals`. -/
theorem manifoldComplexDiffOrdinals_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    manifoldComplexDiffOrdinals I q 𝒟 = {α < Ordinal.omega 1 |
      manifoldComplexSupportLevel I q 𝒟 α ≠ manifoldComplexSupportLevel I q 𝒟 (α + 1)} := rfl

/-- Countability of `manifoldComplexDiffOrdinals I q 𝒟` for a closed complex distribution `𝒟` on a
second-countable smooth manifold. -/
theorem countable_manifoldComplexDiffOrdinals (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) :
    (manifoldComplexDiffOrdinals I q 𝒟).Countable := by
  simpa only [manifoldComplexDiffOrdinals_def, manifoldComplexSupportLevel_def,
    manifoldComplexGrassmannianDerivedIter_def] using
    countable_gfpApprox_supportDiff (manifoldComplexGrassmannianDerivedHom I q)
      (fun _ ↦ inter_subset_left) (fun _ ↦ isClosed_manifoldComplexGrassmannianDerived I)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟)

/-- Disjointness of `Set.univ \ S_0` from every difference stratum `S_α \ S_{α+1}`. -/
theorem disjoint_compl_supportLevel_zero_manifoldComplexSupportLevel_diff
    (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) (α : Ordinal) :
    Disjoint (Set.univ \ manifoldComplexSupportLevel I q 𝒟 0)
      (manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) := by
  refine Set.disjoint_left.mpr fun _ hx0 hxα ↦ ?_
  have h0 := manifoldComplexSupportLevel_anti I q 𝒟 (zero_le : (0 : Ordinal) ≤ α) hxα.1
  have hx0' := hx0.2; rw [manifoldComplexSupportLevel_zero] at h0 hx0'; exact hx0' h0

/-- Pairwise disjointness of the transfinite difference strata `S_α \ S_{α+1}` across ordinals. -/
theorem pairwise_disjoint_manifoldComplexSupportLevel_diff (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    Pairwise (Function.onFun Disjoint fun α : Ordinal ↦
      manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) := by
  intro α β hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hxα hxβ ↦ hxα.2 (manifoldComplexSupportLevel_anti I q 𝒟
      (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlt) hxβ.1)
  · exact Set.disjoint_left.mpr fun _ hxα hxβ ↦ hxβ.2 (manifoldComplexSupportLevel_anti I q 𝒟
      (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt) hxα.1)

/-- Transfinite decomposition of `M` into `(M \ S_0)`, the countable union of difference strata
`S_α \ S_{α+1}` (`α ∈ A`), and the support of `manifoldComplexGrassmannianQCore I q 𝒟`. -/
theorem univ_eq_union_manifoldComplexSupportDiff_union_support_qCore
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) :
    (Set.univ : Set M) = (Set.univ \ manifoldComplexSupportLevel I q 𝒟 0) ∪
      (⋃ α ∈ manifoldComplexDiffOrdinals I q 𝒟,
        manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) ∪
      Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟) := by
  simpa only [manifoldComplexSupportLevel_def, manifoldComplexDiffOrdinals_def,
    manifoldComplexGrassmannianQCore_def, manifoldComplexGrassmannianCore_def,
    manifoldComplexGrassmannianDerivedIter_def, OrdinalApprox.gfpApprox_zero] using
    univ_eq_union_gfpApprox_supportDiff_union_support_core
      (manifoldComplexGrassmannianDerivedHom I q)
      (fun _ ↦ inter_subset_left) (fun _ ↦ isClosed_manifoldComplexGrassmannianDerived I)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟)

/-- Tangent vectors to a set `F` lie in the kernel of `mfderiv` of any smooth map vanishing on
`F`. -/
theorem submanifoldTangentSubspace_le_ker_mfderiv_of_vanish (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {r : ℕ∞ω} (hr : 1 ≤ r) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F U : Set M} {g : M → G} (hU : IsOpen U) (hg : ContMDiffOn I 𝓘(ℝ, G) r g U)
    (hgF : ∀ z ∈ F, g z = 0) {y : M} (hyU : y ∈ U) :
    Manifold.submanifoldTangentSubspace I F y ≤
      LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
  rw [Manifold.submanifoldTangentSubspace_def]; refine Submodule.span_le.2 fun v hv ↦ ?_
  change mfderiv I 𝓘(ℝ, G) g y v = 0
  let φ : E → G := g ∘ (extChartAt I y).symm
  let p : E := extChartAt I y y
  have hmd : MDifferentiableAt I 𝓘(ℝ, G) g y :=
    (hg.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr)
  have hφ_diff : DifferentiableAt ℝ φ p := by
    have h1 := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ] at h1; exact h1
  have hmf_eq : mfderiv I 𝓘(ℝ, G) g y v = fderiv ℝ φ p v := by
    rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]; rfl
  rw [hmf_eq]; change (fderiv ℝ φ p v : G) = (0 : G)
  obtain ⟨α, l, hl, c, w, hw0, hmem, hcw⟩ := exists_fun_of_mem_tangentConeAt hv
  have hpw : Tendsto (fun n ↦ p + w n) l (𝓝 p) := by
    simpa only [add_zero] using tendsto_const_nhds.add hw0
  have hφ_zero : ∀ z ∈ extChartAt I y '' (F ∩ (extChartAt I y).source), φ z = 0 := by
    rintro z ⟨x', ⟨hx'F, hx'src⟩, rfl⟩
    simp only [φ, Function.comp_apply, (extChartAt I y).left_inv hx'src]; exact hgF x' hx'F
  have hφp : φ p = 0 := tendsto_nhds_unique (hφ_diff.continuousAt.tendsto.comp hpw)
    (tendsto_const_nhds.congr' (hmem.mono fun n hn ↦ (hφ_zero _ hn).symm))
  rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add (α := ℝ) fun ε hε ↦ ?_; rw [zero_add]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have ho_n : ∀ᶠ n in l, ‖φ (p + w n) - φ p - fderiv ℝ φ p (w n)‖ ≤ δ * ‖w n‖ := by
    filter_upwards [hpw.eventually (hφ_diff.hasFDerivAt.isLittleO.def hδ)] with n hn
    have hsub : p + w n - p = w n := by abel
    rwa [hsub] at hn
  have hbound : ∀ᶠ n in l, ‖fderiv ℝ φ p (c n • w n)‖ ≤ δ * ‖c n • w n‖ := by
    filter_upwards [hmem, ho_n] with n hwn hle
    rw [hφ_zero _ hwn, hφp, sub_zero, zero_sub, norm_neg] at hle
    calc ‖fderiv ℝ φ p (c n • w n)‖
        = ‖c n‖ * ‖fderiv ℝ φ p (w n)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c n‖ * (δ * ‖w n‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = δ * ‖c n • w n‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
  calc ‖fderiv ℝ φ p v‖ ≤ δ * ‖v‖ := le_of_tendsto_of_tendsto
        (((fderiv ℝ φ p).continuous.norm).continuousAt.tendsto.comp hcw)
        (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hcw)) hbound
    _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Initial-stratum dimension bound on `ℂ TM`: for every `x ∈ Set.univ \ S_0`, there exist an
open neighborhood `U ⊆ Set.univ \ S_0` of `x` and a full-dimensional embedded submanifold
`F = U` such that `dim_ℂ (𝒟_y ∩ ℂ T_y F) < q` for all `y ∈ U`. -/
theorem manifoldComplex_exists_local_submanifold_finrank_inter_lt_zero
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    {q : ℕ} {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj})
    {x : M} (hx : x ∈ Set.univ \ manifoldComplexSupportLevel I q 𝒟 0) :
    ∃ (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Set.univ \ manifoldComplexSupportLevel I q 𝒟 0 ∧ F = U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E) F ∧
      ∀ y ∈ U, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q := by
  have hx0 : x ∉ Grassmannian.SubspaceBundle.support (E := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace I y)
      (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification E) 𝒟) := by
    simpa only [manifoldComplexSupportLevel_def,
      manifoldComplexGrassmannianDerivedIter_zero] using hx.2
  obtain ⟨U₀, hU₀_nhds, hlt⟩ := (Grassmannian.notMem_support_inducedGrassmannian_iff h𝒟 x).mp hx0
  obtain ⟨U, hUU₀, hU_open, hxU⟩ := mem_nhds_iff.mp hU₀_nhds
  refine ⟨U, U, hU_open, hxU, fun y hyU ↦ ⟨mem_univ y, ?_⟩, rfl,
    Manifold.isEmbeddedSubmanifold_isOpen hU_open, fun y hyU ↦ ?_⟩
  · rw [manifoldComplexSupportLevel_def, manifoldComplexGrassmannianDerivedIter_zero,
      Grassmannian.mem_support_inducedGrassmannian_iff, not_le]
    exact hlt y (hUU₀ hyU)
  · exact (Submodule.finrank_mono
      (inf_le_left : 𝒟 y ⊓ manifoldComplexSubmanifoldTangent I U y ≤ 𝒟 y)).trans_lt
      (hlt y (hUU₀ hyU))

/-- Local submanifold dimension bound on `ℂ TM`: for every `x ∈ S_α \ S_{α+1}`, there exist a
dimension `d`, an open neighborhood `U` of `x` disjoint from `S_{α+1}`, and a `d`-dimensional
`C^∞` embedded submanifold `F ⊆ U` containing `S_α ∩ U` (hence `(S_α \ S_{α+1}) ∩ U ⊆ F`) such
that `dim_ℂ (𝒟_y ∩ ℂ T_y F) < q` for all `y ∈ U`. -/
theorem manifoldComplex_exists_local_submanifold_finrank_inter_lt
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) {α : Ordinal} {x : M}
    (hx : x ∈ manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) :
    ∃ (d : ℕ) (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ Disjoint U (manifoldComplexSupportLevel I q 𝒟 (α + 1)) ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ d F ∧ manifoldComplexSupportLevel I q 𝒟 α ∩ U ⊆ F ∧
      (manifoldComplexSupportLevel I q 𝒟 α \ manifoldComplexSupportLevel I q 𝒟 (α + 1)) ∩ U ⊆ F ∧
      ∀ y ∈ U, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q := by
  let Fc := TauCeti.Complexification E
  set Sα := manifoldComplexSupportLevel I q 𝒟 α
  set Sα1 := manifoldComplexSupportLevel I q 𝒟 (α + 1)
  have hxSα : x ∈ Sα := hx.1
  have hfin_x : Module.finrank ℂ ↥(𝒟 x ⊓ manifoldComplexZariskiTangent I Sα x) < q := by
    rw [← not_le, ← Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff (F := Fc)
      (E := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace I y)
      (fun y : M ↦ 𝒟 y ⊓ manifoldComplexZariskiTangent I Sα y) x]
    rintro ⟨p, hp, hpx⟩; apply hx.2
    change x ∈ manifoldComplexSupportLevel I q 𝒟 (α + 1)
    rw [manifoldComplexSupportLevel_def, manifoldComplexGrassmannianDerivedIter_succ_eq_inter]
    exact ⟨p, ⟨fun _ hv ↦ (hp hv).2, fun _ hv ↦ (hp hv).1⟩, hpx⟩
  set d := Module.finrank ℝ (Manifold.smoothZariskiTangentSubspace I Sα x)
  obtain ⟨U₀, F₀, hU₀_open, hxU₀, _, hF₀_emb, hS_sub, hF₀_tan⟩ :=
    Manifold.exists_isEmbeddedSubmanifold_superset_tangent_eq (I := I) hxSα
  set r := Module.finrank ℝ E - d
  obtain ⟨W, g, hW_open, hxW, hg_smooth, hFW, _, hker_x⟩ :=
    hF₀_emb.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞) (hS_sub ⟨hxSα, hxU₀⟩)
  set e := trivializationAt E (TangentSpace I) x
  let B₀ : Set M := U₀ ∩ W ∩ e.baseSet
  have hB₀_open : IsOpen B₀ := (hU₀_open.inter hW_open).inter e.open_baseSet
  have hxB₀ : x ∈ B₀ := ⟨⟨hxU₀, hxW⟩, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hec_base : ∀ y : B₀, y.1 ∈ e.complexification.baseSet := fun y ↦ by
    rw [e.baseSet_complexification]; exact y.2.2
  let 𝒢 : ∀ y : B₀, Submodule ℂ Fc := fun y ↦
    (𝒟 y.1 ⊓ complexifyTangentSubmodule
      (LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g y.1).toLinearMap)).comap
      (e.complexification.linearEquivAt ℂ y.1 (hec_base y)).symm.toLinearMap
  have h𝒢_closed : IsClosed {z : TotalSpace Fc (Bundle.Trivial B₀ Fc) | z.2 ∈ 𝒢 z.proj} := by
    let TB := TotalSpace Fc (Bundle.Trivial B₀ Fc)
    have hsnd_cont : Continuous (fun z : TB ↦ z.2) := continuous_snd_trivial_totalSpace
    have hproj_cont : Continuous (fun z : TB ↦ z.proj.1) :=
      continuous_subtype_val.comp (FiberBundle.continuous_proj Fc (Bundle.Trivial B₀ Fc))
    have hmap_cont : Continuous fun z : TB ↦
        TotalSpace.mk' Fc (E := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace I y) z.proj.1
          (e.complexification.symm z.proj.1 z.2) :=
      e.complexification.continuousOn_symm.comp_continuous (hproj_cont.prodMk hsnd_cont)
        fun z ↦ ⟨hec_base z.proj, mem_univ _⟩
    let snd_r : TangentBundle 𝓘(ℝ, Fin r → ℝ) (Fin r → ℝ) → (Fin r → ℝ) := fun p ↦ p.2
    have hsnd_r : Continuous snd_r := (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin r → ℝ)).continuous).congr fun _ ↦ rfl
    have hdg_cont : ∀ v_fn : TB → E, Continuous v_fn → Continuous (fun z : TB ↦
        mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1 (e.symm z.proj.1 (v_fn z))) := fun v_fn hv_cont ↦ by
      let liftT : TB → TangentBundle I M :=
        fun z ↦ TotalSpace.mk' E z.proj.1 (e.symm z.proj.1 (v_fn z))
      have hlift_cont : Continuous liftT := e.continuousOn_symm.comp_continuous
        (hproj_cont.prodMk hv_cont) fun z ↦ ⟨z.proj.2.2, mem_univ _⟩
      change Continuous (snd_r ∘ tangentMap I 𝓘(ℝ, Fin r → ℝ) g ∘ liftT)
      exact continuous_iff_continuousAt.mpr fun z₀ ↦ hsnd_r.continuousAt.comp
        (((hg_smooth.contMDiffAt (hW_open.mem_nhds z₀.proj.2.1.2)).continuousAt_tangentMap
          (by simp)).comp hlift_cont.continuousAt)
    have hsnd_re : Continuous fun z : TB ↦ z.2.re :=
      ((TauCeti.Complexification.reCLM E).continuous.comp hsnd_cont).congr
        fun z ↦ TauCeti.Complexification.reCLM_apply z.2
    have hsnd_im : Continuous fun z : TB ↦ z.2.im :=
      ((TauCeti.Complexification.imCLM E).continuous.comp hsnd_cont).congr
        fun z ↦ TauCeti.Complexification.imCLM_apply z.2
    let dg_re : TB → (Fin r → ℝ) :=
      fun z ↦ mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1 (e.symm z.proj.1 z.2.re)
    let dg_im : TB → (Fin r → ℝ) :=
      fun z ↦ mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1 (e.symm z.proj.1 z.2.im)
    have heq : {z : TB | z.2 ∈ 𝒢 z.proj} =
        ((fun z : TB ↦ TotalSpace.mk' Fc (E := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace I y) z.proj.1
            (e.complexification.symm z.proj.1 z.2)) ⁻¹'
          {p : TotalSpace Fc (fun y : M ↦ ℂ ⊗[ℝ] TangentSpace I y) | p.2 ∈ 𝒟 p.proj}) ∩
        (dg_re ⁻¹' ({0} : Set (Fin r → ℝ))) ∩ (dg_im ⁻¹' ({0} : Set (Fin r → ℝ))) := by
      ext z
      simp only [𝒢, mem_ofPred_eq, Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_inf,
        mem_complexifyTangentSubmodule_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        e.complexification.linearEquivAt_symm_apply z.proj.1 (hec_base z.proj),
        e.complexification_symm_apply z.proj.2.2, mem_inter_iff, mem_preimage, mem_singleton_iff]
      have hre_p : TauCeti.realPart (TangentSpace I z.proj.1)
          ((1 : ℂ) ⊗ₜ[ℝ] e.symm z.proj.1 z.2.re + Complex.I ⊗ₜ[ℝ] e.symm z.proj.1 z.2.im) =
          e.symm z.proj.1 z.2.re := by
        rw [map_add, TauCeti.realPart_one_tmul, TauCeti.realPart_tmul, Complex.I_re,
          zero_smul, add_zero]
      have him_p : TauCeti.imaginaryPart (TangentSpace I z.proj.1)
          ((1 : ℂ) ⊗ₜ[ℝ] e.symm z.proj.1 z.2.re + Complex.I ⊗ₜ[ℝ] e.symm z.proj.1 z.2.im) =
          e.symm z.proj.1 z.2.im := by
        rw [map_add, TauCeti.imaginaryPart_tmul, Complex.one_im, zero_smul, zero_add,
          TauCeti.imaginaryPart_tmul, Complex.I_im, one_smul]
      rw [hre_p, him_p, ← and_assoc]; rfl
    rw [heq]
    exact ((h𝒟.preimage hmap_cont).inter (isClosed_singleton.preimage
      (hdg_cont _ hsnd_re))).inter (isClosed_singleton.preimage (hdg_cont _ hsnd_im))
  have h𝒢_finrank : ∀ y : B₀, Module.finrank ℂ (𝒢 y) = Module.finrank ℂ ↥(𝒟 y.1 ⊓
      complexifyTangentSubmodule (LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g y.1).toLinearMap)) :=
    fun y ↦ ((e.complexification.linearEquivAt ℂ y.1 (hec_base y)).symm.ofSubmodule' _).finrank_eq
  let V_open : Set B₀ := {y : B₀ | Module.finrank ℂ (𝒢 y) < q}
  have hx_mem_V : (⟨x, hxB₀⟩ : B₀) ∈ V_open := by
    change Module.finrank ℂ (𝒢 ⟨x, hxB₀⟩) < q; rw [h𝒢_finrank, hker_x, hF₀_tan]; exact hfin_x
  let U₁ : Set M := (Subtype.val : B₀ → M) '' V_open
  have hU₁_open : IsOpen U₁ :=
    hB₀_open.isOpenMap_subtype_val V_open (Grassmannian.isOpen_setOf_finrank_lt h𝒢_closed)
  have hU₁W : U₁ ⊆ W := by rintro _ ⟨y, _, rfl⟩; exact y.2.1.2
  let U : Set M := U₁ ∩ Sα1ᶜ
  let F : Set M := F₀ ∩ U
  have hU_open : IsOpen U :=
    hU₁_open.inter (isClosed_manifoldComplexSupportLevel I h𝒟 (α + 1)).isOpen_compl
  have hgF : ∀ z ∈ F, g z = 0 := fun z ⟨hzF₀, hzU₁, _⟩ ↦ by
    have hzFW : z ∈ F₀ ∩ W := ⟨hzF₀, hU₁W hzU₁⟩; rw [hFW] at hzFW; exact hzFW.2
  have hSUF : Sα ∩ U ⊆ F := fun z ⟨hzS, ⟨y, hyV, hyz⟩, hznot⟩ ↦
    ⟨hS_sub ⟨hzS, hyz ▸ y.2.1.1⟩, ⟨y, hyV, hyz⟩, hznot⟩
  refine ⟨d, U, F, hU_open, ⟨⟨⟨x, hxB₀⟩, hx_mem_V, rfl⟩, hx.2⟩,
    Set.disjoint_left.mpr (fun _ hzU hzS1 ↦ hzU.2 hzS1), inter_subset_right,
    Manifold.isEmbeddedSubmanifold_inter_isOpen hF₀_emb hU_open,
    hSUF, fun z ⟨hzdiff, hzU⟩ ↦ hSUF ⟨hzdiff.1, hzU⟩, fun y hyU ↦ ?_⟩
  obtain ⟨⟨yB, hyBV, rfl⟩, _⟩ := hyU
  have hlt_y : Module.finrank ℂ ↥(𝒟 yB.1 ⊓ complexifyTangentSubmodule
      (LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g yB.1).toLinearMap)) < q := by
    rw [← h𝒢_finrank yB]; exact hyBV
  have htan_le := complexifyTangentSubmodule_mono
    (submanifoldTangentSubspace_le_ker_mfderiv_of_vanish I
      (by simp : (1 : ℕ∞ω) ≤ ∞) hW_open hg_smooth hgF (hU₁W ⟨yB, hyBV, rfl⟩))
  exact (Submodule.finrank_mono (inf_le_inf_left (𝒟 yB.1) htan_le)).trans_lt hlt_y

end ManifoldComplexCore

/-! ### 3. Countable $q$-regularity and characterization via the Grassmannian $q$-core -/

section CountableRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth manifold `(M, I)` is **countably $q$-regular** with respect to a complex tangent
distribution `𝒟` on `ℂ TM` if `M` admits a countable pairwise-disjoint locally closed partition
`M = ⋃ α : J, Z α` such that near every `p ∈ Z α` there is an embedded smooth submanifold `F ⊆ M`
containing a neighborhood `Z α ∩ U` of `p` in `Z α` on which `dim_ℂ (𝒟_y ∩ ℂ T_y F) < q` for all
`y ∈ F`. -/
@[expose] def IsCountablyQRegular (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) : Prop :=
  ∃ (J : Type) (_ : Countable J) (Z : J → Set M),
    Pairwise (Function.onFun Disjoint Z) ∧ (⋃ α : J, Z α) = Set.univ ∧
    (∀ α : J, IsLocallyClosed (Z α)) ∧
    ∀ (α : J), ∀ p ∈ Z α, ∃ (d : ℕ) (F U : Set M),
      Manifold.IsEmbeddedSubmanifold I ∞ d F ∧ IsOpen U ∧ p ∈ U ∧ Z α ∩ U ⊆ F ∧
      ∀ y ∈ F, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q

/-- Defining formula for `IsCountablyQRegular`. -/
theorem isCountablyQRegular_def (I : ModelWithCorners ℝ E H) (q : ℕ)
    (𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)) : IsCountablyQRegular I q 𝒟 =
      (∃ (J : Type) (_ : Countable J) (Z : J → Set M),
        Pairwise (Function.onFun Disjoint Z) ∧ (⋃ α : J, Z α) = Set.univ ∧
        (∀ α : J, IsLocallyClosed (Z α)) ∧ ∀ (α : J), ∀ p ∈ Z α, ∃ (d : ℕ) (F U : Set M),
          Manifold.IsEmbeddedSubmanifold I ∞ d F ∧ IsOpen U ∧ p ∈ U ∧ Z α ∩ U ⊆ F ∧
          ∀ y ∈ F, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q) := rfl

@[simp]
theorem isCountablyQRegular_iff {I : ModelWithCorners ℝ E H} {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)} : IsCountablyQRegular I q 𝒟 ↔
      ∃ (J : Type) (_ : Countable J) (Z : J → Set M),
        Pairwise (Function.onFun Disjoint Z) ∧ (⋃ α : J, Z α) = Set.univ ∧
        (∀ α : J, IsLocallyClosed (Z α)) ∧ ∀ (α : J), ∀ p ∈ Z α, ∃ (d : ℕ) (F U : Set M),
          Manifold.IsEmbeddedSubmanifold I ∞ d F ∧ IsOpen U ∧ p ∈ U ∧ Z α ∩ U ⊆ F ∧
          ∀ y ∈ F, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q := Iff.rfl

/-- Universe-polymorphic reindexing equivalence for `IsCountablyQRegular`: any countable index type
`J : Type w` can be reindexed over a countable type in `Type 0` and conversely. -/
theorem isCountablyQRegular_iff_exists_typeUniv.{w} {I : ModelWithCorners ℝ E H} {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)} : IsCountablyQRegular I q 𝒟 ↔
      ∃ (J : Type w) (_ : Countable J) (Z : J → Set M),
        Pairwise (Function.onFun Disjoint Z) ∧ (⋃ α : J, Z α) = Set.univ ∧
        (∀ α : J, IsLocallyClosed (Z α)) ∧ ∀ (α : J), ∀ p ∈ Z α, ∃ (d : ℕ) (F U : Set M),
          Manifold.IsEmbeddedSubmanifold I ∞ d F ∧ IsOpen U ∧ p ∈ U ∧ Z α ∩ U ⊆ F ∧
          ∀ y ∈ F, Module.finrank ℂ ↥(𝒟 y ⊓ manifoldComplexSubmanifoldTangent I F y) < q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ, Z, hdisj, huniv, hlc, hsub⟩
    refine ⟨ULift.{w} J, inferInstance, fun α ↦ Z α.down,
      fun α β hne ↦ hdisj (fun h ↦ hne (congrArg ULift.up h)), ?_,
      fun α ↦ hlc α.down, fun α ↦ hsub α.down⟩
    rw [← huniv]; ext x; simp only [mem_iUnion, ULift.exists]
  · rintro ⟨J, hJ, Z, hdisj, huniv, hlc, hsub⟩
    obtain ⟨ι, hι⟩ := Countable.exists_injective_nat J
    let e : J ≃ Set.range ι := Equiv.ofInjective ι hι
    refine ⟨Set.range ι, inferInstance, fun k ↦ Z (e.symm k),
      fun k₁ k₂ hne ↦ hdisj (e.symm.injective.ne hne), ?_,
      fun k ↦ hlc (e.symm k), fun k ↦ hsub (e.symm k)⟩
    rw [← huniv]; ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨j, hj⟩ ↦ ⟨e j, by rwa [e.symm_apply_apply]⟩⟩

/-- Equivalence of countable $q$-regularity and emptiness of the Grassmannian $q$-core: a smooth
Hausdorff second-countable boundaryless manifold `(M, I)` is countably $q$-regular with respect to
a closed complex tangent distribution `𝒟` on `ℂ TM` if and only if
`manifoldComplexGrassmannianQCore I q 𝒟 = ∅`. -/
theorem isCountablyQRegular_iff_manifoldComplexGrassmannianQCore_eq_empty
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (h𝒟 : IsClosed {z : ℂTBundle[E, M, I] | z.2 ∈ 𝒟 z.proj}) :
    IsCountablyQRegular I q 𝒟 ↔ manifoldComplexGrassmannianQCore I q 𝒟 = ∅ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ, Z, -, huniv, hlc, hsub⟩
    by_contra hne_core
    obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_core
    let S : Set M := Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟)
    have hS_closed : IsClosed S :=
      Grassmannian.SubspaceBundle.isClosed_support (isClosed_manifoldComplexGrassmannianQCore I h𝒟)
    have : Nonempty ↥S := ⟨⟨v₀.proj, v₀, hv₀, rfl⟩⟩
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have : LocallyCompactSpace ↥S := hS_closed.locallyCompactSpace
    let W : J → Set ↥S := fun α ↦ (Subtype.val : ↥S → M) ⁻¹' (Z α)
    have hW_cover : (⋃ α : J, closure (W α)) = Set.univ := by
      apply Subset.antisymm (subset_univ _); intro y _
      have hyM : y.1 ∈ (Set.univ : Set M) := mem_univ y.1
      rw [← huniv, mem_iUnion] at hyM; obtain ⟨α, hyα⟩ := hyM
      exact mem_iUnion.mpr ⟨α, subset_closure hyα⟩
    obtain ⟨α, q_S, hq_S⟩ :=
      nonempty_interior_of_iUnion_of_closed (fun α ↦ isClosed_closure) hW_cover
    obtain ⟨O_M, C_M, hO_open, hC_closed, hZ_eq⟩ := hlc α
    let O' : Set ↥S := (Subtype.val : ↥S → M) ⁻¹' O_M
    let C' : Set ↥S := (Subtype.val : ↥S → M) ⁻¹' C_M
    have hW_eq : W α = O' ∩ C' := by change Subtype.val ⁻¹' Z α = _; rw [hZ_eq]; rfl
    have hcl_sub : closure (W α) ⊆ C' :=
      closure_minimal (hW_eq ▸ inter_subset_right) (hC_closed.preimage continuous_subtype_val)
    obtain ⟨p_S, hp_int, hp_W⟩ :=
      mem_closure_iff.mp (interior_subset hq_S) (interior (closure (W α))) isOpen_interior hq_S
    let U_S : Set ↥S := interior (closure (W α)) ∩ O'
    have hU_S_open : IsOpen U_S := isOpen_interior.inter (hO_open.preimage continuous_subtype_val)
    have hp_U_S : p_S ∈ U_S := ⟨hp_int, (hW_eq ▸ hp_W).1⟩
    have hU_S_sub : U_S ⊆ W α := fun _ ⟨hu_int, hu_O⟩ ↦
      hW_eq.symm ▸ ⟨hu_O, hcl_sub (interior_subset hu_int)⟩
    obtain ⟨G_M, hG_open, hG_pre⟩ := isOpen_induced_iff.mp hU_S_open
    let p : M := p_S.1
    have hpG : p ∈ G_M := (hG_pre.symm ▸ hp_U_S : p_S ∈ Subtype.val ⁻¹' G_M)
    obtain ⟨d, F, H_M, hF_emb, hH_open, hpH, hZH_sub, hlt_F⟩ := hsub α p hp_W
    have hpF : p ∈ F := hZH_sub ⟨hp_W, hpH⟩
    have hSG_eq : S ∩ G_M = (Z α ∩ S) ∩ G_M := by
      ext y; simp only [mem_inter_iff]
      exact ⟨fun ⟨hyS, hyG⟩ ↦ ⟨⟨hU_S_sub (hG_pre ▸ hyG : (⟨y, hyS⟩ : ↥S) ∈ U_S), hyS⟩, hyG⟩,
        fun ⟨⟨_, hyS⟩, hyG⟩ ↦ ⟨hyS, hyG⟩⟩
    have hZar_le : Manifold.smoothZariskiTangentSubspace I S p ≤
        Manifold.submanifoldTangentSubspace I F p := by
      calc Manifold.smoothZariskiTangentSubspace I S p
          = Manifold.smoothZariskiTangentSubspace I (Z α ∩ S) p :=
              Manifold.smoothZariskiTangentSubspace_eq_of_inter_eq hG_open hpG hSG_eq
        _ ≤ Manifold.smoothZariskiTangentSubspace I (Z α) p :=
              Manifold.smoothZariskiTangentSubspace_mono inter_subset_left p
        _ = Manifold.smoothZariskiTangentSubspace I (Z α ∩ H_M) p :=
              (Manifold.smoothZariskiTangentSubspace_inter_isOpen hH_open hpH).symm
        _ ≤ Manifold.smoothZariskiTangentSubspace I F p :=
              Manifold.smoothZariskiTangentSubspace_mono hZH_sub p
        _ = Manifold.submanifoldTangentSubspace I F p :=
              Manifold.smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace hF_emb hpF
    have hge_q := le_finrank_inter_manifoldComplexZariski_of_mem_support_qCore I h𝒟 p_S.2
    have hle_lt := (Submodule.finrank_mono
      (inf_le_inf_left (𝒟 p) (complexifyTangentSubmodule_mono hZar_le))).trans_lt (hlt_F p hpF)
    exact not_lt_of_ge hge_q hle_lt
  · intro hcore_empty
    apply (isCountablyQRegular_iff_exists_typeUniv (I := I)).mpr
    let A : Set Ordinal := manifoldComplexDiffOrdinals I q 𝒟
    have : Countable ↥A := (countable_manifoldComplexDiffOrdinals I h𝒟).to_subtype
    let Z : Option ↥A → Set M := fun idx ↦ match idx with
      | none => Set.univ \ manifoldComplexSupportLevel I q 𝒟 (0 : Ordinal)
      | some α =>
          manifoldComplexSupportLevel I q 𝒟 α.1 \ manifoldComplexSupportLevel I q 𝒟 (α.1 + 1)
    refine ⟨Option ↥A, inferInstance, Z, ?_, ?_, ?_, ?_⟩
    · intro i j hij; cases i with
      | none =>
        cases j with
        | none => exact absurd rfl hij
        | some β =>
          simpa only [Z, manifoldComplexSupportLevel_zero] using
            disjoint_compl_supportLevel_zero_manifoldComplexSupportLevel_diff I q 𝒟 β.1
      | some α =>
        cases j with
        | none =>
          simpa only [Z, manifoldComplexSupportLevel_zero] using
            (disjoint_compl_supportLevel_zero_manifoldComplexSupportLevel_diff I q 𝒟 α.1).symm
        | some β =>
          exact pairwise_disjoint_manifoldComplexSupportLevel_diff I q 𝒟
            (fun h ↦ hij (congrArg some (Subtype.ext h)))
    · have hdecomp := univ_eq_union_manifoldComplexSupportDiff_union_support_qCore (q := q) I h𝒟
      have hsupp_empty :
          Grassmannian.SubspaceBundle.support (manifoldComplexGrassmannianQCore I q 𝒟) = ∅ := by
        rw [hcore_empty]; exact Set.image_empty _
      rw [hsupp_empty, union_empty] at hdecomp
      apply Subset.antisymm (subset_univ _); intro x hx; rw [hdecomp] at hx
      rcases hx with hx0 | hxA
      · refine mem_iUnion.mpr ⟨none, ?_⟩; simpa only [Z, manifoldComplexSupportLevel_zero] using hx0
      · rw [mem_iUnion₂] at hxA; rcases hxA with ⟨α, hαA, hxα⟩
        exact mem_iUnion.mpr ⟨some ⟨α, hαA⟩, hxα⟩
    · intro idx; cases idx with
      | none => refine ⟨(manifoldComplexSupportLevel I q 𝒟 (0 : Ordinal))ᶜ, Set.univ,
          (isClosed_manifoldComplexSupportLevel I h𝒟 (0 : Ordinal)).isOpen_compl,
          isClosed_univ, ?_⟩; dsimp only [Z]; ext x; simp
      | some α => exact isLocallyClosed_manifoldComplexSupportLevel_diff I h𝒟 α.1
    · intro idx p hp; cases idx with
      | none =>
        have hp0 : p ∈ Set.univ \ manifoldComplexSupportLevel I q 𝒟 (0 : Ordinal) := by
          simpa only [Z, manifoldComplexSupportLevel_zero] using hp
        obtain ⟨U, F, hU_open, hpU, _, hFU_eq, hF_emb, hlt⟩ :=
          manifoldComplex_exists_local_submanifold_finrank_inter_lt_zero I h𝒟 hp0
        subst hFU_eq
        exact ⟨Module.finrank ℝ E, F, F, hF_emb, hU_open, hpU, inter_subset_right, hlt⟩
      | some α =>
        obtain ⟨d, U, F, hU_open, hpU, _, hFU, hF_emb, _, hZ_sub, hlt⟩ :=
          manifoldComplex_exists_local_submanifold_finrank_inter_lt I h𝒟 hp
        exact ⟨d, F, U, hF_emb, hU_open, hpU, hZ_sub, fun y hyF ↦ hlt y (hFU hyF)⟩

end CountableRegularity

end Papers.arxiv_2505_17693
