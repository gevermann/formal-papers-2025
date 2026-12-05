module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Optimization.Conic.HermitianSemidefinite
import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lifts, Realizations, and Noncommutative Slack Factorizations for Operator Systems

Formalization of Section 3 of Markus Dannemüller and Tim Netzer, *Lifts of Operator Systems*
(`arXiv:2508.15348v1`): realizations, lifts, free spectrahedra/spectrahedrops, noncommutative slack
operators and `T`-factorizations, the lift–factorization theorem in arbitrary dimension, facial
reduction for `P^d`, repaired finite-dimensional lift criteria for `C^min`, linear factorizations,
and the simplex and polyhedral cone examples.

## Main declarations

Inside `namespace Papers.arxiv_2508_15348.OperatorSystem`:

- **Realizations, lifts, and free spectrahedra**: `IsOpSysRealization`, `IsProperOpSysRealization`,
  `HasOpSysRealization`, `HasProperOpSysRealization`, `IsOpSysRealization.injective`,
  `IsOpSysRealization.isCompletelyPositive`, `IsOpSysLift`, `IsProperOpSysLift`, `HasOpSysLift`,
  `HasProperOpSysLift`, `HasOpSysLift.of_isOpSysLift`, `HasProperOpSysLift.of_isProperOpSysLift`,
  `HasOpSysRealization.hasOpSysLift`, `HasProperOpSysRealization.hasProperOpSysLift`,
  `comap_eq_pullback_cones`, `isProperOpSysRealization_comap`, `IsFreeSpectrahedron`,
  `IsFreeSpectrahedrop`, `IsFreeSpectrahedron.isFreeSpectrahedrop`,
  `finiteDimensional_of_hasOpSysLift`, `finiteDimensional_of_hasOpSysLift_matrixOpSys`.
- **Slack operators, factorizations, and facial reduction**: `opSysSlack`, `opSysSlack_eq_iff`,
  `HasOpSysFactorization`, `hasOpSysFactorization_of_hasProperOpSysLift`,
  `hasOpSysLift_of_hasOpSysFactorization`, `exists_hasProperOpSysLift_matrixOpSys_le`,
  `exists_proper_matrixOpSys_realization_le`, `exists_hasProperOpSysRealization_matrixOpSys_le`.
- **Minimal operator systems, linear factorizations, and examples**:
  `minimalOpSys_cone_eq_hull_of_finiteDimensional`,
  `hasOpSysLift_minimalOpSys_of_finiteDimensional`,
  `hasOpSysLift_minimalOpSys_of_target_finiteDimensional`, `HasLinearOpSysFactorization`,
  `HasLinearOpSysFactorization.hasOpSysFactorization`,
  `hasOpSysRealization_of_hasLinearOpSysFactorization`,
  `hasLinearOpSysFactorization_of_hasProperOpSysRealization`,
  `isFreeSpectrahedron_iff_hasLinearOpSysFactorization`, `isFreeSpectrahedron_minimalOpSys_iff`,
  `nonnegOrthantCone`, `isProperCone_nonnegOrthant`,
  `isFreeSpectrahedron_minimalOpSys_nonnegOrthant`, `isFreeSpectrahedrop_minimalOpSys_polyhedral`,
  `not_exists_linear_diag_extension`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:results}`,
`arXiv:2508.15348v1`): definitions (lines 120–125, 137–146, 186–188), `\label{rem:lift}` and
free spectrahedra/spectrahedrops (lines 127–133), `\label{thm:NC_lift_iff_fact}` (lines 150–170),
`\label{cor:minlift}` (lines 176–182), `\label{thm:factlift2}` (lines 190–198), `\label{cor:min}`
(lines 200–203), and `\label{ex:simplex_hedron}` plus the polyhedral example (lines 205–219).

## Formalization Notes

In `arXiv:2508.15348v1`, `\label{cor:minlift}` omits a finite-dimensionality hypothesis on `X` or
`Y`: its proof extends the generator-level map via finite matrix-conic decompositions of
`(minimalOpSys C hC).cone s`, which holds in finite dimension
(`minimalOpSys_cone_eq_hull_of_finiteDimensional`) but can fail in infinite dimension because the
conic hull of pure tensors need not be closed in the finest locally convex topology. We formalize
both sharp repaired hypotheses: `[FiniteDimensional ℝ X]` for arbitrary `T`
(`hasOpSysLift_minimalOpSys_of_finiteDimensional`) and `[FiniteDimensional ℝ Y]` for arbitrary `X`
(`hasOpSysLift_minimalOpSys_of_target_finiteDimensional`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_15348.OperatorSystem

open Set Function Matrix OperatorSpace
open scoped TensorProduct ComplexOrder

/-! ### Helper lemmas on matrix amplification, algebraic core, and base cones -/

section Helpers

private lemma val_finset_sum_hermitian {ι : Type*} {s : ℕ} (S : Finset ι)
    (f : ι → HermitianMat s) : (∑ k ∈ S, f k).val = ∑ k ∈ S, (f k).val :=
  map_sum (selfAdjoint (Matrix (Fin s) (Fin s) ℂ)).subtype f S

private lemma span_eq_top_of_nonempty_interior {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V}
    (hC : (@interior V (TauCeti.finestLocallyConvexTopology V) (C : Set V)).Nonempty) :
    Submodule.span ℝ (C : Set V) = ⊤ := by
  let _ : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  obtain ⟨e, he⟩ := hC; have heC : e ∈ C := interior_subset he
  have hcore := (mem_interior_finestLocallyConvexTopology_iff_algebraicCore C.convex).mp he
  refine top_unique fun x _ ↦ ?_; obtain ⟨t, ht, htx⟩ := hcore x
  have hmem : t⁻¹ • (e + t • x) - t⁻¹ • e ∈ Submodule.span ℝ (C : Set V) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span htx))
      (Submodule.smul_mem _ _ (Submodule.subset_span heC))
  rwa [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel_left] at hmem

private lemma levelOneEquiv_matrixAmplify {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (a : U ⊗[ℝ] HermitianMat 1) :
    levelOneEquiv V (matrixAmplify f 1 a) = f (levelOneEquiv U a) := by
  induction a using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma equivFinsuppOfBasisRight_matrixAmplify {U V ι : Type*} [DecidableEq ι]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] {s : ℕ}
    (b : Module.Basis ι ℝ (HermitianMat s)) (f : U →ₗ[ℝ] V) (a : U ⊗[ℝ] HermitianMat s) (i : ι) :
    (TensorProduct.equivFinsuppOfBasisRight b (matrixAmplify f s a)) i =
      f ((TensorProduct.equivFinsuppOfBasisRight b a) i) := by
  induction a using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp [hx, hy]

private lemma sum_equivFinsuppOfBasisRight {W : Type*} [AddCommGroup W] [Module ℝ W] {s : ℕ}
    (B : Module.Basis (Fin (Module.finrank ℝ (HermitianMat s))) ℝ (HermitianMat s))
    (w : W ⊗[ℝ] HermitianMat s) :
    ∑ i, TensorProduct.equivFinsuppOfBasisRight B w i ⊗ₜ[ℝ] B i = w := by
  have hre := (TensorProduct.equivFinsuppOfBasisRight B).symm_apply_apply w
  rwa [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _
    (fun i m ↦ m ⊗ₜ[ℝ] B i) (fun _ ↦ TensorProduct.zero_tmul _ _)] at hre

private lemma tmul_mem_cone_of_mem_baseCone_of_posSemidef {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (T : MatrixOrder Y) {y : Y} (hy : y ∈ T.baseCone) {s : ℕ} {P : HermitianMat s}
    (hP : P.val.PosSemidef) : y ⊗ₜ[ℝ] P ∈ T.cone s := by
  obtain ⟨m, V, hV⟩ := (Matrix.posSemidef_iff_eq_sum_congr_one P.val).mp hP
  have hP_eq : P = ∑ k : Fin m, Matrix.hermitianCongr (V k) (HermitianMat.one 1) := by
    ext i j; rw [val_finset_sum_hermitian]
    simpa [Matrix.sum_apply] using congrFun (congrFun hV i) j
  rw [hP_eq, TensorProduct.tmul_sum]
  exact (T.cone s).sum_mem fun k _ ↦ T.congr_mem (V k) (MatrixOrder.mem_baseCone.mp hy)

private lemma cp_of_dual_baseCone {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : MatrixOrder X) {f : Module.Dual ℝ X} (hf : f ∈ S.baseCone.algDual) :
    S.IsCompletelyPositive (matrixOpSys 1) (hermitianMatOneEquiv.symm.toLinearMap.comp f) := by
  rw [← S.dualTensorEquiv_symm_mem_algDual_iff 1]; intro a ha
  have ha_eq : a = levelOneEquiv X a ⊗ₜ[ℝ] HermitianMat.one 1 := by
    rw [← levelOneEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hx : levelOneEquiv X a ∈ S.baseCone := MatrixOrder.mem_baseCone.mpr (ha_eq ▸ ha)
  rw [ha_eq, dualTensorEquiv_symm_tmul]
  simpa [Matrix.trace, Matrix.diag] using hf (levelOneEquiv X a) hx

private lemma isCompletelyPositive_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {S : MatrixOrder X} {T : MatrixOrder Y} {U : MatrixOrder Z}
    {φ : X →ₗ[ℝ] Y} {ψ : Y →ₗ[ℝ] Z}
    (hψ : T.IsCompletelyPositive U ψ) (hφ : S.IsCompletelyPositive T φ) :
    S.IsCompletelyPositive U (ψ.comp φ) := fun s a ha ↦ by
  rw [matrixAmplify_comp, LinearMap.comp_apply]; exact hψ s _ (hφ s a ha)

private lemma hermitianCongr_isCompletelyPositive {d t : ℕ} (V : Matrix (Fin d) (Fin t) ℂ) :
    (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) (Matrix.hermitianCongr V) := by
  simpa using kraus_isCompletelyPositive (fun _ : Fin 1 ↦ V)

end Helpers

/-! ### Realizations, lifts, pullback operator systems, and free spectrahedra -/

section RealizationsAndLifts

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- A linear map `ψ : X →ₗ[ℝ] Y` is a `T`-realization of `S` if `S.cone s = ψ⁻¹[T.cone s]` at
every matrix level `s`. -/
def IsOpSysRealization (S : MatrixOrder X) (T : MatrixOrder Y) (ψ : X →ₗ[ℝ] Y) : Prop :=
  ∀ s, S.cone s = (T.cone s).comap (matrixAmplify ψ s)
lemma isOpSysRealization_def (S : MatrixOrder X) (T : MatrixOrder Y) (ψ : X →ₗ[ℝ] Y) :
    IsOpSysRealization S T ψ ↔ ∀ s, S.cone s = (T.cone s).comap (matrixAmplify ψ s) := Iff.rfl
@[simp, grind =] lemma isOpSysRealization_iff (S : MatrixOrder X) (T : MatrixOrder Y)
    (ψ : X →ₗ[ℝ] Y) :
    IsOpSysRealization S T ψ ↔ ∀ s, S.cone s = (T.cone s).comap (matrixAmplify ψ s) := Iff.rfl
/-- A `T`-realization `ψ : X →ₗ[ℝ] Y` of `S` is *proper* if its range meets the interior of
`T.baseCone` in `TauCeti.finestLocallyConvexTopology Y`. -/
def IsProperOpSysRealization (S : MatrixOrder X) (T : MatrixOrder Y) (ψ : X →ₗ[ℝ] Y) : Prop :=
  IsOpSysRealization S T ψ ∧
    ∃ x : X, ψ x ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y)
lemma isProperOpSysRealization_def (S : MatrixOrder X) (T : MatrixOrder Y) (ψ : X →ₗ[ℝ] Y) :
    IsProperOpSysRealization S T ψ ↔ IsOpSysRealization S T ψ ∧
      ∃ x : X, ψ x ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y) :=
  Iff.rfl
@[simp, grind =] lemma isProperOpSysRealization_iff (S : MatrixOrder X) (T : MatrixOrder Y)
    (ψ : X →ₗ[ℝ] Y) :
    IsProperOpSysRealization S T ψ ↔ IsOpSysRealization S T ψ ∧
      ∃ x : X, ψ x ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y) :=
  Iff.rfl
/-- `S` admits a `T`-realization if there exists `ψ` with `IsOpSysRealization S T ψ`. -/
def HasOpSysRealization (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ ψ : X →ₗ[ℝ] Y, IsOpSysRealization S T ψ
lemma hasOpSysRealization_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysRealization S T ↔ ∃ ψ : X →ₗ[ℝ] Y, IsOpSysRealization S T ψ := Iff.rfl
@[simp, grind =] lemma hasOpSysRealization_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysRealization S T ↔ ∃ ψ : X →ₗ[ℝ] Y, IsOpSysRealization S T ψ := Iff.rfl
/-- `S` admits a proper `T`-realization if there exists `ψ` with `IsProperOpSysRealization S T ψ`.
-/
def HasProperOpSysRealization (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ ψ : X →ₗ[ℝ] Y, IsProperOpSysRealization S T ψ
lemma hasProperOpSysRealization_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasProperOpSysRealization S T ↔ ∃ ψ : X →ₗ[ℝ] Y, IsProperOpSysRealization S T ψ := Iff.rfl
@[simp, grind =] lemma hasProperOpSysRealization_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasProperOpSysRealization S T ↔ ∃ ψ : X →ₗ[ℝ] Y, IsProperOpSysRealization S T ψ := Iff.rfl
/-- Every `T`-realization `ψ : X →ₗ[ℝ] Y` of `S` is injective, by salience of `S.baseCone`. -/
theorem IsOpSysRealization.injective {S : MatrixOrder X} {T : MatrixOrder Y} {ψ : X →ₗ[ℝ] Y}
    (hψ : IsOpSysRealization S T ψ) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]; intro x hx
  exact (S.isProperCone_baseCone).1 x
    (by rw [MatrixOrder.mem_baseCone, hψ 1, PointedCone.mem_comap, matrixAmplify_tmul, hx,
        TensorProduct.zero_tmul]; exact (T.cone 1).zero_mem)
    (by rw [MatrixOrder.mem_baseCone, hψ 1, PointedCone.mem_comap, matrixAmplify_tmul, map_neg, hx,
        neg_zero, TensorProduct.zero_tmul]; exact (T.cone 1).zero_mem)
/-- Every `T`-realization `ψ : X →ₗ[ℝ] Y` of `S` is completely positive. -/
theorem IsOpSysRealization.isCompletelyPositive {S : MatrixOrder X} {T : MatrixOrder Y}
    {ψ : X →ₗ[ℝ] Y} (hψ : IsOpSysRealization S T ψ) : S.IsCompletelyPositive T ψ :=
  fun s a ha ↦ by rwa [hψ s, PointedCone.mem_comap] at ha
/-- A pair `(π, γ)` with `π : Z →ₗ[ℝ] X` and injective `γ : Z →ₗ[ℝ] Y` is a `T`-lift of `S` if
`S.cone s = π[γ⁻¹[T.cone s]]` at every matrix level `s`. -/
def IsOpSysLift (S : MatrixOrder X) (T : MatrixOrder Y) (π : Z →ₗ[ℝ] X) (γ : Z →ₗ[ℝ] Y) : Prop :=
  Function.Injective γ ∧
    ∀ s, S.cone s = ((T.cone s).comap (matrixAmplify γ s)).map (matrixAmplify π s)
lemma isOpSysLift_def (S : MatrixOrder X) (T : MatrixOrder Y) (π : Z →ₗ[ℝ] X) (γ : Z →ₗ[ℝ] Y) :
    IsOpSysLift S T π γ ↔ Function.Injective γ ∧
      ∀ s, S.cone s = ((T.cone s).comap (matrixAmplify γ s)).map (matrixAmplify π s) := Iff.rfl
@[simp, grind =] lemma isOpSysLift_iff (S : MatrixOrder X) (T : MatrixOrder Y)
    (π : Z →ₗ[ℝ] X) (γ : Z →ₗ[ℝ] Y) :
    IsOpSysLift S T π γ ↔ Function.Injective γ ∧
      ∀ s, S.cone s = ((T.cone s).comap (matrixAmplify γ s)).map (matrixAmplify π s) := Iff.rfl
/-- A `T`-lift `(π, γ)` of `S` is *proper* if the range of `γ` meets the interior of `T.baseCone`
in `TauCeti.finestLocallyConvexTopology Y`. -/
def IsProperOpSysLift (S : MatrixOrder X) (T : MatrixOrder Y) (π : Z →ₗ[ℝ] X) (γ : Z →ₗ[ℝ] Y) :
    Prop :=
  IsOpSysLift S T π γ ∧
    ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y)
lemma isProperOpSysLift_def (S : MatrixOrder X) (T : MatrixOrder Y) (π : Z →ₗ[ℝ] X)
    (γ : Z →ₗ[ℝ] Y) :
    IsProperOpSysLift S T π γ ↔ IsOpSysLift S T π γ ∧
      ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y) :=
  Iff.rfl
@[simp, grind =] lemma isProperOpSysLift_iff (S : MatrixOrder X) (T : MatrixOrder Y)
    (π : Z →ₗ[ℝ] X) (γ : Z →ₗ[ℝ] Y) :
    IsProperOpSysLift S T π γ ↔ IsOpSysLift S T π γ ∧
      ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y) :=
  Iff.rfl
/-- `S` admits a `T`-lift if there exist a subspace `H ⊆ Y` and a linear map `π : H →ₗ[ℝ] X`
making `(π, H.subtype)` a `T`-lift of `S`. -/
def HasOpSysLift (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsOpSysLift S T π H.subtype
lemma hasOpSysLift_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysLift S T ↔ ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsOpSysLift S T π H.subtype :=
  Iff.rfl
@[simp, grind =] lemma hasOpSysLift_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysLift S T ↔ ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsOpSysLift S T π H.subtype :=
  Iff.rfl
/-- `S` admits a proper `T`-lift if there exist a subspace `H ⊆ Y` and a linear map `π : H →ₗ[ℝ] X`
making `(π, H.subtype)` a proper `T`-lift of `S`. -/
def HasProperOpSysLift (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsProperOpSysLift S T π H.subtype
lemma hasProperOpSysLift_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasProperOpSysLift S T ↔
      ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsProperOpSysLift S T π H.subtype := Iff.rfl
@[simp, grind =] lemma hasProperOpSysLift_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasProperOpSysLift S T ↔
      ∃ (H : Submodule ℝ Y) (π : H →ₗ[ℝ] X), IsProperOpSysLift S T π H.subtype := Iff.rfl

private lemma isOpSysLift_range {S : MatrixOrder X} {T : MatrixOrder Y}
    {π : Z →ₗ[ℝ] X} {γ : Z →ₗ[ℝ] Y} (h : IsOpSysLift S T π γ) :
    IsOpSysLift S T (π.comp (LinearEquiv.ofInjective γ h.1).symm.toLinearMap)
      (LinearMap.range γ).subtype := by
  let e : Z ≃ₗ[ℝ] LinearMap.range γ := LinearEquiv.ofInjective γ h.1
  let π' : LinearMap.range γ →ₗ[ℝ] X := π.comp e.symm.toLinearMap
  have hsub : (LinearMap.range γ).subtype.comp e.toLinearMap = γ := by ext z; rfl
  have hsub' : γ.comp e.symm.toLinearMap = (LinearMap.range γ).subtype :=
    LinearMap.ext fun b ↦ congrArg Subtype.val (e.apply_symm_apply b)
  refine ⟨(LinearMap.range γ).subtype_injective, fun s ↦ ?_⟩
  rw [h.2 s]; ext a; simp only [PointedCone.mem_map, PointedCone.mem_comap]
  refine ⟨fun ⟨z, hz, hza⟩ ↦ ⟨matrixAmplify e.toLinearMap s z,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp, hsub]; exact hz,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp,
        show π'.comp e.toLinearMap = π by ext z; simp [π']]; exact hza⟩,
    fun ⟨b, hb, hba⟩ ↦ ⟨matrixAmplify e.symm.toLinearMap s b,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp, hsub']; exact hb,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp]; exact hba⟩⟩

/-- Any `T`-lift `(π, γ)` from an auxiliary space `Z` induces a subspace `T`-lift on `range γ`. -/
theorem HasOpSysLift.of_isOpSysLift {S : MatrixOrder X} {T : MatrixOrder Y}
    {π : Z →ₗ[ℝ] X} {γ : Z →ₗ[ℝ] Y} (h : IsOpSysLift S T π γ) : HasOpSysLift S T :=
  ⟨LinearMap.range γ, _, isOpSysLift_range h⟩
/-- Any proper `T`-lift `(π, γ)` from an auxiliary space `Z` induces a proper subspace `T`-lift
on `range γ`. -/
theorem HasProperOpSysLift.of_isProperOpSysLift {S : MatrixOrder X} {T : MatrixOrder Y}
    {π : Z →ₗ[ℝ] X} {γ : Z →ₗ[ℝ] Y} (h : IsProperOpSysLift S T π γ) : HasProperOpSysLift S T :=
  let ⟨z₀, hz₀⟩ := h.2
  ⟨LinearMap.range γ, _, isOpSysLift_range h.1, LinearEquiv.ofInjective γ h.1.1 z₀, hz₀⟩
/-- Every `T`-realization yields a `T`-lift. -/
theorem HasOpSysRealization.hasOpSysLift {S : MatrixOrder X} {T : MatrixOrder Y}
    (h : HasOpSysRealization S T) : HasOpSysLift S T :=
  let ⟨_, hψ⟩ := h
  HasOpSysLift.of_isOpSysLift ⟨hψ.injective, fun s ↦ by
    rw [hψ s, matrixAmplify_id, PointedCone.map_id]⟩
/-- Every proper `T`-realization yields a proper `T`-lift. -/
theorem HasProperOpSysRealization.hasProperOpSysLift {S : MatrixOrder X} {T : MatrixOrder Y}
    (h : HasProperOpSysRealization S T) : HasProperOpSysLift S T :=
  let ⟨_, hψ, hprop⟩ := h
  HasProperOpSysLift.of_isProperOpSysLift
    ⟨⟨hψ.injective, fun s ↦ by rw [hψ s, matrixAmplify_id, PointedCone.map_id]⟩, hprop⟩
/-- If `γ : Z →ₗ[ℝ] Y` is injective and hits `interior T.baseCone`, then the pullback operator
system `T.comap γ hγ_inj hγ_prop` has level-`s` cone `(T.cone s).comap (matrixAmplify γ s)`. -/
theorem comap_eq_pullback_cones (T : MatrixOrder Y) (γ : Z →ₗ[ℝ] Y) (hγ_inj : Function.Injective γ)
    (hγ_prop : ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y)
      (T.baseCone : Set Y)) (s : ℕ) :
    (T.comap γ hγ_inj hγ_prop).cone s = (T.cone s).comap (matrixAmplify γ s) := by
  ext a; exact T.mem_comap_cone γ hγ_inj hγ_prop s a
/-- The map `γ : Z →ₗ[ℝ] Y` is a proper `T`-realization of `T.comap γ hγ_inj hγ_prop`. -/
theorem isProperOpSysRealization_comap (T : MatrixOrder Y) (γ : Z →ₗ[ℝ] Y)
    (hγ_inj : Function.Injective γ)
    (hγ_prop : ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y)
      (T.baseCone : Set Y)) :
    IsProperOpSysRealization (T.comap γ hγ_inj hγ_prop) T γ :=
  ⟨comap_eq_pullback_cones T γ hγ_inj hγ_prop, hγ_prop⟩
/-- An operator system `S` is a *free spectrahedron* of size `d` if it admits a
`matrixOpSys d`-realization. -/
def IsFreeSpectrahedron (S : MatrixOrder X) (d : ℕ) : Prop :=
  HasOpSysRealization S (matrixOpSys d)
lemma isFreeSpectrahedron_def (S : MatrixOrder X) (d : ℕ) :
    IsFreeSpectrahedron S d ↔ HasOpSysRealization S (matrixOpSys d) := Iff.rfl
@[simp, grind =] lemma isFreeSpectrahedron_iff (S : MatrixOrder X) (d : ℕ) :
    IsFreeSpectrahedron S d ↔ HasOpSysRealization S (matrixOpSys d) := Iff.rfl
/-- An operator system `S` is a *free spectrahedrop* of size `d` if it admits a
`matrixOpSys d`-lift. -/
def IsFreeSpectrahedrop (S : MatrixOrder X) (d : ℕ) : Prop :=
  HasOpSysLift S (matrixOpSys d)
lemma isFreeSpectrahedrop_def (S : MatrixOrder X) (d : ℕ) :
    IsFreeSpectrahedrop S d ↔ HasOpSysLift S (matrixOpSys d) := Iff.rfl
@[simp, grind =] lemma isFreeSpectrahedrop_iff (S : MatrixOrder X) (d : ℕ) :
    IsFreeSpectrahedrop S d ↔ HasOpSysLift S (matrixOpSys d) := Iff.rfl
/-- Every free spectrahedron of size `d` is a free spectrahedrop of size `d`. -/
theorem IsFreeSpectrahedron.isFreeSpectrahedrop {S : MatrixOrder X} {d : ℕ}
    (h : IsFreeSpectrahedron S d) : IsFreeSpectrahedrop S d :=
  HasOpSysRealization.hasOpSysLift h

/-- If an operator system `S` on `X` admits a `T`-lift into a finite-dimensional target space `Y`,
then `X` is automatically finite-dimensional. -/
theorem finiteDimensional_of_hasOpSysLift [FiniteDimensional ℝ Y] {S : MatrixOrder X}
    {T : MatrixOrder Y} (h : HasOpSysLift S T) : FiniteDimensional ℝ X := by
  obtain ⟨H, π, _, hcones⟩ := h
  refine Module.Finite.of_surjective π <| LinearMap.range_eq_top.mp <| top_unique ?_
  rw [← span_eq_top_of_nonempty_interior (S.isProperCone_baseCone).2.2]
  refine Submodule.span_le.mpr fun x hx ↦ ?_
  have hx1 : x ⊗ₜ[ℝ] HermitianMat.one 1 ∈ S.cone 1 := MatrixOrder.mem_baseCone.mp hx
  rw [hcones 1, PointedCone.mem_map] at hx1; obtain ⟨b, -, hb⟩ := hx1
  exact ⟨levelOneEquiv H b, by rw [← levelOneEquiv_matrixAmplify π b, hb]; simp⟩

/-- Every operator system admitting a `matrixOpSys d`-lift lives on a finite-dimensional space. -/
theorem finiteDimensional_of_hasOpSysLift_matrixOpSys {S : MatrixOrder X} {d : ℕ}
    (h : HasOpSysLift S (matrixOpSys d)) : FiniteDimensional ℝ X :=
  finiteDimensional_of_hasOpSysLift h

end RealizationsAndLifts

/-! ### Noncommutative slack operator, `T`-factorizations, and lift–factorization theorem -/

section SlackAndFactorization

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The noncommutative slack operator `[a, φ]_S = φ[a] ∈ Matrix.psdCone (t * s)` for
`a : S.cone s` and `φ : S.cpCone (matrixOpSys t)`. -/
def opSysSlack (S : MatrixOrder X) {s t : ℕ} (a : S.cone s)
    (φ : S.cpCone (matrixOpSys t)) : Matrix.psdCone (t * s) :=
  ⟨hermitianTensorEquiv t s (matrixAmplify φ.1 s a.1), by
    rw [Matrix.mem_psdCone, ← mem_matrixOpSys_cone]; exact φ.2 s a.1 a.2⟩
lemma opSysSlack_def (S : MatrixOrder X) {s t : ℕ} (a : S.cone s)
    (φ : S.cpCone (matrixOpSys t)) :
    (opSysSlack S a φ).1 = hermitianTensorEquiv t s (matrixAmplify φ.1 s a.1) := rfl
@[simp, grind =] lemma val_opSysSlack (S : MatrixOrder X) {s t : ℕ} (a : S.cone s)
    (φ : S.cpCone (matrixOpSys t)) :
    (opSysSlack S a φ).1 = hermitianTensorEquiv t s (matrixAmplify φ.1 s a.1) := rfl

/-- Equality of slack operator values is equivalent to equality of the amplified tensors. -/
lemma opSysSlack_eq_iff (S : MatrixOrder X) (T : MatrixOrder Y) {s t : ℕ}
    (a : S.cone s) (φ : S.cpCone (matrixOpSys t))
    (b : T.cone s) (ψ : T.cpCone (matrixOpSys t)) :
    opSysSlack S a φ = opSysSlack T b ψ ↔
      matrixAmplify φ.1 s a.1 = matrixAmplify ψ.1 s b.1 := by
  rw [Subtype.ext_iff, val_opSysSlack, val_opSysSlack, (hermitianTensorEquiv t s).injective.eq_iff]

/-- A `T`-factorization of the slack operator of `S` consists of (possibly nonlinear) families of
maps `α s : S.cone s → T.cone s` and `β t : S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)`
satisfying `[a, φ]_S = [α s a, β t φ]_T` for all `s, t, a, φ`. -/
def HasOpSysFactorization (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ (α : ∀ s, S.cone s → T.cone s)
    (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
    ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
      opSysSlack S a φ = opSysSlack T (α s a) (β t φ)
lemma hasOpSysFactorization_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysFactorization S T ↔
      ∃ (α : ∀ s, S.cone s → T.cone s)
        (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
        ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
          opSysSlack S a φ = opSysSlack T (α s a) (β t φ) := Iff.rfl
@[simp, grind =] lemma hasOpSysFactorization_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasOpSysFactorization S T ↔
      ∃ (α : ∀ s, S.cone s → T.cone s)
        (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
        ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
          opSysSlack S a φ = opSysSlack T (α s a) (β t φ) := Iff.rfl

/-- **Lift–factorization theorem (forward direction)**: every proper `T`-lift of `S` yields a
`T`-factorization of the noncommutative slack operator of `S`, via Arveson's extension theorem
in arbitrary dimension. -/
theorem hasOpSysFactorization_of_hasProperOpSysLift (S : MatrixOrder X) (T : MatrixOrder Y)
    (h : HasProperOpSysLift S T) : HasOpSysFactorization S T := by
  classical
  obtain ⟨H, π, ⟨_, hcones⟩, hprop⟩ := h
  have hlift : ∀ s (a : S.cone s), ∃ b : H ⊗[ℝ] HermitianMat s,
      matrixAmplify H.subtype s b ∈ T.cone s ∧ matrixAmplify π s b = a.1 := fun s a ↦ by
    have ha : a.1 ∈ ((T.cone s).comap (matrixAmplify H.subtype s)).map (matrixAmplify π s) :=
      hcones s ▸ a.2
    obtain ⟨b, hb, hba⟩ := PointedCone.mem_map.mp ha
    exact ⟨b, PointedCone.mem_comap.mp hb, hba⟩
  let α : ∀ s, S.cone s → T.cone s := fun s a ↦
    ⟨matrixAmplify H.subtype s (hlift s a).choose, (hlift s a).choose_spec.1⟩
  have hext : ∀ t (φ : S.cpCone (matrixOpSys t)), ∃ ψ : Y →ₗ[ℝ] HermitianMat t,
      T.IsCompletelyPositive (matrixOpSys t) ψ ∧ ψ.comp H.subtype = φ.1.comp π := fun t φ ↦
    T.exists_isCompletelyPositive_extension H.subtype H.subtype_injective hprop
      (φ.1.comp π) fun s c hc ↦ by
        rw [matrixAmplify_comp, LinearMap.comp_apply]
        exact φ.2 s _ (by
          rw [hcones s, PointedCone.mem_map]
          exact ⟨c, PointedCone.mem_comap.mpr
            ((T.mem_comap_cone H.subtype H.subtype_injective hprop s c).mp hc), rfl⟩)
  let β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t) := fun t φ ↦
    ⟨(hext t φ).choose, (hext t φ).choose_spec.1⟩
  refine ⟨α, β, fun s t a φ ↦ (opSysSlack_eq_iff S T a φ (α s a) (β t φ)).mpr ?_⟩
  change matrixAmplify φ.1 s a.1 =
    matrixAmplify (hext t φ).choose s (matrixAmplify H.subtype s (hlift s a).choose)
  rw [← LinearMap.comp_apply, ← matrixAmplify_comp, (hext t φ).choose_spec.2,
    matrixAmplify_comp, LinearMap.comp_apply, (hlift s a).choose_spec.2]

/-- **Lift–factorization theorem (converse direction)**: every `T`-factorization of the
noncommutative slack operator of `S` yields a `T`-lift of `S`, in arbitrary dimension. -/
theorem hasOpSysLift_of_hasOpSysFactorization (S : MatrixOrder X) (T : MatrixOrder Y)
    (h : HasOpSysFactorization S T) : HasOpSysLift S T := by
  obtain ⟨α, β, hfact⟩ := h
  let Z : Submodule ℝ (X × Y) :=
    { carrier := {p | ∀ t (φ : S.cpCone (matrixOpSys t)), φ.1 p.1 = (β t φ).1 p.2}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hp hq t φ ↦ by simp [map_add, hp t φ, hq t φ]
      smul_mem' := fun _ _ hp t φ ↦ by simp [map_smul, hp t φ] }
  let πX : Z →ₗ[ℝ] X := (LinearMap.fst ℝ X Y).comp Z.subtype
  let πY : Z →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y).comp Z.subtype
  have hπY_inj : Function.Injective πY := by
    rw [injective_iff_map_eq_zero]; rintro ⟨⟨x, y⟩, hZ⟩ hy
    have hy0 : y = 0 := hy
    have hfx0 : ∀ f ∈ S.baseCone.algDual, f x = 0 := fun f hf ↦ by
      let φ : S.cpCone (matrixOpSys 1) :=
        ⟨hermitianMatOneEquiv.symm.toLinearMap.comp f, cp_of_dual_baseCone S hf⟩
      have heq := hZ 1 φ; rw [hy0, map_zero] at heq
      simpa [φ] using congrArg hermitianMatOneEquiv heq
    exact Subtype.ext (Prod.ext ((S.isProperCone_baseCone).1 x
      ((PointedCone.mem_iff_forall_algDual_nonneg (S.isProperCone_baseCone).2.1 x).mpr
        fun f hf ↦ by rw [hfx0 f hf])
      ((PointedCone.mem_iff_forall_algDual_nonneg (S.isProperCone_baseCone).2.1 (-x)).mpr
        fun f hf ↦ by rw [map_neg, hfx0 f hf, neg_zero])) hy0)
  refine HasOpSysLift.of_isOpSysLift (π := πX) (γ := πY) ⟨hπY_inj, fun s ↦ ?_⟩
  ext a; rw [PointedCone.mem_map]; constructor
  · intro ha
    let B := Module.finBasis ℝ (HermitianMat s)
    let eX := TensorProduct.equivFinsuppOfBasisRight (M := X) B
    let eY := TensorProduct.equivFinsuppOfBasisRight (M := Y) B
    let b : Y ⊗[ℝ] HermitianMat s := (α s ⟨a, ha⟩).1
    have hz_mem : ∀ i, (eX a i, eY b i) ∈ Z := fun i t φ ↦ by
      have heq := (opSysSlack_eq_iff S T ⟨a, ha⟩ φ (α s ⟨a, ha⟩) (β t φ)).mp
        (hfact s t ⟨a, ha⟩ φ)
      have hcoord := congrArg (fun u ↦ TensorProduct.equivFinsuppOfBasisRight B u i) heq
      rwa [equivFinsuppOfBasisRight_matrixAmplify, equivFinsuppOfBasisRight_matrixAmplify] at hcoord
    let c : Z ⊗[ℝ] HermitianMat s := ∑ i, (⟨(eX a i, eY b i), hz_mem i⟩ : Z) ⊗ₜ[ℝ] B i
    exact ⟨c, by
        rw [PointedCone.mem_comap]; simp only [c, map_sum, matrixAmplify_tmul]
        change ∑ i, TensorProduct.equivFinsuppOfBasisRight B b i ⊗ₜ[ℝ] B i ∈ T.cone s
        rw [sum_equivFinsuppOfBasisRight B b]; exact (α s ⟨a, ha⟩).2,
      by simp only [c, map_sum, matrixAmplify_tmul]; exact sum_equivFinsuppOfBasisRight B a⟩
  · rintro ⟨c, hc, rfl⟩; rw [PointedCone.mem_comap] at hc
    refine (PointedCone.mem_iff_forall_algDual_nonneg (S.isProper s).2.1 _).mpr fun f hf ↦ ?_
    let φ : X →ₗ[ℝ] HermitianMat s := dualTensorEquiv X s f
    have hφ_cp : S.IsCompletelyPositive (matrixOpSys s) φ :=
      (S.dualTensorEquiv_symm_mem_algDual_iff s φ).mp (by simpa [φ] using hf)
    have hcomp : φ.comp πX = (β s ⟨φ, hφ_cp⟩).1.comp πY := LinearMap.ext fun z ↦ z.2 s ⟨φ, hφ_cp⟩
    have hpsd : (hermitianTensorEquiv s s
        (matrixAmplify φ s (matrixAmplify πX s c))).val.PosSemidef := by
      rw [← LinearMap.comp_apply, ← matrixAmplify_comp, hcomp, matrixAmplify_comp,
        LinearMap.comp_apply, ← mem_matrixOpSys_cone]
      exact (β s ⟨φ, hφ_cp⟩).2 s _ hc
    simpa [φ] using dualTensorEquiv_symm_nonneg_of_posSemidef X φ hpsd

end SlackAndFactorization

/-! ### Facial reduction for finite matrix operator systems `matrixOpSys d` -/

section FacialReduction

private lemma posDef_mem_interior_psdCone {r : ℕ} {M : HermitianMat r} (hM : M.val.PosDef) :
    M ∈ @interior (HermitianMat r) (TauCeti.finestLocallyConvexTopology (HermitianMat r))
      (Matrix.psdCone r : Set (HermitianMat r)) := by
  let _ : TopologicalSpace (HermitianMat r) := TauCeti.finestLocallyConvexTopology _
  let e : HermitianMat r →ₗ[ℝ] Matrix.HermFrobenius (Fin r) :=
    { toFun := fun A ↦ ⟨A⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he_pre : (Matrix.psdCone r : Set (HermitianMat r)) =
      e ⁻¹' (ProperCone.hermPsdCone (Fin r) : Set (Matrix.HermFrobenius (Fin r))) := by
    ext A; exact (ProperCone.mem_hermPsdCone_iff (X := e A)).symm
  rw [he_pre]
  exact interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage (continuous_linearMap_finestLocallyConvexTopology e))
    (ProperCone.mem_interior_hermPsdCone_iff.mpr hM)

private lemma exists_range_isometry_of_posSemidef {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀.PosSemidef) :
    ∃ Q : Matrix (Fin d) (Fin A₀.rank) ℂ, Qᴴ * Q = 1 ∧ (Qᴴ * A₀ * Q).PosDef ∧
      ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian →
        LinearMap.ker A₀.mulVecLin ≤ LinearMap.ker A.mulVecLin →
        Q * (Qᴴ * A * Q) * Qᴴ = A := by
  classical
  let hH := hA₀.isHermitian; let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary.1
  let ev : Fin d → ℝ := hH.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdiag : Uᴴ * A₀ * U = diagonal (RCLike.ofReal ∘ ev) := by
    simpa [U, ev, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  let e : Fin A₀.rank ≃ {i : Fin d // ev i ≠ 0} :=
    (Fintype.equivOfCardEq (by simpa [ev] using hH.rank_eq_card_non_zero_eigs.symm)).symm
  let ι : Fin A₀.rank → Fin d := fun j ↦ (e j).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  let Q : Matrix (Fin d) (Fin A₀.rank) ℂ := Matrix.of fun i j ↦ U i (ι j)
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext j k
    simpa [Q, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hι_inj.eq_iff] using
      congrFun (congrFun hUhU (ι j)) (ι k)
  · rw [show Qᴴ * A₀ * Q = (Uᴴ * A₀ * U).submatrix ι ι by
        ext j k; simp [Q, Matrix.mul_apply, conjTranspose_apply], hdiag,
      show (diagonal (RCLike.ofReal ∘ ev)).submatrix ι ι = diagonal (fun j ↦ (ev (ι j) : ℂ)) by
        ext j k; simp [Matrix.diagonal_apply, hι_inj.eq_iff], posDef_diagonal_iff]
    exact fun j ↦ Complex.pos_iff.mpr
      ⟨lt_of_le_of_ne (hA₀.eigenvalues_nonneg (ι j)) (e j).2.symm, rfl⟩
  · intro A hAherm hkerA
    let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * A * U
    have hBherm : B.IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hAherm.eq, ← Matrix.mul_assoc]
    have hBzero_col : ∀ i k : Fin d, ev k = 0 → B i k = 0 := fun i k hk ↦ by
      have hA0k : A₀ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
        rw [hH.mulVec_eigenvectorBasis k]; change ev k • (hH.eigenvectorBasis k).ofLp = 0
        rw [hk, zero_smul]
      have hAk : A *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hkerA hA0k
      have hAUk : ∀ l : Fin d, (A * U) l k = 0 := fun l ↦ by
        simpa [mulVec, dotProduct, Matrix.mul_apply, U] using congrFun hAk l
      rw [show B = Uᴴ * (A * U) by simp [B, Matrix.mul_assoc], Matrix.mul_apply]; simp [hAUk]
    let P : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ if ev i ≠ 0 then 1 else 0
    have hQQ : (Uᴴ * Q) * (Qᴴ * U) = P := by
      have hUhQ : ∀ i j, (Uᴴ * Q) i j = if i = ι j then 1 else 0 := fun i j ↦ by
        simpa [Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUhU i) (ι j)
      have hQhU : ∀ j k, (Qᴴ * U) j k = if ι j = k then 1 else 0 := fun j k ↦ by
        simpa [Q, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] using
          congrFun (congrFun hUhU (ι j)) k
      ext i k
      simp only [Matrix.mul_apply, hUhQ, hQhU, P, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul]
      by_cases hi : ev i = 0
      · simp [hi, show ∀ j, i ≠ ι j from fun j h ↦ (e j).2 (show ev (ι j) = 0 by rw [← h, hi])]
      · rw [Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
        · simp [hi, show ι (e.symm ⟨i, hi⟩) = i from congrArg Subtype.val (e.apply_symm_apply _)]
        · intro j _ hne
          simp [show i ≠ ι j from fun h ↦ hne (hι_inj (h.symm.trans
            (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)).symm))]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hPBP : P * B * P = B := by
      ext i k; simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : ev i = 0
      · simp [hi, show B i k = 0 by simpa [conjTranspose_apply, hBzero_col k i hi] using
          (congrFun (congrFun hBherm.eq i) k).symm]
      · by_cases hk : ev k = 0 <;> simp [hi, hk, hBzero_col i k]
    have hconj : Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U = B := calc
      Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U
          = Uᴴ * (Q * (Qᴴ * (U * Uᴴ) * A * (U * Uᴴ) * Q) * Qᴴ) * U := by
            rw [hUU, Matrix.mul_one, Matrix.mul_one]
        _ = ((Uᴴ * Q) * (Qᴴ * U)) * (Uᴴ * A * U) * ((Uᴴ * Q) * (Qᴴ * U)) := by
            simp [Matrix.mul_assoc]
        _ = B := by rw [hQQ, hPBP]
    calc Q * (Qᴴ * A * Q) * Qᴴ
        = U * (Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U) * Uᴴ := by
          simp only [← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]
      _ = U * B * Uᴴ := by rw [hconj]
      _ = A := by
          simp only [B, ← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]

private lemma exists_max_rank_psd_in_submodule {d : ℕ} (H : Submodule ℝ (HermitianMat d)) :
    ∃ A₀ : HermitianMat d, A₀ ∈ H ∧ A₀.val.PosSemidef ∧
      ∀ A ∈ Submodule.span ℝ {B : HermitianMat d | B ∈ H ∧ B.val.PosSemidef},
        LinearMap.ker A₀.val.mulVecLin ≤ LinearMap.ker A.val.mulVecLin := by
  classical
  let ranks : Set ℕ := (fun A : HermitianMat d ↦ A.val.rank) '' {A | A ∈ H ∧ A.val.PosSemidef}
  have hranks_bdd : BddAbove ranks := ⟨d, by
    rintro _ ⟨A, _, rfl⟩; exact (Matrix.rank_le_card_height A.val).trans (by simp)⟩
  obtain ⟨A₀, ⟨hA₀H, hA₀psd⟩, hr_eq⟩ := Nat.sSup_mem (s := ranks)
    ⟨(0 : HermitianMat d).val.rank, 0, ⟨H.zero_mem, Matrix.PosSemidef.zero⟩, rfl⟩ hranks_bdd
  dsimp only at hr_eq
  have hker_psd : ∀ A ∈ H, A.val.PosSemidef →
      LinearMap.ker A₀.val.mulVecLin ≤ LinearMap.ker A.val.mulVecLin := fun A hAH hApsd ↦ by
    have hsum_rank_le : (A₀ + A).val.rank ≤ A₀.val.rank :=
      hr_eq ▸ le_csSup hranks_bdd ⟨A₀ + A, ⟨H.add_mem hA₀H hAH, hA₀psd.add hApsd⟩, rfl⟩
    have hker_sum_le : LinearMap.ker (A₀ + A).val.mulVecLin ≤ LinearMap.ker A₀.val.mulVecLin := by
      intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have h0 : star v ⬝ᵥ (A₀.val *ᵥ v) + star v ⬝ᵥ (A.val *ᵥ v) = 0 := by
        rw [← dotProduct_add, ← add_mulVec]; change star v ⬝ᵥ ((A₀ + A).val *ᵥ v) = 0
        rw [hv, dotProduct_zero]
      have hle0 : star v ⬝ᵥ (A₀.val *ᵥ v) ≤ 0 := by
        rw [eq_neg_of_add_eq_zero_left h0]; exact neg_nonpos.mpr (hApsd.dotProduct_mulVec_nonneg v)
      exact hA₀psd.dotProduct_mulVec_zero_iff.mp
        (le_antisymm hle0 (hA₀psd.dotProduct_mulVec_nonneg v))
    have hker_eq : LinearMap.ker (A₀ + A).val.mulVecLin = LinearMap.ker A₀.val.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_le hker_sum_le ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker A₀.val.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker (A₀ + A).val.mulVecLin
      change A₀.val.rank + Module.finrank ℂ (LinearMap.ker A₀.val.mulVecLin) = _ at h1
      change (A₀ + A).val.rank + Module.finrank ℂ (LinearMap.ker (A₀ + A).val.mulVecLin) = _ at h2
      omega
    intro v hv
    have hvsum : (A₀.val + A.val) *ᵥ v = 0 := by
      have := hker_eq.symm ▸ hv; rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢; rwa [add_mulVec, hv, zero_add] at hvsum
  refine ⟨A₀, hA₀H, hA₀psd, fun A hA ↦ ?_⟩
  induction hA using Submodule.span_induction with
  | mem B hB => exact hker_psd B hB.1 hB.2
  | zero => intro _ _; simp
  | add B C _ _ hB hC =>
    intro v hv; have h1 := hB hv; have h2 := hC hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 h2 ⊢
    change (B.val + C.val) *ᵥ v = 0; rw [add_mulVec, h1, h2, add_zero]
  | smul r B _ hB =>
    intro v hv; have h1 := hB hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 ⊢
    change ((r : ℂ) • B.val) *ᵥ v = 0; rw [smul_mulVec, h1, smul_zero]

private lemma exists_lift_to_psdSpan_of_mem_matrixOpSys {d s : ℕ}
    (H H₁ : Submodule ℝ (HermitianMat d))
    (hH₁_def : H₁ = Submodule.span ℝ {A : HermitianMat d | A ∈ H ∧ A.val.PosSemidef})
    (hH₁_le : H₁ ≤ H)
    {B : H ⊗[ℝ] HermitianMat s} (hB : matrixAmplify H.subtype s B ∈ (matrixOpSys d).cone s) :
    ∃ B₁ : H₁ ⊗[ℝ] HermitianMat s, matrixAmplify (Submodule.inclusion hH₁_le) s B₁ = B := by
  let rankOneDual : (Fin s → ℂ) → Module.Dual ℝ (HermitianMat s) := fun v ↦
    hermitianMatOneEquiv.toLinearMap.comp
      (Matrix.hermitianCongr (Matrix.of fun (p : Fin s) (_ : Fin 1) ↦ v p))
  have hspan_dual : Submodule.span ℝ (Set.range rankOneDual) = ⊤ := by
    refine top_unique fun f _ ↦ ?_
    rw [show f = hermitianTransposePairingEquiv s ((hermitianTransposePairingEquiv s).symm f) from
      ((hermitianTransposePairingEquiv s).apply_symm_apply f).symm]
    generalize (hermitianTransposePairingEquiv s).symm f = A
    have hA_in : A ∈ Submodule.span ℝ (Matrix.psdCone s : Set (HermitianMat s)) := by
      rw [span_eq_top_of_nonempty_interior (isProperCone_psdCone s).2.2]; trivial
    induction hA_in using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨v, hv⟩ := (Matrix.mem_psdCone.mp hP).exists_vecMulVec_fin
      rw [show P = ∑ k : Fin s, (⟨Matrix.vecMulVec (v k) (star (v k)),
          (Matrix.posSemidef_vecMulVec_self_star (v k)).isHermitian⟩ : HermitianMat s) by
        ext i j; rw [val_finset_sum_hermitian]
        simpa [Matrix.sum_apply] using congrFun (congrFun hv i) j, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have heq : hermitianTransposePairingEquiv s
          ⟨Matrix.vecMulVec (v k) (star (v k)),
            (Matrix.posSemidef_vecMulVec_self_star (v k)).isHermitian⟩ =
          rankOneDual (star (v k)) := by
        ext C
        simp only [hermitianTransposePairingEquiv_apply, rankOneDual, LinearMap.comp_apply,
          LinearEquiv.coe_coe, hermitianMatOneEquiv_apply, Matrix.hermitianCongr_apply,
          Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply,
          star_star]
        congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]; exact Submodule.subset_span ⟨star (v k), rfl⟩
    | zero => simp
    | add _ _ _ _ hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
    | smul r _ _ hP => rw [map_smul]; exact Submodule.smul_mem _ r hP
  let sliceOf : (H ⊗[ℝ] HermitianMat s) →ₗ[ℝ] Module.Dual ℝ (HermitianMat s) →ₗ[ℝ] H :=
    TensorProduct.lift <| LinearMap.mk₂ ℝ
      (fun (h : H) (C : HermitianMat s) ↦ (Module.Dual.eval ℝ (HermitianMat s) C).smulRight h)
      (fun _ _ _ ↦ by ext f; simp [smul_add])
      (fun (r : ℝ) (h : H) (C : HermitianMat s) ↦ by
        ext f i j; simp [mul_comm, mul_assoc])
      (fun _ _ _ ↦ by ext f; simp [add_smul]) (fun _ _ _ ↦ by ext f; simp [mul_smul])
  have hslice_eq : ∀ (v : Fin s → ℂ) (b : H ⊗[ℝ] HermitianMat s),
      H.subtype (sliceOf b (rankOneDual v)) = levelOneEquiv (HermitianMat d)
        (LinearMap.lTensor (HermitianMat d)
          (Matrix.hermitianCongr (Matrix.of fun (p : Fin s) (_ : Fin 1) ↦ v p))
          (matrixAmplify H.subtype s b)) := fun v b ↦
    TensorProduct.inductionOn b (fun _ _ ↦ by simp [sliceOf, rankOneDual])
      (fun _ _ hx hy ↦ by
        rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, map_add, hx, hy])
  have hslice_mem : ∀ f : Module.Dual ℝ (HermitianMat s), H.subtype (sliceOf B f) ∈ H₁ := fun f ↦ by
    have hf : f ∈ Submodule.span ℝ (Set.range rankOneDual) := by rw [hspan_dual]; trivial
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨v, rfl⟩ := hg
      have hpsd : (H.subtype (sliceOf B (rankOneDual v))).val.PosSemidef := by
        rw [← Matrix.mem_psdCone, ← baseCone_matrixOpSys d, hslice_eq v B]
        exact ⟨_, (matrixOpSys d).congr_mem (Matrix.of fun (p : Fin s) (_ : Fin 1) ↦ v p) hB, rfl⟩
      rw [hH₁_def]; exact Submodule.subset_span ⟨(sliceOf B (rankOneDual v)).2, hpsd⟩
    | zero => simp [H₁.zero_mem]
    | add _ _ _ _ hf hg => rw [map_add, map_add]; exact H₁.add_mem hf hg
    | smul r _ _ hf => rw [map_smul, map_smul]; exact H₁.smul_mem r hf
  let bas := Module.finBasis ℝ (HermitianMat s)
  let eH := TensorProduct.equivFinsuppOfBasisRight (M := H) bas
  have hcoord : ∀ (b : H ⊗[ℝ] HermitianMat s) i, eH b i = sliceOf b (bas.coord i) := fun b i ↦
    TensorProduct.inductionOn b (fun _ _ ↦ by simp [eH, sliceOf])
      (fun _ _ hx hy ↦ by rw [map_add, Finsupp.add_apply, map_add, LinearMap.add_apply, hx, hy])
  refine ⟨∑ i, (⟨H.subtype (eH B i), congrArg H.subtype (hcoord B i) ▸ hslice_mem (bas.coord i)⟩ :
      H₁) ⊗ₜ[ℝ] bas i, ?_⟩
  simp only [map_sum, matrixAmplify_tmul]; exact sum_equivFinsuppOfBasisRight bas B

private lemma exists_facial_compression {d : ℕ} (H : Submodule ℝ (HermitianMat d)) :
    ∃ (r : ℕ) (_ : r ≤ d) (Q : Matrix (Fin d) (Fin r) ℂ) (A₀ : HermitianMat d),
      A₀ ∈ H ∧ A₀.val.PosSemidef ∧ Qᴴ * Q = 1 ∧ (Matrix.hermitianCongr Q A₀).val.PosDef ∧
      ∀ A ∈ Submodule.span ℝ {B : HermitianMat d | B ∈ H ∧ B.val.PosSemidef},
        Matrix.hermitianCongr Qᴴ (Matrix.hermitianCongr Q A) = A := by
  obtain ⟨A₀, hA₀H, hA₀psd, hker⟩ := exists_max_rank_psd_in_submodule H
  obtain ⟨Q, hQiso, hQpd, hrec⟩ := exists_range_isometry_of_posSemidef hA₀psd
  refine ⟨A₀.val.rank, (Matrix.rank_le_card_height A₀.val).trans (by simp), Q, A₀, hA₀H, hA₀psd,
    hQiso, hQpd, fun A hA ↦ Subtype.ext <| by simpa using hrec A.val A.2 (hker A hA)⟩

/-- **Facial reduction for `matrixOpSys d`-lifts**: every `matrixOpSys d`-lift of `S` reduces
automatically to a proper `matrixOpSys r`-lift for some `r ≤ d`. -/
theorem exists_hasProperOpSysLift_matrixOpSys_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : MatrixOrder X) (d : ℕ) (h : HasOpSysLift S (matrixOpSys d)) :
    ∃ r ≤ d, HasProperOpSysLift S (matrixOpSys r) := by
  obtain ⟨H, π, _, hcones⟩ := h
  let H₁ : Submodule ℝ (HermitianMat d) :=
    Submodule.span ℝ {A : HermitianMat d | A ∈ H ∧ A.val.PosSemidef}
  have hH₁_le : H₁ ≤ H := Submodule.span_le.mpr fun _ hA ↦ hA.1
  obtain ⟨r, hr_le, Q, A₀, hA₀H, hA₀psd, -, hQpd, hrec⟩ := exists_facial_compression H
  let γ₁ : H₁ →ₗ[ℝ] HermitianMat r := (Matrix.hermitianCongr Q).comp H₁.subtype
  have hlift : (Matrix.hermitianCongr Qᴴ).comp γ₁ = H₁.subtype :=
    LinearMap.ext fun ⟨A, hA⟩ ↦ hrec A hA
  have hγ₁_inj : Function.Injective γ₁ := fun a₁ a₂ heq ↦
    Subtype.ext <| by
      have h1 := congrArg (Matrix.hermitianCongr Qᴴ) heq
      change ((Matrix.hermitianCongr Qᴴ).comp γ₁) a₁ = ((Matrix.hermitianCongr Qᴴ).comp γ₁) a₂
        at h1
      rwa [hlift] at h1
  have hcone_iff : ∀ s (B₁ : H₁ ⊗[ℝ] HermitianMat s),
      matrixAmplify γ₁ s B₁ ∈ (matrixOpSys r).cone s ↔
        matrixAmplify H₁.subtype s B₁ ∈ (matrixOpSys d).cone s := fun s B₁ ↦
    ⟨fun hB₁ ↦ by
        have hcp := hermitianCongr_isCompletelyPositive Qᴴ s _ hB₁
        rwa [← LinearMap.comp_apply, ← matrixAmplify_comp, hlift] at hcp,
      fun hB₁ ↦ by
        rw [show matrixAmplify γ₁ s B₁ =
          matrixAmplify (Matrix.hermitianCongr Q) s (matrixAmplify H₁.subtype s B₁) by
            rw [← LinearMap.comp_apply, ← matrixAmplify_comp]]
        exact hermitianCongr_isCompletelyPositive Q s _ hB₁⟩
  refine ⟨r, hr_le, HasProperOpSysLift.of_isProperOpSysLift
    (π := π.comp (Submodule.inclusion hH₁_le)) (γ := γ₁)
    ⟨⟨hγ₁_inj, fun s ↦ ?_⟩, ⟨A₀, Submodule.subset_span ⟨hA₀H, hA₀psd⟩⟩,
      by rw [baseCone_matrixOpSys r]; exact posDef_mem_interior_psdCone hQpd⟩⟩
  rw [hcones s]; ext a; simp only [PointedCone.mem_map, PointedCone.mem_comap]; constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨B₁, rfl⟩ := exists_lift_to_psdSpan_of_mem_matrixOpSys H H₁ rfl hH₁_le hB
    exact ⟨B₁, (hcone_iff s B₁).mpr (by rwa [← LinearMap.comp_apply, ← matrixAmplify_comp] at hB),
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp]⟩
  · rintro ⟨B₁, hB₁, rfl⟩
    exact ⟨matrixAmplify (Submodule.inclusion hH₁_le) s B₁,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp]; exact (hcone_iff s B₁).mp hB₁,
      by rw [← LinearMap.comp_apply, ← matrixAmplify_comp]⟩

/-- **Facial reduction for `matrixOpSys d`-realizations**: every `matrixOpSys d`-realization `ψ`
of `S` compresses via an isometry `Q : Matrix (Fin d) (Fin r) ℂ` (`r ≤ d`, `Qᴴ * Q = 1`) to a
proper `matrixOpSys r`-realization `(Matrix.hermitianCongr Q).comp ψ`. -/
theorem exists_proper_matrixOpSys_realization_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : MatrixOrder X) {d : ℕ} {ψ : X →ₗ[ℝ] HermitianMat d}
    (hψ : IsOpSysRealization S (matrixOpSys d) ψ) :
    ∃ (r : ℕ) (_ : r ≤ d) (Q : Matrix (Fin d) (Fin r) ℂ),
      Qᴴ * Q = 1 ∧
      IsProperOpSysRealization S (matrixOpSys r) ((Matrix.hermitianCongr Q).comp ψ) := by
  obtain ⟨r, hr_le, Q, A₀, ⟨x₀, hx₀⟩, -, hQiso, hQpd, hrec⟩ :=
    exists_facial_compression (LinearMap.range ψ)
  have hH_sub : ∀ x : X, ψ x ∈ Submodule.span ℝ
      {A : HermitianMat d | A ∈ LinearMap.range ψ ∧ A.val.PosSemidef} := fun x ↦ by
    have hx_span : x ∈ Submodule.span ℝ (S.baseCone : Set X) := by
      rw [span_eq_top_of_nonempty_interior (S.isProperCone_baseCone).2.2]; trivial
    induction hx_span using Submodule.span_induction with
    | mem c hc =>
      have hc_psd : (ψ c).val.PosSemidef := by
        have h1 := hψ.isCompletelyPositive.map_baseCone hc
        rwa [baseCone_matrixOpSys d, Matrix.mem_psdCone] at h1
      exact Submodule.subset_span ⟨⟨c, rfl⟩, hc_psd⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu
  have hlift : (Matrix.hermitianCongr Qᴴ).comp ((Matrix.hermitianCongr Q).comp ψ) = ψ :=
    LinearMap.ext fun x ↦ hrec (ψ x) (hH_sub x)
  refine ⟨r, hr_le, Q, hQiso, fun s ↦ ?_, x₀, by
    rw [baseCone_matrixOpSys r, LinearMap.comp_apply, hx₀]
    exact posDef_mem_interior_psdCone hQpd⟩
  rw [hψ s]; ext a; simp only [PointedCone.mem_comap]; constructor
  · intro ha; rw [matrixAmplify_comp, LinearMap.comp_apply]
    exact hermitianCongr_isCompletelyPositive Q s _ ha
  · intro ha; have hcp := hermitianCongr_isCompletelyPositive Qᴴ s _ ha
    rwa [← LinearMap.comp_apply, ← matrixAmplify_comp, hlift] at hcp

/-- Every `matrixOpSys d`-realization of `S` reduces to a proper `matrixOpSys r`-realization for
some `r ≤ d`. -/
theorem exists_hasProperOpSysRealization_matrixOpSys_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : MatrixOrder X) (d : ℕ) (h : HasOpSysRealization S (matrixOpSys d)) :
    ∃ r ≤ d, HasProperOpSysRealization S (matrixOpSys r) :=
  let ⟨_, hψ⟩ := h
  let ⟨r, hr, _, _, hprop⟩ := exists_proper_matrixOpSys_realization_le S hψ
  ⟨r, hr, _, hprop⟩

end FacialReduction

/-! ### Minimal operator system cones and finite-dimensional lift criteria -/

section MinimalOpSysLifts

private lemma exists_coercive_functional_of_isProperCone {m : ℕ}
    {K : PointedCone ℝ (EuclideanSpace ℝ (Fin m))} (hK : K.IsProperCone) :
    ∃ f : Module.Dual ℝ (EuclideanSpace ℝ (Fin m)),
      (∀ x ∈ K, 0 ≤ f x) ∧ (∀ x ∈ K, x ≠ 0 → 0 < f x) ∧
      IsCompact {x : EuclideanSpace ℝ (Fin m) | x ∈ K ∧ f x = 1} := by
  let E := EuclideanSpace ℝ (Fin m)
  have hK_closed : IsClosed (K : Set E) := by
    have hflc := finestLocallyConvexTopology_eq_of_finiteDimensional (V := E)
    have hc := hK.2.1; rwa [hflc] at hc
  let KP : ProperCone ℝ E := ⟨K, hK_closed⟩
  obtain ⟨w₀, hw₀⟩ := ProperCone.isSolid_innerDual_iff_isSalient.mpr
    (ProperCone.isSalient_iff.mpr fun x hx hnx ↦ hK.1 x hx hnx : KP.IsSalient)
  have hw₀_pos : ∀ x ∈ ProperCone.innerDual (ProperCone.innerDual (KP : Set E) : Set E),
      x ≠ 0 → 0 < inner ℝ w₀ x := fun x hx hx0 ↦
    ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hw₀ hx hx0
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hw₀_pos
  have hbid : ProperCone.innerDual (ProperCone.innerDual (KP : Set E) : Set E) = KP :=
    ProperCone.innerDual_innerDual KP
  refine ⟨(innerSL ℝ w₀).toLinearMap,
    fun x hx ↦ le_trans (mul_nonneg hδ_pos.le (norm_nonneg x)) (hδ_le x (hbid.symm ▸ hx)),
    fun x hx hx0 ↦ hw₀_pos x (hbid.symm ▸ hx) hx0,
    (isCompact_closedBall (0 : E) δ⁻¹).of_isClosed_subset
      (hK_closed.inter (isClosed_singleton.preimage (innerSL ℝ w₀).continuous)) fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : δ * ‖x‖ ≤ 1 := by
    have := hδ_le x (hbid.symm ▸ hx.1); have hfx : inner ℝ w₀ x = 1 := hx.2; linarith
  nlinarith [inv_pos.mpr hδ_pos, mul_inv_cancel₀ hδ_pos.ne']

/-- **Finite-dimensional minimal cone decomposition**: when `X` is finite-dimensional, every level
cone `(minimalOpSys C hC).cone s` equals the finite conic hull of pure tensors `c ⊗ₜ P` with
`c ∈ χ` and `P` positive semidefinite. -/
theorem minimalOpSys_cone_eq_hull_of_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (C : PointedCone ℝ X) (hC : C.IsProperCone)
    (χ : Set X) (hχ : PointedCone.hull ℝ χ = C) (s : ℕ) :
    (minimalOpSys C hC).cone s =
      PointedCone.hull ℝ {a : X ⊗[ℝ] HermitianMat s |
        ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ a = c ⊗ₜ[ℝ] P} := by
  let Kχ : PointedCone ℝ (X ⊗[ℝ] HermitianMat s) :=
    PointedCone.hull ℝ {a | ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ a = c ⊗ₜ[ℝ] P}
  let KC : PointedCone ℝ (X ⊗[ℝ] HermitianMat s) :=
    PointedCone.hull ℝ {a | ∃ c ∈ C, ∃ P : HermitianMat s, P.val.PosSemidef ∧ a = c ⊗ₜ[ℝ] P}
  have hKχ_eq : Kχ = KC := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, P, hP, rfl⟩
      exact PointedCone.subset_hull ⟨c, hχ ▸ PointedCone.subset_hull hc, P, hP, rfl⟩
    · rintro _ ⟨c, hc, P, hP, rfl⟩
      rw [← hχ, PointedCone.mem_hull_set] at hc; obtain ⟨f, hsupp, hnn, rfl⟩ := hc
      rw [Finsupp.sum, TensorProduct.sum_tmul]
      exact Kχ.sum_mem fun m hm ↦ by
        rw [← TensorProduct.smul_tmul']
        exact Kχ.smul_mem (hnn m) (PointedCone.subset_hull ⟨m, hsupp hm, P, hP, rfl⟩)
  change (minimalOpSys C hC).cone s = Kχ; rw [hKχ_eq]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ (HermitianMat s)))
    let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ (X ⊗[ℝ] HermitianMat s)))
    let eX : X ≃ₗ[ℝ] E := (Module.finBasis ℝ X).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
    let eH : HermitianMat s ≃ₗ[ℝ] F :=
      (Module.finBasis ℝ (HermitianMat s)).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
    let eW : (X ⊗[ℝ] HermitianMat s) ≃ₗ[ℝ] W :=
      (Module.finBasis ℝ (X ⊗[ℝ] HermitianMat s)).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
    let CE := C.map eX.toLinearMap; let PF := (Matrix.psdCone s).map eH.toLinearMap
    obtain ⟨f₁, -, hf₁_pos, hB₁_comp⟩ :=
      exists_coercive_functional_of_isProperCone (hC.map_linearEquiv eX)
    obtain ⟨f₂, -, hf₂_pos, hB₂_comp⟩ :=
      exists_coercive_functional_of_isProperCone ((isProperCone_psdCone s).map_linearEquiv eH)
    let Φ : E →ₗ[ℝ] F →ₗ[ℝ] W :=
      LinearMap.mk₂ ℝ (fun x y ↦ eW (eX.symm x ⊗ₜ[ℝ] eH.symm y))
        (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
        (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    let ΦL : E →L[ℝ] F →L[ℝ] W :=
      LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap.toLinearMap).comp Φ)
    let A : Set W := (fun p : E × F ↦ Φ p.1 p.2) '' ({x | x ∈ CE ∧ f₁ x = 1} ×ˢ
      {y | y ∈ PF ∧ f₂ y = 1})
    let L : Module.Dual ℝ W :=
      (TensorProduct.lift (LinearMap.mk₂ ℝ (fun x P ↦ f₁ (eX x) * f₂ (eH P))
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring))).comp eW.symm.toLinearMap
    have hA_closed : IsClosed (PointedCone.hull ℝ A : Set W) :=
      VariationalAnalysis.isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull
        ((hB₁_comp.prod hB₂_comp).image ΦL.continuous₂) fun h0 ↦ by
          have hL1 : L (0 : W) = 1 := convexHull_min
            (by rintro _ ⟨⟨x, y⟩, ⟨⟨_, hx1⟩, ⟨_, hy1⟩⟩, rfl⟩; simp [L, Φ, hx1, hy1])
            ((convex_singleton (1 : ℝ)).linear_preimage L) h0
          simp at hL1
    have hmap_eq : KC.map eW.toLinearMap = PointedCone.hull ℝ A := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, ha, rfl⟩
        induction ha using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨c, hc, P, hP, rfl⟩; change eW (c ⊗ₜ[ℝ] P) ∈ PointedCone.hull ℝ A
          have hcE : eX c ∈ CE := ⟨c, hc, rfl⟩; have hPF : eH P ∈ PF := ⟨P, hP, rfl⟩
          by_cases hc0 : eX c = 0
          · simp [show c = 0 from eX.injective (by simpa using hc0)]
          · by_cases hP0 : eH P = 0
            · simp [show P = 0 from eH.injective (by simpa using hP0)]
            · have hr1 := hf₁_pos _ hcE hc0; have hr2 := hf₂_pos _ hPF hP0
              rw [show eW (c ⊗ₜ[ℝ] P) = (f₁ (eX c) * f₂ (eH P)) •
                    Φ ((f₁ (eX c))⁻¹ • eX c) ((f₂ (eH P))⁻¹ • eH P) by
                simp only [map_smul, LinearMap.smul_apply, smul_smul, Φ, LinearMap.mk₂_apply,
                  LinearEquiv.symm_apply_apply]
                rw [show f₁ (eX c) * f₂ (eH P) * ((f₂ (eH P))⁻¹ * (f₁ (eX c))⁻¹) = 1 by
                  field_simp [hr1.ne', hr2.ne'], one_smul]]
              exact (PointedCone.hull ℝ A).smul_mem (mul_pos hr1 hr2).le <|
                PointedCone.subset_hull ⟨(_, _), ⟨⟨CE.smul_mem (inv_pos.mpr hr1).le hcE,
                  by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hr1.ne']⟩,
                  ⟨PF.smul_mem (inv_pos.mpr hr2).le hPF,
                  by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hr2.ne']⟩⟩, rfl⟩
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add]; exact (PointedCone.hull ℝ A).add_mem h1 h2
        | smul r _ _ h1 =>
          rw [LinearMap.map_smul_of_tower]; exact (PointedCone.hull ℝ A).smul_mem r.2 h1
      · rintro _ ⟨⟨x, y⟩, ⟨⟨⟨c, hc, rfl⟩, -⟩, ⟨⟨P, hP, rfl⟩, -⟩⟩, rfl⟩
        exact ⟨c ⊗ₜ[ℝ] P, PointedCone.subset_hull ⟨c, hc, P, hP, rfl⟩, by simp [Φ]⟩
    have hKC_closed : @IsClosed (X ⊗[ℝ] HermitianMat s)
        (TauCeti.finestLocallyConvexTopology (X ⊗[ℝ] HermitianMat s)) (KC : Set _) := by
      let _ : TopologicalSpace (X ⊗[ℝ] HermitianMat s) := TauCeti.finestLocallyConvexTopology _
      rw [show (KC : Set (X ⊗[ℝ] HermitianMat s)) = eW ⁻¹' (PointedCone.hull ℝ A : Set W) by
        ext a; simp only [SetLike.mem_coe, Set.mem_preimage, ← hmap_eq, PointedCone.mem_map,
          LinearEquiv.coe_coe]
        exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ eW.injective hba ▸ hb⟩]
      exact hA_closed.preimage (continuous_linearMap_finestLocallyConvexTopology eW.toLinearMap)
    intro a ha; refine (PointedCone.mem_iff_forall_algDual_nonneg hKC_closed a).mpr fun f hf ↦ ?_
    let φ : X →ₗ[ℝ] HermitianMat s := dualTensorEquiv X s f
    simpa [φ] using (mem_minimalOpSys_cone hC).mp ha φ fun c hc ↦
      (hermitianMat_posSemidef_iff_forall_pairing (φ c)).mpr fun P hP ↦ by
        rw [hermitianTransposePairing_dualTensorEquiv]
        exact hf (c ⊗ₜ[ℝ] P) (PointedCone.subset_hull ⟨c, hc, P, hP, rfl⟩)
  · rintro _ ⟨c, hc, P, hP, rfl⟩; change c ⊗ₜ[ℝ] P ∈ (minimalOpSys C hC).cone s
    rw [mem_minimalOpSys_cone]; intro φ hφ; rw [dualTensorEquiv_symm_tmul]
    exact (hermitianMat_posSemidef_iff_forall_pairing (φ c)).mp (hφ c hc) P hP

/-- **Minimal operator system lift criterion (finite-dimensional domain)**: for a proper cone `C`
with generating set `χ` in a finite-dimensional real vector space `X` and an arbitrary target
operator system `T` on `Y`, a level-1 factorization on `χ` yields a `T`-lift of `C^min`. -/
theorem hasOpSysLift_minimalOpSys_of_finiteDimensional {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ X) (hC : C.IsProperCone) (χ : Set X) (hχ : PointedCone.hull ℝ χ = C)
    (T : MatrixOrder Y) (α : X → Y) (hα : ∀ c ∈ χ, α c ∈ T.baseCone)
    (hfact : ∀ (t : ℕ) (φ : X →ₗ[ℝ] HermitianMat t), (∀ c ∈ C, (φ c).val.PosSemidef) →
      ∃ ψ : Y →ₗ[ℝ] HermitianMat t, T.IsCompletelyPositive (matrixOpSys t) ψ ∧
        ∀ c ∈ χ, φ c = ψ (α c)) :
    HasOpSysLift (minimalOpSys C hC) T := by
  classical
  have hβ : ∀ t (φ : (minimalOpSys C hC).cpCone (matrixOpSys t)),
      ∃ ψ : Y →ₗ[ℝ] HermitianMat t, T.IsCompletelyPositive (matrixOpSys t) ψ ∧
        ∀ c ∈ χ, φ.1 c = ψ (α c) := fun t φ ↦
    hfact t φ.1 ((isCompletelyPositive_minimalOpSys_iff C hC φ.1).mp φ.2)
  let β : ∀ t, (minimalOpSys C hC).cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t) :=
    fun t φ ↦ ⟨(hβ t φ).choose, (hβ t φ).choose_spec.1⟩
  have hdecomp : ∀ s (a : (minimalOpSys C hC).cone s), ∃ f : (X ⊗[ℝ] HermitianMat s) →₀ ℝ,
      (↑f.support : Set _) ⊆
        {z | ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ z = c ⊗ₜ[ℝ] P} ∧
      (∀ z, 0 ≤ f z) ∧ f.sum (fun z r ↦ r • z) = a.1 := fun s a ↦
    PointedCone.mem_hull_set.mp (minimalOpSys_cone_eq_hull_of_finiteDimensional C hC χ hχ s ▸ a.2)
  let mapPure : ∀ s, (X ⊗[ℝ] HermitianMat s) → Y ⊗[ℝ] HermitianMat s := fun s z ↦
    if hz : ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ z = c ⊗ₜ[ℝ] P then
      α hz.choose ⊗ₜ[ℝ] hz.choose_spec.2.choose
    else 0
  let α_lvl : ∀ s, (minimalOpSys C hC).cone s → T.cone s := fun s a ↦
    ⟨∑ z ∈ (hdecomp s a).choose.support, (hdecomp s a).choose z • mapPure s z,
      (T.cone s).sum_mem fun z hz ↦ (T.cone s).smul_mem ((hdecomp s a).choose_spec.2.1 z) (by
        have hmem : ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ z = c ⊗ₜ[ℝ] P :=
          (hdecomp s a).choose_spec.1 hz
        simp only [mapPure, hmem, ↓reduceDIte]
        exact tmul_mem_cone_of_mem_baseCone_of_posSemidef T (hα _ hmem.choose_spec.1)
          hmem.choose_spec.2.choose_spec.1)⟩
  refine hasOpSysLift_of_hasOpSysFactorization (minimalOpSys C hC) T ⟨α_lvl, β, fun s t a φ ↦ ?_⟩
  rw [opSysSlack_eq_iff]; dsimp only [α_lvl]
  conv_lhs => rw [← (hdecomp s a).choose_spec.2.2]
  rw [Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hmem : ∃ c ∈ χ, ∃ P : HermitianMat s, P.val.PosSemidef ∧ z = c ⊗ₜ[ℝ] P :=
    (hdecomp s a).choose_spec.1 hz
  rw [map_smul, map_smul]; congr 1
  simp only [mapPure, hmem, ↓reduceDIte, matrixAmplify_tmul]
  conv_lhs => rw [hmem.choose_spec.2.choose_spec.2]
  rw [matrixAmplify_tmul, (hβ t φ).choose_spec.2 _ hmem.choose_spec.1]

/-- **Minimal operator system lift criterion (finite-dimensional target)**: for a proper cone `C`
with generating set `χ` in an arbitrary real vector space `X` and an operator system `T` on a
finite-dimensional space `Y`, a level-1 factorization on `χ` automatically forces `X` to be
finite-dimensional and yields a `T`-lift of `C^min`. -/
theorem hasOpSysLift_minimalOpSys_of_target_finiteDimensional {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (C : PointedCone ℝ X) (hC : C.IsProperCone) (χ : Set X) (hχ : PointedCone.hull ℝ χ = C)
    (T : MatrixOrder Y) (α : X → Y) (hα : ∀ c ∈ χ, α c ∈ T.baseCone)
    (hfact : ∀ (t : ℕ) (φ : X →ₗ[ℝ] HermitianMat t), (∀ c ∈ C, (φ c).val.PosSemidef) →
      ∃ ψ : Y →ₗ[ℝ] HermitianMat t, T.IsCompletelyPositive (matrixOpSys t) ψ ∧
        ∀ c ∈ χ, φ c = ψ (α c)) :
    HasOpSysLift (minimalOpSys C hC) T := by
  classical
  have hg : ∀ f : C.algDual, ∃ g : Module.Dual ℝ Y, ∀ c ∈ χ, f.1 c = g (α c) := fun f ↦ by
    let φ : X →ₗ[ℝ] HermitianMat 1 := hermitianMatOneEquiv.symm.toLinearMap.comp f.1
    obtain ⟨ψ, -, hψ_eq⟩ := hfact 1 φ fun c hc ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (φ c).2 fun v ↦ by
        rw [show star v ⬝ᵥ ((φ c).val *ᵥ v) = ((f.1 c : ℝ) : ℂ) * (star (v 0) * v 0) by
          simp [dotProduct, Matrix.mulVec, φ]; ring]
        exact mul_nonneg (by exact_mod_cast f.2 c hc) (star_mul_self_nonneg (v 0))
    exact ⟨hermitianMatOneEquiv.toLinearMap.comp ψ, fun c hc ↦ by
      simpa [φ] using congrArg hermitianMatOneEquiv (hψ_eq c hc)⟩
  let Z : Submodule ℝ (X × Y) :=
    { carrier := {p | ∀ f : C.algDual, f.1 p.1 = (hg f).choose p.2}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hp hq f ↦ by simp [map_add, hp f, hq f]
      smul_mem' := fun _ _ hp f ↦ by simp [map_smul, hp f] }
  let πX : Z →ₗ[ℝ] X := (LinearMap.fst ℝ X Y).comp Z.subtype
  let πY : Z →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y).comp Z.subtype
  have hπY_inj : Function.Injective πY := by
    rw [injective_iff_map_eq_zero]; rintro ⟨⟨x, y⟩, hZ⟩ hy; have hy0 : y = 0 := hy
    have hfx0 : ∀ f ∈ C.algDual, f x = 0 := fun f hf ↦ by
      have := hZ ⟨f, hf⟩; rwa [hy0, map_zero] at this
    exact Subtype.ext (Prod.ext (hC.1 x
      ((PointedCone.mem_iff_forall_algDual_nonneg hC.2.1 x).mpr fun f hf ↦ by rw [hfx0 f hf])
      ((PointedCone.mem_iff_forall_algDual_nonneg hC.2.1 (-x)).mpr fun f hf ↦ by
        rw [map_neg, hfx0 f hf, neg_zero])) hy0)
  have _ : FiniteDimensional ℝ Z := FiniteDimensional.of_injective πY hπY_inj
  have hπX_surj : Function.Surjective πX := by
    rw [← LinearMap.range_eq_top]; refine top_unique ?_
    rw [← span_eq_top_of_nonempty_interior hC.2.2, ← hχ]
    have hsub : Submodule.span ℝ χ ≤ LinearMap.range πX :=
      Submodule.span_le.mpr fun c hc ↦ ⟨⟨(c, α c), fun f ↦ (hg f).choose_spec c hc⟩, rfl⟩
    exact Submodule.span_le.mpr fun x hx ↦ hsub (PointedCone.hull_le_span ℝ χ hx)
  have _ : FiniteDimensional ℝ X := Module.Finite.of_surjective πX hπX_surj
  exact hasOpSysLift_minimalOpSys_of_finiteDimensional C hC χ hχ T α hα hfact

end MinimalOpSysLifts

/-! ### Linear `T`-factorizations, realizations, and free spectrahedra -/

section LinearFactorization

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A *linear `T`-factorization* of the slack operator of `S` consists of a completely positive
map `ψ : X →ₗ[ℝ] Y` and maps `β t : S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)` such that
`[a, φ]_S = [ψ[a], β t φ]_T` for all `s, t, a, φ`. -/
def HasLinearOpSysFactorization (S : MatrixOrder X) (T : MatrixOrder Y) : Prop :=
  ∃ (ψ : X →ₗ[ℝ] Y) (hψ : S.IsCompletelyPositive T ψ)
    (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
    ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
      opSysSlack S a φ = opSysSlack T ⟨matrixAmplify ψ s a.1, hψ s a.1 a.2⟩ (β t φ)
lemma hasLinearOpSysFactorization_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasLinearOpSysFactorization S T ↔
      ∃ (ψ : X →ₗ[ℝ] Y) (hψ : S.IsCompletelyPositive T ψ)
        (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
        ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
          opSysSlack S a φ = opSysSlack T ⟨matrixAmplify ψ s a.1, hψ s a.1 a.2⟩ (β t φ) := Iff.rfl
@[simp, grind =] lemma hasLinearOpSysFactorization_iff (S : MatrixOrder X) (T : MatrixOrder Y) :
    HasLinearOpSysFactorization S T ↔
      ∃ (ψ : X →ₗ[ℝ] Y) (hψ : S.IsCompletelyPositive T ψ)
        (β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t)),
        ∀ s t (a : S.cone s) (φ : S.cpCone (matrixOpSys t)),
          opSysSlack S a φ = opSysSlack T ⟨matrixAmplify ψ s a.1, hψ s a.1 a.2⟩ (β t φ) := Iff.rfl

/-- Every linear `T`-factorization is in particular a `T`-factorization. -/
theorem HasLinearOpSysFactorization.hasOpSysFactorization {S : MatrixOrder X} {T : MatrixOrder Y}
    (h : HasLinearOpSysFactorization S T) : HasOpSysFactorization S T :=
  let ⟨ψ, hψ, β, hfact⟩ := h
  ⟨fun s a ↦ ⟨matrixAmplify ψ s a.1, hψ s a.1 a.2⟩, β, hfact⟩

/-- **Realization–factorization theorem (sufficiency)**: if the slack operator of `S` admits a
linear `T`-factorization, then `S` admits a `T`-realization (in arbitrary dimension). -/
theorem hasOpSysRealization_of_hasLinearOpSysFactorization (S : MatrixOrder X) (T : MatrixOrder Y)
    (h : HasLinearOpSysFactorization S T) : HasOpSysRealization S T := by
  obtain ⟨ψ, hψ, β, hfact⟩ := h
  have hcomp_eq : ∀ t (φ : S.cpCone (matrixOpSys t)), φ.1 = (β t φ).1.comp ψ := fun t φ ↦ by
    refine LinearMap.ext fun x ↦ ?_
    have hx_span : x ∈ Submodule.span ℝ (S.baseCone : Set X) := by
      rw [span_eq_top_of_nonempty_interior (S.isProperCone_baseCone).2.2]; trivial
    induction hx_span using Submodule.span_induction with
    | mem c hc =>
      have h1 := (opSysSlack_eq_iff S T ⟨c ⊗ₜ[ℝ] HermitianMat.one 1,
        MatrixOrder.mem_baseCone.mp hc⟩ φ _ (β t φ)).mp
        (hfact 1 t ⟨c ⊗ₜ[ℝ] HermitianMat.one 1, MatrixOrder.mem_baseCone.mp hc⟩ φ)
      simpa using congrArg (levelOneEquiv (HermitianMat t)) h1
    | zero => simp
    | add _ _ _ _ hu hv => simp [map_add, hu, hv]
    | smul _ _ _ hu => simp [map_smul, hu]
  refine ⟨ψ, fun s ↦ ?_⟩; ext a; rw [PointedCone.mem_comap]
  refine ⟨fun ha ↦ hψ s a ha, fun ha ↦ ?_⟩
  refine (PointedCone.mem_iff_forall_algDual_nonneg (S.isProper s).2.1 a).mpr fun f hf ↦ ?_
  let φ : X →ₗ[ℝ] HermitianMat s := dualTensorEquiv X s f
  have hφ_cp : S.IsCompletelyPositive (matrixOpSys s) φ :=
    (S.dualTensorEquiv_symm_mem_algDual_iff s φ).mp (by simpa [φ] using hf)
  have hcomp : φ = (β s ⟨φ, hφ_cp⟩).1.comp ψ := hcomp_eq s ⟨φ, hφ_cp⟩
  have hpsd : (hermitianTensorEquiv s s (matrixAmplify φ s a)).val.PosSemidef := by
    rw [hcomp, matrixAmplify_comp, LinearMap.comp_apply, ← mem_matrixOpSys_cone]
    exact (β s ⟨φ, hφ_cp⟩).2 s _ ha
  simpa [φ] using dualTensorEquiv_symm_nonneg_of_posSemidef X φ hpsd

private lemma exists_cp_factorization_of_isProperOpSysRealization {S : MatrixOrder X}
    {T : MatrixOrder Y} {ψ : X →ₗ[ℝ] Y} (h : IsProperOpSysRealization S T ψ) :
    ∃ β : ∀ t, S.cpCone (matrixOpSys t) → T.cpCone (matrixOpSys t),
      ∀ t (φ : S.cpCone (matrixOpSys t)), (β t φ).1.comp ψ = φ.1 := by
  classical
  have hS_eq : S = T.comap ψ h.1.injective h.2 :=
    MatrixOrder.ext (funext fun s ↦ by rw [h.1 s, comap_eq_pullback_cones])
  have hext : ∀ t (φ : S.cpCone (matrixOpSys t)),
      ∃ Φ : Y →ₗ[ℝ] HermitianMat t, T.IsCompletelyPositive (matrixOpSys t) Φ ∧ Φ.comp ψ = φ.1 :=
    fun t φ ↦ T.exists_isCompletelyPositive_extension ψ h.1.injective h.2 φ.1 (hS_eq ▸ φ.2)
  exact ⟨fun t φ ↦ ⟨(hext t φ).choose, (hext t φ).choose_spec.1⟩,
    fun t φ ↦ (hext t φ).choose_spec.2⟩

/-- **Realization–factorization theorem (necessity)**: if `S` admits a proper `T`-realization,
then the slack operator of `S` admits a linear `T`-factorization (in arbitrary dimension). -/
theorem hasLinearOpSysFactorization_of_hasProperOpSysRealization (S : MatrixOrder X)
    (T : MatrixOrder Y) (h : HasProperOpSysRealization S T) :
    HasLinearOpSysFactorization S T := by
  obtain ⟨ψ, hprop⟩ := h
  obtain ⟨β, hβ⟩ := exists_cp_factorization_of_isProperOpSysRealization hprop
  refine ⟨ψ, hprop.1.isCompletelyPositive, β, fun s t a φ ↦
    (opSysSlack_eq_iff S T a φ _ (β t φ)).mpr ?_⟩
  rw [← LinearMap.comp_apply, ← matrixAmplify_comp, hβ t φ]

/-- An operator system `S` is a free spectrahedron of size `d` if and only if its slack operator
admits a linear `matrixOpSys d`-factorization. -/
theorem isFreeSpectrahedron_iff_hasLinearOpSysFactorization (S : MatrixOrder X) (d : ℕ) :
    IsFreeSpectrahedron S d ↔ HasLinearOpSysFactorization S (matrixOpSys d) := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, hasOpSysRealization_of_hasLinearOpSysFactorization S (matrixOpSys d)⟩
  obtain ⟨r, -, Q, -, hprop⟩ := exists_proper_matrixOpSys_realization_le S hψ
  obtain ⟨βr, hβr⟩ := exists_cp_factorization_of_isProperOpSysRealization hprop
  let βd : ∀ t, S.cpCone (matrixOpSys t) → (matrixOpSys d).cpCone (matrixOpSys t) :=
    fun t φ ↦ ⟨(βr t φ).1.comp (Matrix.hermitianCongr Q),
      isCompletelyPositive_comp (βr t φ).2 (hermitianCongr_isCompletelyPositive Q)⟩
  refine ⟨ψ, hψ.isCompletelyPositive, βd, fun s t a φ ↦
    (opSysSlack_eq_iff S (matrixOpSys d) a φ _ (βd t φ)).mpr ?_⟩
  rw [← LinearMap.comp_apply, ← matrixAmplify_comp,
    show (βd t φ).1.comp ψ = (βr t φ).1.comp ((Matrix.hermitianCongr Q).comp ψ) from rfl, hβr t φ]

/-- A minimal operator system `minimalOpSys C hC` is a free spectrahedron of size `d` if and only
if the level-1 factorization map `α` on any generating set `χ` of `C` can be chosen to be a
positive linear map `X →ₗ[ℝ] HermitianMat d`. -/
theorem isFreeSpectrahedron_minimalOpSys_iff (C : PointedCone ℝ X) (hC : C.IsProperCone)
    (χ : Set X) (hχ : PointedCone.hull ℝ χ = C) (d : ℕ) :
    IsFreeSpectrahedron (minimalOpSys C hC) d ↔
      ∃ α : X →ₗ[ℝ] HermitianMat d, (∀ c ∈ C, (α c).val.PosSemidef) ∧
        ∀ (t : ℕ) (φ : X →ₗ[ℝ] HermitianMat t), (∀ c ∈ C, (φ c).val.PosSemidef) →
          ∃ ψ : HermitianMat d →ₗ[ℝ] HermitianMat t,
            (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) ψ ∧
            ∀ c ∈ χ, φ c = ψ (α c) := by
  classical
  rw [isFreeSpectrahedron_iff_hasLinearOpSysFactorization]; constructor
  · rintro ⟨α, hα_cp, β, hfact⟩
    refine ⟨α, (isCompletelyPositive_minimalOpSys_iff C hC α).mp hα_cp, fun t φ hφ ↦ ?_⟩
    have hφ_cp : (minimalOpSys C hC).IsCompletelyPositive (matrixOpSys t) φ :=
      (isCompletelyPositive_minimalOpSys_iff C hC φ).mpr hφ
    refine ⟨(β t ⟨φ, hφ_cp⟩).1, (β t ⟨φ, hφ_cp⟩).2, fun c hc ↦ ?_⟩
    have hc1 : c ⊗ₜ[ℝ] HermitianMat.one 1 ∈ (minimalOpSys C hC).cone 1 := by
      rw [← MatrixOrder.mem_baseCone, baseCone_minimalOpSys]; exact hχ ▸ PointedCone.subset_hull hc
    have h1 := (opSysSlack_eq_iff (minimalOpSys C hC) (matrixOpSys d) ⟨_, hc1⟩ ⟨φ, hφ_cp⟩ _
      (β t ⟨φ, hφ_cp⟩)).mp (hfact 1 t ⟨_, hc1⟩ ⟨φ, hφ_cp⟩)
    simpa using congrArg (levelOneEquiv (HermitianMat t)) h1
  · rintro ⟨α, hα_pos, hfact⟩
    have hβ : ∀ t (φ : (minimalOpSys C hC).cpCone (matrixOpSys t)),
        ∃ ψ : HermitianMat d →ₗ[ℝ] HermitianMat t,
          (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) ψ ∧ ψ.comp α = φ.1 := fun t φ ↦ by
      obtain ⟨ψ, hψ_cp, hψ_eq⟩ :=
        hfact t φ.1 ((isCompletelyPositive_minimalOpSys_iff C hC φ.1).mp φ.2)
      refine ⟨ψ, hψ_cp, LinearMap.ext fun x ↦ ?_⟩
      have hx_span : x ∈ Submodule.span ℝ χ :=
        (Submodule.span_le.mpr (hχ ▸ PointedCone.hull_le_span ℝ χ))
          (by rw [span_eq_top_of_nonempty_interior hC.2.2]; trivial)
      induction hx_span using Submodule.span_induction with
      | mem c hc => exact (hψ_eq c hc).symm
      | zero => simp
      | add _ _ _ _ hu hv => simp [map_add, hu, hv]
      | smul _ _ _ hu => simp [map_smul, hu]
    refine ⟨α, (isCompletelyPositive_minimalOpSys_iff C hC α).mpr hα_pos,
      fun t φ ↦ ⟨(hβ t φ).choose, (hβ t φ).choose_spec.1⟩, fun s t a φ ↦
        (opSysSlack_eq_iff (minimalOpSys C hC) (matrixOpSys d) a φ _ _).mpr ?_⟩
    change matrixAmplify φ.1 s a.1 = matrixAmplify (hβ t φ).choose s (matrixAmplify α s a.1)
    rw [← LinearMap.comp_apply, ← matrixAmplify_comp, (hβ t φ).choose_spec.2]

end LinearFactorization

/-! ### Simplex and polyhedral minimal operator system examples -/

section SimplexAndPolyhedralExamples

/-- The nonnegative orthant cone `ℝ≥0^n` inside `Fin n → ℝ`. -/
def nonnegOrthantCone (n : ℕ) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.positive ℝ (Fin n → ℝ)
lemma nonnegOrthantCone_def (n : ℕ) :
    nonnegOrthantCone n = PointedCone.positive ℝ (Fin n → ℝ) := rfl
@[simp, grind =] lemma mem_nonnegOrthantCone {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthantCone n ↔ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- The nonnegative orthant `nonnegOrthantCone n` is a proper cone in `Fin n → ℝ`. -/
theorem isProperCone_nonnegOrthant (n : ℕ) : (nonnegOrthantCone n).IsProperCone := by
  refine ⟨fun x hx hnx ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i), ?_,
    ⟨fun _ ↦ 1, ?_⟩⟩
  · let _ : TopologicalSpace (Fin n → ℝ) := TauCeti.finestLocallyConvexTopology (Fin n → ℝ)
    let proj (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    rw [show (nonnegOrthantCone n : Set (Fin n → ℝ)) = ⋂ i : Fin n, (proj i) ⁻¹' Set.Ici 0 by
      ext x; simp [proj]]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage (continuous_linearMap_finestLocallyConvexTopology (proj i))
  · rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore (nonnegOrthantCone n).convex]
    intro x; let M : ℝ := 1 + ∑ i : Fin n, |x i|
    have hM : 0 < M := lt_of_lt_of_le one_pos
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    refine ⟨M⁻¹, inv_pos.mpr hM, fun i ↦ ?_⟩
    have hle : |x i| ≤ M := by
      have := Finset.single_le_sum (f := fun j : Fin n ↦ |x j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i); linarith
    have h2 : M⁻¹ * |x i| ≤ 1 := by rw [inv_mul_le_iff₀ hM, mul_one]; exact hle
    change 0 ≤ 1 + M⁻¹ * x i; nlinarith [neg_abs_le (x i), inv_pos.mpr hM]

private def diagUnit (m : ℕ) (i : Fin m) : HermitianMat m :=
  ⟨Matrix.single i i 1, by
    change (Matrix.single i i (1 : ℂ))ᴴ = Matrix.single i i 1
    ext a b; simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2]⟩

private lemma diagUnit_posSemidef (m : ℕ) (i : Fin m) : (diagUnit m i).val.PosSemidef := by
  rw [show (diagUnit m i).val =
      Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) by
    ext a b
    simp only [diagUnit, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.single_apply]
    by_cases ha : a = i
    · by_cases hb : b = i
      · simp [ha, hb]
      · simp [ha, hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]]
  exact Matrix.posSemidef_vecMulVec_self_star _

private lemma exists_cp_map_diagUnit {m t : ℕ} (P : Fin m → HermitianMat t)
    (hP : ∀ i : Fin m, (P i).val.PosSemidef) :
    ∃ ψ : HermitianMat m →ₗ[ℝ] HermitianMat t,
      (matrixOpSys m).IsCompletelyPositive (matrixOpSys t) ψ ∧
      ∀ i : Fin m, ψ (diagUnit m i) = P i := by
  classical
  have hq : ∀ l : Fin m,
      ∃ q : Fin t → Fin t → ℂ, (P l).val = ∑ k : Fin t, Matrix.vecMulVec (q k) (star (q k)) :=
    fun l ↦ (hP l).exists_vecMulVec_fin
  let q : Fin m → Fin t → Fin t → ℂ := fun l ↦ (hq l).choose
  let V : Fin (m * t) → Matrix (Fin m) (Fin t) ℂ := fun p ↦
    Matrix.of fun a b ↦
      if a = (finProdFinEquiv.symm p).1 then star (q (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2 b) else 0
  refine ⟨∑ p : Fin (m * t), Matrix.hermitianCongr (V p), kraus_isCompletelyPositive V,
    fun i ↦ Subtype.ext ?_⟩
  rw [LinearMap.coe_sum, Finset.sum_apply, val_finset_sum_hermitian]; ext a b
  rw [Matrix.sum_apply, ← (finProdFinEquiv (m := m) (n := t)).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (l : Fin m) (k : Fin t),
      ((Matrix.hermitianCongr (V (finProdFinEquiv (l, k)))) (diagUnit m i)).val a b =
        if i = l then q l k a * star (q l k b) else 0 := fun l k ↦ by
    simp only [Matrix.hermitianCongr_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      diagUnit, Matrix.single_apply, V, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · by_cases hil : i = l <;> simp [hil]
      · intro r _ hri; simp [hri.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · intro r _ hri; rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [hri.symm]), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  simp_rw [hterm]
  rw [Finset.sum_eq_single i (fun l _ hli ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hli.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte]; rw [(hq i).choose_spec, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.vecMulVec_apply, q]

/-- The minimal operator system over the `n`-dimensional nonnegative orthant (simplex cone) is a
free spectrahedron of size `n`. -/
theorem isFreeSpectrahedron_minimalOpSys_nonnegOrthant (n : ℕ) :
    IsFreeSpectrahedron
      (minimalOpSys (nonnegOrthantCone n) (isProperCone_nonnegOrthant n)) n := by
  let χ : Set (Fin n → ℝ) := Set.range (fun i : Fin n ↦ Pi.single i (1 : ℝ))
  have hχ : PointedCone.hull ℝ χ = nonnegOrthantCone n := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩ j; by_cases h : j = i <;> simp [h]
    · rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      exact (PointedCone.hull ℝ χ).sum_mem fun i _ ↦
        (PointedCone.hull ℝ χ).smul_mem (hx i) (PointedCone.subset_hull ⟨i, rfl⟩)
  rw [isFreeSpectrahedron_minimalOpSys_iff _ _ χ hχ n]
  let α : (Fin n → ℝ) →ₗ[ℝ] HermitianMat n :=
    ∑ i : Fin n, (LinearMap.proj i).smulRight (diagUnit n i)
  have hα_single : ∀ i : Fin n, α (Pi.single i (1 : ℝ)) = diagUnit n i := fun i ↦ by
    simp only [α, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  refine ⟨α, fun c hc ↦ Matrix.mem_psdCone.mp ?_, fun t φ hφ ↦ ?_⟩
  · simp only [α, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
    exact (Matrix.psdCone n).sum_mem fun i _ ↦
      (Matrix.psdCone n).smul_mem (hc i) (diagUnit_posSemidef n i)
  · obtain ⟨ψ, hψ_cp, hψ_eq⟩ := exists_cp_map_diagUnit (fun i : Fin n ↦ φ (Pi.single i 1))
      fun i ↦ hφ _ (hχ ▸ PointedCone.subset_hull ⟨i, rfl⟩)
    refine ⟨ψ, hψ_cp, ?_⟩; rintro _ ⟨i, rfl⟩; rw [hα_single i, hψ_eq i]

/-- The minimal operator system over any proper polyhedral cone in `Fin n → ℝ` generated by `m`
rays is a free spectrahedrop of size `m`. -/
theorem isFreeSpectrahedrop_minimalOpSys_polyhedral {n m : ℕ}
    (C : PointedCone ℝ (Fin n → ℝ)) (hC : C.IsProperCone)
    (c : Fin m → (Fin n → ℝ)) (hc : PointedCone.hull ℝ (Set.range c) = C) :
    IsFreeSpectrahedrop (minimalOpSys C hC) m := by
  classical
  let α : (Fin n → ℝ) → HermitianMat m := fun x ↦
    if hx : x ∈ Set.range c then diagUnit m hx.choose else 0
  refine hasOpSysLift_minimalOpSys_of_finiteDimensional C hC (Set.range c) hc (matrixOpSys m) α
    (fun x hx ↦ ?_) (fun t φ hφ ↦ ?_)
  · rw [baseCone_matrixOpSys m, Matrix.mem_psdCone]; simp only [α, hx, ↓reduceDIte]
    exact diagUnit_posSemidef m hx.choose
  · obtain ⟨ψ, hψ_cp, hψ_eq⟩ := exists_cp_map_diagUnit (fun i : Fin m ↦ φ (c i))
      fun i ↦ hφ _ (hc ▸ PointedCone.subset_hull ⟨i, rfl⟩)
    refine ⟨ψ, hψ_cp, fun x hx ↦ ?_⟩
    simp only [α, hx, ↓reduceDIte]; rw [hψ_eq hx.choose, hx.choose_spec]

/-- Whenever `m > n`, no linear map `L : (Fin n → ℝ) →ₗ[ℝ] HermitianMat m` can map `m` vectors
`c : Fin m → (Fin n → ℝ)` to the `m` linearly independent diagonal matrix units `E_{ii}`. -/
theorem not_exists_linear_diag_extension {n m : ℕ} (hnm : n < m) (c : Fin m → (Fin n → ℝ)) :
    ¬ ∃ L : (Fin n → ℝ) →ₗ[ℝ] HermitianMat m,
      ∀ i : Fin m, (L (c i)).val = Matrix.single i i 1 := by
  rintro ⟨L, hL⟩
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ (⟨L (c i), ⟨c i, rfl⟩⟩ : LinearMap.range L)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : (∑ j : Fin m, g j • L (c j)).val i i = 0 := by
      simpa [Submodule.coe_sum] using congrArg (fun u : LinearMap.range L ↦ u.1.val i i) hg
    rw [val_finset_sum_hermitian, Matrix.sum_apply] at h0
    have hterm : ∀ j : Fin m, (g j • L (c j)).val i i = if j = i then (g i : ℂ) else 0 := fun j ↦ by
      change ((g j : ℝ) • (L (c j)).val) i i = _
      rw [hL j, Matrix.smul_apply, Complex.real_smul, Matrix.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hterm] at h0; rw [Finset.sum_ite_eq' Finset.univ i] at h0
    simp only [Finset.mem_univ, ↓reduceIte, Complex.ofReal_eq_zero] at h0; exact h0
  have hcard : m ≤ Module.finrank ℝ (LinearMap.range L) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le L
  omega

end SimplexAndPolyhedralExamples

end Papers.arxiv_2508_15348.OperatorSystem
