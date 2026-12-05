module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Modular.PPermutation.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.OfModule
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Maschke

/-!
# Permutation Modules, Resolutions, and Permutation Dimension

This module formalizes Section 1 and Remark 3.2 of Henry Harman, *"The permutation dimension of the
Klein 4-group"* (`arXiv:2507.11469`). It bridges `k[G]`-modules to
`MulAction.IsPPermutationModule` via `IsPermModule`, defines `p`-permutation resolutions
(`PermResolution`), their lengths, the `p`-permutation dimension `ppdim`, the inductive
characterization `HasPermDimLE`, and the global `p`-permutation dimension `globalPpdim`. It proves
the basic closure properties of `IsPermModule`, universe-polymorphism invariance of `ppdim`, the
subadditivity bound `ppdim (∏ i, M i) ≤ ⨆ i, ppdim (M i)` (Remark 3.2), and Maschke's vanishing
theorem `globalPpdim k G = 0` when `|G|` is invertible in `k`.

## Main declarations

- `Papers.arxiv_2507_11469.groupDistribMulAction`,
  `Papers.arxiv_2507_11469.IsPermModule`.
- `Papers.arxiv_2507_11469.PermResolution`, `Papers.arxiv_2507_11469.PermResolution.length`,
  `Papers.arxiv_2507_11469.ppdim`, `Papers.arxiv_2507_11469.HasPermDimLE`,
  `Papers.arxiv_2507_11469.ppdim_le_iff_hasPermDimLE`,
  `Papers.arxiv_2507_11469.ppdim_eq_zero_iff`,
  `Papers.arxiv_2507_11469.ppdim_eq_of_linearEquiv`,
  `Papers.arxiv_2507_11469.ppdim_pi_le`.
- `Papers.arxiv_2507_11469.globalPpdim`,
  `Papers.arxiv_2507_11469.ppdim_le_globalPpdim`,
  `Papers.arxiv_2507_11469.globalPpdim_le_iff`,
  `Papers.arxiv_2507_11469.globalPpdim_eq_zero_of_neZero_card`.

## Source correspondence

- `Klein_ppdim.tex`, Section 1 (pp. 1–2): `IsPermModule`, `PermResolution`, `ppdim`,
  `globalPpdim`, `globalPpdim_eq_zero_of_neZero_card`.
- `Klein_ppdim.tex`, Section 3.B (Remark 3.2): `ppdim_prod_le`, `ppdim_pi_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open scoped MonoidAlgebra MulAction.PermFinsupp

section PPermutationDefinitions

/-- The canonical distributive `G`-action on a `k[G]`-module `M` induced by `g ↦ single g 1`. -/
@[instance_reducible]
noncomputable def groupDistribMulAction (k G M : Type*) [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k[G] M] :
    DistribMulAction G M where
  smul g m := MonoidAlgebra.single g (1 : k) • m
  one_smul m := by
    change MonoidAlgebra.single (1 : G) (1 : k) • m = m
    rw [← MonoidAlgebra.one_def, one_smul]
  mul_smul g h m := by
    change MonoidAlgebra.single (g * h) (1 : k) • m =
      MonoidAlgebra.single g (1 : k) • MonoidAlgebra.single h (1 : k) • m
    rw [show MonoidAlgebra.single (g * h) (1 : k) =
        MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single h (1 : k) by
      simp [MonoidAlgebra.single_mul_single], mul_smul]
  smul_zero _ := smul_zero _
  smul_add _ m n := smul_add _ m n

lemma groupDistribMulAction_smul {k G M : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k[G] M]
    (g : G) (m : M) :
    (groupDistribMulAction k G M).smul g m = MonoidAlgebra.single g (1 : k) • m := rfl

/-- The `G`-action `g ↦ single g 1` commutes with `k`-scalar multiplication on any `k[G]`-module
`M` forming a scalar tower over `k`. -/
theorem groupSMulCommClass (k G M : Type*) [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    let _ : DistribMulAction G M := groupDistribMulAction k G M
    SMulCommClass G k M := by
  let _ : DistribMulAction G M := groupDistribMulAction k G M
  refine ⟨fun g c m ↦ ?_⟩
  change MonoidAlgebra.single g (1 : k) • (c • m) =
    c • (MonoidAlgebra.single g (1 : k) • m)
  rw [← algebraMap_smul k[G] c m, ← algebraMap_smul k[G] c (_ • m),
    ← mul_smul, ← mul_smul, Algebra.commutes]

/-- A `k[G]`-module `M` is a `p`-permutation module if it satisfies `MulAction.IsPPermutationModule`
under the canonical `k`-linear `G`-action `g ↦ single g 1`. -/
def IsPermModule (k G M : Type*) [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] : Prop :=
  let _ : DistribMulAction G M := groupDistribMulAction k G M
  let _ : SMulCommClass G k M := groupSMulCommClass k G M
  MulAction.IsPPermutationModule k G M

lemma isPermModule_iff {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    IsPermModule k G M ↔
      let _ : DistribMulAction G M := groupDistribMulAction k G M
      MulAction.IsPPermutationModule k G M := Iff.rfl

section PermProps

variable {k G : Type*} [Field k] [Group G]

/-- Any `k[G]`-linearly equivalent module to a `p`-permutation module is `p`-permutation. -/
theorem IsPermModule.of_linearEquiv {M N : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N]
    (hM : IsPermModule k G M) (e : M ≃ₗ[k[G]] N) : IsPermModule k G N := by
  let _ : DistribMulAction G M := groupDistribMulAction k G M
  let _ : DistribMulAction G N := groupDistribMulAction k G N
  have hi : ∀ (g : G) (n : N), e.symm (g • n) = g • e.symm n := fun g n ↦
    map_smul e.symm (MonoidAlgebra.single g (1 : k)) n
  have hr : ∀ (g : G) (m : M), e (g • m) = g • e m := fun g m ↦
    map_smul e (MonoidAlgebra.single g (1 : k)) m
  exact MulAction.IsPPermutationModule.of_retract hM
    (MulAction.isEquivariantRetract_iff.mpr
      ⟨e.symm.restrictScalars k, e.restrictScalars k,
        (MulAction.isEquivariantLinearMap_iff (G := G)).mpr hi,
        (MulAction.isEquivariantLinearMap_iff (G := G)).mpr hr,
        LinearMap.ext fun n ↦ e.apply_symm_apply n⟩)

/-- A `k[G]`-linear retract of a `p`-permutation module is `p`-permutation. -/
theorem IsPermModule.of_retract {M N : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N]
    (hN : IsPermModule k G N) (i : M →ₗ[k[G]] N) (r : N →ₗ[k[G]] M)
    (hcomp : r.comp i = LinearMap.id) : IsPermModule k G M := by
  let _ : DistribMulAction G M := groupDistribMulAction k G M
  let _ : DistribMulAction G N := groupDistribMulAction k G N
  refine MulAction.IsPPermutationModule.of_retract hN
    (MulAction.isEquivariantRetract_iff.mpr
      ⟨i.restrictScalars k, r.restrictScalars k,
        (MulAction.isEquivariantLinearMap_iff (G := G)).mpr
          fun g m ↦ map_smul i (MonoidAlgebra.single g (1 : k)) m,
        (MulAction.isEquivariantLinearMap_iff (G := G)).mpr
          fun g n ↦ map_smul r (MonoidAlgebra.single g (1 : k)) n,
        LinearMap.ext fun m ↦ LinearMap.congr_fun hcomp m⟩)

/-- Binary products of `p`-permutation `k[G]`-modules are `p`-permutation. -/
theorem IsPermModule.prod {M N : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N]
    (hM : IsPermModule k G M) (hN : IsPermModule k G N) : IsPermModule k G (M × N) := by
  let _ : DistribMulAction G M := groupDistribMulAction k G M
  let _ : DistribMulAction G N := groupDistribMulAction k G N
  have hP := MulAction.IsPPermutationModule.prod hM hN
  rcases hP with ⟨n, act, i, r, hi, hr, hcomp⟩
  exact ⟨n, act, i, r, hi, hr, hcomp⟩

/-- A subsingleton `k[G]`-module is `p`-permutation. -/
theorem isPermModule_of_subsingleton (M : Type*) [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [Subsingleton M] : IsPermModule k G M := by
  let _ : MulAction G (Fin 0) :=
    { smul := fun _ x ↦ x.elim0
      one_smul := fun x ↦ x.elim0
      mul_smul := fun _ _ x ↦ x.elim0 }
  refine ⟨0, inferInstance, 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ Subsingleton.elim _ _, ?_⟩
  ext x; exact Subsingleton.elim _ _

/-- `Fin n`-indexed products of `p`-permutation `k[G]`-modules are `p`-permutation. -/
private theorem isPermModule_fin_pi :
    ∀ {n : ℕ} {P : Fin n → Type*},
      [∀ i, AddCommGroup (P i)] → [∀ i, Module k (P i)] → [∀ i, Module k[G] (P i)] →
      [∀ i, IsScalarTower k k[G] (P i)] → (∀ i, IsPermModule k G (P i)) →
      IsPermModule k G (∀ i : Fin n, P i)
  | 0, P, _, _, _, _, _ => by
    have : Subsingleton (∀ i : Fin 0, P i) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
    exact isPermModule_of_subsingleton _
  | n + 1, P, _, _, _, _, hP => by
    let e : (∀ i : Fin (n + 1), P i) ≃ₗ[k[G]]
        (∀ i : Fin n, P i.castSucc) × P (Fin.last n) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨f, x⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have ih := isPermModule_fin_pi (P := fun i : Fin n ↦ P i.castSucc) fun i ↦ hP i.castSucc
    exact (ih.prod (hP (Fin.last n))).of_linearEquiv e.symm

/-- Finite products of `p`-permutation `k[G]`-modules are `p`-permutation. -/
theorem IsPermModule.pi {ι : Type*} [Finite ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, Module k[G] (P i)]
    [∀ i, IsScalarTower k k[G] (P i)] (hP : ∀ i, IsPermModule k G (P i)) :
    IsPermModule k G (∀ i, P i) := by
  classical
  cases nonempty_fintype ι
  let eFin := Fintype.equivFin ι
  have hfin := isPermModule_fin_pi (P := fun i ↦ P (eFin.symm i)) fun i ↦ hP (eFin.symm i)
  exact hfin.of_linearEquiv (LinearEquiv.piCongrLeft k[G] P eFin.symm)

/-- Every `p`-permutation `k[G]`-module is finite-dimensional over `k`. -/
theorem IsPermModule.finiteDimensional {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] (hM : IsPermModule k G M) :
    FiniteDimensional k M := by
  rcases hM with ⟨n, _, i, r, _, _, hcomp⟩
  have hinj : Function.Injective i := by
    intro x y hxy
    have hx := DFunLike.congr_fun hcomp x
    have hy := DFunLike.congr_fun hcomp y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hx hy
    rw [← hx, ← hy, hxy]
  exact Module.Finite.of_injective i hinj

/-- A module with compatible `DistribMulAction G M` that is `MulAction.IsPPermutationModule`
yields an `IsPermModule` on `(Representation.ofDistribMulAction k G M).asModule`. -/
theorem IsPermModule.of_distribMulAction {M : Type*} [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M]
    (hM : MulAction.IsPPermutationModule k G M) :
    IsPermModule k G (Representation.ofDistribMulAction k G M).asModule := by
  let ρ := Representation.ofDistribMulAction k G M
  rcases hM with ⟨n, act, i, r, hi, hr, hcomp⟩
  refine ⟨n, act, i ∘ₗ ρ.asModuleEquiv.toLinearMap, ρ.asModuleEquiv.symm.toLinearMap ∘ₗ r,
    ?_, ?_, LinearMap.ext fun m ↦ ?_⟩
  · intro g m
    change i (ρ.asModuleEquiv (MonoidAlgebra.single g (1 : k) • m)) = _
    rw [Representation.single_smul, one_smul]
    exact hi g (ρ.asModuleEquiv m)
  · intro g v
    change ρ.asModuleEquiv.symm (r _) =
      MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm (r v)
    rw [hr g v, Representation.single_smul, one_smul, LinearEquiv.apply_symm_apply]
    rfl
  · exact congrArg ρ.asModuleEquiv.symm (LinearMap.congr_fun hcomp (ρ.asModuleEquiv m))

/-- Every permutation module `k[X]` on a finite `G`-set `X` is `p`-permutation. -/
theorem isPermModule_ofMulAction_of_finite (X : Type*) [MulAction G X] [Finite X] :
    IsPermModule k G (Representation.ofMulAction k G X).asModule := by
  classical
  cases nonempty_fintype X
  have h1 : MulAction.IsPPermutationModule k G (X →₀ k) :=
    MulAction.isPPermutationModule_finsupp_of_finite (R := k) (G := G) X
  let _ := @MulAction.instDistribMulActionPermFinsupp k G _ _ X _
  let _ := @MulAction.instSMulCommClassPermFinsupp k G _ _ X _
  let ρd := @Representation.ofDistribMulAction k G (X →₀ k) _ _ _ _
    (@MulAction.instDistribMulActionPermFinsupp k G _ _ X _)
    (@MulAction.instSMulCommClassPermFinsupp k G _ _ X _)
  let e : (Representation.ofMulAction k G X).asModule ≃ₗ[k[G]] ρd.asModule :=
    { toFun := fun v ↦
        ρd.asModuleEquiv.symm
          ((MonoidAlgebra.coeffLinearEquiv k) ((Representation.ofMulAction k G X).asModuleEquiv v))
      invFun := fun v ↦
        (Representation.ofMulAction k G X).asModuleEquiv.symm
          ((MonoidAlgebra.coeffLinearEquiv k).symm (ρd.asModuleEquiv v))
      left_inv := fun v ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      map_add' := fun _ _ ↦ by
        simp only [map_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, Representation.single_smul,
            Representation.single_smul, one_smul, one_smul]
          apply ρd.asModuleEquiv.injective
          ext x
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          change (Representation.ofMulAction k G X g
            ((Representation.ofMulAction k G X).asModuleEquiv v)).coeff x =
            (ρd g ((MonoidAlgebra.coeffLinearEquiv k)
              ((Representation.ofMulAction k G X).asModuleEquiv v))) x
          rw [Representation.coeff_ofMulAction]
          change _ = Finsupp.lmapDomain k k (g • ·)
            ((MonoidAlgebra.coeffLinearEquiv k)
              ((Representation.ofMulAction k G X).asModuleEquiv v)) x
          rw [Finsupp.lmapDomain_apply]
          conv_rhs => rw [← smul_inv_smul g x]
          rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
          rfl
        | add r₁ r₂ h₁ h₂ =>
          rw [add_smul, map_add, map_add, map_add]
          exact (congrArg₂ (· + ·) h₁ h₂).trans (add_smul _ _ _).symm
        | smul c r h =>
          rw [smul_assoc, map_smul, map_smul, map_smul]
          exact (congrArg (c • ·) h).trans (smul_assoc _ _ _).symm }
  exact (IsPermModule.of_distribMulAction h1).of_linearEquiv e.symm

/-- The trivial module `k` is a `p`-permutation `k[G]`-module. -/
theorem isPermModule_trivial :
    IsPermModule k G (Representation.trivial k G k).asModule := by
  let _ : MulAction G PUnit.{1} :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let e : (Representation.trivial k G k).asModule ≃ₗ[k[G]]
      (Representation.ofMulAction k G PUnit.{1}).asModule :=
    { toFun := fun c ↦ (Representation.ofMulAction k G PUnit.{1}).asModuleEquiv.symm
        (MonoidAlgebra.single PUnit.unit ((Representation.trivial k G k).asModuleEquiv c))
      invFun := fun x ↦ (Representation.trivial k G k).asModuleEquiv.symm
        (((Representation.ofMulAction k G PUnit.{1}).asModuleEquiv x).coeff PUnit.unit)
      left_inv := fun c ↦ by
        apply (Representation.trivial k G k).asModuleEquiv.injective
        simp only [LinearEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_same]
      right_inv := fun x ↦ by
        apply (Representation.ofMulAction k G PUnit.{1}).asModuleEquiv.injective
        apply MonoidAlgebra.ext
        refine Finsupp.ext fun p ↦ ?_
        cases p
        simp only [LinearEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_same]
      map_add' := fun _ _ ↦ by
        simp only [map_add, MonoidAlgebra.single_add]
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          apply (Representation.ofMulAction k G PUnit.{1}).asModuleEquiv.injective
          apply MonoidAlgebra.ext
          refine Finsupp.ext fun p ↦ ?_
          cases p
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
            LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply,
            Representation.coeff_ofMulAction, Subsingleton.elim (g⁻¹ • PUnit.unit) PUnit.unit]
          rfl
        | add r₁ r₂ h₁ h₂ =>
          rw [add_smul, map_add, MonoidAlgebra.single_add, map_add]
          exact (congrArg₂ (· + ·) h₁ h₂).trans (add_smul _ _ _).symm
        | smul s r h =>
          rw [smul_assoc, map_smul, ← MonoidAlgebra.smul_single, map_smul]
          exact (congrArg (s • ·) h).trans (smul_assoc _ _ _).symm }
  exact (isPermModule_ofMulAction_of_finite (k := k) (G := G) PUnit.{1}).of_linearEquiv e.symm

/-- When `G` is finite, the regular module `k[G]` is a `p`-permutation `k[G]`-module. -/
theorem isPermModule_regular [Finite G] : IsPermModule k G k[G] :=
  (isPermModule_ofMulAction_of_finite (k := k) (G := G) G).of_linearEquiv
    (Representation.ofMulActionSelfAsModuleEquiv)

end PermProps

section ResolutionAndPpdim

/-- A `p`-permutation resolution of a `k[G]`-module `M`, with terms in universe `r`. -/
structure PermResolution.{u, v, w, r} (k : Type u) (G : Type v) [Field k] [Group G]
    (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] where
  /-- The `i`-th term `P_i` of the resolution. -/
  obj : ℕ → Type r
  /-- Additive group structure on each term. -/
  addCommGroup : ∀ i, AddCommGroup (obj i)
  /-- `k`-module structure on each term. -/
  moduleK : ∀ i, Module k (obj i)
  /-- `k[G]`-module structure on each term. -/
  moduleKG : ∀ i, Module k[G] (obj i)
  /-- Scalar tower compatibility on each term. -/
  scalarTower : ∀ i, IsScalarTower k k[G] (obj i)
  /-- Every term `P_i` is a `p`-permutation module. -/
  isPerm : ∀ i, @IsPermModule k G (obj i) _ _ (addCommGroup i) (moduleK i) (moduleKG i)
    (scalarTower i)
  /-- Differential `d_i : P_{i+1} → P_i`. -/
  d : ∀ i, @LinearMap k[G] k[G] _ _ (RingHom.id k[G]) (obj (i + 1)) (obj i)
    (addCommGroup (i + 1)).toAddCommMonoid (addCommGroup i).toAddCommMonoid
    (moduleKG (i + 1)) (moduleKG i)
  /-- Augmentation map `P_0 → M`. -/
  aug : @LinearMap k[G] k[G] _ _ (RingHom.id k[G]) (obj 0) M
    (addCommGroup 0).toAddCommMonoid inferInstance (moduleKG 0) inferInstance
  /-- Surjectivity of the augmentation `P_0 ↠ M`. -/
  surj_aug : Function.Surjective aug
  /-- Exactness at degree 0: `P_1 → P_0 → M`. -/
  exact_zero : Function.Exact (d 0) aug
  /-- Exactness at positive degrees: `P_{i+2} → P_{i+1} → P_i`. -/
  exact_succ : ∀ i, Function.Exact (d (i + 1)) (d i)

universe u v w w' r

/-- The length `sup { i ∈ ℕ | P_i ≠ 0 }` of a `p`-permutation resolution in `ℕ∞`. -/
noncomputable def PermResolution.length {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, r} k G M) : ℕ∞ :=
  ⨆ (i : ℕ) (_ : Nontrivial (R.obj i)), (i : ℕ∞)

/-- The `p`-permutation dimension `ppdim(M)` of a `k[G]`-module `M`. -/
noncomputable def ppdim (k : Type u) (G : Type v) [Field k] [Group G]
    (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] : ℕ∞ :=
  ⨅ R : PermResolution.{u, v, w, u} k G M, R.length

/-- Fixed-universe helper predicate for `HasPermDimLE`. -/
def HasPermDimLEu (k : Type u) (G : Type v) [Field k] [Group G] :
    ℕ → ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module k[G] M]
      [IsScalarTower k k[G] M], Prop
  | 0, M, _, _, _, _ => IsPermModule k G M
  | n + 1, M, _, _, _, _ =>
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module k P) (_ : Module k[G] P)
        (_ : IsScalarTower k k[G] P) (φ : P →ₗ[k[G]] M),
        IsPermModule k G P ∧ Function.Surjective φ ∧
          HasPermDimLEu k G n (LinearMap.ker φ)

/-- Inductive characterization of having `p`-permutation dimension at most `n : ℕ`. -/
def HasPermDimLE (k : Type u) (G : Type v) [Field k] [Group G] :
    ℕ → ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M]
      [IsScalarTower k k[G] M], Prop
  | 0, M, _, _, _, _ => IsPermModule k G M
  | n + 1, M, _, _, _, _ =>
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module k P) (_ : Module k[G] P)
        (_ : IsScalarTower k k[G] P) (φ : P →ₗ[k[G]] M),
        IsPermModule k G P ∧ Function.Surjective φ ∧
          HasPermDimLEu k G n (LinearMap.ker φ)

/-- Transported `k[G]`-module in universe `u` isomorphic to a given `p`-permutation module. -/
structure ShrunkPermObj (k : Type u) (G : Type v) [Field k] [Group G]
    (P : Type r) [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P] where
  /-- Carrier type in universe `u`. -/
  obj : Type u
  /-- Additive group structure on `obj`. -/
  addCommGroup : AddCommGroup obj
  /-- `k`-module structure on `obj`. -/
  moduleK : Module k obj
  /-- `k[G]`-module structure on `obj`. -/
  moduleKG : Module k[G] obj
  /-- Scalar tower compatibility on `obj`. -/
  scalarTower : IsScalarTower k k[G] obj
  /-- `k[G]`-linear equivalence from `P` to `obj`. -/
  equiv : P ≃ₗ[k[G]] obj

/-- Transport any `p`-permutation `k[G]`-module `P : Type r` to a `k[G]`-isomorphic module in
`Type u` (the universe of `k`). -/
noncomputable def shrinkPermObj {k : Type u} {G : Type v} [Field k] [Group G]
    (P : Type r) [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hP : IsPermModule k G P) : ShrunkPermObj k G P :=
  let _ : FiniteDimensional k P := hP.finiteDimensional
  let V := FDRep.ofShrink (Representation.ofModule' (k := k) (G := G) P)
  let e₁ : P ≃ₗ[k[G]] (Representation.ofModule' (k := k) (G := G) P).asModule :=
    (TauCeti.Representation.ofModule'AsModuleEquiv P).symm
  let e₂ : (Representation.ofModule' (k := k) (G := G) P).asModule ≃ₗ[k[G]]
      Representation.asModule V.ρ :=
    TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv _).symm
  { obj := Representation.asModule V.ρ
    addCommGroup := inferInstance
    moduleK := inferInstance
    moduleKG := inferInstance
    scalarTower := inferInstance
    equiv := e₁.trans e₂ }

/-- Packed `p`-permutation `k[G]`-module term in universe `u` without indexing over `P`. -/
private structure PermTerm (k : Type u) (G : Type v) [Field k] [Group G] where
  obj : Type u
  addCommGroup : AddCommGroup obj
  moduleK : Module k obj
  moduleKG : Module k[G] obj
  scalarTower : IsScalarTower k k[G] obj
  isPerm : @IsPermModule k G obj _ _ addCommGroup moduleK moduleKG scalarTower

private noncomputable def shrinkPermTerm {k : Type u} {G : Type v} [Field k] [Group G]
    (P : Type r) [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hP : IsPermModule k G P) : PermTerm k G :=
  let S := shrinkPermObj P hP
  let _ := S.addCommGroup; let _ := S.moduleK; let _ := S.moduleKG; let _ := S.scalarTower
  { obj := S.obj
    addCommGroup := S.addCommGroup
    moduleK := S.moduleK
    moduleKG := S.moduleKG
    scalarTower := S.scalarTower
    isPerm := hP.of_linearEquiv S.equiv }

/-- Every `PermResolution` in any universe `r` yields an equally short `PermResolution` in
universe `u`. -/
theorem PermResolution.exists_universe_u {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, r} k G M) :
    ∃ R' : PermResolution.{u, v, w, u} k G M, R'.length = R.length := by
  let T : ℕ → PermTerm k G := fun i ↦
    @shrinkPermTerm k G _ _ (R.obj i) (R.addCommGroup i) (R.moduleK i)
      (R.moduleKG i) (R.scalarTower i) (R.isPerm i)
  let eqv (i : ℕ) :
      let _ := R.addCommGroup i; let _ := R.moduleKG i
      let _ := (T i).addCommGroup; let _ := (T i).moduleKG
      R.obj i ≃ₗ[k[G]] (T i).obj := by
    let _ := R.addCommGroup i; let _ := R.moduleK i; let _ := R.moduleKG i
    let _ := R.scalarTower i
    exact (shrinkPermObj (R.obj i) (R.isPerm i)).equiv
  refine ⟨
    { obj := fun i ↦ (T i).obj
      addCommGroup := fun i ↦ (T i).addCommGroup
      moduleK := fun i ↦ (T i).moduleK
      moduleKG := fun i ↦ (T i).moduleKG
      scalarTower := fun i ↦ (T i).scalarTower
      isPerm := fun i ↦ (T i).isPerm
      d := fun i ↦ by
        let _ := R.addCommGroup i; let _ := R.moduleKG i
        let _ := R.addCommGroup (i + 1); let _ := R.moduleKG (i + 1)
        let _ := (T i).addCommGroup; let _ := (T i).moduleKG
        let _ := (T (i + 1)).addCommGroup; let _ := (T (i + 1)).moduleKG
        exact (eqv i).toLinearMap ∘ₗ (R.d i) ∘ₗ (eqv (i + 1)).symm.toLinearMap
      aug := by
        let _ := R.addCommGroup 0; let _ := R.moduleKG 0
        let _ := (T 0).addCommGroup; let _ := (T 0).moduleKG
        exact R.aug ∘ₗ (eqv 0).symm.toLinearMap
      surj_aug := by
        let _ := R.addCommGroup 0; let _ := R.moduleKG 0
        let _ := (T 0).addCommGroup; let _ := (T 0).moduleKG
        exact R.surj_aug.comp (eqv 0).symm.surjective
      exact_zero := by
        let _ := R.addCommGroup 0; let _ := R.moduleKG 0
        let _ := R.addCommGroup 1; let _ := R.moduleKG 1
        let _ := (T 0).addCommGroup; let _ := (T 0).moduleKG
        let _ := (T 1).addCommGroup; let _ := (T 1).moduleKG
        intro x
        have hx := R.exact_zero ((eqv 0).symm x)
        change R.aug ((eqv 0).symm x) = 0 ↔
          ∃ y, (eqv 0) (R.d 0 ((eqv 1).symm y)) = x
        constructor
        · intro h
          obtain ⟨y, hy⟩ := hx.1 h
          refine ⟨(eqv 1) y, ?_⟩
          rw [(eqv 1).symm_apply_apply y, hy, (eqv 0).apply_symm_apply]
        · rintro ⟨y, rfl⟩
          exact hx.2 ⟨(eqv 1).symm y, ((eqv 0).symm_apply_apply _).symm⟩
      exact_succ := fun i ↦ by
        let _ := R.addCommGroup i; let _ := R.moduleKG i
        let _ := R.addCommGroup (i + 1); let _ := R.moduleKG (i + 1)
        let _ := R.addCommGroup (i + 2); let _ := R.moduleKG (i + 2)
        let _ := (T i).addCommGroup; let _ := (T i).moduleKG
        let _ := (T (i + 1)).addCommGroup; let _ := (T (i + 1)).moduleKG
        let _ := (T (i + 2)).addCommGroup; let _ := (T (i + 2)).moduleKG
        intro x
        have hx := R.exact_succ i ((eqv (i + 1)).symm x)
        change (eqv i) (R.d i ((eqv (i + 1)).symm x)) = 0 ↔
          ∃ y, (eqv (i + 1)) (R.d (i + 1) ((eqv (i + 2)).symm y)) = x
        constructor
        · intro h
          have h' : R.d i ((eqv (i + 1)).symm x) = 0 := (eqv i).map_eq_zero_iff.mp h
          obtain ⟨y, hy⟩ := hx.1 h'
          refine ⟨(eqv (i + 2)) y, ?_⟩
          rw [(eqv (i + 2)).symm_apply_apply y, hy, (eqv (i + 1)).apply_symm_apply]
        · rintro ⟨y, rfl⟩
          have hy :
              R.d i ((eqv (i + 1)).symm ((eqv (i + 1))
                (R.d (i + 1) ((eqv (i + 2)).symm y)))) = 0 :=
            hx.2 ⟨(eqv (i + 2)).symm y, ((eqv (i + 1)).symm_apply_apply _).symm⟩
          calc (eqv i) (R.d i ((eqv (i + 1)).symm ((eqv (i + 1))
                (R.d (i + 1) ((eqv (i + 2)).symm y))))) = (eqv i) 0 := congrArg (eqv i) hy
            _ = 0 := map_zero (eqv i) }, ?_⟩
  simp only [PermResolution.length]
  refine iSup_congr fun i ↦ ?_
  let _ := R.addCommGroup i; let _ := R.moduleKG i
  let _ := (T i).addCommGroup; let _ := (T i).moduleKG
  have hnt : Nontrivial (T i).obj ↔ Nontrivial (R.obj i) := (eqv i).toEquiv.symm.nontrivial_congr
  exact le_antisymm
    (iSup_le fun h ↦ le_iSup (fun (_ : Nontrivial (R.obj i)) ↦ (i : ℕ∞)) (hnt.mp h))
    (iSup_le fun h ↦ le_iSup (fun (_ : Nontrivial (T i).obj) ↦ (i : ℕ∞)) (hnt.mpr h))

/-- `ppdim k G M` is bounded above by the length of any `PermResolution` in any universe `r`. -/
theorem ppdim_le_of_resolution {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, r} k G M) : ppdim k G M ≤ R.length := by
  obtain ⟨R', hR'⟩ := R.exists_universe_u
  exact hR' ▸ iInf_le _ R'

/-- `HasPermDimLEu k G n M` is invariant under `k[G]`-linear equivalence. -/
private theorem hasPermDimLEu_of_linearEquiv {k : Type u} {G : Type v} [Field k] [Group G] :
    ∀ {n : ℕ} {M N : Type u} [AddCommGroup M] [Module k M] [Module k[G] M]
      [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
      [IsScalarTower k k[G] N],
      HasPermDimLEu k G n M → (M ≃ₗ[k[G]] N) → HasPermDimLEu k G n N
  | 0, _, _, _, _, _, _, _, _, _, _, hM, e => IsPermModule.of_linearEquiv hM e
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨P, _, _, _, _, φ, hP, hsurj, hker⟩, e => by
    refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      e.toLinearMap ∘ₗ φ, hP, e.surjective.comp hsurj, ?_⟩
    have heker : LinearMap.ker φ ≃ₗ[k[G]] LinearMap.ker (e.toLinearMap ∘ₗ φ) :=
      LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot])
    exact hasPermDimLEu_of_linearEquiv hker heker

/-- `HasPermDimLE k G n M` is invariant under `k[G]`-linear equivalence. -/
theorem HasPermDimLE.of_linearEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {n : ℕ} {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N]
    (hM : HasPermDimLE k G n M) (e : M ≃ₗ[k[G]] N) : HasPermDimLE k G n N := by
  cases n with
  | zero => exact IsPermModule.of_linearEquiv hM e
  | succ n =>
    rcases hM with ⟨P, _, _, _, _, φ, hP, hsurj, hker⟩
    refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      e.toLinearMap ∘ₗ φ, hP, e.surjective.comp hsurj, ?_⟩
    have heker : LinearMap.ker φ ≃ₗ[k[G]] LinearMap.ker (e.toLinearMap ∘ₗ φ) :=
      LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot])
    exact hasPermDimLEu_of_linearEquiv hker heker

/-- Agreement of `HasPermDimLE` and `HasPermDimLEu` on universe `u`. -/
private theorem hasPermDimLE_u_iff {k : Type u} {G : Type v} [Field k] [Group G]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] :
    HasPermDimLE.{u, v, u} k G n M ↔ HasPermDimLEu k G n M := by
  cases n <;> exact Iff.rfl

/-- Build a length-0 `PermResolution` for a `p`-permutation module `M`. -/
private theorem exists_resolution_zero {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : IsPermModule k G M) :
    ∃ R : PermResolution.{u, v, w, u} k G M, R.length ≤ (0 : ℕ) := by
  let S := shrinkPermObj M hM
  let _ := S.addCommGroup; let _ := S.moduleK; let _ := S.moduleKG; let _ := S.scalarTower
  let _ : AddCommGroup (PUnit.{u + 1}) := inferInstance
  let _ : Module k (PUnit.{u + 1}) := inferInstance
  let _ : Module k[G] (PUnit.{u + 1}) :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl
      add_smul := fun _ _ _ ↦ rfl
      zero_smul := fun _ ↦ rfl }
  let _ : IsScalarTower k k[G] (PUnit.{u + 1}) := ⟨fun _ _ _ ↦ rfl⟩
  let R : PermResolution.{u, v, w, u} k G M :=
    { obj := fun i ↦ match i with | 0 => S.obj | _ + 1 => PUnit.{u + 1}
      addCommGroup := fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
      moduleK := fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
      moduleKG := fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
      scalarTower := fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
      isPerm := fun i ↦ match i with
        | 0 => hM.of_linearEquiv S.equiv
        | _ + 1 => isPermModule_of_subsingleton _
      d := fun i ↦ match i with | 0 => 0 | _ + 1 => 0
      aug := S.equiv.symm.toLinearMap
      surj_aug := S.equiv.symm.surjective
      exact_zero := fun x ↦ by
        change S.equiv.symm x = 0 ↔
          ∃ y : PUnit.{u + 1}, (0 : PUnit.{u + 1} →ₗ[k[G]] S.obj) y = x
        rw [S.equiv.symm.map_eq_zero_iff]
        exact ⟨fun hx ↦ ⟨PUnit.unit, by simp [hx]⟩, fun ⟨_, hy⟩ ↦ by simpa using hy.symm⟩
      exact_succ := fun i x ↦ by
        constructor
        · intro _
          exact ⟨0, Subsingleton.elim _ _⟩
        · intro _
          cases i <;> rfl }
  refine ⟨R, iSup_le fun i ↦ iSup_le fun hnt ↦ ?_⟩
  cases i with
  | zero => simp
  | succ j => exact absurd hnt (not_nontrivial _)

/-- Extend a resolution of `ker φ` to a resolution of `M` of length at most `n + 1`. -/
private theorem resolution_cons_of_ker {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {P : Type u} [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    {φ : P →ₗ[k[G]] M} (hP : IsPermModule k G P) (hsurj : Function.Surjective φ)
    {n : ℕ} (R₀ : PermResolution.{u, v, u, u} k G (LinearMap.ker φ)) (hR₀ : R₀.length ≤ n) :
    ∃ R : PermResolution.{u, v, w, u} k G M, R.length ≤ ((n + 1 : ℕ) : ℕ∞) := by
  let R : PermResolution.{u, v, w, u} k G M :=
    { obj := fun i ↦ match i with | 0 => P | j + 1 => R₀.obj j
      addCommGroup := fun i ↦ match i with | 0 => inferInstance | j + 1 => R₀.addCommGroup j
      moduleK := fun i ↦ match i with | 0 => inferInstance | j + 1 => R₀.moduleK j
      moduleKG := fun i ↦ match i with | 0 => inferInstance | j + 1 => R₀.moduleKG j
      scalarTower := fun i ↦ match i with | 0 => inferInstance | j + 1 => R₀.scalarTower j
      isPerm := fun i ↦ match i with | 0 => hP | j + 1 => R₀.isPerm j
      d := fun i ↦ match i with
        | 0 => by
          let _ := R₀.addCommGroup 0; let _ := R₀.moduleKG 0
          exact (LinearMap.ker φ).subtype ∘ₗ R₀.aug
        | j + 1 => R₀.d j
      aug := φ
      surj_aug := hsurj
      exact_zero := fun x ↦ by
        let _ := R₀.addCommGroup 0; let _ := R₀.moduleKG 0
        change φ x = 0 ↔ x ∈ Set.range ((LinearMap.ker φ).subtype ∘ₗ R₀.aug)
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := R₀.surj_aug ⟨x, hx⟩
          exact ⟨y, congrArg Subtype.val hy⟩
        · rintro ⟨y, rfl⟩
          exact (R₀.aug y).2
      exact_succ := fun i ↦ match i with
        | 0 => by
          let _ := R₀.addCommGroup 0; let _ := R₀.moduleKG 0
          let _ := R₀.addCommGroup 1; let _ := R₀.moduleKG 1
          intro x
          have hx := R₀.exact_zero x
          constructor
          · intro h
            exact (hx.1 (Subtype.ext h)).imp fun y hy ↦ hy
          · rintro ⟨y, rfl⟩
            exact congrArg Subtype.val (hx.2 ⟨y, rfl⟩)
        | j + 1 => R₀.exact_succ j }
  refine ⟨R, iSup_le fun i ↦ iSup_le fun hnt ↦ ?_⟩
  cases i with
  | zero => simp
  | succ j =>
    have hnt0 : Nontrivial (R₀.obj j) := hnt
    have hle : (j : ℕ∞) ≤ R₀.length :=
      le_iSup_of_le j (le_iSup (fun (_ : Nontrivial (R₀.obj j)) ↦ (j : ℕ∞)) hnt0)
    have h' : (j : ℕ∞) ≤ (n : ℕ∞) := le_trans hle hR₀
    norm_cast at h' ⊢
    omega

/-- Build a `PermResolution.{u, v, u, u} k G M` of length at most `n` from `HasPermDimLEu`. -/
private theorem exists_resolution_of_hasPermDimLEu {k : Type u} {G : Type v} [Field k] [Group G]
    {n : ℕ} :
    ∀ {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M],
      HasPermDimLEu k G n M → ∃ R : PermResolution.{u, v, u, u} k G M, R.length ≤ n := by
  induction n with
  | zero => exact fun hM ↦ exists_resolution_zero hM
  | succ n ih =>
    intro M _ _ _ _ ⟨P, _, _, _, _, φ, hP, hsurj, hker⟩
    obtain ⟨R₀, hR₀⟩ := ih hker
    exact resolution_cons_of_ker hP hsurj R₀ hR₀

/-- Build a `PermResolution.{u, v, w, u} k G M` of length at most `n` from `HasPermDimLE`. -/
private theorem exists_resolution_of_hasPermDimLE {k : Type u} {G : Type v} [Field k] [Group G]
    {n : ℕ} {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : HasPermDimLE k G n M) :
    ∃ R : PermResolution.{u, v, w, u} k G M, R.length ≤ n := by
  cases n with
  | zero => exact exists_resolution_zero hM
  | succ n =>
    rcases hM with ⟨P, _, _, _, _, φ, hP, hsurj, hker⟩
    obtain ⟨R₀, hR₀⟩ := exists_resolution_of_hasPermDimLEu hker
    exact resolution_cons_of_ker hP hsurj R₀ hR₀

/-- A length-0 resolution of `M` proves `IsPermModule k G M`. -/
private theorem isPerm_of_resolution_zero {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, u} k G M) (hR : R.length ≤ (0 : ℕ)) :
    IsPermModule k G M := by
  have hns : ¬ Nontrivial (R.obj 1) := by
    intro hnt
    have hle : ((1 : ℕ) : ℕ∞) ≤ R.length :=
      le_iSup_of_le 1 (le_iSup (fun (_ : Nontrivial (R.obj 1)) ↦ ((1 : ℕ) : ℕ∞)) hnt)
    have h1 : (1 : ℕ∞) ≤ (0 : ℕ∞) := le_trans hle hR
    norm_cast at h1
  have hsub : Subsingleton (R.obj 1) := not_nontrivial_iff_subsingleton.mp hns
  have hinj : Function.Injective R.aug := by
    let _ := R.addCommGroup 0; let _ := R.moduleKG 0
    let _ := R.addCommGroup 1; let _ := R.moduleKG 1
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := (R.exact_zero x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
    rfl
  let _ := R.addCommGroup 0; let _ := R.moduleK 0; let _ := R.moduleKG 0
  let _ := R.scalarTower 0
  exact (R.isPerm 0).of_linearEquiv (LinearEquiv.ofBijective R.aug ⟨hinj, R.surj_aug⟩)

/-- Truncate the tail of a length-`≤ n + 1` resolution to a resolution of `ker R.aug`. -/
private noncomputable def resolution_tail_ker {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, u} k G M) :
    let _ := R.addCommGroup 0; let _ := R.moduleK 0
    let _ := R.moduleKG 0; let _ := R.scalarTower 0
    PermResolution.{u, v, u, u} k G (LinearMap.ker R.aug) :=
  let _ := R.addCommGroup 0; let _ := R.moduleK 0; let _ := R.moduleKG 0; let _ := R.scalarTower 0
  let _ := R.addCommGroup 1; let _ := R.moduleKG 1
  let d₀ : R.obj 1 →ₗ[k[G]] LinearMap.ker R.aug :=
    (R.d 0).codRestrict (LinearMap.ker R.aug) fun x ↦ (R.exact_zero _).2 ⟨x, rfl⟩
  { obj := fun i ↦ R.obj (i + 1)
    addCommGroup := fun i ↦ R.addCommGroup (i + 1)
    moduleK := fun i ↦ R.moduleK (i + 1)
    moduleKG := fun i ↦ R.moduleKG (i + 1)
    scalarTower := fun i ↦ R.scalarTower (i + 1)
    isPerm := fun i ↦ R.isPerm (i + 1)
    d := fun i ↦ R.d (i + 1)
    aug := d₀
    surj_aug := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (R.exact_zero x).1 hx
      exact ⟨y, Subtype.ext hy⟩
    exact_zero := fun x ↦ by
      let _ := R.addCommGroup 2; let _ := R.moduleKG 2
      change (⟨R.d 0 x, (R.exact_zero _).2 ⟨x, rfl⟩⟩ : LinearMap.ker R.aug) = 0 ↔
        ∃ y, R.d 1 y = x
      simp only [Subtype.ext_iff, ZeroMemClass.coe_zero]
      exact R.exact_succ 0 x
    exact_succ := fun i ↦ R.exact_succ (i + 1) }

private theorem resolution_tail_ker_length_le {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {n : ℕ} (R : PermResolution.{u, v, w, u} k G M) (hR : R.length ≤ ((n + 1 : ℕ) : ℕ∞)) :
    let _ := R.addCommGroup 0; let _ := R.moduleK 0
    let _ := R.moduleKG 0; let _ := R.scalarTower 0
    (resolution_tail_ker R).length ≤ n := by
  let _ := R.addCommGroup 0; let _ := R.moduleK 0; let _ := R.moduleKG 0; let _ := R.scalarTower 0
  refine iSup_le (α := ℕ∞) fun i ↦ iSup_le fun hnt ↦ ?_
  have hnt' : Nontrivial (R.obj (i + 1)) := hnt
  have hle : ((i + 1 : ℕ) : ℕ∞) ≤ R.length :=
    le_iSup_of_le (i + 1)
      (le_iSup (fun (_ : Nontrivial (R.obj (i + 1))) ↦ ((i + 1 : ℕ) : ℕ∞)) hnt')
  have h' : ((i + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := le_trans hle hR
  norm_cast at h' ⊢
  omega

/-- Extract `HasPermDimLEu k G n M` from a resolution of length at most `n`. -/
private theorem hasPermDimLEu_of_resolution {k : Type u} {G : Type v} [Field k] [Group G] {n : ℕ} :
    ∀ {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
      (R : PermResolution.{u, v, u, u} k G M), R.length ≤ n → HasPermDimLEu k G n M := by
  induction n with
  | zero => exact fun R hR ↦ isPerm_of_resolution_zero R hR
  | succ n ih =>
    intro M _ _ _ _ R hR
    let _ := R.addCommGroup 0; let _ := R.moduleK 0; let _ := R.moduleKG 0
    let _ := R.scalarTower 0
    exact ⟨R.obj 0, inferInstance, inferInstance, inferInstance, inferInstance,
      R.aug, R.isPerm 0, R.surj_aug,
      ih (resolution_tail_ker R) (resolution_tail_ker_length_le R hR)⟩

/-- Extract `HasPermDimLE k G n M` from a resolution of length at most `n`. -/
private theorem hasPermDimLE_of_resolution {k : Type u} {G : Type v} [Field k] [Group G]
    {n : ℕ} {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (R : PermResolution.{u, v, w, u} k G M) (hR : R.length ≤ n) : HasPermDimLE k G n M := by
  cases n with
  | zero => exact isPerm_of_resolution_zero R hR
  | succ n =>
    let _ := R.addCommGroup 0; let _ := R.moduleK 0; let _ := R.moduleKG 0
    let _ := R.scalarTower 0
    exact ⟨R.obj 0, inferInstance, inferInstance, inferInstance, inferInstance,
      R.aug, R.isPerm 0, R.surj_aug,
      hasPermDimLEu_of_resolution (resolution_tail_ker R) (resolution_tail_ker_length_le R hR)⟩

/-- `ppdim k G M ≤ n` if and only if `HasPermDimLE k G n M`. -/
theorem ppdim_le_iff_hasPermDimLE {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (n : ℕ) : ppdim k G M ≤ n ↔ HasPermDimLE k G n M := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ∀ R : PermResolution.{u, v, w, u} k G M, ((n + 1 : ℕ) : ℕ∞) ≤ R.length :=
      fun R ↦ by
        by_contra hlt'
        push Not at hlt'
        have hne : R.length ≠ ⊤ := hlt'.ne_top
        have hcoe : (R.length.toNat : ℕ∞) = R.length := ENat.natCast_toNat hne
        have hlt_nat : R.length.toNat < n + 1 := by exact_mod_cast hcoe.symm ▸ hlt'
        have hle : R.length ≤ n := by
          rw [← hcoe]
          exact_mod_cast (show R.length.toNat ≤ n by omega)
        exact hnot (hasPermDimLE_of_resolution R hle)
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ppdim k G M := le_iInf hlt
    have hcontr : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := le_trans hge h
    norm_cast at hcontr
    omega
  · intro h
    obtain ⟨R, hR⟩ := exists_resolution_of_hasPermDimLE h
    exact le_trans (iInf_le _ R) hR

/-- `ppdim k G M = 0` if and only if `M` is a `p`-permutation module. -/
theorem ppdim_eq_zero_iff {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    ppdim k G M = 0 ↔ IsPermModule k G M := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, ppdim_le_iff_hasPermDimLE 0]
  rfl

/-- `ppdim` is invariant under `k[G]`-linear equivalence. -/
theorem ppdim_eq_of_linearEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] (e : M ≃ₗ[k[G]] N) : ppdim k G M = ppdim k G N := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun R ↦ ?_
    let _ := R.addCommGroup 0; let _ := R.moduleKG 0
    refine le_trans (ppdim_le_of_resolution
      { R with
        aug := e.symm.toLinearMap ∘ₗ R.aug
        surj_aug := e.symm.surjective.comp R.surj_aug
        exact_zero := fun x ↦ by
          change e.symm (R.aug x) = 0 ↔ x ∈ Set.range (R.d 0)
          rw [e.symm.map_eq_zero_iff]
          exact R.exact_zero x }) le_rfl
  · refine le_iInf fun R ↦ ?_
    let _ := R.addCommGroup 0; let _ := R.moduleKG 0
    refine le_trans (ppdim_le_of_resolution
      { R with
        aug := e.toLinearMap ∘ₗ R.aug
        surj_aug := e.surjective.comp R.surj_aug
        exact_zero := fun x ↦ by
          change e (R.aug x) = 0 ↔ x ∈ Set.range (R.d 0)
          rw [e.map_eq_zero_iff]
          exact R.exact_zero x }) le_rfl

/-- A short exact sequence `0 → K → P → M → 0` with `P` and `K` `p`-permutation gives
`ppdim k G M ≤ 1`. -/
theorem ppdim_le_one_of_shortExact {k : Type u} {G : Type v} [Field k] [Group G]
    {K P M : Type*} [AddCommGroup K] [Module k K] [Module k[G] K] [IsScalarTower k k[G] K]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {ι : K →ₗ[k[G]] P} {φ : P →ₗ[k[G]] M}
    (hι : Function.Injective ι) (hex : Function.Exact ι φ) (hφ : Function.Surjective φ)
    (hK : IsPermModule k G K) (hP : IsPermModule k G P) : ppdim k G M ≤ 1 := by
  rw [← Nat.cast_one, ppdim_le_iff_hasPermDimLE 1]
  let S := shrinkPermObj P hP
  let _ := S.addCommGroup; let _ := S.moduleK; let _ := S.moduleKG; let _ := S.scalarTower
  refine ⟨S.obj, inferInstance, inferInstance, inferInstance, inferInstance,
    φ ∘ₗ S.equiv.symm.toLinearMap, hP.of_linearEquiv S.equiv, hφ.comp S.equiv.symm.surjective, ?_⟩
  have eK : K ≃ₗ[k[G]] LinearMap.ker (φ ∘ₗ S.equiv.symm.toLinearMap) :=
    ((LinearEquiv.ofInjective ι hι).trans
      (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)).trans
      { toFun := fun x ↦ ⟨S.equiv x.1, by simp [LinearMap.mem_ker.mp x.2]⟩
        invFun := fun y ↦ ⟨S.equiv.symm y.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2)⟩
        left_inv := fun x ↦ Subtype.ext (S.equiv.symm_apply_apply _)
        right_inv := fun y ↦ Subtype.ext (S.equiv.apply_symm_apply _)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (S.equiv.map_add x₁.1 x₂.1)
        map_smul' := fun r x ↦ Subtype.ext (S.equiv.map_smul r x.1) }
  exact hK.of_linearEquiv eK

/-- If `M` is not `p`-permutation and admits a length-1 `p`-permutation resolution,
`ppdim M = 1`. -/
theorem ppdim_eq_one_of_shortExact {k : Type u} {G : Type v} [Field k] [Group G]
    {K P M : Type*} [AddCommGroup K] [Module k K] [Module k[G] K] [IsScalarTower k k[G] K]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {ι : K →ₗ[k[G]] P} {φ : P →ₗ[k[G]] M}
    (hι : Function.Injective ι) (hex : Function.Exact ι φ) (hφ : Function.Surjective φ)
    (hK : IsPermModule k G K) (hP : IsPermModule k G P) (hnot : ¬ IsPermModule k G M) :
    ppdim k G M = 1 := by
  refine le_antisymm (ppdim_le_one_of_shortExact hι hex hφ hK hP) ?_
  by_contra hlt
  have h1 : ppdim k G M < 1 := not_le.mp hlt
  have hcoe : ((ppdim k G M).toNat : ℕ∞) = ppdim k G M := ENat.natCast_toNat h1.ne_top
  have hlt_nat : (ppdim k G M).toNat < 1 := by exact_mod_cast hcoe.symm ▸ h1
  have hz : (ppdim k G M).toNat = 0 := by omega
  rw [hz, Nat.cast_zero] at hcoe
  exact hnot (ppdim_eq_zero_iff.mp hcoe.symm)

/-- Fixed-universe product bound for `HasPermDimLEu`. -/
private theorem hasPermDimLEu_prod {k : Type u} {G : Type v} [Field k] [Group G] :
    ∀ {m : ℕ} {A B : Type u} [AddCommGroup A] [Module k A] [Module k[G] A]
      [IsScalarTower k k[G] A] [AddCommGroup B] [Module k B] [Module k[G] B]
      [IsScalarTower k k[G] B],
      HasPermDimLEu k G m A → HasPermDimLEu k G m B → HasPermDimLEu k G m (A × B)
  | 0, _, _, _, _, _, _, _, _, _, _, hA, hB => hA.prod hB
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨PA, _, _, _, _, φA, hPA, hsA, hkA⟩,
      ⟨PB, _, _, _, _, φB, hPB, hsB, hkB⟩ => by
    let SP := shrinkPermObj (PA × PB) (hPA.prod hPB)
    let _ := SP.addCommGroup; let _ := SP.moduleK; let _ := SP.moduleKG; let _ := SP.scalarTower
    refine ⟨SP.obj, inferInstance, inferInstance, inferInstance, inferInstance,
      (φA.prodMap φB) ∘ₗ SP.equiv.symm.toLinearMap, (hPA.prod hPB).of_linearEquiv SP.equiv,
      (hsA.prodMap hsB).comp SP.equiv.symm.surjective, ?_⟩
    have ek : (LinearMap.ker φA × LinearMap.ker φB) ≃ₗ[k[G]]
        LinearMap.ker ((φA.prodMap φB) ∘ₗ SP.equiv.symm.toLinearMap) :=
      { toFun := fun p ↦ ⟨SP.equiv (p.1.1, p.2.1), by simp [LinearMap.mem_ker.mp p.1.2,
          LinearMap.mem_ker.mp p.2.2]⟩
        invFun := fun z ↦
          (⟨(SP.equiv.symm z.1).1, LinearMap.mem_ker.mpr <|
            congrArg Prod.fst (LinearMap.mem_ker.mp z.2)⟩,
           ⟨(SP.equiv.symm z.1).2, LinearMap.mem_ker.mpr <|
            congrArg Prod.snd (LinearMap.mem_ker.mp z.2)⟩)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun z ↦ Subtype.ext (by simp)
        map_add' := fun p q ↦ Subtype.ext (SP.equiv.map_add (p.1.1, p.2.1) (q.1.1, q.2.1))
        map_smul' := fun r p ↦ Subtype.ext (SP.equiv.map_smul r (p.1.1, p.2.1)) }
    exact hasPermDimLEu_of_linearEquiv (hasPermDimLEu_prod hkA hkB) ek

/-- The `p`-permutation dimension of a direct product is at most the maximum of the factors. -/
theorem ppdim_prod_le {k : Type u} {G : Type v} [Field k] [Group G]
    {M N : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] :
    ppdim k G (M × N) ≤ max (ppdim k G M) (ppdim k G N) := by
  rcases eq_or_ne (max (ppdim k G M) (ppdim k G N)) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max (ppdim k G M) (ppdim k G N) = m :=
    ⟨_, (ENat.natCast_toNat hfin).symm⟩
  rw [hm]
  have hM : HasPermDimLE k G m M :=
    (ppdim_le_iff_hasPermDimLE m).mp (le_trans (le_max_left _ _) hm.le)
  have hN : HasPermDimLE k G m N :=
    (ppdim_le_iff_hasPermDimLE m).mp (le_trans (le_max_right _ _) hm.le)
  rw [ppdim_le_iff_hasPermDimLE m]
  cases m with
  | zero => exact IsPermModule.prod hM hN
  | succ m =>
    rcases hM with ⟨PM, _, _, _, _, φM, hPM, hsurjM, hkerM⟩
    rcases hN with ⟨PN, _, _, _, _, φN, hPN, hsurjN, hkerN⟩
    have hP : IsPermModule k G (PM × PN) := hPM.prod hPN
    let S := shrinkPermObj (PM × PN) hP
    let _ := S.addCommGroup; let _ := S.moduleK; let _ := S.moduleKG; let _ := S.scalarTower
    refine ⟨S.obj, inferInstance, inferInstance, inferInstance, inferInstance,
      (φM.prodMap φN) ∘ₗ S.equiv.symm.toLinearMap, hP.of_linearEquiv S.equiv,
      (hsurjM.prodMap hsurjN).comp S.equiv.symm.surjective, ?_⟩
    have eker : (LinearMap.ker φM × LinearMap.ker φN) ≃ₗ[k[G]]
        LinearMap.ker ((φM.prodMap φN) ∘ₗ S.equiv.symm.toLinearMap) :=
      { toFun := fun p ↦ ⟨S.equiv (p.1.1, p.2.1), by simp [LinearMap.mem_ker.mp p.1.2,
          LinearMap.mem_ker.mp p.2.2]⟩
        invFun := fun z ↦
          (⟨(S.equiv.symm z.1).1, LinearMap.mem_ker.mpr <|
            congrArg Prod.fst (LinearMap.mem_ker.mp z.2)⟩,
           ⟨(S.equiv.symm z.1).2, LinearMap.mem_ker.mpr <|
            congrArg Prod.snd (LinearMap.mem_ker.mp z.2)⟩)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun z ↦ Subtype.ext (by simp)
        map_add' := fun p q ↦ Subtype.ext (S.equiv.map_add (p.1.1, p.2.1) (q.1.1, q.2.1))
        map_smul' := fun r p ↦ Subtype.ext (S.equiv.map_smul r (p.1.1, p.2.1)) }
    exact hasPermDimLEu_of_linearEquiv (hasPermDimLEu_prod hkerM hkerN) eker

/-- `ppdim` of a `Fin n`-indexed product is at most the supremum of the factors. -/
private theorem ppdim_fin_pi_le {k : Type u} {G : Type v} [Field k] [Group G] :
    ∀ {n : ℕ} {M : Fin n → Type*},
      [∀ i, AddCommGroup (M i)] → [∀ i, Module k (M i)] → [∀ i, Module k[G] (M i)] →
      [∀ i, IsScalarTower k k[G] (M i)] →
      ppdim k G (∀ i : Fin n, M i) ≤ ⨆ i : Fin n, ppdim k G (M i)
  | 0, M, _, _, _, _ => by
    have : Subsingleton (∀ i : Fin 0, M i) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
    rw [ppdim_eq_zero_iff.mpr (isPermModule_of_subsingleton _)]
    exact bot_le
  | n + 1, M, _, _, _, _ => by
    let e : (∀ i : Fin (n + 1), M i) ≃ₗ[k[G]]
        (∀ i : Fin n, M i.castSucc) × M (Fin.last n) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨f, x⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [ppdim_eq_of_linearEquiv e]
    refine le_trans ppdim_prod_le (max_le ?_ ?_)
    · refine le_trans (ppdim_fin_pi_le (M := fun i : Fin n ↦ M i.castSucc)) ?_
      exact iSup_le fun i ↦ le_iSup (fun j : Fin (n + 1) ↦ ppdim k G (M j)) i.castSucc
    · exact le_iSup (fun j : Fin (n + 1) ↦ ppdim k G (M j)) (Fin.last n)

/-- The `p`-permutation dimension of a finite direct product is at most the supremum of the factors
(Remark 3.2). -/
theorem ppdim_pi_le {k : Type u} {G : Type v} [Field k] [Group G] {ι : Type*} [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module k[G] (M i)]
    [∀ i, IsScalarTower k k[G] (M i)] :
    ppdim k G (∀ i, M i) ≤ ⨆ i, ppdim k G (M i) := by
  classical
  cases nonempty_fintype ι
  let eFin := Fintype.equivFin ι
  rw [ppdim_eq_of_linearEquiv (LinearEquiv.piCongrLeft k[G] M eFin.symm).symm]
  refine le_trans (ppdim_fin_pi_le (M := fun i ↦ M (eFin.symm i))) ?_
  exact iSup_le fun i ↦ le_iSup (fun j ↦ ppdim k G (M j)) (eFin.symm i)

/-- The global `p`-permutation dimension `ppdim_k(G)` over finite-dimensional `k[G]`-modules. -/
noncomputable def globalPpdim (k : Type u) (G : Type v) [Field k] [Group G] : ℕ∞ :=
  ⨆ M : FDRep k G, ppdim k G (Representation.asModule M.ρ)

/-- For any finite-dimensional `k[G]`-module `M` in any universe, `ppdim M ≤ globalPpdim k G`. -/
theorem ppdim_le_globalPpdim {k : Type u} {G : Type v} [Field k] [Group G]
    (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] : ppdim k G M ≤ globalPpdim k G := by
  let V := FDRep.ofShrink (Representation.ofModule' (k := k) (G := G) M)
  have he : Nonempty (M ≃ₗ[k[G]] Representation.asModule V.ρ) :=
    ⟨(TauCeti.Representation.ofModule'AsModuleEquiv M).symm.trans
      (TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv _).symm)⟩
  rw [ppdim_eq_of_linearEquiv he.some]
  exact le_iSup (fun X : FDRep k G ↦ ppdim k G (Representation.asModule X.ρ)) V

/-- `globalPpdim k G ≤ d` iff every finite-dimensional `k[G]`-module has `ppdim ≤ d`. -/
theorem globalPpdim_le_iff {k : Type u} {G : Type v} [Field k] [Group G] (d : ℕ∞) :
    globalPpdim k G ≤ d ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
        [FiniteDimensional k M], ppdim k G M ≤ d := by
  constructor
  · intro h M _ _ _ _ _
    exact le_trans (ppdim_le_globalPpdim M) h
  · intro h
    exact iSup_le fun V ↦ h (Representation.asModule V.ρ)

/-- When `|G|` is invertible in `k`, `k[G]` is semisimple and `globalPpdim k G = 0`. -/
theorem globalPpdim_eq_zero_of_neZero_card {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] : globalPpdim k G = 0 := by
  rw [← nonpos_iff_eq_zero, globalPpdim_le_iff]
  intro M _ _ _ _ _
  rw [nonpos_iff_eq_zero, ppdim_eq_zero_iff]
  have : Module.Finite k[G] M := Module.Finite.of_restrictScalars_finite k k[G] M
  obtain ⟨n, f, hsurj⟩ := Module.Finite.exists_fin' k[G] M
  obtain ⟨Q, hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.ker f)
  have hinj : Function.Injective (f.domRestrict Q) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨q, hq⟩ hfq
    have hqker : q ∈ LinearMap.ker f := hfq
    have hqbot : q ∈ LinearMap.ker f ⊓ Q := ⟨hqker, hq⟩
    rw [hQ.inf_eq_bot] at hqbot
    exact Subtype.ext hqbot
  have hsurjQ : Function.Surjective (f.domRestrict Q) := by
    intro m
    obtain ⟨x, rfl⟩ := hsurj m
    have hx : x ∈ LinearMap.ker f ⊔ Q := hQ.sup_eq_top ▸ trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    simp [LinearMap.mem_ker.mp ha]
  let e : Q ≃ₗ[k[G]] M := LinearEquiv.ofBijective (f.domRestrict Q) ⟨hinj, hsurjQ⟩
  let s : M →ₗ[k[G]] (Fin n → k[G]) := Q.subtype ∘ₗ e.symm.toLinearMap
  have hs : f.comp s = LinearMap.id := by
    ext m
    exact (e.apply_symm_apply m)
  have hreg : IsPermModule k G (Fin n → k[G]) :=
    IsPermModule.pi fun _ ↦ isPermModule_regular
  exact hreg.of_retract s f hs

end ResolutionAndPpdim

end PPermutationDefinitions

end Papers.arxiv_2507_11469
