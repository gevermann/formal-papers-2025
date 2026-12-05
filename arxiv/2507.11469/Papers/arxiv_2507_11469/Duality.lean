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

public import Papers.arxiv_2507_11469.EvenIndecomposables
public import Papers.arxiv_2507_11469.WIndecomposables
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Module.Dual.Indecomposable
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Duality for `k[G]`-Modules and Indecomposable `k[V₄]`-Modules

This module formalizes Section 2.C (`\label{sec:dual}`: Recollection 2.3 and Lemma 2.4) of
Henry Harman, *"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`). For any
field `k`, group `G`, and `k[G]`-module `M`, it defines the contragredient dual module
`DualMod k G M`, establishes Recollection 2.3(i)–(iv) (double duality `M ≃ₗ[k[G]] M**`,
functoriality `dualMap` preserving injectivity/surjectivity in reverse, self-duality of finite
permutation modules `k[X]`, and preservation of indecomposability for finite-dimensional modules),
and proves Lemma 2.4 (`lem:dual`): in characteristic `2` over a Klein 4-group `G`, `k`, `k[G]`,
`E_{f,n}`, and `E_{∞,n}` are self-dual, while `M_{2n+1}* ≃ W_{2n+1}` and
`W_{2n+1}* ≃ M_{2n+1}`.

## Main declarations

- `Papers.arxiv_2507_11469.DualMod`, `Papers.arxiv_2507_11469.dualModEquiv`,
  `Papers.arxiv_2507_11469.dualMod_finrank`, `Papers.arxiv_2507_11469.dualMod_prod`,
  `Papers.arxiv_2507_11469.dualMod_pi`.
- `Papers.arxiv_2507_11469.dualDualEquiv`, `Papers.arxiv_2507_11469.dualMap`,
  `Papers.arxiv_2507_11469.dualMapEquiv`,
  `Papers.arxiv_2507_11469.dualMap_injective_of_surjective`,
  `Papers.arxiv_2507_11469.dualMap_surjective_of_injective`,
  `Papers.arxiv_2507_11469.ofMulAction_dualEquiv`,
  `Papers.arxiv_2507_11469.isIndecomposableModule_dual_iff`.
- `Papers.arxiv_2507_11469.dualMod_trivialMod`, `Papers.arxiv_2507_11469.dualMod_regMod`,
  `Papers.arxiv_2507_11469.dualMod_mMod`, `Papers.arxiv_2507_11469.dualMod_wMod`,
  `Papers.arxiv_2507_11469.dualMod_ePolyMod`, `Papers.arxiv_2507_11469.dualMod_eInfMod`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.C: Recollection 2.3 (`rec:dual`) and
  Lemma 2.4 (`lem:dual`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section DualModule

section Basic

variable (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k M]
  [Module k[G] M] [IsScalarTower k k[G] M]

/-- The contragredient dual `k[G]`-module `M* = Hom_k(M, k)` with group action
`(g • f)(m) = f(g⁻¹ • m)`. -/
noncomputable abbrev DualMod := (Representation.ofModule' (k := k) (G := G) M).dual.asModule

/-- The underlying `k`-linear equivalence `DualMod k G M ≃ₗ[k] Module.Dual k M`. -/
noncomputable def dualModEquiv : DualMod k G M ≃ₗ[k] Module.Dual k M :=
  (Representation.ofModule' (k := k) (G := G) M).dual.asModuleEquiv

/-- The `k`-dimension of the contragredient dual `DualMod k G M` equals `Module.finrank k M`. -/
lemma dualMod_finrank : Module.finrank k (DualMod k G M) = Module.finrank k M :=
  (dualModEquiv k G M).finrank_eq.trans Subspace.dual_finrank_eq

end Basic

lemma dualMod_single_smul_apply {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (c : k) (g : G) (f : DualMod k G M) (m : M) :
    dualModEquiv k G M (MonoidAlgebra.single g c • f) m =
      c * dualModEquiv k G M f (MonoidAlgebra.single g⁻¹ (1 : k) • m) := by
  let ρ := Representation.ofModule' (k := k) (G := G) M
  change (ρ.dual.asAlgebraHom (MonoidAlgebra.single g c) (ρ.dual.asModuleEquiv f)) m = _
  rw [Representation.asAlgebraHom_single]
  simp only [LinearMap.smul_apply, smul_eq_mul, Representation.dual_apply,
    Module.Dual.transpose_apply]
  rfl

section KleinDual

variable {k G M : Type*} [Field k] [Group G] [IsKleinFour G]
  [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

@[simp]
lemma dualMod_aGen_smul (σ : G) (f : DualMod k G M) (m : M) :
    dualModEquiv k G M (aGen k σ • f) m = dualModEquiv k G M f (aGen k σ • m) := by
  rw [aGen_def, add_smul, one_smul, map_add, LinearMap.add_apply,
    dualMod_single_smul_apply, one_mul, IsKleinFour.inv_eq_self, add_smul, one_smul, map_add]

@[simp]
lemma dualMod_bGen_smul (τ : G) (f : DualMod k G M) (m : M) :
    dualModEquiv k G M (bGen k τ • f) m = dualModEquiv k G M f (bGen k τ • m) :=
  dualMod_aGen_smul τ f m

end KleinDual

/-- Duality commutes with finite binary products of `k[G]`-modules. -/
noncomputable def dualMod_prod (k G M N : Type*) [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] :
    DualMod k G (M × N) ≃ₗ[k[G]] DualMod k G M × DualMod k G N :=
  let lin : DualMod k G (M × N) ≃ₗ[k] DualMod k G M × DualMod k G N :=
    (dualModEquiv k G (M × N)).trans
      ((Module.dualProdDualEquivDual k M N).symm.trans
        ((dualModEquiv k G M).symm.prodCongr (dualModEquiv k G N).symm))
  let fwd : DualMod k G (M × N) →ₗ[k[G]] DualMod k G M × DualMod k G N :=
    linearMapKG_of_groupEquiv lin.toLinearMap fun g f ↦ by
      apply Prod.ext
      · refine (dualModEquiv k G M).injective (LinearMap.ext fun m ↦ ?_)
        change dualModEquiv k G (M × N) (MonoidAlgebra.single g (1 : k) • f) (m, 0) =
          dualModEquiv k G M (MonoidAlgebra.single g (1 : k) • (lin f).1) m
        rw [dualMod_single_smul_apply, dualMod_single_smul_apply, one_mul, one_mul]
        have hs : MonoidAlgebra.single g⁻¹ (1 : k) • (m, (0 : N)) =
            (MonoidAlgebra.single g⁻¹ (1 : k) • m, 0) := by simp
        rw [hs]; rfl
      · refine (dualModEquiv k G N).injective (LinearMap.ext fun n ↦ ?_)
        change dualModEquiv k G (M × N) (MonoidAlgebra.single g (1 : k) • f) (0, n) =
          dualModEquiv k G N (MonoidAlgebra.single g (1 : k) • (lin f).2) n
        rw [dualMod_single_smul_apply, dualMod_single_smul_apply, one_mul, one_mul]
        have hs : MonoidAlgebra.single g⁻¹ (1 : k) • ((0 : M), n) =
            (0, MonoidAlgebra.single g⁻¹ (1 : k) • n) := by simp
        rw [hs]; rfl
  { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv,
    map_add' := fwd.map_add, map_smul' := fwd.map_smul }

@[simp]
lemma dualMod_prod_fst_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (f : DualMod k G (M × N)) (m : M) :
    dualModEquiv k G M (dualMod_prod k G M N f).1 m = dualModEquiv k G (M × N) f (m, 0) := rfl

@[simp]
lemma dualMod_prod_snd_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (f : DualMod k G (M × N)) (n : N) :
    dualModEquiv k G N (dualMod_prod k G M N f).2 n = dualModEquiv k G (M × N) f (0, n) := rfl

@[simp]
lemma dualMod_prod_symm_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (f : DualMod k G M) (g : DualMod k G N) (p : M × N) :
    dualModEquiv k G (M × N) ((dualMod_prod k G M N).symm (f, g)) p =
      dualModEquiv k G M f p.1 + dualModEquiv k G N g p.2 := rfl

/-- Duality commutes with finite indexed products of `k[G]`-modules. -/
noncomputable def dualMod_pi (k G : Type*) {ι : Type*} [Finite ι] (M : ι → Type*)
    [Field k] [Group G] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)] :
    DualMod k G (∀ i, M i) ≃ₗ[k[G]] (∀ i, DualMod k G (M i)) :=
  let _ := Classical.decEq ι
  let _ : Fintype ι := Fintype.ofFinite ι
  let lin : DualMod k G (∀ i, M i) ≃ₗ[k] (∀ i, DualMod k G (M i)) :=
    { toFun := fun f i ↦
        (dualModEquiv k G (M i)).symm ((dualModEquiv k G _ f).comp (LinearMap.single k M i))
      invFun := fun g ↦
        (dualModEquiv k G _).symm
          (∑ i : ι, (dualModEquiv k G (M i) (g i)).comp (LinearMap.proj i))
      left_inv := fun f ↦ (dualModEquiv k G _).injective (LinearMap.ext fun x ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, LinearMap.single_apply]
        have hx : x = ∑ i : ι, Pi.single i (x i) := (Finset.univ_sum_single x).symm
        conv_rhs => rw [hx, map_sum])
      right_inv := fun g ↦ funext fun i ↦ (dualModEquiv k G (M i)).injective
        (LinearMap.ext fun m ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.single_apply,
            LinearMap.sum_apply, LinearMap.proj_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi)
      map_add' := fun _ _ ↦ funext fun i ↦ (dualModEquiv k G (M i)).injective
        (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ funext fun i ↦ (dualModEquiv k G (M i)).injective
        (LinearMap.ext fun _ ↦ by simp) }
  let fwd : DualMod k G (∀ i, M i) →ₗ[k[G]] (∀ i, DualMod k G (M i)) :=
    linearMapKG_of_groupEquiv lin.toLinearMap fun g f ↦ funext fun i ↦
      (dualModEquiv k G (M i)).injective (LinearMap.ext fun m ↦ by
        have hs : (MonoidAlgebra.single g⁻¹ (1 : k) • Pi.single i m : ∀ j, M j) =
            Pi.single i (MonoidAlgebra.single g⁻¹ (1 : k) • m) := by
          ext j; rw [Pi.smul_apply]
          by_cases hj : j = i
          · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]
        change dualModEquiv k G (M i) (lin (MonoidAlgebra.single g (1 : k) • f) i) m =
          dualModEquiv k G (M i) (MonoidAlgebra.single g (1 : k) • lin f i) m
        rw [dualMod_single_smul_apply, one_mul]
        simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.single_apply]
        rw [dualMod_single_smul_apply, one_mul, hs])
  { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv,
    map_add' := fwd.map_add, map_smul' := fwd.map_smul }

@[simp]
lemma dualMod_pi_apply {k G : Type*} {ι : Type*} [Finite ι] [DecidableEq ι] (M : ι → Type*)
    [Field k] [Group G] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)]
    (f : DualMod k G (∀ i, M i)) (i : ι) (m : M i) :
    dualModEquiv k G (M i) (dualMod_pi k G M f i) m =
      dualModEquiv k G (∀ j, M j) f (Pi.single i m) := by
  change dualModEquiv k G (∀ j, M j) f (@Pi.single ι M _ (Classical.decEq ι) i m) =
    dualModEquiv k G (∀ j, M j) f (Pi.single i m)
  exact congrArg (fun d ↦ dualModEquiv k G (∀ j, M j) f (@Pi.single ι M _ d i m))
    (Subsingleton.elim _ _)

@[simp]
lemma dualMod_pi_symm_apply {k G : Type*} {ι : Type*} [Fintype ι] (M : ι → Type*)
    [Field k] [Group G] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)]
    (g : ∀ i, DualMod k G (M i)) (x : ∀ i, M i) :
    dualModEquiv k G (∀ i, M i) ((dualMod_pi k G M).symm g) x =
      ∑ i, dualModEquiv k G (M i) (g i) (x i) := by
  classical
  have hx : x = ∑ i : ι, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  conv_lhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dualMod_pi_apply (k := k) (G := G) M, (dualMod_pi k G M).apply_symm_apply]

end DualModule

section RecollectionDual

/-- Double duality `M ≃ₗ[k[G]] M**` for finite-dimensional `k[G]`-modules. -/
noncomputable def dualDualEquiv (k G M : Type*) [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M] :
    M ≃ₗ[k[G]] DualMod k G (DualMod k G M) :=
  let lin : M ≃ₗ[k] DualMod k G (DualMod k G M) :=
    (Module.evalEquiv k M).trans
      ((dualModEquiv k G M).dualMap.trans (dualModEquiv k G (DualMod k G M)).symm)
  let fwd : M →ₗ[k[G]] DualMod k G (DualMod k G M) :=
    linearMapKG_of_groupEquiv lin.toLinearMap fun g m ↦ by
      refine (dualModEquiv k G (DualMod k G M)).injective (LinearMap.ext fun f ↦ ?_)
      rw [dualMod_single_smul_apply, one_mul]
      change dualModEquiv k G M f (MonoidAlgebra.single g (1 : k) • m) =
        dualModEquiv k G M (MonoidAlgebra.single g⁻¹ (1 : k) • f) m
      rw [dualMod_single_smul_apply, one_mul, inv_inv]
  { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv,
    map_add' := fwd.map_add, map_smul' := fwd.map_smul }

@[simp]
lemma dualDualEquiv_apply {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M]
    (m : M) (f : DualMod k G M) :
    dualModEquiv k G (DualMod k G M) (dualDualEquiv k G M m) f = dualModEquiv k G M f m := rfl

/-- The dual morphism `φ* : N* →ₗ[k[G]] M*` associated to `φ : M →ₗ[k[G]] N`. -/
noncomputable def dualMap {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (φ : M →ₗ[k[G]] N) : DualMod k G N →ₗ[k[G]] DualMod k G M :=
  let lin : DualMod k G N →ₗ[k] DualMod k G M :=
    (dualModEquiv k G M).symm.toLinearMap ∘ₗ (φ.restrictScalars k).dualMap ∘ₗ
      (dualModEquiv k G N).toLinearMap
  linearMapKG_of_groupEquiv lin fun g f ↦ by
    refine (dualModEquiv k G M).injective (LinearMap.ext fun m ↦ ?_)
    rw [dualMod_single_smul_apply, one_mul]
    change dualModEquiv k G N (MonoidAlgebra.single g (1 : k) • f) (φ m) =
      dualModEquiv k G N f (φ (MonoidAlgebra.single g⁻¹ (1 : k) • m))
    rw [dualMod_single_smul_apply, one_mul, φ.map_smul]

@[simp]
lemma dualMap_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (φ : M →ₗ[k[G]] N) (f : DualMod k G N) (m : M) :
    dualModEquiv k G M (dualMap φ f) m = dualModEquiv k G N f (φ m) := rfl

lemma dualMap_id (k G M : Type*) [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    dualMap (LinearMap.id : M →ₗ[k[G]] M) = LinearMap.id :=
  LinearMap.ext fun _ ↦ (dualModEquiv k G M).injective (LinearMap.ext fun _ ↦ rfl)

lemma dualMap_comp {k G M N P : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (ψ : N →ₗ[k[G]] P) (φ : M →ₗ[k[G]] N) :
    dualMap (ψ.comp φ) = (dualMap φ).comp (dualMap ψ) :=
  LinearMap.ext fun _ ↦ (dualModEquiv k G M).injective (LinearMap.ext fun _ ↦ rfl)

/-- Contravariant equivalence of duals induced by a `k[G]`-linear equivalence. -/
noncomputable def dualMapEquiv {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) : DualMod k G N ≃ₗ[k[G]] DualMod k G M where
  toFun := dualMap (e : M →ₗ[k[G]] N)
  invFun := dualMap (e.symm : N →ₗ[k[G]] M)
  left_inv f := (dualModEquiv k G N).injective (LinearMap.ext fun n ↦ by simp)
  right_inv f := (dualModEquiv k G M).injective (LinearMap.ext fun m ↦ by simp)
  map_add' := (dualMap _).map_add
  map_smul' := (dualMap _).map_smul

@[simp]
lemma dualMapEquiv_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) (f : DualMod k G N) (m : M) :
    dualModEquiv k G M (dualMapEquiv e f) m = dualModEquiv k G N f (e m) := rfl

@[simp]
lemma dualMapEquiv_symm_apply {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) (f : DualMod k G M) (n : N) :
    dualModEquiv k G N ((dualMapEquiv e).symm f) n = dualModEquiv k G M f (e.symm n) := rfl

/-- Surjections dualize to injections. -/
theorem dualMap_injective_of_surjective {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    {φ : M →ₗ[k[G]] N} (hφ : Function.Surjective φ) : Function.Injective (dualMap φ) :=
  fun _ _ h ↦ (dualModEquiv k G N).injective <|
    LinearMap.dualMap_injective_of_surjective (f := φ.restrictScalars k) hφ <|
      LinearMap.ext fun m ↦ congrArg (fun z ↦ dualModEquiv k G M z m) h

/-- Injections dualize to surjections. -/
theorem dualMap_surjective_of_injective {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    {φ : M →ₗ[k[G]] N} (hφ : Function.Injective φ) : Function.Surjective (dualMap φ) := by
  intro g
  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective (f := φ.restrictScalars k) hφ
    (dualModEquiv k G M g)
  refine ⟨(dualModEquiv k G N).symm f, (dualModEquiv k G M).injective (LinearMap.ext fun m ↦ ?_)⟩
  rw [dualMap_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hf m

/-- Finite permutation modules `k[X]` are self-dual. -/
noncomputable def ofMulAction_dualEquiv (k G X : Type*) [Field k] [Group G]
    [MulAction G X] [Finite X] :
    DualMod k G (Representation.ofMulAction k G X).asModule ≃ₗ[k[G]]
      (Representation.ofMulAction k G X).asModule := by
  classical
  let ρ := Representation.ofMulAction k G X
  let B : Module.Basis X k ρ.asModule := (MonoidAlgebra.basis X k).map ρ.asModuleEquiv.symm
  have hB : ∀ x : X, B x = ρ.asModuleEquiv.symm (MonoidAlgebra.single x (1 : k)) := fun _ ↦ rfl
  have hsmul : ∀ (g : G) (x : X), MonoidAlgebra.single g (1 : k) • B x = B (g • x) := by
    intro g x
    rw [hB x, hB (g • x), Representation.single_smul, one_smul,
      LinearEquiv.apply_symm_apply, Representation.ofMulAction_single]
    rfl
  let lin : ρ.asModule ≃ₗ[k] DualMod k G ρ.asModule :=
    B.toDualEquiv.trans (dualModEquiv k G ρ.asModule).symm
  let fwd : ρ.asModule →ₗ[k[G]] DualMod k G ρ.asModule :=
    linearMapKG_of_groupEquiv lin.toLinearMap fun g ↦ by
      let L₁ : ρ.asModule →ₗ[k] DualMod k G ρ.asModule :=
        { toFun := fun v ↦ lin (MonoidAlgebra.single g (1 : k) • v)
          map_add' := fun u v ↦ by rw [smul_add, map_add]
          map_smul' := fun c v ↦ by rw [smul_algebra_smul_comm, map_smul, RingHom.id_apply] }
      let L₂ : ρ.asModule →ₗ[k] DualMod k G ρ.asModule :=
        { toFun := fun v ↦ MonoidAlgebra.single g (1 : k) • lin v
          map_add' := fun u v ↦ by rw [map_add, smul_add]
          map_smul' := fun c v ↦ by rw [map_smul, smul_algebra_smul_comm, RingHom.id_apply] }
      have hL : L₁ = L₂ := B.ext fun x ↦ (dualModEquiv k G ρ.asModule).injective <|
        B.ext fun y ↦ by
          change dualModEquiv k G ρ.asModule (lin (MonoidAlgebra.single g (1 : k) • B x))
              (B y) =
            dualModEquiv k G ρ.asModule (MonoidAlgebra.single g (1 : k) • lin (B x)) (B y)
          rw [hsmul g x, dualMod_single_smul_apply, one_mul, hsmul g⁻¹ y]
          simp only [lin, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
            Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply, eq_inv_smul_iff]
      exact fun m ↦ congrArg (fun T : ρ.asModule →ₗ[k] DualMod k G ρ.asModule ↦ T m) hL
  have hfwd_inj : Function.Injective fwd := fun a b h ↦ lin.injective h
  exact
    { toFun := lin.symm, invFun := fwd, left_inv := lin.right_inv, right_inv := lin.left_inv,
      map_add' := lin.symm.map_add
      map_smul' := fun r f ↦ hfwd_inj <| by
        change fwd (lin.symm (r • f)) = fwd (r • lin.symm f)
        rw [fwd.map_smul]
        change lin (lin.symm (r • f)) = r • lin (lin.symm f)
        rw [lin.apply_symm_apply, lin.apply_symm_apply] }

private noncomputable def monoidAlgebraAntipode (k G : Type*) [Field k] [Group G] :
    k[G] ≃ₐ[k] k[G]ᵐᵒᵖ :=
  let hom : G →* k[G]ᵐᵒᵖ :=
    { toFun := fun g ↦ MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : k))
      map_one' := by simp [← MonoidAlgebra.one_def]
      map_mul' := fun g h ↦ by
        rw [mul_inv_rev, ← one_mul (1 : k), ← MonoidAlgebra.single_mul_single,
          MulOpposite.op_mul, mul_one] }
  let fwd : k[G] →ₐ[k] k[G]ᵐᵒᵖ := MonoidAlgebra.lift k k[G]ᵐᵒᵖ G hom
  let bwd : k[G]ᵐᵒᵖ →ₐ[k] k[G] :=
    { toFun := fun x ↦ (fwd x.unop).unop
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun c ↦ by
        rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes,
          MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
  have hleft : ∀ x : k[G], bwd (fwd x) = x := fun x ↦ by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [bwd, fwd, hom, MonoidAlgebra.of_apply]
    | add _ _ h₁ h₂ => simp [bwd, map_add, h₁, h₂]
    | smul c x hx =>
      calc bwd (fwd (c • x)) = c • bwd (fwd x) := by rw [map_smul, map_smul]
        _ = c • x := by rw [hx]
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun ⟨r⟩ ↦ by
      change fwd (bwd (MulOpposite.op r)) = MulOpposite.op r
      simpa [bwd, fwd, hom] using congrArg MulOpposite.op (hleft r))
    (AlgHom.ext hleft)

/-- Duality preserves indecomposability of finite-dimensional `k[G]`-modules. -/
theorem isIndecomposableModule_dual_iff (k G M : Type*) [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M] :
    TauCeti.IsIndecomposableModule k[G] (DualMod k G M) ↔
      TauCeti.IsIndecomposableModule k[G] M := by
  let S : k[G] ≃+* k[G]ᵐᵒᵖ := (monoidAlgebraAntipode k G).toRingEquiv
  let _ : Module k[G]ᵐᵒᵖ M := Module.compHom M S.symm.toRingHom
  let _ : IsScalarTower k k[G]ᵐᵒᵖ M :=
    IsScalarTower.of_algebraMap_smul fun c m ↦ by
      change (monoidAlgebraAntipode k G).symm (algebraMap k k[G]ᵐᵒᵖ c) • m = c • m
      rw [(monoidAlgebraAntipode k G).symm.commutes c, algebraMap_smul]
  have he : ∀ (r : k[G]) (q : DualMod k G M) (x : M),
      dualModEquiv k G M (r • q) x = dualModEquiv k G M q (MulOpposite.op r • x) := by
    intro r q x
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, dualMod_single_smul_apply, one_mul]
      have hs : S.symm (MulOpposite.op (MonoidAlgebra.single g (1 : k))) =
          MonoidAlgebra.single g⁻¹ (1 : k) := by
        simp [S, monoidAlgebraAntipode, MonoidAlgebra.lift_single]
      change dualModEquiv k G M q (MonoidAlgebra.single g⁻¹ (1 : k) • x) =
        dualModEquiv k G M q (S.symm (MulOpposite.op (MonoidAlgebra.single g (1 : k))) • x)
      rw [hs]
    | add _ _ h₁ h₂ =>
      simp only [add_smul, map_add, LinearMap.add_apply, MulOpposite.op_add, h₁, h₂]
    | smul c r hr =>
      rw [smul_assoc, map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
      have hsm : MulOpposite.op (c • r) • x = c • (MulOpposite.op r • x) := by
        rw [MulOpposite.op_smul, smul_assoc]
      rw [hsm, (dualModEquiv k G M q).map_smul c (MulOpposite.op r • x), smul_eq_mul]
  have h1 : TauCeti.IsIndecomposableModule k[G] (DualMod k G M) ↔
      TauCeti.IsIndecomposableModule k[G]ᵐᵒᵖ M :=
    LinearEquiv.isIndecomposableModule_iff_of_dual (dualModEquiv k G M) he
  let _ : RingHomInvPair S.toRingHom S.symm.toRingHom :=
    ⟨RingHom.ext S.symm_apply_apply, RingHom.ext S.apply_symm_apply⟩
  let _ : RingHomInvPair S.symm.toRingHom S.toRingHom :=
    ⟨RingHom.ext S.apply_symm_apply, RingHom.ext S.symm_apply_apply⟩
  let e1 : M ≃ₛₗ[S.toRingHom] M :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r m ↦ by change r • m = S.symm (S r) • m; rw [S.symm_apply_apply] }
  let e2 : M ≃ₛₗ[S.symm.toRingHom] M :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact h1.trans ⟨fun hm ↦ hm.of_linearEquiv e2, fun hm ↦ hm.of_linearEquiv e1⟩

end RecollectionDual

section DualIndecomposables

/-- The trivial `k[G]`-module is self-dual. -/
theorem dualMod_trivialMod (k G : Type*) [Field k] [Group G] :
    Nonempty (DualMod k G (TrivialMod k G) ≃ₗ[k[G]] TrivialMod k G) := by
  let eT := trivialModEquiv k G
  let lin : TrivialMod k G ≃ₗ[k] DualMod k G (TrivialMod k G) :=
    { toFun := fun x ↦ (dualModEquiv k G _).symm ((eT x) • eT.toLinearMap)
      invFun := fun f ↦ eT.symm (dualModEquiv k G _ f (eT.symm 1))
      left_inv := fun x ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
          smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
      right_inv := fun f ↦ (dualModEquiv k G _).injective (LinearMap.ext fun m ↦ by
        have hm : m = eT m • eT.symm 1 := eT.injective <| by
          rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
        rw [LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
          smul_eq_mul, LinearEquiv.apply_symm_apply]
        conv_rhs => rw [hm, map_smul, smul_eq_mul, mul_comm])
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by
        rw [eT.map_smul, smul_eq_mul, mul_smul, map_smul, RingHom.id_apply] }
  have htriv : ∀ (g : G) (m : TrivialMod k G),
      MonoidAlgebra.single g (1 : k) • m = m := fun g m ↦ eT.injective <| by
    change (Representation.trivial k G k).asModuleEquiv (MonoidAlgebra.single g (1 : k) • m) =
      (Representation.trivial k G k).asModuleEquiv m
    rw [← MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of, Representation.trivial_apply]
  let fwd : TrivialMod k G →ₗ[k[G]] DualMod k G (TrivialMod k G) :=
    linearMapKG_of_groupEquiv lin.toLinearMap fun g x ↦ (dualModEquiv k G _).injective
      (LinearMap.ext fun m ↦ by rw [dualMod_single_smul_apply, one_mul, htriv g x, htriv g⁻¹ m])
  exact ⟨(
    { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv,
      map_add' := fwd.map_add, map_smul' := fwd.map_smul } :
        TrivialMod k G ≃ₗ[k[G]] DualMod k G (TrivialMod k G)).symm⟩

/-- The regular module `k[G]` is self-dual when `G` is a Klein 4-group. -/
theorem dualMod_regMod (k G : Type*) [Field k] [Group G] [IsKleinFour G] :
    Nonempty (DualMod k G (RegMod k G) ≃ₗ[k[G]] RegMod k G) := by
  let _ : Finite G := IsKleinFour.instFinite
  exact ⟨(dualMapEquiv Representation.ofMulActionSelfAsModuleEquiv).trans
    ((ofMulAction_dualEquiv k G G).trans Representation.ofMulActionSelfAsModuleEquiv)⟩

section PolyTrace

private lemma adjoinRoot_trace_nondegenerate {k : Type*} [Field k] {f : k[X]} (hf : f.Monic)
    {n : ℕ} (hdeg : 0 < (f ^ n).natDegree) (x : AdjoinRoot (f ^ n)) (hx : x ≠ 0) :
    let B := AdjoinRoot.powerBasis' (hf.pow n)
    let tr := B.basis.coord ⟨(f ^ n).natDegree - 1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩
    ∃ y : AdjoinRoot (f ^ n), tr (x * y) ≠ 0 := by
  classical
  intro B tr
  let m := (f ^ n).natDegree
  have hdim : B.dim = m := AdjoinRoot.powerBasis'_dim (hf.pow n)
  let lastIdx : Fin B.dim := ⟨m - 1, by rw [hdim]; omega⟩
  let S : Finset (Fin B.dim) := Finset.univ.filter fun i ↦ B.basis.repr x i ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; rw [← B.basis.sum_repr x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i ∉ S := by rw [h]; exact Finset.notMem_empty i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, zero_smul]
  let d : Fin B.dim := S.max' hS
  have hd_ne : B.basis.repr x d ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hd_lt : d.val < m := hdim ▸ d.isLt
  refine ⟨AdjoinRoot.root (f ^ n) ^ (m - 1 - d.val), ?_⟩
  have hmul : x * AdjoinRoot.root (f ^ n) ^ (m - 1 - d.val) =
      ∑ i : Fin B.dim,
        B.basis.repr x i • (AdjoinRoot.root (f ^ n) ^ (i.val + (m - 1 - d.val))) := by
    conv_lhs => rw [← B.basis.sum_repr x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, PowerBasis.basis_eq_pow]
    dsimp [B]; rw [AdjoinRoot.powerBasis'_gen, pow_add]
  rw [hmul, map_sum]
  have hterm : ∀ i : Fin B.dim,
      tr (B.basis.repr x i • (AdjoinRoot.root (f ^ n) ^ (i.val + (m - 1 - d.val)))) =
        if i = d then B.basis.repr x d else 0 := by
    intro i; rw [map_smul, smul_eq_mul]
    by_cases hid : i = d
    · rw [hid, show d.val + (m - 1 - d.val) = m - 1 by omega]; simp only [↓reduceIte]
      have hbas : AdjoinRoot.root (f ^ n) ^ (m - 1) = B.basis lastIdx := by
        rw [PowerBasis.basis_eq_pow]; dsimp [B, lastIdx]; rw [AdjoinRoot.powerBasis'_gen]
      rw [hbas]
      change B.basis.repr x d * B.basis.repr (B.basis lastIdx) lastIdx = B.basis.repr x d
      rw [B.basis.repr_self, Finsupp.single_eq_same, mul_one]
    · simp only [hid, ↓reduceIte]
      by_cases hiS : i ∈ S
      · have hle : i.val ≤ d.val := Finset.le_max' S i hiS
        have hlt : i.val < d.val := lt_of_le_of_ne hle (Fin.val_ne_of_ne hid)
        let j : Fin B.dim := ⟨i.val + (m - 1 - d.val), by have := i.isLt; omega⟩
        have hbas : AdjoinRoot.root (f ^ n) ^ (i.val + (m - 1 - d.val)) = B.basis j := by
          rw [PowerBasis.basis_eq_pow]; dsimp [B, j]; rw [AdjoinRoot.powerBasis'_gen]
        have hjne : j ≠ lastIdx := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [j, lastIdx] at hv; omega
        rw [hbas]
        change B.basis.repr x i * B.basis.repr (B.basis j) lastIdx = 0
        rw [B.basis.repr_self, Finsupp.single_eq_of_ne hjne.symm, mul_zero]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
        rw [hiS, zero_mul]
  simp_rw [hterm]
  simpa using hd_ne

end PolyTrace

section KleinDualLemma

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- The contragredient dual of `M_{2n+1}` is isomorphic to `W_{2n+1}` for all `n`. -/
theorem dualMod_mMod (n : ℕ) :
    Nonempty (DualMod k G (MMod k hσ hτ hστ n) ≃ₗ[k[G]] WMod k hσ hτ hστ n) := by
  let ρM := mModRep k hσ hτ hστ n
  let ρW := wModRep k hσ hτ hστ n
  let pairFn : ((Fin (n + 1) → k) × (Fin n → k)) →
      ((Fin n → k) × (Fin (n + 1) → k)) → k :=
    fun q p ↦ ∑ i : Fin (n + 1), q.1 i.rev * p.2 i + ∑ j : Fin n, q.2 j.rev * p.1 j
  let pair : ((Fin (n + 1) → k) × (Fin n → k)) →ₗ[k]
      Module.Dual k ((Fin n → k) × (Fin (n + 1) → k)) :=
    LinearMap.mk₂ k pairFn
      (fun q₁ q₂ p ↦ by
        simp only [pairFn, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        abel)
      (fun c q p ↦ by
        simp only [pairFn, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun q p₁ p₂ ↦ by
        simp only [pairFn, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
        abel)
      (fun c q p ↦ by
        simp only [pairFn, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hpair : ∀ q p, pair q p = pairFn q p := fun _ _ ↦ rfl
  let invPair : Module.Dual k ((Fin n → k) × (Fin (n + 1) → k)) →
      ((Fin (n + 1) → k) × (Fin n → k)) :=
    fun f ↦ (fun i ↦ f (0, Pi.single i.rev 1), fun j ↦ f (Pi.single j.rev 1, 0))
  let pairEquiv : ((Fin (n + 1) → k) × (Fin n → k)) ≃ₗ[k]
      Module.Dual k ((Fin n → k) × (Fin (n + 1) → k)) :=
    { toFun := pair, invFun := invPair
      left_inv := fun ⟨u, v⟩ ↦ by
        ext i
        · simp only [invPair, hpair, pairFn, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single i.rev]
          · simp
          · intro r _ hr; rw [Pi.single_eq_of_ne hr, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        · simp only [invPair, hpair, pairFn, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single i.rev]
          · simp
          · intro r _ hr; rw [Pi.single_eq_of_ne hr, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ _) hi
      right_inv := fun f ↦ LinearMap.ext fun ⟨u', v'⟩ ↦ by
        have hdecomp : (u', v') =
            (∑ j : Fin n, u' j • (Pi.single j (1 : k), (0 : Fin (n + 1) → k))) +
              (∑ i : Fin (n + 1), v' i • ((0 : Fin n → k), Pi.single i (1 : k))) := by
          ext r
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply,
              mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one]
            simp
          · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply,
              mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one]
            simp
        conv_rhs => rw [hdecomp]
        simp only [hpair, pairFn, invPair, Fin.rev_rev, map_add, map_sum, map_smul, smul_eq_mul]
        conv_rhs => rw [add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      map_add' := pair.map_add, map_smul' := pair.map_smul }
  let lin : WMod k hσ hτ hστ n ≃ₗ[k] DualMod k G (MMod k hσ hτ hστ n) :=
    ρW.asModuleEquiv.trans
      (pairEquiv.trans (ρM.asModuleEquiv.dualMap.trans
        (dualModEquiv k G (MMod k hσ hτ hστ n)).symm))
  have hlin_apply : ∀ q p,
      dualModEquiv k G (MMod k hσ hτ hστ n) (lin (ρW.asModuleEquiv.symm q))
        (ρM.asModuleEquiv.symm p) = pairFn q p := fun q p ↦ by
    dsimp [lin]; simp only [LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply]; rfl
  let fwd : WMod k hσ hτ hστ n →ₗ[k[G]] DualMod k G (MMod k hσ hτ hστ n) :=
    linearMapKG_of_aGen_bGen k hσ hτ hστ lin.toLinearMap
      (fun w ↦ (dualModEquiv k G _).injective (LinearMap.ext fun m ↦ by
        let q := ρW.asModuleEquiv w; let p := ρM.asModuleEquiv m
        have hw : w = ρW.asModuleEquiv.symm q := (ρW.asModuleEquiv.symm_apply_apply w).symm
        have hm : m = ρM.asModuleEquiv.symm p := (ρM.asModuleEquiv.symm_apply_apply m).symm
        rw [hw, hm, dualMod_aGen_smul]
        have haW : aGen k σ • ρW.asModuleEquiv.symm q = ρW.asModuleEquiv.symm (wAOp k n q) :=
          mkKleinRep_aGen_smul k hσ hτ hστ _ _ _ _ _ q
        have haM : aGen k σ • ρM.asModuleEquiv.symm p = ρM.asModuleEquiv.symm (mAOp k n p) :=
          mkKleinRep_aGen_smul k hσ hτ hστ _ _ _ _ _ p
        change dualModEquiv k G _ (lin (aGen k σ • ρW.asModuleEquiv.symm q))
            (ρM.asModuleEquiv.symm p) =
          dualModEquiv k G _ (lin (ρW.asModuleEquiv.symm q))
            (aGen k σ • ρM.asModuleEquiv.symm p)
        rw [haW, haM, hlin_apply, hlin_apply]
        have hmA : mAOp k n p = (0, Fin.snoc p.1 0) := rfl
        rw [hmA]
        simp only [pairFn, wAOp_apply, Pi.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.rev_castSucc]))
      (fun w ↦ (dualModEquiv k G _).injective (LinearMap.ext fun m ↦ by
        let q := ρW.asModuleEquiv w; let p := ρM.asModuleEquiv m
        have hw : w = ρW.asModuleEquiv.symm q := (ρW.asModuleEquiv.symm_apply_apply w).symm
        have hm : m = ρM.asModuleEquiv.symm p := (ρM.asModuleEquiv.symm_apply_apply m).symm
        rw [hw, hm, dualMod_bGen_smul]
        have hbW : bGen k τ • ρW.asModuleEquiv.symm q = ρW.asModuleEquiv.symm (wBOp k n q) :=
          mkKleinRep_bGen_smul k hσ hτ hστ _ _ _ _ _ q
        have hbM : bGen k τ • ρM.asModuleEquiv.symm p = ρM.asModuleEquiv.symm (mBOp k n p) :=
          mkKleinRep_bGen_smul k hσ hτ hστ _ _ _ _ _ p
        change dualModEquiv k G _ (lin (bGen k τ • ρW.asModuleEquiv.symm q))
            (ρM.asModuleEquiv.symm p) =
          dualModEquiv k G _ (lin (ρW.asModuleEquiv.symm q))
            (bGen k τ • ρM.asModuleEquiv.symm p)
        rw [hbW, hbM, hlin_apply, hlin_apply]
        have hmB : mBOp k n p = (0, Fin.cons 0 p.1) := rfl
        rw [hmB]
        simp only [pairFn, wBOp_apply, Pi.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.rev_succ]))
  exact ⟨(
    { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv,
      map_add' := fwd.map_add, map_smul' := fwd.map_smul } :
        WMod k hσ hτ hστ n ≃ₗ[k[G]] DualMod k G (MMod k hσ hτ hστ n)).symm⟩

/-- The contragredient dual of `W_{2n+1}` is isomorphic to `M_{2n+1}` for all `n`. -/
theorem dualMod_wMod (n : ℕ) :
    Nonempty (DualMod k G (WMod k hσ hτ hστ n) ≃ₗ[k[G]] MMod k hσ hτ hστ n) := by
  let _ : FiniteDimensional k (MMod k hσ hτ hστ n) :=
    Module.Finite.equiv (mModRep k hσ hτ hστ n).asModuleEquiv.symm
  obtain ⟨e⟩ := dualMod_mMod k hσ hτ hστ n
  exact ⟨(dualMapEquiv e).trans (dualDualEquiv k G (MMod k hσ hτ hστ n)).symm⟩

/-- `E_{f,n}` is self-dual for monic `f` with `0 < deg(f ^ n)`. -/
theorem dualMod_ePolyMod {f : k[X]} (hf : f.Monic) {n : ℕ} (hdeg : 0 < (f ^ n).natDegree) :
    Nonempty (DualMod k G (EPolyMod k hσ hτ hστ f n) ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  let R := AdjoinRoot (f ^ n)
  let B := AdjoinRoot.powerBasis' (hf.pow n)
  let tr : R →ₗ[k] k :=
    B.basis.coord ⟨(f ^ n).natDegree - 1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩
  let ρE := ePolyModRep k hσ hτ hστ f n
  let pair : (R × R) →ₗ[k] Module.Dual k (R × R) :=
    LinearMap.mk₂ k (fun q p ↦ tr (q.2 * p.1 + q.1 * p.2))
      (fun q₁ q₂ p ↦ by
        have h : (q₁.2 + q₂.2) * p.1 + (q₁.1 + q₂.1) * p.2 =
            (q₁.2 * p.1 + q₁.1 * p.2) + (q₂.2 * p.1 + q₂.1 * p.2) := by ring
        simp only [Prod.fst_add, Prod.snd_add, h, map_add])
      (fun c q p ↦ by
        have h : (c • q.2) * p.1 + (c • q.1) * p.2 = c • (q.2 * p.1 + q.1 * p.2) := by
          rw [smul_mul_assoc, smul_mul_assoc, smul_add]
        simp only [Prod.smul_fst, Prod.smul_snd, h, map_smul])
      (fun q p₁ p₂ ↦ by
        have h : q.2 * (p₁.1 + p₂.1) + q.1 * (p₁.2 + p₂.2) =
            (q.2 * p₁.1 + q.1 * p₁.2) + (q.2 * p₂.1 + q.1 * p₂.2) := by ring
        simp only [Prod.fst_add, Prod.snd_add, h, map_add])
      (fun c q p ↦ by
        have h : q.2 * (c • p.1) + q.1 * (c • p.2) = c • (q.2 * p.1 + q.1 * p.2) := by
          rw [mul_smul_comm, mul_smul_comm, smul_add]
        simp only [Prod.smul_fst, Prod.smul_snd, h, map_smul])
  let lin : EPolyMod k hσ hτ hστ f n →ₗ[k] DualMod k G (EPolyMod k hσ hτ hστ f n) :=
    (dualModEquiv k G (EPolyMod k hσ hτ hστ f n)).symm.toLinearMap ∘ₗ
      ρE.asModuleEquiv.symm.dualMap.toLinearMap ∘ₗ pair ∘ₗ ρE.asModuleEquiv.toLinearMap
  have hlin_apply : ∀ q p : R × R,
      dualModEquiv k G (EPolyMod k hσ hτ hστ f n) (lin (ρE.asModuleEquiv.symm q))
        (ρE.asModuleEquiv.symm p) = tr (q.2 * p.1 + q.1 * p.2) := fun q p ↦ by
    dsimp [lin]; simp only [LinearEquiv.apply_symm_apply]; rfl
  let fwd : EPolyMod k hσ hτ hστ f n →ₗ[k[G]] DualMod k G (EPolyMod k hσ hτ hστ f n) :=
    linearMapKG_of_aGen_bGen k hσ hτ hστ lin
      (fun w ↦ (dualModEquiv k G _).injective (LinearMap.ext fun m ↦ by
        let q := ρE.asModuleEquiv w; let p := ρE.asModuleEquiv m
        have hw : w = ρE.asModuleEquiv.symm q := (ρE.asModuleEquiv.symm_apply_apply w).symm
        have hm : m = ρE.asModuleEquiv.symm p := (ρE.asModuleEquiv.symm_apply_apply m).symm
        rw [hw, hm, dualMod_aGen_smul]
        have ha1 : aGen k σ • ρE.asModuleEquiv.symm q = ρE.asModuleEquiv.symm (ePolyAOp k f n q) :=
          mkKleinRep_aGen_smul k hσ hτ hστ _ _ _ _ _ q
        have ha2 : aGen k σ • ρE.asModuleEquiv.symm p = ρE.asModuleEquiv.symm (ePolyAOp k f n p) :=
          mkKleinRep_aGen_smul k hσ hτ hστ _ _ _ _ _ p
        change dualModEquiv k G _ (lin (aGen k σ • ρE.asModuleEquiv.symm q))
            (ρE.asModuleEquiv.symm p) =
          dualModEquiv k G _ (lin (ρE.asModuleEquiv.symm q))
            (aGen k σ • ρE.asModuleEquiv.symm p)
        rw [ha1, ha2, hlin_apply, hlin_apply]
        simp only [ePolyAOp_apply, zero_mul, mul_zero, add_zero, zero_add]))
      (fun w ↦ (dualModEquiv k G _).injective (LinearMap.ext fun m ↦ by
        let q := ρE.asModuleEquiv w; let p := ρE.asModuleEquiv m
        have hw : w = ρE.asModuleEquiv.symm q := (ρE.asModuleEquiv.symm_apply_apply w).symm
        have hm : m = ρE.asModuleEquiv.symm p := (ρE.asModuleEquiv.symm_apply_apply m).symm
        rw [hw, hm, dualMod_bGen_smul]
        have hb1 : bGen k τ • ρE.asModuleEquiv.symm q = ρE.asModuleEquiv.symm (ePolyBOp k f n q) :=
          mkKleinRep_bGen_smul k hσ hτ hστ _ _ _ _ _ q
        have hb2 : bGen k τ • ρE.asModuleEquiv.symm p = ρE.asModuleEquiv.symm (ePolyBOp k f n p) :=
          mkKleinRep_bGen_smul k hσ hτ hστ _ _ _ _ _ p
        change dualModEquiv k G _ (lin (bGen k τ • ρE.asModuleEquiv.symm q))
            (ρE.asModuleEquiv.symm p) =
          dualModEquiv k G _ (lin (ρE.asModuleEquiv.symm q))
            (bGen k τ • ρE.asModuleEquiv.symm p)
        rw [hb1, hb2, hlin_apply, hlin_apply]
        simp only [ePolyBOp_apply, zero_mul, mul_zero, add_zero, zero_add]
        congr 1; ring))
  have hinj : Function.Injective fwd := (injective_iff_map_eq_zero fwd).mpr fun w hw0 ↦ by
    let q := ρE.asModuleEquiv w
    have hw : w = ρE.asModuleEquiv.symm q := (ρE.asModuleEquiv.symm_apply_apply w).symm
    have hq1 : q.1 = 0 := by_contra fun hne ↦ by
      obtain ⟨y, hy⟩ := adjoinRoot_trace_nondegenerate hf hdeg q.1 hne
      have hev : dualModEquiv k G _ (lin (ρE.asModuleEquiv.symm q))
          (ρE.asModuleEquiv.symm (0, y)) = 0 := by
        rw [← hw]; exact congrArg (fun z ↦ dualModEquiv k G _ z (ρE.asModuleEquiv.symm (0, y))) hw0
      rw [hlin_apply, mul_zero, zero_add] at hev; exact hy hev
    have hq2 : q.2 = 0 := by_contra fun hne ↦ by
      obtain ⟨y, hy⟩ := adjoinRoot_trace_nondegenerate hf hdeg q.2 hne
      have hev : dualModEquiv k G _ (lin (ρE.asModuleEquiv.symm q))
          (ρE.asModuleEquiv.symm (y, 0)) = 0 := by
        rw [← hw]; exact congrArg (fun z ↦ dualModEquiv k G _ z (ρE.asModuleEquiv.symm (y, 0))) hw0
      rw [hlin_apply, mul_zero, add_zero] at hev; exact hy hev
    exact ρE.asModuleEquiv.injective (by rw [map_zero]; exact Prod.ext hq1 hq2)
  let _ : FiniteDimensional k (EPolyMod k hσ hτ hστ f n) :=
    Module.Finite.of_basis (ePolyBasis k hσ hτ hστ hf n)
  let _ : FiniteDimensional k (DualMod k G (EPolyMod k hσ hτ hστ f n)) :=
    Module.Finite.equiv (dualModEquiv k G (EPolyMod k hσ hτ hστ f n)).symm
  have hsurj : Function.Surjective fwd :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fwd.restrictScalars k) hinj
      (dualMod_finrank k G (EPolyMod k hσ hτ hστ f n)).symm).surjective
  exact ⟨(LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩).symm⟩

/-- `E_{∞,n}` is self-dual for all `n`. -/
theorem dualMod_eInfMod (n : ℕ) :
    Nonempty (DualMod k G (EInfMod k hσ hτ hστ n) ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  cases n with
  | zero =>
    let _ : Subsingleton (EInfMod k hσ hτ hστ 0) :=
      (eInfModRep k hσ hτ hστ 0).asModuleEquiv.toEquiv.subsingleton
    let _ : Subsingleton (Module.Dual k (EInfMod k hσ hτ hστ 0)) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    let _ : Subsingleton (DualMod k G (EInfMod k hσ hτ hστ 0)) :=
      (dualModEquiv k G (EInfMod k hσ hτ hστ 0)).toEquiv.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | succ m =>
    have hdeg : 0 < (Polynomial.X ^ (m + 1) : k[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]; omega
    obtain ⟨eD⟩ := dualMod_ePolyMod k hτ hσ hστ.symm Polynomial.monic_X hdeg
    let eInf := eInfLinearEquivEPoly k hσ hτ hστ (m + 1)
    exact ⟨(dualMapEquiv eInf.symm).trans (eD.trans eInf.symm)⟩

end KleinDualLemma

end DualIndecomposables

end Papers.arxiv_2507_11469
