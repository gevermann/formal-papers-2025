module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16643.FlatModule
public import Papers.arxiv_2504_16643.ProjInj

/-!
# Direct Sums and Flatness of Free and Projective Multiple Rota–Baxter Modules

This module formalizes direct sums of left multiple Rota–Baxter modules, kernel decomposition and
monomorphism preservation for direct sums of homomorphisms, distributivity of the multiple
Rota–Baxter tensor product over arbitrary direct sums, flatness of direct sums, and the flatness of
all free and projective left multiple Rota–Baxter modules (with sufficient flat objects) under
standard Lean axioms over a commutative unital base ring $k$ and arbitrary unital $k$-algebras $R$.

## Main declarations

- `directSumLeftOp`, `directSumInlLeftMRBHom`, `directSumProjLeftMRBHom`, `directSumToLeftMRBHom`,
  `IsLeftMRBModule.directSum`, `isLeftMRBModule_directSum_iff`, `directSumMapLeftMRBHom`,
  `kerDirectSumMapLeftMRBEquiv`, `directSumMapLeftMRBHom_injective_iff`: direct sums, coproduct
  universal property, kernel isomorphism, and componentwise injectivity.
- `mrbTensorDirectSumRightAddEquiv`, `mrbTensorDirectSumRightAddEquiv_comp_map`,
  `isFlatLeftMRBModule_directSum_iff`, `IsFlatLeftMRBModule.directSum`: tensor distributivity over
  direct sums and flatness of direct sums.
- `IsFreeLeftMRBModule.leftMRBEquivOfUniv`, `MRBOperatorRing.isFlatLeftMRBModule_barOp`,
  `mrbTensorFreeSingletonRightAddEquiv`, `freeLeftMRBModuleEquivDirectSumSingleton`,
  `mrbTensorFreeLeftMRBModuleRightAddEquiv`, `isFlatLeftMRBModule_freeLeftMRBModule`,
  `IsFreeLeftMRBModule.isFlatLeftMRBModule`: flatness of all free left $(R, P_\Omega)$-modules.
- `IsLeftMRBDirectSummand`, `splitDirectSumRangeKerEquiv`, `splitDirectSumEquiv`,
  `IsLeftMRBDirectSummand.isFlatLeftMRBModule`,
  `IsProjectiveLeftMRBModule.exists_section_freeLeftMRBCounit`,
  `IsProjectiveLeftMRBModule.isLeftMRBDirectSummand_freeLeftMRBModule`,
  `IsProjectiveLeftMRBModule.exists_directSum_freeLeftMRBModule_equiv`,
  `IsProjectiveLeftMRBModule.isFlatLeftMRBModule`, `IsLeftMRBModule.exists_flat_surjective`,
  `LeftMRBModCat.exists_flat_epi`: direct-summand splitting and flatness of projective modules.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 4.2, lines 1565–1709):
  - Direct sums & Lemma 4.8 (`\label{K}`, lines 1565–1585): `directSumLeftOp`,
    `directSumInlLeftMRBHom`, `directSumProjLeftMRBHom`, `exists_finset_sum_directSumInl_proj`,
    `isLeftMRBModule_directSum_iff`, `kerDirectSumMapLeftMRBEquiv`,
    `directSumMapLeftMRBHom_injective_iff`, `directSum_map_injective_iff`.
  - Lemma 4.9 & Proposition 4.10 (`\label{L}`, `\label{M}`, lines 1587–1642):
    `mrbTensorDirectSumRightAddEquiv`, `isFlatLeftMRBModule_directSum_iff`.
  - Theorem 4.11 (`\label{N}`, lines 1644–1689): `MRBOperatorRing.isFlatLeftMRBModule_barOp`,
    `mrbTensorFreeSingletonRightAddEquiv`, `freeLeftMRBModuleEquivDirectSumSingleton`,
    `mrbTensorFreeLeftMRBModuleRightAddEquiv`, `isFlatLeftMRBModule_freeLeftMRBModule`,
    `IsFreeLeftMRBModule.isFlatLeftMRBModule`, `IsFreeLeftMRBModule.isFlatLeftMRBModule_univ`.
  - Lemma 4.12 & Theorem 4.13 (`\label{O}`, `\label{P}`, lines 1691–1709):
    `IsLeftMRBDirectSummand`, `splitDirectSumRangeKerEquiv`, `splitDirectSumEquiv`,
    `IsProjectiveLeftMRBModule.isLeftMRBDirectSummand_freeLeftMRBModule`,
    `IsProjectiveLeftMRBModule.isFlatLeftMRBModule`, `IsLeftMRBModule.exists_flat_surjective`.
-/

public section

namespace Papers.arxiv_2504_16643

open CategoryTheory
open scoped DirectSum

/-! ### Direct sums of left multiple Rota–Baxter modules and kernel decomposition -/

section DirectSumBasic
universe u₁ u₂ u₃ u₄ u₅
variable {k : Type u₁} {Ω : Type u₂} {I : Type u₄} {M : I → Type u₅}
  [CommRing k] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- Componentwise $k$-linear operator family $\bigoplus_{i \in I} \mathfrak{m}_{\Omega,i}$. -/
def directSumLeftOp (mOp : ∀ i : I, Ω → M i →ₗ[k] M i) (ω : Ω) : (⨁ i, M i) →ₗ[k] (⨁ i, M i) :=
  DirectSum.lmap fun i ↦ mOp i ω

lemma directSumLeftOp_def (mOp : ∀ i : I, Ω → M i →ₗ[k] M i) (ω : Ω) :
    directSumLeftOp mOp ω = DirectSum.lmap fun i ↦ mOp i ω := by rfl
@[simp, grind =] lemma directSumLeftOp_apply (mOp : ∀ i : I, Ω → M i →ₗ[k] M i) (ω : Ω)
    (x : ⨁ i, M i) (i : I) : directSumLeftOp mOp ω x i = mOp i ω (x i) := by rfl

variable (R : Type u₃) [Ring R] [∀ i, Module R (M i)] (mOp : ∀ i : I, Ω → M i →ₗ[k] M i)

/-- Canonical $i$-th summand inclusion $\phi_i : M_i \to \bigoplus_{j \in I} M_j$. -/
noncomputable def directSumInlLeftMRBHom (i : I) : LeftMRBHom R (mOp i) (directSumLeftOp mOp) :=
  let _ : DecidableEq I := Classical.decEq I
  { toLinearMap := DirectSum.lof R I M i
    map_op' := fun ω m ↦ by
      change DirectSum.lof R I M i (mOp i ω m) =
        DirectSum.lmap (fun j ↦ mOp j ω) (DirectSum.lof R I M i m)
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lmap_of] }

@[simp, grind =] lemma directSumInlLeftMRBHom_apply_same (i : I) (x : M i) :
    directSumInlLeftMRBHom R mOp i x i = x := by
  let _ : DecidableEq I := Classical.decEq I; exact DirectSum.lof_apply R i x
lemma directSumInlLeftMRBHom_apply_of_ne {i j : I} (hji : j ≠ i) (x : M i) :
    directSumInlLeftMRBHom R mOp i x j = 0 := by
  let _ : DecidableEq I := Classical.decEq I
  change DirectSum.of M i x j = 0; exact DirectSum.of_eq_of_ne i j x hji

/-- Each canonical summand inclusion $\phi_i : M_i \to \bigoplus_{j \in I} M_j$ is injective. -/
theorem directSumInlLeftMRBHom_injective (i : I) :
    Function.Injective (directSumInlLeftMRBHom R mOp i) := fun _ _ h ↦ by
  simpa only [directSumInlLeftMRBHom_apply_same] using congr_arg (fun z : ⨁ j, M j ↦ z i) h

/-- Canonical $i$-th coordinate projection $\psi_i : \bigoplus_{j \in I} M_j \to M_i$. -/
def directSumProjLeftMRBHom (i : I) : LeftMRBHom R (directSumLeftOp mOp) (mOp i) where
  toLinearMap := DirectSum.component R I M i
  map_op' _ _ := rfl

lemma directSumProjLeftMRBHom_def (i : I) :
    (directSumProjLeftMRBHom R mOp i).toLinearMap = DirectSum.component R I M i := by rfl
@[simp, grind =] lemma directSumProjLeftMRBHom_apply (i : I) (x : ⨁ j, M j) :
    directSumProjLeftMRBHom R mOp i x = x i := by rfl

/-- Canonical coordinate projection $\psi_i : \bigoplus_{j \in I} M_j \to M_i$ is surjective. -/
theorem directSumProjLeftMRBHom_surjective (i : I) :
    Function.Surjective (directSumProjLeftMRBHom R mOp i) :=
  fun m ↦ ⟨directSumInlLeftMRBHom R mOp i m, directSumInlLeftMRBHom_apply_same R mOp i m⟩

@[simp, grind =] theorem directSumProjLeftMRBHom_comp_inl (i : I) :
    (directSumProjLeftMRBHom R mOp i).comp (directSumInlLeftMRBHom R mOp i) =
      LeftMRBHom.id R (mOp i) :=
  LeftMRBHom.ext fun m ↦ directSumInlLeftMRBHom_apply_same R mOp i m

/-- Composing the $i$-th projection with the $j$-th inclusion for $i \neq j$ yields zero. -/
theorem directSumProjLeftMRBHom_comp_inl_of_ne {i j : I} (hij : i ≠ j) :
    (directSumProjLeftMRBHom R mOp i).comp (directSumInlLeftMRBHom R mOp j) = 0 :=
  LeftMRBHom.ext fun m ↦ directSumInlLeftMRBHom_apply_of_ne R mOp hij m

/-- Finite-support decomposition $\sum_{i \in s} \phi_i(\psi_i(x)) = x$ in $\bigoplus_i M_i$. -/
theorem exists_finset_sum_directSumInl_proj (x : ⨁ i, M i) :
    ∃ s : Finset I, (∀ i ∉ s, x i = 0) ∧
      ∑ i ∈ s, directSumInlLeftMRBHom R mOp i (directSumProjLeftMRBHom R mOp i x) = x := by
  classical
  refine ⟨x.support, fun i hi ↦ ?_, ?_⟩
  · by_contra hne; exact hi (DFinsupp.mem_support_iff.mpr hne)
  · ext j; rw [DirectSum.sum_apply]
    by_cases hj : j ∈ x.support
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ directSumInlLeftMRBHom_apply_of_ne R mOp hij.symm _)
        (fun hnj ↦ absurd hj hnj), directSumInlLeftMRBHom_apply_same]; rfl
    · rw [Finset.sum_eq_zero fun i hi ↦
        directSumInlLeftMRBHom_apply_of_ne R mOp (by rintro rfl; exact hj hi) _]
      symm; by_contra hne; exact hj (DFinsupp.mem_support_iff.mpr hne)

/-- Over a `Fintype` index $I$, the endomorphisms $\phi_i \circ \psi_i$ sum to the identity. -/
theorem sum_univ_directSumInl_proj [Fintype I] (x : ⨁ i, M i) :
    ∑ i : I, directSumInlLeftMRBHom R mOp i (directSumProjLeftMRBHom R mOp i x) = x := by
  ext j
  rw [DirectSum.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ directSumInlLeftMRBHom_apply_of_ne R mOp hij.symm _)
    (fun hnj ↦ absurd (Finset.mem_univ j) hnj), directSumInlLeftMRBHom_apply_same]; rfl
end DirectSumBasic

section CoproductAndModuleStructure
universe u₁ u₂ u₃ u₄ u₅ u₆
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {I : Type u₄} {M : I → Type u₅} {N : Type u₆}
  [CommRing k] [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module R (M i)]
  [AddCommGroup N] [Module k N] [Module R N]
  {mOp : ∀ i : I, Ω → M i →ₗ[k] M i} {nOp : Ω → N →ₗ[k] N}

/-- Coproduct universal lift $\bigoplus_{i \in I} M_i \to N$ of a family $\varphi_i : M_i \to N$. -/
noncomputable def directSumToLeftMRBHom (φ : ∀ i : I, LeftMRBHom R (mOp i) nOp) :
    LeftMRBHom R (directSumLeftOp mOp) nOp :=
  let _ : DecidableEq I := Classical.decEq I
  { toLinearMap := DirectSum.toModule R I N fun i ↦ (φ i).toLinearMap
    map_op' := fun ω x ↦ by
      let L : (⨁ i, M i) →ₗ[R] N := DirectSum.toModule R I N fun i ↦ (φ i).toLinearMap
      have hinl : ∀ (i : I) (m : M i), L (directSumInlLeftMRBHom R mOp i m) = φ i m :=
        fun i m ↦ DirectSum.toModule_lof R i m
      change L (directSumLeftOp mOp ω x) = nOp ω (L x)
      obtain ⟨s, _, hx⟩ := exists_finset_sum_directSumInl_proj R mOp x
      rw [← hx, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (directSumInlLeftMRBHom R mOp i).map_op, hinl, hinl, (φ i).map_op] }

@[simp, grind =] lemma directSumToLeftMRBHom_inl (φ : ∀ i : I, LeftMRBHom R (mOp i) nOp)
    (i : I) (m : M i) : directSumToLeftMRBHom φ (directSumInlLeftMRBHom R mOp i m) = φ i m := by
  let _ : DecidableEq I := Classical.decEq I; exact DirectSum.toModule_lof R i m
@[simp, grind =] theorem directSumToLeftMRBHom_comp_inl (φ : ∀ i : I, LeftMRBHom R (mOp i) nOp)
    (i : I) : (directSumToLeftMRBHom φ).comp (directSumInlLeftMRBHom R mOp i) = φ i :=
  LeftMRBHom.ext (directSumToLeftMRBHom_inl φ i)

/-- Two bundled homomorphisms out of $\bigoplus_i M_i$ agree if they agree on every $\phi_i$. -/
theorem directSum_leftMRBHom_ext {ψ₁ ψ₂ : LeftMRBHom R (directSumLeftOp mOp) nOp}
    (h : ∀ i : I, ψ₁.comp (directSumInlLeftMRBHom R mOp i) =
      ψ₂.comp (directSumInlLeftMRBHom R mOp i)) : ψ₁ = ψ₂ := by
  ext x; obtain ⟨s, _, hx⟩ := exists_finset_sum_directSumInl_proj R mOp x
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (h i) (directSumProjLeftMRBHom R mOp i x)

/-- Coproduct universal property of $\bigoplus_{i \in I} (M_i, \mathfrak{m}_{\Omega,i})$. -/
theorem existsUnique_directSum_leftMRBHom (φ : ∀ i : I, LeftMRBHom R (mOp i) nOp) :
    ∃! ψ : LeftMRBHom R (directSumLeftOp mOp) nOp,
      ∀ i : I, ψ.comp (directSumInlLeftMRBHom R mOp i) = φ i :=
  ⟨directSumToLeftMRBHom φ, directSumToLeftMRBHom_comp_inl φ, fun _ hψ ↦
    directSum_leftMRBHom_ext fun i ↦ (hψ i).trans (directSumToLeftMRBHom_comp_inl φ i).symm⟩

/-- Direct sum of any family of left $(R, P_\Omega)$-modules is a left $(R, P_\Omega)$-module. -/
theorem IsLeftMRBModule.directSum [Algebra k R] {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (h : ∀ i : I, IsLeftMRBModule wt P (mOp i)) : IsLeftMRBModule wt P (directSumLeftOp mOp) :=
  fun α β r x ↦ DirectSum.ext fun i ↦ h i α β r (x i)

/-- $\bigoplus_{i \in I} M_i$ is a left $(R, P_\Omega)$-module iff every summand $M_i$ is. -/
theorem isLeftMRBModule_directSum_iff [Algebra k R] (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (mOp : ∀ i : I, Ω → M i →ₗ[k] M i) :
    IsLeftMRBModule wt P (directSumLeftOp mOp) ↔ ∀ i : I, IsLeftMRBModule wt P (mOp i) := by
  refine ⟨fun h i α β r m ↦ ?_, IsLeftMRBModule.directSum⟩
  simpa only [DirectSum.smul_apply, DirectSum.add_apply, directSumLeftOp_apply,
    directSumInlLeftMRBHom_apply_same] using
    congr_arg (fun y : ⨁ j, M j ↦ y i) (h α β r (directSumInlLeftMRBHom R mOp i m))
end CoproductAndModuleStructure

section DirectSumMorphisms
universe u₁ u₂ u₃ u₄ u₅ u₆
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {I : Type u₄}
  {M : I → Type u₅} {N : I → Type u₆} [CommRing k] [Ring R]
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, Module R (N i)]
  {mOp : ∀ i : I, Ω → M i →ₗ[k] M i} {nOp : ∀ i : I, Ω → N i →ₗ[k] N i}

/-- Direct sum $\bigoplus_{i \in I} \psi_i$ of bundled homomorphisms $\psi_i : M_i \to N_i$. -/
def directSumMapLeftMRBHom (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) :
    LeftMRBHom R (directSumLeftOp mOp) (directSumLeftOp nOp) where
  toLinearMap := DirectSum.lmap fun i ↦ (ψ i).toLinearMap
  map_op' ω x := DirectSum.ext fun i ↦ (ψ i).map_op ω (x i)

lemma directSumMapLeftMRBHom_def (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) :
    (directSumMapLeftMRBHom ψ).toLinearMap = DirectSum.lmap fun i ↦ (ψ i).toLinearMap := by rfl
@[simp, grind =] lemma directSumMapLeftMRBHom_apply (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i))
    (x : ⨁ i, M i) (i : I) : directSumMapLeftMRBHom ψ x i = ψ i (x i) := by rfl
@[simp, grind =] theorem directSumMapLeftMRBHom_comp_inl (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i))
    (i : I) : (directSumMapLeftMRBHom ψ).comp (directSumInlLeftMRBHom R mOp i) =
      (directSumInlLeftMRBHom R nOp i).comp (ψ i) := by
  ext m j; by_cases hji : j = i
  · subst hji; simp
  · simp [directSumInlLeftMRBHom_apply_of_ne _ _ hji]
@[simp, grind =] theorem proj_comp_directSumMapLeftMRBHom
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) (i : I) :
    (directSumProjLeftMRBHom R nOp i).comp (directSumMapLeftMRBHom ψ) =
      (ψ i).comp (directSumProjLeftMRBHom R mOp i) :=
  LeftMRBHom.ext fun _ ↦ rfl

/-- Direct sum $\bigoplus_{i \in I} e_i$ of a family of bundled `LeftMRBEquiv` equivalences. -/
def directSumCongrLeftMRBEquiv (e : ∀ i : I, LeftMRBEquiv R (mOp i) (nOp i)) :
    LeftMRBEquiv R (directSumLeftOp mOp) (directSumLeftOp nOp) where
  toFun := directSumMapLeftMRBHom fun i ↦ (e i).toLeftMRBHom
  invFun := directSumMapLeftMRBHom fun i ↦ (e i).symm.toLeftMRBHom
  left_inv x := DirectSum.ext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := DirectSum.ext fun i ↦ (e i).apply_symm_apply (y i)
  map_add' := map_add (directSumMapLeftMRBHom fun i ↦ (e i).toLeftMRBHom)
  map_smul' := map_smul (directSumMapLeftMRBHom fun i ↦ (e i).toLeftMRBHom)
  map_op' := (directSumMapLeftMRBHom fun i ↦ (e i).toLeftMRBHom).map_op

@[simp, grind =] lemma directSumCongrLeftMRBEquiv_apply
    (e : ∀ i : I, LeftMRBEquiv R (mOp i) (nOp i)) (x : ⨁ i, M i) (i : I) :
    directSumCongrLeftMRBEquiv e x i = e i (x i) := by rfl
@[simp, grind =] lemma directSumCongrLeftMRBEquiv_symm_apply
    (e : ∀ i : I, LeftMRBEquiv R (mOp i) (nOp i)) (y : ⨁ i, N i) (i : I) :
    (directSumCongrLeftMRBEquiv e).symm y i = (e i).symm (y i) := by rfl

/-- $x \in \ker(\bigoplus_{i \in I} \psi_i)$ if and only if $x_i \in \ker(\psi_i)$ for all $i$. -/
theorem mem_ker_directSumMapLeftMRBHom_iff (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i))
    (x : ⨁ i, M i) : x ∈ (directSumMapLeftMRBHom ψ).ker ↔ ∀ i : I, x i ∈ (ψ i).ker := by
  rw [LeftMRBHom.mem_ker, DirectSum.ext_iff]; rfl

private def kerDirectSumBwd [Algebra k R] [∀ i, IsScalarTower k R (M i)]
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) :
    LeftMRBHom R
      (directSumLeftOp fun i ↦ restrictSubmoduleOp (mOp i) (ψ i).ker (ψ i).isLeftMRBSubmodule_ker)
      (restrictSubmoduleOp (directSumLeftOp mOp) (directSumMapLeftMRBHom ψ).ker
        (directSumMapLeftMRBHom ψ).isLeftMRBSubmodule_ker) where
  toLinearMap := (DirectSum.lmap fun i ↦ (ψ i).ker.subtype).codRestrict
    (directSumMapLeftMRBHom ψ).ker fun y ↦ (mem_ker_directSumMapLeftMRBHom_iff ψ _).mpr fun i ↦
      (y i).2
  map_op' _ _ := Subtype.ext (DirectSum.ext fun _ ↦ rfl)

private lemma kerDirectSumBwd_bijective [Algebra k R] [∀ i, IsScalarTower k R (M i)]
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) : Function.Bijective (kerDirectSumBwd ψ) := by
  refine ⟨fun y₁ y₂ h ↦ DirectSum.ext fun i ↦ Subtype.ext
    (congr_arg (fun z : ⨁ j, M j ↦ z i) (congr_arg Subtype.val h)), fun x ↦ ?_⟩
  obtain ⟨s, hs, _⟩ := exists_finset_sum_directSumInl_proj R mOp x.1
  let kerOp := fun i ↦ restrictSubmoduleOp (mOp i) (ψ i).ker (ψ i).isLeftMRBSubmodule_ker
  refine ⟨∑ i ∈ s, directSumInlLeftMRBHom R kerOp i
    ⟨x.1 i, (mem_ker_directSumMapLeftMRBHom_iff ψ x.1).mp x.2 i⟩, Subtype.ext (DirectSum.ext ?_)⟩
  intro j
  change ((DirectSum.lmap fun i ↦ (ψ i).ker.subtype) (∑ i ∈ s, directSumInlLeftMRBHom R kerOp i
    ⟨x.1 i, (mem_ker_directSumMapLeftMRBHom_iff ψ x.1).mp x.2 i⟩)) j = x.1 j
  rw [DirectSum.lmap_apply, DirectSum.sum_apply, map_sum]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [directSumInlLeftMRBHom_apply_of_ne R kerOp hij.symm, map_zero])
      (fun hnj ↦ absurd hj hnj), directSumInlLeftMRBHom_apply_same, Submodule.coe_subtype]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [directSumInlLeftMRBHom_apply_of_ne R kerOp (by rintro rfl; exact hj hi), map_zero],
      hs j hj]

/-- Canonical `LeftMRBEquiv` $\ker(\bigoplus_{i \in I} \psi_i) \simeq \bigoplus_i \ker(\psi_i)$. -/
noncomputable def kerDirectSumMapLeftMRBEquiv [Algebra k R] [∀ i, IsScalarTower k R (M i)]
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) :
    LeftMRBEquiv R
      (restrictSubmoduleOp (directSumLeftOp mOp) (directSumMapLeftMRBHom ψ).ker
        (directSumMapLeftMRBHom ψ).isLeftMRBSubmodule_ker)
      (directSumLeftOp fun i ↦
        restrictSubmoduleOp (mOp i) (ψ i).ker (ψ i).isLeftMRBSubmodule_ker) :=
  (LeftMRBEquiv.ofBijective (kerDirectSumBwd ψ) (kerDirectSumBwd_bijective ψ)).symm

@[simp, grind =] lemma coe_kerDirectSumMapLeftMRBEquiv_symm_apply
    [Algebra k R] [∀ i, IsScalarTower k R (M i)]
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) (y : ⨁ i, (ψ i).ker) (i : I) :
    ((kerDirectSumMapLeftMRBEquiv ψ).symm y : ⨁ j, M j) i = (y i : M i) := by rfl
@[simp, grind =] lemma coe_kerDirectSumMapLeftMRBEquiv_apply
    [Algebra k R] [∀ i, IsScalarTower k R (M i)]
    (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) (x : (directSumMapLeftMRBHom ψ).ker) (i : I) :
    (kerDirectSumMapLeftMRBEquiv ψ x i : M i) = x.1 i := by
  have h := coe_kerDirectSumMapLeftMRBEquiv_symm_apply ψ (kerDirectSumMapLeftMRBEquiv ψ x) i
  rw [LeftMRBEquiv.symm_apply_apply] at h; exact h.symm

/-- $\bigoplus_{i \in I} \psi_i$ is injective if and only if each $\psi_i$ is injective. -/
theorem directSumMapLeftMRBHom_injective_iff (ψ : ∀ i : I, LeftMRBHom R (mOp i) (nOp i)) :
    Function.Injective (directSumMapLeftMRBHom ψ) ↔ ∀ i : I, Function.Injective (ψ i) := by
  simp_rw [injective_iff_map_eq_zero, ← LeftMRBHom.mem_ker]
  refine ⟨fun h i m hm ↦ ?_, fun h x hx ↦ DirectSum.ext fun i ↦ h i (x i)
    ((mem_ker_directSumMapLeftMRBHom_iff ψ x).mp hx i)⟩
  have hker : directSumInlLeftMRBHom R mOp i m ∈ (directSumMapLeftMRBHom ψ).ker := by
    rw [mem_ker_directSumMapLeftMRBHom_iff]; intro j; by_cases hji : j = i
    · subst hji; simpa only [directSumInlLeftMRBHom_apply_same] using hm
    · rw [directSumInlLeftMRBHom_apply_of_ne R mOp hji]; exact (ψ j).ker.zero_mem
  simpa only [directSumInlLeftMRBHom_apply_same, DirectSum.zero_apply] using
    congr_arg (fun z : ⨁ j, M j ↦ z i) (h _ hker)

/-- Direct sum of additive group homomorphisms is injective if and only if every component is. -/
theorem directSum_map_injective_iff {A : I → Type u₅} {B : I → Type u₆}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (f : ∀ i : I, A i →+ B i) :
    Function.Injective (DirectSum.map f) ↔ ∀ i : I, Function.Injective (f i) :=
  DirectSum.map_injective f
end DirectSumMorphisms

/-! ### Tensor product distributivity over direct sums and flatness of direct sums -/

section TensorDirectSum
universe w u₁ u₂ u₃ u₄ u₅ u₆
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {I : Type u₄} {S : Type u₅} {M : I → Type u₆}
  [CommRing k] [Ring R] [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module R (M i)]
  (sOp : Ω → S →ₗ[k] S) (mOp : ∀ i : I, Ω → M i →ₗ[k] M i)

private lemma isMRBBilinear_mrbTensorDirectSumFwd :
    IsMRBBilinear R sOp (directSumLeftOp mOp) fun p : S × (⨁ i, M i) ↦
      DirectSum.map (fun i ↦ (MRBTensor.isMRBBilinear_zeta R sOp (mOp i)).toRightAddMonoidHom p.1)
        p.2 :=
  ⟨fun s₁ s₂ m ↦ DirectSum.ext fun i ↦ by
     simp only [DirectSum.map_apply, DirectSum.add_apply]; exact MRBTensor.add_tmul s₁ s₂ (m i),
   fun _ m₁ m₂ ↦ map_add _ m₁ m₂,
   fun s m r ↦ DirectSum.ext fun i ↦ by
     simp only [DirectSum.map_apply, DirectSum.smul_apply]; exact MRBTensor.smul_tmul r s (m i),
   fun ω s m ↦ DirectSum.ext fun i ↦ by
     simp only [DirectSum.map_apply, directSumLeftOp_apply]; exact MRBTensor.op_tmul ω s (m i)⟩

private def mrbTensorDirectSumFwd :
    MRBTensor R sOp (directSumLeftOp mOp) →+ ⨁ i, MRBTensor R sOp (mOp i) :=
  MRBTensor.lift _ (isMRBBilinear_mrbTensorDirectSumFwd sOp mOp)

private noncomputable def mrbTensorDirectSumBwd :
    (⨁ i, MRBTensor R sOp (mOp i)) →+ MRBTensor R sOp (directSumLeftOp mOp) :=
  let _ : DecidableEq I := Classical.decEq I
  DirectSum.toAddMonoid fun i ↦
    MRBTensor.map (RightMRBHom.id R sOp) (directSumInlLeftMRBHom R mOp i)

/-- Canonical additive isomorphism $S \otimes_{(R, P_\Omega)} (\bigoplus_{i \in I} M_i) \simeq+
\bigoplus_{i \in I} (S \otimes_{(R, P_\Omega)} M_i)$. -/
noncomputable def mrbTensorDirectSumRightAddEquiv :
    MRBTensor R sOp (directSumLeftOp mOp) ≃+ ⨁ i, MRBTensor R sOp (mOp i) where
  toFun := mrbTensorDirectSumFwd sOp mOp
  invFun := mrbTensorDirectSumBwd sOp mOp
  left_inv z := by
    let _ : DecidableEq I := Classical.decEq I
    induction z using MRBTensor.induction_on with
    | zero => simp only [map_zero]
    | tmul s m =>
      obtain ⟨u, _, hm⟩ := exists_finset_sum_directSumInl_proj R mOp m
      have hsum : MRBTensor.tmul R sOp (directSumLeftOp mOp) s m = ∑ i ∈ u,
          MRBTensor.tmul R sOp (directSumLeftOp mOp) s
            (directSumInlLeftMRBHom R mOp i (directSumProjLeftMRBHom R mOp i m)) := by
        conv_lhs => rw [← hm]
        exact map_sum
          ((MRBTensor.isMRBBilinear_zeta R sOp (directSumLeftOp mOp)).toRightAddMonoidHom s) _ u
      rw [hsum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      set mi := directSumProjLeftMRBHom R mOp i m
      have hinl : directSumInlLeftMRBHom R mOp i mi = DirectSum.of M i mi := rfl
      change mrbTensorDirectSumBwd sOp mOp
        (MRBTensor.lift _ (isMRBBilinear_mrbTensorDirectSumFwd sOp mOp)
          (MRBTensor.tmul R sOp (directSumLeftOp mOp) s (directSumInlLeftMRBHom R mOp i mi))) = _
      rw [MRBTensor.lift_tmul, hinl, DirectSum.map_of]
      change DirectSum.toAddMonoid
        (fun j ↦ MRBTensor.map (RightMRBHom.id R sOp) (directSumInlLeftMRBHom R mOp j))
        (DirectSum.of _ i (MRBTensor.tmul R sOp (mOp i) s mi)) = _
      rw [DirectSum.toAddMonoid_of, MRBTensor.map_tmul, RightMRBHom.id_apply, hinl]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv y := by
    let _ : DecidableEq I := Classical.decEq I
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of i t =>
      have hbwd : mrbTensorDirectSumBwd sOp mOp (DirectSum.of _ i t) =
          MRBTensor.map (RightMRBHom.id R sOp) (directSumInlLeftMRBHom R mOp i) t :=
        DirectSum.toAddMonoid_of
          (fun j ↦ MRBTensor.map (RightMRBHom.id R sOp) (directSumInlLeftMRBHom R mOp j)) i t
      rw [hbwd]; clear hbwd
      induction t using MRBTensor.induction_on with
      | zero => simp only [map_zero]
      | tmul s m =>
        rw [MRBTensor.map_tmul, RightMRBHom.id_apply]
        change MRBTensor.lift _ (isMRBBilinear_mrbTensorDirectSumFwd sOp mOp) _ = _
        rw [MRBTensor.lift_tmul,
          show directSumInlLeftMRBHom R mOp i m = DirectSum.of M i m from rfl]
        exact DirectSum.map_of
          (fun j ↦ (MRBTensor.isMRBBilinear_zeta R sOp (mOp j)).toRightAddMonoidHom s) i m
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := map_add (mrbTensorDirectSumFwd sOp mOp)

@[simp, grind =] theorem mrbTensorDirectSumRightAddEquiv_tmul_apply (s : S) (m : ⨁ i, M i)
    (i : I) : mrbTensorDirectSumRightAddEquiv sOp mOp
      (MRBTensor.tmul R sOp (directSumLeftOp mOp) s m) i =
        MRBTensor.tmul R sOp (mOp i) s (m i) := by
  change MRBTensor.lift _ (isMRBBilinear_mrbTensorDirectSumFwd sOp mOp)
    (MRBTensor.tmul R sOp (directSumLeftOp mOp) s m) i = _
  rw [MRBTensor.lift_tmul, DirectSum.map_apply]; rfl

theorem mrbTensorDirectSumRightAddEquiv_tmul_inl_same (i : I) (s : S) (m : M i) :
    mrbTensorDirectSumRightAddEquiv sOp mOp
        (MRBTensor.tmul R sOp (directSumLeftOp mOp) s (directSumInlLeftMRBHom R mOp i m)) i =
      MRBTensor.tmul R sOp (mOp i) s m := by
  rw [mrbTensorDirectSumRightAddEquiv_tmul_apply, directSumInlLeftMRBHom_apply_same]
theorem mrbTensorDirectSumRightAddEquiv_tmul_inl_of_ne {i j : I} (hji : j ≠ i) (s : S) (m : M i) :
    mrbTensorDirectSumRightAddEquiv sOp mOp
        (MRBTensor.tmul R sOp (directSumLeftOp mOp) s
          (directSumInlLeftMRBHom R mOp i m)) j = 0 := by
  rw [mrbTensorDirectSumRightAddEquiv_tmul_apply, directSumInlLeftMRBHom_apply_of_ne R mOp hji,
    MRBTensor.tmul_zero]

/-- Naturality of `mrbTensorDirectSumRightAddEquiv` in the right factor along $\varphi$. -/
theorem mrbTensorDirectSumRightAddEquiv_comp_map {T : Type*}
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] {sOp' : Ω → S →ₗ[k] S} {tOp : Ω → T →ₗ[k] T}
    (mOp' : ∀ i : I, Ω → M i →ₗ[k] M i) (φ : RightMRBHom R sOp' tOp) :
    (mrbTensorDirectSumRightAddEquiv tOp mOp').toAddMonoidHom.comp
        (MRBTensor.map φ (LeftMRBHom.id R (directSumLeftOp mOp'))) =
      (DirectSum.map fun i ↦ MRBTensor.map φ (LeftMRBHom.id R (mOp' i))).comp
        (mrbTensorDirectSumRightAddEquiv sOp' mOp').toAddMonoidHom :=
  MRBTensor.hom_ext fun _ _ ↦ DirectSum.ext fun _ ↦ by simp
end TensorDirectSum

section FlatDirectSum
universe w u₁ u₂ u₃ u₄ u₅
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {I : Type u₄} {M : I → Type u₅}
  [CommRing k] [Ring R] [Algebra k R]
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module R (M i)]

/-- $\bigoplus_{i \in I} M_i$ is flat if and only if each summand $M_i$ is flat. -/
theorem isFlatLeftMRBModule_directSum_iff (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (mOp : ∀ i : I, Ω → M i →ₗ[k] M i) :
    IsFlatLeftMRBModule.{w} wt P (directSumLeftOp mOp) ↔
      ∀ i : I, IsFlatLeftMRBModule.{w} wt P (mOp i) := by
  simp_rw [isFlatLeftMRBModule_iff_preserves_injective, isLeftMRBModule_directSum_iff]
  refine ⟨fun ⟨hMod, hFlat⟩ i ↦ ⟨hMod i, fun {S T} _ _ _ _ _ _ _ _ {sOp tOp} hS hT φ hφ ↦ ?_⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun {S T} _ _ _ _ _ _ _ _ {sOp tOp} hS hT φ hφ ↦ ?_⟩⟩
  · have hcomp : Function.Injective
        ((mrbTensorDirectSumRightAddEquiv tOp mOp).toAddMonoidHom.comp
          ((MRBTensor.map φ (LeftMRBHom.id R (directSumLeftOp mOp))).comp
            (mrbTensorDirectSumRightAddEquiv sOp mOp).symm.toAddMonoidHom)) :=
      (mrbTensorDirectSumRightAddEquiv tOp mOp).injective.comp
        ((hFlat hS hT φ hφ).comp (mrbTensorDirectSumRightAddEquiv sOp mOp).symm.injective)
    have heq : (mrbTensorDirectSumRightAddEquiv tOp mOp).toAddMonoidHom.comp
          ((MRBTensor.map φ (LeftMRBHom.id R (directSumLeftOp mOp))).comp
            (mrbTensorDirectSumRightAddEquiv sOp mOp).symm.toAddMonoidHom) =
        DirectSum.map fun j ↦ MRBTensor.map φ (LeftMRBHom.id R (mOp j)) := by
      rw [← AddMonoidHom.comp_assoc, mrbTensorDirectSumRightAddEquiv_comp_map,
        AddMonoidHom.comp_assoc]; ext z j; simp
    rw [heq] at hcomp; exact (directSum_map_injective_iff _).mp hcomp i
  · have hcomp : Function.Injective
        ((DirectSum.map fun i ↦ MRBTensor.map φ (LeftMRBHom.id R (mOp i))).comp
          (mrbTensorDirectSumRightAddEquiv sOp mOp).toAddMonoidHom) :=
      ((directSum_map_injective_iff _).mpr fun i ↦ (h i).2 hS hT φ hφ).comp
        (mrbTensorDirectSumRightAddEquiv sOp mOp).injective
    rw [← mrbTensorDirectSumRightAddEquiv_comp_map] at hcomp
    exact Function.Injective.of_comp
      (f := (mrbTensorDirectSumRightAddEquiv tOp mOp).toAddMonoidHom) hcomp

/-- Direct sum of flat left $(R, P_\Omega)$-modules is flat. -/
theorem IsFlatLeftMRBModule.directSum {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : ∀ i : I, Ω → M i →ₗ[k] M i} (h : ∀ i : I, IsFlatLeftMRBModule.{w} wt P (mOp i)) :
    IsFlatLeftMRBModule.{w} wt P (directSumLeftOp mOp) :=
  (isFlatLeftMRBModule_directSum_iff wt P mOp).mpr h
end FlatDirectSum

/-! ### Every free left multiple Rota–Baxter module is flat -/

section FreeLeftMRBModulesAreFlat
universe w u₁ u₂ u₃ u₄ u₅ u₆
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

section CrossUniverseFree
variable {X : Type u₄} {F₁ : Type u₅} {F₂ : Type u₆}
  [AddCommGroup F₁] [Module k F₁] [Module R F₁] [IsScalarTower k R F₁]
  [AddCommGroup F₂] [Module k F₂] [Module R F₂] [IsScalarTower k R F₂]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}
  {pOp₁ : Ω → F₁ →ₗ[k] F₁} {j₁ : X → F₁} {pOp₂ : Ω → F₂ →ₗ[k] F₂} {j₂ : X → F₂}

/-- Canonical `LeftMRBEquiv` between free left $(R, P_\Omega)$-modules on $X$ across universes. -/
noncomputable def IsFreeLeftMRBModule.leftMRBEquivOfUniv
    (h₁₁ : IsFreeLeftMRBModule.{u₅} wt P pOp₁ j₁) (h₁₂ : IsFreeLeftMRBModule.{u₆} wt P pOp₁ j₁)
    (h₂₁ : IsFreeLeftMRBModule.{u₅} wt P pOp₂ j₂) (h₂₂ : IsFreeLeftMRBModule.{u₆} wt P pOp₂ j₂) :
    LeftMRBEquiv R pOp₁ pOp₂ :=
  let ψ₁₂ := (h₁₂.2 pOp₂ h₂₁.1 j₂).choose
  let ψ₂₁ := (h₂₁.2 pOp₁ h₁₁.1 j₁).choose
  { toFun := ψ₁₂, invFun := ψ₂₁, map_add' := map_add ψ₁₂, map_smul' := map_smul ψ₁₂
    left_inv m := by
      have hcomp : ψ₂₁.comp ψ₁₂ = LeftMRBHom.id R pOp₁ := (h₁₁.2 pOp₁ h₁₁.1 j₁).unique
        (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₁₂.2 pOp₂ h₂₁.1 j₂).choose_spec.1 x,
          (h₂₁.2 pOp₁ h₁₁.1 j₁).choose_spec.1 x]) (fun _ ↦ rfl)
      exact DFunLike.congr_fun hcomp m
    right_inv m := by
      have hcomp : ψ₁₂.comp ψ₂₁ = LeftMRBHom.id R pOp₂ := (h₂₂.2 pOp₂ h₂₂.1 j₂).unique
        (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₂₁.2 pOp₁ h₁₁.1 j₁).choose_spec.1 x,
          (h₁₂.2 pOp₂ h₂₁.1 j₂).choose_spec.1 x]) (fun _ ↦ rfl)
      exact DFunLike.congr_fun hcomp m
    map_op' := ψ₁₂.map_op }

lemma IsFreeLeftMRBModule.leftMRBEquivOfUniv_incl
    (h₁₁ : IsFreeLeftMRBModule.{u₅} wt P pOp₁ j₁) (h₁₂ : IsFreeLeftMRBModule.{u₆} wt P pOp₁ j₁)
    (h₂₁ : IsFreeLeftMRBModule.{u₅} wt P pOp₂ j₂) (h₂₂ : IsFreeLeftMRBModule.{u₆} wt P pOp₂ j₂)
    (x : X) : h₁₁.leftMRBEquivOfUniv h₁₂ h₂₁ h₂₂ (j₁ x) = j₂ x :=
  (h₁₂.2 pOp₂ h₂₁.1 j₂).choose_spec.1 x
end CrossUniverseFree

/-- `(MRBOperatorRing wt P, barOp wt P)` with $\{*\}\mapsto 1$ is free on `PUnit`. -/
theorem MRBOperatorRing.isFreeLeftMRBModule_barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsFreeLeftMRBModule.{w} wt P (MRBOperatorRing.barOp wt P)
      (fun _ : PUnit ↦ (1 : MRBOperatorRing wt P)) := by
  refine ⟨MRBOperatorRing.isLeftMRBModule_barOp wt P, fun mOp hM φ ↦ ⟨MRBOperatorRing.freeLift hM
    (φ PUnit.unit), fun u ↦ by cases u; exact MRBOperatorRing.freeLift_one hM _, fun ψ hψ ↦ ?_⟩⟩
  exact (MRBOperatorRing.existsUnique_leftMRBHom_eval_one hM (φ PUnit.unit)).unique
    (hψ PUnit.unit) (MRBOperatorRing.freeLift_one hM (φ PUnit.unit))

/-- Naturality of `mrbTensorOperatorRingRightAddEquiv` along $\varphi : S \to M$. -/
theorem mrbTensorOperatorRingRightAddEquiv_comp_map {S M : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M}
    (hS : IsRightMRBModule wt P sOp) (hM : IsRightMRBModule wt P mOp)
    (φ : RightMRBHom R sOp mOp) :
    (mrbTensorOperatorRingRightAddEquiv hM).toAddMonoidHom.comp
        (MRBTensor.map φ (LeftMRBHom.id R (MRBOperatorRing.barOp wt P))) =
      φ.toLinearMap.toAddMonoidHom.comp
        (mrbTensorOperatorRingRightAddEquiv hS).toAddMonoidHom := by
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ S := hS.toOperatorRingOpModule
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
  refine MRBTensor.hom_ext fun s a ↦ ?_
  change mrbTensorOperatorRingRightAddEquiv hM
    (MRBTensor.map φ (LeftMRBHom.id R (MRBOperatorRing.barOp wt P))
      (MRBTensor.tmul R sOp (MRBOperatorRing.barOp wt P) s a)) =
    φ (mrbTensorOperatorRingRightAddEquiv hS
      (MRBTensor.tmul R sOp (MRBOperatorRing.barOp wt P) s a))
  rw [MRBTensor.map_tmul, LeftMRBHom.id_apply, mrbTensorOperatorRingRightAddEquiv_tmul,
    mrbTensorOperatorRingRightAddEquiv_tmul]
  exact ((IsRightMRBModule.toOperatorOpLinearMap hS hM φ).map_smul (MulOpposite.op a) s).symm

/-- `(MRBOperatorRing wt P, MRBOperatorRing.barOp wt P)` is a flat left $(R, P_\Omega)$-module. -/
theorem MRBOperatorRing.isFlatLeftMRBModule_barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsFlatLeftMRBModule.{w} wt P (MRBOperatorRing.barOp wt P) := by
  rw [isFlatLeftMRBModule_iff_preserves_injective]
  refine ⟨MRBOperatorRing.isLeftMRBModule_barOp wt P,
    fun {S M} _ _ _ _ _ _ _ _ {sOp mOp} hS hM φ hφ ↦ ?_⟩
  have hcomp : Function.Injective
      (φ.toLinearMap.toAddMonoidHom.comp (mrbTensorOperatorRingRightAddEquiv hS).toAddMonoidHom) :=
    hφ.comp (mrbTensorOperatorRingRightAddEquiv hS).injective
  rw [← mrbTensorOperatorRingRightAddEquiv_comp_map hS hM φ] at hcomp
  exact Function.Injective.of_comp
    (f := (mrbTensorOperatorRingRightAddEquiv hM).toAddMonoidHom) hcomp

/-- Canonical `LeftMRBEquiv` $M_R(\{*\})/I_{\{*\}} \simeq R_{\mathrm{MRB}}\langle Q_\Omega\rangle$.
-/
noncomputable def freeLeftMRBModuleSingletonEquivOperatorRing (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    LeftMRBEquiv R (freeLeftMRBOp wt P PUnit) (MRBOperatorRing.barOp wt P) :=
  (isFreeLeftMRBModule_freeLeftMRBModule wt P PUnit).leftMRBEquiv
    (MRBOperatorRing.isFreeLeftMRBModule_barOp wt P)

@[simp, grind =] lemma freeLeftMRBModuleSingletonEquivOperatorRing_incl
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (u : PUnit) :
    freeLeftMRBModuleSingletonEquivOperatorRing wt P (freeLeftMRBIncl wt P PUnit u) = 1 :=
  IsFreeLeftMRBModule.leftMRBEquiv_incl _ _ u

/-- $\bigoplus_{x \in X} R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ with $x \mapsto \phi_x(1)$ is free
on $X$ in every test universe `w`. -/
theorem isFreeLeftMRBModule_directSum_barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    IsFreeLeftMRBModule.{w} wt P (directSumLeftOp fun _ : X ↦ MRBOperatorRing.barOp wt P)
      (fun x : X ↦ directSumInlLeftMRBHom R (fun _ : X ↦ MRBOperatorRing.barOp wt P) x 1) := by
  refine ⟨IsLeftMRBModule.directSum fun _ ↦ MRBOperatorRing.isLeftMRBModule_barOp wt P,
    fun mOp hM φ ↦ ⟨directSumToLeftMRBHom fun x ↦ MRBOperatorRing.freeLift hM (φ x),
      fun x ↦ by rw [directSumToLeftMRBHom_inl, MRBOperatorRing.freeLift_one],
      fun ψ hψ ↦ directSum_leftMRBHom_ext fun x ↦ ?_⟩⟩
  rw [directSumToLeftMRBHom_comp_inl]
  exact (MRBOperatorRing.existsUnique_leftMRBHom_eval_one hM (φ x)).unique
    (hψ x) (MRBOperatorRing.freeLift_one hM (φ x))

/-- Canonical `LeftMRBEquiv` $M_R(X) / I_X \simeq \bigoplus_{x \in X}
R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
noncomputable def freeLeftMRBModuleEquivDirectSumOperatorRing
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    LeftMRBEquiv R (freeLeftMRBOp wt P X)
      (directSumLeftOp fun _ : X ↦ MRBOperatorRing.barOp wt P) :=
  (isFreeLeftMRBModule_freeLeftMRBModule wt P X).leftMRBEquivOfUniv
    (isFreeLeftMRBModule_freeLeftMRBModule wt P X)
    (isFreeLeftMRBModule_directSum_barOp wt P X) (isFreeLeftMRBModule_directSum_barOp wt P X)

@[simp, grind =] lemma freeLeftMRBModuleEquivDirectSumOperatorRing_incl
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) (x : X) :
    freeLeftMRBModuleEquivDirectSumOperatorRing wt P X (freeLeftMRBIncl wt P X x) =
      directSumInlLeftMRBHom R (fun _ : X ↦ MRBOperatorRing.barOp wt P) x 1 :=
  IsFreeLeftMRBModule.leftMRBEquivOfUniv_incl _ _ _ _ x

/-- Canonical `LeftMRBEquiv` $M_R(X) / I_X \simeq \bigoplus_{x \in X} M_R(\{*\}) / I_{\{*\}}$. -/
noncomputable def freeLeftMRBModuleEquivDirectSumSingleton
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    LeftMRBEquiv R (freeLeftMRBOp wt P X) (directSumLeftOp fun _ : X ↦ freeLeftMRBOp wt P PUnit) :=
  (freeLeftMRBModuleEquivDirectSumOperatorRing wt P X).trans
    (directSumCongrLeftMRBEquiv fun _ ↦ (freeLeftMRBModuleSingletonEquivOperatorRing wt P).symm)

@[simp, grind =] lemma freeLeftMRBModuleEquivDirectSumSingleton_incl
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) (x : X) :
    freeLeftMRBModuleEquivDirectSumSingleton wt P X (freeLeftMRBIncl wt P X x) =
      directSumInlLeftMRBHom R (fun _ : X ↦ freeLeftMRBOp wt P PUnit) x
        (freeLeftMRBIncl wt P PUnit PUnit.unit) := by
  have h1 : (freeLeftMRBModuleSingletonEquivOperatorRing wt P).symm 1 =
      freeLeftMRBIncl wt P PUnit PUnit.unit :=
    (freeLeftMRBModuleSingletonEquivOperatorRing wt P).toLinearEquiv.injective (by simp)
  ext y
  change directSumCongrLeftMRBEquiv
    (fun _ ↦ (freeLeftMRBModuleSingletonEquivOperatorRing wt P).symm)
    (freeLeftMRBModuleEquivDirectSumOperatorRing wt P X (freeLeftMRBIncl wt P X x)) y = _
  rw [freeLeftMRBModuleEquivDirectSumOperatorRing_incl, directSumCongrLeftMRBEquiv_apply]
  by_cases hyx : y = x
  · subst hyx; simp [h1]
  · simp [directSumInlLeftMRBHom_apply_of_ne _ _ hyx]

private def directSumCongrAddEquiv {I : Type*} {A B : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (e : ∀ i : I, A i ≃+ B i) :
    (⨁ i, A i) ≃+ (⨁ i, B i) where
  toFun := DirectSum.map fun i ↦ (e i).toAddMonoidHom
  invFun := DirectSum.map fun i ↦ (e i).symm.toAddMonoidHom
  left_inv x := DirectSum.ext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := DirectSum.ext fun i ↦ (e i).apply_symm_apply (y i)
  map_add' := map_add _

section TensorFree
variable {S : Type u₅} [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S}

/-- Canonical additive isomorphism $S \otimes_{(R, P_\Omega)} (M_R(\{*\}) / I_{\{*\}}) \simeq+ S$.
-/
noncomputable def mrbTensorFreeSingletonRightAddEquiv (hS : IsRightMRBModule wt P sOp) :
    MRBTensor R sOp (freeLeftMRBOp wt P PUnit) ≃+ S :=
  (MRBTensor.congr (RightMRBEquiv.refl R sOp)
    (freeLeftMRBModuleSingletonEquivOperatorRing wt P)).trans
    (mrbTensorOperatorRingRightAddEquiv hS)

@[simp, grind =] lemma mrbTensorFreeSingletonRightAddEquiv_tmul_incl
    (hS : IsRightMRBModule wt P sOp) (s : S) (u : PUnit) :
    mrbTensorFreeSingletonRightAddEquiv hS
        (MRBTensor.tmul R sOp (freeLeftMRBOp wt P PUnit) s (freeLeftMRBIncl wt P PUnit u)) = s := by
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ S := hS.toOperatorRingOpModule
  change mrbTensorOperatorRingRightAddEquiv hS
    (MRBTensor.congr (RightMRBEquiv.refl R sOp) (freeLeftMRBModuleSingletonEquivOperatorRing wt P)
      (MRBTensor.tmul R sOp (freeLeftMRBOp wt P PUnit) s (freeLeftMRBIncl wt P PUnit u))) = s
  rw [MRBTensor.congr_tmul, RightMRBEquiv.refl_apply,
    freeLeftMRBModuleSingletonEquivOperatorRing_incl, mrbTensorOperatorRingRightAddEquiv_tmul]
  exact one_smul (MRBOperatorRing wt P)ᵐᵒᵖ s

@[simp, grind =] lemma mrbTensorFreeSingletonRightAddEquiv_symm_apply
    (hS : IsRightMRBModule wt P sOp) (s : S) :
    (mrbTensorFreeSingletonRightAddEquiv hS).symm s =
      MRBTensor.tmul R sOp (freeLeftMRBOp wt P PUnit) s
        (freeLeftMRBIncl wt P PUnit PUnit.unit) := by
  apply (mrbTensorFreeSingletonRightAddEquiv hS).injective
  rw [AddEquiv.apply_symm_apply, mrbTensorFreeSingletonRightAddEquiv_tmul_incl]

/-- Canonical additive isomorphism $S \otimes_{(R, P_\Omega)} (M_R(X) / I_X) \simeq+
\bigoplus_{x \in X} S$. -/
noncomputable def mrbTensorFreeLeftMRBModuleRightAddEquiv
    (hS : IsRightMRBModule wt P sOp) (X : Type u₄) :
    MRBTensor R sOp (freeLeftMRBOp wt P X) ≃+ (⨁ _ : X, S) :=
  ((MRBTensor.congr (RightMRBEquiv.refl R sOp)
      (freeLeftMRBModuleEquivDirectSumSingleton wt P X)).trans
    (mrbTensorDirectSumRightAddEquiv sOp (fun _ : X ↦ freeLeftMRBOp wt P PUnit))).trans
    (directSumCongrAddEquiv fun _ : X ↦ mrbTensorFreeSingletonRightAddEquiv hS)

@[simp, grind =] lemma mrbTensorFreeLeftMRBModuleRightAddEquiv_tmul_incl_same
    (hS : IsRightMRBModule wt P sOp) (X : Type u₄) (s : S) (x : X) :
    mrbTensorFreeLeftMRBModuleRightAddEquiv hS X
        (MRBTensor.tmul R sOp (freeLeftMRBOp wt P X) s (freeLeftMRBIncl wt P X x)) x = s := by
  change mrbTensorFreeSingletonRightAddEquiv hS
    (mrbTensorDirectSumRightAddEquiv sOp (fun _ : X ↦ freeLeftMRBOp wt P PUnit)
      (MRBTensor.congr (RightMRBEquiv.refl R sOp) (freeLeftMRBModuleEquivDirectSumSingleton wt P X)
        (MRBTensor.tmul R sOp (freeLeftMRBOp wt P X) s (freeLeftMRBIncl wt P X x))) x) = s
  simp

lemma mrbTensorFreeLeftMRBModuleRightAddEquiv_tmul_incl_of_ne
    (hS : IsRightMRBModule wt P sOp) (X : Type u₄) (s : S) {x y : X} (hyx : y ≠ x) :
    mrbTensorFreeLeftMRBModuleRightAddEquiv hS X
        (MRBTensor.tmul R sOp (freeLeftMRBOp wt P X) s (freeLeftMRBIncl wt P X x)) y = 0 := by
  change mrbTensorFreeSingletonRightAddEquiv hS
    (mrbTensorDirectSumRightAddEquiv sOp (fun _ : X ↦ freeLeftMRBOp wt P PUnit)
      (MRBTensor.congr (RightMRBEquiv.refl R sOp) (freeLeftMRBModuleEquivDirectSumSingleton wt P X)
        (MRBTensor.tmul R sOp (freeLeftMRBOp wt P X) s (freeLeftMRBIncl wt P X x))) y) = 0
  simp [mrbTensorDirectSumRightAddEquiv_tmul_inl_of_ne _ _ hyx]
end TensorFree

/-- Every constructed free left $(R, P_\Omega)$-module $M_R(X) / I_X$ is flat. -/
theorem isFlatLeftMRBModule_freeLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    IsFlatLeftMRBModule.{w} wt P (freeLeftMRBOp wt P X) :=
  (freeLeftMRBModuleEquivDirectSumOperatorRing wt P X).symm.isFlatLeftMRBModule
    (IsFlatLeftMRBModule.directSum fun _ ↦ MRBOperatorRing.isFlatLeftMRBModule_barOp wt P)

/-- Every free left $(R, P_\Omega)$-module $(F, p_{\mathrm{op}}, j)$ on $X$ is flat. -/
theorem IsFreeLeftMRBModule.isFlatLeftMRBModule {X : Type u₄} {F : Type u₅}
    [AddCommGroup F] [Module k F] [Module R F] [IsScalarTower k R F]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {pOp : Ω → F →ₗ[k] F} {j : X → F}
    (hF₁ : IsFreeLeftMRBModule.{max u₃ (max (max u₄ u₁) (max u₂ u₃))} wt P pOp j)
    (hF₂ : IsFreeLeftMRBModule.{u₅} wt P pOp j) : IsFlatLeftMRBModule.{w} wt P pOp :=
  (hF₂.leftMRBEquivOfUniv hF₁ (isFreeLeftMRBModule_freeLeftMRBModule wt P X)
    (isFreeLeftMRBModule_freeLeftMRBModule wt P X)).symm.isFlatLeftMRBModule
    (isFlatLeftMRBModule_freeLeftMRBModule wt P X)

/-- Single-universe corollary: any `IsFreeLeftMRBModule.{u₁}` over `Type u₁` carriers is flat. -/
theorem IsFreeLeftMRBModule.isFlatLeftMRBModule_univ
    {k' Ω' R' X' F' : Type u₁} [CommRing k'] [Ring R'] [Algebra k' R']
    [AddCommGroup F'] [Module k' F'] [Module R' F'] [IsScalarTower k' R' F']
    {wt' : Ω' → k'} {P' : Ω' → R' →ₗ[k'] R'} {pOp' : Ω' → F' →ₗ[k'] F'} {j' : X' → F'}
    (hF : IsFreeLeftMRBModule.{u₁} wt' P' pOp' j') : IsFlatLeftMRBModule.{w} wt' P' pOp' :=
  hF.isFlatLeftMRBModule hF
end FreeLeftMRBModulesAreFlat

/-! ### Projective left multiple Rota–Baxter modules as direct summands of free modules -/

section DirectSummandAPI
universe w u₁ u₂ u₃ u₄ u₅
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M : Type u₄} {F : Type u₅}
  [CommRing k] [Ring R] [AddCommGroup M] [Module k M] [Module R M]
  [AddCommGroup F] [Module k F] [Module R F]

variable (R) in
/-- $(M, m_{\mathrm{op}})$ is a direct summand of $(F, f_{\mathrm{op}})$ via $p \circ i =
\mathrm{id}_M$. -/
def IsLeftMRBDirectSummand (mOp : Ω → M →ₗ[k] M) (fOp : Ω → F →ₗ[k] F) : Prop :=
  ∃ (i : LeftMRBHom R mOp fOp) (p : LeftMRBHom R fOp mOp), p.comp i = LeftMRBHom.id R mOp

variable (R) in
lemma isLeftMRBDirectSummand_def (mOp : Ω → M →ₗ[k] M) (fOp : Ω → F →ₗ[k] F) :
    IsLeftMRBDirectSummand R mOp fOp =
      (∃ (i : LeftMRBHom R mOp fOp) (p : LeftMRBHom R fOp mOp),
        p.comp i = LeftMRBHom.id R mOp) := by rfl
variable (R) in
@[simp, grind =] lemma isLeftMRBDirectSummand_iff (mOp : Ω → M →ₗ[k] M) (fOp : Ω → F →ₗ[k] F) :
    IsLeftMRBDirectSummand R mOp fOp ↔
      ∃ (i : LeftMRBHom R mOp fOp) (p : LeftMRBHom R fOp mOp),
        p.comp i = LeftMRBHom.id R mOp := by rfl

/-- Any section $i : M \to F$ satisfying $p \circ i = \mathrm{id}_M$ is injective. -/
theorem injective_of_leftMRBHom_comp_eq_id {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}
    {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) : Function.Injective i :=
  Function.LeftInverse.injective fun m ↦ DFunLike.congr_fun hpi m

/-- Explicit `LeftMRBEquiv` $M \simeq \mathrm{im}(i) \subseteq F$ when $p \circ i = \mathrm{id}_M$.
-/
def rangeLeftMRBEquivOfCompId [Algebra k R] [IsScalarTower k R F]
    {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}
    {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) :
    LeftMRBEquiv R mOp (restrictSubmoduleOp fOp i.range i.isLeftMRBSubmodule_range) where
  toFun m := ⟨i m, ⟨m, rfl⟩⟩
  invFun y := p y.1
  left_inv m := DFunLike.congr_fun hpi m
  right_inv y := by
    obtain ⟨m, hm⟩ := y.2; apply Subtype.ext; change i (p y.1) = y.1
    rw [← show i m = y.1 from hm]; exact congr_arg i (DFunLike.congr_fun hpi m)
  map_add' x y := Subtype.ext (map_add i x y)
  map_smul' r x := Subtype.ext (map_smul i r x)
  map_op' ω m := Subtype.ext (i.map_op ω m)

@[simp, grind =] lemma coe_rangeLeftMRBEquivOfCompId_apply [Algebra k R] [IsScalarTower k R F]
    {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}
    {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) (m : M) :
    (rangeLeftMRBEquivOfCompId hpi m : F) = i m := by rfl
@[simp, grind =] lemma rangeLeftMRBEquivOfCompId_symm_apply [Algebra k R] [IsScalarTower k R F]
    {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}
    {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) (y : i.range) :
    (rangeLeftMRBEquivOfCompId hpi).symm y = p y.1 := by rfl
end DirectSummandAPI

section BinaryDirectSumSplit
universe w u₁ u₂ u₃ u₄ u₅

/-- Two-term carrier family indexed by `Bool` for binary direct sums $M_1 \oplus M_2$. -/
abbrev BinarySumFamily (M₁ M₂ : Type u₄) (b : Bool) : Type u₄ := Bool.rec M₁ M₂ b

/-- Additive group structure on `BinarySumFamily M₁ M₂ b`. -/
@[reducible] instance instAddCommGroupBinarySumFamily {M₁ M₂ : Type u₄}
    [AddCommGroup M₁] [AddCommGroup M₂] : ∀ b : Bool, AddCommGroup (BinarySumFamily M₁ M₂ b)
  | false => inferInstance
  | true => inferInstance

/-- Module structure on `BinarySumFamily M₁ M₂ b`. -/
@[reducible] instance instModuleBinarySumFamily {S : Type*} {M₁ M₂ : Type u₄} [Semiring S]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module S M₁] [Module S M₂] :
    ∀ b : Bool, Module S (BinarySumFamily M₁ M₂ b)
  | false => inferInstance
  | true => inferInstance

/-- Scalar-tower compatibility on `BinarySumFamily M₁ M₂ b`. -/
instance instIsScalarTowerBinarySumFamily {S₁ S₂ : Type*} {M₁ M₂ : Type u₄}
    [SMul S₁ S₂] [Semiring S₁] [Semiring S₂] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module S₁ M₁] [Module S₂ M₁] [IsScalarTower S₁ S₂ M₁]
    [Module S₁ M₂] [Module S₂ M₂] [IsScalarTower S₁ S₂ M₂] :
    ∀ b : Bool, IsScalarTower S₁ S₂ (BinarySumFamily M₁ M₂ b)
  | false => inferInstance
  | true => inferInstance

/-- Binary operator family on `BinarySumFamily M₁ M₂` pairing `mOp₁` and `mOp₂`. -/
abbrev binarySumOp {k : Type u₁} {Ω : Type u₂} {M₁ M₂ : Type u₄} [CommRing k]
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    (mOp₁ : Ω → M₁ →ₗ[k] M₁) (mOp₂ : Ω → M₂ →ₗ[k] M₂) (b : Bool) :
    Ω → BinarySumFamily M₁ M₂ b →ₗ[k] BinarySumFamily M₁ M₂ b :=
  Bool.rec (motive := fun b ↦ Ω → BinarySumFamily M₁ M₂ b →ₗ[k] BinarySumFamily M₁ M₂ b)
    mOp₁ mOp₂ b

section SplitEquiv
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M : Type u₄} {F : Type u₅}
  [CommRing k] [Ring R] [Algebra k R] [AddCommGroup M] [Module k M] [Module R M]
  [AddCommGroup F] [Module k F] [Module R F] [IsScalarTower k R F]
  {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}

private def splitKerProj {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) :
    LeftMRBHom R fOp (restrictSubmoduleOp fOp p.ker p.isLeftMRBSubmodule_ker) where
  toLinearMap := (LeftMRBHom.id R fOp - i.comp p).toLinearMap.codRestrict p.ker fun x ↦ by
    change p (x - i (p x)) = 0
    rw [map_sub, show p (i (p x)) = p x from DFunLike.congr_fun hpi (p x), sub_self]
  map_op' ω x := Subtype.ext ((LeftMRBHom.id R fOp - i.comp p).map_op ω x)

/-- Split decomposition $F \simeq \mathrm{im}(i) \oplus \ker(p)$ when $p \circ i = \mathrm{id}_M$.
-/
noncomputable def splitDirectSumRangeKerEquiv {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) :
    LeftMRBEquiv R fOp (directSumLeftOp
      (binarySumOp (restrictSubmoduleOp fOp i.range i.isLeftMRBSubmodule_range)
        (restrictSubmoduleOp fOp p.ker p.isLeftMRBSubmodule_ker))) :=
  let bOp := binarySumOp (restrictSubmoduleOp fOp i.range i.isLeftMRBSubmodule_range)
    (restrictSubmoduleOp fOp p.ker p.isLeftMRBSubmodule_ker)
  let f₀ := (rangeLeftMRBEquivOfCompId hpi).toLeftMRBHom.comp p
  let f₁ := splitKerProj hpi
  let fwd : LeftMRBHom R fOp (directSumLeftOp bOp) :=
    (directSumInlLeftMRBHom R bOp false).comp f₀ + (directSumInlLeftMRBHom R bOp true).comp f₁
  let bwd : LeftMRBHom R (directSumLeftOp bOp) fOp :=
    directSumToLeftMRBHom fun b ↦ match b with
      | false => subtypeLeftMRBHom fOp i.range i.isLeftMRBSubmodule_range
      | true => subtypeLeftMRBHom fOp p.ker p.isLeftMRBSubmodule_ker
  { toFun := fwd, invFun := bwd, map_add' := map_add fwd, map_smul' := map_smul fwd
    left_inv x := by
      change bwd (directSumInlLeftMRBHom R bOp false (f₀ x) +
        directSumInlLeftMRBHom R bOp true (f₁ x)) = x
      rw [map_add, directSumToLeftMRBHom_inl, directSumToLeftMRBHom_inl]
      exact add_sub_cancel (i (p x)) x
    right_inv z := by
      have hcomp : fwd.comp bwd = LeftMRBHom.id R (directSumLeftOp bOp) :=
        directSum_leftMRBHom_ext fun b ↦ by
          cases b
          · refine LeftMRBHom.ext fun u ↦ ?_; obtain ⟨m, hm⟩ := u.2
            have hip : i (p u.1) = u.1 := by
              rw [← show i m = u.1 from hm]; exact congr_arg i (DFunLike.congr_fun hpi m)
            have hu0 : f₀ u.1 = u := Subtype.ext hip
            have hu1 : f₁ u.1 = 0 := Subtype.ext (sub_eq_zero.mpr hip.symm)
            let z₀ := directSumInlLeftMRBHom R bOp false u
            change directSumInlLeftMRBHom R bOp false (f₀ (bwd z₀)) +
              directSumInlLeftMRBHom R bOp true (f₁ (bwd z₀)) = z₀
            rw [directSumToLeftMRBHom_inl, subtypeLeftMRBHom_apply, hu0, hu1, map_zero, add_zero]
          · refine LeftMRBHom.ext fun v ↦ ?_; have hv : p v.1 = 0 := v.2
            have hv0 : f₀ v.1 = 0 := Subtype.ext (by change i (p v.1) = 0; rw [hv, map_zero])
            have hv1 : f₁ v.1 = v := Subtype.ext (by
              change v.1 - i (p v.1) = v.1; rw [hv, map_zero, sub_zero])
            let z₁ := directSumInlLeftMRBHom R bOp true v
            change directSumInlLeftMRBHom R bOp false (f₀ (bwd z₁)) +
              directSumInlLeftMRBHom R bOp true (f₁ (bwd z₁)) = z₁
            rw [directSumToLeftMRBHom_inl, subtypeLeftMRBHom_apply, hv0, hv1, map_zero, zero_add]
      exact DFunLike.congr_fun hcomp z
    map_op' := fwd.map_op }

/-- Every direct summand of a flat left $(R, P_\Omega)$-module is flat. -/
theorem IsLeftMRBDirectSummand.isFlatLeftMRBModule [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hSummand : IsLeftMRBDirectSummand R mOp fOp) (hF : IsFlatLeftMRBModule.{w} wt P fOp) :
    IsFlatLeftMRBModule.{w} wt P mOp := by
  obtain ⟨i, p, hpi⟩ := hSummand
  have hDir := (splitDirectSumRangeKerEquiv hpi).isFlatLeftMRBModule hF
  exact (rangeLeftMRBEquivOfCompId hpi).symm.isFlatLeftMRBModule
    ((isFlatLeftMRBModule_directSum_iff wt P _).mp hDir false)
end SplitEquiv

/-- Split decomposition $F \simeq M \oplus \ker(p)$ when $M$ and $F$ lie in the same universe. -/
noncomputable def splitDirectSumEquiv {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M F : Type u₄}
    [CommRing k] [Ring R] [Algebra k R] [AddCommGroup M] [Module k M] [Module R M]
    [AddCommGroup F] [Module k F] [Module R F] [IsScalarTower k R F]
    {mOp : Ω → M →ₗ[k] M} {fOp : Ω → F →ₗ[k] F}
    {i : LeftMRBHom R mOp fOp} {p : LeftMRBHom R fOp mOp}
    (hpi : p.comp i = LeftMRBHom.id R mOp) :
    LeftMRBEquiv R fOp (directSumLeftOp
      (binarySumOp mOp (restrictSubmoduleOp fOp p.ker p.isLeftMRBSubmodule_ker))) :=
  (splitDirectSumRangeKerEquiv hpi).trans
    (directSumCongrLeftMRBEquiv fun b ↦ match b with
      | false => (rangeLeftMRBEquivOfCompId hpi).symm
      | true => LeftMRBEquiv.refl R (restrictSubmoduleOp fOp p.ker p.isLeftMRBSubmodule_ker))
end BinaryDirectSumSplit

section ProjectiveToFlat
universe w u₁ u₂ u₃ u₄
variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

section PolyProjective
variable {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}

/-- Every projective left $(R, P_\Omega)$-module admits an injective section of its free counit. -/
theorem IsProjectiveLeftMRBModule.exists_section_freeLeftMRBCounit
    (hM : IsProjectiveLeftMRBModule.{max u₁ (max u₂ (max u₃ u₄))} wt P mOp) :
    ∃ ψ : LeftMRBHom R mOp (freeLeftMRBOp wt P M),
      (freeLeftMRBCounit hM.isLeftMRBModule).comp ψ = LeftMRBHom.id R mOp ∧
        Function.Injective ψ := by
  let eU := uliftLeftMRBEquiv.{max u₁ (max u₂ u₃)} R mOp
  let θ := eU.toLeftMRBHom.comp (freeLeftMRBCounit hM.isLeftMRBModule)
  have hθ := eU.toLinearEquiv.surjective.comp (freeLeftMRBCounit_surjective hM.isLeftMRBModule)
  obtain ⟨ψ, hψ⟩ := hM.2 (isLeftMRBModule_freeLeftMRBModule wt P M) hM.isLeftMRBModule.ulift
    θ hθ eU.toLeftMRBHom
  have hcomp : (freeLeftMRBCounit hM.isLeftMRBModule).comp ψ = LeftMRBHom.id R mOp := by
    ext m; exact eU.toLinearEquiv.injective (DFunLike.congr_fun hψ m)
  exact ⟨ψ, hcomp, injective_of_leftMRBHom_comp_eq_id hcomp⟩

/-- Every projective left $(R, P_\Omega)$-module is a direct summand of $M_R(M) / I_M$. -/
theorem IsProjectiveLeftMRBModule.isLeftMRBDirectSummand_freeLeftMRBModule
    (hM : IsProjectiveLeftMRBModule.{max u₁ (max u₂ (max u₃ u₄))} wt P mOp) :
    IsLeftMRBDirectSummand R mOp (freeLeftMRBOp wt P M) := by
  obtain ⟨ψ, hψ, _⟩ := hM.exists_section_freeLeftMRBCounit
  exact ⟨ψ, freeLeftMRBCounit hM.isLeftMRBModule, hψ⟩

/-- Explicit splitting $M_R(M) / I_M \simeq \mathrm{im}(\psi) \oplus \ker(\varphi)$ for projective
$(M, \mathfrak{m}_\Omega)$ across arbitrary universes. -/
theorem IsProjectiveLeftMRBModule.exists_directSum_range_ker_freeLeftMRBModule_equiv
    (hM : IsProjectiveLeftMRBModule.{max u₁ (max u₂ (max u₃ u₄))} wt P mOp) :
    ∃ ψ : LeftMRBHom R mOp (freeLeftMRBOp wt P M),
      (freeLeftMRBCounit hM.isLeftMRBModule).comp ψ = LeftMRBHom.id R mOp ∧
        Function.Injective ψ ∧
        Nonempty (LeftMRBEquiv R (freeLeftMRBOp wt P M)
          (directSumLeftOp (binarySumOp
            (restrictSubmoduleOp (freeLeftMRBOp wt P M) ψ.range ψ.isLeftMRBSubmodule_range)
            (restrictSubmoduleOp (freeLeftMRBOp wt P M) (freeLeftMRBCounit hM.isLeftMRBModule).ker
              (freeLeftMRBCounit hM.isLeftMRBModule).isLeftMRBSubmodule_ker)))) := by
  obtain ⟨ψ, hψ, hinj⟩ := hM.exists_section_freeLeftMRBCounit
  exact ⟨ψ, hψ, hinj, ⟨splitDirectSumRangeKerEquiv hψ⟩⟩

/-- Every projective left $(R, P_\Omega)$-module is flat in every test universe `w`. -/
theorem IsProjectiveLeftMRBModule.isFlatLeftMRBModule
    (hM : IsProjectiveLeftMRBModule.{max u₁ (max u₂ (max u₃ u₄))} wt P mOp) :
    IsFlatLeftMRBModule.{w} wt P mOp :=
  hM.isLeftMRBDirectSummand_freeLeftMRBModule.isFlatLeftMRBModule
    (isFlatLeftMRBModule_freeLeftMRBModule wt P M)

/-- Sufficient flat objects: every left $(R, P_\Omega)$-module is a quotient of a flat one. -/
theorem IsLeftMRBModule.exists_flat_surjective (hM : IsLeftMRBModule wt P mOp) :
    ∃ (F : Type (max u₃ (max (max u₄ u₁) (max u₂ u₃)))) (_ : AddCommGroup F) (_ : Module k F)
      (_ : Module R F) (_ : IsScalarTower k R F) (fOp : Ω → F →ₗ[k] F),
      IsFlatLeftMRBModule.{w} wt P fOp ∧
        ∃ π : LeftMRBHom R fOp mOp, Function.Surjective π := by
  obtain ⟨F, instA, instK, instR, instT, fOp, hProj, π, hπ⟩ :=
    hM.exists_projective_surjective.{max u₁ (max u₂ (max u₃ u₄))}
  exact ⟨F, instA, instK, instR, instT, fOp, hProj.isFlatLeftMRBModule, π, hπ⟩
end PolyProjective

/-- Direct-sum decomposition $M_R(M) / I_M \simeq M \oplus \ker(\varphi)$ in a common universe. -/
theorem IsProjectiveLeftMRBModule.exists_directSum_freeLeftMRBModule_equiv
    {k' Ω' R' M' : Type u₁} [CommRing k'] [Ring R'] [Algebra k' R']
    [AddCommGroup M'] [Module k' M'] [Module R' M'] [IsScalarTower k' R' M']
    {wt' : Ω' → k'} {P' : Ω' → R' →ₗ[k'] R'} {mOp' : Ω' → M' →ₗ[k'] M'}
    (hM : IsProjectiveLeftMRBModule.{u₁} wt' P' mOp') :
    Nonempty (LeftMRBEquiv R' (freeLeftMRBOp wt' P' M')
      (directSumLeftOp (binarySumOp mOp'
        (restrictSubmoduleOp (freeLeftMRBOp wt' P' M')
          (freeLeftMRBCounit hM.isLeftMRBModule).ker
          (freeLeftMRBCounit hM.isLeftMRBModule).isLeftMRBSubmodule_ker)))) := by
  obtain ⟨_, hψ, _⟩ := hM.exists_section_freeLeftMRBCounit
  exact ⟨splitDirectSumEquiv hψ⟩

/-- Categorical sufficient flat objects in `LeftMRBModCat.{u₁} k' wt' P'`. -/
theorem LeftMRBModCat.exists_flat_epi {k' Ω' R' : Type u₁} [CommRing k'] [Ring R'] [Algebra k' R']
    {wt' : Ω' → k'} {P' : Ω' → R' →ₗ[k'] R'} (X : LeftMRBModCat.{u₁} k' wt' P') :
    ∃ (F : LeftMRBModCat.{u₁} k' wt' P') (π : F ⟶ X),
      Epi π ∧ IsFlatLeftMRBModule.{w} wt' P' F.op := by
  let F : LeftMRBModCat.{u₁} k' wt' P' :=
    LeftMRBModCat.of (freeLeftMRBOp wt' P' X.carrier)
      (isLeftMRBModule_freeLeftMRBModule wt' P' X.carrier)
  let π : F ⟶ X := freeLeftMRBCounit X.isLeftMRB
  exact ⟨F, π, (LeftMRBModCat.epi_iff_surjective π).mpr
    (freeLeftMRBCounit_surjective X.isLeftMRB),
    (isProjectiveLeftMRBModule_freeLeftMRBModule.{u₁} wt' P' X.carrier).isFlatLeftMRBModule⟩
end ProjectiveToFlat

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section Benchmarks

/-- The operator ring over $(M_2(\mathbb{Z}) \times M_2(\mathbb{Z}), \mathrm{benchmarkOp1})$ is a
flat left multiple Rota–Baxter module. -/
theorem benchmark_isFlatLeftMRBModule_barOp :
    IsFlatLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1) :=
  MRBOperatorRing.isFlatLeftMRBModule_barOp benchmarkWeight1 benchmarkOp1

/-- Free left multiple Rota–Baxter module on `Bool` over `benchmarkOp1` is flat. -/
theorem benchmark_isFlatLeftMRBModule_free :
    IsFlatLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 Bool) :=
  isFlatLeftMRBModule_freeLeftMRBModule benchmarkWeight1 benchmarkOp1 Bool

/-- Direct sum of two copies of `MRBOperatorRing` over `benchmarkOp1` is flat. -/
theorem benchmark_isFlatLeftMRBModule_directSum :
    IsFlatLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (directSumLeftOp fun _ : Fin 2 ↦ MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1) :=
  IsFlatLeftMRBModule.directSum fun _ ↦ benchmark_isFlatLeftMRBModule_barOp

/-- Direct sum of two copies of `MRBOperatorRing` over `benchmarkOp1` is projective, a direct
summand of a free left multiple Rota–Baxter module, and flat. -/
theorem benchmark_isProjective_and_flat_directSum :
    IsProjectiveLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (directSumLeftOp fun _ : Bool ↦ MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1) ∧
    IsLeftMRBDirectSummand (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)
      (directSumLeftOp fun _ : Bool ↦ MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1)
      (freeLeftMRBOp benchmarkWeight1 benchmarkOp1
        (⨁ _ : Bool, MRBOperatorRing benchmarkWeight1 benchmarkOp1)) ∧
    IsFlatLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (directSumLeftOp fun _ : Bool ↦ MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1) := by
  have hProj := (isFreeLeftMRBModule_directSum_barOp benchmarkWeight1 benchmarkOp1
    Bool).isProjectiveLeftMRBModule
  exact ⟨hProj, hProj.isLeftMRBDirectSummand_freeLeftMRBModule, hProj.isFlatLeftMRBModule⟩

/-- Non-degeneracy of `FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 Bool`. -/
theorem benchmark_nontrivial_freeLeftMRBModule :
    Nontrivial (FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 Bool) := by
  let ψ := freeLeftMRBLift (MRBOperatorRing.isLeftMRBModule_barOp benchmarkWeight1 benchmarkOp1)
    (fun _ : Bool ↦ (1 : MRBOperatorRing benchmarkWeight1 benchmarkOp1))
  refine ⟨0, freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 Bool false, fun h ↦ ?_⟩
  have h1 : (0 : MRBOperatorRing benchmarkWeight1 benchmarkOp1) = 1 := by
    simpa only [map_zero, ψ, freeLeftMRBLift_incl] using congr_arg ψ h
  exact zero_ne_one h1

/-- Distinctness of the operators `false` and `true` on `FreeLeftMRBModule ... Bool`. -/
theorem benchmark_freeLeftMRBOp_false_ne_true :
    freeLeftMRBOp benchmarkWeight1 benchmarkOp1 Bool false ≠
      freeLeftMRBOp benchmarkWeight1 benchmarkOp1 Bool true := by
  intro h
  let ψ := freeLeftMRBLift (MRBOperatorRing.isLeftMRBModule_barOp benchmarkWeight1 benchmarkOp1)
    (fun _ : Bool ↦ (1 : MRBOperatorRing benchmarkWeight1 benchmarkOp1))
  let x := freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 Bool false
  have hψ : ψ (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 Bool false x) =
      ψ (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 Bool true x) := by rw [h]
  rw [ψ.map_op, ψ.map_op] at hψ
  simp only [ψ, x, freeLeftMRBLift_incl, MRBOperatorRing.barOp_apply, mul_one] at hψ
  exact benchmarkOperatorRing_qVar_false_ne_true hψ

end Benchmarks

end Papers.arxiv_2504_16643

end
