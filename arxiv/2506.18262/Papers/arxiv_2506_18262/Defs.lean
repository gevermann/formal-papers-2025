module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.InducedModule
public import PaperLib.Algebra.Lie.WittAlgebra.Formal
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Smooth Witt Modules, Continuous Formal Witt Modules, and Height

This module formalizes the foundational definitions and preliminary results from Sections 2 and 3
of `arXiv:2506.18262` (`smooth-module-over-Witt-algebra-1-23.tex`)
under standard Lean axioms:

* Smooth modules over the polynomial Witt Lie algebra `W_σ(R)` (`IsSmoothWittModule`) and over its
  non-negative subalgebra `𝔤_{≥ 0}` (`IsSmoothWittGeZeroModule`).
* Continuous modules over the formal Witt Lie algebra `𝒲_σ(R)` (`IsContinuousFormalWittModule`).
* Weight modules (`IsWittWeightModule`), highest-weight vectors (`IsWittHighestWeightVector`), and
  highest-weight modules (`IsWittHighestWeightModule`) over `W_σ(R)`.
* Annihilator `𝔤_{≥ 0}`-submodules `V^{(r)}` (`wittAnnSubmodule`, `wittGeZeroAnnSubmodule`),
  their monotonicity, and their `𝔤_{≥ 0}`-invariance.
* Height `ℓ_V` (`wittHeight`, `wittGeZeroHeight`), homogeneous smooth `𝔤_{≥ 0}`-modules
  (`IsHomogeneousSmoothModule`), and the height lower bound `ℓ_V ≥ 1` for nontrivial irreducible
  smooth `W_σ(K)`-modules over a characteristic-zero field `K`
  (`one_le_wittHeight_of_isIrreducible_not_isTrivial`).

## Main declarations

* `Papers.arxiv_2506_18262.IsSmoothWittModule`,
  `Papers.arxiv_2506_18262.IsSmoothWittGeZeroModule`,
  `Papers.arxiv_2506_18262.IsContinuousFormalWittModule`
* `Papers.arxiv_2506_18262.IsWittHighestWeightVector`,
  `Papers.arxiv_2506_18262.IsWittWeightModule`,
  `Papers.arxiv_2506_18262.IsWittHighestWeightModule`
* `Papers.arxiv_2506_18262.wittAnnSubmodule`,
  `Papers.arxiv_2506_18262.wittGeZeroAnnSubmodule`
* `Papers.arxiv_2506_18262.wittHeight`,
  `Papers.arxiv_2506_18262.wittGeZeroHeight`,
  `Papers.arxiv_2506_18262.IsHomogeneousSmoothModule`
* `Papers.arxiv_2506_18262.one_le_wittHeight_of_isIrreducible_not_isTrivial`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 2, Definition (L199–202): `IsSmoothWittModule`, `IsSmoothWittGeZeroModule`.
* Section 2, Definition (L213–218): `IsContinuousFormalWittModule`.
* Section 3, Definition (L266–269): `IsWittWeightModule`.
* Section 3, Definition (L271–280): `IsWittHighestWeightVector`, `IsWittHighestWeightModule`.
* Section 3, Proposition `\label{G-0-module}` (L295–298): `wittAnnSubmodule`,
  `wittGeZeroAnnSubmodule`.
* Section 3, height and homogeneity definitions (L291–293): `wittHeight`, `wittGeZeroHeight`,
  `IsHomogeneousSmoothModule`.
* Section 3, Proposition `\label{Property-Prop}` (L309–312):
  `one_le_wittHeight_of_isIrreducible_not_isTrivial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Section 2: Smooth `W_σ(R)`-modules, `𝔤_{≥ 0}`-modules, and continuous `𝒲_σ(R)`-modules -/

section SmoothWittModule

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

/-- A module `V` over the polynomial Witt Lie algebra `W_σ(R)` is *smooth* if every vector
`v : V` is annihilated by all homogeneous pieces `wittPiece R σ i` for sufficiently large `i`. -/
class IsSmoothWittModule : Prop where
  /-- Every vector `v : V` is annihilated by `wittPiece R σ i` for all `i ≥ N`. -/
  exists_wittPiece_lie_eq_zero :
    ∀ v : V, ∃ N : ℕ, ∀ (i : ℤ), (N : ℤ) ≤ i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0

@[simp, grind =]
theorem isSmoothWittModule_iff :
    IsSmoothWittModule R σ V ↔
      ∀ v : V, ∃ N : ℕ, ∀ (i : ℤ), (N : ℤ) ≤ i → ∀ x ∈ wittPiece R σ i, ⁅x, v⁆ = 0 :=
  ⟨fun h ↦ h.exists_wittPiece_lie_eq_zero, fun h ↦ ⟨h⟩⟩

/-- For finite `σ`, smoothness of a `W_σ(R)`-module is equivalent to every vector being annihilated
by some filtration subalgebra `wittGe R σ N`. -/
theorem isSmoothWittModule_iff_wittGe [Finite σ] :
    IsSmoothWittModule R σ V ↔
      ∀ v : V, ∃ N : ℕ, ∀ x ∈ wittGe R σ (N : ℤ), ⁅x, v⁆ = 0 := by
  rw [isSmoothWittModule_iff]
  constructor
  · intro h v
    obtain ⟨N, hN⟩ := h v
    refine ⟨N, fun x hx ↦ ?_⟩
    have hx' : x ∈ ⨆ (k : ℤ) (_ : (N : ℤ) ≤ k), wittPiece R σ k := by
      rwa [← wittGe_eq_iSup_wittPiece R σ (N : ℤ)]
    refine Submodule.iSup_induction (p := fun k : ℤ ↦ ⨆ (_ : (N : ℤ) ≤ k), wittPiece R σ k)
      (motive := fun y ↦ ⁅y, v⁆ = 0) hx' (fun k y hy ↦ ?_) (zero_lie v) (fun y z hy hz ↦ by
        rw [add_lie, hy, hz, add_zero])
    refine Submodule.iSup_induction (p := fun (_ : (N : ℤ) ≤ k) ↦ wittPiece R σ k)
      (motive := fun y ↦ ⁅y, v⁆ = 0) hy (fun hk y hy' ↦ hN k hk y hy') (zero_lie v)
      (fun y z hy hz ↦ by rw [add_lie, hy, hz, add_zero])
  · intro h v
    obtain ⟨N, hN⟩ := h v
    exact ⟨N, fun i hi x hx ↦ hN x (wittPiece_le_wittGe R σ hi hx)⟩

/-- In a smooth `W_σ(R)`-module with finite `σ`, every vector is annihilated by `wittGe R σ N`
for some `N : ℕ`. -/
theorem exists_wittGe_lie_eq_zero [Finite σ] [IsSmoothWittModule R σ V] (v : V) :
    ∃ N : ℕ, ∀ x ∈ wittGe R σ (N : ℤ), ⁅x, v⁆ = 0 :=
  (isSmoothWittModule_iff_wittGe R σ V).mp inferInstance v

variable {R σ V}

/-- Every trivial `W_σ(R)`-module is smooth. -/
instance instIsSmoothWittModuleOfIsTrivial
    [LieModule.IsTrivial (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V] :
    IsSmoothWittModule R σ V where
  exists_wittPiece_lie_eq_zero v := ⟨0, fun _ _ x _ ↦ trivial_lie_zero _ V x v⟩

variable [Module R V]

/-- Every Lie submodule of a smooth `W_σ(R)`-module is smooth. -/
instance instIsSmoothWittModuleLieSubmodule [IsSmoothWittModule R σ V]
    (N : LieSubmodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V) :
    IsSmoothWittModule R σ N where
  exists_wittPiece_lie_eq_zero v := by
    obtain ⟨M, hM⟩ := IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) v.1
    exact ⟨M, fun i hi x hx ↦ Subtype.ext (hM i hi x hx)⟩

/-- Smoothness transfers along a surjective `W_σ(R)`-module homomorphism. -/
theorem isSmoothWittModule_of_surjective {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) W]
    [IsSmoothWittModule R σ V]
    (f : V →ₗ⁅R,Derivation R (MvPolynomial σ R) (MvPolynomial σ R)⁆ W)
    (hf : Function.Surjective f) :
    IsSmoothWittModule R σ W where
  exists_wittPiece_lie_eq_zero w := by
    obtain ⟨v, rfl⟩ := hf w
    obtain ⟨N, hN⟩ := IsSmoothWittModule.exists_wittPiece_lie_eq_zero (R := R) (σ := σ) v
    exact ⟨N, fun i hi x hx ↦ by rw [← f.map_lie, hN i hi x hx, map_zero]⟩

/-- Every quotient of a smooth `W_σ(R)`-module by a Lie submodule is smooth. -/
instance instIsSmoothWittModuleQuotient
    [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
    [IsSmoothWittModule R σ V]
    (N : LieSubmodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V) :
    IsSmoothWittModule R σ (V ⧸ N) :=
  isSmoothWittModule_of_surjective (LieSubmodule.Quotient.mk' N)
    (LieSubmodule.Quotient.surjective_mk' N)

/-- Smoothness of `W_σ(R)`-modules is invariant under `W_σ(R)`-module equivalences. -/
theorem isSmoothWittModule_congr {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) W]
    (e : V ≃ₗ⁅R,Derivation R (MvPolynomial σ R) (MvPolynomial σ R)⁆ W) :
    IsSmoothWittModule R σ V ↔ IsSmoothWittModule R σ W :=
  ⟨fun _ ↦ isSmoothWittModule_of_surjective (e : V →ₗ⁅R,_⁆ W) e.surjective,
    fun _ ↦ isSmoothWittModule_of_surjective (e.symm : W →ₗ⁅R,_⁆ V) e.symm.surjective⟩

end SmoothWittModule

section SmoothWittGeZeroModule

variable (R : Type*) (σ : Type*) (E : Type*) [CommRing R] [AddCommGroup E]
  [LieRingModule (wittGe R σ 0) E]

/-- A `𝔤_{≥ 0}`-module `E` is *smooth* if every vector `e : E` is annihilated by some ideal
`wittGeIdeal R σ N`. -/
class IsSmoothWittGeZeroModule : Prop where
  /-- Every vector `e : E` is annihilated by `wittGeIdeal R σ N` for some `N : ℕ`. -/
  exists_wittGeIdeal_lie_eq_zero :
    ∀ e : E, ∃ N : ℕ, ∀ x ∈ wittGeIdeal R σ N, ⁅x, e⁆ = 0

@[simp, grind =]
theorem isSmoothWittGeZeroModule_iff :
    IsSmoothWittGeZeroModule R σ E ↔
      ∀ e : E, ∃ N : ℕ, ∀ x ∈ wittGeIdeal R σ N, ⁅x, e⁆ = 0 :=
  ⟨fun h ↦ h.exists_wittGeIdeal_lie_eq_zero, fun h ↦ ⟨h⟩⟩

/-- For finite `σ`, a `𝔤_{≥ 0}`-module is smooth iff every vector is annihilated by all
homogeneous pieces `wittPiece R σ i` with `i ≥ N` (viewed inside `𝔤_{≥ 0}`). -/
theorem isSmoothWittGeZeroModule_iff_wittPiece [Finite σ] :
    IsSmoothWittGeZeroModule R σ E ↔
      ∀ e : E, ∃ N : ℕ, ∀ (i : ℤ), (N : ℤ) ≤ i →
        ∀ (x : wittGe R σ 0), (x : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈
          wittPiece R σ i → ⁅x, e⁆ = 0 := by
  rw [isSmoothWittGeZeroModule_iff]
  constructor
  · intro h e
    obtain ⟨N, hN⟩ := h e
    exact ⟨N, fun i hi x hx ↦ hN x ((mem_wittGeIdeal_iff R σ).mpr (wittPiece_le_wittGe R σ hi hx))⟩
  · intro h e
    obtain ⟨N, hN⟩ := h e
    refine ⟨N, fun x hx ↦ ?_⟩
    have hx' : (x : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈
        ⨆ (k : ℤ) (_ : (N : ℤ) ≤ k), wittPiece R σ k := by
      rwa [← wittGe_eq_iSup_wittPiece R σ (N : ℤ)]
    have hact : ∃ h0 : (x : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ∈ wittGe R σ 0,
        ⁅(⟨x.1, h0⟩ : wittGe R σ 0), e⁆ = 0 := by
      refine Submodule.iSup_induction (p := fun k : ℤ ↦ ⨆ (_ : (N : ℤ) ≤ k), wittPiece R σ k)
        (motive := fun D ↦ ∃ hD : D ∈ wittGe R σ 0, ⁅(⟨D, hD⟩ : wittGe R σ 0), e⁆ = 0) hx'
        (fun k y hy ↦ ?_) ⟨(wittGe R σ 0).zero_mem, zero_lie e⟩ ?_
      · refine Submodule.iSup_induction (p := fun (_ : (N : ℤ) ≤ k) ↦ wittPiece R σ k)
          (motive := fun D ↦ ∃ hD : D ∈ wittGe R σ 0, ⁅(⟨D, hD⟩ : wittGe R σ 0), e⁆ = 0) hy
          (fun hk y hy' ↦ ⟨wittPiece_le_wittGe R σ (by omega) hy', hN k hk ⟨y, _⟩ hy'⟩)
          ⟨(wittGe R σ 0).zero_mem, zero_lie e⟩ ?_
        rintro y z ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
        exact ⟨(wittGe R σ 0).add_mem hy0 hz0,
          (add_lie (⟨y, hy0⟩ : wittGe R σ 0) ⟨z, hz0⟩ e).trans (by rw [hy1, hz1, add_zero])⟩
      · rintro y z ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
        exact ⟨(wittGe R σ 0).add_mem hy0 hz0,
          (add_lie (⟨y, hy0⟩ : wittGe R σ 0) ⟨z, hz0⟩ e).trans (by rw [hy1, hz1, add_zero])⟩
    obtain ⟨_, hval⟩ := hact
    exact hval

variable {R σ E}

/-- Restricting a smooth `W_σ(R)`-module to `𝔤_{≥ 0}` produces a smooth `𝔤_{≥ 0}`-module. -/
theorem isSmoothWittGeZeroModule_of_smooth [Finite σ] {V : Type*} [AddCommGroup V]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
    [IsSmoothWittModule R σ V] :
    IsSmoothWittGeZeroModule R σ V where
  exists_wittGeIdeal_lie_eq_zero v := by
    obtain ⟨N, hN⟩ := exists_wittGe_lie_eq_zero R σ V v
    exact ⟨N, fun x hx ↦ hN x.1 hx⟩

variable [Module R E]

/-- Every `𝔤_{≥ 0}`-Lie submodule of a smooth `𝔤_{≥ 0}`-module is smooth. -/
instance instIsSmoothWittGeZeroModuleLieSubmodule [IsSmoothWittGeZeroModule R σ E]
    (N : LieSubmodule R (wittGe R σ 0) E) :
    IsSmoothWittGeZeroModule R σ N where
  exists_wittGeIdeal_lie_eq_zero v := by
    obtain ⟨M, hM⟩ := IsSmoothWittGeZeroModule.exists_wittGeIdeal_lie_eq_zero (R := R) (σ := σ) v.1
    exact ⟨M, fun x hx ↦ Subtype.ext (hM x hx)⟩

/-- Smoothness of `𝔤_{≥ 0}`-modules transfers along surjective `𝔤_{≥ 0}`-module homomorphisms. -/
theorem isSmoothWittGeZeroModule_of_surjective {F : Type*} [AddCommGroup F] [Module R F]
    [LieRingModule (wittGe R σ 0) F] [IsSmoothWittGeZeroModule R σ E]
    (f : E →ₗ⁅R,wittGe R σ 0⁆ F) (hf : Function.Surjective f) :
    IsSmoothWittGeZeroModule R σ F where
  exists_wittGeIdeal_lie_eq_zero w := by
    obtain ⟨e, rfl⟩ := hf w
    obtain ⟨N, hN⟩ := IsSmoothWittGeZeroModule.exists_wittGeIdeal_lie_eq_zero (R := R) (σ := σ) e
    exact ⟨N, fun x hx ↦ by rw [← f.map_lie, hN x hx, map_zero]⟩

/-- Every quotient of a smooth `𝔤_{≥ 0}`-module by a Lie submodule is smooth. -/
instance instIsSmoothWittGeZeroModuleQuotient [LieModule R (wittGe R σ 0) E]
    [IsSmoothWittGeZeroModule R σ E] (N : LieSubmodule R (wittGe R σ 0) E) :
    IsSmoothWittGeZeroModule R σ (E ⧸ N) :=
  isSmoothWittGeZeroModule_of_surjective (LieSubmodule.Quotient.mk' N)
    (LieSubmodule.Quotient.surjective_mk' N)

/-- Smoothness of `𝔤_{≥ 0}`-modules is invariant under `𝔤_{≥ 0}`-module equivalences. -/
theorem isSmoothWittGeZeroModule_congr {F : Type*} [AddCommGroup F] [Module R F]
    [LieRingModule (wittGe R σ 0) F] (e : E ≃ₗ⁅R,wittGe R σ 0⁆ F) :
    IsSmoothWittGeZeroModule R σ E ↔ IsSmoothWittGeZeroModule R σ F :=
  ⟨fun _ ↦ isSmoothWittGeZeroModule_of_surjective (e : E →ₗ⁅R,_⁆ F) e.surjective,
    fun _ ↦ isSmoothWittGeZeroModule_of_surjective (e.symm : F →ₗ⁅R,_⁆ E) e.symm.surjective⟩

end SmoothWittGeZeroModule

section ContinuousFormalWittModule

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Finite σ] [AddCommGroup V]
  [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V]

/-- A module `V` over the formal Witt Lie algebra `𝒲_σ(R)` is *continuous* if every vector
`v : V` is annihilated by some positive-level filtration subalgebra
`MvPowerSeries.formalWittFiltration R σ k` (`0 < k`). -/
class IsContinuousFormalWittModule : Prop where
  /-- Every vector `v : V` is annihilated by `formalWittFiltration R σ k` for some `0 < k`. -/
  exists_formalWittFiltration_lie_eq_zero :
    ∀ v : V, ∃ k : ℕ, 0 < k ∧ ∀ D ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ), ⁅D, v⁆ = 0

@[simp, grind =]
theorem isContinuousFormalWittModule_iff :
    IsContinuousFormalWittModule R σ V ↔
      ∀ v : V, ∃ k : ℕ, 0 < k ∧
        ∀ D ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ), ⁅D, v⁆ = 0 :=
  ⟨fun h ↦ h.exists_formalWittFiltration_lie_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Continuity of a `𝒲_σ(R)`-module is equivalent to every vector being annihilated by
`formalWittFiltration R σ k` for some `k : ℕ` (without requiring `0 < k`). -/
theorem isContinuousFormalWittModule_iff_exists_nat :
    IsContinuousFormalWittModule R σ V ↔
      ∀ v : V, ∃ k : ℕ, ∀ D ∈ MvPowerSeries.formalWittFiltration R σ (k : ℤ), ⁅D, v⁆ = 0 := by
  rw [isContinuousFormalWittModule_iff]
  constructor
  · intro h v
    obtain ⟨k, _, hk⟩ := h v
    exact ⟨k, hk⟩
  · intro h v
    obtain ⟨k, hk⟩ := h v
    refine ⟨k + 1, Nat.succ_pos k, fun D hD ↦ hk D ?_⟩
    exact MvPowerSeries.formalWittFiltration_antitone R σ (by omega : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
      hD

variable {R σ V}

/-- Every trivial `𝒲_σ(R)`-module is continuous. -/
instance instIsContinuousFormalWittModuleOfIsTrivial
    [LieModule.IsTrivial (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V] :
    IsContinuousFormalWittModule R σ V where
  exists_formalWittFiltration_lie_eq_zero v := ⟨1, one_pos, fun D _ ↦ trivial_lie_zero _ V D v⟩

variable [Module R V]

/-- Every Lie submodule of a continuous `𝒲_σ(R)`-module is continuous. -/
instance instIsContinuousFormalWittModuleLieSubmodule [IsContinuousFormalWittModule R σ V]
    (N : LieSubmodule R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) V) :
    IsContinuousFormalWittModule R σ N where
  exists_formalWittFiltration_lie_eq_zero v := by
    obtain ⟨k, hkpos, hk⟩ :=
      IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero (R := R) (σ := σ) v.1
    exact ⟨k, hkpos, fun D hD ↦ Subtype.ext (hk D hD)⟩

/-- Continuity transfers along a surjective `𝒲_σ(R)`-module homomorphism. -/
theorem isContinuousFormalWittModule_of_surjective {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) W]
    [IsContinuousFormalWittModule R σ V]
    (f : V →ₗ⁅R,Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)⁆ W)
    (hf : Function.Surjective f) :
    IsContinuousFormalWittModule R σ W where
  exists_formalWittFiltration_lie_eq_zero w := by
    obtain ⟨v, rfl⟩ := hf w
    obtain ⟨k, hkpos, hk⟩ :=
      IsContinuousFormalWittModule.exists_formalWittFiltration_lie_eq_zero (R := R) (σ := σ) v
    exact ⟨k, hkpos, fun D hD ↦ by rw [← f.map_lie, hk D hD, map_zero]⟩

/-- Continuity of `𝒲_σ(R)`-modules is invariant under `𝒲_σ(R)`-module equivalences. -/
theorem isContinuousFormalWittModule_congr {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) W]
    (e : V ≃ₗ⁅R,Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)⁆ W) :
    IsContinuousFormalWittModule R σ V ↔ IsContinuousFormalWittModule R σ W :=
  ⟨fun _ ↦ isContinuousFormalWittModule_of_surjective (e : V →ₗ⁅R,_⁆ W) e.surjective,
    fun _ ↦ isContinuousFormalWittModule_of_surjective (e.symm : W →ₗ⁅R,_⁆ V) e.symm.surjective⟩

end ContinuousFormalWittModule

/-! ## Section 3: Weight modules, annihilator submodules, height, and homogeneity -/

section HighestWeightVector

variable (R : Type*) (σ : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

/-- A vector `u : V` is a *highest weight vector* of weight `μ : σ → R` for `W_σ(R)` if `u ≠ 0`,
`t_i ∂_i` acts on `u` by `μ i`, `wittGe R σ 1` annihilates `u`, and `u` generates `V` as a
`W_σ(R)`-module. -/
def IsWittHighestWeightVector (μ : σ → R) (u : V) : Prop :=
  u ≠ 0 ∧
    (∀ i : σ, ⁅derivationMonomial R (Finsupp.single i 1) i, u⁆ = μ i • u) ∧
    (∀ x ∈ wittGe R σ 1, ⁅x, u⁆ = 0) ∧
    LieSubmodule.lieSpan R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) ({u} : Set V) = ⊤

theorem isWittHighestWeightVector_def (μ : σ → R) (u : V) :
    IsWittHighestWeightVector R σ μ u =
      (u ≠ 0 ∧
        (∀ i : σ, ⁅derivationMonomial R (Finsupp.single i 1) i, u⁆ = μ i • u) ∧
        (∀ x ∈ wittGe R σ 1, ⁅x, u⁆ = 0) ∧
        LieSubmodule.lieSpan R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
          ({u} : Set V) = ⊤) := by
  rfl

@[simp, grind =]
theorem isWittHighestWeightVector_iff (μ : σ → R) (u : V) :
    IsWittHighestWeightVector R σ μ u ↔
      u ≠ 0 ∧
        (∀ i : σ, ⁅derivationMonomial R (Finsupp.single i 1) i, u⁆ = μ i • u) ∧
        (∀ x ∈ wittGe R σ 1, ⁅x, u⁆ = 0) ∧
        LieSubmodule.lieSpan R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
          ({u} : Set V) = ⊤ := by
  rfl

end HighestWeightVector

section WeightAndHighestWeightModule

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

/-- A `W_σ(R)`-module `V` is a *weight module* if it is spanned by simultaneous eigenspaces of the
Cartan operators `t_i ∂_i` (`i : σ`). -/
def IsWittWeightModule : Prop :=
  ⨆ μ : σ → R, ⨅ i : σ,
    (LieModule.toEnd R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V
      (derivationMonomial R (Finsupp.single i 1) i)).eigenspace (μ i) = ⊤

theorem isWittWeightModule_def :
    IsWittWeightModule R σ V =
      (⨆ μ : σ → R, ⨅ i : σ,
        (LieModule.toEnd R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V
          (derivationMonomial R (Finsupp.single i 1) i)).eigenspace (μ i) = ⊤) := by
  rfl

@[simp, grind =]
theorem isWittWeightModule_iff :
    IsWittWeightModule R σ V ↔
      ⨆ μ : σ → R, ⨅ i : σ,
        (LieModule.toEnd R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V
          (derivationMonomial R (Finsupp.single i 1) i)).eigenspace (μ i) = ⊤ := by
  rfl

/-- A `W_σ(R)`-module `V` is a *highest weight module* if it is a weight module admitting a highest
weight vector. -/
def IsWittHighestWeightModule : Prop :=
  IsWittWeightModule R σ V ∧ ∃ (μ : σ → R) (u : V), IsWittHighestWeightVector R σ μ u

theorem isWittHighestWeightModule_def :
    IsWittHighestWeightModule R σ V =
      (IsWittWeightModule R σ V ∧ ∃ (μ : σ → R) (u : V), IsWittHighestWeightVector R σ μ u) := by
  rfl

@[simp, grind =]
theorem isWittHighestWeightModule_iff :
    IsWittHighestWeightModule R σ V ↔
      IsWittWeightModule R σ V ∧ ∃ (μ : σ → R) (u : V), IsWittHighestWeightVector R σ μ u := by
  rfl

end WeightAndHighestWeightModule

section AnnihilatorSubmodules

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

/-- The annihilator `𝔤_{≥ 0}`-Lie submodule `V^{(r)} = {v ∈ V | 𝔤_{≥ r} · v = 0}` of a
`W_σ(R)`-module `V`. -/
def wittAnnSubmodule (r : ℕ) : LieSubmodule R (wittGe R σ 0) V where
  carrier := { v : V | ∀ x ∈ wittGe R σ (r : ℤ), ⁅x, v⁆ = 0 }
  add_mem' {v₁ v₂} h₁ h₂ x hx := by rw [lie_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := lie_zero x
  smul_mem' c {v} hv x hx := by rw [lie_smul, hv x hx, smul_zero]
  lie_mem {x v} hv y hy := by
    have hbr : ⁅y, x.1⁆ ∈ wittGe R σ (r : ℤ) := by
      simpa only [add_zero] using lie_mem_wittGe R σ hy x.2
    change ⁅y, ⁅x.1, v⁆⁆ = 0
    rw [leibniz_lie, hv _ hbr, hv y hy, lie_zero, zero_add]

@[simp, grind =]
theorem mem_wittAnnSubmodule_iff {r : ℕ} {v : V} :
    v ∈ wittAnnSubmodule R σ V r ↔ ∀ x ∈ wittGe R σ (r : ℤ), ⁅x, v⁆ = 0 := by
  rfl

/-- The annihilator submodules `V^{(r)}` form an ascending chain in `r : ℕ`. -/
theorem wittAnnSubmodule_mono : Monotone (wittAnnSubmodule R σ V) := fun _ _ hrs _ hv x hx ↦
  hv x (wittGe_antitone R σ (Int.ofNat_le.mpr hrs) hx)

end AnnihilatorSubmodules

section WittGeZeroAnnSubmodules

variable (R : Type*) (σ : Type*) (E : Type*) [CommRing R] [AddCommGroup E] [Module R E]
  [LieRingModule (wittGe R σ 0) E] [LieModule R (wittGe R σ 0) E]

/-- The annihilator `𝔤_{≥ 0}`-Lie submodule `E^{(r)} = {e ∈ E | 𝔤_{≥ r} · e = 0}` of a
`𝔤_{≥ 0}`-module `E`. -/
def wittGeZeroAnnSubmodule (r : ℕ) : LieSubmodule R (wittGe R σ 0) E where
  carrier := { e : E | ∀ x ∈ wittGeIdeal R σ r, ⁅x, e⁆ = 0 }
  add_mem' {e₁ e₂} h₁ h₂ x hx := by rw [lie_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := lie_zero x
  smul_mem' c {e} he x hx := by rw [lie_smul, he x hx, smul_zero]
  lie_mem {x e} he y hy := by
    have hbr : ⁅y, x⁆ ∈ wittGeIdeal R σ r := by
      rw [mem_wittGeIdeal_iff, LieSubalgebra.coe_bracket]
      simpa only [add_zero] using lie_mem_wittGe R σ hy x.2
    rw [leibniz_lie, he _ hbr, he y hy, lie_zero, zero_add]

@[simp, grind =]
theorem mem_wittGeZeroAnnSubmodule_iff {r : ℕ} {e : E} :
    e ∈ wittGeZeroAnnSubmodule R σ E r ↔ ∀ x ∈ wittGeIdeal R σ r, ⁅x, e⁆ = 0 := by
  rfl

/-- The annihilator submodules `E^{(r)}` form an ascending chain in `r : ℕ`. -/
theorem wittGeZeroAnnSubmodule_mono : Monotone (wittGeZeroAnnSubmodule R σ E) :=
  fun _ _ hrs _ he x hx ↦ he x (wittGe_antitone R σ (Int.ofNat_le.mpr hrs) hx)

/-- For a `W_σ(R)`-module `V` viewed by restriction as a `𝔤_{≥ 0}`-module, `wittGeZeroAnnSubmodule`
agrees identically with `wittAnnSubmodule`. -/
theorem wittGeZeroAnnSubmodule_eq_wittAnnSubmodule {V : Type*} [AddCommGroup V] [Module R V]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
    [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V] (r : ℕ) :
    wittGeZeroAnnSubmodule R σ V r = wittAnnSubmodule R σ V r := by
  ext v
  simp only [mem_wittGeZeroAnnSubmodule_iff, mem_wittAnnSubmodule_iff, mem_wittGeIdeal_iff]
  exact ⟨fun h x hx ↦ h ⟨x, wittGe_antitone R σ (Int.natCast_nonneg r) hx⟩ hx,
    fun h x hx ↦ h x.1 hx⟩

end WittGeZeroAnnSubmodules

section HeightAndHomogeneity

private theorem ann_eq_bot_iff_of_equiv {R L V W : Type*} [CommRing R] [LieRing L] [AddCommGroup V]
    [Module R V] [LieRingModule L V] [AddCommGroup W] [Module R W] [LieRingModule L W]
    (e : V ≃ₗ⁅R,L⁆ W) (S : Set L) :
    (∀ v : V, (∀ x ∈ S, ⁅x, v⁆ = 0) → v = 0) ↔ (∀ w : W, (∀ x ∈ S, ⁅x, w⁆ = 0) → w = 0) := by
  constructor
  · intro h w hw
    have hv : e.symm w = 0 := h (e.symm w) fun x hx ↦
      ((e.symm : W →ₗ⁅R,L⁆ V).map_lie x w).symm.trans (by rw [hw x hx, map_zero])
    simpa using congrArg e hv
  · intro h v hv
    have hw : e v = 0 := h (e v) fun x hx ↦
      ((e : V →ₗ⁅R,L⁆ W).map_lie x v).symm.trans (by rw [hv x hx, map_zero])
    exact e.injective (hw.trans (map_zero e).symm)

section PolyHeight

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Finite σ] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [IsSmoothWittModule R σ V] [Nontrivial V]

/-- Every nontrivial smooth `W_σ(R)`-module (for finite `σ`) has a nonzero annihilator submodule
`V^{(r)}`. -/
theorem exists_wittAnnSubmodule_ne_bot : ∃ r : ℕ, wittAnnSubmodule R σ V r ≠ ⊥ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨N, hN⟩ := exists_wittGe_lie_eq_zero R σ V v
  exact ⟨N, fun hbot ↦ hv (by simpa [hbot] using (mem_wittAnnSubmodule_iff R σ V).mpr hN)⟩

/-- The *height* `ℓ_V = min {r : ℕ | V^{(r)} ≠ ⊥}` of a nontrivial smooth `W_σ(R)`-module `V`. -/
def wittHeight : ℕ :=
  @Nat.find (fun r ↦ wittAnnSubmodule R σ V r ≠ ⊥) (Classical.decPred _)
    (exists_wittAnnSubmodule_ne_bot R σ V)

theorem wittHeight_def :
    wittHeight R σ V =
      @Nat.find (fun r ↦ wittAnnSubmodule R σ V r ≠ ⊥) (Classical.decPred _)
        (exists_wittAnnSubmodule_ne_bot R σ V) := by
  rfl

/-- The annihilator submodule at the height `ℓ_V` is nonzero. -/
theorem wittAnnSubmodule_wittHeight_ne_bot :
    wittAnnSubmodule R σ V (wittHeight R σ V) ≠ ⊥ :=
  @Nat.find_spec (fun r ↦ wittAnnSubmodule R σ V r ≠ ⊥) (Classical.decPred _)
    (exists_wittAnnSubmodule_ne_bot R σ V)

/-- Every annihilator submodule strictly below the height `ℓ_V` vanishes. -/
theorem wittAnnSubmodule_eq_bot_of_lt_wittHeight {r : ℕ} (hr : r < wittHeight R σ V) :
    wittAnnSubmodule R σ V r = ⊥ :=
  not_not.mp (@Nat.find_min (fun r ↦ wittAnnSubmodule R σ V r ≠ ⊥) (Classical.decPred _)
    (exists_wittAnnSubmodule_ne_bot R σ V) r hr)

theorem wittHeight_le_iff {r : ℕ} :
    wittHeight R σ V ≤ r ↔ wittAnnSubmodule R σ V r ≠ ⊥ :=
  ⟨fun hle hbot ↦ wittAnnSubmodule_wittHeight_ne_bot R σ V
      (le_bot_iff.mp (hbot ▸ wittAnnSubmodule_mono R σ V hle)),
    fun hne ↦ @Nat.find_min' (fun r ↦ wittAnnSubmodule R σ V r ≠ ⊥) (Classical.decPred _)
      (exists_wittAnnSubmodule_ne_bot R σ V) r hne⟩

theorem le_wittHeight_iff {r : ℕ} :
    r ≤ wittHeight R σ V ↔ ∀ k < r, wittAnnSubmodule R σ V k = ⊥ :=
  ⟨fun hle k hk ↦ wittAnnSubmodule_eq_bot_of_lt_wittHeight R σ V (lt_of_lt_of_le hk hle),
    fun h ↦ by by_contra hlt; exact wittAnnSubmodule_wittHeight_ne_bot R σ V (h _ (not_le.mp hlt))⟩

theorem wittHeight_eq_iff {r : ℕ} :
    wittHeight R σ V = r ↔
      wittAnnSubmodule R σ V r ≠ ⊥ ∧ ∀ k < r, wittAnnSubmodule R σ V k = ⊥ := by
  rw [le_antisymm_iff, wittHeight_le_iff, le_wittHeight_iff]

/-- Height is invariant under `W_σ(R)`-module equivalences. -/
theorem wittHeight_congr {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) W]
    [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) W]
    [IsSmoothWittModule R σ W] [Nontrivial W]
    (e : V ≃ₗ⁅R,Derivation R (MvPolynomial σ R) (MvPolynomial σ R)⁆ W) :
    wittHeight R σ V = wittHeight R σ W := by
  have hbot : ∀ r : ℕ, wittAnnSubmodule R σ V r = ⊥ ↔ wittAnnSubmodule R σ W r = ⊥ := fun r ↦ by
    simpa only [LieSubmodule.eq_bot_iff, mem_wittAnnSubmodule_iff, SetLike.mem_coe] using
      ann_eq_bot_iff_of_equiv e (wittGe R σ (r : ℤ) : Set _)
  rw [wittHeight_eq_iff]
  exact ⟨mt (hbot _).mp (wittAnnSubmodule_wittHeight_ne_bot R σ W),
    fun k hk ↦ (hbot k).mpr (wittAnnSubmodule_eq_bot_of_lt_wittHeight R σ W hk)⟩

end PolyHeight

section GeZeroHeight

variable (R : Type*) (σ : Type*) (E : Type*) [CommRing R] [AddCommGroup E] [Module R E]
  [LieRingModule (wittGe R σ 0) E] [LieModule R (wittGe R σ 0) E]
  [IsSmoothWittGeZeroModule R σ E] [Nontrivial E]

/-- Every nontrivial smooth `𝔤_{≥ 0}`-module has a nonzero annihilator submodule `E^{(r)}`. -/
theorem exists_wittGeZeroAnnSubmodule_ne_bot :
    ∃ r : ℕ, wittGeZeroAnnSubmodule R σ E r ≠ ⊥ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨N, hN⟩ := IsSmoothWittGeZeroModule.exists_wittGeIdeal_lie_eq_zero (R := R) (σ := σ) e
  exact ⟨N, fun hbot ↦ he (by simpa [hbot] using (mem_wittGeZeroAnnSubmodule_iff R σ E).mpr hN)⟩

/-- The *height* `ℓ_E = min {r : ℕ | E^{(r)} ≠ ⊥}` of a nontrivial smooth `𝔤_{≥ 0}`-module `E`. -/
def wittGeZeroHeight : ℕ :=
  @Nat.find (fun r ↦ wittGeZeroAnnSubmodule R σ E r ≠ ⊥) (Classical.decPred _)
    (exists_wittGeZeroAnnSubmodule_ne_bot R σ E)

theorem wittGeZeroHeight_def :
    wittGeZeroHeight R σ E =
      @Nat.find (fun r ↦ wittGeZeroAnnSubmodule R σ E r ≠ ⊥) (Classical.decPred _)
        (exists_wittGeZeroAnnSubmodule_ne_bot R σ E) := by
  rfl

/-- The annihilator submodule of a smooth `𝔤_{≥ 0}`-module at its height is nonzero. -/
theorem wittGeZeroAnnSubmodule_wittGeZeroHeight_ne_bot :
    wittGeZeroAnnSubmodule R σ E (wittGeZeroHeight R σ E) ≠ ⊥ :=
  @Nat.find_spec (fun r ↦ wittGeZeroAnnSubmodule R σ E r ≠ ⊥) (Classical.decPred _)
    (exists_wittGeZeroAnnSubmodule_ne_bot R σ E)

/-- Every annihilator submodule strictly below `wittGeZeroHeight R σ E` vanishes. -/
theorem wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight {r : ℕ}
    (hr : r < wittGeZeroHeight R σ E) : wittGeZeroAnnSubmodule R σ E r = ⊥ :=
  not_not.mp (@Nat.find_min (fun r ↦ wittGeZeroAnnSubmodule R σ E r ≠ ⊥) (Classical.decPred _)
    (exists_wittGeZeroAnnSubmodule_ne_bot R σ E) r hr)

theorem wittGeZeroHeight_le_iff {r : ℕ} :
    wittGeZeroHeight R σ E ≤ r ↔ wittGeZeroAnnSubmodule R σ E r ≠ ⊥ :=
  ⟨fun hle hbot ↦ wittGeZeroAnnSubmodule_wittGeZeroHeight_ne_bot R σ E
      (le_bot_iff.mp (hbot ▸ wittGeZeroAnnSubmodule_mono R σ E hle)),
    fun hne ↦ @Nat.find_min' (fun r ↦ wittGeZeroAnnSubmodule R σ E r ≠ ⊥) (Classical.decPred _)
      (exists_wittGeZeroAnnSubmodule_ne_bot R σ E) r hne⟩

theorem le_wittGeZeroHeight_iff {r : ℕ} :
    r ≤ wittGeZeroHeight R σ E ↔ ∀ k < r, wittGeZeroAnnSubmodule R σ E k = ⊥ :=
  ⟨fun hle k hk ↦
      wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight R σ E (lt_of_lt_of_le hk hle),
    fun h ↦ by
      by_contra hlt
      exact wittGeZeroAnnSubmodule_wittGeZeroHeight_ne_bot R σ E (h _ (not_le.mp hlt))⟩

theorem wittGeZeroHeight_eq_iff {r : ℕ} :
    wittGeZeroHeight R σ E = r ↔
      wittGeZeroAnnSubmodule R σ E r ≠ ⊥ ∧ ∀ k < r, wittGeZeroAnnSubmodule R σ E k = ⊥ := by
  rw [le_antisymm_iff, wittGeZeroHeight_le_iff, le_wittGeZeroHeight_iff]

/-- Height of smooth `𝔤_{≥ 0}`-modules is invariant under `𝔤_{≥ 0}`-module equivalences. -/
theorem wittGeZeroHeight_congr {F : Type*} [AddCommGroup F] [Module R F]
    [LieRingModule (wittGe R σ 0) F] [LieModule R (wittGe R σ 0) F]
    [IsSmoothWittGeZeroModule R σ F] [Nontrivial F]
    (e : E ≃ₗ⁅R,wittGe R σ 0⁆ F) : wittGeZeroHeight R σ E = wittGeZeroHeight R σ F := by
  have hbot : ∀ r : ℕ, wittGeZeroAnnSubmodule R σ E r = ⊥ ↔ wittGeZeroAnnSubmodule R σ F r = ⊥ :=
    fun r ↦ by
      simpa only [LieSubmodule.eq_bot_iff, mem_wittGeZeroAnnSubmodule_iff, SetLike.mem_coe] using
        ann_eq_bot_iff_of_equiv e (wittGeIdeal R σ r : Set _)
  rw [wittGeZeroHeight_eq_iff]
  exact ⟨mt (hbot _).mp (wittGeZeroAnnSubmodule_wittGeZeroHeight_ne_bot R σ F),
    fun k hk ↦ (hbot k).mpr (wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight R σ F hk)⟩

/-- A nontrivial smooth `𝔤_{≥ 0}`-module `E` is *homogeneous* if `E = E^{(ℓ_E)}`. -/
def IsHomogeneousSmoothModule : Prop :=
  wittGeZeroAnnSubmodule R σ E (wittGeZeroHeight R σ E) = ⊤

theorem isHomogeneousSmoothModule_def :
    IsHomogeneousSmoothModule R σ E =
      (wittGeZeroAnnSubmodule R σ E (wittGeZeroHeight R σ E) = ⊤) := by
  rfl

@[simp, grind =]
theorem isHomogeneousSmoothModule_iff :
    IsHomogeneousSmoothModule R σ E ↔
      wittGeZeroAnnSubmodule R σ E (wittGeZeroHeight R σ E) = ⊤ := by
  rfl

/-- Every irreducible smooth `𝔤_{≥ 0}`-module is homogeneous. -/
theorem isHomogeneousSmoothModule_of_isIrreducible [LieModule.IsIrreducible R (wittGe R σ 0) E] :
    IsHomogeneousSmoothModule R σ E :=
  (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
    (wittGeZeroAnnSubmodule_wittGeZeroHeight_ne_bot R σ E)

end GeZeroHeight

section TopAnnihilatorHomogeneity

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [Finite σ] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [IsSmoothWittModule R σ V] [Nontrivial V]

/-- The lowest nonzero annihilator `𝔤_{≥ 0}`-submodule `V^{(ℓ_V)}` is nontrivial. -/
instance instNontrivialWittAnnSubmoduleWittHeight :
    Nontrivial (wittAnnSubmodule R σ V (wittHeight R σ V)) :=
  (LieSubmodule.nontrivial_iff_ne_bot R (wittGe R σ 0) V).mpr
    (wittAnnSubmodule_wittHeight_ne_bot R σ V)

/-- The lowest nonzero annihilator `𝔤_{≥ 0}`-submodule `V^{(ℓ_V)}` is smooth over `𝔤_{≥ 0}`. -/
instance instIsSmoothWittGeZeroModuleWittAnnSubmoduleWittHeight :
    IsSmoothWittGeZeroModule R σ (wittAnnSubmodule R σ V (wittHeight R σ V)) := by
  have _ : IsSmoothWittGeZeroModule R σ V := isSmoothWittGeZeroModule_of_smooth
  infer_instance

/-- The height of `V^{(ℓ_V)}` as a `𝔤_{≥ 0}`-module equals `wittHeight R σ V`. -/
theorem wittGeZeroHeight_wittAnnSubmodule_wittHeight :
    wittGeZeroHeight R σ (wittAnnSubmodule R σ V (wittHeight R σ V)) = wittHeight R σ V := by
  rw [wittGeZeroHeight_eq_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have htop : wittGeZeroAnnSubmodule R σ (wittAnnSubmodule R σ V (wittHeight R σ V))
        (wittHeight R σ V) = ⊤ := by
      ext v
      simp only [mem_wittGeZeroAnnSubmodule_iff, LieSubmodule.mem_top, iff_true]
      exact fun x hx ↦ Subtype.ext (v.2 x.1 hx)
    rw [htop]; exact top_ne_bot
  · ext v
    simp only [mem_wittGeZeroAnnSubmodule_iff, LieSubmodule.mem_bot]
    refine ⟨fun hv ↦ Subtype.ext ?_, by rintro rfl _ _; exact lie_zero _⟩
    have hv' : v.1 ∈ wittAnnSubmodule R σ V k := fun x hx ↦
      congrArg Subtype.val (hv ⟨x, wittGe_antitone R σ (Int.natCast_nonneg k) hx⟩ hx)
    rwa [wittAnnSubmodule_eq_bot_of_lt_wittHeight R σ V hk, LieSubmodule.mem_bot] at hv'

/-- The lowest nonzero annihilator `𝔤_{≥ 0}`-submodule `V^{(ℓ_V)}` is homogeneous. -/
theorem isHomogeneousSmoothModule_wittAnnSubmodule_wittHeight :
    IsHomogeneousSmoothModule R σ (wittAnnSubmodule R σ V (wittHeight R σ V)) := by
  rw [isHomogeneousSmoothModule_iff, wittGeZeroHeight_wittAnnSubmodule_wittHeight]
  ext v
  simp only [mem_wittGeZeroAnnSubmodule_iff, LieSubmodule.mem_top, iff_true]
  exact fun x hx ↦ Subtype.ext (v.2 x.1 hx)

end TopAnnihilatorHomogeneity

end HeightAndHomogeneity

/-! ### Height lower bound for nontrivial irreducible smooth modules -/

section HeightLowerBound

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (g : ι → α →₀ M) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

section Helpers

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

private theorem wittEuler_lie_finsuppEquiv_single
    (α : σ →₀ ℕ) (c : LieModule.CharModule K (wittGe K σ 0) 0) :
    let e := LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ)
    ⁅wittEuler K σ, e (Finsupp.single α c)⁆ = (-(α.degree : K)) • e (Finsupp.single α c) := by
  classical
  let L := Derivation K (MvPolynomial σ K) (MvPolynomial σ K)
  let B := wittGe K σ 0
  let χ : LieAlgebra.LieCharacter K B := 0
  let E := LieModule.CharModule K B χ
  let e := LieModule.Induced.finsuppEquiv (E := E) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
  suffices h : ∀ (n : ℕ) (β : σ →₀ ℕ), β.degree = n →
      ⁅wittEuler K σ, e (Finsupp.single β c)⁆ = (-(n : K)) • e (Finsupp.single β c) by
    exact h α.degree α rfl
  intro n
  induction n with
  | zero =>
    intro β hβ
    have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).mp hβ
    subst hβ0
    change ⁅wittEuler K σ, e (Finsupp.single 0 c)⁆ = _
    rw [LieModule.Induced.finsuppEquiv_single_zero]
    let ωB : B := ⟨wittEuler K σ, wittEuler_mem_wittGe_zero K σ⟩
    change ⁅(ωB : L), LieModule.Induced.of K B E c⁆ = _
    rw [LieModule.Induced.lie_of]
    have hzero : ⁅ωB, c⁆ = 0 := LieModule.CharModule.ofChar_injective <| by
      rw [LieModule.CharModule.ofChar_lie, LieModule.CharModule.ofChar_zero]
      change (0 : K) * LieModule.CharModule.ofChar c = 0
      rw [zero_mul]
    rw [hzero, map_zero, Nat.cast_zero, neg_zero, zero_smul]
  | succ n ih =>
    intro β hβ
    have hβne : β ≠ 0 := fun h ↦ by subst h; simp at hβ
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβne
    let γ : σ →₀ ℕ := β - Finsupp.single i 1
    have hγα : γ + Finsupp.single i 1 = β :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
    have hγdeg : γ.degree = n := by
      have hsum : (γ + Finsupp.single i 1).degree = γ.degree + 1 := by simp
      rw [hγα, hβ] at hsum; omega
    have hshift : e (Finsupp.single β c) = ⁅(pderiv i : L), e (Finsupp.single γ c)⁆ := by
      rw [← hγα, ← LieModule.Induced.lie_finsuppEquiv_single, wittNegOneBasis_apply]
    change ⁅wittEuler K σ, e (Finsupp.single β c)⁆ = _
    rw [hshift, leibniz_lie, ih γ hγdeg,
      lie_wittEuler_of_mem_wittPiece K σ (pderiv_mem_wittPiece_neg_one K σ i),
      Int.cast_neg, Int.cast_one, smul_lie, lie_smul, ← add_smul]
    congr 1; push_cast; ring

private theorem zeroCoord_lie_eq_zero_of_mem_wittNegOne
    (a : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (ha : a ∈ wittNegOne K σ)
    (w : LieModule.Induced K (wittGe K σ 0) (LieModule.CharModule K (wittGe K σ 0) 0)) :
    (LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ)).symm ⁅a, w⁆ 0 = 0 := by
  classical
  let L := Derivation K (MvPolynomial σ K) (MvPolynomial σ K)
  let e := LieModule.Induced.finsuppEquiv (E := LieModule.CharModule K (wittGe K σ 0) 0)
    (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
  have hsum :
      a = ∑ i : σ, ((wittNegOneBasis K σ).repr ⟨a, ha⟩ i) • (wittNegOneBasis K σ i : L) := by
    have h := congrArg ((wittNegOne K σ).subtype)
      ((wittNegOneBasis K σ).sum_repr ⟨a, ha⟩).symm
    simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using h
  rw [hsum, sum_lie, map_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_lie, map_smul, Finsupp.smul_apply]
  change ((wittNegOneBasis K σ).repr ⟨a, ha⟩ i) •
    (e.symm ⁅(wittNegOneBasis K σ i : L), w⁆ 0) = 0
  rw [LieModule.Induced.finsuppEquiv_symm_lie_basis, Finsupp.mapDomain_of_notMem_range, smul_zero]
  rintro ⟨α, hα⟩
  have h0 := congrArg (fun f : σ →₀ ℕ ↦ f i) hα
  simp at h0

private theorem zeroCoord_lie_single_eq_zero_of_mem_wittGe
    (α : σ →₀ ℕ) (hα : α ≠ 0) (c : LieModule.CharModule K (wittGe K σ 0) 0)
    (b : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (hb : b ∈ wittGe K σ 0) :
    let e := LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ)
    e.symm ⁅b, e (Finsupp.single α c)⁆ 0 = 0 := by
  classical
  let L := Derivation K (MvPolynomial σ K) (MvPolynomial σ K)
  let B := wittGe K σ 0
  let E := LieModule.CharModule K B 0
  let e := LieModule.Induced.finsuppEquiv (E := E) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
  suffices h : ∀ (n : ℕ) (β : σ →₀ ℕ), β.degree = n → β ≠ 0 →
      ∀ (x : L), x ∈ wittGe K σ 0 → e.symm ⁅x, e (Finsupp.single β c)⁆ 0 = 0 by
    exact h α.degree α rfl hα b hb
  intro n
  induction n with
  | zero =>
    intro β hβ hβne; exact absurd ((Finsupp.degree_eq_zero_iff β).mp hβ) hβne
  | succ n ih =>
    intro β hβ hβne x hx
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβne
    let γ : σ →₀ ℕ := β - Finsupp.single i 1
    have hγα : γ + Finsupp.single i 1 = β :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
    have hγdeg : γ.degree = n := by
      have hsum : (γ + Finsupp.single i 1).degree = γ.degree + 1 := by simp
      rw [hγα, hβ] at hsum; omega
    have hshift : e (Finsupp.single β c) =
        ⁅(wittNegOneBasis K σ i : L), e (Finsupp.single γ c)⁆ := by
      rw [← hγα, LieModule.Induced.lie_finsuppEquiv_single]
    rw [hshift, leibniz_lie, map_add, Finsupp.add_apply,
      zeroCoord_lie_eq_zero_of_mem_wittNegOne _ (wittNegOneBasis K σ i).2, add_zero]
    have hsplit : ⁅x, (wittNegOneBasis K σ i : L)⁆ ∈
        (wittNegOne K σ : Submodule K L) ⊔ (wittGe K σ 0 : Submodule K L) := by
      rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
    obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hsplit
    rw [← hab, add_lie, map_add, Finsupp.add_apply,
      zeroCoord_lie_eq_zero_of_mem_wittNegOne a ha, zero_add]
    by_cases hγ0 : γ = 0
    · rw [hγ0, LieModule.Induced.finsuppEquiv_single_zero]
      change e.symm ⁅((⟨b', hb'⟩ : B) : L), LieModule.Induced.of K B E c⁆ 0 = 0
      rw [LieModule.Induced.lie_of, show ⁅(⟨b', hb'⟩ : B), c⁆ = 0 from
        LieModule.CharModule.ofChar_injective <| by
          rw [LieModule.CharModule.ofChar_lie, LieModule.CharModule.ofChar_zero]
          change (0 : K) * LieModule.CharModule.ofChar c = 0
          rw [zero_mul]]
      simp
    · exact ih γ hγdeg hγ0 b' hb'

end Helpers

/-- Every nontrivial irreducible smooth `W_σ(K)`-module over a characteristic-zero field `K` (with
finite `σ`) has height at least `1`. -/
theorem one_le_wittHeight_of_isIrreducible_not_isTrivial {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Finite σ] {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
    [LieModule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
    [IsSmoothWittModule K σ V] [Nontrivial V]
    (hnt : ¬ LieModule.IsTrivial (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V) :
    1 ≤ wittHeight K σ V := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  by_contra hlt
  have h0 : wittHeight K σ V = 0 := by omega
  have hne0 : wittAnnSubmodule K σ V 0 ≠ ⊥ := h0 ▸ wittAnnSubmodule_wittHeight_ne_bot K σ V
  have hex : ∃ u : V, u ∈ wittAnnSubmodule K σ V 0 ∧ u ≠ 0 := by
    by_contra h; push Not at h
    exact hne0 (LieSubmodule.eq_bot_iff _ |>.mpr fun u hu ↦ h u hu)
  obtain ⟨u, hu_ann, hu0⟩ := hex
  let L := Derivation K (MvPolynomial σ K) (MvPolynomial σ K)
  let B := wittGe K σ 0
  let χ : LieAlgebra.LieCharacter K B := 0
  let E := LieModule.CharModule K B χ
  let W := LieModule.Induced K B E
  let e := LieModule.Induced.finsuppEquiv (E := E) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
  let f : E →ₗ⁅K,B⁆ V :=
    { toFun := fun c ↦ LieModule.CharModule.ofChar c • u
      map_add' := fun c₁ c₂ ↦ by rw [LieModule.CharModule.ofChar_add, add_smul]
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, LieModule.CharModule.ofChar_smul, mul_smul]
      map_lie' := fun {b c} ↦ by
        change (0 * LieModule.CharModule.ofChar c) • u =
          ⁅b.1, LieModule.CharModule.ofChar c • u⁆
        rw [zero_mul, zero_smul, lie_smul, hu_ann b.1 b.2, smul_zero] }
  have hf : f ≠ 0 := fun hzero ↦ hu0 <| by
    have := congrArg (fun g : E →ₗ⁅K,B⁆ V ↦ g (LieModule.CharModule.gen χ)) hzero
    change LieModule.CharModule.ofChar (LieModule.CharModule.gen χ) • u = 0 at this
    rwa [LieModule.CharModule.ofChar_gen, one_smul] at this
  let π : W →ₗ⁅K,L⁆ V := LieModule.Induced.lift f
  have hπ_surj : Function.Surjective π := LieModule.Induced.surjective_lift_of_isIrreducible f hf
  have hπ_gen : π (LieModule.Induced.of K B E (LieModule.CharModule.gen χ)) = u := by
    change LieModule.Induced.lift f (LieModule.Induced.of K B E (LieModule.CharModule.gen χ)) = u
    rw [LieModule.Induced.lift_of]
    change LieModule.CharModule.ofChar (LieModule.CharModule.gen χ) • u = u
    rw [LieModule.CharModule.ofChar_gen, one_smul]
  let J : LieSubmodule K L W :=
    { carrier := { w | e.symm w 0 = 0 }
      add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
        change e.symm (w₁ + w₂) 0 = 0
        rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r {w} hw ↦ by
        change e.symm (r • w) 0 = 0
        rw [map_smul, Finsupp.smul_apply, hw, smul_zero]
      lie_mem := fun {x w} hw ↦ by
        have hsplit : x ∈ (wittNegOne K σ : Submodule K L) ⊔ (wittGe K σ 0 : Submodule K L) := by
          rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsplit
        change e.symm ⁅a + b, w⁆ 0 = 0
        rw [add_lie, map_add, Finsupp.add_apply,
          zeroCoord_lie_eq_zero_of_mem_wittNegOne a ha w, zero_add]
        have hweq : w = ∑ α ∈ (e.symm w).support, e (Finsupp.single α (e.symm w α)) := by
          conv_lhs => rw [← e.apply_symm_apply w, ← (e.symm w).sum_single, Finsupp.sum, map_sum]
        have h0w : e.symm w 0 = 0 := hw
        rw [hweq, lie_sum, map_sum, finsupp_sum_apply]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hα0 : α ≠ 0 := fun h0' ↦ Finsupp.mem_support_iff.mp hα (h0' ▸ h0w)
        exact zeroCoord_lie_single_eq_zero_of_mem_wittGe α hα0 (e.symm w α) b hb }
  have hmax : ∀ M : LieSubmodule K L W, M ≠ ⊤ → M ≤ J := by
    intro M hMtop
    by_contra hnot
    obtain ⟨w, hwM, hwJ⟩ := Set.not_subset.mp hnot
    have h0ne : e.symm w 0 ≠ 0 := hwJ
    let P : ℕ → Module.End K W := Nat.rec LinearMap.id fun k Pk ↦
      (LieModule.toEnd K L W (wittEuler K σ) + ((k + 1 : ℕ) : K) • LinearMap.id) ∘ₗ Pk
    have hP_mem : ∀ n : ℕ, ∀ v ∈ M, P n v ∈ M := fun n ↦ by
      induction n with
      | zero => intro v hv; exact hv
      | succ k ih =>
        intro v hv
        change ⁅wittEuler K σ, P k v⁆ + ((k + 1 : ℕ) : K) • P k v ∈ M
        exact M.add_mem (M.lie_mem (ih v hv)) (M.smul_mem _ (ih v hv))
    have hP_single : ∀ (n : ℕ) (α : σ →₀ ℕ) (c : E),
        P n (e (Finsupp.single α c)) =
          (∏ k ∈ Finset.range n, (((k + 1 : ℕ) : K) - (α.degree : K))) •
            e (Finsupp.single α c) := fun n ↦ by
      induction n with
      | zero => intro α c; simp [P]
      | succ k ih =>
        intro α c
        change ⁅wittEuler K σ, P k (e (Finsupp.single α c))⁆ +
            ((k + 1 : ℕ) : K) • P k (e (Finsupp.single α c)) = _
        rw [ih α c, lie_smul, wittEuler_lie_finsuppEquiv_single, smul_smul, smul_smul,
          ← add_smul, Finset.prod_range_succ]
        congr 1; ring
    let d : ℕ := (e.symm w).support.sup Finsupp.degree
    have hPw : P d w =
        (∏ k ∈ Finset.range d, ((k + 1 : ℕ) : K)) •
          (LieModule.CharModule.ofChar (e.symm w 0) •
            LieModule.Induced.of K B E (LieModule.CharModule.gen χ)) := by
      have hweq : w = ∑ α ∈ (e.symm w).support, e (Finsupp.single α (e.symm w α)) := by
        conv_lhs => rw [← e.apply_symm_apply w, ← (e.symm w).sum_single, Finsupp.sum, map_sum]
      conv_lhs => rw [hweq, map_sum]
      rw [Finset.sum_eq_single (0 : σ →₀ ℕ)]
      · have hcw : e.symm w 0 =
            LieModule.CharModule.ofChar (e.symm w 0) • LieModule.CharModule.gen χ := by
          rw [← LieModule.CharModule.toChar_eq_smul_gen, LieModule.CharModule.toChar_ofChar]
        rw [hP_single, map_zero, Nat.cast_zero,
          LieModule.Induced.finsuppEquiv_single_zero]
        nth_rw 1 [hcw]
        rw [map_smul]
        simp_rw [sub_zero]
        rfl
      · intro α hα hαne
        rw [hP_single]
        have hpos : 0 < α.degree := Nat.pos_of_ne_zero fun hz ↦
          hαne ((Finsupp.degree_eq_zero_iff α).mp hz)
        have hle : α.degree ≤ d := Finset.le_sup (f := Finsupp.degree) hα
        have hprod0 : ∏ k ∈ Finset.range d, (((k + 1 : ℕ) : K) - (α.degree : K)) = 0 := by
          refine Finset.prod_eq_zero (i := α.degree - 1) (Finset.mem_range.mpr (by omega)) ?_
          rw [Nat.sub_add_cancel hpos, sub_self]
        rw [hprod0, zero_smul]
      · intro hnot0; exact absurd (Finsupp.mem_support_iff.mpr h0ne) hnot0
    have hcoeff_ne :
        (∏ k ∈ Finset.range d, ((k + 1 : ℕ) : K)) * LieModule.CharModule.ofChar (e.symm w 0) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        fun h ↦ h0ne (LieModule.CharModule.ofChar_injective (by simpa using h))
    have hgenM : LieModule.Induced.of K B E (LieModule.CharModule.gen χ) ∈ M := by
      have hmem := hP_mem d w hwM
      rw [hPw, smul_smul] at hmem
      have hsc := M.smul_mem ((∏ k ∈ Finset.range d, ((k + 1 : ℕ) : K)) *
        LieModule.CharModule.ofChar (e.symm w 0))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hsc
    apply hMtop
    rw [eq_top_iff, ← LieModule.Induced.lieSpan_range_of_eq_top K B E, LieSubmodule.lieSpan_le]
    rintro _ ⟨c, rfl⟩
    have hc : c = LieModule.CharModule.ofChar c • LieModule.CharModule.gen χ := by
      rw [← LieModule.CharModule.toChar_eq_smul_gen, LieModule.CharModule.toChar_ofChar]
    rw [hc, map_smul]
    exact M.smul_mem _ hgenM
  have hker_ne_top : π.ker ≠ ⊤ := fun htop ↦ hu0 <| by
    have hmem : LieModule.Induced.of K B E (LieModule.CharModule.gen χ) ∈ π.ker := by
      rw [htop]; trivial
    simpa [hπ_gen] using hmem
  have hker_le : π.ker ≤ J := hmax π.ker hker_ne_top
  have hJ_le : J ≤ π.ker := by
    by_contra hnot
    have hmap_ne : J.map π ≠ ⊥ := by
      obtain ⟨j, hjJ, hjker⟩ := Set.not_subset.mp hnot
      intro hbot
      have hmem : π j ∈ J.map π := (LieSubmodule.mem_map _).mpr ⟨j, hjJ, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact hjker hmem
    have hmap_top : J.map π = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
    have hu_mem : u ∈ J.map π := by rw [hmap_top]; trivial
    obtain ⟨j, hjJ, hπj⟩ := (LieSubmodule.mem_map _).mp hu_mem
    have hdiff : LieModule.Induced.of K B E (LieModule.CharModule.gen χ) - j ∈ π.ker := by
      rw [LieModuleHom.mem_ker, map_sub, hπ_gen, hπj, sub_self]
    have hgenJ : LieModule.Induced.of K B E (LieModule.CharModule.gen χ) ∈ J := by
      have hadd := J.add_mem (hker_le hdiff) hjJ
      rwa [sub_add_cancel] at hadd
    have h0eq : e.symm (LieModule.Induced.of K B E (LieModule.CharModule.gen χ)) 0 = 0 := hgenJ
    rw [LieModule.Induced.finsuppEquiv_symm_of, Finsupp.single_eq_same] at h0eq
    exact LieModule.CharModule.gen_ne_zero χ h0eq
  let ψ : K →ₗ[K] V := LinearMap.toSpanSingleton K V u
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun v ↦ ?_⟩
    · have hsub : (r₁ - r₂) • u = 0 := by
        simpa [ψ, sub_smul] using sub_eq_zero.mpr hr
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu0)
    · obtain ⟨w, rfl⟩ := hπ_surj v
      refine ⟨LieModule.CharModule.ofChar (e.symm w 0), ?_⟩
      have hmemJ : w - LieModule.CharModule.ofChar (e.symm w 0) •
          LieModule.Induced.of K B E (LieModule.CharModule.gen χ) ∈ J := by
        change e.symm _ 0 = 0
        rw [map_sub, map_smul, LieModule.Induced.finsuppEquiv_symm_of, Finsupp.sub_apply,
          Finsupp.smul_apply, Finsupp.single_eq_same, ← LieModule.CharModule.toChar_eq_smul_gen,
          LieModule.CharModule.toChar_ofChar, sub_self]
      have hker := hJ_le hmemJ
      rw [LieModuleHom.mem_ker, map_sub, map_smul, hπ_gen, sub_eq_zero] at hker
      exact hker.symm
  have hfin : Module.finrank K V = 1 := by
    rw [← (LinearEquiv.ofBijective ψ hψ_bij).finrank_eq, Module.finrank_self]
  exact hnt (isTrivial_of_finrank_eq_one K σ hfin)

end HeightLowerBound

end Papers.arxiv_2506_18262
