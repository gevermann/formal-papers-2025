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

public import Papers.arxiv_2506_18262.HeightOneKoszul
public import Papers.arxiv_2506_18262.HeightOneSingular
public import TauCeti.Algebra.Lie.GeneralLinear.Classification

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Lemma 5.2: Simple Quotients of `F(P_0, M)`

This module establishes Lemma 5.2 (L676–709) of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms, giving the complete description of the unique simple quotient of `F(P_0, M)` for any
simple `gl_n(K)`-module `M`:

1. **Lemma 5.2(1)**: `F(P_0, M)` is simple whenever `M ≇ V(δ_r, r)` for all `1 ≤ r ≤ n` (in
   particular for all `r ∈ {0, 1, …, n}`).
2. **Lemma 5.2(2)**: `F(P_0, V(δ_0, 0))` is simple and isomorphic as a `W_n^+`-module to `P_0`
   (`CoPolyWittModule K n`).
3. **Lemma 5.2(3)**: For `1 ≤ r ≤ n - 1`, `\tilde{L}_n(P_0, r) = L_n(P_0, r)` is the unique
   maximal `W_n^+`-submodule of `F(P_0, V(δ_r, r))`, and the quotient
   `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` is simple, nontrivial, smooth, and of height `1`.
4. **Lemma 5.2(4)**: For `r = n` (`1 ≤ n`), `L_n(P_0, n)` is the unique maximal `W_n^+`-submodule
   of `F(P_0, V(δ_n, n))`, and `F(P_0, V(δ_n, n)) ⧸ L_n(P_0, n)` is the 1-dimensional trivial
   `W_n^+`-module.

## Main declarations

* `Papers.arxiv_2506_18262.isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental`
* `Papers.arxiv_2506_18262.not_isTrivial_wittTensorCoPoly`
* `Papers.arxiv_2506_18262.wittHeight_wittTensorCoPoly_of_not_equiv_fundamental`
* `Papers.arxiv_2506_18262.isIrreducible_wittTensorCoPoly_fundamentalZero`
* `Papers.arxiv_2506_18262.wittHeight_wittTensorCoPoly_fundamentalZero`
* `Papers.arxiv_2506_18262.CoPolyWittModule`
* `Papers.arxiv_2506_18262.wittTensorCoPolyFundamentalZeroEquivCoPoly`
* `Papers.arxiv_2506_18262.wittHeight_coPolyWittModule`
* `Papers.arxiv_2506_18262.wittTildeLnExterior_eq_maximalSubmodule`
* `Papers.arxiv_2506_18262.wittTildeLnSubmodule_eq_maximalSubmodule`
* `Papers.arxiv_2506_18262.isIrreducible_quotient_wittTildeLnSubmodule`
* `Papers.arxiv_2506_18262.wittHeight_quotient_wittTildeLnSubmodule`
* `Papers.arxiv_2506_18262.wittLnExterior_top_eq_ker_zero`
* `Papers.arxiv_2506_18262.wittLnSubmodule_top_eq_maximalSubmodule`
* `Papers.arxiv_2506_18262.finrank_quotient_wittLnSubmodule_top`
* `Papers.arxiv_2506_18262.isTrivial_quotient_wittLnSubmodule_top`
* `Papers.arxiv_2506_18262.wittHeight_wittTensorCoPoly_eq_one_of_isIrreducible`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial
open scoped exteriorPower

/-! ## General quotient-isomorphism and height helper lemmas -/

section QuotientHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- First isomorphism theorem for surjective `LieModuleHom`: `M ⧸ f.ker ≃ₗ⁅R,L⁆ N`. -/
def lieModuleEquivQuotKerOfSurjective {R L M N : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N]
    (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f) :
    (M ⧸ f.ker) ≃ₗ⁅R,L⁆ N :=
  let eLin : (M ⧸ f.ker) ≃ₗ[R] N := f.toLinearMap.quotKerEquivOfSurjective hf
  { toLinearMap := eLin.toLinearMap
    invFun := eLin.symm
    left_inv := eLin.left_inv
    right_inv := eLin.right_inv
    map_lie' := fun {x q} ↦ by
      obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' f.ker q
      change eLin (LieSubmodule.Quotient.mk' f.ker ⁅x, m⁆) =
        ⁅x, eLin (LieSubmodule.Quotient.mk' f.ker m)⁆
      have hmk : ∀ u : M, eLin (LieSubmodule.Quotient.mk' f.ker u) = f u := fun _ ↦ rfl
      rw [hmk, hmk, f.map_lie] }

/-- Quotients of a Lie module by two equal Lie submodules are canonically equivalent. -/
def lieQuotEquivOfEq {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {N₁ N₂ : LieSubmodule R L M} (h : N₁ = N₂) :
    (M ⧸ N₁) ≃ₗ⁅R,L⁆ (M ⧸ N₂) :=
  let eLin : (M ⧸ N₁) ≃ₗ[R] (M ⧸ N₂) :=
    Submodule.quotEquivOfEq N₁.toSubmodule N₂.toSubmodule (congrArg LieSubmodule.toSubmodule h)
  { toLinearMap := eLin.toLinearMap
    invFun := eLin.symm
    left_inv := eLin.left_inv
    right_inv := eLin.right_inv
    map_lie' := fun {x q} ↦ by
      obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N₁ q
      change eLin (LieSubmodule.Quotient.mk' N₁ ⁅x, m⁆) =
        ⁅x, eLin (LieSubmodule.Quotient.mk' N₁ m)⁆
      have hmk : ∀ u : M, eLin (LieSubmodule.Quotient.mk' N₁ u) =
          LieSubmodule.Quotient.mk' N₂ u := fun _ ↦ rfl
      rw [hmk, hmk, (LieSubmodule.Quotient.mk' N₂).map_lie] }

/-- An equivalence of Lie modules induces an equivalence on quotients by mapped submodules. -/
def lieQuotEquivMap {R L M₁ M₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    (e : M₁ ≃ₗ⁅R,L⁆ M₂) (N : LieSubmodule R L M₁) :
    (M₁ ⧸ N) ≃ₗ⁅R,L⁆ (M₂ ⧸ N.map e.toLieModuleHom) :=
  let φ : M₁ →ₗ⁅R,L⁆ (M₂ ⧸ N.map e.toLieModuleHom) :=
    (LieSubmodule.Quotient.mk' (N.map e.toLieModuleHom)).comp e.toLieModuleHom
  have hsurj : Function.Surjective φ :=
    (LieSubmodule.Quotient.surjective_mk' _).comp e.surjective
  have hker : φ.ker = N := by
    ext x
    simp only [LieModuleHom.mem_ker, φ, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
      LieSubmodule.Quotient.mk_eq_zero, LieSubmodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  (lieQuotEquivOfEq hker.symm).trans (lieModuleEquivQuotKerOfSurjective φ hsurj)

/-- Transport `LieModule.IsIrreducible` across a `LieModuleEquiv`. -/
theorem isIrreducible_of_lieModuleEquiv {R L M N : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N]
    [LieModule.IsIrreducible R L M] (e : M ≃ₗ⁅R,L⁆ N) :
    LieModule.IsIrreducible R L N := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible R L M
  have _ : Nontrivial N := e.symm.toEquiv.nontrivial
  refine ⟨fun W ↦ ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top (W.map e.symm.toLieModuleHom) with hbot | htop
  · left
    ext x
    simp only [LieSubmodule.mem_bot]
    refine ⟨fun hx ↦ e.symm.injective ?_, by rintro rfl; exact W.zero_mem⟩
    have hmem : e.symm x ∈ W.map e.symm.toLieModuleHom := ⟨x, hx, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hmem.trans (map_zero e.symm).symm
  · right
    rw [eq_top_iff]
    intro x _
    have hmem : e.symm x ∈ W.map e.symm.toLieModuleHom := by rw [htop]; trivial
    obtain ⟨y, hyW, hyx⟩ := hmem
    exact e.symm.injective hyx ▸ hyW

/-- For any nontrivial quotient of `F(P_0, M)` by a proper submodule `N < ⊤` with `M` irreducible,
the quotient has height `≤ 1`. -/
theorem wittHeight_quotient_wittTensorCoPoly_le_one {K : Type*} [Field K]
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]
    {N : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)}
    (hN : N ≠ ⊤)
    [Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M ⧸ N)] :
    wittHeight K (Fin n)
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M ⧸ N) ≤ 1 := by
  rw [wittHeight_le_iff]
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let q := LieSubmodule.Quotient.mk' N
    (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) m)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) m :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) ∈ N :=
      (LieSubmodule.Quotient.mk_eq_zero N).mp h0
    exact hN (eq_top_of_tmul_gen_mem_of_isIrreducible N hm hmem)
  have hq_ann : q ∈ wittAnnSubmodule K (Fin n) _ 1 := by
    rw [mem_wittAnnSubmodule_iff]
    intro D hD
    change ⁅D, LieSubmodule.Quotient.mk' N
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) m)⁆ = 0
    rw [← (LieSubmodule.Quotient.mk' N).map_lie]
    have hkill := (mem_wittAnnSubmodule_iff K (Fin n) _).mp
      (tmul_gen_mem_wittAnnSubmodule_one (K := K) (σ := Fin n) m) D hD
    rw [hkill, map_zero]
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hq_ann
  exact hq_ne hq_ann

/-- Every nontrivial irreducible smooth `W_n^+`-module that is not trivial and has height `≤ 1`
has height exactly `1`. -/
theorem wittHeight_eq_one_of_le_one_not_isTrivial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] [Nontrivial V]
    (hle : wittHeight K (Fin n) V ≤ 1)
    (hnt :
      ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V) :
    wittHeight K (Fin n) V = 1 :=
  le_antisymm hle (one_le_wittHeight_of_isIrreducible_not_isTrivial hnt)

/-- For `1 ≤ n` and nontrivial `M`, `F(P_0, M)` is not a trivial `W_n^+`-module. -/
theorem not_isTrivial_wittTensorCoPoly {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [Nontrivial M] :
    ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) := by
  intro htriv
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let i0 : Fin n := ⟨0, by omega⟩
  have h0 : ⁅(pderiv i0 : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) m :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  rw [WittTensorModule.lie_pderiv_tmul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
    WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add] at h0
  have hc := congrArg (coPolyCoeff K (Fin n) M (Finsupp.single i0 1)) h0
  rw [coPolyCoeff_tmul_dMonomial, ite_eq_left rfl, map_zero] at hc
  exact hm hc

/-- Every nontrivial irreducible `W_n^+`-module `F(P_0, M)` (`1 ≤ n`) is non-trivial, hence has
height `1`. -/
theorem wittHeight_wittTensorCoPoly_eq_one_of_isIrreducible {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [Nontrivial M]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)] :
    wittHeight K (Fin n)
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) = 1 := by
  have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
    LieModule.nontrivial_of_isIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) _
  exact wittHeight_eq_one_of_le_one_not_isTrivial (wittHeight_wittTensorCoPoly_le_one K (Fin n) M)
    (not_isTrivial_wittTensorCoPoly hn)

end QuotientHelpers

/-! ## Lemma 5.2 (`\label{Useful-lem}`, L676–709) -/

section Lemma5_2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Lemma 5.2(1)**: if `M` is an irreducible `gl_n(K)`-module over an
algebraically closed field of characteristic zero such that `M` is not isomorphic to `V(δ_r, r)`
for any `1 ≤ r ≤ n` (in particular, if `M ≇ V(δ_r, r)` for all `0 ≤ r ≤ n`), then `F(P_0, M)` is
an irreducible `W_n^+`-module. -/
theorem isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]
    (hnot : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
  refine ⟨fun W ↦ ?_⟩
  by_cases hWne : W = ⊥
  · exact Or.inl hWne
  · right
    by_contra hWtop
    have hW0 : W.toSubmodule ⊓ coPolyGrade K (Fin n) M 0 = ⊥ :=
      inf_coPolyGrade_zero_eq_bot_of_ne_top hWtop
    by_cases hfin : Module.Finite K M
    · obtain ⟨r, hr1, hrn, ⟨e⟩⟩ :=
        exists_fundamentalWeight_of_submodule_inf_grade_zero_eq_bot W hWne hW0
      exact (hnot r hr1 hrn).false e
    · have hnofd : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M,
          FiniteDimensional K N → N = ⊥ := fun N hNfin ↦ by
        rcases IsSimpleOrder.eq_bot_or_eq_top N with hbot | htop
        · exact hbot
        · exfalso
          apply hfin
          subst htop
          have eTop : (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) ≃ₗ[K] M :=
            Submodule.topEquiv
          exact Module.Finite.equiv eTop
      have hslice_ne : W.toSubmodule ⊓
          (tmulSlice K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M
            (WeylAlgebra.CoPolyModule.gen K (Fin n))).range ≠ ⊥ :=
        inf_tmulSlice_coPolyModule_ne_bot_of_forall_finiteDimensional_eq_bot hnofd
          (WeylAlgebra.CoPolyModule.gen_ne_zero K (Fin n)) W hWne
      have hrange_le : (tmulSlice K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M
          (WeylAlgebra.CoPolyModule.gen K (Fin n))).range ≤ coPolyGrade K (Fin n) M 0 := by
        rintro _ ⟨m, rfl⟩
        rw [tmulSlice_apply, ← WeylAlgebra.CoPolyModule.dMonomial_zero]
        exact tmul_dMonomial_mem_coPolyGrade (by simp) m
      exact hslice_ne (le_bot_iff.mp (le_trans (inf_le_inf_left _ hrange_le) hW0.le))

/-- **Lemma 5.2(1) & Theorem 5.5**: for `1 ≤ n` and any simple `gl_n(K)`-module `M` not
isomorphic to `V(δ_r, r)` (`1 ≤ r ≤ n`), `F(P_0, M)` is nontrivial, not trivial, and has height
`1`. -/
theorem wittHeight_wittTensorCoPoly_of_not_equiv_fundamental {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]
    (hnot : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) :
    let _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
      have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
      nontrivial_wittTensorCoPoly K (Fin n) M
    ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) ∧
      wittHeight K (Fin n)
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) = 1 := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
  have _ : LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
    isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hnot
  exact ⟨not_isTrivial_wittTensorCoPoly hn,
    wittHeight_wittTensorCoPoly_eq_one_of_isIrreducible hn⟩

/-- **Lemma 5.2(2)**: `F(P_0, V(δ_0, 0))` is irreducible over `W_n^+`. -/
theorem isIrreducible_wittTensorCoPoly_fundamentalZero (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] (n : ℕ) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) := by
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
    TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
  refine isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental fun r hr1 hrn ↦ ⟨fun e ↦ ?_⟩
  have hEq : exteriorPower.fundamentalWeight (K := K) 0 n =
      exteriorPower.fundamentalWeight (K := K) r n :=
    (TauCeti.nonempty_lieModuleEquiv_glIrreducible_iff
      (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
      (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)).mp ⟨e⟩
  have h0 := congrFun hEq ⟨0, by omega⟩
  simp only [exteriorPower.fundamentalWeight_apply] at h0
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
  exact zero_ne_one h0

/-- **Lemma 5.2(2) & Theorem 5.5**: for `1 ≤ n`, `F(P_0, V(δ_0, 0))` is not trivial and has height
`1`. -/
theorem wittHeight_wittTensorCoPoly_fundamentalZero {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    let _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) :=
      have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
        TauCeti.isIrreducible_glIrreducible
          (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
      have _ : Nontrivial
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
        LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) _
      nontrivial_wittTensorCoPoly K (Fin n) _
    ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) ∧
      wittHeight K (Fin n)
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) = 1 := by
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
    TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
  have _ : Nontrivial (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
    LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) _
  have _ : LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) :=
    isIrreducible_wittTensorCoPoly_fundamentalZero K n
  exact ⟨not_isTrivial_wittTensorCoPoly hn,
    wittHeight_wittTensorCoPoly_eq_one_of_isIrreducible hn⟩

/-- Canonical `W_n^+`-module structure on the co-polynomial module `P_0 = CoPolyModule K (Fin n)`
via `D ∘ p = ∑ j, (ofMvPolynomialX (D (X j)) * D_j) • p` (matching `F(P_0, K)` with trivial
`gl_n`-action). -/
structure CoPolyWittModule (K : Type*) (n : ℕ) [CommRing K] where
  /-- Underlying vector in `WeylAlgebra.CoPolyModule K (Fin n)`. -/
  ofWitt : WeylAlgebra.CoPolyModule K (Fin n)

namespace CoPolyWittModule

/-- Underlying type equivalence `CoPolyWittModule K n ≃ CoPolyModule K (Fin n)`. -/
protected def equiv (K : Type*) (n : ℕ) [CommRing K] :
    CoPolyWittModule K n ≃ WeylAlgebra.CoPolyModule K (Fin n) where
  toFun := ofWitt
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup (K : Type*) (n : ℕ) [CommRing K] :
    AddCommGroup (CoPolyWittModule K n) :=
  (CoPolyWittModule.equiv K n).addCommGroup

/-- Underlying additive equivalence `CoPolyWittModule K n ≃+ CoPolyModule K (Fin n)`. -/
protected def addEquiv (K : Type*) (n : ℕ) [CommRing K] :
    CoPolyWittModule K n ≃+ WeylAlgebra.CoPolyModule K (Fin n) where
  __ := CoPolyWittModule.equiv K n
  map_add' _ _ := rfl

instance instModule (K : Type*) (n : ℕ) [CommRing K] : Module K (CoPolyWittModule K n) :=
  (CoPolyWittModule.addEquiv K n).module K

/-- Underlying `K`-linear equivalence `CoPolyWittModule K n ≃ₗ[K] CoPolyModule K (Fin n)`. -/
def linearEquiv (K : Type*) (n : ℕ) [CommRing K] :
    CoPolyWittModule K n ≃ₗ[K] WeylAlgebra.CoPolyModule K (Fin n) where
  __ := CoPolyWittModule.addEquiv K n
  map_smul' _ _ := rfl

private lemma exteriorPower_zero_trivial {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (ω : ⋀[K]^0 (Fin n → K)) :
    ⁅A, ω⁆ = 0 := by
  have hlin : exteriorPower.glLieMap (K := K) 0 A = 0 := by
    apply exteriorPower.linearMap_ext
    ext v
    simp [exteriorPower.glLieMap_apply_ιMulti]
  have h := LinearMap.congr_fun hlin ω
  simpa only [exteriorPower.gl_lie_def, LinearMap.zero_apply] using h

/-- Canonical `K`-linear equivalence `(⋀[K]^0 (Fin n → K)) ≃ₗ[K] K`. -/
def exteriorZeroEquivBase (K : Type*) [CommRing K] (n : ℕ) :
    (⋀[K]^0 (Fin n → K)) ≃ₗ[K] K :=
  let b := (Pi.basisFun K (Fin n)).exteriorPower 0
  let u : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ s : Set.powersetCard (Fin n) 0, s = u := fun s ↦ by
    apply Subtype.ext; exact Finset.card_eq_zero.mp s.2
  { toFun := fun ω ↦ b.repr ω u
    invFun := fun c ↦ c • b u
    left_inv := fun ω ↦ by
      have h := b.sum_repr ω
      rw [Finset.sum_eq_single u] at h
      · exact h
      · intro s _ hsu; exact absurd (huniq s) hsu
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    right_inv := fun c ↦ by simp
    map_add' := fun x y ↦ by simp
    map_smul' := fun r x ↦ by simp }

/-- Canonical `K`-linear equivalence `F(P_0, ⋀^0 K^n) ≃ₗ[K] CoPolyWittModule K n`. -/
def tensorExteriorZeroLinearEquiv (K : Type*) [CommRing K] (n : ℕ) :
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^0 (Fin n → K)) ≃ₗ[K]
      CoPolyWittModule K n :=
  (WittTensorModule.linearEquiv K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
      (⋀[K]^0 (Fin n → K))).trans
    ((TensorProduct.congr (LinearEquiv.refl K _) (exteriorZeroEquivBase K n)).trans
      ((TensorProduct.rid K (WeylAlgebra.CoPolyModule K (Fin n))).trans
        (linearEquiv K n).symm))

instance instLieRingModule (K : Type*) (n : ℕ) [CommRing K] :
    LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (CoPolyWittModule K n) where
  bracket D x :=
    (tensorExteriorZeroLinearEquiv K n) ⁅D, (tensorExteriorZeroLinearEquiv K n).symm x⁆
  add_lie D₁ D₂ x := by rw [add_lie, map_add]
  lie_add D x y := by rw [map_add, lie_add, map_add]
  leibniz_lie D₁ D₂ x := by
    let e := tensorExteriorZeroLinearEquiv K n
    change e ⁅D₁, e.symm (e ⁅D₂, e.symm x⁆)⁆ =
      e ⁅⁅D₁, D₂⁆, e.symm x⁆ + e ⁅D₂, e.symm (e ⁅D₁, e.symm x⁆)⁆
    rw [e.symm_apply_apply, e.symm_apply_apply, leibniz_lie, map_add]

theorem lie_def {K : Type*} [CommRing K] {n : ℕ}
    (D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
    (x : CoPolyWittModule K n) :
    ⁅D, x⁆ =
      (tensorExteriorZeroLinearEquiv K n) ⁅D, (tensorExteriorZeroLinearEquiv K n).symm x⁆ := by
  rfl

instance instLieModule (K : Type*) (n : ℕ) [CommRing K] :
    LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (CoPolyWittModule K n) where
  smul_lie r D x := by
    rw [lie_def, lie_def, smul_lie, map_smul]
  lie_smul r D x := by
    rw [lie_def, lie_def, map_smul, lie_smul, map_smul]

theorem ofWitt_lie {K : Type*} [CommRing K] {n : ℕ}
    (D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
    (x : CoPolyWittModule K n) :
    ofWitt ⁅D, x⁆ =
      ∑ j : Fin n, (WeylAlgebra.ofMvPolynomialX K (Fin n) (D (X j)) * WeylAlgebra.D K j) •
        ofWitt x := by
  let b := (Pi.basisFun K (Fin n)).exteriorPower 0
  let u : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
  have hsymm : (tensorExteriorZeroLinearEquiv K n).symm x =
      WittTensorModule.tmul x.ofWitt (b u) := by
    dsimp only [tensorExteriorZeroLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm]
    rw [WittTensorModule.tmul_def]
    have hx : linearEquiv K n x = x.ofWitt := rfl
    rw [hx, TensorProduct.rid_symm_apply, TensorProduct.congr_symm,
      TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    simp [exteriorZeroEquivBase, b, u]
  have happly : ∀ p : WeylAlgebra.CoPolyModule K (Fin n),
      ofWitt (tensorExteriorZeroLinearEquiv K n (WittTensorModule.tmul p (b u))) = p := fun p ↦ by
    change linearEquiv K n (tensorExteriorZeroLinearEquiv K n (WittTensorModule.tmul p (b u))) = p
    dsimp only [tensorExteriorZeroLinearEquiv, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    have htmul : WittTensorModule.linearEquiv K (Fin n)
        (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^0 (Fin n → K))
        (WittTensorModule.tmul p (b u)) = p ⊗ₜ[K] (b u) := rfl
    rw [htmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul]
    have h1 : exteriorZeroEquivBase K n (b u) = 1 := by simp [exteriorZeroEquivBase, b, u]
    rw [h1, one_smul]
  rw [lie_def, hsymm, WittTensorModule.lie_tmul]
  have htriv : (∑ j : Fin n, ∑ i : Fin n,
      (WittTensorModule.tmul
        (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i (D (X j))) • x.ofWitt)
        ⁅Matrix.single i j (1 : K), b u⁆ :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (⋀[K]^0 (Fin n → K)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [exteriorPower_zero_trivial, WittTensorModule.tmul_zero_right]
  rw [htriv, add_zero, map_sum]
  change linearEquiv K n (∑ j : Fin n, tensorExteriorZeroLinearEquiv K n
    (WittTensorModule.tmul ((WeylAlgebra.ofMvPolynomialX K (Fin n) (D (X j)) * WeylAlgebra.D K j) •
      x.ofWitt) (b u))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ happly _

/-- Canonical `W_n^+`-module isomorphism `F(P_0, ⋀^0 K^n) ≃ₗ⁅K,W_n^+⁆ CoPolyWittModule K n`. -/
def tensorExteriorZeroEquiv (K : Type*) [CommRing K] (n : ℕ) :
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^0 (Fin n → K))
      ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
    CoPolyWittModule K n where
  toLinearMap := (tensorExteriorZeroLinearEquiv K n).toLinearMap
  invFun := (tensorExteriorZeroLinearEquiv K n).symm
  left_inv := (tensorExteriorZeroLinearEquiv K n).left_inv
  right_inv := (tensorExteriorZeroLinearEquiv K n).right_inv
  map_lie' {D w} := by
    change tensorExteriorZeroLinearEquiv K n ⁅D, w⁆ =
      ⁅D, tensorExteriorZeroLinearEquiv K n w⁆
    rw [lie_def, (tensorExteriorZeroLinearEquiv K n).symm_apply_apply]

/-- Over a field, `CoPolyWittModule K n` is a smooth `W_n^+`-module. -/
instance instIsSmoothWittModule (K : Type*) [Field K] (n : ℕ) :
    IsSmoothWittModule K (Fin n) (CoPolyWittModule K n) :=
  (isSmoothWittModule_congr (tensorExteriorZeroEquiv K n)).mp inferInstance

/-- Over a field, `CoPolyWittModule K n` is nontrivial. -/
instance instNontrivial (K : Type*) [Field K] (n : ℕ) :
    Nontrivial (CoPolyWittModule K n) :=
  ⟨⟨⟨WeylAlgebra.CoPolyModule.gen K (Fin n)⟩, ⟨0⟩, fun h ↦
    WeylAlgebra.CoPolyModule.gen_ne_zero K (Fin n) (congrArg ofWitt h)⟩⟩

end CoPolyWittModule

/-- **Lemma 5.2(2)**: explicit `W_n^+`-module isomorphism
`F(P_0, V(δ_0, 0)) ≃ₗ⁅K,W_n^+⁆ P_0` (`CoPolyWittModule K n`). -/
def wittTensorCoPolyFundamentalZeroEquivCoPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))
      ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
    CoPolyWittModule K n :=
  (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
    (exteriorPowerEquivGlIrreducible K n 0 (Nat.zero_le n)).symm).trans
    (CoPolyWittModule.tensorExteriorZeroEquiv K n)

/-- **Lemma 5.2(2) & Theorem 5.5**: over an algebraically closed field of characteristic zero,
`P_0` (`CoPolyWittModule K n`) is simple and smooth over `W_n^+`, and for `1 ≤ n` it is not
trivial and has height `1`. -/
theorem wittHeight_coPolyWittModule {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (CoPolyWittModule K n) ∧
      ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (CoPolyWittModule K n) ∧
      wittHeight K (Fin n) (CoPolyWittModule K n) = 1 := by
  let e := wittTensorCoPolyFundamentalZeroEquivCoPoly K n
  have _ := isIrreducible_wittTensorCoPoly_fundamentalZero K n
  have hIrr : LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (CoPolyWittModule K n) :=
    isIrreducible_of_lieModuleEquiv e
  obtain ⟨hNotTriv0, hHt0⟩ := wittHeight_wittTensorCoPoly_fundamentalZero (K := K) hn
  have hNotTriv : ¬ LieModule.IsTrivial
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (CoPolyWittModule K n) := fun htriv ↦ hNotTriv0 ⟨fun D w ↦
    e.injective ((e.toLieModuleHom.map_lie D w).trans (by rw [trivial_lie_zero, map_zero]))⟩
  have hHt : wittHeight K (Fin n) (CoPolyWittModule K n) = 1 := by
    have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
      TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
    have _ : Nontrivial (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
      LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) _
    have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) :=
      nontrivial_wittTensorCoPoly K (Fin n) _
    rw [← wittHeight_congr K (Fin n) _ e]
    exact hHt0
  exact ⟨hIrr, hNotTriv, hHt⟩

/-- `1 : gl_n` acts as scalar `(r : K)` on `⋀^r (Fin n → K)`. -/
theorem one_lie_exteriorPower_eq_smul {K : Type*} [CommRing K] {n r : ℕ}
    (ω : ⋀[K]^r (Fin n → K)) :
    ⁅(1 : Matrix (Fin n) (Fin n) K), ω⁆ = (r : K) • ω := by
  have hlin : exteriorPower.glLieMap (K := K) r (1 : Matrix (Fin n) (Fin n) K) =
      (r : K) • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.glLieMap_apply_ιMulti,
      Matrix.one_mulVec, Function.update_eq_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul K]
  have h := LinearMap.congr_fun hlin ω
  simpa only [exteriorPower.gl_lie_def, LinearMap.smul_apply, LinearMap.id_apply] using h

/-- Helper: `wittExteriorDiff` raises coPoly degree by `1`, so it sends `ker (coPolyCoeff 0)` into
elements whose degree-`0` and degree-`1` coefficients both vanish. -/
private lemma coPolyCoeff_wittExteriorDiff_eq_zero_of_deg_le_one {K : Type*} [CommRing K]
    {n r : ℕ}
    {w : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K))}
    (hw0 : coPolyCoeff K (Fin n) (⋀[K]^r (Fin n → K)) 0 w = 0)
    {α : Fin n →₀ ℕ} (hα : α.degree ≤ 1) :
    coPolyCoeff K (Fin n) (⋀[K]^(r + 1) (Fin n → K)) α (wittExteriorDiff K n r w) = 0 := by
  let g := (coPolyFinsuppEquiv K (Fin n) (⋀[K]^r (Fin n → K))).symm w
  have hw_eq : w = ∑ β ∈ g.support,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
    have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
    conv_lhs => rw [← (coPolyFinsuppEquiv K (Fin n) (⋀[K]^r (Fin n → K))).apply_symm_apply w]
    change coPolyFinsuppEquiv K (Fin n) _ g = _
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K (Fin n) _ β (g β)
  rw [hw_eq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hβne : β ≠ 0 := by
    intro h0
    have hval : g β = 0 := by
      rw [h0, ← coPolyCoeff_eq_finsuppEquiv_symm]
      exact hw0
    exact Finsupp.mem_support_iff.mp hβ hval
  have hβdeg : 1 ≤ β.degree := Nat.pos_of_ne_zero fun h0 ↦
    hβne ((Finsupp.degree_eq_zero_iff β).mp h0)
  rw [wittExteriorDiff_tmul, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, coPolyCoeff_tmul_dMonomial]
  refine ite_eq_right fun heq ↦ ?_
  have hsum : ∀ γ : Fin n →₀ ℕ, γ.degree = ∑ i : Fin n, γ i := fun γ ↦ by
    simp only [Finsupp.degree]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi
  have hdeg_add : (β + Finsupp.single k 1).degree = β.degree + 1 := by
    have h1 : (β + Finsupp.single k 1).degree =
        β.degree + (Finsupp.single k 1 : Fin n →₀ ℕ).degree := by
      rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]; rfl
    rw [h1, Finsupp.degree_single]
  rw [heq] at hdeg_add
  omega

/-- Helper: for `1 ≤ r ≤ n - 1`, `wittTildeLnExterior K n r` is a proper submodule (does not contain
`\overline{1} ⊗ (e_0 ∧ ⋯ ∧ e_{r-1})`), because
`d_r (⁅∂_{n-1}, \overline{1} ⊗ e_0 ∧ ⋯ ∧ e_{r-1}⁆) ≠ 0`. -/
private lemma wittTildeLnExterior_ne_top {K : Type*} [Field K] {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    wittTildeLnExterior K n r ≠ ⊤ := by
  intro htop
  have hrle : r ≤ n := by omega
  let ω : ⋀[K]^r (Fin n → K) := exteriorPower.firstBasisWedge r n hrle
  let u : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K)) :=
    WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) ω
  have hu : u ∈ wittTildeLnExterior K n r := by rw [htop]; trivial
  let j_last : Fin n := ⟨n - 1, by omega⟩
  have hmemL : ⁅(pderiv j_last : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
      u⁆ ∈ wittLnExterior K n r :=
    mem_wittTildeLnExterior_iff.mp hu (pderiv j_last)
  cases r with
  | zero => omega
  | succ d =>
    rw [← wittLnExteriorLieSubmodule_toSubmodule, wittLnExteriorLieSubmodule_succ] at hmemL
    obtain ⟨z, hz⟩ := hmemL
    have hd_zero : wittExteriorDiff K n (d + 1)
        ⁅(pderiv j_last : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
          u⁆ = 0 := by
      rw [← hz]
      have hcomp := LinearMap.congr_fun
        (congrArg LieModuleHom.toLinearMap (wittExteriorDiff_comp_wittExteriorDiff K n d)) z
      simpa using hcomp
    have hact : ⁅(pderiv j_last : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
        u⁆ = WittTensorModule.tmul
          (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single j_last 1)) ω := by
      dsimp only [u]
      rw [WittTensorModule.lie_pderiv_tmul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
        WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add]
    rw [hact, wittExteriorDiff_tmul] at hd_zero
    have hcoeff := congrArg (coPolyCoeff K (Fin n) (⋀[K]^(d + 2) (Fin n → K))
      (Finsupp.single j_last 2)) hd_zero
    rw [map_zero, map_sum] at hcoeff
    have hsum_val : (∑ k : Fin n, coPolyCoeff K (Fin n) (⋀[K]^(d + 2) (Fin n → K))
        (Finsupp.single j_last 2)
        (WittTensorModule.tmul
          (WeylAlgebra.D K k • WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single j_last 1))
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω))) =
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K j_last) (d + 1) ω := by
      rw [Finset.sum_eq_single j_last]
      · rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, coPolyCoeff_tmul_dMonomial]
        have h2 : Finsupp.single j_last 1 + Finsupp.single j_last 1 =
            Finsupp.single j_last 2 := by
          rw [← Finsupp.single_add]
        rw [h2, ite_eq_left rfl]
      · intro k _ hkj
        rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, coPolyCoeff_tmul_dMonomial]
        refine ite_eq_right fun heq ↦ ?_
        have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
        simp [Finsupp.single_eq_of_ne hkj] at hk
      · intro h; exact absurd (Finset.mem_univ j_last) h
    rw [hsum_val] at hcoeff
    let T : Finset (Fin n) := insert j_last (Finset.univ.filter fun i : Fin n ↦ i.val < d + 1)
    let S0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d + 1
    have hj_not : j_last ∉ S0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, j_last]
      omega
    have hS0_card : S0.card = d + 1 := by
      have heq : S0 = (Finset.range (d + 1)).attach.image fun x ↦
          (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n) := by
        ext i
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hT_card : T.card = d + 2 := by
      rw [Finset.card_insert_of_notMem hj_not, hS0_card]
    let f : Fin (d + 2) → Fin n :=
      Fin.cons j_last fun k : Fin (d + 1) ↦ Fin.castLE hrle k
    have hf_eq : (Fin.cons (stdBasisVec K j_last)
        (fun k : Fin (d + 1) ↦ (Pi.single (Fin.castLE hrle k) (1 : K) : Fin n → K))) =
        fun m : Fin (d + 2) ↦ (Pi.single (f m) (1 : K) : Fin n → K) := by
      funext m
      exact Fin.cases rfl (fun _ ↦ rfl) m
    have hord : ∀ m : Fin (d + 2),
        (T.orderEmbOfFin hT_card m : Fin n) =
          if h : m.val < d + 1 then ⟨m.val, by omega⟩ else j_last := by
      let g : Fin (d + 2) → Fin n := fun m ↦
        if h : m.val < d + 1 then ⟨m.val, by omega⟩ else j_last
      have hg_strict : StrictMono g := by
        intro a b hab
        change (g a).val < (g b).val
        dsimp only [g]
        split_ifs with ha hb hb
        · exact hab
        · simp only [j_last]; omega
        · omega
        · omega
      have hg_range : Set.range g = (T : Set (Fin n)) := by
        ext x
        simp only [Set.mem_range, Finset.mem_coe, T, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨m, rfl⟩
          dsimp only [g]
          split_ifs with hm
          · exact Or.inr hm
          · exact Or.inl rfl
        · rintro (rfl | hx)
          · refine ⟨⟨d + 1, by omega⟩, ?_⟩
            dsimp only [g]
            split_ifs with h
            · omega
            · rfl
          · refine ⟨⟨x.val, by omega⟩, ?_⟩
            dsimp only [g]
            split_ifs
            · exact Fin.ext rfl
      have hEmb : g = ⇑(T.orderEmbOfFin hT_card) :=
        Finset.orderEmbOfFin_unique hT_card (fun m ↦ by
          rw [← Finset.mem_coe, ← hg_range]; exact Set.mem_range_self m) hg_strict
      intro m
      exact (congrFun hEmb m).symm
    let σ : Equiv.Perm (Fin (d + 2)) :=
      { toFun := fun m ↦ if h : m.val = 0 then ⟨d + 1, by omega⟩ else ⟨m.val - 1, by omega⟩
        invFun := fun m ↦ if h : m.val = d + 1 then ⟨0, by omega⟩ else ⟨m.val + 1, by omega⟩
        left_inv := fun m ↦ by
          apply Fin.ext
          by_cases h0 : m.val = 0
          · simp [h0]
          · have hne : m.val - 1 ≠ d + 1 := by omega
            simp [h0, hne]; omega
        right_inv := fun m ↦ by
          apply Fin.ext
          by_cases h1 : m.val = d + 1
          · simp [h1]
          · simp [h1] }
    have hf_comp : (fun m : Fin (d + 2) ↦ (Pi.single (f m) (1 : K) : Fin n → K)) =
        (fun m : Fin (d + 2) ↦ (Pi.single (T.orderEmbOfFin hT_card m) (1 : K) : Fin n → K)) ∘
          σ := by
      funext m
      simp only [Function.comp_apply, hord]
      congr 1
      refine Fin.cases ?_ (fun k ↦ ?_) m
      · simp [f, σ]
      · have hσ : σ k.succ = ⟨k.val, by omega⟩ := by
          apply Fin.ext
          change (if h : k.succ.val = 0 then (⟨d + 1, by omega⟩ : Fin (d + 2))
            else ⟨k.succ.val - 1, by omega⟩).val = k.val
          split_ifs with h0
          · exact absurd h0 (by simp)
          · simp
        rw [hσ]
        dsimp only [f]
        rw [Fin.cons_succ]
        split_ifs with hk
        · exact Fin.ext rfl
        · exact absurd k.isLt hk
    have hwedge_ne :
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K j_last) (d + 1) ω ≠ 0 := by
      rw [show ω = exteriorPower.firstBasisWedge (d + 1) n hrle from rfl,
        exteriorPower.firstBasisWedge_eq_ιMulti, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
        hf_eq, hf_comp, (exteriorPower.ιMulti K (d + 2)).map_perm,
        ← exteriorPower.basisWedge_eq_ιMulti T hT_card]
      intro h0
      have hbasis0 : exteriorPower.basisWedge K T hT_card = 0 := by
        have h := congrArg ((Equiv.Perm.sign σ)⁻¹ • ·) h0
        rwa [inv_smul_smul, smul_zero] at h
      exact exteriorPower.basisWedge_ne_zero T hT_card hbasis0
    exact hwedge_ne hcoeff

/-- **Lemma 5.2(3)**: for `1 ≤ r ≤ n - 1` (with `2 ≤ n`),
`L_n(P_0, r) = \tilde{L}_n(P_0, r)` equals the unique maximal `W_n^+`-submodule of
`F(P_0, ⋀^r K^n)`. -/
theorem wittTildeLnExterior_eq_maximalSubmodule {K : Type*} [Field K]
    [CharZero K] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    wittTildeLnExterior K n r =
      maximalSubmoduleWittTensorCoPoly K (Fin n) (⋀[K]^r (Fin n → K)) ∧
    wittLnExteriorLieSubmodule K n r =
      maximalSubmoduleWittTensorCoPoly K (Fin n) (⋀[K]^r (Fin n → K)) := by
  have hrle : r ≤ n := by omega
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (⋀[K]^r (Fin n → K)) :=
    isIrreducible_exteriorPower K n r hrle
  let J := maximalSubmoduleWittTensorCoPoly K (Fin n) (⋀[K]^r (Fin n → K))
  have hJ_spec := isCoatom_maximalSubmoduleWittTensorCoPoly (K := K) (σ := Fin n)
    (M := ⋀[K]^r (Fin n → K)) (c := (r : K)) (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
  have hJ_ne_top : J ≠ ⊤ := hJ_spec.1.1
  have hmap_bot : J.map (wittExteriorDiff K n r) = ⊥ := by
    by_contra hne
    have hinf0 : (J.map (wittExteriorDiff K n r)).toSubmodule ⊓
        coPolyGrade K (Fin n) (⋀[K]^(r + 1) (Fin n → K)) 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨⟨w, hwJ, rfl⟩, hdeg0⟩
      apply (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(r + 1) (Fin n → K))).symm.injective
      refine Finsupp.ext fun α ↦ ?_
      rw [map_zero, Finsupp.zero_apply, ← coPolyCoeff_eq_finsuppEquiv_symm]
      by_cases hα0 : α.degree = 0
      · exact coPolyCoeff_wittExteriorDiff_eq_zero_of_deg_le_one
          (coPolyCoeff_zero_eq_zero_of_ne_top (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
            hJ_ne_top hwJ)
          (by omega)
      · exact (mem_coPolyGrade_iff.mp hdeg0) α hα0
    have hinf1_ne : (J.map (wittExteriorDiff K n r)).toSubmodule ⊓
        coPolyGrade K (Fin n) (⋀[K]^(r + 1) (Fin n → K)) 1 ≠ ⊥ :=
      inf_coPolyGrade_one_ne_bot_of_ne_bot_of_inf_zero_eq_bot
        (fun ω ↦ one_lie_exteriorPower_eq_smul ω) (J.map (wittExteriorDiff K n r)) hne hinf0
    apply hinf1_ne
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨w, hwJ, rfl⟩, hdeg1⟩
    apply (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(r + 1) (Fin n → K))).symm.injective
    refine Finsupp.ext fun α ↦ ?_
    rw [map_zero, Finsupp.zero_apply, ← coPolyCoeff_eq_finsuppEquiv_symm]
    by_cases hα1 : α.degree = 1
    · exact coPolyCoeff_wittExteriorDiff_eq_zero_of_deg_le_one
        (coPolyCoeff_zero_eq_zero_of_ne_top (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
          hJ_ne_top hwJ)
        (by omega)
    · exact (mem_coPolyGrade_iff.mp hdeg1) α hα1
  have hJ_le_L : J ≤ wittLnExteriorLieSubmodule K n r := by
    cases r with
    | zero => omega
    | succ d =>
      rw [wittLnExteriorLieSubmodule_succ]
      intro w hwJ
      have hd0 : wittExteriorDiff K n (d + 1) w = 0 := by
        have hmem : wittExteriorDiff K n (d + 1) w ∈
            J.map (wittExteriorDiff K n (d + 1)) := ⟨w, hwJ, rfl⟩
        rwa [hmap_bot, LieSubmodule.mem_bot] at hmem
      exact mem_range_wittExteriorDiff_of_mem_ker hrle hd0
        (coPolyCoeff_zero_eq_zero_of_ne_top (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
          hJ_ne_top hwJ)
  have hL_le_tilde : wittLnExteriorLieSubmodule K n r ≤ wittTildeLnExterior K n r :=
    fun w hw ↦ mem_wittTildeLnExterior_iff.mpr fun D ↦ by
      rw [← wittLnExteriorLieSubmodule_toSubmodule]
      exact (wittLnExteriorLieSubmodule K n r).lie_mem hw
  have htilde_le_J : wittTildeLnExterior K n r ≤ J :=
    hJ_spec.2 (wittTildeLnExterior K n r) (wittTildeLnExterior_ne_top hr1 hrn)
  exact ⟨le_antisymm htilde_le_J (le_trans hJ_le_L hL_le_tilde),
    le_antisymm (le_trans hL_le_tilde htilde_le_J) hJ_le_L⟩

/-- Helper: transport `maximalSubmoduleWittTensorCoPoly` along a `gl_n`-equiv `e : M₁ ≃ M₂`. -/
private lemma map_maximalSubmoduleWittTensorCoPoly {K : Type*} [Field K] {n : ℕ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [LieRingModule (Matrix (Fin n) (Fin n) K) M₁]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₂]
    (e : M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂) :
    (maximalSubmoduleWittTensorCoPoly K (Fin n) M₁).map
        (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) e).toLieModuleHom =
      maximalSubmoduleWittTensorCoPoly K (Fin n) M₂ := by
  let f := WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) e
  apply le_antisymm
  · rw [LieSubmodule.map_le_iff_le_comap, maximalSubmoduleWittTensorCoPoly_def, sSup_le_iff]
    intro W hW
    rw [← LieSubmodule.map_le_iff_le_comap, maximalSubmoduleWittTensorCoPoly_def]
    refine le_sSup ?_
    intro htop
    apply hW
    rw [eq_top_iff]
    intro x _
    have hmem : f x ∈ W.map f.toLieModuleHom := by rw [htop]; trivial
    obtain ⟨y, hyW, hyx⟩ := hmem
    exact f.injective hyx ▸ hyW
  · rw [maximalSubmoduleWittTensorCoPoly_def, sSup_le_iff]
    intro W hW
    have hcomap_ne : W.comap f.toLieModuleHom ≠ ⊤ := by
      intro htop
      apply hW
      rw [eq_top_iff]
      intro y _
      have hmem : f.symm y ∈ W.comap f.toLieModuleHom := by rw [htop]; trivial
      simpa using hmem
    have hle : W.comap f.toLieModuleHom ≤ maximalSubmoduleWittTensorCoPoly K (Fin n) M₁ := by
      rw [maximalSubmoduleWittTensorCoPoly_def]
      exact le_sSup hcomap_ne
    intro y hyW
    exact ⟨f.symm y, hle (by simpa using hyW), f.apply_symm_apply y⟩

/-- **Lemma 5.2(3)**: on `F(P_0, V(δ_r, r))` for `1 ≤ r ≤ n - 1`,
`\tilde{L}_n(P_0, r) = L_n(P_0, r)` equals the unique maximal `W_n^+`-submodule. -/
theorem wittTildeLnSubmodule_eq_maximalSubmodule {K : Type*} [Field K]
    [CharZero K] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    wittTildeLnSubmodule K n r (by omega) =
      maximalSubmoduleWittTensorCoPoly K (Fin n)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ∧
    wittLnSubmodule K n r (by omega) =
      maximalSubmoduleWittTensorCoPoly K (Fin n)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) := by
  have hExt := wittTildeLnExterior_eq_maximalSubmodule (K := K) hr1 hrn
  rw [wittTildeLnSubmodule_eq_map_wittTildeLnExterior, hExt.1,
    map_maximalSubmoduleWittTensorCoPoly]
  refine ⟨rfl, ?_⟩
  rw [wittLnSubmodule_def, hExt.2, map_maximalSubmoduleWittTensorCoPoly]

/-- **Lemma 5.2(3)**: for `1 ≤ r ≤ n - 1`,
`F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` is an irreducible `W_n^+`-module. -/
theorem isIrreducible_quotient_wittTildeLnSubmodule {K : Type*} [Field K]
    [CharZero K] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
        wittTildeLnSubmodule K n r (by omega)) := by
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
    TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)
  rw [(wittTildeLnSubmodule_eq_maximalSubmodule (K := K) hr1 hrn).1]
  exact isIrreducible_quotient_maximalSubmoduleWittTensorCoPoly
    (TauCeti.one_lie_glIrreducible_eq_smul
      (exteriorPower.isGlDominantIntegral_fundamentalWeight r n))

/-- `Nontrivial` instance helper on `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` for `1 ≤ r ≤ n - 1`.
-/
theorem nontrivial_quotient_wittTildeLnSubmodule {K : Type*} [Field K]
    [CharZero K] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
      wittTildeLnSubmodule K n r (by omega)) := by
  have _ := isIrreducible_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
  exact LieModule.nontrivial_of_isIrreducible K
    (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) _

/-- **Lemma 5.2(3) & Theorem 5.5**: for `1 ≤ r ≤ n - 1`,
`F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` is not trivial and has height `1`. -/
theorem wittHeight_quotient_wittTildeLnSubmodule {K : Type*} [Field K]
    [CharZero K] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    let _ : Nontrivial _ := nontrivial_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
    ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)) ∧
      wittHeight K (Fin n)
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)) = 1 := by
  let _ : Nontrivial _ := nontrivial_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
  have hrle : r ≤ n := by omega
  have _ := isIrreducible_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
    TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)
  have hnot_triv :
      ¬ LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r hrle) := by
    intro htriv
    have htilde_top : wittTildeLnSubmodule K n r hrle = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [mem_wittTildeLnSubmodule_iff]
      intro D
      have h0 : ⁅D, LieSubmodule.Quotient.mk' (wittTildeLnSubmodule K n r hrle) v⁆ = 0 :=
        trivial_lie_zero _ _ _ _
      rw [← (LieSubmodule.Quotient.mk' _).map_lie, LieSubmodule.Quotient.mk_eq_zero] at h0
      rw [(wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn).1,
        ← (wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn).2] at h0
      exact h0
    have hne_top : wittTildeLnSubmodule K n r hrle ≠ ⊤ := by
      rw [(wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn).1]
      exact (isCoatom_maximalSubmoduleWittTensorCoPoly
        (TauCeti.one_lie_glIrreducible_eq_smul
          (exteriorPower.isGlDominantIntegral_fundamentalWeight r n))).1.1
    exact hne_top htilde_top
  refine ⟨hnot_triv, wittHeight_eq_one_of_le_one_not_isTrivial ?_ hnot_triv⟩
  refine wittHeight_quotient_wittTensorCoPoly_le_one ?_
  rw [(wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn).1]
  exact (isCoatom_maximalSubmoduleWittTensorCoPoly
    (TauCeti.one_lie_glIrreducible_eq_smul
      (exteriorPower.isGlDominantIntegral_fundamentalWeight r n))).1.1

/-- **Lemma 5.2(4)**: for `1 ≤ n`, on `F(P_0, ⋀^n K^n)`,
`L_n(P_0, n) = ker (coPolyCoeff 0)` as `K`-subspaces. -/
theorem wittLnExterior_top_eq_ker_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (wittLnExteriorLieSubmodule K n n).toSubmodule =
      LinearMap.ker (coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) 0) := by
  cases n with
  | zero => omega
  | succ d =>
    apply le_antisymm
    · rw [wittLnExteriorLieSubmodule_succ]
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      let g := (coPolyFinsuppEquiv K (Fin (d + 1)) (⋀[K]^d (Fin (d + 1) → K))).symm z
      have hz_eq : z = ∑ β ∈ g.support,
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
        have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
        conv_lhs => rw [← (coPolyFinsuppEquiv K (Fin (d + 1)) _).apply_symm_apply z]
        change coPolyFinsuppEquiv K (Fin (d + 1)) _ g = _
        conv_lhs => rw [hg]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K (Fin (d + 1)) _ β (g β)
      rw [hz_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [wittExteriorDiff_tmul, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, coPolyCoeff_tmul_dMonomial]
      refine ite_eq_right fun h0 ↦ ?_
      have hk := congrArg (fun f : Fin (d + 1) →₀ ℕ ↦ f k) h0
      simp at hk
    · intro w hw0
      rw [wittLnExteriorLieSubmodule_succ]
      have hsub : Subsingleton (⋀[K]^(d + 2) (Fin (d + 1) → K)) := by
        have hfin : Module.finrank K (⋀[K]^(d + 2) (Fin (d + 1) → K)) = 0 := by
          rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
          exact Nat.choose_eq_zero_of_lt (by omega)
        exact Module.finrank_zero_iff.mp hfin
      have hd0 : wittExteriorDiff K (d + 1) (d + 1) w = 0 := by
        apply (coPolyFinsuppEquiv K (Fin (d + 1)) _).symm.injective
        refine Finsupp.ext fun α ↦ ?_
        exact Subsingleton.elim _ _
      exact mem_range_wittExteriorDiff_of_mem_ker le_rfl hd0 hw0

/-- **Lemma 5.2(4)**: for `1 ≤ n`, `L_n(P_0, n)` is the unique maximal
`W_n^+`-submodule of `F(P_0, V(δ_n, n))`. -/
theorem wittLnSubmodule_top_eq_maximalSubmodule {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    wittLnSubmodule K n n le_rfl =
      maximalSubmoduleWittTensorCoPoly K (Fin n)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) := by
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (⋀[K]^n (Fin n → K)) :=
    isIrreducible_exteriorPower K n n le_rfl
  have hExt : wittLnExteriorLieSubmodule K n n =
      maximalSubmoduleWittTensorCoPoly K (Fin n) (⋀[K]^n (Fin n → K)) := by
    have hspec := isCoatom_maximalSubmoduleWittTensorCoPoly (K := K) (σ := Fin n)
      (M := ⋀[K]^n (Fin n → K)) (c := (n : K)) (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
    apply le_antisymm
    · refine hspec.2 _ fun htop ↦ ?_
      have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n))
          (exteriorPower.firstBasisWedge n n le_rfl) :
            WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
              (⋀[K]^n (Fin n → K))) ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule := by
        rw [htop]; trivial
      rw [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker,
        ← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial,
        ite_eq_left rfl] at hmem
      exact exteriorPower.firstBasisWedge_ne_zero n n le_rfl hmem
    · intro w hw
      change w ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule
      rw [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker]
      exact coPolyCoeff_zero_eq_zero_of_ne_top (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
        hspec.1.1 hw
  rw [wittLnSubmodule_def, hExt, map_maximalSubmoduleWittTensorCoPoly]

/-- **Lemma 5.2(4)**: for `1 ≤ n`, the quotient
`F(P_0, V(δ_n, n)) ⧸ L_n(P_0, n)` has dimension `1` over `K`. -/
theorem finrank_quotient_wittLnSubmodule_top {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    Module.finrank K
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) ⧸
        wittLnSubmodule K n n le_rfl) = 1 := by
  let e := WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
    (exteriorPowerEquivGlIrreducible K n n le_rfl)
  let qEquiv := lieQuotEquivMap e (wittLnExteriorLieSubmodule K n n)
  rw [wittLnSubmodule_def, ← qEquiv.toLinearEquiv.finrank_eq]
  have hker := wittLnExterior_top_eq_ker_zero (K := K) hn
  have hsurj : Function.Surjective (coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) 0) := fun ω ↦
    ⟨WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) ω, by
      rw [← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial, ite_eq_left rfl]⟩
  let eLin :
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^n (Fin n → K)) ⧸
        wittLnExteriorLieSubmodule K n n) ≃ₗ[K] (⋀[K]^n (Fin n → K)) :=
    (Submodule.quotEquivOfEq _ _ hker).trans
      ((coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) 0).quotKerEquivOfSurjective hsurj)
  rw [eLin.finrank_eq, exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_self]

/-- **Lemma 5.2(4)**: for `1 ≤ n`, the 1-dimensional quotient
`F(P_0, V(δ_n, n)) ⧸ L_n(P_0, n)` is a trivial (and irreducible) `W_n^+`-module. -/
theorem isTrivial_quotient_wittLnSubmodule_top {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) ⧸
        wittLnSubmodule K n n le_rfl) :=
  isTrivial_of_finrank_eq_one K (Fin n) (finrank_quotient_wittLnSubmodule_top hn)

end Lemma5_2

end Papers.arxiv_2506_18262
