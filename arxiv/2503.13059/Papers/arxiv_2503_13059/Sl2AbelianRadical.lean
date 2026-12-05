module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Bajo, Saïd Benayadi, Hassan Oubba,
   "Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras",
   arXiv:2503.13059, https://arxiv.org/abs/2503.13059v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ignacio Bajo, Saïd Benayadi, Hassan Oubba,
"Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras",
arXiv:2503.13059 (v1), https://arxiv.org/abs/2503.13059v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_13059/README.md.
-/

public import Papers.arxiv_2503_13059.LeviDecomposition
public import TauCeti.Algebra.Lie.Sl2.Decomposition

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.LinearAlgebra.Projection

/-!
# Vanishing of $A_{BD}$-structures for $\mathfrak{sl}_2$ with Abelian Radical

This module formalizes the $\mathfrak{sl}_2$ results in Section 5 of
Bajo–Benayadi–Oubba (*Non-existence of symmetric biderivations on finite-dimensional perfect
Lie algebras*, `arXiv:2503.13059v1`):

- **Proposition 5.1 (`\label{SaidHassan}`, `exists_levi_map_F_of_isIrreducible`)**: over an
  algebraically closed field `K` of characteristic zero, if `S` is a Killing Lie algebra and `M` is
  a finite-dimensional nontrivial simple `S`-module (`LieModule.IsIrreducible K S M`,
  `¬ LieModule.IsTrivial S M`), then every $A_{BD}$-structure on
  `AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S` has the form `abelianSemiDirectProdF F` for a
  `K`-linear map `F : S →ₗ[K] M` satisfying `⁅a, F a'⁆ = ⁅a', F a⁆`. *(Erratum: the published
  statement omits the nontriviality hypothesis `¬ LieModule.IsTrivial S M`; when `M = K` is the
  1-dimensional trivial `S`-module, `(a + r) ∘ (a' + r') = r * r'` is a nonzero $A_{BD}$-structure
  not of the form `φ(a) F(a')`.)*
- **Corollary 5.1 (`\label{msimple}`, `eq_zero_of_slFinTwo_simple`)**: for `n ≠ 0`, every
  $A_{BD}$-structure on `AbelianLie (TauCeti.Sl2Std K n) ⋊⁅...⁆ SpecialLinear.sl (Fin 2) K`
  vanishes identically.
- **Proposition 5.2 (`\label{sl2}`, `eq_zero_of_isLieAbelian_of_slFinTwo` and
  `eq_zero_of_isLieAbelian_of_isSl2Triple`)**: every $A_{BD}$-structure on a finite-dimensional
  perfect Lie algebra over an algebraically closed field of characteristic zero whose radical is
  abelian and whose Levi factor is isomorphic to $\mathfrak{sl}_2$ vanishes identically.
-/

@[expose] public section

namespace Papers.arxiv_2503_13059

universe u v

open _root_.LieBiderivation _root_.LieAlgebra SemiDirectSum
open Papers.arxiv_2503_13059.LieBiderivation

section SimpleRadical

/-- Schur's lemma for finite-dimensional irreducible Lie modules over an algebraically closed
field: every `S`-module endomorphism of `M` is a scalar multiple of the identity. -/
private lemma lieModuleHom_eq_smul_id_of_isIrreducible {K S M : Type*}
    [Field K] [IsAlgClosed K] [LieRing S] [LieAlgebra K S]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule S M] [LieModule K S M] [LieModule.IsIrreducible K S M]
    (f : M →ₗ⁅K,S⁆ M) :
    ∃ c : K, ∀ m : M, f m = c • m := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K S M
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.toLinearMap
  let N : LieSubmodule K S M :=
    { toSubmodule := LinearMap.ker (f.toLinearMap - c • LinearMap.id)
      lie_mem := fun {x m} hm ↦ by
        change m ∈ LinearMap.ker (f.toLinearMap - c • LinearMap.id) at hm
        change ⁅x, m⁆ ∈ LinearMap.ker (f.toLinearMap - c • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hm ⊢
        have hm' : f m = c • m := hm
        exact (f.map_lie x m).trans (by rw [hm', lie_smul]) }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    apply hc
    ext v
    rw [Module.End.genEigenspace_one]
    simp only [Submodule.mem_bot]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ zero_mem _⟩
    have hmem : v ∈ N := hv
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hmem
  have _ : Nontrivial N :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hN_ne (LieSubmodule.toSubmodule_injective h))
  have htop : N = ⊤ := LieSubmodule.eq_top_of_isIrreducible (R := K) (L := S) (M := M) N
  refine ⟨c, fun m ↦ ?_⟩
  have hm : m ∈ N := by rw [htop]; trivial
  change m ∈ LinearMap.ker (f.toLinearMap - c • LinearMap.id) at hm
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hm
  exact hm

/-- **Proposition 5.1**: over an algebraically closed field `K` of
characteristic zero, if `S` is a Killing Lie algebra and `M` is a finite-dimensional nontrivial
simple `S`-module (`LieModule.IsIrreducible K S M`, `¬ LieModule.IsTrivial S M`), then every
$A_{BD}$-structure `φ` on `AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S` has the form
`abelianSemiDirectProdF F` for a `K`-linear map `F : S →ₗ[K] M` satisfying
`∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆`.

*(Erratum note)*: the published statement omits that the nonzero simple `S`-module `R(g)` must be
nontrivial (`¬ LieModule.IsTrivial S M`); for 1-dimensional trivial `M = K`,
`(a + r) ∘ (a' + r') = r * r'` is a nonzero $A_{BD}$-structure not of the form `φ(a) F(a')`. -/
theorem exists_levi_map_F_of_isIrreducible {K : Type u} {S M : Type v}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule S M] [LieModule K S M]
    [LieModule.IsIrreducible K S M] (hM_nontriv : ¬ LieModule.IsTrivial S M)
    {φ : (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S)}
    (hφ : IsABDStructure φ) :
    ∃ F : S →ₗ[K] M, φ = abelianSemiDirectProdF F ∧ ∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆ := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K S M
  obtain ⟨F, G, Δ, hφ_eq, hF, hΔ_symm, hGF, hΔG⟩ := isABDStructure_abelianSemiDirect_iff.mp hφ
  have hmax_bot : LieModule.maxTrivSubmodule K S M = ⊥ := by
    by_contra hne
    have _ : Nontrivial (LieModule.maxTrivSubmodule K S M) :=
      Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hne (LieSubmodule.toSubmodule_injective h))
    have htop := LieSubmodule.eq_top_of_isIrreducible (R := K) (L := S) (M := M)
      (LieModule.maxTrivSubmodule K S M)
    apply hM_nontriv
    refine ⟨fun a m ↦ ?_⟩
    have hm : m ∈ LieModule.maxTrivSubmodule K S M := by rw [htop]; trivial
    exact (LieModule.mem_maxTrivSubmodule K S M m).mp hm a
  have hG_scalar : ∀ a : S, ∃ c : K, ∀ r : M, ⁅a, G r⁆ = c • r := by
    intro a
    let Ta : M →ₗ⁅K,S⁆ M :=
      { toFun := fun r ↦ ⁅a, G r⁆
        map_add' := fun r₁ r₂ ↦ by rw [map_add, lie_add]
        map_smul' := fun c r ↦ by rw [map_smul, lie_smul]; rfl
        map_lie' := fun {a' r} ↦ hGF a a' r }
    exact lieModuleHom_eq_smul_id_of_isIrreducible Ta
  choose cG hcG using hG_scalar
  have hcG_triple : ∀ {h e f : S}, IsSl2Triple h e f → cG h = 0 ∧ cG e = 0 ∧ cG f = 0 := by
    intro h e f t
    by_cases htriv_t : LieModule.IsTrivial (t.toLieSubalgebra K) M
    · have h0 : ∀ x ∈ t.toLieSubalgebra K, ∀ r : M, ⁅x, r⁆ = 0 := fun x hx r ↦
        htriv_t.trivial ⟨x, hx⟩ r
      obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
      have hh0 : cG h = 0 := smul_left_injective K hm₀ (by
        dsimp; rw [zero_smul, ← hcG h m₀]; exact h0 h t.h_mem_toLieSubalgebra (G m₀))
      have he0 : cG e = 0 := smul_left_injective K hm₀ (by
        dsimp; rw [zero_smul, ← hcG e m₀]; exact h0 e t.e_mem_toLieSubalgebra (G m₀))
      have hf0 : cG f = 0 := smul_left_injective K hm₀ (by
        dsimp; rw [zero_smul, ← hcG f m₀]; exact h0 f t.f_mem_toLieSubalgebra (G m₀))
      exact ⟨hh0, he0, hf0⟩
    · let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) M :=
        LieRingModule.compLieHom M (t.toLieHom K)
      let _ : LieModule K (SpecialLinear.sl (Fin 2) K) M :=
        LieModule.compLieHom M (t.toLieHom K)
      obtain ⟨k, N, n, hint, hn⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv K M
      have hex_pos : ∃ i : Fin k, n i ≠ 0 := by
        by_contra! hall
        apply htriv_t
        refine ⟨fun ⟨x, hx⟩ m ↦ ?_⟩
        rw [← TauCeti.sum_coe_internalProjection
          hint.submodule_iSupIndep hint.submodule_iSup_eq_top m]
        simp only [lie_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        obtain ⟨a₁, a₂, a₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hx
        have hNi_zero : ∀ (y : SpecialLinear.sl (Fin 2) K) (v : N i), ⁅y, v⁆ = 0 := by
          intro y v
          let ei := (hn i).some
          apply ei.injective
          have hlie : ei ⁅y, v⁆ = ⁅y, ei v⁆ := ei.map_lie'
          rw [hlie, map_zero]
          have hni0 : n i = 0 := hall i
          generalize hw : ei v = w
          clear hlie hw v
          revert w
          rw [hni0]
          intro w
          have hw_eq : w = (TauCeti.Sl2Std.basis K 0).repr w 0 • TauCeti.Sl2Std.basis K 0 0 := by
            simpa using ((TauCeti.Sl2Std.basis K 0).sum_repr w).symm
          have hy := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle y
            (zero_ne_one : (0 : Fin 2) ≠ 1)
          have hlast : (0 : Fin 1) = Fin.last 0 := rfl
          rw [hw_eq, hy, ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one,
            ← TauCeti.slFinTwoBasis_two, lie_smul, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
            TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.lie_slFinTwoBasis_one,
            TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.raise_basis_zero,
            TauCeti.Sl2Std.diag_basis, hlast, TauCeti.Sl2Std.lower_basis_last]
          simp
        let vi : N i :=
          TauCeti.internalProjection hint.submodule_iSupIndep hint.submodule_iSup_eq_top i m
        have he_vi : ⁅e, (vi : M)⁆ = 0 := by
          have := hNi_zero (TauCeti.slFinTwoBasis K 0) vi
          have hcoe := congrArg Subtype.val this
          change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 0), (vi : M)⁆ = ((0 : N i) : M) at hcoe
          rw [IsSl2Triple.toLieHom_slFinTwoBasis] at hcoe
          simpa using hcoe
        have hf_vi : ⁅f, (vi : M)⁆ = 0 := by
          have := hNi_zero (TauCeti.slFinTwoBasis K 1) vi
          have hcoe := congrArg Subtype.val this
          change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 1), (vi : M)⁆ = ((0 : N i) : M) at hcoe
          rw [IsSl2Triple.toLieHom_slFinTwoBasis] at hcoe
          simpa using hcoe
        have hh_vi : ⁅h, (vi : M)⁆ = 0 := by
          have := hNi_zero (TauCeti.slFinTwoBasis K 2) vi
          have hcoe := congrArg Subtype.val this
          change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 2), (vi : M)⁆ = ((0 : N i) : M) at hcoe
          rw [IsSl2Triple.toLieHom_slFinTwoBasis] at hcoe
          simpa using hcoe
        have hact : ⁅(⟨a₁ • e + a₂ • f + a₃ • ⁅e, f⁆, hx⟩ : ↥(t.toLieSubalgebra K)),
            (vi : M)⁆ = ⁅a₁ • e + a₂ • f + a₃ • ⁅e, f⁆, (vi : M)⁆ := rfl
        rw [hact, t.lie_e_f, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
          he_vi, hf_vi, hh_vi]
        simp
      obtain ⟨i, hni⟩ := hex_pos
      let ei := (hn i).some
      let v₀ : M := (ei.symm (TauCeti.Sl2Std.basis K (n i) 0) : M)
      let vₙ : M := (ei.symm (TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))) : M)
      have he_v₀ : ⁅e, v₀⁆ = 0 := by
        have h1 : ⁅TauCeti.slFinTwoBasis K 0, TauCeti.Sl2Std.basis K (n i) 0⁆ = 0 := by
          rw [TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis_zero]
        have h2 := congrArg (fun w : N i ↦ (w : M))
          (ei.symm.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis K 0)
            (TauCeti.Sl2Std.basis K (n i) 0)).symm
        rw [h1, map_zero (ei.symm.toLieModuleHom :
          TauCeti.Sl2Std K (n i) →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ N i),
          ZeroMemClass.coe_zero] at h2
        change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 0), v₀⁆ = 0 at h2
        rw [IsSl2Triple.toLieHom_slFinTwoBasis] at h2
        exact h2
      have hh_v₀ : ⁅h, v₀⁆ = ((n i : ℕ) : K) • v₀ := by
        have h1 : ⁅TauCeti.slFinTwoBasis K 2, TauCeti.Sl2Std.basis K (n i) 0⁆ =
            ((n i : ℕ) : K) • TauCeti.Sl2Std.basis K (n i) 0 := by
          rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]
          simp
        have h2 := congrArg (fun w : N i ↦ (w : M))
          (ei.symm.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis K 2)
            (TauCeti.Sl2Std.basis K (n i) 0)).symm
        rw [h1, map_smul, LieSubmodule.coe_smul] at h2
        change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 2), v₀⁆ = ((n i : ℕ) : K) • v₀ at h2
        rw [IsSl2Triple.toLieHom_slFinTwoBasis] at h2
        exact h2
      have hf_vₙ : ⁅f, vₙ⁆ = 0 := by
        have h1 : ⁅TauCeti.slFinTwoBasis K 1,
            TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))⁆ = 0 := by
          rw [TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lower_basis_last]
        have h2 := congrArg (fun w : N i ↦ (w : M))
          (ei.symm.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis K 1)
            (TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)))).symm
        rw [h1, map_zero (ei.symm.toLieModuleHom :
          TauCeti.Sl2Std K (n i) →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ N i),
          ZeroMemClass.coe_zero] at h2
        change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 1), vₙ⁆ = 0 at h2
        rw [IsSl2Triple.toLieHom_slFinTwoBasis] at h2
        exact h2
      have hh_vₙ : ⁅h, vₙ⁆ = (-((n i : ℕ) : K)) • vₙ := by
        have h1 : ⁅TauCeti.slFinTwoBasis K 2,
            TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))⁆ =
            (-((n i : ℕ) : K)) • TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)) := by
          rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]
          have hsub : ((n i : ℕ) : K) - 2 * ((Fin.last (n i) : ℕ) : K) = -((n i : ℕ) : K) := by
            simp; ring
          rw [hsub]
        have h2 := congrArg (fun w : N i ↦ (w : M))
          (ei.symm.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis K 2)
            (TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)))).symm
        rw [h1, map_smul, LieSubmodule.coe_smul] at h2
        change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 2), vₙ⁆ = (-((n i : ℕ) : K)) • vₙ at h2
        rw [IsSl2Triple.toLieHom_slFinTwoBasis] at h2
        exact h2
      have he_vₙ : ⁅e, vₙ⁆ = ((n i : ℕ) : K) •
          (ei.symm (TauCeti.Sl2Std.basis K (n i) ⟨n i - 1, by omega⟩) : M) := by
        have h1 : ⁅TauCeti.slFinTwoBasis K 0,
            TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))⁆ =
            ((n i : ℕ) : K) • TauCeti.Sl2Std.basis K (n i) ⟨n i - 1, by omega⟩ := by
          rw [TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis]
          simp
        have h2 := congrArg (fun w : N i ↦ (w : M))
          (ei.symm.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis K 0)
            (TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)))).symm
        rw [h1, map_smul, LieSubmodule.coe_smul] at h2
        change ⁅t.toLieHom K (TauCeti.slFinTwoBasis K 0), vₙ⁆ = ((n i : ℕ) : K) •
          (ei.symm (TauCeti.Sl2Std.basis K (n i) ⟨n i - 1, by omega⟩) : M) at h2
        rw [IsSl2Triple.toLieHom_slFinTwoBasis] at h2
        exact h2
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have hb0 : TauCeti.Sl2Std.basis K (n i) 0 = 0 := by
          apply ei.symm.injective
          apply Subtype.ext
          rw [map_zero ei.symm, ZeroMemClass.coe_zero]
          exact h0
        exact (TauCeti.Sl2Std.basis K (n i)).ne_zero 0 hb0
      have hvₙ_ne : vₙ ≠ 0 := by
        intro h0
        have hbn : TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)) = 0 := by
          apply ei.symm.injective
          apply Subtype.ext
          rw [map_zero ei.symm, ZeroMemClass.coe_zero]
          exact h0
        exact (TauCeti.Sl2Std.basis K (n i)).ne_zero (Fin.last (n i)) hbn
      have hc_br (a b : S) (r : M) : cG ⁅a, b⁆ • r = cG b • ⁅a, r⁆ - cG a • ⁅b, r⁆ := by
        have hleib := leibniz_lie a b (G r)
        have hbr : ⁅⁅a, b⁆, G r⁆ = ⁅a, ⁅b, G r⁆⁆ - ⁅b, ⁅a, G r⁆⁆ := eq_sub_of_add_eq hleib.symm
        rw [← hcG ⁅a, b⁆ r, hbr, hcG b r, hcG a r, lie_smul, lie_smul]
      have hrel_he (r : M) : ((2 : K) * cG e) • r = cG e • ⁅h, r⁆ - cG h • ⁅e, r⁆ := by
        have h1 := hc_br h e r
        rw [t.lie_h_e_smul K, ← hcG ((2 : K) • e) r, smul_lie, hcG e r, smul_smul] at h1
        exact h1
      have hrel_hf (r : M) : ((-2 : K) * cG f) • r = cG f • ⁅h, r⁆ - cG h • ⁅f, r⁆ := by
        have h1 := hc_br h f r
        have hhf : ⁅h, f⁆ = (-2 : K) • f := by
          rw [t.lie_h_f_nsmul, neg_smul, two_smul, ← two_smul K f]
        rw [hhf, ← hcG ((-2 : K) • f) r, smul_lie, hcG f r, smul_smul] at h1
        exact h1
      have hch_zero : cG h = 0 := by
        have h1 := hrel_he vₙ
        rw [hh_vₙ, he_vₙ, smul_smul, smul_smul] at h1
        have h2 : ((2 : K) * cG e - cG e * -((n i : ℕ) : K)) •
            TauCeti.Sl2Std.basis K (n i) (Fin.last (n i)) =
            (-(cG h * ((n i : ℕ) : K))) •
            TauCeti.Sl2Std.basis K (n i) ⟨n i - 1, by omega⟩ := by
          apply ei.symm.injective
          apply Subtype.ext
          simp only [map_smul, LieSubmodule.coe_smul]
          change ((2 : K) * cG e - cG e * -((n i : ℕ) : K)) • vₙ =
            (-(cG h * ((n i : ℕ) : K))) •
              (ei.symm (TauCeti.Sl2Std.basis K (n i) ⟨n i - 1, by omega⟩) : M)
          rw [sub_smul, neg_smul, h1]
          abel
        have hcoord := congrArg (fun w : TauCeti.Sl2Std K (n i) ↦ w ⟨n i - 1, by omega⟩) h2
        have hidx_ne : (⟨n i - 1, by omega⟩ : Fin (n i + 1)) ≠ Fin.last (n i) := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        simp only [TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.basis_apply, hidx_ne, ↓reduceIte,
          mul_zero, mul_one] at hcoord
        have hmul : cG h * ((n i : ℕ) : K) = 0 := neg_eq_zero.mp hcoord.symm
        exact (mul_eq_zero.mp hmul).resolve_right (Nat.cast_ne_zero.mpr hni)
      have hce_zero : cG e = 0 := by
        have h1 := hrel_he v₀
        rw [hh_v₀, he_v₀, hch_zero, zero_smul, sub_zero, smul_smul] at h1
        have heq1 : (2 : K) * cG e = cG e * ((n i : ℕ) : K) := smul_left_injective K hv₀_ne h1
        have h2 := hrel_he vₙ
        rw [hh_vₙ, he_vₙ, hch_zero, zero_smul, sub_zero, smul_smul] at h2
        have heq2 : (2 : K) * cG e = cG e * (-((n i : ℕ) : K)) := smul_left_injective K hvₙ_ne h2
        have hsum : (4 : K) * cG e = 0 := by linear_combination heq1 + heq2
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
      have hcf_zero : cG f = 0 := by
        have h1 := hrel_hf v₀
        rw [hh_v₀, hch_zero, zero_smul, sub_zero, smul_smul] at h1
        have heq1 : (-2 : K) * cG f = cG f * ((n i : ℕ) : K) := smul_left_injective K hv₀_ne h1
        have h2 := hrel_hf vₙ
        rw [hh_vₙ, hf_vₙ, hch_zero, zero_smul, sub_zero, smul_smul] at h2
        have heq2 : (-2 : K) * cG f = cG f * (-((n i : ℕ) : K)) := smul_left_injective K hvₙ_ne h2
        have hsum : (-4 : K) * cG f = 0 := by linear_combination heq1 + heq2
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
      exact ⟨hch_zero, hce_zero, hcf_zero⟩
  obtain ⟨x₀, _⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K S
  have hG_zero : G = 0 := by
    ext r
    have hGr_mem : G r ∈ LieModule.maxTrivSubmodule K S M := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro a
      have ha_mem : a ∈ (⊤ : Submodule K S) := Submodule.mem_top
      rw [← IsKilling.span_isSl2Triple_eq_top (LieSubalgebra.engel K x₀)] at ha_mem
      induction ha_mem using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨h', e', f', t, rfl | rfl | rfl⟩
        · rw [hcG x r, (hcG_triple t).1, zero_smul]
        · rw [hcG x r, (hcG_triple t).2.1, zero_smul]
        · rw [hcG x r, (hcG_triple t).2.2, zero_smul]
      | zero => simp
      | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_lie, hx, smul_zero]
    rw [hmax_bot, LieSubmodule.mem_bot] at hGr_mem
    exact hGr_mem
  have hΔ_scalar : ∀ r : M, ∃ d : K, ∀ r' : M, Δ r r' = d • r' := by
    intro r
    let Δr : M →ₗ⁅K, S⁆ M :=
      { toFun := fun r' ↦ Δ r r'
        map_add' := fun r₁ r₂ ↦ map_add (Δ r) r₁ r₂
        map_smul' := fun c r' ↦ map_smul (Δ r) c r'
        map_lie' := fun {a r'} ↦ hΔG a r r' }
    exact lieModuleHom_eq_smul_id_of_isIrreducible Δr
  choose dΔ hdΔ using hΔ_scalar
  have hfinrank_gt_one : 1 < Module.finrank K M := by
    by_contra hle
    have hfr1 : Module.finrank K M = 1 :=
      le_antisymm (not_lt.mp hle) (Module.finrank_pos_iff.mpr inferInstance)
    obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : M)
    have hspan_v₀ : Submodule.span K ({v₀} : Set M) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_singleton hv₀_ne).trans hfr1.symm)
    have hlam : ∀ a : S, ∃ c : K, ⁅a, v₀⁆ = c • v₀ := by
      intro a
      have hmem : ⁅a, v₀⁆ ∈ Submodule.span K ({v₀} : Set M) := by rw [hspan_v₀]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, hc.symm⟩
    choose lam hlam using hlam
    apply hM_nontriv
    refine ⟨fun a m ↦ ?_⟩
    have hm : m ∈ Submodule.span K ({v₀} : Set M) := by rw [hspan_v₀]; trivial
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [lie_smul]
    have hbr_zero : ∀ x : S, ⁅x, v₀⁆ = 0 := by
      intro x
      have hx : x ∈ (⊤ : LieIdeal K S) := trivial
      rw [← TauCeti.derivedSeries_one_eq_top_of_isKilling K S] at hx
      change x ∈ (⁅(⊤ : LieIdeal K S), (⊤ : LieIdeal K S)⁆ : LieIdeal K S).toSubmodule at hx
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨u, _, w, _, rfl⟩
        change ⁅⁅u, w⁆, v₀⁆ = 0
        have hbr : ⁅⁅u, w⁆, v₀⁆ = ⁅u, ⁅w, v₀⁆⁆ - ⁅w, ⁅u, v₀⁆⁆ :=
          eq_sub_of_add_eq (leibniz_lie u w v₀).symm
        rw [hbr, hlam w, hlam u, lie_smul, lie_smul, hlam u, hlam w,
          smul_smul, smul_smul, mul_comm (lam w) (lam u), sub_self]
      | zero => simp
      | add u w _ _ hu hw => rw [add_lie, hu, hw, add_zero]
      | smul c u _ hu => rw [smul_lie, hu, smul_zero]
    rw [hbr_zero a, smul_zero]
  have hΔ_zero : Δ = 0 := by
    ext r r'
    have hne_top : Submodule.span K ({r} : Set M) ≠ ⊤ := by
      intro htop
      have hle : Module.finrank K (Submodule.span K ({r} : Set M)) ≤ 1 := by
        by_cases hr0 : r = 0
        · rw [hr0, Submodule.span_singleton_eq_bot.mpr rfl]; simp
        · rw [finrank_span_singleton hr0]
      rw [htop, finrank_top] at hle
      omega
    obtain ⟨w, hw_notMem⟩ : ∃ w : M, w ∉ Submodule.span K ({r} : Set M) := by
      by_contra! hall
      apply hne_top
      exact eq_top_iff.mpr fun x _ ↦ hall x
    have hdr_zero : dΔ r = 0 := by
      by_contra hdr
      have hsymm : dΔ r • w = dΔ w • r := by
        rw [← hdΔ r w, ← hdΔ w r, hΔ_symm r w]
      apply hw_notMem
      rw [Submodule.mem_span_singleton]
      refine ⟨(dΔ r)⁻¹ * dΔ w, ?_⟩
      calc ((dΔ r)⁻¹ * dΔ w) • r
          = (dΔ r)⁻¹ • (dΔ w • r) := mul_smul _ _ _
        _ = (dΔ r)⁻¹ • (dΔ r • w) := by rw [hsymm]
        _ = ((dΔ r)⁻¹ * dΔ r) • w := (mul_smul _ _ _).symm
        _ = w := by rw [inv_mul_cancel₀ hdr, one_smul]
    simp only [hdΔ r r', hdr_zero, zero_smul, LinearMap.zero_apply]
  refine ⟨F, ?_, hF⟩
  ext z₁ z₂ <;>
    simp [hφ_eq, hG_zero, hΔ_zero, abelianSemiDirectProdF_def, abelianSemiDirectProd_def]

/-- **Corollary 5.1**: for `n ≠ 0`, every $A_{BD}$-structure on the
semidirect product of `SpecialLinear.sl (Fin 2) K` with the `(n + 1)`-dimensional simple module
`TauCeti.Sl2Std K n` (endowed with trivial Lie bracket) vanishes identically. -/
theorem eq_zero_of_slFinTwo_simple {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0)
    {φ : (AbelianLie (TauCeti.Sl2Std K n) ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n)⁆ SpecialLinear.sl (Fin 2) K) →ₗ[K]
      (AbelianLie (TauCeti.Sl2Std K n) ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n)⁆ SpecialLinear.sl (Fin 2) K) →ₗ[K]
      (AbelianLie (TauCeti.Sl2Std K n) ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n)⁆ SpecialLinear.sl (Fin 2) K)}
    (hφ : IsABDStructure φ) :
    φ = 0 := by
  have _ : IsKilling K (SpecialLinear.sl (Fin 2) K) :=
    (hasTrivialRadical_iff_isKilling K (SpecialLinear.sl (Fin 2) K)).mp inferInstance
  have hM_nontriv : ¬ LieModule.IsTrivial (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K n) := by
    intro htriv
    have h0 := htriv.trivial (TauCeti.slFinTwoBasis K 2) (TauCeti.Sl2Std.basis K n 0)
    rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis] at h0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, sub_zero,
      smul_eq_zero, Nat.cast_eq_zero] at h0
    rcases h0 with rfl | hb0
    · exact hn rfl
    · exact (TauCeti.Sl2Std.basis K n).ne_zero 0 hb0
  obtain ⟨F, rfl, hF⟩ := exists_levi_map_F_of_isIrreducible hM_nontriv hφ
  by_contra hne
  obtain ⟨a, a', ha⟩ := (abelianSemiDirectProdF_ne_zero_iff F).mp hne
  exact ha (lie_apply_eq_zero_of_lie_apply_comm_sl2Std hF a a')

end SimpleRadical

section Sl2AbelianRadical

/-- **Proposition 5.2 (`\label{sl2}`, semidirect model)**: over an algebraically closed field `K` of
characteristic zero, if `M` is a finite-dimensional `SpecialLinear.sl (Fin 2) K`-module such that
`AbelianLie M ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) M⁆ SpecialLinear.sl (Fin 2) K`
is perfect, then every $A_{BD}$-structure on it vanishes identically. -/
theorem eq_zero_of_isLieAbelian_of_slFinTwo {K : Type u} {M : Type v}
    [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
    [LieModule K (SpecialLinear.sl (Fin 2) K) M]
    (hL : derivedSeries K (AbelianLie M ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) M⁆
      SpecialLinear.sl (Fin 2) K) 1 = ⊤)
    {φ : (AbelianLie M ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) M⁆
        SpecialLinear.sl (Fin 2) K) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) M⁆
        SpecialLinear.sl (Fin 2) K) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) M⁆
        SpecialLinear.sl (Fin 2) K)}
    (hφ : IsABDStructure φ) :
    φ = 0 := by
  have _ : IsKilling K (SpecialLinear.sl (Fin 2) K) :=
    (hasTrivialRadical_iff_isKilling K (SpecialLinear.sl (Fin 2) K)).mp inferInstance
  obtain ⟨F, G, Δ, hφ_eq, hF, hΔ_symm, hGF, hΔG⟩ := isABDStructure_abelianSemiDirect_iff.mp hφ
  have hcomm : ⁅(⊤ : LieIdeal K (SpecialLinear.sl (Fin 2) K)),
      (⊤ : LieSubmodule K (SpecialLinear.sl (Fin 2) K) M)⁆ = ⊤ :=
    AbelianLie.derivedSeries_one_semiDirect_eq_top_iff_of_isKilling.mp hL
  have hmax_bot : LieModule.maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) M = ⊥ :=
    disjoint_top.mp (hcomm ▸
      (LieModule.isCompl_lie_top_maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) M).symm.disjoint)
  obtain ⟨k, N, n, hint, hn⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv K M
  let hQi := hint.submodule_iSupIndep
  let hQt := hint.submodule_iSup_eq_top
  let p (i : Fin k) : M →ₗ[K] N i := TauCeti.internalProjection hQi hQt i
  have hp_lie (i : Fin k) (X : SpecialLinear.sl (Fin 2) K) (m : M) :
      p i ⁅X, m⁆ = ⁅X, p i m⁆ := by
    apply Subtype.ext
    change (TauCeti.internalProjection hQi hQt i ⁅X, m⁆ : M) = ⁅X, (p i m : M)⁆
    conv_lhs => rw [← TauCeti.sum_coe_internalProjection hQi hQt m]
    simp only [lie_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · exact congrArg Subtype.val
        (TauCeti.internalProjection_apply_of_mem hQi hQt ((N i).lie_mem (p i m).2))
    · intro j _ hji
      exact TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne hQi hQt hji
        ((N j).lie_mem (p j m).2)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hni_ne_zero (i : Fin k) : n i ≠ 0 := by
    intro hni0
    let ei := (hn i).some
    let v : N i := ei.symm (TauCeti.Sl2Std.basis K (n i) 0)
    have hv_triv : ∀ y : SpecialLinear.sl (Fin 2) K, ⁅y, (v : M)⁆ = 0 := by
      intro y
      have hy_ni : ⁅y, v⁆ = 0 := by
        apply ei.injective
        have hlie : ei ⁅y, v⁆ = ⁅y, ei v⁆ := ei.map_lie'
        have heiv : ei v = TauCeti.Sl2Std.basis K (n i) 0 := ei.apply_symm_apply _
        rw [hlie, heiv, map_zero ei]
        generalize hw : TauCeti.Sl2Std.basis K (n i) 0 = w
        clear hlie heiv hw ei v
        revert w
        rw [hni0]
        intro w
        have hw_eq : w = (TauCeti.Sl2Std.basis K 0).repr w 0 • TauCeti.Sl2Std.basis K 0 0 := by
          simpa using ((TauCeti.Sl2Std.basis K 0).sum_repr w).symm
        have hy := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle y
          (zero_ne_one : (0 : Fin 2) ≠ 1)
        have hlast : (0 : Fin 1) = Fin.last 0 := rfl
        rw [hw_eq, hy, ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one,
          ← TauCeti.slFinTwoBasis_two, lie_smul, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
          TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.lie_slFinTwoBasis_one,
          TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.raise_basis_zero,
          TauCeti.Sl2Std.diag_basis, hlast, TauCeti.Sl2Std.lower_basis_last]
        simp
      exact congrArg Subtype.val hy_ni
    have hv_mem : (v : M) ∈ LieModule.maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) M :=
      (LieModule.mem_maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) M (v : M)).mpr hv_triv
    rw [hmax_bot, LieSubmodule.mem_bot] at hv_mem
    have hb0 : TauCeti.Sl2Std.basis K (n i) 0 = 0 := by
      apply ei.symm.injective
      apply Subtype.ext
      rw [map_zero ei.symm, ZeroMemClass.coe_zero]
      exact hv_mem
    exact (TauCeti.Sl2Std.basis K (n i)).ne_zero 0 hb0
  have hF_zero (a a' : SpecialLinear.sl (Fin 2) K) : ⁅a, F a'⁆ = 0 := by
    rw [← TauCeti.sum_coe_internalProjection hQi hQt ⁅a, F a'⁆]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let ei := (hn i).some
    let Fi : SpecialLinear.sl (Fin 2) K →ₗ[K] TauCeti.Sl2Std K (n i) :=
      ei.toLinearMap ∘ₗ p i ∘ₗ F
    have hcomm (X Y : SpecialLinear.sl (Fin 2) K) :
        ei ⁅X, p i (F Y)⁆ = ⁅X, ei (p i (F Y))⁆ := ei.map_lie'
    have hFi_comm (X Y : SpecialLinear.sl (Fin 2) K) : ⁅X, Fi Y⁆ = ⁅Y, Fi X⁆ := by
      change ⁅X, ei (p i (F Y))⁆ = ⁅Y, ei (p i (F X))⁆
      rw [← hcomm X Y, ← hcomm Y X, ← hp_lie i X, ← hp_lie i Y, hF X Y]
    have hz : ⁅a, ei (p i (F a'))⁆ = 0 :=
      lie_apply_eq_zero_of_lie_apply_comm_sl2Std hFi_comm a a'
    rw [← hcomm a a', ← hp_lie i a] at hz
    exact congrArg Subtype.val (ei.injective (hz.trans (map_zero ei).symm))
  let e₀ := TauCeti.slFinTwoBasis K 0
  let f₀ := TauCeti.slFinTwoBasis K 1
  have hGe_zero (m : M) : ⁅e₀, G m⁆ = 0 := by
    rw [← TauCeti.sum_coe_internalProjection hQi hQt ⁅e₀, G m⁆]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← TauCeti.sum_coe_internalProjection hQi hQt m]
    simp only [map_sum, lie_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let ei := (hn i).some
    let ej := (hn j).some
    let Dij : TauCeti.Sl2Std K (n i) →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K (n j) :=
      { toFun := fun v ↦ ej (p j ⁅e₀, G (ei.symm v)⁆)
        map_add' := fun v₁ v₂ ↦ by simp [map_add, lie_add]
        map_smul' := fun c v ↦ by simp [map_smul, lie_smul]
        map_lie' := fun {b v} ↦ by
          have h1 : (ei.symm ⁅b, v⁆ : M) = ⁅b, (ei.symm v : M)⁆ :=
            congrArg Subtype.val (ei.symm.map_lie' (m := v))
          rw [h1, hGF e₀ b (ei.symm v), hp_lie j b]
          exact ej.map_lie' }
    let v_last := TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))
    have hDij_last : Dij v_last = 0 := by
      have hlow : TauCeti.Sl2Std.lower K (n j) (Dij v_last) = 0 := by
        rw [← TauCeti.Sl2Std.lie_slFinTwoBasis_one, ← Dij.map_lie,
          TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lower_basis_last, map_zero]
      have hraise_form : Dij v_last =
          TauCeti.Sl2Std.raise K (n j) (ej (p j (G (ei.symm v_last)))) := by
        change ej (p j ⁅e₀, G (ei.symm v_last)⁆) = _
        rw [hp_lie j e₀]
        have h2 : ej ⁅e₀, p j (G (ei.symm v_last))⁆ =
            ⁅e₀, ej (p j (G (ei.symm v_last)))⁆ := ej.map_lie'
        rw [h2, TauCeti.Sl2Std.lie_slFinTwoBasis_zero]
      have hlast_coord : (Dij v_last) (Fin.last (n j)) = 0 := by
        rw [hraise_form, TauCeti.Sl2Std.raise_apply]
        simp
      rw [TauCeti.Sl2Std.eq_smul_basis_last_of_lower_eq_zero hlow, hlast_coord, zero_smul]
    have hker_eq : (LinearMap.ker Dij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) = ⊤ := by
      let K_sub : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K (n i)) :=
        { toSubmodule := LinearMap.ker Dij.toLinearMap
          lie_mem := fun {b v} hv ↦ by
            have hv' : Dij v = 0 := hv
            change Dij ⁅b, v⁆ = 0
            rw [Dij.map_lie, hv', lie_zero] }
      have hne_bot : K_sub ≠ ⊥ := by
        intro hbot
        have hmem : v_last ∈ K_sub := hDij_last
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact (TauCeti.Sl2Std.basis K (n i)).ne_zero (Fin.last (n i)) hmem
      have _ : Nontrivial K_sub :=
        Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hne_bot (LieSubmodule.toSubmodule_injective h))
      exact congrArg LieSubmodule.toSubmodule
        (LieSubmodule.eq_top_of_isIrreducible (R := K) (L := SpecialLinear.sl (Fin 2) K)
          (M := TauCeti.Sl2Std K (n i)) K_sub)
    have hDij_zero : Dij (ei (p i m)) = 0 := by
      have hm_mem : ei (p i m) ∈
          (LinearMap.ker Dij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) := by
        rw [hker_eq]; trivial
      exact LinearMap.mem_ker.mp hm_mem
    have hpj_zero : p j ⁅e₀, G (p i m)⁆ = 0 := by
      apply ej.injective
      rw [map_zero]
      simpa [Dij, ei] using hDij_zero
    exact congrArg Subtype.val hpj_zero
  have hGf_zero (m : M) : ⁅f₀, G m⁆ = 0 := by
    rw [← TauCeti.sum_coe_internalProjection hQi hQt ⁅f₀, G m⁆]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← TauCeti.sum_coe_internalProjection hQi hQt m]
    simp only [map_sum, lie_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let ei := (hn i).some
    let ej := (hn j).some
    let Dij : TauCeti.Sl2Std K (n i) →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K (n j) :=
      { toFun := fun v ↦ ej (p j ⁅f₀, G (ei.symm v)⁆)
        map_add' := fun v₁ v₂ ↦ by simp [map_add, lie_add]
        map_smul' := fun c v ↦ by simp [map_smul, lie_smul]
        map_lie' := fun {b v} ↦ by
          have h1 : (ei.symm ⁅b, v⁆ : M) = ⁅b, (ei.symm v : M)⁆ :=
            congrArg Subtype.val (ei.symm.map_lie' (m := v))
          rw [h1, hGF f₀ b (ei.symm v), hp_lie j b]
          exact ej.map_lie' }
    let v_zero := TauCeti.Sl2Std.basis K (n i) 0
    have hDij_zero_vec : Dij v_zero = 0 := by
      have hraise : TauCeti.Sl2Std.raise K (n j) (Dij v_zero) = 0 := by
        rw [← TauCeti.Sl2Std.lie_slFinTwoBasis_zero, ← Dij.map_lie,
          TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis_zero, map_zero]
      have hlow_form : Dij v_zero =
          TauCeti.Sl2Std.lower K (n j) (ej (p j (G (ei.symm v_zero)))) := by
        change ej (p j ⁅f₀, G (ei.symm v_zero)⁆) = _
        rw [hp_lie j f₀]
        have h2 : ej ⁅f₀, p j (G (ei.symm v_zero))⁆ =
            ⁅f₀, ej (p j (G (ei.symm v_zero)))⁆ := ej.map_lie'
        rw [h2, TauCeti.Sl2Std.lie_slFinTwoBasis_one]
      have hzero_coord : (Dij v_zero) 0 = 0 := by
        rw [hlow_form, TauCeti.Sl2Std.lower_apply]
        simp
      rw [TauCeti.Sl2Std.eq_smul_basis_zero_of_raise_eq_zero hraise, hzero_coord, zero_smul]
    have hker_eq : (LinearMap.ker Dij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) = ⊤ := by
      let K_sub : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K (n i)) :=
        { toSubmodule := LinearMap.ker Dij.toLinearMap
          lie_mem := fun {b v} hv ↦ by
            have hv' : Dij v = 0 := hv
            change Dij ⁅b, v⁆ = 0
            rw [Dij.map_lie, hv', lie_zero] }
      have hne_bot : K_sub ≠ ⊥ := by
        intro hbot
        have hmem : v_zero ∈ K_sub := hDij_zero_vec
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact (TauCeti.Sl2Std.basis K (n i)).ne_zero 0 hmem
      have _ : Nontrivial K_sub :=
        Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hne_bot (LieSubmodule.toSubmodule_injective h))
      exact congrArg LieSubmodule.toSubmodule
        (LieSubmodule.eq_top_of_isIrreducible (R := K) (L := SpecialLinear.sl (Fin 2) K)
          (M := TauCeti.Sl2Std K (n i)) K_sub)
    have hDij_zero : Dij (ei (p i m)) = 0 := by
      have hm_mem : ei (p i m) ∈
          (LinearMap.ker Dij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) := by
        rw [hker_eq]; trivial
      exact LinearMap.mem_ker.mp hm_mem
    have hpj_zero : p j ⁅f₀, G (p i m)⁆ = 0 := by
      apply ej.injective
      rw [map_zero]
      simpa [Dij, ei] using hDij_zero
    exact congrArg Subtype.val hpj_zero
  have hG_zero : ∀ (a : SpecialLinear.sl (Fin 2) K) (m : M), ⁅a, G m⁆ = 0 := by
    intro a m
    have ha := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle a
      (zero_ne_one : (0 : Fin 2) ≠ 1)
    rw [ha, ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one,
      ← TauCeti.slFinTwoBasis_two, ← TauCeti.lie_slFinTwoBasis_zero_one]
    simp only [add_lie, smul_lie]
    have hleib := leibniz_lie e₀ f₀ (G m)
    have hbr : ⁅⁅e₀, f₀⁆, G m⁆ = ⁅e₀, ⁅f₀, G m⁆⁆ - ⁅f₀, ⁅e₀, G m⁆⁆ := eq_sub_of_add_eq hleib.symm
    change a.val 0 1 • ⁅e₀, G m⁆ + a.val 1 0 • ⁅f₀, G m⁆ + a.val 0 0 • ⁅⁅e₀, f₀⁆, G m⁆ = 0
    rw [hbr, hGe_zero, hGf_zero, lie_zero, lie_zero, sub_self, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero]
  have hΔ_gen_zero (l : Fin k) :
      Δ ((hn l).some.symm (TauCeti.Sl2Std.basis K (n l) 0) : M) = 0 := by
    let el := (hn l).some
    let rl : M := (el.symm (TauCeti.Sl2Std.basis K (n l) 0) : M)
    have herl : ⁅e₀, rl⁆ = 0 := by
      have h1 : ⁅e₀, TauCeti.Sl2Std.basis K (n l) 0⁆ = 0 := by
        rw [TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis_zero]
      have h2 := congrArg (fun w : N l ↦ (w : M))
        (el.symm.toLieModuleHom.map_lie e₀ (TauCeti.Sl2Std.basis K (n l) 0))
      rw [h1, map_zero] at h2
      exact h2.symm
    ext m
    rw [LinearMap.zero_apply, ← TauCeti.sum_coe_internalProjection hQi hQt (Δ rl m)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← TauCeti.sum_coe_internalProjection hQi hQt m]
    simp only [map_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let ei := (hn i).some
    let ej := (hn j).some
    let Γij : TauCeti.Sl2Std K (n i) →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K (n j) :=
      { toFun := fun v ↦ ej (p j (Δ rl (ei.symm v)))
        map_add' := fun v₁ v₂ ↦ by simp [map_add]
        map_smul' := fun c v ↦ by simp [map_smul]
        map_lie' := fun {b v} ↦ by
          have h1 : (ei.symm ⁅b, v⁆ : M) = ⁅b, (ei.symm v : M)⁆ :=
            congrArg Subtype.val (ei.symm.map_lie' (m := v))
          rw [h1, hΔG b rl (ei.symm v), hp_lie j b]
          exact ej.map_lie' }
    let v_last := TauCeti.Sl2Std.basis K (n i) (Fin.last (n i))
    have hΓij_last : Γij v_last = 0 := by
      have hlow : TauCeti.Sl2Std.lower K (n j) (Γij v_last) = 0 := by
        rw [← TauCeti.Sl2Std.lie_slFinTwoBasis_one, ← Γij.map_lie,
          TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lower_basis_last, map_zero]
      have hraise : TauCeti.Sl2Std.raise K (n j) (Γij v_last) = 0 := by
        rw [← TauCeti.Sl2Std.lie_slFinTwoBasis_zero]
        change ⁅e₀, ej (p j (Δ rl (ei.symm v_last)))⁆ = 0
        have hstep : ej ⁅e₀, p j (Δ rl (ei.symm v_last))⁆ = 0 := by
          rw [← hp_lie j e₀, hΔ_symm rl (ei.symm v_last),
            ← hΔG e₀ (ei.symm v_last) rl, herl, map_zero, map_zero, map_zero]
        have hcomm : ej ⁅e₀, p j (Δ rl (ei.symm v_last))⁆ =
            ⁅e₀, ej (p j (Δ rl (ei.symm v_last)))⁆ := ej.map_lie'
        exact hcomm.symm.trans hstep
      have h1 := TauCeti.Sl2Std.eq_smul_basis_last_of_lower_eq_zero hlow
      have h2 := TauCeti.Sl2Std.eq_smul_basis_zero_of_raise_eq_zero hraise
      have h0_ne_last : (0 : Fin (n j + 1)) ≠ Fin.last (n j) := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact hni_ne_zero j hval.symm
      have hlast_coord : (Γij v_last) (Fin.last (n j)) = 0 := by
        rw [h2, TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.basis_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne_last.symm), mul_zero]
      rw [h1, hlast_coord, zero_smul]
    have hker_eq : (LinearMap.ker Γij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) = ⊤ := by
      let K_sub : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K (n i)) :=
        { toSubmodule := LinearMap.ker Γij.toLinearMap
          lie_mem := fun {b v} hv ↦ by
            have hv' : Γij v = 0 := hv
            change Γij ⁅b, v⁆ = 0
            rw [Γij.map_lie, hv', lie_zero] }
      have hne_bot : K_sub ≠ ⊥ := by
        intro hbot
        have hmem : v_last ∈ K_sub := hΓij_last
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact (TauCeti.Sl2Std.basis K (n i)).ne_zero (Fin.last (n i)) hmem
      have _ : Nontrivial K_sub :=
        Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hne_bot (LieSubmodule.toSubmodule_injective h))
      exact congrArg LieSubmodule.toSubmodule
        (LieSubmodule.eq_top_of_isIrreducible (R := K) (L := SpecialLinear.sl (Fin 2) K)
          (M := TauCeti.Sl2Std K (n i)) K_sub)
    have hΓij_zero : Γij (ei (p i m)) = 0 := by
      have hm_mem : ei (p i m) ∈
          (LinearMap.ker Γij.toLinearMap : Submodule K (TauCeti.Sl2Std K (n i))) := by
        rw [hker_eq]; trivial
      exact LinearMap.mem_ker.mp hm_mem
    have hpj_zero : p j (Δ rl (p i m)) = 0 := by
      apply ej.injective
      rw [map_zero]
      simpa [Γij, ei] using hΓij_zero
    exact congrArg Subtype.val hpj_zero
  have hΔ_zero : Δ = 0 := by
    let N₀ : LieSubmodule K (SpecialLinear.sl (Fin 2) K) M :=
      { toSubmodule := LinearMap.ker Δ
        lie_mem := fun {b r} hr ↦ by
          change r ∈ LinearMap.ker Δ at hr
          change ⁅b, r⁆ ∈ LinearMap.ker Δ
          rw [LinearMap.mem_ker] at hr ⊢
          ext r'
          rw [LinearMap.zero_apply, hΔ_symm ⁅b, r⁆ r', hΔG b r' r, hΔ_symm r' r, hr,
            LinearMap.zero_apply, lie_zero] }
    have hN_le : ∀ l : Fin k, N l ≤ N₀ := by
      intro l
      let el := (hn l).some
      let rl : N l := el.symm (TauCeti.Sl2Std.basis K (n l) 0)
      have hrl_ne : rl ≠ 0 := by
        intro h0
        have hb0 := congrArg el h0
        rw [el.apply_symm_apply] at hb0
        have hel0 : el 0 = 0 := map_zero el
        rw [hel0] at hb0
        exact (TauCeti.Sl2Std.basis K (n l)).ne_zero 0 hb0
      let M_sub : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K (n l)) :=
        { toSubmodule := Submodule.map el.toLinearMap
            (Submodule.comap (N l).subtype N₀.toSubmodule)
          lie_mem := fun {b w} hw ↦ by
            rcases hw with ⟨v, hv, rfl⟩
            refine ⟨⁅b, v⁆, N₀.lie_mem hv, el.toLieModuleHom.map_lie b v⟩ }
      have hne_bot : M_sub ≠ ⊥ := by
        intro hbot
        have hmem : el rl ∈ M_sub := ⟨rl, hΔ_gen_zero l, rfl⟩
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact hrl_ne (el.injective (hmem.trans (map_zero el).symm))
      have _ : Nontrivial M_sub :=
        Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hne_bot (LieSubmodule.toSubmodule_injective h))
      have htop := LieSubmodule.eq_top_of_isIrreducible (R := K)
        (L := SpecialLinear.sl (Fin 2) K) (M := TauCeti.Sl2Std K (n l)) M_sub
      intro x hx
      have hx' : el ⟨x, hx⟩ ∈ M_sub := by rw [htop]; trivial
      rcases hx' with ⟨v, hv, hveq⟩
      have hveq' : v = ⟨x, hx⟩ := el.injective hveq
      subst hveq'
      exact hv
    have hN₀_top : N₀.toSubmodule = ⊤ := eq_top_iff.mpr (hQt ▸ iSup_le hN_le)
    ext r r'
    have hr : r ∈ N₀.toSubmodule := by rw [hN₀_top]; trivial
    exact LinearMap.congr_fun hr r'
  ext z₁ z₂ <;> simp [hφ_eq, hF_zero, hG_zero, hΔ_zero]

/-- **Proposition 5.2**: over an algebraically closed field `K` of characteristic
zero, every $A_{BD}$-structure on a finite-dimensional perfect Lie algebra `L` with abelian
radical and a Levi complement `S` spanned by an $\mathfrak{sl}_2$-triple `t` vanishes
identically. -/
theorem eq_zero_of_isLieAbelian_of_isSl2Triple {K : Type u} {L : Type v}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [IsLieAbelian (radical K L)]
    {S : LieSubalgebra K L} (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    {h e f : S} (t : IsSl2Triple h e f) (ht_top : t.toLieSubalgebra K = ⊤)
    (hL : derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) :
    φ = 0 := by
  let e_sl2 : SpecialLinear.sl (Fin 2) K ≃ₗ⁅K⁆ S :=
    ((t.toLieSubalgebraEquiv K).trans
      (LieEquiv.ofEq (t.toLieSubalgebra K) (⊤ : LieSubalgebra K S)
        (congrArg SetLike.coe ht_top))).trans LieSubalgebra.topEquiv
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) ↥(radical K L) :=
    LieRingModule.compLieHom ↥(radical K L) e_sl2.toLieHom
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) ↥(radical K L) :=
    LieModule.compLieHom ↥(radical K L) e_sl2.toLieHom
  let ψ_sl2 : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆
      LieDerivation K (AbelianLie ↥(radical K L)) (AbelianLie ↥(radical K L)) :=
    AbelianLie.lieHom K (SpecialLinear.sl (Fin 2) K) ↥(radical K L)
  let e_ab := AbelianLie.ofLinearEquiv K ↥(radical K L)
  let e_sd := (radical K L).semiDirectSumEquiv S hS
  let e_tot : (AbelianLie ↥(radical K L) ⋊⁅ψ_sl2⁆ SpecialLinear.sl (Fin 2) K) ≃ₗ⁅K⁆ L :=
    { toFun := fun z ↦ ((e_ab.symm z.left : ↥(radical K L)) : L) + ((e_sl2 z.right : ↥S) : L)
      invFun := fun x ↦ ⟨e_ab (e_sd.symm x).left, e_sl2.symm (e_sd.symm x).right⟩
      left_inv := fun z ↦ by
        let z' : ↥(radical K L) ⋊⁅(radical K L).ad.comp S.incl⁆ ↥S :=
          ⟨e_ab.symm z.left, e_sl2 z.right⟩
        have hz' : e_sd z' =
            ((e_ab.symm z.left : ↥(radical K L)) : L) + ((e_sl2 z.right : ↥S) : L) :=
          LieIdeal.semiDirectSumEquiv_apply (radical K L) S hS z'
        have heq :
            e_sd.symm
              (((e_ab.symm z.left : ↥(radical K L)) : L) + ((e_sl2 z.right : ↥S) : L)) = z' := by
          rw [← hz', e_sd.symm_apply_apply]
        dsimp
        rw [heq]
        ext <;> simp [z']
      right_inv := fun x ↦ by
        have h := e_sd.apply_symm_apply x
        rw [LieIdeal.semiDirectSumEquiv_apply] at h
        simpa using h
      map_add' := fun z₁ z₂ ↦ by
        change ((e_ab.symm (z₁.left + z₂.left) : ↥(radical K L)) : L) +
            ((e_sl2 (z₁.right + z₂.right) : ↥S) : L) =
          (((e_ab.symm z₁.left : ↥(radical K L)) : L) + ((e_sl2 z₁.right : ↥S) : L)) +
            (((e_ab.symm z₂.left : ↥(radical K L)) : L) + ((e_sl2 z₂.right : ↥S) : L))
        rw [map_add, LieSubmodule.coe_add, map_add]
        change ((e_ab.symm z₁.left : ↥(radical K L)) : L) +
            ((e_ab.symm z₂.left : ↥(radical K L)) : L) +
            (((e_sl2 z₁.right : ↥S) : L) + ((e_sl2 z₂.right : ↥S) : L)) = _
        abel
      map_smul' := fun c z ↦ by
        change ((e_ab.symm (c • z.left) : ↥(radical K L)) : L) +
            ((e_sl2 (c • z.right) : ↥S) : L) =
          c • (((e_ab.symm z.left : ↥(radical K L)) : L) + ((e_sl2 z.right : ↥S) : L))
        rw [map_smul, SetLike.val_smul, map_smul, SetLike.val_smul, smul_add]
      map_lie' := fun {z₁ z₂} ↦ by
        have hrad_ab : IsLieAbelian (radical K L) := inferInstance
        have hr0 : ⁅((e_ab.symm z₁.left : ↥(radical K L)) : L),
            ((e_ab.symm z₂.left : ↥(radical K L)) : L)⁆ = 0 := by
          have := hrad_ab.trivial (e_ab.symm z₁.left) (e_ab.symm z₂.left)
          exact congrArg Subtype.val this
        have h1 : ((e_ab.symm ⁅z₁, z₂⁆.left : ↥(radical K L)) : L) =
            ⁅((e_sl2 z₁.right : ↥S) : L), ((e_ab.symm z₂.left : ↥(radical K L)) : L)⁆ -
              ⁅((e_sl2 z₂.right : ↥S) : L), ((e_ab.symm z₁.left : ↥(radical K L)) : L)⁆ := by
          have hl : ⁅z₁, z₂⁆.left = ψ_sl2 z₁.right z₂.left - ψ_sl2 z₂.right z₁.left := by
            simp [sub_eq_add_neg]
          rw [hl, map_sub, LieSubmodule.coe_sub]
          rfl
        have h2 : ((e_sl2 ⁅z₁, z₂⁆.right : ↥S) : L) =
            ⁅((e_sl2 z₁.right : ↥S) : L), ((e_sl2 z₂.right : ↥S) : L)⁆ := by
          change ((e_sl2 ⁅z₁.right, z₂.right⁆ : ↥S) : L) = _
          rw [e_sl2.map_lie]
          rfl
        rw [h1, h2, add_lie, lie_add, lie_add, hr0, zero_add,
          ← lie_skew ((e_sl2 z₂.right : ↥S) : L) ((e_ab.symm z₁.left : ↥(radical K L)) : L)]
        abel }
  let φ' :=
    (e_tot.symm.toLinearEquiv.arrowCongr e_tot.symm.toLinearEquiv).toLinearMap ∘ₗ
      φ ∘ₗ e_tot.symm.symm.toLinearEquiv.toLinearMap
  have hφ' : IsABDStructure φ' := hφ.congr e_tot.symm
  have hL'_perf : derivedSeries K (AbelianLie ↥(radical K L) ⋊⁅ψ_sl2⁆
      SpecialLinear.sl (Fin 2) K) 1 = ⊤ := by
    have hmap := LieIdeal.derivedSeries_map_eq 1 e_tot.symm.surjective
    rw [hL] at hmap
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : e_tot.symm (e_tot z) ∈ derivedSeries K (AbelianLie ↥(radical K L) ⋊⁅ψ_sl2⁆
        SpecialLinear.sl (Fin 2) K) 1 := by
      rw [← hmap]
      exact LieSubmodule.subset_lieSpan ⟨e_tot z, trivial, rfl⟩
    simpa using hz
  have hφ'_zero : φ' = 0 := eq_zero_of_isLieAbelian_of_slFinTwo hL'_perf hφ'
  ext x y
  have hxy := LinearMap.congr_fun₂ hφ'_zero (e_tot.symm x) (e_tot.symm y)
  have hy : e_tot.symm.toLinearEquiv.symm (e_tot.symm y) = y := e_tot.apply_symm_apply y
  have hxy' : e_tot.symm (φ x y) = 0 := by simpa [φ', hy] using hxy
  exact e_tot.symm.injective (hxy'.trans (map_zero e_tot.symm).symm)

end Sl2AbelianRadical

end Papers.arxiv_2503_13059
