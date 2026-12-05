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

public import PaperLib.Algebra.Lie.Biderivation.KillingVanishing

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Whitehead

/-!
# Levi Decomposition Characterization of $A_{BD}$-Structures

Let `K` be a field of characteristic zero and `L` a finite-dimensional Lie `K`-algebra equipped
with a Levi decomposition `L = R(L) ⊕ S` (`IsCompl (LieAlgebra.radical K L).toSubmodule
S.toSubmodule`), or an external semidirect sum `R₀ ⋊⁅ψ⁆ S` of a finite-dimensional solvable Lie
algebra `R₀` by a Killing Lie algebra `S`. Because every $A_{BD}$-structure `φ` on `L` takes values
in `LieAlgebra.radical K L`, its left multiplications define radical-valued Lie derivations.

This module formalizes the complete structural decomposition of ideal-valued derivations and
$A_{BD}$-structures along Levi decompositions and semidirect sums:

1. **Ideal- and radical-valued derivations on split Lie algebras and semidirect sums**:
   a linear map `D` into a complemented ideal `I` (in particular `LieAlgebra.radical R L`) or into
   the ideal factor `R₀` of `R₀ ⋊⁅ψ⁆ S` is a Lie derivation if and only if `D (a + r) = f a + d r`
   for a Lie derivation `d` of `I` and a `1`-cocycle `f : S → I` satisfying
   `d ⁅a, r⁆ = ⁅a, d r⁆ + ⁅f a, r⁆` (`exists_lieDerivation_ideal_iff`,
   `exists_lieDerivation_radical_iff`, `exists_lieDerivation_semiDirectSum_iff`).
2. **Whitehead's first lemma and canonical `K`-linear inner splitting**:
   for a Killing Lie algebra `S` and a finite-dimensional `S`-module `M` in characteristic zero,
   every `1`-cocycle `f : S → M` has the form `f a = ⁅a, m⁆` (`exists_eq_lie_of_leibniz`,
   `exists_eq_lie_radical_of_leibniz`, `exists_eq_apply_of_semiDirect_leibniz`), with a unique
   representative in `⁅⊤, ⊤⁆` realized by the `K`-linear equivalence `innerCommutatorEquiv` and
   linear splitting `innerSplitting`.
3. **Solvable radical and $(F, G, \Delta)$-product on semidirect sums**:
   identification `LieAlgebra.radical K (R₀ ⋊⁅ψ⁆ S) = (projr ψ).ker`
   (`radical_semiDirectSum_eq_ker_projr`, `radical_semiDirectSum_eq_ker_projr_of_isKilling`), the
   bilinear product constructor `semiDirectProd`, and its algebraic $A_{BD}$-criterion
   `isABDStructure_semiDirectProd_iff` over arbitrary commutative rings.
4. **Levi decomposition of $A_{BD}$-structures**:
   full characterization of $A_{BD}$-structures in terms of linear maps `F : S → R(L)`,
   `G : R(L) → R(L)`, and `Δ : R(L) → LieDerivation K R(L) R(L)` satisfying the five compatibility
   identities, both for internal Levi complements (`isABDStructure_iff_exists_levi_maps`) and for
   external semidirect sums (`isABDStructure_semiDirectSum_iff`).
5. **Abelian-radical specialization and explicit nontrivial $A_{BD}$-constructors**:
   when the radical is abelian, `Δ` ranges in `Module.End K R(L)` and the five identities simplify
   to four (`isABDStructure_iff_exists_levi_maps_of_isLieAbelian`,
   `isABDStructure_semiDirectSum_iff_of_isLieAbelian`, `isABDStructure_abelianSemiDirect_iff`),
   yielding the three explicit nontrivial $A_{BD}$-structure families `abelianSemiDirectProdF`,
   `abelianSemiDirectProdG`, and `abelianSemiDirectProdDelta` on
   `AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S`.

## Main declarations

* `LieBiderivation.exists_lieDerivation_ideal_iff`,
  `LieBiderivation.exists_lieDerivation_radical_iff`,
  `LieBiderivation.exists_lieDerivation_semiDirectSum_iff`.
* `LieBiderivation.innerCommutatorEquiv`, `LieBiderivation.innerSplitting`,
  `LieBiderivation.isKilling_of_isCompl_radical`,
  `LieBiderivation.exists_eq_lie_of_leibniz`,
  `LieBiderivation.exists_eq_lie_radical_of_leibniz`,
  `LieBiderivation.exists_eq_apply_of_semiDirect_leibniz`.
* `LieBiderivation.radical_semiDirectSum_eq_ker_projr`,
  `LieBiderivation.radical_semiDirectSum_eq_ker_projr_of_isKilling`,
  `LieBiderivation.semiDirectProd`, `LieBiderivation.isABDStructure_semiDirectProd_iff`.
* `LieBiderivation.isABDStructure_iff_exists_levi_maps`,
  `LieBiderivation.isABDStructure_semiDirectSum_iff`.
* `LieBiderivation.isABDStructure_iff_exists_levi_maps_of_isLieAbelian`,
  `LieBiderivation.isABDStructure_semiDirectSum_iff_of_isLieAbelian`,
  `LieBiderivation.abelianSemiDirectProd`,
  `LieBiderivation.isABDStructure_abelianSemiDirectProd_iff`,
  `LieBiderivation.isABDStructure_abelianSemiDirect_iff`.
* `LieBiderivation.abelianSemiDirectProdF`,
  `LieBiderivation.isABDStructure_abelianSemiDirectProdF_iff`,
  `LieBiderivation.abelianSemiDirectProdF_ne_zero_iff`,
  `LieBiderivation.abelianSemiDirectProdF_ne_zero_iff_notMem`,
  `LieBiderivation.abelianSemiDirectProdG`,
  `LieBiderivation.isABDStructure_abelianSemiDirectProdG_iff`,
  `LieBiderivation.abelianSemiDirectProdG_ne_zero_iff`,
  `LieBiderivation.abelianSemiDirectProdG_ne_zero_iff_notMem`,
  `LieBiderivation.abelianSemiDirectProdDelta`,
  `LieBiderivation.isABDStructure_abelianSemiDirectProdDelta_iff`,
  `LieBiderivation.abelianSemiDirectProdDelta_ne_zero_iff`.

## Source correspondence

* `arXiv:2503.13059v1`, Section 3:
  - `\label{lemma21}` (Lemma 3.2) — `LieBiderivation.exists_lieDerivation_ideal_iff`,
    `LieBiderivation.exists_lieDerivation_radical_iff`,
    `LieBiderivation.exists_lieDerivation_semiDirectSum_iff`.
  - `\label{rema1}` (Remark 3.1) — `LieBiderivation.innerCommutatorEquiv`,
    `LieBiderivation.innerSplitting`, `LieBiderivation.isKilling_of_isCompl_radical`,
    `LieBiderivation.exists_eq_lie_of_leibniz`,
    `LieBiderivation.exists_eq_lie_radical_of_leibniz`,
    `LieBiderivation.exists_eq_apply_of_semiDirect_leibniz`.
  - `\label{proposition21}` (Proposition 3.1) — `LieBiderivation.semiDirectProd`,
    `LieBiderivation.isABDStructure_semiDirectProd_iff`,
    `LieBiderivation.isABDStructure_iff_exists_levi_maps`,
    `LieBiderivation.isABDStructure_semiDirectSum_iff`.
  - `\label{corol21}` (Corollary 3.1) —
    `LieBiderivation.isABDStructure_iff_exists_levi_maps_of_isLieAbelian`,
    `LieBiderivation.isABDStructure_semiDirectSum_iff_of_isLieAbelian`,
    `LieBiderivation.abelianSemiDirectProd`,
    `LieBiderivation.isABDStructure_abelianSemiDirect_iff`.
  - `\label{rema22}` (Remark 3.2) —
    `LieBiderivation.abelianSemiDirectProdF`,
    `LieBiderivation.isABDStructure_abelianSemiDirectProdF_iff`,
    `LieBiderivation.abelianSemiDirectProdF_ne_zero_iff`,
    `LieBiderivation.abelianSemiDirectProdF_ne_zero_iff_notMem`,
    `LieBiderivation.abelianSemiDirectProdG`,
    `LieBiderivation.isABDStructure_abelianSemiDirectProdG_iff`,
    `LieBiderivation.abelianSemiDirectProdG_ne_zero_iff`,
    `LieBiderivation.abelianSemiDirectProdG_ne_zero_iff_notMem`,
    `LieBiderivation.abelianSemiDirectProdDelta`,
    `LieBiderivation.isABDStructure_abelianSemiDirectProdDelta_iff`,
    `LieBiderivation.abelianSemiDirectProdDelta_ne_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13059

open _root_.LieBiderivation

namespace LieBiderivation

/-! ### 1. Ideal- and radical-valued derivations on split Lie algebras and semidirect sums -/

section IdealDerivations

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Let `I` be a Lie ideal of `L` and `S` a complementary Lie subalgebra
(`IsCompl I.toSubmodule S.toSubmodule`). An `R`-linear map `D : L →ₗ[R] ↥I` is the underlying linear
map of a Lie derivation `LieDerivation R L ↥I` if and only if there exist `R`-linear maps
`d : ↥I →ₗ[R] ↥I` and `f : ↥S →ₗ[R] ↥I` such that:
1. `D ((a : L) + (r : L)) = f a + d r`,
2. `d ⁅r, r'⁆ = ⁅d r, r'⁆ + ⁅r, d r'⁆`,
3. `f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆`,
4. `d ⁅a, r⁆ = ⁅a, d r⁆ + ⁅f a, r⁆`,
for all `a, a' : ↥S` and `r, r' : ↥I`. -/
theorem exists_lieDerivation_ideal_iff {I : LieIdeal R L} {S : LieSubalgebra R L}
    (hIS : IsCompl I.toSubmodule S.toSubmodule) (D : L →ₗ[R] ↥I) :
    (∃ D' : LieDerivation R L ↥I, (D' : L →ₗ[R] ↥I) = D) ↔
      ∃ (d : ↥I →ₗ[R] ↥I) (f : ↥S →ₗ[R] ↥I),
        (∀ (a : ↥S) (r : ↥I), D ((a : L) + (r : L)) = f a + d r) ∧
        (∀ r r' : ↥I, d ⁅r, r'⁆ = ⁅d r, r'⁆ + ⁅r, d r'⁆) ∧
        (∀ a a' : ↥S, f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆) ∧
        (∀ (a : ↥S) (r : ↥I), d ⁅a, r⁆ = ⁅a, d r⁆ + ⁅f a, r⁆) := by
  constructor
  · rintro ⟨D', rfl⟩
    refine ⟨(D' : L →ₗ[R] ↥I) ∘ₗ I.toSubmodule.subtype,
      (D' : L →ₗ[R] ↥I) ∘ₗ S.toSubmodule.subtype,
      fun a r ↦ map_add D' (a : L) (r : L),
      fun r r' ↦ Subtype.ext ?_,
      fun a a' ↦ Subtype.ext ?_,
      fun a r ↦ Subtype.ext ?_⟩
    · change (D' ⁅(r : L), (r' : L)⁆ : L) = ⁅(D' (r : L) : L), (r' : L)⁆ +
        ⁅(r : L), (D' (r' : L) : L)⁆
      rw [D'.apply_lie_eq_sub, LieSubmodule.coe_sub, LieSubmodule.coe_bracket,
        LieSubmodule.coe_bracket, ← lie_skew (D' (r : L) : L) (r' : L)]
      abel
    · change (D' ⁅(a : L), (a' : L)⁆ : L) = ⁅(a : L), (D' (a' : L) : L)⁆ -
        ⁅(a' : L), (D' (a : L) : L)⁆
      rw [D'.apply_lie_eq_sub]
      rfl
    · change (D' ⁅(a : L), (r : L)⁆ : L) = ⁅(a : L), (D' (r : L) : L)⁆ +
        ⁅(D' (a : L) : L), (r : L)⁆
      rw [D'.apply_lie_eq_sub, LieSubmodule.coe_sub, LieSubmodule.coe_bracket,
        LieSubmodule.coe_bracket, ← lie_skew (D' (a : L) : L) (r : L)]
      abel
  · rintro ⟨d, f, hsum, hd, hf, hdf⟩
    refine ⟨{ toLinearMap := D, leibniz' := fun x y ↦ ?_ }, rfl⟩
    have hx : x ∈ I.toSubmodule ⊔ S.toSubmodule := by
      rw [hIS.codisjoint.eq_top]; exact Submodule.mem_top
    have hy : y ∈ I.toSubmodule ⊔ S.toSubmodule := by
      rw [hIS.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨rx, hrx, ax, hax, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨ry, hry, ay, hay, rfl⟩ := Submodule.mem_sup.mp hy
    let a : ↥S := ⟨ax, hax⟩
    let a' : ↥S := ⟨ay, hay⟩
    let r : ↥I := ⟨rx, hrx⟩
    let r' : ↥I := ⟨ry, hry⟩
    have hx' : rx + ax = (a : L) + (r : L) := add_comm rx ax
    have hy' : ry + ay = (a' : L) + (r' : L) := add_comm ry ay
    rw [hx', hy']
    let u : ↥I := ⁅a, r'⁆ - ⁅a', r⁆ + ⁅r, r'⁆
    have hbr : ⁅(a : L) + (r : L), (a' : L) + (r' : L)⁆ = ((⁅a, a'⁆ : ↥S) : L) + (u : L) := by
      simp only [u, add_lie, lie_add, LieSubalgebra.coe_bracket, LieSubmodule.coe_add,
        LieSubmodule.coe_sub, LieSubalgebra.coe_bracket_of_module, LieIdeal.coe_bracket_of_module,
        LieSubmodule.coe_bracket]
      rw [← lie_skew (r : L) (a' : L)]
      abel
    have hdu : d u =
        (⁅a, d r'⁆ + ⁅f a, r'⁆) - (⁅a', d r⁆ + ⁅f a', r⁆) + (⁅d r, r'⁆ + ⁅r, d r'⁆) := by
      simp only [u, map_add, map_sub, hdf, hd]
    rw [hbr, hsum ⁅a, a'⁆ u, hsum a r, hsum a' r', hf a a', hdu]
    apply Subtype.ext
    simp only [LieSubmodule.coe_add, LieSubmodule.coe_sub, LieSubalgebra.coe_bracket_of_module,
      LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, add_lie, lie_add]
    rw [← lie_skew (f a : L) (r' : L), ← lie_skew (d r : L) (r' : L),
      ← lie_skew (f a' : L) (r : L)]
    abel

/-- Characterization of radical-valued Lie derivations `LieDerivation R L ↥(LieAlgebra.radical R L)`
along a Levi complement `S` (`IsCompl (LieAlgebra.radical R L).toSubmodule S.toSubmodule`). -/
theorem exists_lieDerivation_radical_iff {S : LieSubalgebra R L}
    (hS : IsCompl (LieAlgebra.radical R L).toSubmodule S.toSubmodule)
    (D : L →ₗ[R] ↥(LieAlgebra.radical R L)) :
    (∃ D' : LieDerivation R L ↥(LieAlgebra.radical R L),
        (D' : L →ₗ[R] ↥(LieAlgebra.radical R L)) = D) ↔
      ∃ (d : ↥(LieAlgebra.radical R L) →ₗ[R] ↥(LieAlgebra.radical R L))
        (f : ↥S →ₗ[R] ↥(LieAlgebra.radical R L)),
        (∀ (a : ↥S) (r : ↥(LieAlgebra.radical R L)), D ((a : L) + (r : L)) = f a + d r) ∧
        (∀ r r' : ↥(LieAlgebra.radical R L), d ⁅r, r'⁆ = ⁅d r, r'⁆ + ⁅r, d r'⁆) ∧
        (∀ a a' : ↥S, f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆) ∧
        (∀ (a : ↥S) (r : ↥(LieAlgebra.radical R L)), d ⁅a, r⁆ = ⁅a, d r⁆ + ⁅f a, r⁆) :=
  exists_lieDerivation_ideal_iff hS D

end IdealDerivations

section SemiDirectDerivations

open LieAlgebra.SemiDirectSum

variable {R R₀ S : Type*} [CommRing R] [LieRing R₀] [LieAlgebra R R₀]
  [LieRing S] [LieAlgebra R S]

/-- On an external semidirect sum `R₀ ⋊⁅ψ⁆ S`, an `R`-linear map `D : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] R₀` lifts
along `inl ψ` to a Lie derivation of `R₀ ⋊⁅ψ⁆ S` if and only if there exist `R`-linear maps
`d : R₀ →ₗ[R] R₀` and `f : S →ₗ[R] R₀` satisfying:
1. `D (inr ψ a + inl ψ r) = f a + d r`,
2. `d ⁅r, r'⁆ = ⁅d r, r'⁆ + ⁅r, d r'⁆`,
3. `f ⁅a, a'⁆ = ψ a (f a') - ψ a' (f a)`,
4. `d (ψ a r) = ψ a (d r) + ⁅f a, r⁆`,
for all `a, a' : S` and `r, r' : R₀`. -/
theorem exists_lieDerivation_semiDirectSum_iff (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (D : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] R₀) :
    (∃ D' : LieDerivation R (R₀ ⋊⁅ψ⁆ S) (R₀ ⋊⁅ψ⁆ S),
        (D' : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S)) = (inl ψ).toLinearMap ∘ₗ D) ↔
      ∃ (d : R₀ →ₗ[R] R₀) (f : S →ₗ[R] R₀),
        (∀ (a : S) (r : R₀), D (inr ψ a + inl ψ r) = f a + d r) ∧
        (∀ r r' : R₀, d ⁅r, r'⁆ = ⁅d r, r'⁆ + ⁅r, d r'⁆) ∧
        (∀ a a' : S, f ⁅a, a'⁆ = ψ a (f a') - ψ a' (f a)) ∧
        (∀ (a : S) (r : R₀), d (ψ a r) = ψ a (d r) + ⁅f a, r⁆) := by
  constructor
  · rintro ⟨D', hD'⟩
    have hval (z : R₀ ⋊⁅ψ⁆ S) : D' z = inl ψ (D z) := LinearMap.congr_fun hD' z
    refine ⟨D ∘ₗ (inl ψ).toLinearMap, D ∘ₗ (inr ψ).toLinearMap,
      fun a r ↦ map_add D (inr ψ a) (inl ψ r),
      fun r r' ↦ ?_,
      fun a a' ↦ ?_,
      fun a r ↦ ?_⟩
    · have h := D'.apply_lie_eq_add (inl ψ r) (inl ψ r')
      rw [← LieHom.map_lie, hval, hval, hval, ← LieHom.map_lie, ← LieHom.map_lie,
        ← map_add] at h
      simpa [add_comm] using inl_injective ψ h
    · have h := congrArg LieAlgebra.SemiDirectSum.left (D'.apply_lie_eq_sub (inr ψ a) (inr ψ a'))
      rw [← LieHom.map_lie, hval, hval, hval] at h
      simpa using h
    · have hbr : ⁅inr ψ a, inl ψ r⁆ = inl ψ (ψ a r) := by ext <;> simp
      have h := congrArg LieAlgebra.SemiDirectSum.left (D'.apply_lie_eq_add (inr ψ a) (inl ψ r))
      rw [hbr, hval, hval, hval] at h
      simpa [add_comm] using h
  · rintro ⟨d, f, hsum, hd, hf, hdf⟩
    have hdecomp (z : R₀ ⋊⁅ψ⁆ S) : D z = f z.right + d z.left := by
      have hz : z = inr ψ z.right + inl ψ z.left := by ext <;> simp
      conv_lhs => rw [hz]
      exact hsum z.right z.left
    refine ⟨{
      toLinearMap := (inl ψ).toLinearMap ∘ₗ D
      leibniz' := fun z₁ z₂ ↦ by
        ext
        · change D ⁅z₁, z₂⁆ =
            (⁅z₁.left, D z₂⁆ + ψ z₁.right (D z₂) - ψ 0 z₁.left) -
              (⁅z₂.left, D z₁⁆ + ψ z₂.right (D z₁) - ψ 0 z₂.left)
          rw [hdecomp ⁅z₁, z₂⁆, hdecomp z₁, hdecomp z₂]
          simp only [lie_eq_mk, map_zero, LieDerivation.zero_apply, sub_zero, hf, map_sub,
            map_add, hd, hdf, lie_add]
          rw [← lie_skew z₁.left (f z₂.right), ← lie_skew z₁.left (d z₂.left),
            ← lie_skew z₂.left (f z₁.right), ← lie_skew z₂.left (d z₁.left)]
          abel
        · simp
    }, rfl⟩

end SemiDirectDerivations

/-! ### 2. Whitehead's first lemma and canonical linear inner splitting -/

section WhiteheadSplitting

variable (K S M : Type*) [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
  [LieAlgebra.IsKilling K S] [AddCommGroup M] [Module K M] [LieRingModule S M]
  [LieModule K S M] [FiniteDimensional K M]

/-- Over a field `K` of characteristic zero, restricting `LieDerivation.inner K S M` to the
commutator submodule `⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆` of a finite-dimensional
module `M` over a Killing Lie algebra `S` yields a `K`-linear equivalence onto
`LieDerivation K S M`. -/
noncomputable def innerCommutatorEquiv :
    ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ ≃ₗ[K] LieDerivation K S M :=
  LinearEquiv.ofBijective
    (LieDerivation.inner K S M ∘ₗ
      (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).incl.toLinearMap)
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hu
      have hinv : u ∈ LieModule.maxTrivSubmodule K S
          ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro a
        exact Subtype.ext (LieDerivation.congr_fun hu a)
      rw [LieModule.maxTrivSubmodule_lie_top_eq_bot K S M] at hinv
      exact (LieSubmodule.mem_bot u).mp hinv,
    fun D ↦ by
      obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner D
      refine ⟨LieModule.commutatorProj K S M m, LieDerivation.ext fun a ↦ ?_⟩
      change ⁅a, (LieModule.commutatorProj K S M m : M)⁆ = D a
      rw [LieModule.lie_coe_commutatorProj]
      simpa using LieDerivation.congr_fun hm a⟩

@[simp, grind =]
theorem innerCommutatorEquiv_apply
    (u : ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆) (a : S) :
    innerCommutatorEquiv K S M u a = ⁅a, (u : M)⁆ :=
  rfl

@[simp, grind =]
theorem lie_coe_innerCommutatorEquiv_symm (D : LieDerivation K S M) (a : S) :
    ⁅a, ((innerCommutatorEquiv K S M).symm D : M)⁆ = D a :=
  LieDerivation.congr_fun ((innerCommutatorEquiv K S M).apply_symm_apply D) a

/-- Canonical `K`-linear splitting `LieDerivation K S M →ₗ[K] M` of `LieDerivation.inner K S M`
sending each derivation `D` to the unique element `u ∈ ⁅⊤, ⊤⁆` satisfying `∀ a, ⁅a, u⁆ = D a`. -/
noncomputable def innerSplitting : LieDerivation K S M →ₗ[K] M :=
  (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).incl.toLinearMap ∘ₗ
    (innerCommutatorEquiv K S M).symm.toLinearMap

theorem innerSplitting_def :
    innerSplitting K S M =
      (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).incl.toLinearMap ∘ₗ
        (innerCommutatorEquiv K S M).symm.toLinearMap :=
  rfl

variable {K S M}

@[simp, grind =]
theorem lie_innerSplitting (D : LieDerivation K S M) (a : S) :
    ⁅a, innerSplitting K S M D⁆ = D a :=
  lie_coe_innerCommutatorEquiv_symm K S M D a

theorem innerSplitting_mem_lie_top (D : LieDerivation K S M) :
    innerSplitting K S M D ∈ ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ :=
  ((innerCommutatorEquiv K S M).symm D).2

/-- Whitehead's first lemma for `1`-cocycles: over a field `K` of characteristic zero, if `S` is a
Killing Lie algebra, `M` is a finite-dimensional `S`-module, and `f : S →ₗ[K] M` satisfies
`∀ a a', f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆`, then there exists `m : M` such that
`∀ a : S, f a = ⁅a, m⁆`. -/
theorem exists_eq_lie_of_leibniz {f : S →ₗ[K] M}
    (hf : ∀ a a' : S, f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆) :
    ∃ m : M, ∀ a : S, f a = ⁅a, m⁆ :=
  ⟨innerSplitting K S M ⟨f, hf⟩, fun a ↦ (lie_innerSplitting ⟨f, hf⟩ a).symm⟩

end WhiteheadSplitting

section LeviComplementWhitehead

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Any Levi complement `S` to `LieAlgebra.radical K L` in a finite-dimensional Lie algebra `L` over
a field `K` of characteristic zero is a Killing Lie algebra. -/
theorem isKilling_of_isCompl_radical {S : LieSubalgebra K L}
    (hS : IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule) :
    LieAlgebra.IsKilling K ↥S :=
  LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical K L).quotientEquivOfIsCompl S hS)

/-- Along a Levi complement `S` of a finite-dimensional Lie algebra `L` over a field `K` of
characteristic zero, any `K`-linear `1`-cocycle `f : ↥S →ₗ[K] ↥(LieAlgebra.radical K L)` is given
by `f a = ⁅a, r⁆` for some `r : ↥(LieAlgebra.radical K L)`. -/
theorem exists_eq_lie_radical_of_leibniz {S : LieSubalgebra K L}
    (hS : IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule)
    {f : ↥S →ₗ[K] ↥(LieAlgebra.radical K L)}
    (hf : ∀ a a' : ↥S, f ⁅a, a'⁆ = ⁅a, f a'⁆ - ⁅a', f a⁆) :
    ∃ r : ↥(LieAlgebra.radical K L), ∀ a : ↥S, f a = ⁅a, r⁆ := by
  have _ : LieAlgebra.IsKilling K ↥S := isKilling_of_isCompl_radical hS
  exact exists_eq_lie_of_leibniz hf

end LeviComplementWhitehead

/-! ### 3. Solvable radical and $(F, G, \Delta)$-products on semidirect sums -/

section SemiDirectRadical

open LieAlgebra LieAlgebra.SemiDirectSum

/-- Over a field `K`, if `R₀` is a finite-dimensional solvable Lie algebra and `S` is a
finite-dimensional Lie algebra with trivial solvable radical, then the solvable radical of the
semidirect sum `R₀ ⋊⁅ψ⁆ S` equals `(projr ψ).ker`. -/
theorem radical_semiDirectSum_eq_ker_projr {K R₀ S : Type*} [Field K]
    [LieRing R₀] [LieAlgebra K R₀] [FiniteDimensional K R₀] [IsSolvable R₀]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [HasTrivialRadical K S]
    (ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀) :
    radical K (R₀ ⋊⁅ψ⁆ S) = (projr ψ).ker := by
  have hker_solv : IsSolvable (projr ψ).ker := by
    have h : IsSolvable (inl ψ).range := inferInstance
    rwa [IsExtension.exact (i := inl ψ) (p := projr ψ)] at h
  refine le_antisymm ?_
    ((LieIdeal.solvable_iff_le_radical K (R₀ ⋊⁅ψ⁆ S) (projr ψ).ker).mp hker_solv)
  have _ : IsSolvable ((radical K (R₀ ⋊⁅ψ⁆ S)).map (projr ψ)) :=
    LieIdeal.isSolvable_map (projr ψ) (radical K (R₀ ⋊⁅ψ⁆ S)) (projr_surjective ψ)
  have hbot : (radical K (R₀ ⋊⁅ψ⁆ S)).map (projr ψ) = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  exact LieIdeal.map_eq_bot_iff.mp hbot

/-- Over a field `K`, if `R₀` is a finite-dimensional solvable Lie algebra and `S` is a Killing Lie
algebra, then the solvable radical of `R₀ ⋊⁅ψ⁆ S` equals `(projr ψ).ker`. -/
theorem radical_semiDirectSum_eq_ker_projr_of_isKilling {K R₀ S : Type*} [Field K]
    [LieRing R₀] [LieAlgebra K R₀] [FiniteDimensional K R₀] [IsSolvable R₀]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    (ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀) :
    radical K (R₀ ⋊⁅ψ⁆ S) = (projr ψ).ker := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  exact radical_semiDirectSum_eq_ker_projr ψ

/-- Whitehead's first lemma for semidirect-sum `1`-cocycles: over a field `K` of characteristic
zero, if `S` is a Killing Lie algebra, `R₀` is a finite-dimensional Lie `K`-algebra with
`ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀`, and `f : S →ₗ[K] R₀` satisfies
`∀ a a', f ⁅a, a'⁆ = ψ a (f a') - ψ a' (f a)`, then there exists `r : R₀` such that
`∀ a : S, f a = ψ a r`. -/
theorem exists_eq_apply_of_semiDirect_leibniz {K R₀ S : Type*} [Field K] [CharZero K]
    [LieRing R₀] [LieAlgebra K R₀] [FiniteDimensional K R₀]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    (ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀) {f : S →ₗ[K] R₀}
    (hf : ∀ a a' : S, f ⁅a, a'⁆ = ψ a (f a') - ψ a' (f a)) :
    ∃ r : R₀, ∀ a : S, f a = ψ a r := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  let I : LieIdeal K (R₀ ⋊⁅ψ⁆ S) := (projr ψ).ker
  let S' : LieSubalgebra K (R₀ ⋊⁅ψ⁆ S) := (inr ψ).range
  let eS : S ≃ₗ⁅K⁆ ↥S' :=
    { toFun := fun a ↦ ⟨inr ψ a, ⟨a, rfl⟩⟩
      invFun := fun u ↦ (u : R₀ ⋊⁅ψ⁆ S).right
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext <| by
        have hu : (u : R₀ ⋊⁅ψ⁆ S).left = 0 := (mem_range_inr ψ).mp u.2
        ext <;> simp [hu]
      map_add' := fun a b ↦ Subtype.ext (map_add (inr ψ) a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul (inr ψ) c a)
      map_lie' := fun {a b} ↦ Subtype.ext ((inr ψ).map_lie a b) }
  have _ : IsKilling K ↥S' := isKilling_of_equiv eS
  let f' : ↥S' →ₗ[K] ↥I :=
    { toFun := fun u ↦ ⟨inl ψ (f (eS.symm u)), by simp [I]⟩
      map_add' := fun u v ↦ Subtype.ext (by simp)
      map_smul' := fun c u ↦ Subtype.ext (by simp) }
  have hf' (u v : ↥S') : f' ⁅u, v⁆ = ⁅u, f' v⁆ - ⁅v, f' u⁆ := by
    apply Subtype.ext
    change inl ψ (f (eS.symm ⁅u, v⁆)) = ⁅(u : R₀ ⋊⁅ψ⁆ S), inl ψ (f (eS.symm v))⁆ -
      ⁅(v : R₀ ⋊⁅ψ⁆ S), inl ψ (f (eS.symm u))⁆
    have hu : (u : R₀ ⋊⁅ψ⁆ S) = inr ψ (eS.symm u) :=
      congrArg Subtype.val (eS.apply_symm_apply u).symm
    have hv : (v : R₀ ⋊⁅ψ⁆ S) = inr ψ (eS.symm v) :=
      congrArg Subtype.val (eS.apply_symm_apply v).symm
    rw [eS.symm.map_lie u v, hf, hu, hv]
    ext <;> simp
  obtain ⟨r', hr'⟩ := exists_eq_lie_of_leibniz hf'
  refine ⟨(r' : R₀ ⋊⁅ψ⁆ S).left, fun a ↦ ?_⟩
  have ha := congrArg (fun w : ↥I ↦ (w : R₀ ⋊⁅ψ⁆ S).left) (hr' (eS a))
  have hr'_right : (r' : R₀ ⋊⁅ψ⁆ S).right = 0 := r'.2
  have heS_val : (eS a : R₀ ⋊⁅ψ⁆ S) = inr ψ a := rfl
  change f a = ⁅(eS a : R₀ ⋊⁅ψ⁆ S), (r' : R₀ ⋊⁅ψ⁆ S)⁆.left at ha
  simpa [heS_val, hr'_right] using ha

end SemiDirectRadical

section SemiDirectProductConstructor

open LieAlgebra.SemiDirectSum

variable {R R₀ S : Type*} [CommRing R] [LieRing R₀] [LieAlgebra R R₀]
  [LieRing S] [LieAlgebra R S]

/-- Given `ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀` and `R`-linear maps `F : S →ₗ[R] R₀`,
`G : R₀ →ₗ[R] R₀`, and `Δ : R₀ →ₗ[R] Module.End R R₀`, construct the `R`-bilinear product on
`R₀ ⋊⁅ψ⁆ S` sending `(r, a)` and `(r', a')` to
`inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r')`. -/
def semiDirectProd (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀) :
    (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S) :=
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦
      inl ψ (ψ z₁.right (F z₂.right) + ψ z₁.right (G z₂.left) +
        ψ z₂.right (G z₁.left) + Δ z₁.left z₂.left))
    (fun z₁ z₂ z₃ ↦ by
      ext
      · simp only [add_eq_mk, inl_eq_mk, map_add, LieDerivation.add_apply, LinearMap.add_apply]
        abel
      · simp)
    (fun c z₁ z₂ ↦ by
      ext
      · simp only [smul_eq_mk, inl_eq_mk, map_smul, LieDerivation.smul_apply,
          LinearMap.smul_apply, smul_add]
      · simp)
    (fun z₁ z₂ z₃ ↦ by
      ext
      · simp only [add_eq_mk, inl_eq_mk, map_add, LieDerivation.add_apply]
        abel
      · simp)
    (fun c z₁ z₂ ↦ by
      ext
      · simp only [smul_eq_mk, inl_eq_mk, map_smul, LieDerivation.smul_apply, smul_add]
      · simp)

theorem semiDirectProd_def (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀)
    (z₁ z₂ : R₀ ⋊⁅ψ⁆ S) :
    semiDirectProd ψ F G Δ z₁ z₂ =
      inl ψ (ψ z₁.right (F z₂.right) + ψ z₁.right (G z₂.left) +
        ψ z₂.right (G z₁.left) + Δ z₁.left z₂.left) :=
  rfl

@[simp, grind =]
theorem semiDirectProd_left (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀)
    (z₁ z₂ : R₀ ⋊⁅ψ⁆ S) :
    (semiDirectProd ψ F G Δ z₁ z₂).left =
      ψ z₁.right (F z₂.right) + ψ z₁.right (G z₂.left) +
        ψ z₂.right (G z₁.left) + Δ z₁.left z₂.left :=
  rfl

@[simp, grind =]
theorem semiDirectProd_right (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀)
    (z₁ z₂ : R₀ ⋊⁅ψ⁆ S) :
    (semiDirectProd ψ F G Δ z₁ z₂).right = 0 :=
  rfl

theorem semiDirectProd_inr_add_inl (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀)
    (a a' : S) (r r' : R₀) :
    semiDirectProd ψ F G Δ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') =
      inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r') := by
  ext <;> simp

/-- Over any commutative ring `R`, `semiDirectProd ψ F G Δ` is an $A_{BD}$-structure on
`R₀ ⋊⁅ψ⁆ S` if and only if `(F, G, Δ)` satisfy:
1. `ψ a (F a') = ψ a' (F a)`,
2. `ψ a (G ⁅r, r'⁆) = ⁅ψ a (G r), r'⁆ + ⁅r, ψ a (G r')⁆`,
3. `Δ r r' = Δ r' r`,
4. `Δ r ⁅r₁, r₂⁆ = ⁅Δ r r₁, r₂⁆ + ⁅r₁, Δ r r₂⁆`,
5. `ψ a (G (ψ a' r')) = ψ a' (ψ a (G r')) + ⁅ψ a (F a'), r'⁆`,
6. `Δ r (ψ a' r') = ψ a' (Δ r r') + ⁅ψ a' (G r), r'⁆`. -/
theorem isABDStructure_semiDirectProd_iff (ψ : S →ₗ⁅R⁆ LieDerivation R R₀ R₀)
    (F : S →ₗ[R] R₀) (G : R₀ →ₗ[R] R₀) (Δ : R₀ →ₗ[R] Module.End R R₀) :
    IsABDStructure (semiDirectProd ψ F G Δ) ↔
      (∀ a a' : S, ψ a (F a') = ψ a' (F a)) ∧
      (∀ (a : S) (r r' : R₀), ψ a (G ⁅r, r'⁆) = ⁅ψ a (G r), r'⁆ + ⁅r, ψ a (G r')⁆) ∧
      (∀ r r' : R₀, Δ r r' = Δ r' r) ∧
      (∀ r r₁ r₂ : R₀, Δ r ⁅r₁, r₂⁆ = ⁅Δ r r₁, r₂⁆ + ⁅r₁, Δ r r₂⁆) ∧
      (∀ (a a' : S) (r' : R₀), ψ a (G (ψ a' r')) = ψ a' (ψ a (G r')) + ⁅ψ a (F a'), r'⁆) ∧
      (∀ (r r' : R₀) (a' : S), Δ r (ψ a' r') = ψ a' (Δ r r') + ⁅ψ a' (G r), r'⁆) := by
  let φ := semiDirectProd ψ F G Δ
  constructor
  · intro hφ
    refine ⟨fun a a' ↦ ?_, fun a r r' ↦ ?_, fun r r' ↦ ?_, fun r r₁ r₂ ↦ ?_,
      fun a a' r' ↦ ?_, fun r r' a' ↦ ?_⟩
    · have h := congrArg LieAlgebra.SemiDirectSum.left (hφ.symm (inr ψ a) (inr ψ a'))
      simpa [φ] using h
    · have h := congrArg LieAlgebra.SemiDirectSum.left
        (hφ.apply_lie (inr ψ a) (inl ψ r) (inl ψ r'))
      simpa [φ] using h
    · have h := congrArg LieAlgebra.SemiDirectSum.left (hφ.symm (inl ψ r) (inl ψ r'))
      simpa [φ] using h
    · have h := congrArg LieAlgebra.SemiDirectSum.left
        (hφ.apply_lie (inl ψ r) (inl ψ r₁) (inl ψ r₂))
      simpa [φ] using h
    · have h := congrArg LieAlgebra.SemiDirectSum.left
        (hφ.apply_lie (inr ψ a) (inr ψ a') (inl ψ r'))
      simpa [φ, add_comm] using h
    · have h := congrArg LieAlgebra.SemiDirectSum.left
        (hφ.apply_lie (inl ψ r) (inr ψ a') (inl ψ r'))
      simpa [φ, add_comm] using h
  · rintro ⟨hF, hG_der, hΔ_symm, hΔ_der, hGF, hΔG⟩
    rw [isABDStructure_iff]
    refine ⟨fun z₁ z₂ ↦ ?_, fun z₁ z₂ z₃ ↦ ?_⟩
    · ext
      · simp only [semiDirectProd_left, hF z₁.right z₂.right, hΔ_symm z₁.left z₂.left]
        abel
      · simp
    · let D : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] R₀ := projl ψ ∘ₗ φ z₁
      have hD_comp : (inl ψ).toLinearMap ∘ₗ D = φ z₁ := by
        ext w <;> simp [D, φ]
      let d : R₀ →ₗ[R] R₀ := (ψ z₁.right).toLinearMap ∘ₗ G + Δ z₁.left
      let f : S →ₗ[R] R₀ := (ψ z₁.right).toLinearMap ∘ₗ F +
        { toFun := fun b ↦ ψ b (G z₁.left)
          map_add' := fun b₁ b₂ ↦ by simp
          map_smul' := fun c b ↦ by simp }
      have hf_cocycle (b₁ b₂ : S) : f ⁅b₁, b₂⁆ = ψ b₁ (f b₂) - ψ b₂ (f b₁) := by
        simp only [f, LinearMap.add_apply, LinearMap.comp_apply, LieDerivation.coeFn_coe,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hF_cocycle : ψ z₁.right (F ⁅b₁, b₂⁆) =
            ψ b₁ (ψ z₁.right (F b₂)) - ψ b₂ (ψ z₁.right (F b₁)) := by
          rw [hF z₁.right ⁅b₁, b₂⁆, ψ.map_lie b₁ b₂, LieDerivation.lie_apply,
            hF b₂ z₁.right, hF b₁ z₁.right]
        have hG_cocycle : ψ ⁅b₁, b₂⁆ (G z₁.left) =
            ψ b₁ (ψ b₂ (G z₁.left)) - ψ b₂ (ψ b₁ (G z₁.left)) := by
          rw [ψ.map_lie b₁ b₂, LieDerivation.lie_apply]
        rw [hF_cocycle, hG_cocycle, map_add, map_add]
        abel
      obtain ⟨D', hD'⟩ := (exists_lieDerivation_semiDirectSum_iff ψ D).mpr
        ⟨d, f,
          fun b r ↦ by
            simp only [D, d, f, φ, LinearMap.comp_apply, projl_mk, semiDirectProd_left, add_eq_mk,
              inr_eq_mk, inl_eq_mk, zero_add, add_zero, LinearMap.add_apply,
              LieDerivation.coeFn_coe, LinearMap.coe_mk, AddHom.coe_mk]
            abel,
          fun r r' ↦ by
            simp only [d, LinearMap.add_apply, LinearMap.comp_apply, LieDerivation.coeFn_coe,
              hG_der, hΔ_der, add_lie, lie_add]
            abel,
          hf_cocycle,
          fun b r ↦ by
            simp only [d, f, LinearMap.add_apply, LinearMap.comp_apply, LieDerivation.coeFn_coe,
              LinearMap.coe_mk, AddHom.coe_mk, hGF, hΔG, map_add, add_lie]
            abel⟩
      have hφz₁ : (D' : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S)) = φ z₁ := hD'.trans hD_comp
      have hleib := D'.apply_lie_eq_add z₂ z₃
      change (D' : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S)) ⁅z₂, z₃⁆ =
        ⁅z₂, (D' : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S)) z₃⁆ +
        ⁅(D' : (R₀ ⋊⁅ψ⁆ S) →ₗ[R] (R₀ ⋊⁅ψ⁆ S)) z₂, z₃⁆ at hleib
      rw [hφz₁] at hleib
      exact hleib.trans (add_comm _ _)

end SemiDirectProductConstructor

/-! ### 4. Levi decomposition of $A_{BD}$-structures -/

section LeviDecompositionABD

open LieAlgebra LieAlgebra.SemiDirectSum

private def coeDerivLinearMap (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieDerivation R L M →ₗ[R] (L →ₗ[R] M) where
  toFun := LieDerivation.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem coeDerivLinearMap_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (D : LieDerivation R L M) :
    coeDerivLinearMap R L M D = (D : L →ₗ[R] M) :=
  rfl

/-- Let `L` be a finite-dimensional Lie algebra over a field `K` of characteristic zero with Levi
decomposition `IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule`. A `K`-bilinear product
`φ : L →ₗ[K] L →ₗ[K] L` is an $A_{BD}$-structure if and only if there exist `K`-linear maps
`F : ↥S →ₗ[K] ↥(LieAlgebra.radical K L)`,
`G : ↥(LieAlgebra.radical K L) →ₗ[K] ↥(LieAlgebra.radical K L)`, and
`Δ : ↥(LieAlgebra.radical K L) →ₗ[K]
  LieDerivation K ↥(LieAlgebra.radical K L) ↥(LieAlgebra.radical K L)` such that
`φ ((a : L) + (r : L)) ((a' : L) + (r' : L)) = ⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r'`
and `(F, G, Δ)` satisfy:
1. `⁅a, F a'⁆ = ⁅a', F a⁆`,
2. `⁅a, G ⁅r, r'⁆⁆ = ⁅⁅a, G r⁆, r'⁆ + ⁅r, ⁅a, G r'⁆⁆`,
3. `Δ r r' = Δ r' r`,
4. `⁅a, G ⁅a', r'⁆⁆ = ⁅a', ⁅a, G r'⁆⁆ + ⁅⁅a, F a'⁆, r'⁆`,
5. `Δ r ⁅a', r'⁆ = ⁅a', Δ r r'⁆ + ⁅⁅a', G r⁆, r'⁆`,
for all `a, a' : ↥S` and `r, r' : ↥(LieAlgebra.radical K L)`. -/
theorem isABDStructure_iff_exists_levi_maps {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {S : LieSubalgebra K L}
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    {φ : L →ₗ[K] L →ₗ[K] L} :
    IsABDStructure φ ↔
      ∃ (F : ↥S →ₗ[K] ↥(radical K L))
        (G : ↥(radical K L) →ₗ[K] ↥(radical K L))
        (Δ : ↥(radical K L) →ₗ[K] LieDerivation K ↥(radical K L) ↥(radical K L)),
        (∀ (a a' : ↥S) (r r' : ↥(radical K L)),
          φ ((a : L) + (r : L)) ((a' : L) + (r' : L)) =
            ((⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r' : ↥(radical K L)) : L)) ∧
        (∀ a a' : ↥S, ⁅a, F a'⁆ = ⁅a', F a⁆) ∧
        (∀ (a : ↥S) (r r' : ↥(radical K L)),
          ⁅a, G ⁅r, r'⁆⁆ = ⁅⁅a, G r⁆, r'⁆ + ⁅r, ⁅a, G r'⁆⁆) ∧
        (∀ r r' : ↥(radical K L), Δ r r' = Δ r' r) ∧
        (∀ (a a' : ↥S) (r' : ↥(radical K L)),
          ⁅a, G ⁅a', r'⁆⁆ = ⁅a', ⁅a, G r'⁆⁆ + ⁅⁅a, F a'⁆, r'⁆) ∧
        (∀ (r r' : ↥(radical K L)) (a' : ↥S),
          Δ r ⁅a', r'⁆ = ⁅a', Δ r r'⁆ + ⁅⁅a', G r⁆, r'⁆) := by
  let R_L := radical K L
  have _ : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  constructor
  · intro hφ
    let Lrad : L →ₗ[K] LieDerivation K L ↥R_L :=
      { toFun := fun x ↦ hφ.leftDerivationRadical x
        map_add' := fun x y ↦ LieDerivation.ext fun z ↦ Subtype.ext (by simp)
        map_smul' := fun c x ↦ LieDerivation.ext fun z ↦ Subtype.ext (by simp) }
    let resS : LieDerivation K L ↥R_L →ₗ[K] LieDerivation K ↥S ↥R_L :=
      { toFun := fun D ↦
          { toLinearMap := (D : L →ₗ[K] ↥R_L) ∘ₗ S.incl.toLinearMap
            leibniz' := fun a b ↦ D.leibniz' (a : L) (b : L) }
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let resR : LieDerivation K L ↥R_L →ₗ[K] LieDerivation K ↥R_L ↥R_L :=
      { toFun := fun D ↦
          { toLinearMap := (D : L →ₗ[K] ↥R_L) ∘ₗ R_L.incl.toLinearMap
            leibniz' := fun r₁ r₂ ↦
              Subtype.ext (congrArg Subtype.val (D.apply_lie_eq_sub (r₁ : L) (r₂ : L))) }
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let F : ↥S →ₗ[K] ↥R_L :=
      innerSplitting K ↥S ↥R_L ∘ₗ resS ∘ₗ Lrad ∘ₗ S.incl.toLinearMap
    let G : ↥R_L →ₗ[K] ↥R_L :=
      innerSplitting K ↥S ↥R_L ∘ₗ resS ∘ₗ Lrad ∘ₗ R_L.incl.toLinearMap
    let Δ : ↥R_L →ₗ[K] LieDerivation K ↥R_L ↥R_L :=
      resR ∘ₗ Lrad ∘ₗ R_L.incl.toLinearMap
    have hLrad_symm (x y : L) : Lrad x y = Lrad y x :=
      Subtype.ext (hφ.symm x y)
    have hF_eval (a a' : ↥S) : ⁅a', F a⁆ = Lrad (a : L) (a' : L) :=
      lie_innerSplitting (resS (Lrad (a : L))) a'
    have hF_comm (a a' : ↥S) : ⁅a, F a'⁆ = ⁅a', F a⁆ := by
      rw [hF_eval, hF_eval, hLrad_symm]
    have hLrad_S_S (a a' : ↥S) : Lrad (a : L) (a' : L) = ⁅a, F a'⁆ := by
      rw [hF_comm, hF_eval]
    have hG_eval (r : ↥R_L) (a : ↥S) : ⁅a, G r⁆ = Lrad (r : L) (a : L) :=
      lie_innerSplitting (resS (Lrad (r : L))) a
    have hLrad_S_R (a : ↥S) (r : ↥R_L) : Lrad (a : L) (r : L) = ⁅a, G r⁆ := by
      rw [hG_eval, hLrad_symm]
    have hΔ_eval (r r' : ↥R_L) : Δ r r' = Lrad (r : L) (r' : L) := rfl
    refine ⟨F, G, Δ, fun a a' r r' ↦ ?_, hF_comm, fun a r r' ↦ ?_, fun r r' ↦ ?_,
      fun a a' r' ↦ ?_, fun r r' a' ↦ ?_⟩
    · have hexp : Lrad ((a : L) + (r : L)) ((a' : L) + (r' : L)) =
          ⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r' := by
        rw [map_add (Lrad ((a : L) + (r : L))) (a' : L) (r' : L),
          map_add Lrad (a : L) (r : L), LieDerivation.add_apply, LieDerivation.add_apply,
          hLrad_S_S, hLrad_S_R, ← hG_eval r a', ← hΔ_eval]
        abel
      exact congrArg Subtype.val hexp
    · have hder := (resR (Lrad (a : L))).apply_lie_eq_add r r'
      change Lrad (a : L) ((⁅r, r'⁆ : ↥R_L) : L) =
        ⁅r, Lrad (a : L) (r' : L)⁆ + ⁅Lrad (a : L) (r : L), r'⁆ at hder
      rw [hLrad_S_R a ⁅r, r'⁆, hLrad_S_R a r', hLrad_S_R a r] at hder
      exact hder.trans (add_comm _ _)
    · rw [hΔ_eval, hΔ_eval, hLrad_symm]
    · have hleib := (Lrad (a : L)).apply_lie_eq_sub (a' : L) (r' : L)
      have hlhs : Lrad (a : L) ⁅(a' : L), (r' : L)⁆ = ⁅a, G ⁅a', r'⁆⁆ :=
        hLrad_S_R a ⁅a', r'⁆
      rw [hlhs, hLrad_S_R a r', hLrad_S_S a a'] at hleib
      have hval := congrArg Subtype.val hleib
      simp only [LieSubmodule.coe_sub, LieSubalgebra.coe_bracket_of_module,
        LieSubmodule.coe_bracket] at hval
      rw [sub_eq_add_neg, lie_skew ⁅(a : L), (F a' : L)⁆ (r' : L)] at hval
      apply Subtype.ext
      simp only [LieSubmodule.coe_add, LieSubalgebra.coe_bracket_of_module,
        LieSubmodule.coe_bracket]
      exact hval
    · have hleib := (Lrad (r : L)).apply_lie_eq_sub (a' : L) (r' : L)
      have hlhs : Lrad (r : L) ⁅(a' : L), (r' : L)⁆ = Δ r ⁅a', r'⁆ := rfl
      rw [hlhs, ← hΔ_eval r r', ← hG_eval r a'] at hleib
      have hval := congrArg Subtype.val hleib
      simp only [LieSubmodule.coe_sub, LieSubalgebra.coe_bracket_of_module,
        LieSubmodule.coe_bracket] at hval
      rw [sub_eq_add_neg, lie_skew ⁅(a' : L), (G r : L)⁆ (r' : L)] at hval
      apply Subtype.ext
      simp only [LieSubmodule.coe_add, LieSubalgebra.coe_bracket_of_module,
        LieSubmodule.coe_bracket]
      exact hval
  · rintro ⟨F, G, Δ, hφ_eq, hF, hG_der, hΔ_symm, hGF, hΔG⟩
    let ψ_L := (LieIdeal.ad R_L).comp S.incl
    let e := R_L.semiDirectSumEquiv S hS
    let Δ' : ↥R_L →ₗ[K] Module.End K ↥R_L := coeDerivLinearMap K ↥R_L ↥R_L ∘ₗ Δ
    let φ' := semiDirectProd ψ_L F G Δ'
    have hφ'_abd : IsABDStructure φ' :=
      (isABDStructure_semiDirectProd_iff ψ_L F G Δ').mpr
        ⟨fun a a' ↦ by simpa [ψ_L] using hF a a',
          fun a r r' ↦ by simpa [ψ_L] using hG_der a r r',
          hΔ_symm,
          fun r r₁ r₂ ↦ by
            simpa [Δ', add_comm] using (Δ r).apply_lie_eq_add r₁ r₂,
          fun a a' r' ↦ by simpa [ψ_L] using hGF a a' r',
          fun r r' a' ↦ by simpa [ψ_L, Δ'] using hΔG r r' a'⟩
    have hpush := hφ'_abd.congr e
    suffices h_eq :
        ((LinearEquiv.arrowCongr e.toLinearEquiv e.toLinearEquiv).toLinearMap ∘ₗ
          φ' ∘ₗ e.symm.toLinearEquiv.toLinearMap) = φ by
      rwa [h_eq] at hpush
    refine LinearMap.ext₂ fun x y ↦ ?_
    obtain ⟨z₁, rfl⟩ := e.surjective x
    obtain ⟨z₂, rfl⟩ := e.surjective y
    change e (φ' (e.symm (e z₁)) (e.symm (e z₂))) = φ (e z₁) (e z₂)
    rw [e.symm_apply_apply, e.symm_apply_apply]
    have he1 : e z₁ = (z₁.right : L) + (z₁.left : L) := by
      rw [LieIdeal.semiDirectSumEquiv_apply, add_comm]
    have he2 : e z₂ = (z₂.right : L) + (z₂.left : L) := by
      rw [LieIdeal.semiDirectSumEquiv_apply, add_comm]
    rw [he1, he2, hφ_eq]
    simp [e, φ', semiDirectProd_def, ψ_L, Δ']

/-- External semidirect sum Levi decomposition of $A_{BD}$-structures: over a field `K` of
characteristic zero, if `R₀` is a finite-dimensional solvable Lie algebra, `S` is a Killing Lie
algebra, and `ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀`, then a `K`-bilinear product
`φ : (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S)` is an $A_{BD}$-structure if and only if
there exist `K`-linear maps `F : S →ₗ[K] R₀`, `G : R₀ →ₗ[K] R₀`, and
`Δ : R₀ →ₗ[K] LieDerivation K R₀ R₀` such that
`φ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') =
  inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r')`
and `(F, G, Δ)` satisfy:
1. `ψ a (F a') = ψ a' (F a)`,
2. `ψ a (G ⁅r, r'⁆) = ⁅ψ a (G r), r'⁆ + ⁅r, ψ a (G r')⁆`,
3. `Δ r r' = Δ r' r`,
4. `ψ a (G (ψ a' r')) = ψ a' (ψ a (G r')) + ⁅ψ a (F a'), r'⁆`,
5. `Δ r (ψ a' r') = ψ a' (Δ r r') + ⁅ψ a' (G r), r'⁆`. -/
theorem isABDStructure_semiDirectSum_iff {K R₀ S : Type*} [Field K] [CharZero K]
    [LieRing R₀] [LieAlgebra K R₀] [FiniteDimensional K R₀] [IsSolvable R₀]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    (ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀)
    {φ : (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S)} :
    IsABDStructure φ ↔
      ∃ (F : S →ₗ[K] R₀) (G : R₀ →ₗ[K] R₀) (Δ : R₀ →ₗ[K] LieDerivation K R₀ R₀),
        (∀ (a a' : S) (r r' : R₀),
          φ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') =
            inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r')) ∧
        (∀ a a' : S, ψ a (F a') = ψ a' (F a)) ∧
        (∀ (a : S) (r r' : R₀), ψ a (G ⁅r, r'⁆) = ⁅ψ a (G r), r'⁆ + ⁅r, ψ a (G r')⁆) ∧
        (∀ r r' : R₀, Δ r r' = Δ r' r) ∧
        (∀ (a a' : S) (r' : R₀), ψ a (G (ψ a' r')) = ψ a' (ψ a (G r')) + ⁅ψ a (F a'), r'⁆) ∧
        (∀ (r r' : R₀) (a' : S), Δ r (ψ a' r') = ψ a' (Δ r r') + ⁅ψ a' (G r), r'⁆) := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  let E := R₀ ⋊⁅ψ⁆ S
  constructor
  · intro hφ
    have hRad : radical K E = (projr ψ).ker := radical_semiDirectSum_eq_ker_projr_of_isKilling ψ
    let S' : LieSubalgebra K E := (inr ψ).range
    have hS' : IsCompl (radical K E).toSubmodule S'.toSubmodule := by
      rw [hRad]
      exact isCompl_ker_projr_range_inr ψ
    obtain ⟨F', G', Δ', hφ_eq, hF', hG'_der, hΔ'_symm, hGF', hΔG'⟩ :=
      (isABDStructure_iff_exists_levi_maps hS').mp hφ
    let eR : R₀ ≃ₗ⁅K⁆ ↥(radical K E) :=
      { toFun := fun r ↦ ⟨inl ψ r, by rw [hRad, LieHom.mem_ker, projr_inl_apply]⟩
        invFun := fun u ↦ (u : E).left
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext <| by
          have hu : (u : E).right = 0 := by
            have hm : (u : E) ∈ (projr ψ).ker := hRad ▸ u.2
            exact hm
          ext <;> simp [hu]
        map_add' := fun r₁ r₂ ↦ Subtype.ext (map_add (inl ψ) r₁ r₂)
        map_smul' := fun c r ↦ Subtype.ext (map_smul (inl ψ) c r)
        map_lie' := fun {r₁ r₂} ↦ Subtype.ext ((inl ψ).map_lie r₁ r₂) }
    let eS : S ≃ₗ⁅K⁆ ↥S' :=
      { toFun := fun a ↦ ⟨inr ψ a, ⟨a, rfl⟩⟩
        invFun := fun v ↦ (v : E).right
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ Subtype.ext <| by
          have hv : (v : E).left = 0 := (mem_range_inr ψ).mp v.2
          ext <;> simp [hv]
        map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add (inr ψ) a₁ a₂)
        map_smul' := fun c a ↦ Subtype.ext (map_smul (inr ψ) c a)
        map_lie' := fun {a₁ a₂} ↦ Subtype.ext ((inr ψ).map_lie a₁ a₂) }
    have hact (a : S) (r : R₀) : ⁅eS a, eR r⁆ = eR (ψ a r) := by
      apply Subtype.ext
      change ⁅inr ψ a, inl ψ r⁆ = inl ψ (ψ a r)
      ext <;> simp
    have hact_symm (a : S) (u : ↥(radical K E)) : eR.symm ⁅eS a, u⁆ = ψ a (eR.symm u) := by
      have hu : u = eR (eR.symm u) := (eR.apply_symm_apply u).symm
      conv_lhs => rw [hu, hact, eR.symm_apply_apply]
    let F : S →ₗ[K] R₀ :=
      eR.symm.toLinearEquiv.toLinearMap ∘ₗ F' ∘ₗ eS.toLinearEquiv.toLinearMap
    let G : R₀ →ₗ[K] R₀ :=
      eR.symm.toLinearEquiv.toLinearMap ∘ₗ G' ∘ₗ eR.toLinearEquiv.toLinearMap
    let Δ : R₀ →ₗ[K] LieDerivation K R₀ R₀ :=
      { toFun := fun r ↦
          { toLinearMap :=
              eR.symm.toLinearEquiv.toLinearMap ∘ₗ
                (Δ' (eR r) : ↥(radical K E) →ₗ[K] _) ∘ₗ eR.toLinearEquiv.toLinearMap
            leibniz' := fun r₁ r₂ ↦ by
              change eR.symm (Δ' (eR r) (eR ⁅r₁, r₂⁆)) =
                ⁅r₁, eR.symm (Δ' (eR r) (eR r₂))⁆ - ⁅r₂, eR.symm (Δ' (eR r) (eR r₁))⁆
              rw [eR.map_lie, (Δ' (eR r)).apply_lie_eq_sub, map_sub, eR.symm.map_lie,
                eR.symm.map_lie, eR.symm_apply_apply, eR.symm_apply_apply] }
        map_add' := fun r₁ r₂ ↦ LieDerivation.ext fun r' ↦ by simp
        map_smul' := fun c r ↦ LieDerivation.ext fun r' ↦ by simp }
    have hF_apply (a : S) : F a = eR.symm (F' (eS a)) := rfl
    have hG_apply (r : R₀) : G r = eR.symm (G' (eR r)) := rfl
    have hΔ_apply (r r' : R₀) : Δ r r' = eR.symm (Δ' (eR r) (eR r')) := rfl
    refine ⟨F, G, Δ, fun a a' r r' ↦ ?_, fun a a' ↦ ?_, fun a r r' ↦ ?_, fun r r' ↦ ?_,
      fun a a' r' ↦ ?_, fun r r' a' ↦ ?_⟩
    · have h := hφ_eq (eS a) (eS a') (eR r) (eR r')
      change φ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') = _ at h
      rw [h]
      have hval (u : ↥(radical K E)) : (u : E) = inl ψ (eR.symm u) :=
        (congrArg Subtype.val (eR.apply_symm_apply u)).symm
      rw [hval]
      simp only [map_add, hact_symm, hF_apply, hG_apply, hΔ_apply]
    · rw [hF_apply, hF_apply, ← hact_symm, ← hact_symm, hF']
    · rw [hG_apply, hG_apply, hG_apply, ← hact_symm, ← hact_symm, ← hact_symm,
        eR.map_lie, hG'_der, map_add, eR.symm.map_lie, eR.symm.map_lie,
        eR.symm_apply_apply, eR.symm_apply_apply]
    · rw [hΔ_apply, hΔ_apply, hΔ'_symm]
    · rw [hG_apply, hG_apply, hF_apply, ← hact, ← hact_symm a (G' ⁅eS a', eR r'⁆), hGF',
        map_add, hact_symm, hact_symm, eR.symm.map_lie, hact_symm, eR.symm_apply_apply]
    · rw [hG_apply, hΔ_apply, hΔ_apply, ← hact, hΔG', map_add, hact_symm, eR.symm.map_lie,
        hact_symm, eR.symm_apply_apply]
  · rintro ⟨F, G, Δ, hφ_eq, hF, hG_der, hΔ_symm, hGF, hΔG⟩
    let Δ_lin : R₀ →ₗ[K] Module.End K R₀ := coeDerivLinearMap K R₀ R₀ ∘ₗ Δ
    have hφ_prod : φ = semiDirectProd ψ F G Δ_lin := by
      refine LinearMap.ext₂ fun z₁ z₂ ↦ ?_
      have hz₁ : z₁ = inr ψ z₁.right + inl ψ z₁.left := by ext <;> simp
      have hz₂ : z₂ = inr ψ z₂.right + inl ψ z₂.left := by ext <;> simp
      rw [hz₁, hz₂, hφ_eq, semiDirectProd_inr_add_inl]
      rfl
    rw [hφ_prod]
    exact (isABDStructure_semiDirectProd_iff ψ F G Δ_lin).mpr
      ⟨hF, hG_der, hΔ_symm,
        fun r r₁ r₂ ↦ by
          simpa [Δ_lin, add_comm] using (Δ r).apply_lie_eq_add r₁ r₂,
        hGF, hΔG⟩

end LeviDecompositionABD

/-! ### 5. Characterization of $A_{BD}$-structures with abelian radical -/

section AbelianRadicalCharacterization

open LieAlgebra LieAlgebra.SemiDirectSum

/-- When `LieAlgebra.radical K L` is abelian and `S` is a Levi complement of a finite-dimensional
Lie algebra `L` over a field `K` of characteristic zero, a `K`-bilinear product
`φ : L →ₗ[K] L →ₗ[K] L` is an $A_{BD}$-structure if and only if there exist `K`-linear maps
`F : ↥S →ₗ[K] ↥(LieAlgebra.radical K L)`,
`G : ↥(LieAlgebra.radical K L) →ₗ[K] ↥(LieAlgebra.radical K L)`, and
`Δ : ↥(LieAlgebra.radical K L) →ₗ[K] Module.End K ↥(LieAlgebra.radical K L)` such that
`φ ((a : L) + (r : L)) ((a' : L) + (r' : L)) = ⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r'`
and `(F, G, Δ)` satisfy:
1. `⁅a, F a'⁆ = ⁅a', F a⁆`,
2. `Δ r r' = Δ r' r`,
3. `⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆`,
4. `Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆`. -/
theorem isABDStructure_iff_exists_levi_maps_of_isLieAbelian {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsLieAbelian (radical K L)]
    {S : LieSubalgebra K L} (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    {φ : L →ₗ[K] L →ₗ[K] L} :
    IsABDStructure φ ↔
      ∃ (F : ↥S →ₗ[K] ↥(radical K L))
        (G : ↥(radical K L) →ₗ[K] ↥(radical K L))
        (Δ : ↥(radical K L) →ₗ[K] Module.End K ↥(radical K L)),
        (∀ (a a' : ↥S) (r r' : ↥(radical K L)),
          φ ((a : L) + (r : L)) ((a' : L) + (r' : L)) =
            ((⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r' : ↥(radical K L)) : L)) ∧
        (∀ a a' : ↥S, ⁅a, F a'⁆ = ⁅a', F a⁆) ∧
        (∀ r r' : ↥(radical K L), Δ r r' = Δ r' r) ∧
        (∀ (a a' : ↥S) (r : ↥(radical K L)),
          ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆) ∧
        (∀ (a : ↥S) (r r' : ↥(radical K L)),
          Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆) := by
  rw [isABDStructure_iff_exists_levi_maps hS]
  constructor
  · rintro ⟨F, G, Δ, hφ_eq, hF, _, hΔ_symm, hGF, hΔG⟩
    refine ⟨F, G, coeDerivLinearMap K ↥(radical K L) ↥(radical K L) ∘ₗ Δ, hφ_eq, hF, hΔ_symm,
      fun a a' r ↦ by simpa [trivial_lie_zero ↥(radical K L) ↥(radical K L)] using hGF a a' r,
      fun a r r' ↦ by simpa [trivial_lie_zero ↥(radical K L) ↥(radical K L)] using hΔG r r' a⟩
  · rintro ⟨F, G, Δ, hφ_eq, hF, hΔ_symm, hGF, hΔG⟩
    let Δ' : ↥(radical K L) →ₗ[K] LieDerivation K ↥(radical K L) ↥(radical K L) :=
      { toFun := fun r ↦
          { toLinearMap := Δ r
            leibniz' := fun u v ↦ by
              simp [trivial_lie_zero ↥(radical K L) ↥(radical K L)] }
        map_add' := fun _ _ ↦ LieDerivation.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LieDerivation.ext fun _ ↦ by simp }
    refine ⟨F, G, Δ', hφ_eq, hF,
      fun a r r' ↦ by simp [trivial_lie_zero ↥(radical K L) ↥(radical K L)],
      hΔ_symm,
      fun a a' r' ↦ by
        simpa [trivial_lie_zero ↥(radical K L) ↥(radical K L)] using hGF a a' r',
      fun r r' a' ↦ by
        simpa [Δ', trivial_lie_zero ↥(radical K L) ↥(radical K L)] using hΔG a' r r'⟩

/-- External semidirect sum characterization of $A_{BD}$-structures when `R₀` is abelian: over a
field `K` of characteristic zero, if `R₀` is a finite-dimensional abelian Lie algebra and `S` is a
Killing Lie algebra, then `φ` on `R₀ ⋊⁅ψ⁆ S` is an $A_{BD}$-structure if and only if there exist
`K`-linear maps `F : S →ₗ[K] R₀`, `G : R₀ →ₗ[K] R₀`, and `Δ : R₀ →ₗ[K] Module.End K R₀` satisfying
`φ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') =
  inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r')`,
`ψ a (F a') = ψ a' (F a)`, `Δ r r' = Δ r' r`, `ψ a (G (ψ a' r)) = ψ a' (ψ a (G r))`, and
`Δ r (ψ a r') = ψ a (Δ r r')`. -/
theorem isABDStructure_semiDirectSum_iff_of_isLieAbelian {K R₀ S : Type*} [Field K] [CharZero K]
    [LieRing R₀] [LieAlgebra K R₀] [FiniteDimensional K R₀] [IsLieAbelian R₀]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    (ψ : S →ₗ⁅K⁆ LieDerivation K R₀ R₀)
    {φ : (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S) →ₗ[K] (R₀ ⋊⁅ψ⁆ S)} :
    IsABDStructure φ ↔
      ∃ (F : S →ₗ[K] R₀) (G : R₀ →ₗ[K] R₀) (Δ : R₀ →ₗ[K] Module.End K R₀),
        (∀ (a a' : S) (r r' : R₀),
          φ (inr ψ a + inl ψ r) (inr ψ a' + inl ψ r') =
            inl ψ (ψ a (F a') + ψ a (G r') + ψ a' (G r) + Δ r r')) ∧
        (∀ a a' : S, ψ a (F a') = ψ a' (F a)) ∧
        (∀ r r' : R₀, Δ r r' = Δ r' r) ∧
        (∀ (a a' : S) (r : R₀), ψ a (G (ψ a' r)) = ψ a' (ψ a (G r))) ∧
        (∀ (a : S) (r r' : R₀), Δ r (ψ a r') = ψ a (Δ r r')) := by
  rw [isABDStructure_semiDirectSum_iff ψ]
  constructor
  · rintro ⟨F, G, Δ, hφ_eq, hF, _, hΔ_symm, hGF, hΔG⟩
    refine ⟨F, G, coeDerivLinearMap K R₀ R₀ ∘ₗ Δ, hφ_eq, hF, hΔ_symm,
      fun a a' r ↦ by simpa [trivial_lie_zero R₀ R₀] using hGF a a' r,
      fun a r r' ↦ by simpa [trivial_lie_zero R₀ R₀] using hΔG r r' a⟩
  · rintro ⟨F, G, Δ, hφ_eq, hF, hΔ_symm, hGF, hΔG⟩
    let Δ' : R₀ →ₗ[K] LieDerivation K R₀ R₀ :=
      { toFun := fun r ↦
          { toLinearMap := Δ r
            leibniz' := fun u v ↦ by simp [trivial_lie_zero R₀ R₀] }
        map_add' := fun _ _ ↦ LieDerivation.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LieDerivation.ext fun _ ↦ by simp }
    refine ⟨F, G, Δ', hφ_eq, hF,
      fun a r r' ↦ by simp [trivial_lie_zero R₀ R₀],
      hΔ_symm,
      fun a a' r' ↦ by simpa [trivial_lie_zero R₀ R₀] using hGF a a' r',
      fun r r' a' ↦ by simpa [Δ', trivial_lie_zero R₀ R₀] using hΔG a' r r'⟩

end AbelianRadicalCharacterization

/-! ### 6. Abelian module semidirect sums and explicit nontrivial $A_{BD}$-constructors -/

section AbelianModuleSemiDirect

open LieAlgebra.SemiDirectSum

variable {R S M : Type*} [CommRing R] [LieRing S] [LieAlgebra R S]
  [AddCommGroup M] [Module R M] [LieRingModule S M] [LieModule R S M]

/-- Given `R`-linear maps `F : S →ₗ[R] M`, `G : M →ₗ[R] M`, and `Δ : M →ₗ[R] Module.End R M`,
construct the `R`-bilinear product on `AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S` sending
`(ofAbelian r, a)` and `(ofAbelian r', a')` to
`inl (ofAbelian (⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r'))`. -/
def abelianSemiDirectProd (F : S →ₗ[R] M) (G : M →ₗ[R] M) (Δ : M →ₗ[R] Module.End R M) :
    (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :=
  semiDirectProd (AbelianLie.lieHom R S M)
    ((AbelianLie.ofLinearEquiv R M).toLinearMap ∘ₗ F)
    ((AbelianLie.ofLinearEquiv R M).toLinearMap ∘ₗ G ∘ₗ
      (AbelianLie.ofLinearEquiv R M).symm.toLinearMap)
    ((LinearEquiv.arrowCongr (AbelianLie.ofLinearEquiv R M)
        (AbelianLie.ofLinearEquiv R M)).toLinearMap ∘ₗ
      Δ ∘ₗ (AbelianLie.ofLinearEquiv R M).symm.toLinearMap)

theorem abelianSemiDirectProd_def (F : S →ₗ[R] M) (G : M →ₗ[R] M) (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    abelianSemiDirectProd F G Δ z₁ z₂ =
      inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian
        (⁅z₁.right, F z₂.right⁆ + ⁅z₁.right, G (AbelianLie.ofAbelian.symm z₂.left)⁆ +
          ⁅z₂.right, G (AbelianLie.ofAbelian.symm z₁.left)⁆ +
          Δ (AbelianLie.ofAbelian.symm z₁.left) (AbelianLie.ofAbelian.symm z₂.left))) :=
  rfl

@[simp, grind =]
theorem abelianSemiDirectProd_left (F : S →ₗ[R] M) (G : M →ₗ[R] M) (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProd F G Δ z₁ z₂).left =
      AbelianLie.ofAbelian
        (⁅z₁.right, F z₂.right⁆ + ⁅z₁.right, G (AbelianLie.ofAbelian.symm z₂.left)⁆ +
          ⁅z₂.right, G (AbelianLie.ofAbelian.symm z₁.left)⁆ +
          Δ (AbelianLie.ofAbelian.symm z₁.left) (AbelianLie.ofAbelian.symm z₂.left)) :=
  rfl

@[simp, grind =]
theorem abelianSemiDirectProd_right (F : S →ₗ[R] M) (G : M →ₗ[R] M) (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProd F G Δ z₁ z₂).right = 0 :=
  rfl

theorem abelianSemiDirectProd_inr_add_inl (F : S →ₗ[R] M) (G : M →ₗ[R] M)
    (Δ : M →ₗ[R] Module.End R M) (a a' : S) (r r' : M) :
    abelianSemiDirectProd F G Δ
      (inr (AbelianLie.lieHom R S M) a + inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian r))
      (inr (AbelianLie.lieHom R S M) a' +
        inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian r')) =
      inl (AbelianLie.lieHom R S M)
        (AbelianLie.ofAbelian (⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r')) := by
  ext <;> simp

/-- Over any commutative ring `R`, `abelianSemiDirectProd F G Δ` is an $A_{BD}$-structure on
`AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S` if and only if `(F, G, Δ)` satisfy:
1. `⁅a, F a'⁆ = ⁅a', F a⁆`,
2. `Δ r r' = Δ r' r`,
3. `⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆`,
4. `Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆`. -/
theorem isABDStructure_abelianSemiDirectProd_iff (F : S →ₗ[R] M) (G : M →ₗ[R] M)
    (Δ : M →ₗ[R] Module.End R M) :
    IsABDStructure (abelianSemiDirectProd F G Δ) ↔
      (∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆) ∧
      (∀ r r' : M, Δ r r' = Δ r' r) ∧
      (∀ (a a' : S) (r : M), ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆) ∧
      (∀ (a : S) (r r' : M), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆) := by
  rw [abelianSemiDirectProd, isABDStructure_semiDirectProd_iff]
  constructor
  · rintro ⟨h1, _, h3, _, h5, h6⟩
    refine ⟨fun a a' ↦ AbelianLie.ofAbelian.injective (by simpa using h1 a a'),
      fun r r' ↦ AbelianLie.ofAbelian.injective
        (by simpa using h3 (AbelianLie.ofAbelian r) (AbelianLie.ofAbelian r')),
      fun a a' r ↦ AbelianLie.ofAbelian.injective
        (by simpa [AbelianLie.lie_eq_zero] using h5 a a' (AbelianLie.ofAbelian r)),
      fun a r r' ↦ AbelianLie.ofAbelian.injective
        (by simpa [AbelianLie.lie_eq_zero] using
          h6 (AbelianLie.ofAbelian r) (AbelianLie.ofAbelian r') a)⟩
  · rintro ⟨hF, hΔ_symm, hGF, hΔG⟩
    refine ⟨fun a a' ↦ by simp [hF a a'],
      fun a r r' ↦ by simp [AbelianLie.lie_eq_zero],
      fun r r' ↦ by simp [hΔ_symm (AbelianLie.ofAbelian.symm r) (AbelianLie.ofAbelian.symm r')],
      fun r r₁ r₂ ↦ by simp [AbelianLie.lie_eq_zero],
      fun a a' r' ↦ by simp [AbelianLie.lie_eq_zero, hGF a a' (AbelianLie.ofAbelian.symm r')],
      fun r r' a' ↦ by
        simp [AbelianLie.lie_eq_zero,
          hΔG a' (AbelianLie.ofAbelian.symm r) (AbelianLie.ofAbelian.symm r')]⟩

/-- First explicit $A_{BD}$-product family on `AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S`: given
`F : S →ₗ[R] M`, set `(r, a) ∘ (r', a') = inl (ofAbelian ⁅a, F a'⁆)`. -/
def abelianSemiDirectProdF (F : S →ₗ[R] M) :
    (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :=
  abelianSemiDirectProd F 0 0

theorem abelianSemiDirectProdF_def (F : S →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    abelianSemiDirectProdF F z₁ z₂ =
      inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian ⁅z₁.right, F z₂.right⁆) := by
  ext <;> simp [abelianSemiDirectProdF]

@[simp, grind =]
theorem abelianSemiDirectProdF_left (F : S →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdF F z₁ z₂).left = AbelianLie.ofAbelian ⁅z₁.right, F z₂.right⁆ := by
  simp [abelianSemiDirectProdF]

@[simp, grind =]
theorem abelianSemiDirectProdF_right (F : S →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdF F z₁ z₂).right = 0 :=
  rfl

/-- `abelianSemiDirectProdF F` defines an $A_{BD}$-structure on
`AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S` if and only if `∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆`. -/
theorem isABDStructure_abelianSemiDirectProdF_iff (F : S →ₗ[R] M) :
    IsABDStructure (abelianSemiDirectProdF F) ↔ ∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆ := by
  rw [abelianSemiDirectProdF, isABDStructure_abelianSemiDirectProd_iff]
  simp

theorem isABDStructure_abelianSemiDirectProdF {F : S →ₗ[R] M}
    (hF : ∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆) :
    IsABDStructure (abelianSemiDirectProdF F) :=
  (isABDStructure_abelianSemiDirectProdF_iff F).mpr hF

/-- `abelianSemiDirectProdF F` is nonzero if and only if `∃ a a' : S, ⁅a, F a'⁆ ≠ 0`. -/
theorem abelianSemiDirectProdF_ne_zero_iff (F : S →ₗ[R] M) :
    abelianSemiDirectProdF F ≠ 0 ↔ ∃ a a' : S, ⁅a, F a'⁆ ≠ 0 := by
  rw [ne_eq, LinearMap.ext_iff₂, not_forall]
  constructor
  · rintro ⟨z₁, h₁⟩
    rw [not_forall] at h₁
    obtain ⟨z₂, hz⟩ := h₁
    refine ⟨z₁.right, z₂.right, fun h0 ↦ hz ?_⟩
    ext <;> simp [h0]
  · rintro ⟨a, a', ha⟩
    refine ⟨inr (AbelianLie.lieHom R S M) a, fun hall ↦ ha ?_⟩
    have h := congrArg (fun z ↦ AbelianLie.ofAbelian.symm z.left)
      (hall (inr (AbelianLie.lieHom R S M) a'))
    simpa using h

/-- `abelianSemiDirectProdF F` is nonzero if and only if the image of `F` is not contained in the
invariant submodule `LieModule.maxTrivSubmodule R S M`. -/
theorem abelianSemiDirectProdF_ne_zero_iff_notMem (F : S →ₗ[R] M) :
    abelianSemiDirectProdF F ≠ 0 ↔ ∃ a' : S, F a' ∉ LieModule.maxTrivSubmodule R S M := by
  rw [abelianSemiDirectProdF_ne_zero_iff]
  simp only [LieModule.mem_maxTrivSubmodule, not_forall]
  exact ⟨fun ⟨a, a', h⟩ ↦ ⟨a', a, h⟩, fun ⟨a', a, h⟩ ↦ ⟨a, a', h⟩⟩

variable (S) in
/-- Second explicit $A_{BD}$-product family on `AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S`: given
`G : M →ₗ[R] M`, set `(r, a) ∘ (r', a') = inl (ofAbelian (⁅a, G r'⁆ + ⁅a', G r⁆))`. -/
def abelianSemiDirectProdG (G : M →ₗ[R] M) :
    (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :=
  abelianSemiDirectProd (0 : S →ₗ[R] M) G 0

theorem abelianSemiDirectProdG_def (G : M →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    abelianSemiDirectProdG S G z₁ z₂ =
      inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian
        (⁅z₁.right, G (AbelianLie.ofAbelian.symm z₂.left)⁆ +
          ⁅z₂.right, G (AbelianLie.ofAbelian.symm z₁.left)⁆)) := by
  ext <;> simp [abelianSemiDirectProdG]

@[simp, grind =]
theorem abelianSemiDirectProdG_left (G : M →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdG S G z₁ z₂).left =
      AbelianLie.ofAbelian
        (⁅z₁.right, G (AbelianLie.ofAbelian.symm z₂.left)⁆ +
          ⁅z₂.right, G (AbelianLie.ofAbelian.symm z₁.left)⁆) := by
  simp [abelianSemiDirectProdG]

@[simp, grind =]
theorem abelianSemiDirectProdG_right (G : M →ₗ[R] M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdG S G z₁ z₂).right = 0 :=
  rfl

/-- `abelianSemiDirectProdG S G` defines an $A_{BD}$-structure on
`AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S` if and only if
`∀ (a a' : S) (r : M), ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆`. -/
theorem isABDStructure_abelianSemiDirectProdG_iff (G : M →ₗ[R] M) :
    IsABDStructure (abelianSemiDirectProdG S G) ↔
      ∀ (a a' : S) (r : M), ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆ := by
  rw [abelianSemiDirectProdG, isABDStructure_abelianSemiDirectProd_iff]
  simp

theorem isABDStructure_abelianSemiDirectProdG {G : M →ₗ[R] M}
    (hG : ∀ (a a' : S) (r : M), ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆) :
    IsABDStructure (abelianSemiDirectProdG S G) :=
  (isABDStructure_abelianSemiDirectProdG_iff G).mpr hG

/-- `abelianSemiDirectProdG S G` is nonzero if and only if `∃ (a : S) (r : M), ⁅a, G r⁆ ≠ 0`. -/
theorem abelianSemiDirectProdG_ne_zero_iff (G : M →ₗ[R] M) :
    abelianSemiDirectProdG S G ≠ 0 ↔ ∃ (a : S) (r : M), ⁅a, G r⁆ ≠ 0 := by
  rw [ne_eq, LinearMap.ext_iff₂, not_forall]
  constructor
  · rintro ⟨z₁, h₁⟩
    rw [not_forall] at h₁
    obtain ⟨z₂, hz⟩ := h₁
    by_contra! hall
    apply hz
    ext <;> simp [hall]
  · rintro ⟨a, r, har⟩
    refine ⟨inr (AbelianLie.lieHom R S M) a, fun hall ↦ har ?_⟩
    have h := congrArg (fun z ↦ AbelianLie.ofAbelian.symm z.left)
      (hall (inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian r)))
    simpa using h

/-- `abelianSemiDirectProdG S G` is nonzero if and only if the image of `G` is not contained in the
invariant submodule `LieModule.maxTrivSubmodule R S M`. -/
theorem abelianSemiDirectProdG_ne_zero_iff_notMem (G : M →ₗ[R] M) :
    abelianSemiDirectProdG S G ≠ 0 ↔ ∃ r : M, G r ∉ LieModule.maxTrivSubmodule R S M := by
  rw [abelianSemiDirectProdG_ne_zero_iff]
  simp only [LieModule.mem_maxTrivSubmodule, not_forall]
  exact ⟨fun ⟨a, r, h⟩ ↦ ⟨r, a, h⟩, fun ⟨r, a, h⟩ ↦ ⟨a, r, h⟩⟩

variable (S) in
/-- Third explicit $A_{BD}$-product family on `AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S`: given
`Δ : M →ₗ[R] Module.End R M`, set `(r, a) ∘ (r', a') = inl (ofAbelian (Δ r r'))`. -/
def abelianSemiDirectProdDelta (Δ : M →ₗ[R] Module.End R M) :
    (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) →ₗ[R]
      (AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :=
  abelianSemiDirectProd (0 : S →ₗ[R] M) 0 Δ

theorem abelianSemiDirectProdDelta_def (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    abelianSemiDirectProdDelta S Δ z₁ z₂ =
      inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian
        (Δ (AbelianLie.ofAbelian.symm z₁.left) (AbelianLie.ofAbelian.symm z₂.left))) := by
  ext <;> simp [abelianSemiDirectProdDelta]

@[simp, grind =]
theorem abelianSemiDirectProdDelta_left (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdDelta S Δ z₁ z₂).left =
      AbelianLie.ofAbelian
        (Δ (AbelianLie.ofAbelian.symm z₁.left) (AbelianLie.ofAbelian.symm z₂.left)) := by
  simp [abelianSemiDirectProdDelta]

@[simp, grind =]
theorem abelianSemiDirectProdDelta_right (Δ : M →ₗ[R] Module.End R M)
    (z₁ z₂ : AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S) :
    (abelianSemiDirectProdDelta S Δ z₁ z₂).right = 0 :=
  rfl

/-- `abelianSemiDirectProdDelta S Δ` defines an $A_{BD}$-structure on
`AbelianLie M ⋊⁅AbelianLie.lieHom R S M⁆ S` if and only if `Δ` is symmetric and `S`-equivariant in
its second argument (`∀ a r r', Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆`). -/
theorem isABDStructure_abelianSemiDirectProdDelta_iff (Δ : M →ₗ[R] Module.End R M) :
    IsABDStructure (abelianSemiDirectProdDelta S Δ) ↔
      (∀ r r' : M, Δ r r' = Δ r' r) ∧ ∀ (a : S) (r r' : M), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆ := by
  rw [abelianSemiDirectProdDelta, isABDStructure_abelianSemiDirectProd_iff]
  simp

theorem isABDStructure_abelianSemiDirectProdDelta {Δ : M →ₗ[R] Module.End R M}
    (hSymm : ∀ r r' : M, Δ r r' = Δ r' r)
    (hEquiv : ∀ (a : S) (r r' : M), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆) :
    IsABDStructure (abelianSemiDirectProdDelta S Δ) :=
  (isABDStructure_abelianSemiDirectProdDelta_iff Δ).mpr ⟨hSymm, hEquiv⟩

@[simp]
theorem abelianSemiDirectProdDelta_eq_zero_iff (Δ : M →ₗ[R] Module.End R M) :
    abelianSemiDirectProdDelta S Δ = 0 ↔ Δ = 0 := by
  refine ⟨fun h ↦ LinearMap.ext₂ fun r r' ↦ ?_, ?_⟩
  · have hrr' := congrArg (fun z ↦ AbelianLie.ofAbelian.symm z.left)
      (congr($h (inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian r))
        (inl (AbelianLie.lieHom R S M) (AbelianLie.ofAbelian r'))))
    simpa using hrr'
  · rintro rfl
    refine LinearMap.ext₂ fun z₁ z₂ ↦ ?_
    ext <;> simp

/-- `abelianSemiDirectProdDelta S Δ` is nonzero if and only if `Δ ≠ 0`. -/
theorem abelianSemiDirectProdDelta_ne_zero_iff (Δ : M →ₗ[R] Module.End R M) :
    abelianSemiDirectProdDelta S Δ ≠ 0 ↔ Δ ≠ 0 :=
  not_congr (abelianSemiDirectProdDelta_eq_zero_iff Δ)

end AbelianModuleSemiDirect

section AbelianModuleSemiDirectField

open LieAlgebra

/-- Over a field `K` of characteristic zero, if `S` is a Killing Lie algebra and `M` is a
finite-dimensional `S`-module, then a `K`-bilinear product `φ` on
`AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S` is an $A_{BD}$-structure if and only if
`φ = abelianSemiDirectProd F G Δ` for `K`-linear maps `F : S →ₗ[K] M`, `G : M →ₗ[K] M`, and
`Δ : M →ₗ[K] Module.End K M` satisfying `⁅a, F a'⁆ = ⁅a', F a⁆`, `Δ r r' = Δ r' r`,
`⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆`, and `Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆`. -/
theorem isABDStructure_abelianSemiDirect_iff {K S M : Type*} [Field K] [CharZero K]
    [LieRing S] [LieAlgebra K S] [IsKilling K S]
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M] [FiniteDimensional K M]
    {φ : (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S) →ₗ[K]
      (AbelianLie M ⋊⁅AbelianLie.lieHom K S M⁆ S)} :
    IsABDStructure φ ↔
      ∃ (F : S →ₗ[K] M) (G : M →ₗ[K] M) (Δ : M →ₗ[K] Module.End K M),
        φ = abelianSemiDirectProd F G Δ ∧
        (∀ a a' : S, ⁅a, F a'⁆ = ⁅a', F a⁆) ∧
        (∀ r r' : M, Δ r r' = Δ r' r) ∧
        (∀ (a a' : S) (r : M), ⁅a, G ⁅a', r⁆⁆ = ⁅a', ⁅a, G r⁆⁆) ∧
        (∀ (a : S) (r r' : M), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆) := by
  constructor
  · intro hφ
    obtain ⟨F₀, G₀, Δ₀, hφ_eq, hF₀, hΔ₀_symm, hGF₀, hΔG₀⟩ :=
      (isABDStructure_semiDirectSum_iff_of_isLieAbelian (AbelianLie.lieHom K S M)).mp hφ
    let e := AbelianLie.ofLinearEquiv K M
    let F : S →ₗ[K] M := e.symm.toLinearMap ∘ₗ F₀
    let G : M →ₗ[K] M := e.symm.toLinearMap ∘ₗ G₀ ∘ₗ e.toLinearMap
    let Δ : M →ₗ[K] Module.End K M :=
      (LinearEquiv.arrowCongr e.symm e.symm).toLinearMap ∘ₗ Δ₀ ∘ₗ e.toLinearMap
    refine ⟨F, G, Δ, LinearMap.ext₂ fun z₁ z₂ ↦ ?_,
      fun a a' ↦ AbelianLie.ofAbelian.injective (by simpa [F, e] using hF₀ a a'),
      fun r r' ↦ AbelianLie.ofAbelian.injective
        (by simpa [Δ, e] using hΔ₀_symm (AbelianLie.ofAbelian r) (AbelianLie.ofAbelian r')),
      fun a a' r ↦ AbelianLie.ofAbelian.injective
        (by simpa [G, e] using hGF₀ a a' (AbelianLie.ofAbelian r)),
      fun a r r' ↦ AbelianLie.ofAbelian.injective
        (by simpa [Δ, e] using hΔG₀ a (AbelianLie.ofAbelian r) (AbelianLie.ofAbelian r'))⟩
    let ψ := AbelianLie.lieHom K S M
    have hz₁ : z₁ = SemiDirectSum.inr ψ z₁.right +
        SemiDirectSum.inl ψ (AbelianLie.ofAbelian (AbelianLie.ofAbelian.symm z₁.left)) := by
      ext <;> simp
    have hz₂ : z₂ = SemiDirectSum.inr ψ z₂.right +
        SemiDirectSum.inl ψ (AbelianLie.ofAbelian (AbelianLie.ofAbelian.symm z₂.left)) := by
      ext <;> simp
    conv_lhs => rw [hz₁, hz₂]
    rw [hφ_eq]
    ext <;> simp [F, G, Δ, e]
  · rintro ⟨F, G, Δ, rfl, hF, hΔ_symm, hGF, hΔG⟩
    exact (isABDStructure_abelianSemiDirectProd_iff F G Δ).mpr ⟨hF, hΔ_symm, hGF, hΔG⟩

end AbelianModuleSemiDirectField

end LieBiderivation

end Papers.arxiv_2503_13059
