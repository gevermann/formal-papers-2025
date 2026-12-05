module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Gregorio Rodríguez-Nieto, Olga Patricia Salazar-Díaz, Andrés Sarrazola-Alzate, and Raúl
Velásquez, "On Derivations of Tensor Products of Perm Algebras and Associative Algebras",
arXiv:2510.23613 (2025-10-08), https://arxiv.org/abs/2510.23613. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Dialgebra.Diderivation
public import PaperLib.Algebra.Dialgebra.Derivation
public import PaperLib.Algebra.Dialgebra.Perm
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Diderivations on Tensor Product Dialgebras

Formalization of Section 3 of Rodríguez-Nieto, Salazar-Díaz,
Sarrazola-Alzate, and Velásquez, *On Derivations of Tensor Products of Perm Algebras and
Associative Algebras* (`arXiv:2510.23613`), characterizing
dialgebra diderivations on `Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A` for a
unital associative algebra `A` over a field `k`.

## Main declarations

- `diderBipolyOne`, `isLeftUnit_diderBipolyOne`,
  `diderBipolyBasis`: left unit `1 ⊗ 1` and canonical monomial basis
  `X^{i₁} ⊗ X^{i₂}` on `PermPolynomial k ⊗[k] k[X]`.
- `dider_general_eq`: mixed Leibniz expansion on pure tensors via the left
  unit `1 ⊗ 1`.
- `eq_zero_of_leftDeriv_apply_one_X`: rigidity of left derivations on
  `PermPolynomial k ⊗[k] k[X]` (vanishing on `1 ⊗ 1` and `1 ⊗ X` forces vanishing
  everywhere).
- `dider_perm_coord`, `dider_perm_lemma`: coordinate
  decomposition of `δ (p ⊗ 1)` into left derivations with uniform finite support.
- `dider_alg_coord`, `dider_alg_lemma`: coordinate
  decomposition of `δ (e ⊗ a)` into associative derivations of `A` with pointwise finite
  support.
- `mul_bipolyBasis_eq`, `dider_decomp_repaired`,
  `dider_decomp_clean`, `dider_decomp_finiteDimensional`,
  `dider_decomp_finiteDimensional_end`: evaluation-at-zero basis action,
  repaired general decomposition with pointwise-finite `δ'` and uniformly finite `dcap` in
  `leftDerivationSubmodule`, clean `(ℕ × ℕ, I)` formulation, and uniform finite-support and
  operator-level upgrades under `[FiniteDimensional k A]`.
- `dider_dcap_not_rightDerivation`,
  `dider_infDim_not_uniformFinite`,
  `witness_diderivation_matrix_two`: separation witnesses showing `dcap` need
  not belong to `rightDerivationSubmodule` and `δ'` need not have uniform finite support when
  `A` is infinite-dimensional, plus an explicit nontrivial diderivation over `ℚ` and
  `Matrix (Fin 2) (Fin 2) ℚ` with both derivation and left-derivation components nonzero.

## Source correspondence

- `On_Derivations_of_Tensor_Products.tex`:
  - Section 3, Equation (line 425): `dider_general_eq`.
  - Section 3, Lemma 3.1 (lines 430--446): `eq_zero_of_leftDeriv_apply_one_X`, `dider_perm_coord`,
    `dider_perm_lemma`.
  - Section 3, Lemma 3.2 (lines 466--480): `dider_alg_coord`, `dider_alg_lemma`.
  - Section 3, Theorem 3.3 (lines 484--501): `mul_bipolyBasis_eq`, `dider_decomp_repaired`,
    `dider_decomp_clean`, `dider_decomp_finiteDimensional`, `dider_decomp_finiteDimensional_end`,
    `witness_diderivation_matrix_two`.

## Formalization Notes

- In `On_Derivations_of_Tensor_Products.tex` Section 3 (line 423
  and Theorem 3.3 line 489), the perm-side coordinate maps are described as right derivations
  (`rightDerivationSubmodule`), whereas Lemma 3.1 (line 445) and the mixed Leibniz rule require
  them to be left derivations (`leftDerivationSubmodule`), and `dider_dcap_not_rightDerivation` /
  `witness_diderivation_matrix_two` exhibit diderivations whose perm coordinates do not lie in
  `rightDerivationSubmodule`.
- In Theorem 3.3 (line 489), `δ_{(i,k)}` is stated to vanish identically as an endomorphism of `A`
  for all but finitely many `(i, k)` without assuming `A` is finite-dimensional; for arbitrary
  `A`, only pointwise finiteness holds (`dider_decomp_repaired`), `dider_infDim_not_uniformFinite`
  shows uniform finiteness fails on `MvPolynomial ℕ ℚ`, while uniform operator-level finiteness
  holds under `[FiniteDimensional k A]` (`dider_decomp_finiteDimensional`,
  `dider_decomp_finiteDimensional_end`).
- Lemma 3.1 and Lemma 3.2 index `dcap` and `δ'` over `(ℕ × ℕ) × I` despite each depending on a
  single factor (`I` and `ℕ × ℕ` respectively); both the `(ℕ × ℕ) × I` statements and the clean
  single-index statements are formalized (`dider_perm_lemma` / `dider_perm_coord`,
  `dider_alg_lemma` / `dider_alg_coord`, `dider_decomp_repaired` / `dider_decomp_clean`).
- Section 3 holds over an arbitrary field `k` (characteristic zero is not required).
-/

@[expose] public section

namespace Papers.arxiv_2510_23613

open PermAlgebra
open Dialgebra (TensorDialgebra)
open scoped Polynomial TensorProduct

noncomputable section

section Helpers

/-- Canonical left unit `1 ⊗ 1` in `PermPolynomial k ⊗[k] k[X]`. -/
def diderBipolyOne (k : Type*) [CommRing k] : PermPolynomial k ⊗[k] k[X] :=
  PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])

/-- Definitional formula for `diderBipolyOne`. -/
theorem diderBipolyOne_def (k : Type*) [CommRing k] :
    diderBipolyOne k = PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X]) :=
  rfl

/-- `diderBipolyOne k` is a left unit in `PermPolynomial k ⊗[k] k[X]`. -/
theorem isLeftUnit_diderBipolyOne {k : Type*} [CommRing k]
    (q : PermPolynomial k ⊗[k] k[X]) :
    diderBipolyOne k * q = q :=
  PermAlgebra.tensor_isLeftUnit_tmul_one PermPolynomial.ofPoly_one_mul q

/-- Canonical monomial basis `(i₁, i₂) ↦ ofPoly (X ^ i₁) ⊗ X ^ i₂` of
`PermPolynomial k ⊗[k] k[X]`. -/
def diderBipolyBasis (k : Type*) [CommRing k] :
    Module.Basis (ℕ × ℕ) k (PermPolynomial k ⊗[k] k[X]) :=
  Module.Basis.tensorProduct (PermPolynomial.basisMonomials k) (Polynomial.basisMonomials k)

/-- Definitional formula for `diderBipolyBasis`. -/
theorem diderBipolyBasis_def (k : Type*) [CommRing k] :
    diderBipolyBasis k =
      Module.Basis.tensorProduct (PermPolynomial.basisMonomials k)
        (Polynomial.basisMonomials k) :=
  rfl

/-- Evaluation of `diderBipolyBasis` at `(i₁, i₂)`. -/
@[simp, grind =]
theorem diderBipolyBasis_apply (k : Type*) [CommRing k] (i₁ i₂ : ℕ) :
    diderBipolyBasis k (i₁, i₂) =
      PermPolynomial.ofPoly (Polynomial.X ^ i₁ : k[X]) ⊗ₜ[k] (Polynomial.X ^ i₂ : k[X]) := by
  simp [diderBipolyBasis, Polynomial.X_pow_eq_monomial]

/-- Coordinate representation of a pure tensor in `diderBipolyBasis`. -/
@[simp, grind =]
theorem diderBipolyBasis_repr_tmul (k : Type*) [CommRing k] (p : PermPolynomial k) (f : k[X])
    (i₁ i₂ : ℕ) :
    (diderBipolyBasis k).repr (p ⊗ₜ[k] f) (i₁, i₂) =
      f.coeff i₂ * (PermPolynomial.ofPoly.symm p).coeff i₁ := by
  simp [diderBipolyBasis]
  rfl

end Helpers

section LeibnizAndRigidity

/-- Mixed Leibniz identity on `Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A`
expressed using the left unit `diderBipolyOne k`. -/
theorem dider_general_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
    (p : PermPolynomial k ⊗[k] k[X]) (a : A) :
    (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
        (TensorDialgebra.tmul p a) =
      DialgebraRing.dashv
          ((δ : Module.End k _) (TensorDialgebra.tmul (diderBipolyOne k) a))
          (TensorDialgebra.tmul p (1 : A)) +
        DialgebraRing.vdash
          (TensorDialgebra.tmul (diderBipolyOne k) a)
          ((δ : Module.End k _) (TensorDialgebra.tmul p (1 : A))) :=
  TensorDialgebra.diderivation_apply_tmul isLeftUnit_diderBipolyOne δ p a

/-- Rigidity of left derivations on `PermPolynomial k ⊗[k] k[X]`: any left derivation
vanishing on `1 ⊗ 1` and `1 ⊗ X` vanishes identically. -/
theorem eq_zero_of_leftDeriv_apply_one_X {k : Type*} [CommRing k]
    {D : Module.End k (PermPolynomial k ⊗[k] k[X])}
    (hD : D ∈ leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]))
    (h1 : D (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])) = 0)
    (hX : D (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] Polynomial.X) = 0) :
    D = 0 := by
  have hD_mul := (mem_leftDerivationSubmodule).mp hD
  have hpow : ∀ n : ℕ,
      D (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ n)) = 0 := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using h1
    | succ n ih =>
      have hmul :
          PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] ((Polynomial.X : k[X]) ^ (n + 1)) =
            (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] ((Polynomial.X : k[X]) ^ n)) *
              (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) := by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul, pow_succ]
      rw [hmul, hD_mul, ih, hX, mul_zero, mul_zero, add_zero]
  have hright : ∀ f : k[X],
      D (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] f) = 0 := by
    let phi : k[X] →ₗ[k] PermPolynomial k ⊗[k] k[X] :=
      D.comp (TensorProduct.mk k (PermPolynomial k) k[X] (PermPolynomial.ofPoly (1 : k[X])))
    have hphi : phi = 0 := (Polynomial.basisMonomials k).ext fun n ↦ by
      simpa only [phi, LinearMap.comp_apply, TensorProduct.mk_apply,
        Polynomial.coe_basisMonomials, ← Polynomial.X_pow_eq_monomial,
        LinearMap.zero_apply] using hpow n
    intro f
    exact LinearMap.congr_fun hphi f
  have hleft : ∀ p : PermPolynomial k,
      D (p ⊗ₜ[k] (1 : k[X])) = 0 := by
    intro p
    let c : k := (PermPolynomial.ofPoly.symm p).eval 0
    have hprod :
        (p ⊗ₜ[k] (1 : k[X])) *
            (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])) =
          c • (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, PermPolynomial.mul_eq_eval_smul,
        TensorProduct.smul_tmul', c]
    have hD_prod := hD_mul (p ⊗ₜ[k] (1 : k[X]))
      (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X]))
    rw [h1, mul_zero, zero_add] at hD_prod
    have hunit :
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])) *
            D (p ⊗ₜ[k] (1 : k[X])) =
          D (p ⊗ₜ[k] (1 : k[X])) :=
      PermAlgebra.tensor_isLeftUnit_tmul_one PermPolynomial.ofPoly_one_mul _
    rw [hunit] at hD_prod
    rw [← hD_prod, hprod, map_smul, h1, smul_zero]
  refine TensorProduct.ext' fun p f ↦ ?_
  have hfac :
      p ⊗ₜ[k] f =
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] f) * (p ⊗ₜ[k] (1 : k[X])) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul, mul_one]
  rw [hfac, hD_mul, hleft p, hright f, mul_zero, mul_zero, add_zero, LinearMap.zero_apply]

end LeibnizAndRigidity

section Lemma31

/-- Coordinate decomposition of `δ (p ⊗ 1)` indexed by `I` with **uniform** finite support
on the perm algebra side, proved via `eq_zero_of_leftDeriv_apply_one_X`. -/
theorem dider_perm_coord {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ dcap : I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]),
      (∃ s : Finset I, ∀ l ∉ s, dcap l = 0) ∧
      ∀ p : PermPolynomial k ⊗[k] k[X],
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul p (1 : A)) =
          ∑ᶠ l : I, TensorDialgebra.tmul ((dcap l : Module.End k _) p) (u l) := by
  classical
  let dcap : I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]) :=
    fun l ↦ ⟨TensorDialgebra.permLeftDerivCoord u δ l,
      TensorDialgebra.permLeftDerivCoord_mem u δ l⟩
  have h1 := TensorDialgebra.permLeftDerivCoord_support_finite u δ
    (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X]))
  have hX := TensorDialgebra.permLeftDerivCoord_support_finite u δ
    (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] Polynomial.X)
  refine ⟨dcap, ⟨h1.toFinset ∪ hX.toFinset, fun l hl ↦ ?_⟩, fun p ↦ ?_⟩
  · have hl1 : l ∉ h1.toFinset := fun h ↦ hl (Finset.mem_union_left _ h)
    have hlX : l ∉ hX.toFinset := fun h ↦ hl (Finset.mem_union_right _ h)
    have hl1' : (TensorDialgebra.permLeftDerivCoord u δ l)
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])) = 0 := by
      simpa [Set.Finite.mem_toFinset] using hl1
    have hlX' : (TensorDialgebra.permLeftDerivCoord u δ l)
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] Polynomial.X) = 0 := by
      simpa [Set.Finite.mem_toFinset] using hlX
    exact Subtype.ext (eq_zero_of_leftDeriv_apply_one_X (dcap l).2 hl1' hlX')
  · exact TensorDialgebra.finsum_tmul_permLeftDerivCoord u δ p

/-- `(ℕ × ℕ) × I`-indexed version of the perm-coordinate decomposition of `δ (p ⊗ 1)`, with
uniform finite support. -/
theorem dider_perm_lemma {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ dcap : (ℕ × ℕ) × I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]),
      (∃ s : Finset ((ℕ × ℕ) × I), ∀ ik ∉ s, dcap ik = 0) ∧
      ∀ p : PermPolynomial k ⊗[k] k[X],
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul p (1 : A)) =
          ∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul ((dcap ik : Module.End k _) p) (u ik.2) := by
  classical
  obtain ⟨dcap₀, ⟨s₀, hs₀⟩, hrec⟩ := dider_perm_coord u δ
  let dcap : (ℕ × ℕ) × I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]) :=
    fun ik ↦ if ik.1 = (0, 0) then dcap₀ ik.2 else 0
  let s : Finset ((ℕ × ℕ) × I) := s₀.image (fun l ↦ ((0, 0), l))
  refine ⟨dcap, ⟨s, fun ik hik ↦ ?_⟩, fun p ↦ ?_⟩
  · rcases ik with ⟨i, l⟩
    by_cases hi : i = (0, 0)
    · subst hi
      have hl : l ∉ s₀ := fun h ↦ hik (Finset.mem_image_of_mem _ h)
      simp only [dcap, ↓reduceIte, hs₀ l hl]
    · simp only [dcap, hi, ↓reduceIte]
  · rw [hrec p]
    have hsupp₀ : Function.support (fun l ↦ TensorDialgebra.tmul (R := k)
        ((dcap₀ l : Module.End k (PermPolynomial k ⊗[k] k[X])) p) (u l)) ⊆
        (s₀ : Set I) := by
      intro l hl
      by_contra hns
      simp only [Function.mem_support, ne_eq, hs₀ l hns, ZeroMemClass.coe_zero,
        LinearMap.zero_apply, TensorDialgebra.zero_tmul, not_true_eq_false] at hl
    have hsupp : Function.support (fun ik : (ℕ × ℕ) × I ↦
        TensorDialgebra.tmul (R := k)
          ((dcap ik : Module.End k (PermPolynomial k ⊗[k] k[X])) p) (u ik.2)) ⊆
        (s : Set ((ℕ × ℕ) × I)) := by
      rintro ⟨i, l⟩ hl
      by_contra hns
      have h0 : dcap (i, l) = 0 := by
        by_cases hi : i = (0, 0)
        · subst hi
          have hls : l ∉ s₀ := fun h ↦ hns (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h))
          simp only [dcap, ↓reduceIte, hs₀ l hls]
        · simp only [dcap, hi, ↓reduceIte]
      simp only [Function.mem_support, ne_eq, h0, ZeroMemClass.coe_zero, LinearMap.zero_apply,
        TensorDialgebra.zero_tmul, not_true_eq_false] at hl
    rw [finsum_eq_sum_of_support_subset _ hsupp₀, finsum_eq_sum_of_support_subset _ hsupp]
    symm
    rw [Finset.sum_image (fun l₁ _ l₂ _ h ↦ (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [dcap]

end Lemma31

section Lemma32

/-- Coordinate maps
`Dialgebra.TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i`
are associative derivations of `A` with pointwise finite support reconstructing `δ (e ⊗ a)`. -/
theorem dider_alg_coord {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    (∀ i : ℕ × ℕ,
      TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i ∈
        TauCeti.derivationLieAlgebra k A) ∧
    (∀ a : A, Function.HasFiniteSupport (fun i : ℕ × ℕ ↦
      TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i a)) ∧
    (∀ a : A,
      (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
          (TensorDialgebra.tmul (diderBipolyOne k) a) =
        ∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul (diderBipolyBasis k i)
          (TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i a)) :=
  ⟨fun i ↦ TensorDialgebra.algDiderivCoord_mem (diderBipolyBasis k) isLeftUnit_diderBipolyOne δ i,
   fun a ↦ TensorDialgebra.algDiderivCoord_support_finite
     (diderBipolyBasis k) (diderBipolyOne k) δ a,
   fun a ↦ TensorDialgebra.finsum_tmul_algDiderivCoord
     (diderBipolyBasis k) (diderBipolyOne k) δ a⟩

/-- `(ℕ × ℕ) × I`-indexed version of the algebra-coordinate decomposition of `δ (e ⊗ a)`,
handling both empty `I` (`Subsingleton A`) and nonempty `I`. -/
theorem dider_alg_lemma {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ δ' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k A,
      (∀ a : A, Function.HasFiniteSupport (fun ik ↦ (δ' ik : Module.End k A) a)) ∧
      (∀ a : A,
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul (diderBipolyOne k) a) =
          ∑ᶠ ik : (ℕ × ℕ) × I,
            TensorDialgebra.tmul (diderBipolyBasis k ik.1) ((δ' ik : Module.End k A) a)) := by
  classical
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · refine ⟨fun _ ↦ 0, fun a ↦ Set.finite_empty.subset (fun _ h ↦ by simp at h), fun a ↦ ?_⟩
    have hSub : Subsingleton A := by
      refine ⟨fun x y ↦ u.repr.injective ?_⟩
      ext i
      exact hEmpty.elim i
    have ha : a = 0 := Subsingleton.elim a 0
    simp [ha]
  · obtain ⟨hmem, hsupp, hrec⟩ := dider_alg_coord δ
    let k₀ : I := Classical.arbitrary I
    let δ' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k A := fun ik ↦
      if ik.2 = k₀ then
        ⟨TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ ik.1,
          hmem ik.1⟩
      else 0
    refine ⟨δ', fun a ↦ ?_, fun a ↦ ?_⟩
    · refine ((hsupp a).toFinset.image (fun i ↦ (i, k₀))).finite_toSet.subset ?_
      rintro ⟨i, l⟩ hl
      simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_image] at hl ⊢
      by_cases hlk : l = k₀
      · subst hlk
        refine ⟨i, ?_, rfl⟩
        simpa [δ', Set.Finite.mem_toFinset] using hl
      · exfalso
        apply hl
        simp [δ', hlk]
    · rw [hrec a]
      have hfin : (Function.support fun i : ℕ × ℕ ↦
          TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i a).Finite :=
        hsupp a
      have hsupp₁ : Function.support (fun i : ℕ × ℕ ↦
          TensorDialgebra.tmul (R := k) (diderBipolyBasis k i)
            (TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i a)) ⊆
          (hfin.toFinset : Set (ℕ × ℕ)) := by
        intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support, ne_eq]
        intro h0
        apply hi
        rw [h0, TensorDialgebra.tmul_zero]
      have hsupp₂ : Function.support (fun ik : (ℕ × ℕ) × I ↦
          TensorDialgebra.tmul (R := k) (diderBipolyBasis k ik.1) ((δ' ik : Module.End k A) a)) ⊆
          ((hfin.toFinset.image (fun i ↦ (i, k₀))) : Set ((ℕ × ℕ) × I)) := by
        rintro ⟨i, l⟩ hl
        simp only [Function.mem_support, ne_eq] at hl
        rw [Finset.mem_coe, Finset.mem_image]
        by_cases hlk : l = k₀
        · subst hlk
          refine ⟨i, ?_, rfl⟩
          rw [hfin.mem_toFinset, Function.mem_support, ne_eq]
          intro h0
          apply hl
          simp [δ', h0]
        · exfalso
          apply hl
          simp [δ', hlk]
      rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂]
      symm
      rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [δ']

end Lemma32

section Theorem33

/-- Action of right multiplication by a basis monomial `diderBipolyBasis k (i₁, i₂)` on pure
tensors of `PermPolynomial k ⊗[k] k[X]`:
`(ofPoly P ⊗ f) * (ofPoly (X ^ i₁) ⊗ X ^ i₂) = ofPoly (P.eval 0 • X ^ i₁) ⊗ (X ^ i₂ * f)`. -/
theorem mul_bipolyBasis_eq {k : Type*} [CommRing k] (P f : k[X]) (i₁ i₂ : ℕ) :
    (PermPolynomial.ofPoly P ⊗ₜ[k] f) * diderBipolyBasis k (i₁, i₂) =
      PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i₁) ⊗ₜ[k]
        (Polynomial.X ^ i₂ * f) := by
  simp only [diderBipolyBasis_apply, Algebra.TensorProduct.tmul_mul_tmul,
    PermPolynomial.ofPoly_mul_ofPoly, mul_comm f (Polynomial.X ^ i₂)]

private lemma dashv_right_finsum_dider {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A]
    (z : TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)
    {g : ι → TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A}
    (hg : Function.HasFiniteSupport g) :
    DialgebraRing.dashv (∑ᶠ i, g i) z = ∑ᶠ i, DialgebraRing.dashv (g i) z :=
  (DialgebraModule.dashvRight k z).toAddMonoidHom.map_finsum hg

private lemma vdash_left_finsum_dider {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A]
    (z : TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)
    {g : ι → TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A}
    (hg : Function.HasFiniteSupport g) :
    DialgebraRing.vdash z (∑ᶠ i, g i) = ∑ᶠ i, DialgebraRing.vdash z (g i) :=
  (DialgebraModule.vdashLeft k z).toAddMonoidHom.map_finsum hg

/-- Repaired general diderivation decomposition theorem on
`Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A` indexed by `(ℕ × ℕ) × I`, valid for
every unital associative `k`-algebra `A` over a field `k`. The algebra coordinate maps `δ'` are
pointwise finitely supported derivations of `A`, and the perm coordinate maps `dcap` are uniformly
finitely supported **left** derivations of `PermPolynomial k ⊗[k] k[X]`. -/
theorem dider_decomp_repaired {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ (δ' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k A)
      (dcap : (ℕ × ℕ) × I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X])),
      (∀ a : A, Function.HasFiniteSupport (fun ik ↦ (δ' ik : Module.End k A) a)) ∧
      (∃ s : Finset ((ℕ × ℕ) × I), ∀ ik ∉ s, dcap ik = 0) ∧
      ∀ (P f : k[X]) (a : A),
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[k] f) a) =
          (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ ik.1.1) ⊗ₜ[k]
              (Polynomial.X ^ ik.1.2 * f))
            ((δ' ik : Module.End k A) a)) +
          (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
            ((dcap ik : Module.End k _) (PermPolynomial.ofPoly P ⊗ₜ[k] f))
            (a * u ik.2)) := by
  classical
  obtain ⟨δ', hδ'_supp, hδ'_rec⟩ := dider_alg_lemma u δ
  obtain ⟨dcap, ⟨s, hs⟩, hdcap_rec⟩ := dider_perm_lemma u δ
  refine ⟨δ', dcap, hδ'_supp, ⟨s, hs⟩, fun P f a ↦ ?_⟩
  let p : PermPolynomial k ⊗[k] k[X] := PermPolynomial.ofPoly P ⊗ₜ[k] f
  have hAlgSupp : Function.HasFiniteSupport (fun ik : (ℕ × ℕ) × I ↦
      TensorDialgebra.tmul (R := k) (diderBipolyBasis k ik.1) ((δ' ik : Module.End k A) a)) :=
    (hδ'_supp a).subset fun ik hik ↦ by
      simp only [Function.mem_support, ne_eq] at hik ⊢
      exact fun h ↦ hik (by rw [h, TensorDialgebra.tmul_zero])
  have hPermSupp : Function.HasFiniteSupport (fun ik : (ℕ × ℕ) × I ↦
      TensorDialgebra.tmul (R := k)
        ((dcap ik : Module.End k (PermPolynomial k ⊗[k] k[X])) p) (u ik.2)) :=
    s.finite_toSet.subset fun ik hik ↦ by
      simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hik ⊢
      by_contra hns
      exact hik (by simp [hs ik hns])
  change (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
      (TensorDialgebra.tmul p a) = _
  rw [dider_general_eq δ p a, hδ'_rec a, hdcap_rec p,
    dashv_right_finsum_dider _ hAlgSupp, vdash_left_finsum_dider _ hPermSupp]
  congr 1
  · refine finsum_congr fun ik ↦ ?_
    rw [TensorDialgebra.tmul_dashv_tmul, mul_one, mul_bipolyBasis_eq]
  · refine finsum_congr fun ik ↦ ?_
    rw [TensorDialgebra.tmul_vdash_tmul, isLeftUnit_diderBipolyOne]

/-- Cleanly indexed general diderivation decomposition theorem on
`Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A`, separating the `ℕ × ℕ` index for
derivations of `A` (pointwise finite support) from the `I` index for left derivations of the
perm factor (uniform finite support). -/
theorem dider_decomp_clean {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ (δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra k A)
      (dcap : I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X])),
      (∀ a : A, Function.HasFiniteSupport (fun i ↦ (δ' i : Module.End k A) a)) ∧
      (∃ s : Finset I, ∀ l ∉ s, dcap l = 0) ∧
      ∀ (P f : k[X]) (a : A),
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[k] f) a) =
          (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[k]
              (Polynomial.X ^ i.2 * f))
            ((δ' i : Module.End k A) a)) +
          (∑ᶠ l : I, TensorDialgebra.tmul
            ((dcap l : Module.End k _) (PermPolynomial.ofPoly P ⊗ₜ[k] f))
            (a * u l)) := by
  classical
  obtain ⟨hmem, hsupp, hrec⟩ := dider_alg_coord δ
  obtain ⟨dcap, ⟨s, hs⟩, hdcap_rec⟩ := dider_perm_coord u δ
  let δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra k A := fun i ↦
    ⟨TensorDialgebra.algDiderivCoord (diderBipolyBasis k) (diderBipolyOne k) δ i, hmem i⟩
  refine ⟨δ', dcap, hsupp, ⟨s, hs⟩, fun P f a ↦ ?_⟩
  let p : PermPolynomial k ⊗[k] k[X] := PermPolynomial.ofPoly P ⊗ₜ[k] f
  have hAlgSupp : Function.HasFiniteSupport (fun i : ℕ × ℕ ↦
      TensorDialgebra.tmul (R := k) (diderBipolyBasis k i) ((δ' i : Module.End k A) a)) :=
    (hsupp a).subset fun i hi ↦ by
      simp only [Function.mem_support, ne_eq] at hi ⊢
      exact fun h ↦ hi (by rw [h, TensorDialgebra.tmul_zero])
  have hPermSupp : Function.HasFiniteSupport (fun l : I ↦
      TensorDialgebra.tmul (R := k)
        ((dcap l : Module.End k (PermPolynomial k ⊗[k] k[X])) p) (u l)) :=
    s.finite_toSet.subset fun l hl ↦ by
      simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hl ⊢
      by_contra hns
      exact hl (by simp [hs l hns])
  change (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
      (TensorDialgebra.tmul p a) = _
  rw [dider_general_eq δ p a, hrec a, hdcap_rec p,
    dashv_right_finsum_dider _ hAlgSupp, vdash_left_finsum_dider _ hPermSupp]
  congr 1
  · refine finsum_congr fun i ↦ ?_
    rw [TensorDialgebra.tmul_dashv_tmul, mul_one, mul_bipolyBasis_eq]
  · refine finsum_congr fun l ↦ ?_
    rw [TensorDialgebra.tmul_vdash_tmul, isLeftUnit_diderBipolyOne]

/-- Finite-dimensional diderivation decomposition theorem: when `[FiniteDimensional k A]`, both
the algebra derivations `δ'` and the perm left derivations `dcap` vanish uniformly outside finite
subsets `s₁ ⊆ ℕ × ℕ` and `s₂ ⊆ I`. -/
theorem dider_decomp_finiteDimensional {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ (δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra k A)
      (dcap : I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]))
      (s₁ : Finset (ℕ × ℕ)) (s₂ : Finset I),
      (∀ i ∉ s₁, δ' i = 0) ∧
      (∀ l ∉ s₂, dcap l = 0) ∧
      ∀ (P f : k[X]) (a : A),
        (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[k] f) a) =
          (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[k]
              (Polynomial.X ^ i.2 * f))
            ((δ' i : Module.End k A) a)) +
          (∑ᶠ l : I, TensorDialgebra.tmul
            ((dcap l : Module.End k _) (PermPolynomial.ofPoly P ⊗ₜ[k] f))
            (a * u l)) := by
  classical
  obtain ⟨δ', dcap, hsupp, ⟨s₂, hs₂⟩, hrec⟩ := dider_decomp_clean u δ
  obtain ⟨s₁, hs₁⟩ :=
    TensorDialgebra.exists_finset_eq_zero_of_module_finite (fun i ↦ (δ' i : Module.End k A)) hsupp
  refine ⟨δ', dcap, s₁, s₂, fun i hi ↦ ?_, hs₂, hrec⟩
  exact Subtype.ext (hs₁ i hi)

/-- Operator-level finite-dimensional diderivation decomposition: when `[FiniteDimensional k A]`,
`δ` equals a finite sum of `Dialgebra.TensorDialgebra.mapMulRightDideriv` and
`Dialgebra.TensorDialgebra.mapLeftDerivMulRight` endomorphisms in
`Module.End k (Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)`. -/
theorem dider_decomp_finiteDimensional_end {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (u : Module.Basis I k A)
    (δ : Dialgebra.diderivationSubmodule k
      (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) :
    ∃ (δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra k A)
      (dcap : I → leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X]))
      (s₁ : Finset (ℕ × ℕ)) (s₂ : Finset I),
      (∀ i ∉ s₁, δ' i = 0) ∧
      (∀ l ∉ s₂, dcap l = 0) ∧
      (δ : Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A)) =
        (∑ i ∈ s₁, (TensorDialgebra.mapMulRightDideriv (diderBipolyBasis k i) (δ' i) :
          Module.End k (TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A))) +
        (∑ l ∈ s₂, TensorDialgebra.mapLeftDerivMulRight (dcap l) (u l)) := by
  classical
  obtain ⟨δ', dcap, s₁, s₂, hs₁, hs₂, hrec⟩ := dider_decomp_finiteDimensional u δ
  refine ⟨δ', dcap, s₁, s₂, hs₁, hs₂, TensorDialgebra.ext fun p a ↦ ?_⟩
  induction p using TensorProduct.inductionOn with
  | tmul P f =>
    let P₀ : k[X] := PermPolynomial.ofPoly.symm P
    have hP : PermPolynomial.ofPoly P₀ = P := PermPolynomial.ofPoly.apply_symm_apply P
    have hsupp₁ : Function.support (fun i : ℕ × ℕ ↦ TensorDialgebra.tmul (R := k)
        (PermPolynomial.ofPoly (P₀.eval 0 • (Polynomial.X : k[X]) ^ i.1) ⊗ₜ[k]
          ((Polynomial.X : k[X]) ^ i.2 * f))
        ((δ' i : Module.End k A) a)) ⊆ (s₁ : Set (ℕ × ℕ)) := by
      intro i hi
      by_contra hns
      simp only [Function.mem_support, ne_eq, hs₁ i hns, ZeroMemClass.coe_zero,
        LinearMap.zero_apply, TensorDialgebra.tmul_zero, not_true_eq_false] at hi
    have hsupp₂ : Function.support (fun l : I ↦ TensorDialgebra.tmul (R := k)
        ((dcap l : Module.End k (PermPolynomial k ⊗[k] k[X]))
          (PermPolynomial.ofPoly P₀ ⊗ₜ[k] f))
        (a * u l)) ⊆ (s₂ : Set I) := by
      intro l hl
      by_contra hns
      simp only [Function.mem_support, ne_eq, hs₂ l hns, ZeroMemClass.coe_zero,
        LinearMap.zero_apply, TensorDialgebra.zero_tmul, not_true_eq_false] at hl
    rw [← hP, hrec P₀ f a, finsum_eq_sum_of_support_subset _ hsupp₁,
      finsum_eq_sum_of_support_subset _ hsupp₂, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorDialgebra.mapMulRightDideriv_tmul, mul_bipolyBasis_eq]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [TensorDialgebra.add_tmul, map_add, LinearMap.add_apply] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂]

end Theorem33

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every left derivation of `PermPolynomial k ⊗[k] k[X]` annihilates `1 ⊗ 1`. -/
private lemma leftDeriv_apply_one_eq_zero {k : Type*} [CommRing k]
    {D : Module.End k (PermPolynomial k ⊗[k] k[X])}
    (hD : D ∈ leftDerivationSubmodule k (PermPolynomial k ⊗[k] k[X])) :
    D (diderBipolyOne k) = 0 := by
  have hmul : diderBipolyOne k * diderBipolyOne k = diderBipolyOne k :=
    isLeftUnit_diderBipolyOne (diderBipolyOne k)
  have h := (mem_leftDerivationSubmodule).mp hD (diderBipolyOne k) (diderBipolyOne k)
  rw [hmul, isLeftUnit_diderBipolyOne] at h
  exact (add_eq_left.mp h.symm)

private lemma ratEvalLeftDeriv_mul_comm (p q : PermPolynomial ℚ ⊗[ℚ] ℚ[X]) :
    PermPolynomial.ratTensorEvalLeftDeriv (p * q) =
      PermPolynomial.ratTensorEvalLeftDeriv (q * p) := by
  induction p using TensorProduct.inductionOn with
  | tmul P f =>
    induction q using TensorProduct.inductionOn with
    | tmul Q g =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        PermPolynomial.ratTensorEvalLeftDeriv_tmul,
        PermPolynomial.toPoly_mul, Polynomial.eval_smul, smul_eq_mul,
        mul_comm ((PermPolynomial.ofPoly.symm P).eval 0), mul_comm f g]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [mul_add, add_mul, map_add, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [add_mul, mul_add, map_add, hp₁, hp₂]

private lemma ratEvalLeftDeriv_id_mem_diderivation {A : Type*} [Ring A] [Algebra ℚ A] :
    TensorDialgebra.mapLeftDerivMulRight
        ⟨PermPolynomial.ratTensorEvalLeftDeriv,
          PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
        (1 : A) ∈
      Dialgebra.diderivationSubmodule ℚ
        (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) A) := by
  rw [Dialgebra.mem_diderivationSubmodule]
  let δ₂ := TensorDialgebra.mapLeftDerivMulRight (A := A)
    ⟨PermPolynomial.ratTensorEvalLeftDeriv,
      PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩ (1 : A)
  have hlin : ∀ x y : TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) A,
      δ₂ (DialgebraRing.vdash x y) = δ₂ (DialgebraRing.dashv x y) ∧
      δ₂ (DialgebraRing.vdash x y) =
        DialgebraRing.dashv (δ₂ x) y + DialgebraRing.vdash x (δ₂ y) := by
    intro x y
    induction x using TensorDialgebra.induction_on with
    | tmul p₁ a₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ a₂ =>
        have hLD := (mem_leftDerivationSubmodule).mp
          PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule p₁ p₂
        refine ⟨?_, ?_⟩
        · simp only [δ₂, TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
            TensorDialgebra.mapLeftDerivMulRight_tmul, mul_one, ratEvalLeftDeriv_mul_comm p₁ p₂]
        · simp only [δ₂, TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
            TensorDialgebra.mapLeftDerivMulRight_tmul, mul_one, hLD, add_comm]
          rw [TensorDialgebra.add_tmul]
      | add y₁ y₂ hy₁ hy₂ =>
        refine ⟨?_, ?_⟩
        · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.1, hy₂.1]
        · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
          abel
    | add x₁ x₂ hx₁ hx₂ =>
      refine ⟨?_, ?_⟩
      · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.1, hx₂.1]
      · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
        abel
  exact hlin

/-- Explicit separation witness showing that the perm-side coordinate maps of a dialgebra
diderivation need not lie in `rightDerivationSubmodule`:
`PermPolynomial.ratTensorEvalLeftDeriv ⊗ id` is a diderivation on
`Dialgebra.TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) ℚ` whose unique perm coordinate
`PermPolynomial.ratTensorEvalLeftDeriv` lies outside `rightDerivationSubmodule`. -/
theorem dider_dcap_not_rightDerivation :
    ∃ δ : Dialgebra.diderivationSubmodule ℚ
        (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) ℚ),
      TensorDialgebra.permLeftDerivCoord (Module.Basis.singleton Unit ℚ) δ () =
        PermPolynomial.ratTensorEvalLeftDeriv ∧
      TensorDialgebra.permLeftDerivCoord (Module.Basis.singleton Unit ℚ) δ () ∉
        rightDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) := by
  let δ : Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) ℚ) :=
    ⟨_, ratEvalLeftDeriv_id_mem_diderivation⟩
  refine ⟨δ, ?_, ?_⟩
  · refine TensorProduct.ext' fun P f ↦ ?_
    simp [δ]
  · have heq : TensorDialgebra.permLeftDerivCoord (Module.Basis.singleton Unit ℚ) δ () =
        PermPolynomial.ratTensorEvalLeftDeriv := TensorProduct.ext' fun P f ↦ by simp [δ]
    rw [heq]
    exact PermPolynomial.ratTensorEvalLeftDeriv_not_mem_rightDerivationSubmodule

private def pderivLie (n : ℕ) :
    TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ) :=
  TauCeti.derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv n)

private lemma pderivLie_apply (n : ℕ) (g : MvPolynomial ℕ ℚ) :
    (pderivLie n : Module.End ℚ (MvPolynomial ℕ ℚ)) g = MvPolynomial.pderiv n g :=
  TauCeti.derivationEquivDerivationLieAlgebra_apply (MvPolynomial.pderiv n) g

private def pderivDideriv (n : ℕ) :
    Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)) :=
  TensorDialgebra.mapMulRightDideriv (diderBipolyBasis ℚ (n, 0)) (pderivLie n)

private lemma pderiv_term_support (p : PermPolynomial ℚ ⊗[ℚ] ℚ[X])
    (g : MvPolynomial ℕ ℚ) :
    Function.support (fun n : ℕ ↦
        (pderivDideriv n : Module.End ℚ
          (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p g)) ⊆ (g.vars : Set ℕ) := by
  intro n hn
  by_contra hns
  simp only [Function.mem_support, ne_eq, pderivDideriv, TensorDialgebra.mapMulRightDideriv_tmul,
    pderivLie_apply, MvPolynomial.pderiv_eq_zero_of_notMem_vars hns,
    TensorDialgebra.tmul_zero, not_true_eq_false] at hn

private lemma pderiv_term_hasFiniteSupport (p : PermPolynomial ℚ ⊗[ℚ] ℚ[X])
    (g : MvPolynomial ℕ ℚ) :
    Function.HasFiniteSupport (fun n : ℕ ↦
        (pderivDideriv n : Module.End ℚ
          (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p g)) :=
  g.vars.finite_toSet.subset (pderiv_term_support p g)

private def infDimDiderivMap :
    Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
      (MvPolynomial ℕ ℚ)) :=
  TensorDialgebra.lift
    (LinearMap.mk₂ ℚ
      (fun p g ↦ ∑ᶠ n : ℕ,
        (pderivDideriv n : Module.End ℚ
          (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p g))
      (fun p₁ p₂ g ↦ by
        rw [← finsum_add_distrib (pderiv_term_hasFiniteSupport p₁ g)
          (pderiv_term_hasFiniteSupport p₂ g)]
        refine finsum_congr fun n ↦ ?_
        simp only [TensorDialgebra.add_tmul, map_add])
      (fun r p g ↦ by
        simp only [TensorDialgebra.smul_tmul, map_smul]
        rw [smul_finsum' r]
        exact pderiv_term_hasFiniteSupport p g)
      (fun p g₁ g₂ ↦ by
        rw [← finsum_add_distrib (pderiv_term_hasFiniteSupport p g₁)
          (pderiv_term_hasFiniteSupport p g₂)]
        refine finsum_congr fun n ↦ ?_
        simp only [TensorDialgebra.tmul_add, map_add])
      (fun r p g ↦ by
        simp only [TensorDialgebra.tmul_smul, map_smul]
        rw [smul_finsum' r]
        exact pderiv_term_hasFiniteSupport p g))

private lemma infDimDiderivMap_mem :
    infDimDiderivMap ∈ Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)) := by
  rw [Dialgebra.mem_diderivationSubmodule]
  have hlin : ∀ x y : TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
      (MvPolynomial ℕ ℚ),
      infDimDiderivMap (DialgebraRing.vdash x y) = infDimDiderivMap (DialgebraRing.dashv x y) ∧
      infDimDiderivMap (DialgebraRing.vdash x y) =
        DialgebraRing.dashv (infDimDiderivMap x) y +
          DialgebraRing.vdash x (infDimDiderivMap y) := by
    intro x y
    induction x using TensorDialgebra.induction_on with
    | tmul p₁ g₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ g₂ =>
        let s : Finset ℕ := g₁.vars ∪ g₂.vars ∪ (g₁ * g₂).vars
        have hsv : Function.support (fun n : ℕ ↦
            (pderivDideriv n : Module.End ℚ (TensorDialgebra ℚ
              (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul (p₁ * p₂) (g₁ * g₂))) ⊆ (s : Set ℕ) :=
          (pderiv_term_support (p₁ * p₂) (g₁ * g₂)).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := g₁.vars ∪ g₂.vars)))
        have hsd : Function.support (fun n : ℕ ↦
            (pderivDideriv n : Module.End ℚ (TensorDialgebra ℚ
              (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul (p₂ * p₁) (g₁ * g₂))) ⊆ (s : Set ℕ) :=
          (pderiv_term_support (p₂ * p₁) (g₁ * g₂)).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := g₁.vars ∪ g₂.vars)))
        have hs₁ : Function.support (fun n : ℕ ↦
            (pderivDideriv n : Module.End ℚ (TensorDialgebra ℚ
              (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul p₁ g₁)) ⊆ (s : Set ℕ) :=
          (pderiv_term_support p₁ g₁).trans
            (Finset.coe_subset.mpr (Finset.subset_union_left.trans
              (Finset.subset_union_left (s₂ := (g₁ * g₂).vars))))
        have hs₂ : Function.support (fun n : ℕ ↦
            (pderivDideriv n : Module.End ℚ (TensorDialgebra ℚ
              (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul p₂ g₂)) ⊆ (s : Set ℕ) :=
          (pderiv_term_support p₂ g₂).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right.trans
              (Finset.subset_union_left (s₂ := (g₁ * g₂).vars))))
        have heq₁ : infDimDiderivMap (DialgebraRing.vdash (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
            (TensorDialgebra.tmul p₂ g₂)) =
            ∑ n ∈ s, (pderivDideriv n : Module.End ℚ _)
              (DialgebraRing.vdash (TensorDialgebra.tmul p₁ g₁) (TensorDialgebra.tmul p₂ g₂)) := by
          simp only [TensorDialgebra.tmul_vdash_tmul, infDimDiderivMap, TensorDialgebra.lift_tmul,
            LinearMap.mk₂_apply]
          exact finsum_eq_sum_of_support_subset _ hsv
        have heq₂ : infDimDiderivMap (DialgebraRing.dashv (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
            (TensorDialgebra.tmul p₂ g₂)) =
            ∑ n ∈ s, (pderivDideriv n : Module.End ℚ _)
              (DialgebraRing.dashv (TensorDialgebra.tmul p₁ g₁) (TensorDialgebra.tmul p₂ g₂)) := by
          simp only [TensorDialgebra.tmul_dashv_tmul, infDimDiderivMap, TensorDialgebra.lift_tmul,
            LinearMap.mk₂_apply]
          exact finsum_eq_sum_of_support_subset _ hsd
        refine ⟨?_, ?_⟩
        · rw [heq₁, heq₂]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact Dialgebra.diderivationSubmodule.apply_vdash_eq_apply_dashv (pderivDideriv n) _ _
        · rw [heq₁]
          have hdx : infDimDiderivMap (TensorDialgebra.tmul (R := ℚ) p₁ g₁) =
              ∑ n ∈ s, (pderivDideriv n : Module.End ℚ _) (TensorDialgebra.tmul p₁ g₁) := by
            simp only [infDimDiderivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
            exact finsum_eq_sum_of_support_subset _ hs₁
          have hdy : infDimDiderivMap (TensorDialgebra.tmul (R := ℚ) p₂ g₂) =
              ∑ n ∈ s, (pderivDideriv n : Module.End ℚ _) (TensorDialgebra.tmul p₂ g₂) := by
            simp only [infDimDiderivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
            exact finsum_eq_sum_of_support_subset _ hs₂
          rw [hdx, hdy]
          simp only [← DialgebraModule.dashvRight_apply ℚ, ← DialgebraModule.vdashLeft_apply ℚ,
            map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact Dialgebra.diderivationSubmodule.apply_vdash (pderivDideriv n) _ _
      | add y₁ y₂ hy₁ hy₂ =>
        refine ⟨?_, ?_⟩
        · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.1, hy₂.1]
        · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
          abel
    | add x₁ x₂ hx₁ hx₂ =>
      refine ⟨?_, ?_⟩
      · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.1, hx₂.1]
      · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
        abel
  exact hlin

/-- Explicit infinite-dimensional counterexample showing that the algebra-side derivations `δ'`
in the diderivation decomposition need not vanish uniformly outside a finite subset when
`dim A = ∞`: on `A = MvPolynomial ℕ ℚ`, the diderivation `∑ n, R_{X^n ⊗ 1} ⊗ ∂/∂X_n` forces
`δ' (n, 0) ≠ 0` for every `n : ℕ` in any pointwise-finite decomposition. -/
theorem dider_infDim_not_uniformFinite :
    ∃ δ : Dialgebra.diderivationSubmodule ℚ
        (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)),
      ∀ {I : Type*} (u : Module.Basis I ℚ (MvPolynomial ℕ ℚ))
        (δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))
        (dcap : I → leftDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])),
        (∀ g : MvPolynomial ℕ ℚ,
          Function.HasFiniteSupport (fun i ↦ (δ' i : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) →
        (∀ (P f : ℚ[X]) (g : MvPolynomial ℕ ℚ),
          (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
              (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) g) =
            (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul
              (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
                (Polynomial.X ^ i.2 * f))
              ((δ' i : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) +
            (∑ᶠ l : I, TensorDialgebra.tmul
              ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
                (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
              (g * u l))) →
        (∀ n : ℕ, δ' (n, 0) ≠ 0) ∧ ¬ ∃ s : Finset (ℕ × ℕ), ∀ i ∉ s, δ' i = 0 := by
  let δ : Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (MvPolynomial ℕ ℚ)) :=
    ⟨infDimDiderivMap, infDimDiderivMap_mem⟩
  refine ⟨δ, fun u δ' dcap hsupp hrec ↦ ?_⟩
  have hval : ∀ n : ℕ, (δ' (n, 0) : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n) = 1 := by
    intro n
    have heval := hrec 1 1 (MvPolynomial.X n)
    have hL : (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
          (MvPolynomial ℕ ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]))
          (MvPolynomial.X n)) =
        TensorDialgebra.tmul (diderBipolyBasis ℚ (n, 0)) (1 : MvPolynomial ℕ ℚ) := by
      change infDimDiderivMap (TensorDialgebra.tmul (diderBipolyOne ℚ) (MvPolynomial.X n)) = _
      simp only [infDimDiderivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
      refine (finsum_eq_single _ n fun m hm ↦ ?_).trans ?_
      · simp [pderivDideriv, TensorDialgebra.mapMulRightDideriv_tmul, pderivLie_apply,
          MvPolynomial.pderiv_X_of_ne hm.symm]
      · simp [pderivDideriv, TensorDialgebra.mapMulRightDideriv_tmul, pderivLie_apply,
          diderBipolyOne_def, diderBipolyBasis_apply]
    have h2 : ∀ l, (dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
        (diderBipolyOne ℚ) = 0 :=
      fun l ↦ leftDeriv_apply_one_eq_zero (dcap l).2
    simp only [diderBipolyOne_def] at h2
    have hR :
        (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly ((1 : ℚ[X]).eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
            (Polynomial.X ^ i.2 * 1))
          ((δ' i : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n))) +
        (∑ᶠ l, TensorDialgebra.tmul (R := ℚ)
          ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
            (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])))
          (MvPolynomial.X n * u l)) =
        ∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul (R := ℚ) (diderBipolyBasis ℚ i)
          ((δ' i : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n)) := by
      simp only [h2, TensorDialgebra.zero_tmul, finsum_zero, add_zero]
      refine finsum_congr fun ⟨i₁, i₂⟩ ↦ ?_
      simp only [Polynomial.eval_one, one_smul, mul_one, diderBipolyBasis_apply]
    rw [hL, hR] at heval
    have hc := congrArg (TensorDialgebra.coordLeft (diderBipolyBasis ℚ) (n, 0)) heval
    rw [TensorDialgebra.coordLeft_tmul, (diderBipolyBasis ℚ).repr_self (n, 0),
      Finsupp.single_eq_same, one_smul,
      TensorDialgebra.coordLeft_finsum_tmul (diderBipolyBasis ℚ)
        (hsupp (MvPolynomial.X n)) (n, 0)] at hc
    exact hc.symm
  have hne : ∀ n : ℕ, δ' (n, 0) ≠ 0 := fun n h ↦ by
    have h0 := hval n
    rw [h, ZeroMemClass.coe_zero, LinearMap.zero_apply] at h0
    exact zero_ne_one h0
  refine ⟨hne, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (s.image Prod.fst)
  have hns : (m, 0) ∉ s := fun h ↦ hm (Finset.mem_image_of_mem _ h)
  exact hne m (hs (m, 0) hns)

/-- Joint intended-domain witness over `k = ℚ` and the noncommutative unital associative
algebra `A = Matrix (Fin 2) (Fin 2) ℚ`: constructs the diderivation
`δ ((P ⊗ f) ⊗ a) = P(0)(1 ⊗ f) ⊗ [E₀₁, a] + P(0)(1 ⊗ f') ⊗ a`, proves membership in
`Dialgebra.diderivationSubmodule`, proves both components are nonzero, and verifies that every
decomposition given by `dider_decomp_finiteDimensional` has both a nonzero `A`-derivation
component `δ'` and a nonzero `P`-left-derivation component `dcap` (outside
`rightDerivationSubmodule`). -/
theorem witness_diderivation_matrix_two :
    ∃ (δ : Dialgebra.diderivationSubmodule ℚ
        (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (Matrix (Fin 2) (Fin 2) ℚ)))
      (u : Module.Basis (Fin 2 × Fin 2) ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      (∀ P f : ℚ[X], ∀ a : Matrix (Fin 2) (Fin 2) ℚ,
        (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
            (Matrix (Fin 2) (Fin 2) ℚ)))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
          TensorDialgebra.tmul
              (PermPolynomial.ofPoly (P.eval 0 • (1 : ℚ[X])) ⊗ₜ[ℚ] f)
              ((Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0) * a -
                a * (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0)) +
            TensorDialgebra.tmul
              (PermPolynomial.ofPoly (P.eval 0 • (1 : ℚ[X])) ⊗ₜ[ℚ] (Polynomial.derivative f))
              a) ∧
      (∃ (δ' : ℕ × ℕ → TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (dcap : (Fin 2 × Fin 2) →
          leftDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
        (s₁ : Finset (ℕ × ℕ)) (s₂ : Finset (Fin 2 × Fin 2)),
        (∀ i ∉ s₁, δ' i = 0) ∧
        (∀ l ∉ s₂, dcap l = 0) ∧
        (∃ i, δ' i ≠ 0) ∧
        (∃ l, dcap l ≠ 0 ∧
          (dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) ∉
            rightDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) ∧
        ∀ (P f : ℚ[X]) (a : Matrix (Fin 2) (Fin 2) ℚ),
          (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
              (Matrix (Fin 2) (Fin 2) ℚ)))
              (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
            (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul
              (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
                (Polynomial.X ^ i.2 * f))
              ((δ' i : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) a)) +
            (∑ᶠ l : Fin 2 × Fin 2, TensorDialgebra.tmul
              ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
                (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
              (a * u l))) := by
  let E01 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0
  let E11 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℚ) else 0
  let δ₁ : Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (Matrix (Fin 2) (Fin 2) ℚ)) :=
    TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ)
      (TauCeti.innerDerivation ℚ E01)
  let δ₂ : Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (Matrix (Fin 2) (Fin 2) ℚ)) :=
    ⟨TensorDialgebra.mapLeftDerivMulRight
        ⟨PermPolynomial.ratTensorEvalLeftDeriv,
          PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
        (1 : Matrix (Fin 2) (Fin 2) ℚ),
      ratEvalLeftDeriv_id_mem_diderivation⟩
  let δ : Dialgebra.diderivationSubmodule ℚ
      (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) (Matrix (Fin 2) (Fin 2) ℚ)) :=
    δ₁ + δ₂
  let e : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] (Fin 2 × Fin 2 → ℚ) :=
    (Matrix.ofLinearEquiv ℚ).symm.trans
      { toFun := fun f p ↦ f p.1 p.2
        invFun := fun g i j ↦ g (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let u : Module.Basis (Fin 2 × Fin 2) ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    Module.Basis.ofEquivFun e
  have hformula : ∀ (P f : ℚ[X]) (a : Matrix (Fin 2) (Fin 2) ℚ),
      (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
          (Matrix (Fin 2) (Fin 2) ℚ)))
          (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
        TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • (1 : ℚ[X])) ⊗ₜ[ℚ] f)
            (E01 * a - a * E01) +
          TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • (1 : ℚ[X])) ⊗ₜ[ℚ] (Polynomial.derivative f))
            a := by
    intro P f a
    change (δ₁ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
          (Matrix (Fin 2) (Fin 2) ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) +
      (δ₂ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
          (Matrix (Fin 2) (Fin 2) ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) = _
    simp only [δ₁, δ₂, TensorDialgebra.mapMulRightDideriv_tmul,
      TensorDialgebra.mapLeftDerivMulRight_tmul, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, diderBipolyOne_def, Algebra.TensorProduct.tmul_mul_tmul,
      PermPolynomial.ofPoly_mul_ofPoly, mul_one, PermPolynomial.ratTensorEvalLeftDeriv_tmul,
      LinearEquiv.symm_apply_apply]
    rw [TensorProduct.smul_tmul', ← map_smul PermPolynomial.ofPoly]
  obtain ⟨δ', dcap, s₁, s₂, hs₁, hs₂, hrec⟩ := dider_decomp_finiteDimensional u δ
  have had : E01 * E11 - E11 * E01 = E01 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E01, E11, Matrix.mul_apply]
  have hE01_ne : E01 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [E01] at h01
  have hδ'_ne : ∃ i, δ' i ≠ 0 := by
    by_contra hall
    push Not at hall
    have heval := hrec 1 1 E11
    have hL : (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
          (Matrix (Fin 2) (Fin 2) ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) E11) =
        TensorDialgebra.tmul (diderBipolyOne ℚ) E01 := by
      rw [hformula 1 1 E11, had]
      simp [diderBipolyOne_def]
    have hR :
        (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly ((1 : ℚ[X]).eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
            (Polynomial.X ^ i.2 * 1))
          ((δ' i : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E11)) +
        (∑ᶠ l : Fin 2 × Fin 2, TensorDialgebra.tmul (R := ℚ)
          ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
            (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])))
          (E11 * u l)) = 0 := by
      have h1 : ∀ i : ℕ × ℕ, (δ' i : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E11 = 0 :=
        fun i ↦ by simp [hall i]
      have h2 : ∀ l : Fin 2 × Fin 2,
          (dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) (diderBipolyOne ℚ) = 0 :=
        fun l ↦ leftDeriv_apply_one_eq_zero (dcap l).2
      simp only [diderBipolyOne_def] at h2
      simp only [h1, h2, TensorDialgebra.tmul_zero, TensorDialgebra.zero_tmul, finsum_zero,
        add_zero]
    rw [hL, hR] at heval
    have hcoord := congrArg
      (TensorDialgebra.coordLeft (diderBipolyBasis ℚ) ((0, 0) : ℕ × ℕ)) heval
    apply hE01_ne
    simpa [diderBipolyOne_def] using hcoord
  have hdcap_ne : ∃ l, dcap l ≠ 0 ∧
      (dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) ∉
        rightDerivationSubmodule ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]) := by
    have hdcap_00 :
        (dcap (0, 0) : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) =
          PermPolynomial.ratTensorEvalLeftDeriv := by
      refine TensorProduct.ext' fun p f ↦ ?_
      let P : ℚ[X] := PermPolynomial.ofPoly.symm p
      have hp : PermPolynomial.ofPoly P = p := PermPolynomial.ofPoly.apply_symm_apply p
      have heval := hrec P f (1 : Matrix (Fin 2) (Fin 2) ℚ)
      have had1 : E01 * 1 - 1 * E01 = 0 := by
        rw [mul_one, one_mul, sub_self]
      have hL : (δ : Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])
            (Matrix (Fin 2) (Fin 2) ℚ)))
          (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f)
            (1 : Matrix (Fin 2) (Fin 2) ℚ)) =
          TensorDialgebra.tmul (PermPolynomial.ratTensorEvalLeftDeriv (p ⊗ₜ[ℚ] f))
            (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        rw [hformula P f 1, had1, TensorDialgebra.tmul_zero, zero_add]
        simp [P, ← TensorProduct.smul_tmul']
      have hR :
          (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul (R := ℚ)
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
              (Polynomial.X ^ i.2 * f))
            ((δ' i : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (1 : Matrix (Fin 2) (Fin 2) ℚ))) +
          (∑ᶠ l : Fin 2 × Fin 2, TensorDialgebra.tmul (R := ℚ)
            ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X]))
              (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
            ((1 : Matrix (Fin 2) (Fin 2) ℚ) * u l)) =
          ∑ᶠ l : Fin 2 × Fin 2, TensorDialgebra.tmul (R := ℚ)
            ((dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) (p ⊗ₜ[ℚ] f)) (u l) := by
        simp only [TauCeti.derivationLieAlgebra.apply_one_eq_zero, TensorDialgebra.tmul_zero,
          finsum_zero, zero_add, one_mul, hp]
      rw [hL, hR] at heval
      have hc := congrArg (TensorDialgebra.coordRight u (0, 0)) heval
      have hsupp : Function.HasFiniteSupport
          (fun l : Fin 2 × Fin 2 ↦
            (dcap l : Module.End ℚ (PermPolynomial ℚ ⊗[ℚ] ℚ[X])) (p ⊗ₜ[ℚ] f)) :=
        Set.finite_univ.subset (Set.subset_univ _)
      rw [TensorDialgebra.coordRight_tmul, TensorDialgebra.coordRight_finsum_tmul u hsupp (0, 0)]
        at hc
      have hu1 : u.repr (1 : Matrix (Fin 2) (Fin 2) ℚ) (0, 0) = 1 := by
        simp [u, e]
      rw [hu1, one_smul] at hc
      exact hc.symm
    refine ⟨(0, 0), ?_, ?_⟩
    · intro h
      apply PermPolynomial.ratTensorEvalLeftDeriv_ne_zero
      rw [← hdcap_00, h, ZeroMemClass.coe_zero]
    · rw [hdcap_00]
      exact PermPolynomial.ratTensorEvalLeftDeriv_not_mem_rightDerivationSubmodule
  exact ⟨δ, u, hformula, δ', dcap, s₁, s₂, hs₁, hs₂, hδ'_ne, hdcap_ne, hrec⟩

end Witnesses

end

end Papers.arxiv_2510_23613
