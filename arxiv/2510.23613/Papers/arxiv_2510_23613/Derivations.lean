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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Derivations of Tensor Product Dialgebras (`arXiv:2510.23613`, Section 2)

Lean 4 formalization of Section 2 (`\label{sec:der_tensor}`, lines 279–419) of
Rodríguez-Nieto, Salazar-Díaz, Sarrazola-Alzate, and Velásquez,
*On Derivations of Tensor Products of Perm Algebras and Associative Algebras*
(`On_Derivations_of_Tensor_Products.tex`), classifying derivations of
the Kolesnikov--Pozhidaev tensor product dialgebra
`Dialgebra.TensorDialgebra k (PermPolynomial k ⊗[k] k[X]) A` for a unital associative algebra `A`
over a field `k`.

## Main declarations

- `PolyPerm`, `BipolyPerm`, `PolyDialg`, `BipolyDialg`: the univariate polynomial left perm
  algebra `P₀(k)`, the bipolynomial left perm algebra `P₀(k) ⊗[k] k[X]`, and the associated tensor
  product dialgebras `Dialgebra.TensorDialgebra k (PolyPerm k) A` and
  `Dialgebra.TensorDialgebra k (BipolyPerm k) A`.
- `bipolyBasis`, `bipolyBasis_apply`, `bipolyBasis_repr_tmul`, `bipolyOne`, `bipolyOne_mul`,
  `bipolyBasis_zero_zero`: canonical monomial basis `{(X^{i₁} ⊗ₜ[k] X^{i₂})}` and canonical left
  unit `1 ⊗ₜ[k] 1` of `BipolyPerm k`.
- `remark_leftUnit_polyPerm`, `remark_leftUnit_polyPerm_one`, `remark_leftUnit_bipolyPerm`:
  polynomials with constant term `1` yield left units in `PolyPerm k` and `BipolyPerm k`.
- `embedPolyToBipolyDialg`, `embedPolyToBipolyDialg_def`, `embedPolyToBipolyDialg_tmul`,
  `embedPolyToBipolyDialg_injective`, `embedPolyToBipolyDialg_vdash`,
  `embedPolyToBipolyDialg_dashv`: injective dialgebra embedding
  `PolyDialg k A →ₗ[k] BipolyDialg k A`.
- `der_general_eq`: fundamental Leibniz expansion of a derivation `d` on `p ⊗ a`.
- `der_perm_coord`, `der_perm_lemma`: coordinate extraction of perm-algebra derivations from
  `d (p ⊗ 1)` with pointwise finite support.
- `posFirstIndexSet`, `bipoly_repr_mul_one`, `bipoly_posFirst_mul_one`, `der_alg_uniform`,
  `der_alg_lemma`: decomposition of `d ((1 ⊗ₜ 1) ⊗ a)` into positive-first-degree terms and
  associative derivations of `A`.
- `der_decomp_repaired`, `der_decomp_clean`, `der_decomp_finiteDimensional`: pointwise-finite
  decomposition of derivations for arbitrary unital associative algebras `A`, clean non-duplicated
  indexing, and uniform finite-support operator decomposition when `FiniteDimensional k A`.
- `mapLeftIdDeriv`, `witnessMatDeriv`, `witness_derivation_matrix_two`: explicit nontrivial
  derivation over `k = ℚ` and `A = Matrix (Fin 2) (Fin 2) ℚ` witnessing non-vacuity of both
  components in `der_decomp_finiteDimensional`.

## Source correspondence

- `On_Derivations_of_Tensor_Products.tex`, Section 2
  (`\label{sec:der_tensor}`, lines 279–419):
  - Setup (lines 281–310): `PolyPerm`, `BipolyPerm`, `PolyDialg`, `BipolyDialg`, `bipolyBasis`,
    `bipolyOne`, `embedPolyToBipolyDialg`, `embedPolyToBipolyDialg_injective`,
    `embedPolyToBipolyDialg_vdash`, `embedPolyToBipolyDialg_dashv`.
  - Remark 2.1 (lines 290–292): `remark_leftUnit_polyPerm`, `remark_leftUnit_polyPerm_one`,
    `remark_leftUnit_bipolyPerm`, `bipolyOne_mul`.
  - Equation `\eqref{Der_general}` (lines 311–315): `der_general_eq`.
  - Lemma 2.2 (`\label{Der_Perm}`, lines 319–347): `der_perm_coord`, `der_perm_lemma`.
  - Lemma 2.3 (`\label{Der_Alg}`, lines 351–386): `posFirstIndexSet`, `bipoly_repr_mul_one`,
    `bipoly_posFirst_mul_one`, `der_alg_uniform`, `der_alg_lemma`.
  - Theorem 2.4 (lines 399–419): `der_decomp_repaired`, `der_decomp_clean`,
    `der_decomp_finiteDimensional`, and concrete witness `witness_derivation_matrix_two`.

## Formalization Notes

- In Lemma 2.2's proof, the rank-one basis projections `P ↦ λ_{(i, k)}(P) x^i` are not in
  general derivations of `BipolyPerm k`; the lemma statement holds by placing the full
  `u_k`-coordinate derivation at `((0, 0), k)` and `0` elsewhere (`der_perm_lemma`).
- Lemma 2.3 contains minor notation/indexing slips (`J × ℕ` for `J × I`, `λ_{0, i₂}` for
  `1 ⊗ x^{i₂}`, `1 ⊗ x^{\underline{j}}` for `1 ⊗ x^j`) and states a pointwise `∀ a, ∃ ...`
  quantifier order (`der_alg_lemma`) while Theorem 2.4 requires maps independent of `a`
  (`der_alg_uniform`); individual `u_k`-projected components need not be derivations of `A`,
  whereas the full `(0, j)`-coordinate map is a derivation and can be placed at a chosen `k₀ : I`.
- Theorem 2.4 asserts uniform operator-level finite support (`D_{(0, j, k)} = d_{(i, k)} = 0` for
  all but finitely many indices) over arbitrary unital associative algebras `A`, which fails in
  infinite dimension in general; pointwise finite support holds for all `A` (`der_decomp_repaired`,
  `der_decomp_clean`), and uniform operator-level finite support holds under
  `FiniteDimensional k A` (`der_decomp_finiteDimensional`).
-/

@[expose] public section

namespace Papers.arxiv_2510_23613

open PermAlgebra
open Dialgebra (TensorDialgebra)
open scoped Polynomial TensorProduct

noncomputable section

/-! ### 1. Setup, Left Units, Embedding, and General Leibniz Expansion -/

section Setup

/-- The univariate polynomial left perm algebra `P₀(k)` on `k[X]` with `P * Q = P(0) • Q`. -/
abbrev PolyPerm (k : Type*) [CommRing k] :=
  PermPolynomial k

/-- The bipolynomial left perm algebra `P₀(k) ⊗[k] k[X]` with componentwise multiplication. -/
abbrev BipolyPerm (k : Type*) [CommRing k] :=
  PermPolynomial k ⊗[k] k[X]

/-- The KP tensor product dialgebra `Dialgebra.TensorDialgebra k (PolyPerm k) A`. -/
abbrev PolyDialg (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] :=
  TensorDialgebra k (PolyPerm k) A

/-- The KP tensor product dialgebra `Dialgebra.TensorDialgebra k (BipolyPerm k) A`. -/
abbrev BipolyDialg (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] :=
  TensorDialgebra k (BipolyPerm k) A

/-- Canonical `k`-basis `{(X^{i₁} ⊗ₜ[k] X^{i₂})}` of `BipolyPerm k` indexed by `ℕ × ℕ`. -/
def bipolyBasis (k : Type*) [CommRing k] : Module.Basis (ℕ × ℕ) k (BipolyPerm k) :=
  (PermPolynomial.basisMonomials k).tensorProduct (Polynomial.basisMonomials k)

/-- Definitional formula for `bipolyBasis`. -/
theorem bipolyBasis_def (k : Type*) [CommRing k] :
    bipolyBasis k =
      (PermPolynomial.basisMonomials k).tensorProduct (Polynomial.basisMonomials k) :=
  rfl

/-- Evaluation of `bipolyBasis k` at `i : ℕ × ℕ`. -/
@[simp, grind =]
theorem bipolyBasis_apply (k : Type*) [CommRing k] (i : ℕ × ℕ) :
    bipolyBasis k i =
      PermPolynomial.ofPoly (Polynomial.X ^ i.1) ⊗ₜ[k] (Polynomial.X ^ i.2) := by
  rcases i with ⟨i₁, i₂⟩
  simp only [bipolyBasis_def, Module.Basis.tensorProduct_apply, PermPolynomial.basisMonomials_apply,
    Polynomial.coe_basisMonomials, ← Polynomial.X_pow_eq_monomial]

/-- Coordinate representation of a pure tensor in `bipolyBasis k`. -/
@[simp, grind =]
theorem bipolyBasis_repr_tmul (k : Type*) [CommRing k] (p : PolyPerm k) (f : k[X])
    (i j : ℕ) :
    (bipolyBasis k).repr (p ⊗ₜ[k] f) (i, j) =
      f.coeff j * (PermPolynomial.ofPoly.symm p).coeff i := by
  simp only [bipolyBasis_def, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    PermPolynomial.basisMonomials_repr]
  rfl

/-- Canonical left unit `1 ⊗ₜ[k] 1` of `BipolyPerm k`. -/
def bipolyOne (k : Type*) [CommRing k] : BipolyPerm k :=
  PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X])

/-- Definitional formula for `bipolyOne`. -/
theorem bipolyOne_def (k : Type*) [CommRing k] :
    bipolyOne k = PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (1 : k[X]) :=
  rfl

/-- `bipolyOne k` is a left unit for multiplication in `BipolyPerm k`. -/
@[simp, grind =]
theorem bipolyOne_mul {k : Type*} [CommRing k] (z : BipolyPerm k) :
    bipolyOne k * z = z :=
  PermAlgebra.tensor_isLeftUnit_tmul_one PermPolynomial.ofPoly_one_mul z

/-- The `(0, 0)` basis element of `bipolyBasis k` equals `bipolyOne k`. -/
theorem bipolyBasis_zero_zero (k : Type*) [CommRing k] :
    bipolyBasis k (0, 0) = bipolyOne k := by
  simp only [bipolyBasis_apply, pow_zero, bipolyOne_def]

/-- Any polynomial `P : k[X]` with `P.eval 0 = 1` defines a left unit `ofPoly P` in
`PolyPerm k`. -/
theorem remark_leftUnit_polyPerm {k : Type*} [CommRing k] {P : k[X]} (hP : P.eval 0 = 1)
    (q : PolyPerm k) :
    PermPolynomial.ofPoly P * q = q :=
  PermPolynomial.isLeftUnit_iff.mpr (by simpa only [LinearEquiv.symm_apply_apply] using hP) q

/-- The constant polynomial `1` defines a left unit `ofPoly 1` in `PolyPerm k`. -/
theorem remark_leftUnit_polyPerm_one {k : Type*} [CommRing k] (q : PolyPerm k) :
    PermPolynomial.ofPoly (1 : k[X]) * q = q :=
  remark_leftUnit_polyPerm Polynomial.eval_one q

/-- Any polynomial `P : k[X]` with `P.eval 0 = 1` defines a left unit `ofPoly P ⊗ₜ[k] 1` in
`BipolyPerm k`. -/
theorem remark_leftUnit_bipolyPerm {k : Type*} [CommRing k] {P : k[X]} (hP : P.eval 0 = 1)
    (z : BipolyPerm k) :
    (PermPolynomial.ofPoly P ⊗ₜ[k] (1 : k[X])) * z = z :=
  PermAlgebra.tensor_isLeftUnit_tmul_one (remark_leftUnit_polyPerm hP) z

/-- Canonical `k`-linear dialgebra embedding `PolyDialg k A →ₗ[k] BipolyDialg k A` sending
`p ⊗ a ↦ (p ⊗ₜ[k] 1) ⊗ a`. -/
def embedPolyToBipolyDialg {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A] :
    PolyDialg k A →ₗ[k] BipolyDialg k A :=
  TensorDialgebra.map ((TensorProduct.mk k (PolyPerm k) k[X]).flip (1 : k[X])) LinearMap.id

/-- Definitional formula for `embedPolyToBipolyDialg`. -/
theorem embedPolyToBipolyDialg_def {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A] :
    (embedPolyToBipolyDialg : PolyDialg k A →ₗ[k] BipolyDialg k A) =
      TensorDialgebra.map
        ((TensorProduct.mk k (PolyPerm k) k[X]).flip (1 : k[X])) LinearMap.id :=
  rfl

/-- Evaluation of `embedPolyToBipolyDialg` on pure tensors. -/
@[simp, grind =]
theorem embedPolyToBipolyDialg_tmul {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (p : PolyPerm k) (a : A) :
    embedPolyToBipolyDialg (TensorDialgebra.tmul p a) =
      TensorDialgebra.tmul (p ⊗ₜ[k] (1 : k[X])) a :=
  rfl

/-- `embedPolyToBipolyDialg` is injective over any commutative ring `k` and any `k`-module `A`. -/
theorem embedPolyToBipolyDialg_injective {k A : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] :
    Function.Injective (embedPolyToBipolyDialg (k := k) (A := A)) := by
  let proj : BipolyPerm k →ₗ[k] PolyPerm k :=
    (TensorProduct.rid k (PolyPerm k)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Polynomial.leval (0 : k))
  let leftInv : BipolyDialg k A →ₗ[k] PolyDialg k A :=
    TensorDialgebra.map proj LinearMap.id
  have hcomp : leftInv.comp (embedPolyToBipolyDialg (k := k) (A := A)) = LinearMap.id := by
    refine TensorDialgebra.ext fun p a ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, embedPolyToBipolyDialg_tmul, leftInv,
      TensorDialgebra.map_tmul, proj, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      Polynomial.leval_apply, Polynomial.eval_one, TensorProduct.rid_tmul, one_smul]
  exact Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun hcomp x)

/-- `embedPolyToBipolyDialg` preserves `DialgebraRing.vdash`. -/
theorem embedPolyToBipolyDialg_vdash {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (x y : PolyDialg k A) :
    embedPolyToBipolyDialg (DialgebraRing.vdash x y) =
      DialgebraRing.vdash (embedPolyToBipolyDialg x) (embedPolyToBipolyDialg y) :=
  TensorDialgebra.map_vdash
    ((TensorProduct.mk k (PolyPerm k) k[X]).flip (1 : k[X]))
    (fun p q ↦ by
      simp only [LinearMap.flip_apply, TensorProduct.mk_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    LinearMap.id (fun _ _ ↦ rfl) x y

/-- `embedPolyToBipolyDialg` preserves `DialgebraRing.dashv`. -/
theorem embedPolyToBipolyDialg_dashv {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (x y : PolyDialg k A) :
    embedPolyToBipolyDialg (DialgebraRing.dashv x y) =
      DialgebraRing.dashv (embedPolyToBipolyDialg x) (embedPolyToBipolyDialg y) :=
  TensorDialgebra.map_dashv
    ((TensorProduct.mk k (PolyPerm k) k[X]).flip (1 : k[X]))
    (fun p q ↦ by
      simp only [LinearMap.flip_apply, TensorProduct.mk_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    LinearMap.id (fun _ _ ↦ rfl) x y

/-- Fundamental Leibniz expansion of any dialgebra derivation `d` on a pure tensor `p ⊗ a` in
`BipolyDialg k A`, expressing `d (p ⊗ a)` via `d ((1 ⊗ₜ 1) ⊗ a)` and `d (p ⊗ 1)`. -/
theorem der_general_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A))
    (p : BipolyPerm k) (a : A) :
    (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p a) =
      DialgebraRing.vdash
          ((d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul (bipolyOne k) a))
          (TensorDialgebra.tmul p (1 : A)) +
        DialgebraRing.vdash
          (TensorDialgebra.tmul (bipolyOne k) a)
          ((d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p (1 : A))) :=
  TensorDialgebra.derivation_apply_tmul (bipolyOne_mul (k := k)) d p a

end Setup

/-! ### 2. Perm-Algebra Derivation Coordinates on `d (p ⊗ 1)` -/

section DerPerm

private lemma vdash_right_finsum {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A]
    (z : BipolyDialg k A) {f : ι → BipolyDialg k A} (hf : Function.HasFiniteSupport f) :
    DialgebraRing.vdash (∑ᶠ i, f i) z = ∑ᶠ i, DialgebraRing.vdash (f i) z :=
  (DialgebraModule.vdashRight k z).toAddMonoidHom.map_finsum hf

private lemma vdash_left_finsum {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A]
    (z : BipolyDialg k A) {f : ι → BipolyDialg k A} (hf : Function.HasFiniteSupport f) :
    DialgebraRing.vdash z (∑ᶠ i, f i) = ∑ᶠ i, DialgebraRing.vdash z (f i) :=
  (DialgebraModule.vdashLeft k z).toAddMonoidHom.map_finsum hf

private lemma hasFiniteSupport_tmul_of {k A ι : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    {f : ι → BipolyPerm k} {g : ι → A} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport (fun i ↦ TensorDialgebra.tmul (R := k) (f i) (g i)) :=
  hf.subset fun _ hi ↦ by
    simp only [Function.mem_support, ne_eq] at hi ⊢
    exact fun h ↦ hi (by rw [h, TensorDialgebra.zero_tmul])

private lemma hasFiniteSupport_tmul_right_of {k A ι : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] {f : ι → BipolyPerm k} {g : ι → A} (hg : Function.HasFiniteSupport g) :
    Function.HasFiniteSupport (fun i ↦ TensorDialgebra.tmul (R := k) (f i) (g i)) :=
  hg.subset fun _ hi ↦ by
    simp only [Function.mem_support, ne_eq] at hi ⊢
    exact fun h ↦ hi (by rw [h, TensorDialgebra.tmul_zero])

private lemma hasFiniteSupport_preimage_inj {α β M : Type*} [Zero M] {f : α → β} {g : β → M}
    (hg : Function.HasFiniteSupport g) (hf : Function.Injective f) :
    Function.HasFiniteSupport (fun a ↦ g (f a)) :=
  hg.preimage hf.injOn

private lemma finsum_prod_single_left {α ι M : Type*} [AddCommMonoid M] (x₀ : α)
    (g : α × ι → M) (hg₀ : ∀ p, p.1 ≠ x₀ → g p = 0)
    (hg : Function.HasFiniteSupport (fun l ↦ g (x₀, l))) :
    (∑ᶠ p : α × ι, g p) = ∑ᶠ l : ι, g (x₀, l) := by
  classical
  let s : Finset ι := hg.toFinset
  have hp_supp : Function.support g ⊆ (s.image (fun l : ι ↦ (x₀, l)) : Set (α × ι)) := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    have hx : p.1 = x₀ := by_contra fun hne ↦ hp (hg₀ p hne)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p.2, ?_, Prod.ext hx.symm rfl⟩)
    have hp' : g (x₀, p.2) ≠ 0 := by simpa only [← hx, Prod.mk.eta] using hp
    exact hg.mem_toFinset.mpr hp'
  have hl_supp : Function.support (fun l : ι ↦ g (x₀, l)) ⊆ (s : Set ι) := fun l hl ↦
    Finset.mem_coe.mpr (hg.mem_toFinset.mpr hl)
  rw [finsum_eq_sum_of_support_subset _ hp_supp,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
    finsum_eq_sum_of_support_subset _ hl_supp]

private lemma finsum_prod_single_right {α ι M : Type*} [AddCommMonoid M] (k₀ : ι)
    (g : α × ι → M) (hg₀ : ∀ p, p.2 ≠ k₀ → g p = 0)
    (hg : Function.HasFiniteSupport (fun a ↦ g (a, k₀))) :
    (∑ᶠ p : α × ι, g p) = ∑ᶠ a : α, g (a, k₀) := by
  classical
  let s : Finset α := hg.toFinset
  have hp_supp : Function.support g ⊆ (s.image (fun a : α ↦ (a, k₀)) : Set (α × ι)) := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    have hk : p.2 = k₀ := by_contra fun hne ↦ hp (hg₀ p hne)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p.1, ?_, Prod.ext rfl hk.symm⟩)
    have hp' : g (p.1, k₀) ≠ 0 := by simpa only [← hk, Prod.mk.eta] using hp
    exact hg.mem_toFinset.mpr hp'
  have ha_supp : Function.support (fun a : α ↦ g (a, k₀)) ⊆ (s : Set α) := fun a ha ↦
    Finset.mem_coe.mpr (hg.mem_toFinset.mpr ha)
  rw [finsum_eq_sum_of_support_subset _ hp_supp,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h),
    finsum_eq_sum_of_support_subset _ ha_supp]

/-- Given a basis `u` of `A` over a field `k` and a dialgebra derivation `d` of `BipolyDialg k A`,
there exists an `I`-indexed family of derivations `d' : I → Der(BipolyPerm k)` with pointwise
finite support reconstructing `d (p ⊗ 1) = ∑ᶠ l, d' l p ⊗ u l`. -/
theorem der_perm_coord {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ d' : I → TauCeti.derivationLieAlgebra k (BipolyPerm k),
      (∀ p : BipolyPerm k,
        Function.HasFiniteSupport (fun l ↦ (d' l : Module.End k (BipolyPerm k)) p)) ∧
      ∀ p : BipolyPerm k,
        (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p (1 : A)) =
          ∑ᶠ l : I, TensorDialgebra.tmul ((d' l : Module.End k (BipolyPerm k)) p) (u l) :=
  ⟨fun l ↦ ⟨TensorDialgebra.permDerivCoord u d l, TensorDialgebra.permDerivCoord_mem u d l⟩,
    fun p ↦ TensorDialgebra.permDerivCoord_support_finite u d p,
    fun p ↦ TensorDialgebra.finsum_tmul_permDerivCoord u d p⟩

/-- For a basis `u : Module.Basis I k A` and a derivation `d` of `BipolyDialg k A`, there exists a
family `d' : (ℕ × ℕ) × I → Der(BipolyPerm k)` with pointwise finite support such that
`d (p ⊗ 1) = ∑ᶠ ik, d' ik p ⊗ u ik.2`. -/
theorem der_perm_lemma {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k (BipolyPerm k),
      ∀ p : BipolyPerm k,
        Function.HasFiniteSupport
            (fun ik ↦ (d' ik : Module.End k (BipolyPerm k)) p) ∧
          (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p (1 : A)) =
            ∑ᶠ ik : (ℕ × ℕ) × I,
              TensorDialgebra.tmul ((d' ik : Module.End k (BipolyPerm k)) p) (u ik.2) := by
  classical
  obtain ⟨d₀, hd₀_supp, hd₀_eq⟩ := der_perm_coord u d
  let d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k (BipolyPerm k) :=
    fun ik ↦ if ik.1 = (0, 0) then d₀ ik.2 else 0
  refine ⟨d', fun p ↦ ⟨?_, ?_⟩⟩
  · refine ((hd₀_supp p).toFinset.image (fun l : I ↦ ((0, 0), l))).finite_toSet.subset
      fun ik hik ↦ ?_
    simp only [Function.mem_support, ne_eq] at hik
    by_cases h0 : ik.1 = (0, 0)
    · have hne : (d₀ ik.2 : Module.End k (BipolyPerm k)) p ≠ 0 := by
        simpa only [d', h0, ↓reduceIte] using hik
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨ik.2, (hd₀_supp p).mem_toFinset.mpr hne, Prod.ext h0.symm rfl⟩)
    · simp only [d', h0, ↓reduceIte, ZeroMemClass.coe_zero, LinearMap.zero_apply,
        not_true_eq_false] at hik
  · rw [hd₀_eq p]
    refine (finsum_prod_single_left (0, 0)
      (fun ik ↦ TensorDialgebra.tmul (R := k) ((d' ik : Module.End k (BipolyPerm k)) p) (u ik.2))
      (fun ik hik ↦ by simp only [d', hik, ↓reduceIte, ZeroMemClass.coe_zero, LinearMap.zero_apply,
        TensorDialgebra.zero_tmul])
      (hasFiniteSupport_tmul_of (hd₀_supp p))).symm.trans ?_
    refine finsum_congr fun l ↦ ?_
    simp only [d']

end DerPerm

/-! ### 3. Algebra-Derivation Coordinates on `d ((1 ⊗ₜ 1) ⊗ a)` -/

section DerAlg

/-- Set of bi-indices `(j₁, j₂) ∈ ℕ × ℕ` with strictly positive first coordinate `0 < j₁`. -/
def posFirstIndexSet : Set (ℕ × ℕ) :=
  {j | 0 < j.1}

/-- Definitional formula for `posFirstIndexSet`. -/
theorem posFirstIndexSet_def : posFirstIndexSet = {j : ℕ × ℕ | 0 < j.1} :=
  rfl

/-- Membership characterization for `posFirstIndexSet`. -/
@[simp, grind =]
theorem mem_posFirstIndexSet (j : ℕ × ℕ) : j ∈ posFirstIndexSet ↔ 0 < j.1 :=
  Iff.rfl

/-- Right multiplication by `bipolyOne k` in `BipolyPerm k` preserves every `(0, j)` basis
coordinate. -/
theorem bipoly_repr_mul_one {k : Type*} [CommRing k] (p : BipolyPerm k) (j : ℕ) :
    (bipolyBasis k).repr (p * bipolyOne k) (0, j) = (bipolyBasis k).repr p (0, j) := by
  induction p using TensorProduct.inductionOn with
  | tmul P f =>
    rw [bipolyOne_def, Algebra.TensorProduct.tmul_mul_tmul, bipolyBasis_repr_tmul,
      bipolyBasis_repr_tmul, mul_one, PermPolynomial.toPoly_mul, AddMonoidAlgebra.coeff_smul_apply,
      LinearEquiv.symm_apply_apply, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul, mul_one,
      Polynomial.coeff_zero_eq_eval_zero]
  | add x y hx hy =>
    simp only [add_mul, map_add, Finsupp.add_apply, hx, hy]

/-- Every basis element `bipolyBasis k j` with `0 < j.1` annihilates `bipolyOne k` on the
left. -/
theorem bipoly_posFirst_mul_one {k : Type*} [CommRing k] {j : ℕ × ℕ}
    (hj : j ∈ posFirstIndexSet) :
    bipolyBasis k j * bipolyOne k = 0 := by
  have hjne : j.1 ≠ 0 := Nat.ne_of_gt hj
  rw [bipolyBasis_apply, bipolyOne_def, Algebra.TensorProduct.tmul_mul_tmul,
    PermPolynomial.ofPoly_mul_ofPoly, Polynomial.eval_X_pow, zero_pow hjne, zero_smul, map_zero,
    TensorProduct.zero_tmul]

private lemma der_alg_uniform_pos_part {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) (k₀ : I) (a : A)
    (s₀ : Finset (ℕ × ℕ))
    (hs₀ : ∀ i, TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d i a ≠ 0 → i ∈ s₀)
    (φ : (ℕ × ℕ) × I → (A →ₗ[k] A))
    (hφ_k₀ : ∀ j, φ (j, k₀) = TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d j)
    (hφ_ne : ∀ jk, jk.2 ≠ k₀ → φ jk = 0) :
    (∑ i ∈ s₀.filter (fun i : ℕ × ℕ ↦ 0 < i.1),
      TensorDialgebra.tmul (R := k) (bipolyBasis k i)
        (TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d i a)) =
      ∑ᶠ jk : {j // j ∈ posFirstIndexSet} × I,
        TensorDialgebra.tmul (R := k) (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a) := by
  classical
  have hpos_supp : Function.HasFiniteSupport (fun j : {j // j ∈ posFirstIndexSet} ↦
      TensorDialgebra.tmul (R := k) (bipolyBasis k j.1) (φ (j.1, k₀) a)) := by
    simp only [hφ_k₀]
    exact hasFiniteSupport_tmul_right_of
      (hasFiniteSupport_preimage_inj
        (TensorDialgebra.algDerivCoord_support_finite (bipolyBasis k) (bipolyOne k) d a)
        Subtype.val_injective)
  symm
  rw [finsum_prod_single_right k₀
    (fun jk : {j // j ∈ posFirstIndexSet} × I ↦
      TensorDialgebra.tmul (R := k) (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a))
    (fun jk hk ↦ by
      simp only [hφ_ne (jk.1.1, jk.2) hk, LinearMap.zero_apply, TensorDialgebra.tmul_zero])
    hpos_supp]
  have hs_sub : Function.support (fun j : {j // j ∈ posFirstIndexSet} ↦
      TensorDialgebra.tmul (R := k) (bipolyBasis k j.1) (φ (j.1, k₀) a)) ⊆
      (s₀.subtype (fun j ↦ j ∈ posFirstIndexSet) : Set {j // j ∈ posFirstIndexSet}) := by
    intro j hj
    simp only [Function.mem_support, ne_eq, hφ_k₀] at hj
    refine Finset.mem_coe.mpr (Finset.mem_subtype.mpr (hs₀ j.1 fun hz ↦ hj ?_))
    rw [hz, TensorDialgebra.tmul_zero]
  rw [finsum_eq_sum_of_support_subset _ hs_sub]
  have hflt_pos : s₀.filter (fun i : ℕ × ℕ ↦ 0 < i.1) =
      s₀.filter (fun i : ℕ × ℕ ↦ i ∈ posFirstIndexSet) := by
    ext i
    simp only [Finset.mem_filter, mem_posFirstIndexSet]
  rw [hflt_pos, ← Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hφ_k₀]

private lemma der_alg_uniform_zero_part {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) (k₀ : I) (a : A)
    (s₀ : Finset (ℕ × ℕ))
    (hs₀ : ∀ i, TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d i a ≠ 0 → i ∈ s₀)
    (D : ℕ × I → TauCeti.derivationLieAlgebra k A)
    (hD_k₀ : ∀ j, (D (j, k₀) : Module.End k A) =
      TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d (0, j))
    (hD_ne : ∀ jk, jk.2 ≠ k₀ → D jk = 0) :
    (∑ i ∈ s₀.filter (fun i : ℕ × ℕ ↦ ¬ 0 < i.1),
      TensorDialgebra.tmul (R := k) (bipolyBasis k i)
        (TensorDialgebra.algDerivCoord (bipolyBasis k) (bipolyOne k) d i a)) =
      ∑ᶠ jk : ℕ × I,
        TensorDialgebra.tmul (R := k)
          (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1) : BipolyPerm k)
          ((D jk : Module.End k A) a) := by
  classical
  have hzero_supp : Function.HasFiniteSupport (fun j : ℕ ↦
      TensorDialgebra.tmul (R := k)
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ j) : BipolyPerm k)
        ((D (j, k₀) : Module.End k A) a)) := by
    simp only [hD_k₀]
    exact hasFiniteSupport_tmul_right_of
      (hasFiniteSupport_preimage_inj (f := fun j : ℕ ↦ (0, j))
        (TensorDialgebra.algDerivCoord_support_finite (bipolyBasis k) (bipolyOne k) d a)
        fun _ _ h ↦ congrArg Prod.snd h)
  symm
  rw [finsum_prod_single_right k₀
    (fun jk : ℕ × I ↦ TensorDialgebra.tmul (R := k)
      (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1) : BipolyPerm k)
      ((D jk : Module.End k A) a))
    (fun jk hk ↦ by
      simp only [hD_ne jk hk, ZeroMemClass.coe_zero, LinearMap.zero_apply,
        TensorDialgebra.tmul_zero])
    hzero_supp]
  let sZero : Finset ℕ := (s₀.filter (fun i : ℕ × ℕ ↦ ¬ 0 < i.1)).image Prod.snd
  have hs_zero : Function.support (fun j : ℕ ↦
      TensorDialgebra.tmul (R := k)
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ j) : BipolyPerm k)
        ((D (j, k₀) : Module.End k A) a)) ⊆ (sZero : Set ℕ) := by
    intro j hj
    simp only [Function.mem_support, ne_eq, hD_k₀] at hj
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(0, j), Finset.mem_filter.mpr ⟨hs₀ (0, j) fun hz ↦ hj ?_, by simp⟩, rfl⟩)
    rw [hz, TensorDialgebra.tmul_zero]
  rw [finsum_eq_sum_of_support_subset _ hs_zero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i.1 = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
    have hbi : bipolyBasis k i =
        PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ i.2) := by
      simp only [bipolyBasis_apply, hi0, pow_zero]
    have hi_eq : (0, i.2) = i := Prod.ext hi0.symm rfl
    simp only [hD_k₀, ← hbi, hi_eq]
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 : i₁.1 = 0 :=
      Nat.eq_zero_of_not_pos (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2 : i₂.1 = 0 :=
      Nat.eq_zero_of_not_pos (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    exact Prod.ext (h1.trans h2.symm) h

/-- Uniform coordinate decomposition of `d ((1 ⊗ₜ 1) ⊗ a)` into positive-first-degree terms and
derivations of `A`, with both families independent of `a` and having pointwise finite support. -/
theorem der_alg_uniform {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ (φ : (ℕ × ℕ) × I → (A →ₗ[k] A)) (D : ℕ × I → TauCeti.derivationLieAlgebra k A),
      (∀ a : A, Function.HasFiniteSupport (fun jk ↦ φ jk a)) ∧
      (∀ a : A, Function.HasFiniteSupport (fun jk ↦ (D jk : Module.End k A) a)) ∧
      ∀ a : A,
        (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul (bipolyOne k) a) =
          (∑ᶠ jk : {j // j ∈ posFirstIndexSet} × I,
            TensorDialgebra.tmul (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a)) +
          (∑ᶠ jk : ℕ × I,
            TensorDialgebra.tmul
              (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1))
              ((D jk : Module.End k A) a)) := by
  classical
  by_cases hI : IsEmpty I
  · have hsub : Subsingleton A :=
      ⟨fun x y ↦ u.repr.injective (Finsupp.ext fun i ↦ IsEmpty.elim hI i)⟩
    refine ⟨0, 0, fun _ ↦ Set.finite_empty.subset fun _ h ↦ by simp at h,
      fun _ ↦ Set.finite_empty.subset fun _ h ↦ by simp at h, fun a ↦ ?_⟩
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [TensorDialgebra.tmul_zero, map_zero, Pi.zero_apply, ZeroMemClass.coe_zero,
      finsum_zero, add_zero]
  · rw [not_isEmpty_iff] at hI
    let k₀ : I := Classical.arbitrary I
    let b := bipolyBasis k
    let e := bipolyOne k
    let φ : (ℕ × ℕ) × I → (A →ₗ[k] A) :=
      fun jk ↦ if jk.2 = k₀ then TensorDialgebra.algDerivCoord b e d jk.1 else 0
    let D : ℕ × I → TauCeti.derivationLieAlgebra k A :=
      fun jk ↦
        if jk.2 = k₀ then
          ⟨TensorDialgebra.algDerivCoord b e d (0, jk.1),
            TensorDialgebra.algDerivCoord_mem_of_coord_mul_leftUnit b (bipolyOne_mul (k := k)) d
              (fun p ↦ bipoly_repr_mul_one p jk.1)⟩
        else 0
    refine ⟨φ, D, ?_, ?_, ?_⟩
    · intro a
      refine ((TensorDialgebra.algDerivCoord_support_finite b e d a).toFinset.image
        (fun j ↦ (j, k₀))).finite_toSet.subset fun jk hjk ↦ ?_
      simp only [Function.mem_support, ne_eq] at hjk
      by_cases hk : jk.2 = k₀
      · have hne : TensorDialgebra.algDerivCoord b e d jk.1 a ≠ 0 := by
          simpa only [φ, hk, ↓reduceIte] using hjk
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨jk.1,
          (TensorDialgebra.algDerivCoord_support_finite b e d a).mem_toFinset.mpr hne,
          Prod.ext rfl hk.symm⟩)
      · simp only [φ, hk, ↓reduceIte, LinearMap.zero_apply, not_true_eq_false] at hjk
    · intro a
      refine (((TensorDialgebra.algDerivCoord_support_finite b e d a).toFinset.image
        Prod.snd).image (fun j ↦ (j, k₀))).finite_toSet.subset fun jk hjk ↦ ?_
      simp only [Function.mem_support, ne_eq] at hjk
      by_cases hk : jk.2 = k₀
      · have hne : TensorDialgebra.algDerivCoord b e d (0, jk.1) a ≠ 0 := by
          simpa only [D, hk, ↓reduceIte] using hjk
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨jk.1, Finset.mem_image.mpr
          ⟨(0, jk.1),
            (TensorDialgebra.algDerivCoord_support_finite b e d a).mem_toFinset.mpr hne, rfl⟩,
          Prod.ext rfl hk.symm⟩)
      · simp only [D, hk, ↓reduceIte, ZeroMemClass.coe_zero, LinearMap.zero_apply,
          not_true_eq_false] at hjk
    · intro a
      let s₀ : Finset (ℕ × ℕ) := (TensorDialgebra.algDerivCoord_support_finite b e d a).toFinset
      have hs₀_mem : ∀ i, TensorDialgebra.algDerivCoord b e d i a ≠ 0 → i ∈ s₀ := fun i hi ↦
        (TensorDialgebra.algDerivCoord_support_finite b e d a).mem_toFinset.mpr hi
      have hs₀ : Function.support
          (fun i : ℕ × ℕ ↦ TensorDialgebra.tmul (R := k) (b i)
            (TensorDialgebra.algDerivCoord b e d i a)) ⊆ (s₀ : Set (ℕ × ℕ)) := by
        intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        refine Finset.mem_coe.mpr (hs₀_mem i fun hz ↦ hi ?_)
        change TensorDialgebra.algDerivCoord b e d i a = 0 at hz
        rw [hz, TensorDialgebra.tmul_zero]
      rw [TensorDialgebra.finsum_tmul_algDerivCoord b e d a,
        finsum_eq_sum_of_support_subset _ hs₀,
        ← Finset.sum_filter_add_sum_filter_not s₀ (fun i : ℕ × ℕ ↦ 0 < i.1),
        der_alg_uniform_pos_part d k₀ a s₀ hs₀_mem φ
          (fun j ↦ by simp only [φ, ↓reduceIte]; rfl)
          (fun jk hk ↦ by simp only [φ, hk, ↓reduceIte]),
        der_alg_uniform_zero_part d k₀ a s₀ hs₀_mem D
          (fun j ↦ by simp only [D, ↓reduceIte]; rfl)
          (fun jk hk ↦ by simp only [D, hk, ↓reduceIte])]

/-- Pointwise decomposition of `d ((1 ⊗ₜ 1) ⊗ a)` matching the quantifier order of the
coordinate-wise algebra derivation lemma. -/
theorem der_alg_lemma {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) (a : A) :
    ∃ (J : Set (ℕ × ℕ)) (φ : (ℕ × ℕ) × I → (A →ₗ[k] A))
      (D : ℕ × I → TauCeti.derivationLieAlgebra k A),
      (∀ j ∈ J, 0 < j.1) ∧
      Function.HasFiniteSupport (fun jk : {j // j ∈ J} × I ↦ φ (jk.1.1, jk.2) a) ∧
      Function.HasFiniteSupport (fun jk : ℕ × I ↦ (D jk : Module.End k A) a) ∧
      (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul (bipolyOne k) a) =
        (∑ᶠ jk : {j // j ∈ J} × I,
          TensorDialgebra.tmul (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a)) +
        (∑ᶠ jk : ℕ × I,
          TensorDialgebra.tmul
            (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1))
            ((D jk : Module.End k A) a)) := by
  obtain ⟨φ, D, hφ_supp, hD_supp, h_eq⟩ := der_alg_uniform u d
  refine ⟨posFirstIndexSet, φ, D, fun _ hj ↦ hj, ?_, hD_supp a, h_eq a⟩
  exact hasFiniteSupport_preimage_inj
    (f := fun jk : {j // j ∈ posFirstIndexSet} × I ↦ (jk.1.1, jk.2))
    (g := fun jk : (ℕ × ℕ) × I ↦ φ jk a) (hφ_supp a)
    (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl)

end DerAlg

/-! ### 4. Main Derivation Decomposition Theorems and Matrix Witness -/

section Decomp

/-- Pointwise-finite derivation decomposition for `BipolyDialg k A`, valid for every unital
associative `k`-algebra `A` (without assuming finite dimensionality). -/
theorem der_decomp_repaired {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ (D : ℕ × I → TauCeti.derivationLieAlgebra k A)
      (d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k (BipolyPerm k)),
      (∀ a : A, Function.HasFiniteSupport (fun jk ↦ (D jk : Module.End k A) a)) ∧
      (∀ p : BipolyPerm k,
        Function.HasFiniteSupport (fun ik ↦ (d' ik : Module.End k (BipolyPerm k)) p)) ∧
      ∀ P f : k[X], ∀ a : A,
        (d : Module.End k (BipolyDialg k A))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[k] f) a) =
          (∑ᶠ jk : ℕ × I,
            TensorDialgebra.tmul
              (PermPolynomial.ofPoly P ⊗ₜ[k] (Polynomial.X ^ jk.1 * f))
              ((D jk : Module.End k A) a)) +
          (∑ᶠ ik : (ℕ × ℕ) × I,
            TensorDialgebra.tmul
              ((d' ik : Module.End k (BipolyPerm k))
                (PermPolynomial.ofPoly P ⊗ₜ[k] f))
              (a * u ik.2)) := by
  obtain ⟨φ, D, hφ_supp, hD_supp, h_alg⟩ := der_alg_uniform u d
  obtain ⟨d', h_perm⟩ := der_perm_lemma u d
  refine ⟨D, d', hD_supp, fun p ↦ (h_perm p).1, fun P f a ↦ ?_⟩
  let p : BipolyPerm k := PermPolynomial.ofPoly P ⊗ₜ[k] f
  have hgen := der_general_eq d p a
  have hφ_sub : Function.HasFiniteSupport
      (fun jk : {j // j ∈ posFirstIndexSet} × I ↦
        TensorDialgebra.tmul (R := k) (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a)) :=
    hasFiniteSupport_tmul_right_of (hasFiniteSupport_preimage_inj
      (f := fun jk : {j // j ∈ posFirstIndexSet} × I ↦ (jk.1.1, jk.2))
      (g := fun jk : (ℕ × ℕ) × I ↦ φ jk a) (hφ_supp a)
      (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl))
  have hD_tmul : Function.HasFiniteSupport
      (fun jk : ℕ × I ↦ TensorDialgebra.tmul (R := k)
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1))
        ((D jk : Module.End k A) a)) :=
    hasFiniteSupport_tmul_right_of (hD_supp a)
  have hd'_tmul : Function.HasFiniteSupport
      (fun ik : (ℕ × ℕ) × I ↦ TensorDialgebra.tmul (R := k)
        ((d' ik : Module.End k (BipolyPerm k)) p) (u ik.2)) :=
    hasFiniteSupport_tmul_of (h_perm p).1
  rw [h_alg a, (h_perm p).2, DialgebraRing.add_vdash, vdash_right_finsum _ hφ_sub,
    vdash_right_finsum _ hD_tmul, vdash_left_finsum _ hd'_tmul] at hgen
  have hvanish :
      (∑ᶠ jk : {j // j ∈ posFirstIndexSet} × I,
        DialgebraRing.vdash
          (TensorDialgebra.tmul (R := k) (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a))
          (TensorDialgebra.tmul p (1 : A))) = 0 := by
    suffices h : ∀ jk : {j // j ∈ posFirstIndexSet} × I,
        DialgebraRing.vdash
          (TensorDialgebra.tmul (R := k) (bipolyBasis k jk.1.1) (φ (jk.1.1, jk.2) a))
          (TensorDialgebra.tmul p (1 : A)) = 0 by
      simp only [h, finsum_zero]
    intro jk
    rw [TensorDialgebra.tmul_vdash_tmul]
    have hmul : bipolyBasis k jk.1.1 * p = 0 := by
      calc
        bipolyBasis k jk.1.1 * p = bipolyBasis k jk.1.1 * (bipolyOne k * p) := by
          rw [bipolyOne_mul]
        _ = (bipolyBasis k jk.1.1 * bipolyOne k) * p := by rw [mul_assoc]
        _ = 0 := by rw [bipoly_posFirst_mul_one jk.1.2, zero_mul]
    rw [hmul, TensorDialgebra.zero_tmul]
  rw [hvanish, zero_add] at hgen
  rw [hgen]
  congr 1
  · refine finsum_congr fun jk ↦ ?_
    rw [TensorDialgebra.tmul_vdash_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
      PermPolynomial.ofPoly_one_mul]
  · refine finsum_congr fun ik ↦ ?_
    rw [TensorDialgebra.tmul_vdash_tmul, bipolyOne_mul]

/-- Cleanly indexed pointwise-finite derivation decomposition for `BipolyDialg k A`, removing the
dummy `ℕ × ℕ` factor on `d'` and the dummy `I` factor on `D`. -/
theorem der_decomp_clean {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    (u : Module.Basis I k A) (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ (D : ℕ → TauCeti.derivationLieAlgebra k A)
      (d' : I → TauCeti.derivationLieAlgebra k (BipolyPerm k)),
      (∀ a : A, Function.HasFiniteSupport (fun j ↦ (D j : Module.End k A) a)) ∧
      (∀ p : BipolyPerm k,
        Function.HasFiniteSupport (fun l ↦ (d' l : Module.End k (BipolyPerm k)) p)) ∧
      ∀ p : BipolyPerm k, ∀ a : A,
        (d : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p a) =
          (∑ᶠ j : ℕ,
            TensorDialgebra.tmul
              ((PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ j)) * p)
              ((D j : Module.End k A) a)) +
          (∑ᶠ l : I,
            TensorDialgebra.tmul ((d' l : Module.End k (BipolyPerm k)) p) (a * u l)) := by
  let b := bipolyBasis k
  let e := bipolyOne k
  let D : ℕ → TauCeti.derivationLieAlgebra k A :=
    fun j ↦
      ⟨TensorDialgebra.algDerivCoord b e d (0, j),
        TensorDialgebra.algDerivCoord_mem_of_coord_mul_leftUnit b (bipolyOne_mul (k := k)) d
          (fun p ↦ bipoly_repr_mul_one p j)⟩
  let d' : I → TauCeti.derivationLieAlgebra k (BipolyPerm k) :=
    fun l ↦ ⟨TensorDialgebra.permDerivCoord u d l, TensorDialgebra.permDerivCoord_mem u d l⟩
  have hD_supp : ∀ a : A, Function.HasFiniteSupport (fun j ↦ (D j : Module.End k A) a) :=
    fun a ↦ hasFiniteSupport_preimage_inj (f := fun j : ℕ ↦ (0, j))
      (g := fun i : ℕ × ℕ ↦ TensorDialgebra.algDerivCoord b e d i a)
      (TensorDialgebra.algDerivCoord_support_finite b e d a) fun _ _ h ↦ congrArg Prod.snd h
  have hd'_supp : ∀ p : BipolyPerm k,
      Function.HasFiniteSupport (fun l ↦ (d' l : Module.End k (BipolyPerm k)) p) :=
    fun p ↦ TensorDialgebra.permDerivCoord_support_finite u d p
  refine ⟨D, d', hD_supp, hd'_supp, fun p a ↦ ?_⟩
  classical
  have hgen := der_general_eq d p a
  have h_alg_supp : Function.HasFiniteSupport
      (fun i : ℕ × ℕ ↦
        TensorDialgebra.tmul (R := k) (b i) (TensorDialgebra.algDerivCoord b e d i a)) :=
    hasFiniteSupport_tmul_right_of (TensorDialgebra.algDerivCoord_support_finite b e d a)
  have h_perm_supp : Function.HasFiniteSupport
      (fun l : I ↦
        TensorDialgebra.tmul (R := k) ((d' l : Module.End k (BipolyPerm k)) p) (u l)) :=
    hasFiniteSupport_tmul_of (hd'_supp p)
  rw [TensorDialgebra.finsum_tmul_algDerivCoord b e d a,
    TensorDialgebra.finsum_tmul_permDerivCoord u d p,
    vdash_right_finsum _ h_alg_supp, vdash_left_finsum _ h_perm_supp] at hgen
  rw [hgen]
  congr 1
  · let f : ℕ × ℕ → BipolyDialg k A :=
      fun i ↦ DialgebraRing.vdash
        (TensorDialgebra.tmul (R := k) (b i) (TensorDialgebra.algDerivCoord b e d i a))
        (TensorDialgebra.tmul p (1 : A))
    let g : ℕ → BipolyDialg k A :=
      fun j ↦ TensorDialgebra.tmul (R := k)
        ((PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ j)) * p)
        ((D j : Module.End k A) a)
    have hf_vanish : ∀ i : ℕ × ℕ, i.1 ≠ 0 → f i = 0 := by
      intro i hi0
      dsimp only [f]
      rw [TensorDialgebra.tmul_vdash_tmul]
      have hpos : i ∈ posFirstIndexSet := Nat.pos_of_ne_zero hi0
      have hmul : b i * p = 0 := by
        calc
          b i * p = b i * (e * p) := by rw [bipolyOne_mul]
          _ = (b i * e) * p := by rw [mul_assoc]
          _ = 0 := by rw [bipoly_posFirst_mul_one hpos, zero_mul]
      rw [hmul, TensorDialgebra.zero_tmul]
    have hf_zero_supp : Function.HasFiniteSupport (fun j : ℕ ↦ f (0, j)) :=
      (hasFiniteSupport_preimage_inj (f := fun j : ℕ ↦ (0, j))
        (g := fun i : ℕ × ℕ ↦ TensorDialgebra.algDerivCoord b e d i a)
        (TensorDialgebra.algDerivCoord_support_finite b e d a)
        fun _ _ h ↦ congrArg Prod.snd h).subset fun j hj ↦ by
          simp only [Function.mem_support, ne_eq, f] at hj ⊢
          refine fun hz ↦ hj ?_
          rw [hz, TensorDialgebra.tmul_zero, DialgebraRing.zero_vdash]
    change ∑ᶠ i, f i = ∑ᶠ j, g j
    rw [finsum_prod_single_left 0 f hf_vanish hf_zero_supp]
    refine finsum_congr fun j ↦ ?_
    have hbj :
        b (0, j) = PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ j) := by
      simp only [b, bipolyBasis_apply, pow_zero]
    simp only [f, g, TensorDialgebra.tmul_vdash_tmul, mul_one, hbj]
    rfl
  · refine finsum_congr fun l ↦ ?_
    rw [TensorDialgebra.tmul_vdash_tmul, bipolyOne_mul]

private lemma hasFiniteSupport_mapMulLeftDeriv_of_subset {k A I : Type*} [Field k] [Ring A]
    [Algebra k A] (s₁ : Finset (ℕ × I)) (D : ℕ × I → TauCeti.derivationLieAlgebra k A)
    (hD : ∀ jk ∉ s₁, D jk = 0) :
    Function.HasFiniteSupport (fun jk : ℕ × I ↦
      (TensorDialgebra.mapMulLeftDeriv
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1) : BipolyPerm k)
        (D jk) :
        Module.End k (BipolyDialg k A))) := by
  refine s₁.finite_toSet.subset fun jk hjk ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hjk ⊢
  by_contra hmem
  apply hjk
  refine TensorDialgebra.ext fun p a ↦ ?_
  simp only [TensorDialgebra.mapMulLeftDeriv_tmul, hD jk hmem, ZeroMemClass.coe_zero,
    LinearMap.zero_apply, TensorDialgebra.tmul_zero]

private lemma hasFiniteSupport_mapLeftMulRightDeriv_of_subset {k A I J : Type*} [Field k] [Ring A]
    [Algebra k A] (u : Module.Basis I k A) (s₂ : Finset (J × I))
    (d' : J × I → TauCeti.derivationLieAlgebra k (BipolyPerm k))
    (hd' : ∀ ik ∉ s₂, d' ik = 0) :
    Function.HasFiniteSupport (fun ik : J × I ↦
      TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2)) := by
  refine s₂.finite_toSet.subset fun ik hik ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hik ⊢
  by_contra hmem
  apply hik
  refine TensorDialgebra.ext fun p a ↦ ?_
  simp only [TensorDialgebra.mapLeftMulRightDeriv_tmul, hd' ik hmem, ZeroMemClass.coe_zero,
    LinearMap.zero_apply, TensorDialgebra.zero_tmul]

/-- When `A` is finite-dimensional over `k`, every derivation `d` of `BipolyDialg k A` decomposes
as an operator equality in `Module.End k (BipolyDialg k A)` with uniform finite supports `s₁` and
`s₂` for both `D` and `d'`. -/
theorem der_decomp_finiteDimensional {k A I : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (u : Module.Basis I k A)
    (d : Dialgebra.derivationLieAlgebra k (BipolyDialg k A)) :
    ∃ (D : ℕ × I → TauCeti.derivationLieAlgebra k A)
      (d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k (BipolyPerm k))
      (s₁ : Finset (ℕ × I)) (s₂ : Finset ((ℕ × ℕ) × I)),
      (∀ jk ∉ s₁, D jk = 0) ∧
      (∀ ik ∉ s₂, d' ik = 0) ∧
      (d : Module.End k (BipolyDialg k A)) =
        (∑ᶠ jk : ℕ × I,
          (TensorDialgebra.mapMulLeftDeriv
            (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1) :
              BipolyPerm k)
            (D jk) :
            Module.End k (BipolyDialg k A))) +
        (∑ᶠ ik : (ℕ × ℕ) × I,
          TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2)) := by
  classical
  have hfinI : Finite I := Module.Finite.finite_basis u
  have : Fintype I := Fintype.ofFinite I
  by_cases hI : IsEmpty I
  · have hsubA : Subsingleton A :=
      ⟨fun x y ↦ u.repr.injective (Finsupp.ext fun i ↦ IsEmpty.elim hI i)⟩
    have hsubD : Subsingleton (BipolyDialg k A) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = 0 := by
        induction x using TensorDialgebra.induction_on with
        | tmul p a => rw [Subsingleton.elim a 0, TensorDialgebra.tmul_zero]
        | add x₁ x₂ hx₁ hx₂ => rw [hx₁, hx₂, add_zero]
      have hy : y = 0 := by
        induction y using TensorDialgebra.induction_on with
        | tmul p a => rw [Subsingleton.elim a 0, TensorDialgebra.tmul_zero]
        | add y₁ y₂ hy₁ hy₂ => rw [hy₁, hy₂, add_zero]
      exact hx.trans hy.symm
    refine ⟨0, 0, ∅, ∅, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    exact LinearMap.ext fun z ↦ Subsingleton.elim _ _
  · rw [not_isEmpty_iff] at hI
    let k₀ : I := Classical.arbitrary I
    obtain ⟨D₀, d'₀, hD₀_supp, hd'₀_supp, h_clean⟩ := der_decomp_clean u d
    obtain ⟨s₀, hs₀⟩ := TensorDialgebra.exists_finset_eq_zero_of_module_finite
      (fun j : ℕ ↦ (D₀ j : Module.End k A)) hD₀_supp
    let D : ℕ × I → TauCeti.derivationLieAlgebra k A :=
      fun jk ↦ if jk.2 = k₀ then D₀ jk.1 else 0
    let d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra k (BipolyPerm k) :=
      fun ik ↦ if ik.1 = (0, 0) then d'₀ ik.2 else 0
    let s₁ : Finset (ℕ × I) := s₀.image (fun j ↦ (j, k₀))
    let s₂ : Finset ((ℕ × ℕ) × I) := Finset.univ.image (fun l : I ↦ ((0, 0), l))
    have hD_zero : ∀ jk ∉ s₁, D jk = 0 := by
      intro jk hjk
      by_cases hk : jk.2 = k₀
      · have hj : jk.1 ∉ s₀ := fun hmem ↦
          hjk (Finset.mem_image.mpr ⟨jk.1, hmem, Prod.ext rfl hk.symm⟩)
        have hzero : (D₀ jk.1 : Module.End k A) = 0 := hs₀ jk.1 hj
        simp only [D, hk, ↓reduceIte]
        exact Subtype.ext hzero
      · simp only [D, hk, ↓reduceIte]
    have hd'_zero : ∀ ik ∉ s₂, d' ik = 0 := by
      intro ik hik
      by_cases h0 : ik.1 = (0, 0)
      · exfalso
        exact hik (Finset.mem_image.mpr ⟨ik.2, Finset.mem_univ _, Prod.ext h0.symm rfl⟩)
      · simp only [d', h0, ↓reduceIte]
    refine ⟨D, d', s₁, s₂, hD_zero, hd'_zero, ?_⟩
    let opA : ℕ × I → Module.End k (BipolyDialg k A) :=
      fun jk ↦ (TensorDialgebra.mapMulLeftDeriv
        (PermPolynomial.ofPoly (1 : k[X]) ⊗ₜ[k] (Polynomial.X ^ jk.1) : BipolyPerm k)
        (D jk) : Module.End k (BipolyDialg k A))
    let opP : (ℕ × ℕ) × I → Module.End k (BipolyDialg k A) :=
      fun ik ↦ TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2)
    have hOpA_supp : Function.HasFiniteSupport opA :=
      hasFiniteSupport_mapMulLeftDeriv_of_subset s₁ D hD_zero
    have hOpP_supp : Function.HasFiniteSupport opP :=
      hasFiniteSupport_mapLeftMulRightDeriv_of_subset u s₂ d' hd'_zero
    refine TensorDialgebra.ext fun p a ↦ ?_
    let ev : Module.End k (BipolyDialg k A) →+ BipolyDialg k A :=
      (LinearMap.applyₗ (R := k) (TensorDialgebra.tmul p a)).toAddMonoidHom
    change _ = ev ((∑ᶠ jk, opA jk) + (∑ᶠ ik, opP ik))
    rw [map_add, ev.map_finsum hOpA_supp, ev.map_finsum hOpP_supp, h_clean p a]
    congr 1
    · symm
      refine (finsum_prod_single_right k₀ (fun jk ↦ ev (opA jk))
        (fun jk hk ↦ by
          simp only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, opA,
            TensorDialgebra.mapMulLeftDeriv_tmul, D, hk, ↓reduceIte, ZeroMemClass.coe_zero,
            LinearMap.zero_apply, TensorDialgebra.tmul_zero])
        (by
          simpa only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, opA,
            TensorDialgebra.mapMulLeftDeriv_tmul, D, ↓reduceIte] using
            hasFiniteSupport_tmul_right_of (hD₀_supp a))).trans ?_
      refine finsum_congr fun j ↦ ?_
      simp only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, opA,
        TensorDialgebra.mapMulLeftDeriv_tmul, D, ↓reduceIte]
    · symm
      refine (finsum_prod_single_left (0, 0) (fun ik ↦ ev (opP ik))
        (fun ik h0 ↦ by
          simp only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, opP,
            TensorDialgebra.mapLeftMulRightDeriv_tmul, d', h0, ↓reduceIte, ZeroMemClass.coe_zero,
            LinearMap.zero_apply, TensorDialgebra.zero_tmul])
        (hasFiniteSupport_tmul_of (hd'₀_supp p))).trans ?_
      refine finsum_congr fun l ↦ ?_
      simp only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, opP,
        TensorDialgebra.mapLeftMulRightDeriv_tmul, d', ite_true]

private lemma mem_derivationLieAlgebra_of_tmul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {d : Module.End k (BipolyDialg k A)}
    (hv : ∀ p₁ a₁ p₂ a₂,
      d (TensorDialgebra.tmul (p₁ * p₂) (a₁ * a₂)) =
        DialgebraRing.vdash (d (TensorDialgebra.tmul p₁ a₁)) (TensorDialgebra.tmul p₂ a₂) +
          DialgebraRing.vdash (TensorDialgebra.tmul p₁ a₁) (d (TensorDialgebra.tmul p₂ a₂)))
    (hd : ∀ p₁ a₁ p₂ a₂,
      d (TensorDialgebra.tmul (p₂ * p₁) (a₁ * a₂)) =
        DialgebraRing.dashv (d (TensorDialgebra.tmul p₁ a₁)) (TensorDialgebra.tmul p₂ a₂) +
          DialgebraRing.dashv (TensorDialgebra.tmul p₁ a₁) (d (TensorDialgebra.tmul p₂ a₂))) :
    d ∈ Dialgebra.derivationLieAlgebra k (BipolyDialg k A) := by
  rw [Dialgebra.mem_derivationLieAlgebra]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · induction x using TensorDialgebra.induction_on with
    | tmul p₁ a₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ a₂ => exact hv p₁ a₁ p₂ a₂
      | add y₁ y₂ hy₁ hy₂ => simp only [DialgebraRing.vdash_add, map_add, hy₁, hy₂]; abel
    | add x₁ x₂ hx₁ hx₂ => simp only [DialgebraRing.add_vdash, map_add, hx₁, hx₂]; abel
  · induction x using TensorDialgebra.induction_on with
    | tmul p₁ a₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ a₂ => exact hd p₁ a₁ p₂ a₂
      | add y₁ y₂ hy₁ hy₂ => simp only [DialgebraRing.dashv_add, map_add, hy₁, hy₂]; abel
    | add x₁ x₂ hx₁ hx₂ => simp only [DialgebraRing.add_dashv, map_add, hx₁, hx₂]; abel

/-- For any `k`-derivation `δ` of `BipolyPerm k` and unital associative `k`-algebra `A`,
`δ ⊗ id_A` belongs to `Dialgebra.derivationLieAlgebra k (BipolyDialg k A)`. -/
theorem mapLeftIdDeriv_mem {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (δ : TauCeti.derivationLieAlgebra k (BipolyPerm k)) :
    TensorDialgebra.map (δ : Module.End k (BipolyPerm k)) (LinearMap.id : A →ₗ[k] A) ∈
      Dialgebra.derivationLieAlgebra k (BipolyDialg k A) :=
  mem_derivationLieAlgebra_of_tmul
    (fun p₁ a₁ p₂ a₂ ↦ by
      simp only [TensorDialgebra.map_tmul, LinearMap.id_apply,
        TauCeti.derivationLieAlgebra.leibniz, TensorDialgebra.add_tmul,
        TensorDialgebra.tmul_vdash_tmul])
    (fun p₁ a₁ p₂ a₂ ↦ by
      simp only [TensorDialgebra.map_tmul, LinearMap.id_apply,
        TauCeti.derivationLieAlgebra.leibniz, TensorDialgebra.add_tmul,
        TensorDialgebra.tmul_dashv_tmul]
      abel)

/-- Tensor lift `δ ⊗ id_A` of any derivation `δ` of `BipolyPerm k` and the identity on a
unital associative `k`-algebra `A` as a dialgebra derivation of `BipolyDialg k A`. -/
def mapLeftIdDeriv {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (δ : TauCeti.derivationLieAlgebra k (BipolyPerm k)) :
    Dialgebra.derivationLieAlgebra k (BipolyDialg k A) :=
  ⟨TensorDialgebra.map (δ : Module.End k (BipolyPerm k)) (LinearMap.id : A →ₗ[k] A),
    mapLeftIdDeriv_mem δ⟩

/-- Evaluation of `mapLeftIdDeriv` on pure tensors. -/
@[simp, grind =]
theorem mapLeftIdDeriv_tmul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (δ : TauCeti.derivationLieAlgebra k (BipolyPerm k)) (p : BipolyPerm k) (a : A) :
    (mapLeftIdDeriv (A := A) δ : Module.End k (BipolyDialg k A)) (TensorDialgebra.tmul p a) =
      TensorDialgebra.tmul ((δ : Module.End k (BipolyPerm k)) p) a :=
  rfl

/-- Explicit dialgebra derivation of `BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)` combining the
inner-algebra lift `(1 ⊗ₜ X) ⊗ ad E₀₁` with `(id ⊗ d/dX) ⊗ id`. -/
def witnessMatDeriv :
    Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  TensorDialgebra.mapMulLeftDeriv
      (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
      (TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) +
    mapLeftIdDeriv
      ⟨PermPolynomial.ratTensorDeriv, PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra⟩

/-- Evaluation of `witnessMatDeriv` on pure tensors `(P ⊗ₜ f) ⊗ a`. -/
@[simp, grind =]
theorem witnessMatDeriv_tmul (P f : ℚ[X]) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (witnessMatDeriv : Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
      TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] (Polynomial.X * f))
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * a -
            a * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) +
        TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] (Polynomial.derivative f))
          a := by
  change ((TensorDialgebra.mapMulLeftDeriv
      (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
      (TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) :
      Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) +
      (mapLeftIdDeriv (A := Matrix (Fin 2) (Fin 2) ℚ)
        ⟨PermPolynomial.ratTensorDeriv, PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra⟩ :
        Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)))) _ = _
  rw [LinearMap.add_apply, TensorDialgebra.mapMulLeftDeriv_tmul, mapLeftIdDeriv_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul,
    TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  congr 1

private lemma tmul_sum_right {k A ι : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (s : Finset ι) (f : ι → BipolyPerm k) (a : A) :
    TensorDialgebra.tmul (R := k) (∑ i ∈ s, f i) a =
      ∑ i ∈ s, TensorDialgebra.tmul (R := k) (f i) a := by
  let g : BipolyPerm k →+ BipolyDialg k A :=
    (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
      (TensorProduct.mk k (BipolyPerm k) A).flip a).toAddMonoidHom
  exact map_sum g f s

private lemma witness_fiber_zero {A I J : Type*} [Ring A] [Algebra ℚ A] [Finite I]
    [DecidableEq I] (u : Module.Basis I ℚ A) (s₂ : Finset (J × I))
    (d' : J × I → TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ))
    (hs₂ : ∀ ik ∉ s₂, d' ik = 0)
    (hsum : (∑ᶠ ik : J × I, TensorDialgebra.tmul (R := ℚ)
        ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2)) = 0)
    (l : I) :
    ∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l),
      (d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ) = 0 := by
  have : Fintype I := Fintype.ofFinite I
  have hsupp : Function.support (fun ik : J × I ↦ TensorDialgebra.tmul (R := ℚ)
      ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2)) ⊆ (s₂ : Set (J × I)) := by
    intro ik hik
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hik ⊢
    by_contra hmem
    apply hik
    simp only [hs₂ ik hmem, ZeroMemClass.coe_zero, LinearMap.zero_apply, TensorDialgebra.zero_tmul]
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
  have hfib : (∑ l' : I, TensorDialgebra.tmul (R := ℚ)
      (∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l'),
        (d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u l')) = 0 := by
    rw [← hsum]
    calc
      ∑ l' : I, TensorDialgebra.tmul (R := ℚ)
          (∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l'),
            (d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u l')
        = ∑ l' : I, ∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l'),
            TensorDialgebra.tmul (R := ℚ)
              ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2) := by
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          rw [tmul_sum_right]
          refine Finset.sum_congr rfl fun ik hik ↦ ?_
          rw [(Finset.mem_filter.mp hik).2]
      _ = ∑ ik ∈ s₂, TensorDialgebra.tmul (R := ℚ)
            ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hcoord := congrArg (TensorDialgebra.coordRight u l) hfib
  rw [map_zero, map_sum] at hcoord
  simpa only [TensorDialgebra.coordRight_tmul, u.repr_self, Finsupp.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord

private lemma witness_finsum_right_vanish {A I J : Type*} [Ring A] [Algebra ℚ A] [Finite I]
    (u : Module.Basis I ℚ A) (s₂ : Finset (J × I))
    (d' : J × I → TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ))
    (hs₂ : ∀ ik ∉ s₂, d' ik = 0)
    (hsum : (∑ᶠ ik : J × I, TensorDialgebra.tmul (R := ℚ)
        ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2)) = 0)
    (a : A) :
    (∑ᶠ ik : J × I,
      TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2)
        (TensorDialgebra.tmul (bipolyOne ℚ) a)) = 0 := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hsupp : Function.support (fun ik : J × I ↦
      TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2)
        (TensorDialgebra.tmul (bipolyOne ℚ) a)) ⊆ (s₂ : Set (J × I)) := by
    intro ik hik
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hik ⊢
    by_contra hmem
    apply hik
    simp only [TensorDialgebra.mapLeftMulRightDeriv_tmul, hs₂ ik hmem, ZeroMemClass.coe_zero,
      LinearMap.zero_apply, TensorDialgebra.zero_tmul]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [TensorDialgebra.mapLeftMulRightDeriv_tmul]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := Prod.snd)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hmove :
      (∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l),
        TensorDialgebra.tmul (R := ℚ) ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
          (a * u ik.2)) =
      TensorDialgebra.tmul (R := ℚ)
        (∑ ik ∈ s₂.filter (fun ik : J × I ↦ ik.2 = l),
          (d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
        (a * u l) := by
    rw [tmul_sum_right]
    refine Finset.sum_congr rfl fun ik hik ↦ ?_
    rw [(Finset.mem_filter.mp hik).2]
  rw [hmove, witness_fiber_zero u s₂ d' hs₂ hsum l, TensorDialgebra.zero_tmul]

/-- Joint non-vacuity intended-domain witness over `k = ℚ` and `A = Matrix (Fin 2) (Fin 2) ℚ`:
`witnessMatDeriv` is nonzero, decomposes via `der_decomp_finiteDimensional`, and has both
nontrivial associative-algebra derivation part `D` and nontrivial perm-algebra derivation part
`d'`. -/
theorem witness_derivation_matrix_two :
    witnessMatDeriv ≠ 0 ∧
    ∃ (D : ℕ × (Fin 2 × Fin 2) →
        TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (d' : (ℕ × ℕ) × (Fin 2 × Fin 2) → TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ))
      (s₁ : Finset (ℕ × (Fin 2 × Fin 2))) (s₂ : Finset ((ℕ × ℕ) × (Fin 2 × Fin 2))),
      (∀ jk ∉ s₁, D jk = 0) ∧
      (∀ ik ∉ s₂, d' ik = 0) ∧
      (∃ jk, D jk ≠ 0) ∧
      (∃ ik, d' ik ≠ 0) ∧
      (witnessMatDeriv :
          Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) =
        (∑ᶠ jk : ℕ × (Fin 2 × Fin 2),
          (TensorDialgebra.mapMulLeftDeriv
            (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ jk.1) :
              BipolyPerm ℚ)
            (D jk) :
            Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)))) +
        (∑ᶠ ik : (ℕ × ℕ) × (Fin 2 × Fin 2),
          TensorDialgebra.mapLeftMulRightDeriv (d' ik)
            (Matrix.stdBasis ℚ (Fin 2) (Fin 2) ik.2)) := by
  let A := Matrix (Fin 2) (Fin 2) ℚ
  let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  let B := TensorDialgebra.basis (bipolyBasis ℚ) u
  have hE₀₁_ne :
      TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ≠ 0 := by
    have hB : B ((0, 1), (0, 1)) =
        TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) := by
      simp only [B, TensorDialgebra.basis_apply, bipolyBasis_apply, pow_zero, pow_one, u,
        Matrix.stdBasis_eq_single]
    rw [← hB]
    exact B.ne_zero ((0, 1), (0, 1))
  have h1_ne : TensorDialgebra.tmul (R := ℚ) (bipolyOne ℚ) (1 : A) ≠ 0 := by
    intro hzero
    have hcoord := congrArg (TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, 0)) hzero
    rw [TensorDialgebra.coordLeft_tmul, ← bipolyBasis_zero_zero ℚ, (bipolyBasis ℚ).repr_self,
      Finsupp.single_eq_same, one_smul, map_zero] at hcoord
    exact one_ne_zero hcoord
  have hw_e11 :
      (witnessMatDeriv : Module.End ℚ (BipolyDialg ℚ A))
          (TensorDialgebra.tmul (bipolyOne ℚ) (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ))) =
        TensorDialgebra.tmul
          (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) := by
    rw [bipolyOne_def, witnessMatDeriv_tmul, Polynomial.derivative_one, TensorProduct.tmul_zero,
      TensorDialgebra.zero_tmul, add_zero, mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      sub_zero, mul_one]
  have hw_x1 :
      (witnessMatDeriv : Module.End ℚ (BipolyDialg ℚ A))
          (TensorDialgebra.tmul
            (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ)
            (1 : A)) =
        TensorDialgebra.tmul (bipolyOne ℚ) (1 : A) := by
    rw [witnessMatDeriv_tmul, mul_one, one_mul, sub_self, TensorDialgebra.tmul_zero, zero_add,
      Polynomial.derivative_X, bipolyOne_def]
  have hw_one :
      (witnessMatDeriv : Module.End ℚ (BipolyDialg ℚ A))
          (TensorDialgebra.tmul (bipolyOne ℚ) (1 : A)) = 0 := by
    rw [bipolyOne_def, witnessMatDeriv_tmul, mul_one, mul_one, one_mul, sub_self,
      TensorDialgebra.tmul_zero, zero_add, Polynomial.derivative_one, TensorProduct.tmul_zero,
      TensorDialgebra.zero_tmul]
  have hw_ne : witnessMatDeriv ≠ 0 := by
    intro h0
    apply hE₀₁_ne
    rw [← hw_e11, h0]
    rfl
  obtain ⟨D, d', s₁, s₂, hs₁, hs₂, hdecomp⟩ := der_decomp_finiteDimensional u witnessMatDeriv
  have hOpA_supp := hasFiniteSupport_mapMulLeftDeriv_of_subset s₁ D hs₁
  have hOpP_supp := hasFiniteSupport_mapLeftMulRightDeriv_of_subset u s₂ d' hs₂
  have h_eval (z : BipolyDialg ℚ A) :
      (witnessMatDeriv : Module.End ℚ (BipolyDialg ℚ A)) z =
        (∑ᶠ jk : ℕ × (Fin 2 × Fin 2),
          (TensorDialgebra.mapMulLeftDeriv
            (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ jk.1) :
              BipolyPerm ℚ)
            (D jk) :
            Module.End ℚ (BipolyDialg ℚ A)) z) +
        (∑ᶠ ik : (ℕ × ℕ) × (Fin 2 × Fin 2),
          TensorDialgebra.mapLeftMulRightDeriv (d' ik) (u ik.2) z) := by
    let ev : Module.End ℚ (BipolyDialg ℚ A) →+ BipolyDialg ℚ A :=
      (LinearMap.applyₗ (R := ℚ) z).toAddMonoidHom
    have h0 := congrArg ev hdecomp
    simpa only [ev, LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, map_add,
      ev.map_finsum hOpA_supp, ev.map_finsum hOpP_supp] using h0
  have hD_one (p : BipolyPerm ℚ) :
      (∑ᶠ jk : ℕ × (Fin 2 × Fin 2),
        (TensorDialgebra.mapMulLeftDeriv
          (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ jk.1) :
            BipolyPerm ℚ)
          (D jk) :
          Module.End ℚ (BipolyDialg ℚ A)) (TensorDialgebra.tmul p (1 : A))) = 0 := by
    suffices h : ∀ jk : ℕ × (Fin 2 × Fin 2),
        (TensorDialgebra.mapMulLeftDeriv
          (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ jk.1) :
            BipolyPerm ℚ)
          (D jk) :
          Module.End ℚ (BipolyDialg ℚ A)) (TensorDialgebra.tmul p (1 : A)) = 0 by
      simp only [h, finsum_zero]
    intro jk
    simp only [TensorDialgebra.mapMulLeftDeriv_tmul,
      TauCeti.derivationLieAlgebra.apply_one_eq_zero, TensorDialgebra.tmul_zero]
  have hd'_one_sum :
      (∑ᶠ ik : (ℕ × ℕ) × (Fin 2 × Fin 2),
        TensorDialgebra.tmul (R := ℚ)
          ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (u ik.2)) = 0 := by
    have h := h_eval (TensorDialgebra.tmul (bipolyOne ℚ) (1 : A))
    rw [hw_one, hD_one, zero_add] at h
    simpa only [TensorDialgebra.mapLeftMulRightDeriv_tmul, one_mul] using h.symm
  have hd'_e11_vanish := witness_finsum_right_vanish u s₂ d' hs₂ hd'_one_sum
    (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ))
  have hD_nontriv : ∃ jk, D jk ≠ 0 := by
    by_contra hD_all
    push Not at hD_all
    have h := h_eval (TensorDialgebra.tmul (bipolyOne ℚ)
      (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
    simp only [hD_all, ZeroMemClass.coe_zero, TensorDialgebra.mapMulLeftDeriv_tmul,
      LinearMap.zero_apply, TensorDialgebra.tmul_zero, finsum_zero, hd'_e11_vanish, add_zero,
      hw_e11] at h
    exact hE₀₁_ne h
  have hd'_nontriv : ∃ ik, d' ik ≠ 0 := by
    by_contra hd'_all
    push Not at hd'_all
    have h := h_eval (TensorDialgebra.tmul
      (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X : BipolyPerm ℚ) (1 : A))
    simp only [hD_one, hd'_all, ZeroMemClass.coe_zero, TensorDialgebra.mapLeftMulRightDeriv_tmul,
      LinearMap.zero_apply, TensorDialgebra.zero_tmul, finsum_zero, add_zero, hw_x1] at h
    exact h1_ne h
  exact ⟨hw_ne, D, d', s₁, s₂, hs₁, hs₂, hD_nontriv, hd'_nontriv, hdecomp⟩

end Decomp

end

end Papers.arxiv_2510_23613
