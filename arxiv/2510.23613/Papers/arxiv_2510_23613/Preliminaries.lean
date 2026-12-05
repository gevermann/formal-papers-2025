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

/-!
# Preliminaries on Perm Algebras, Dialgebras, and Tensor Derivations

Formalization of the preliminary algebraic structures for the study of derivations and
diderivations of tensor product dialgebras built from left perm algebras and associative algebras:
left and right permutative identities, the polynomial left perm algebra
`PermAlgebra.PermPolynomial k`, associative dialgebras (`DialgebraRing`, `DialgebraModule`),
the Kolesnikov--Pozhidaev tensor product dialgebra `Dialgebra.TensorDialgebra k P A`, dialgebra
derivations and inner derivations (`Dialgebra.derivationLieAlgebra`, `Dialgebra.ad`),
diderivations and inner diderivations (`Dialgebra.diderivationSubmodule`, `Dialgebra.Ad`), the
Lie module action of derivations on diderivations, the coincidence theorem when `⊢ = ⊣`, left and
right derivations of perm algebras, and a concrete noncommutative witness on
`Dialgebra.TensorDialgebra ℚ (PermAlgebra.PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)`.

## Main declarations

- **Left and right perm algebras**: `leftPerm_iff`,
  `leftPerm_iff_mul_left_comm`, `rightPerm_iff`,
  `rightPerm_iff_mul_right_comm`, `example_P0_mul`,
  `example_P0_isLeftPerm`, `example_P0_not_comm`,
  `example_P0_not_isRightPerm`.
- **Dialgebra axioms and KP tensor dialgebra**: `dialgebra_axiom_D3`,
  `dialgebra_axiom_D4`, `dialgebra_axiom_D5`,
  `kp_tensor_vdash`, `kp_tensor_dashv`, `kp_tensor_diassociative`.
- **Derivations, diderivations, Lie action, coincidence, and perm derivations**:
  `innerDerivation_mem`, `innerDerivation_apply`,
  `innerDiderivation_mem`, `innerDiderivation_apply`,
  `diderivation_lie_mem`, `diderivation_lieModule`,
  `diderivation_lie_bracket_apply`,
  `remark_vdash_eq_dashv_coincidence`,
  `remark_assoc_coincidence`,
  `left_right_deriv_submodules`,
  `witness_matrix_dialgebra`.

## Source correspondence

From `On_Derivations_of_Tensor_Products.tex` (`arXiv:2510.23613`,
Section 1 `\label{sec:preliminaries}`, lines 144–277):

- **Section 1.1 (Left and Right Perm Algebras)**:
  - `\label{rightperm}` (`(x ∘ y) ∘ z = (y ∘ x) ∘ z`): `PermAlgebra.IsLeftPerm`,
    `leftPerm_iff`, `leftPerm_iff_mul_left_comm`.
  - `\label{leftperm}` (`x ∘ (y ∘ z) = x ∘ (z ∘ y)`): `PermAlgebra.IsRightPerm`,
    `rightPerm_iff`, `rightPerm_iff_mul_right_comm`.
  - `\label{Example P_0}` (Example 1.1, `(k[x], ∘)` with `P ∘ Q = P(0) Q`):
    `PermAlgebra.PermPolynomial`, `example_P0_mul`,
    `example_P0_isLeftPerm`, `example_P0_not_comm`,
    `example_P0_not_isRightPerm`.
- **Section 1.2 (The Dialgebra Variety and KP-algorithm)**:
  - `\label{D3}`, `\label{D5}`: `DialgebraRing`, `DialgebraModule`,
    `dialgebra_axiom_D3`, `dialgebra_axiom_D4`,
    `dialgebra_axiom_D5`.
  - KP tensor dialgebra construction (`P ⊗ A` with `⊢` and `⊣`):
    `Dialgebra.TensorDialgebra`, `kp_tensor_vdash`,
    `kp_tensor_dashv`, `kp_tensor_diassociative`.
- **Section 1.3 (Derivations and Diderivations on Dialgebras)**:
  - Derivations `Der(D)` and inner derivations `ad_a = R_a^⊣ - L_a^⊢`:
    `Dialgebra.derivationLieAlgebra`, `Dialgebra.ad`,
    `innerDerivation_mem`, `innerDerivation_apply`.
  - Diderivations `Dider(D)` and inner diderivations `Ad_a = R_a^⊢ - L_a^⊣`:
    `Dialgebra.diderivationSubmodule`, `Dialgebra.Ad`,
    `innerDiderivation_mem`, `innerDiderivation_apply`.
  - Lie action `d • δ = [d, δ]` of `Der(D)` on `Dider(D)`:
    `diderivation_lie_mem`, `diderivation_lieModule`,
    `diderivation_lie_bracket_apply`.
  - Remark 1.2 (`⊢ = ⊣` associative coincidence):
    `remark_vdash_eq_dashv_coincidence`,
    `remark_assoc_coincidence`
    (alongside `Dialgebra.derivationLieAlgebraAssocEquiv` and
    `Dialgebra.diderivationSubmoduleAssocEquiv`).
  - Definition 1.3 and Remark 1.4 (`LDer(P)` and `RDer(P)` subspaces of `End(P)`):
    `PermAlgebra.leftDerivationSubmodule`, `PermAlgebra.rightDerivationSubmodule`,
    `left_right_deriv_submodules`.
  - Intended-domain noncommutative witness: `witness_matrix_dialgebra`.

## Formalization Notes

In `On_Derivations_of_Tensor_Products.tex`, the equation labels
`\label{rightperm}` (line 151) and `\label{leftperm}` (line 157) are swapped relative to the
surrounding definitions, and Example 1.1 (line 169) cites `\eqref{leftperm}` where the left
permutative identity `(x ∘ y) ∘ z = (y ∘ x) ∘ z` (`\eqref{rightperm}`) is used. No mathematical
errors occur in the Section 1 statements formalized here.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2510_23613

open PermAlgebra
open Dialgebra (TensorDialgebra)

/-! ### 1.1 Left and Right Perm Algebras -/

section PermAlgebras

/-- A multiplicative magma satisfies `IsLeftPerm` if and only if `(x * y) * z = (y * x) * z`
for all `x, y, z`. -/
theorem leftPerm_iff {P : Type*} [Mul P] :
    IsLeftPerm P ↔ ∀ x y z : P, (x * y) * z = (y * x) * z :=
  isLeftPerm_iff

/-- In an associative magma (semigroup), `IsLeftPerm` is equivalent to left commutation
`x * (y * z) = y * (x * z)` for all `x, y, z`. -/
theorem leftPerm_iff_mul_left_comm {P : Type*} [Semigroup P] :
    IsLeftPerm P ↔ ∀ x y z : P, x * (y * z) = y * (x * z) := by
  refine ⟨fun _ x y z ↦ IsLeftPerm.mul_left_comm x y z, fun h ↦ ?_⟩
  refine isLeftPerm_iff.mpr fun x y z ↦ ?_
  rw [mul_assoc, h x y z, ← mul_assoc]

/-- A multiplicative magma satisfies `IsRightPerm` if and only if `x * (y * z) = x * (z * y)`
for all `x, y, z`. -/
theorem rightPerm_iff {P : Type*} [Mul P] :
    IsRightPerm P ↔ ∀ x y z : P, x * (y * z) = x * (z * y) :=
  isRightPerm_iff

/-- In an associative magma (semigroup), `IsRightPerm` is equivalent to right commutation
`(x * y) * z = (x * z) * y` for all `x, y, z`. -/
theorem rightPerm_iff_mul_right_comm {P : Type*} [Semigroup P] :
    IsRightPerm P ↔ ∀ x y z : P, (x * y) * z = (x * z) * y := by
  refine ⟨fun _ x y z ↦ IsRightPerm.mul_right_comm x y z, fun h ↦ ?_⟩
  refine isRightPerm_iff.mpr fun x y z ↦ ?_
  rw [← mul_assoc, h x y z, mul_assoc]

/-- Explicit multiplication rule on the polynomial perm algebra `PermPolynomial k`:
`ofPoly p * ofPoly q = ofPoly (p.eval 0 • q)`. -/
theorem example_P0_mul {k : Type*} [CommRing k] (p q : k[X]) :
    PermPolynomial.ofPoly p * PermPolynomial.ofPoly q =
      PermPolynomial.ofPoly (p.eval 0 • q) :=
  PermPolynomial.ofPoly_mul_ofPoly p q

/-- The associative algebra `PermPolynomial k` with multiplication `p * q = p(0) • q` satisfies
the left permutative identity. -/
theorem example_P0_isLeftPerm (k : Type*) [CommRing k] :
    IsLeftPerm (PermPolynomial k) :=
  inferInstance

/-- Over any nontrivial commutative ring `k`, `PermPolynomial k` is noncommutative:
`ofPoly 1 * ofPoly X = ofPoly X ≠ 0 = ofPoly X * ofPoly 1`. -/
theorem example_P0_not_comm {k : Type*} [CommRing k] [Nontrivial k] :
    ¬ ∀ p q : PermPolynomial k, p * q = q * p := by
  intro h
  have h1 := h (PermPolynomial.ofPoly (1 : k[X])) (PermPolynomial.ofPoly Polynomial.X)
  rw [PermPolynomial.ofPoly_one_mul, PermPolynomial.ofPoly_X_mul] at h1
  exact Polynomial.X_ne_zero (congrArg PermPolynomial.ofPoly.symm h1)

/-- Over any nontrivial commutative ring `k`, `PermPolynomial k` is not a right perm algebra. -/
theorem example_P0_not_isRightPerm {k : Type*} [CommRing k] [Nontrivial k] :
    ¬ IsRightPerm (PermPolynomial k) := by
  intro h
  have h1 := h.mul_right_perm (PermPolynomial.ofPoly (1 : k[X]))
    (PermPolynomial.ofPoly Polynomial.X) (PermPolynomial.ofPoly (1 : k[X]))
  rw [PermPolynomial.ofPoly_X_mul, mul_zero, PermPolynomial.ofPoly_one_mul,
    PermPolynomial.ofPoly_one_mul] at h1
  exact Polynomial.X_ne_zero (congrArg PermPolynomial.ofPoly.symm h1.symm)

end PermAlgebras

/-! ### 1.2 The Dialgebra Variety and KP Tensor Construction -/

section Dialgebras

/-- Third Loday dialgebra compatibility axiom: `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)`. -/
theorem dialgebra_axiom_D3 {D : Type*} [DiassociativeRing D] (x y z : D) :
    DialgebraRing.dashv x (DialgebraRing.dashv y z) =
      DialgebraRing.dashv x (DialgebraRing.vdash y z) :=
  DiassociativeRing.dashv_dashv_eq_dashv_vdash' x y z

/-- Fourth Loday dialgebra compatibility axiom: `(x ⊣ y) ⊢ z = (x ⊢ y) ⊢ z`. -/
theorem dialgebra_axiom_D4 {D : Type*} [DiassociativeRing D] (x y z : D) :
    DialgebraRing.vdash (DialgebraRing.dashv x y) z =
      DialgebraRing.vdash (DialgebraRing.vdash x y) z :=
  (DiassociativeRing.vdash_vdash_eq_dashv_vdash' x y z).symm

/-- Fifth Loday dialgebra compatibility axiom: `x ⊢ (y ⊣ z) = (x ⊢ y) ⊣ z`. -/
theorem dialgebra_axiom_D5 {D : Type*} [DiassociativeRing D] (x y z : D) :
    DialgebraRing.vdash x (DialgebraRing.dashv y z) =
      DialgebraRing.dashv (DialgebraRing.vdash x y) z :=
  (DiassociativeRing.vdash_dashv x y z).symm

/-- Left-pointing product `⊢` on pure tensors in the KP tensor product dialgebra
`TensorDialgebra k P A`: `(p ⊗ a) ⊢ (q ⊗ b) = (p * q) ⊗ (a * b)`. -/
theorem kp_tensor_vdash {k P A : Type*} [CommRing k]
    [NonUnitalNonAssocRing P] [Module k P] [IsScalarTower k P P] [SMulCommClass k P P]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p q : P) (a b : A) :
    DialgebraRing.vdash (TensorDialgebra.tmul (R := k) p a) (TensorDialgebra.tmul q b) =
      TensorDialgebra.tmul (p * q) (a * b) :=
  TensorDialgebra.tmul_vdash_tmul p q a b

/-- Right-pointing product `⊣` on pure tensors in the KP tensor product dialgebra
`TensorDialgebra k P A`: `(p ⊗ a) ⊣ (q ⊗ b) = (q * p) ⊗ (a * b)`. -/
theorem kp_tensor_dashv {k P A : Type*} [CommRing k]
    [NonUnitalNonAssocRing P] [Module k P] [IsScalarTower k P P] [SMulCommClass k P P]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p q : P) (a b : A) :
    DialgebraRing.dashv (TensorDialgebra.tmul (R := k) p a) (TensorDialgebra.tmul q b) =
      TensorDialgebra.tmul (q * p) (a * b) :=
  TensorDialgebra.tmul_dashv_tmul p q a b

/-- For an associative left perm algebra `P` and an associative non-unital algebra `A`, the KP
tensor product `TensorDialgebra k P A` satisfies Loday's five diassociative axioms. -/
theorem kp_tensor_diassociative {k P A : Type*} [CommRing k]
    [NonUnitalRing P] [Module k P] [IsScalarTower k P P] [SMulCommClass k P P] [IsLeftPerm P]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (x y z : TensorDialgebra k P A) :
    DialgebraRing.dashv (DialgebraRing.dashv x y) z =
      DialgebraRing.dashv x (DialgebraRing.dashv y z) ∧
    DialgebraRing.dashv x (DialgebraRing.dashv y z) =
      DialgebraRing.dashv x (DialgebraRing.vdash y z) ∧
    DialgebraRing.vdash x (DialgebraRing.dashv y z) =
      DialgebraRing.dashv (DialgebraRing.vdash x y) z ∧
    DialgebraRing.vdash (DialgebraRing.dashv x y) z =
      DialgebraRing.vdash (DialgebraRing.vdash x y) z ∧
    DialgebraRing.vdash (DialgebraRing.vdash x y) z =
      DialgebraRing.vdash x (DialgebraRing.vdash y z) :=
  ⟨DiassociativeRing.dashv_assoc x y z,
   DiassociativeRing.dashv_dashv_eq_dashv_vdash' x y z,
   (DiassociativeRing.vdash_dashv x y z).symm,
   (DiassociativeRing.vdash_vdash_eq_dashv_vdash' x y z).symm,
   DiassociativeRing.vdash_assoc x y z⟩

end Dialgebras

/-! ### 1.3 Derivations, Diderivations, Inner Operators, and Perm Derivations -/

section DerivationsAndDiderivations

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For every `a : D`, the operator `R_a^⊣ - L_a^⊢` (`b ↦ b ⊣ a - a ⊢ b`) belongs to the
derivation Lie algebra `Dialgebra.derivationLieAlgebra k D`. -/
theorem innerDerivation_mem {k D : Type*} [CommRing k] [DiassociativeRing D] [DialgebraModule k D]
    (a : D) :
    DialgebraModule.dashvRight k a - DialgebraModule.vdashLeft k a ∈
      Dialgebra.derivationLieAlgebra k D :=
  Dialgebra.ad_mem_derivationLieAlgebra k a

/-- Pointwise evaluation of the inner derivation `Dialgebra.ad k a`:
`(Dialgebra.ad k a) b = b ⊣ a - a ⊢ b`. -/
theorem innerDerivation_apply {k D : Type*} [CommRing k] [DiassociativeRing D]
    [DialgebraModule k D] (a b : D) :
    (Dialgebra.ad k a : Module.End k D) b =
      DialgebraRing.dashv b a - DialgebraRing.vdash a b :=
  Dialgebra.ad_apply k a b

/-- For every `a : D`, the operator `R_a^⊢ - L_a^⊣` (`b ↦ b ⊢ a - a ⊣ b`) belongs to the
diderivation submodule `Dialgebra.diderivationSubmodule k D`. -/
theorem innerDiderivation_mem {k D : Type*} [CommRing k] [DiassociativeRing D]
    [DialgebraModule k D] (a : D) :
    DialgebraModule.vdashRight k a - DialgebraModule.dashvLeft k a ∈
      Dialgebra.diderivationSubmodule k D :=
  Dialgebra.Ad_mem_diderivationSubmodule k a

/-- Pointwise evaluation of the inner diderivation `Dialgebra.Ad k a`:
`(Dialgebra.Ad k a) b = b ⊢ a - a ⊣ b`. -/
theorem innerDiderivation_apply {k D : Type*} [CommRing k] [DiassociativeRing D]
    [DialgebraModule k D] (a b : D) :
    (Dialgebra.Ad k a : Module.End k D) b =
      DialgebraRing.vdash b a - DialgebraRing.dashv a b :=
  Dialgebra.Ad_apply k a b

/-- The commutator `[d, δ]` of a dialgebra derivation `d` and a diderivation `δ` in `Module.End k D`
is again a diderivation. -/
theorem diderivation_lie_mem {k D : Type*} [CommRing k] [DialgebraRing D] [DialgebraModule k D]
    (d : Dialgebra.derivationLieAlgebra k D) (δ : Dialgebra.diderivationSubmodule k D) :
    ⁅(d : Module.End k D), (δ : Module.End k D)⁆ ∈ Dialgebra.diderivationSubmodule k D :=
  Dialgebra.lie_mem_diderivationSubmodule d δ

/-- The commutator bracket `⁅d, δ⁆` equips `Dialgebra.diderivationSubmodule k D` with the
structure of a `LieModule k` over `Dialgebra.derivationLieAlgebra k D`. -/
theorem diderivation_lieModule (k D : Type*) [CommRing k] [DialgebraRing D]
    [DialgebraModule k D] :
    LieModule k (Dialgebra.derivationLieAlgebra k D) (Dialgebra.diderivationSubmodule k D) :=
  inferInstance

/-- Pointwise evaluation of the Lie action `⁅d, δ⁆` of a derivation on a diderivation:
`⁅d, δ⁆ x = d (δ x) - δ (d x)`. -/
theorem diderivation_lie_bracket_apply {k D : Type*} [CommRing k] [DialgebraRing D]
    [DialgebraModule k D]
    (d : Dialgebra.derivationLieAlgebra k D) (δ : Dialgebra.diderivationSubmodule k D) (x : D) :
    ((⁅d, δ⁆ : Dialgebra.diderivationSubmodule k D) : Module.End k D) x =
      (d : Module.End k D) ((δ : Module.End k D) x) -
        (δ : Module.End k D) ((d : Module.End k D) x) :=
  Dialgebra.diderivationSubmodule.bracket_apply d δ x

/-- When `⊢ = ⊣` identically on a dialgebra `D`, the underlying `k`-submodule of derivations
coincides with the submodule of diderivations. -/
theorem remark_vdash_eq_dashv_coincidence {k D : Type*} [CommRing k] [DialgebraRing D]
    [DialgebraModule k D]
    (h : ∀ x y : D, DialgebraRing.vdash x y = DialgebraRing.dashv x y) :
    (Dialgebra.derivationLieAlgebra k D : Submodule k (Module.End k D)) =
      Dialgebra.diderivationSubmodule k D :=
  Dialgebra.derivationLieAlgebra_toSubmodule_eq_diderivationSubmodule k h

/-- On the degenerate associative dialgebra `AssocAsDialgebra A`, `⊢ = ⊣` identically, dialgebra
derivations and diderivations coincide as `k`-submodules of `Module.End k (AssocAsDialgebra A)`,
and conjugation by `AssocAsDialgebra.ofLinearEquiv k` identifies both with
`TauCeti.derivationLieAlgebra k A`. -/
theorem remark_assoc_coincidence (k A : Type*) [CommRing k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] :
    (∀ x y : AssocAsDialgebra A, DialgebraRing.vdash x y = DialgebraRing.dashv x y) ∧
    (Dialgebra.derivationLieAlgebra k (AssocAsDialgebra A) :
        Submodule k (Module.End k (AssocAsDialgebra A))) =
      Dialgebra.diderivationSubmodule k (AssocAsDialgebra A) ∧
    (∀ d : Module.End k (AssocAsDialgebra A),
      (d ∈ Dialgebra.derivationLieAlgebra k (AssocAsDialgebra A) ↔
        (AssocAsDialgebra.ofLinearEquiv k).symm.lieConj d ∈ TauCeti.derivationLieAlgebra k A) ∧
      (d ∈ Dialgebra.diderivationSubmodule k (AssocAsDialgebra A) ↔
        (AssocAsDialgebra.ofLinearEquiv k).symm.lieConj d ∈ TauCeti.derivationLieAlgebra k A)) := by
  have hsub := Dialgebra.derivationLieAlgebraAssoc_toSubmodule_eq_diderivationSubmodule k A
  refine ⟨AssocAsDialgebra.vdash_eq_dashv, hsub, fun d ↦ ?_⟩
  have hder : d ∈ Dialgebra.derivationLieAlgebra k (AssocAsDialgebra A) ↔
      (AssocAsDialgebra.ofLinearEquiv k).symm.lieConj d ∈ TauCeti.derivationLieAlgebra k A := by
    rw [Dialgebra.mem_derivationLieAlgebra, TauCeti.mem_derivationLieAlgebra]
    constructor
    · rintro ⟨hv, _⟩ a b
      have hab := hv (AssocAsDialgebra.ofLinearEquiv k a) (AssocAsDialgebra.ofLinearEquiv k b)
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_symm, AssocAsDialgebra.ofLinearEquiv_apply,
        AssocAsDialgebra.ofLinearEquiv_symm_apply]
      exact congrArg AssocAsDialgebra.toInner hab
    · intro h
      suffices ∀ x y : AssocAsDialgebra A,
          d (DialgebraRing.vdash x y) =
            DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) from
        ⟨this, fun x y ↦ by simpa only [AssocAsDialgebra.vdash_eq_dashv] using this x y⟩
      intro x y
      have hxy := h ((AssocAsDialgebra.ofLinearEquiv k).symm x)
        ((AssocAsDialgebra.ofLinearEquiv k).symm y)
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_symm, AssocAsDialgebra.ofLinearEquiv_apply,
        AssocAsDialgebra.ofLinearEquiv_symm_apply, AssocAsDialgebra.of_toInner] at hxy
      exact congrArg AssocAsDialgebra.of hxy
  have hdider : d ∈ Dialgebra.diderivationSubmodule k (AssocAsDialgebra A) ↔
      d ∈ Dialgebra.derivationLieAlgebra k (AssocAsDialgebra A) := by
    rw [← Dialgebra.mem_toSubmodule_derivationLieAlgebra, hsub]
  exact ⟨hder, hdider.trans hder⟩

/-- Left derivations (`δ (x * y) = x * δ y + y * δ x`) and right derivations
(`δ (x * y) = δ x * y + δ y * x`) form `k`-submodules `leftDerivationSubmodule k P` and
`rightDerivationSubmodule k P` of `Module.End k P`. -/
theorem left_right_deriv_submodules (k P : Type*) [CommRing k]
    [NonUnitalNonAssocRing P] [Module k P] [SMulCommClass k P P] [IsScalarTower k P P] :
    ((leftDerivationSubmodule k P : Set (Module.End k P)) =
      {δ | ∀ x y : P, δ (x * y) = x * δ y + y * δ x}) ∧
    ((rightDerivationSubmodule k P : Set (Module.End k P)) =
      {δ | ∀ x y : P, δ (x * y) = δ x * y + δ y * x}) :=
  ⟨leftDerivationSubmodule_def k P, rightDerivationSubmodule_def k P⟩

end DerivationsAndDiderivations

/-! ### 1.4 Concrete Matrix Tensor Dialgebra Witness -/

section Witness

private noncomputable def polyMatrixCoord (i : ℕ) (r c : Fin 2) :
    TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] ℚ :=
  TensorDialgebra.lift
    (LinearMap.mk₂ ℚ
      (fun p M ↦ (PermPolynomial.ofPoly.symm p).coeff i * M r c)
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]))

private theorem polyMatrixCoord_tmul (i : ℕ) (r c : Fin 2)
    (p : ℚ[X]) (M : Matrix (Fin 2) (Fin 2) ℚ) :
    polyMatrixCoord i r c (TensorDialgebra.tmul (PermPolynomial.ofPoly p) M) =
      p.coeff i * M r c := by
  simp [polyMatrixCoord]

private noncomputable def e00 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private noncomputable def e01 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private theorem e00_mul_e00 : e00 * e00 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, Matrix.mul_apply]

private theorem e00_mul_e01 : e00 * e01 = e01 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, Matrix.mul_apply]

private theorem e01_mul_e00 : e01 * e00 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, Matrix.mul_apply]

private theorem tmul_one_e01_ne_zero :
    TensorDialgebra.tmul (R := ℚ) (PermPolynomial.ofPoly (1 : ℚ[X])) e01 ≠ 0 := by
  intro h
  have hc := congrArg (polyMatrixCoord 0 0 1) h
  rw [polyMatrixCoord_tmul, LinearMap.map_zero] at hc
  simp [e01] at hc

private theorem tmul_X_e00_ne_zero :
    TensorDialgebra.tmul (R := ℚ) (PermPolynomial.ofPoly (Polynomial.X : ℚ[X])) e00 ≠ 0 := by
  intro h
  have hc := congrArg (polyMatrixCoord 1 0 0) h
  rw [polyMatrixCoord_tmul, LinearMap.map_zero] at hc
  simp [e00] at hc

/-- The KP tensor dialgebra `TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)`
is nontrivial, noncommutative in both `⊢` and `⊣`, has nonzero inner derivation map `ad`, nonzero
inner diderivation map `Ad`, and distinct operations `⊢ ≠ ⊣`. -/
theorem witness_matrix_dialgebra :
    Nontrivial (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (∃ x y : TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      DialgebraRing.vdash x y ≠ DialgebraRing.vdash y x) ∧
    (∃ x y : TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      DialgebraRing.dashv x y ≠ DialgebraRing.dashv y x) ∧
    (Dialgebra.ad ℚ :
        TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
          Dialgebra.derivationLieAlgebra ℚ
            (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ))) ≠ 0 ∧
    (Dialgebra.Ad ℚ :
        TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
          Dialgebra.diderivationSubmodule ℚ
            (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ))) ≠ 0 ∧
    (DialgebraRing.vdash :
        TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →
        TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →
        TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) ≠
      DialgebraRing.dashv := by
  let p1 : PermPolynomial ℚ := PermPolynomial.ofPoly (1 : ℚ[X])
  let pX : PermPolynomial ℚ := PermPolynomial.ofPoly (Polynomial.X : ℚ[X])
  let u00 : TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
    TensorDialgebra.tmul p1 e00
  let u01 : TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
    TensorDialgebra.tmul p1 e01
  let vX0 : TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
    TensorDialgebra.tmul pX e00
  have hnontriv :
      Nontrivial (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) :=
    nontrivial_iff.mpr ⟨u01, 0, tmul_one_e01_ne_zero⟩
  have hvdash_nc : DialgebraRing.vdash u00 u01 ≠ DialgebraRing.vdash u01 u00 := by
    simp only [u00, u01, p1, TensorDialgebra.tmul_vdash_tmul, PermPolynomial.ofPoly_one_mul,
      e00_mul_e01, e01_mul_e00, TensorDialgebra.tmul_zero]
    exact tmul_one_e01_ne_zero
  have hdashv_nc : DialgebraRing.dashv u00 u01 ≠ DialgebraRing.dashv u01 u00 := by
    simp only [u00, u01, p1, TensorDialgebra.tmul_dashv_tmul, PermPolynomial.ofPoly_one_mul,
      e00_mul_e01, e01_mul_e00, TensorDialgebra.tmul_zero]
    exact tmul_one_e01_ne_zero
  have had : (Dialgebra.ad ℚ :
      TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] _) ≠ 0 := by
    intro h
    have h0 := congrArg
      (fun f ↦ ((f u00 :
        Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ))) u01)) h
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, Dialgebra.ad_apply, u00, u01, p1,
      TensorDialgebra.tmul_dashv_tmul, TensorDialgebra.tmul_vdash_tmul,
      PermPolynomial.ofPoly_one_mul, e01_mul_e00, e00_mul_e01, TensorDialgebra.tmul_zero,
      zero_sub, neg_eq_zero] at h0
    exact tmul_one_e01_ne_zero h0
  have hAd : (Dialgebra.Ad ℚ :
      TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] _) ≠ 0 := by
    intro h
    have h0 := congrArg
      (fun f ↦ ((f u00 :
        Module.End ℚ (TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ))) u01)) h
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, Dialgebra.Ad_apply, u00, u01, p1,
      TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
      PermPolynomial.ofPoly_one_mul, e01_mul_e00, e00_mul_e01, TensorDialgebra.tmul_zero,
      zero_sub, neg_eq_zero] at h0
    exact tmul_one_e01_ne_zero h0
  have hv_ne_d :
      (DialgebraRing.vdash :
          TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →
          TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ) →
          TensorDialgebra ℚ (PermPolynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) ≠
        DialgebraRing.dashv := by
    intro h
    have h0 := congrArg (fun op ↦ op u00 vX0) h
    simp only [u00, vX0, p1, pX, TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
      PermPolynomial.ofPoly_one_mul, PermPolynomial.ofPoly_X_mul, e00_mul_e00,
      TensorDialgebra.zero_tmul] at h0
    exact tmul_X_e00_ne_zero h0
  exact ⟨hnontriv, ⟨u00, u01, hvdash_nc⟩, ⟨u00, u01, hdashv_nc⟩, had, hAd, hv_ne_d⟩

end Witness

end Papers.arxiv_2510_23613
