module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (v1), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.Malcev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Preliminaries on Hom--Lie Banach Algebras, Twisted Derivations, and Morphisms

This module formalizes Sections 2 and 6 (Definition 6.1) of Marwa Ennaceur, *"Spectral Theory and
Almost Periodic Structures in Hom--Lie Banach Algebras"* (`arXiv:2511.21026`, 2025-11-26), on
canonical complex Banach-algebra and `HomBracketAlgebra` carriers:

1. **Bounded derivations on complex Banach algebras** (`IsBoundedDerivation`, `commutatorDeriv`):
   bounded complex-linear operators satisfying the Leibniz rule $D(a b) = D(a) b + a D(b)$,
   together with the inner commutator derivations $a \mapsto X a - a X$.
2. **Hom--Lie Banach algebras and twisted commutator brackets** (`HomBanachBracketAlgebra`,
   `HomBanachBracketAlgebra.toHomBracketAlgebra`, `HomBanachBracketAlgebra.ofBanachAlgebra`):
   complex Banach spaces carrying a continuous linear twist $\alpha : L \to_L L$ and continuous
   alternating bilinear bracket $L \times L \to L$, together with the Hom--Lie property
   `H.toHomBracketAlgebra.IsHomLie` and the canonical commutator bracket $[a, b]_\alpha =
   \alpha(a b - b a)$ on a Banach algebra $\mathcal{A}$ when $\alpha$ is multiplicative (or has
   vanishing cyclic morphism defect).
3. **Bounded $\alpha$-twisted derivations and inner twisted derivations** (`IsTwistedDerivation`,
   `adTwisted`): bounded complex-linear operators satisfying $D(a b) = D(a)\alpha(b) +
   \alpha(a) D(b)$ and the inner operator $\mathrm{ad}_\alpha(X)(a) = \alpha(X a - a X)$ whenever
   $\alpha$ is multiplicative.
4. **Morphisms and closed invariant subalgebras** (`HomBanachBracketHom`,
   `HomBanachBracketAlgebra.restrict`, `HomBanachBracketAlgebra.subtypeHom`): bounded linear
   morphisms intertwining twisting maps and brackets, with canonical inclusion morphisms of closed
   invariant subalgebras.

## Main declarations

- `NormedMalcevRing`, `NormedMalcevAlgebra`
- `IsBoundedDerivation`, `isBoundedDerivation_iff`, `commutatorDeriv`,
  `isBoundedDerivation_commutatorDeriv`, `norm_commutatorDeriv_le`
- `HomBanachBracketAlgebra`, `HomBanachBracketAlgebra.toHomBracketAlgebra`,
  `HomBanachBracketAlgebra.ofBanachAlgebra`, `HomBanachBracketAlgebra.ofBanachAlgebra_twist`,
  `HomBanachBracketAlgebra.ofBanachAlgebra_bracket`,
  `HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul`,
  `HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_cyclic`
- `IsTwistedDerivation`, `isTwistedDerivation_iff`, `adTwisted`, `adTwisted_apply`,
  `norm_adTwisted_le`, `isTwistedDerivation_adTwisted_of_map_mul`,
  `adTwisted_comm_twist_of_map_mul`
- `HomBanachBracketHom`, `HomBanachBracketHom.id`, `HomBanachBracketHom.comp`,
  `HomBanachBracketHom.toHomBracketHom`, `HomBanachBracketAlgebra.restrict`,
  `HomBanachBracketAlgebra.subtypeHom`, `HomBanachBracketAlgebra.instIsHomLieRestrict`,
  `HomBanachBracketAlgebra.instIsHomMalcevRestrict`

## Source correspondence

- `main.tex`:
  - §2.1 (ll. 211–217): `IsBoundedDerivation`, `commutatorDeriv`.
  - §2.2 Definition 2.1 (ll. 221–237): `HomBanachBracketAlgebra`, `toHomBracketAlgebra`,
    `HomBracketAlgebra.IsHomLie`.
  - §2.2 Remark 2.2 (ll. 239–250): `HomBanachBracketAlgebra.ofBanachAlgebra`,
    `HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul`,
    `HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_cyclic`.
  - §2.3 Definition 2.3 (ll. 254–267): `IsTwistedDerivation`, `adTwisted`,
    `isTwistedDerivation_adTwisted_of_map_mul`.
  - §6 Definition 6.1 (`\label{def:hom-lie-morphism}`, ll. 881–890): `HomBanachBracketHom`,
    `HomBanachBracketAlgebra.restrict`, `HomBanachBracketAlgebra.subtypeHom`.

## Formalization notes

- Remark 2.2 states $[a, b]_\alpha = \alpha(a b - b a)$ as a Hom--Lie bracket for a general
  bounded twisting map $\alpha$, and Definition 2.3 writes
  $\mathrm{ad}_\alpha(X)(a) = [X, a]_\alpha$ for inner $\alpha$-twisted derivations. Both
  properties hold when $\alpha$ is multiplicative (or has vanishing cyclic morphism defect for the
  Hom--Jacobi identity), whereas both can fail for non-multiplicative bounded linear maps $\alpha$
  (`Papers/arxiv_2511_21026/Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

/-! ### 0. Normed Malcev Algebras -/

/-- A *normed Malcev ring* is a normed additive commutative group equipped with a Malcev bracket
whose underlying additive group structure coincides with the normed group structure. -/
class NormedMalcevRing (M : Type*) extends NormedAddCommGroup M, MalcevRing M

/-- A *normed Malcev algebra* over a normed field `R` is a normed `R`-vector space equipped with
a Malcev `R`-algebra structure whose underlying module structure coincides with the normed space
structure. -/
class NormedMalcevAlgebra (R : Type*) (M : Type*) [NormedField R] [NormedMalcevRing M] extends
    NormedSpace R M, MalcevAlgebra R M

/-! ### 1. Complex Banach Algebras and Bounded Derivations (§2.1) -/

section BoundedDerivation

section Defs

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- A bounded complex-linear operator `D : A →L[ℂ] A` is a *bounded derivation* if
`D (a * b) = D a * b + a * D b` for all `a, b : A`. -/
def IsBoundedDerivation (D : A →L[ℂ] A) : Prop :=
  ∀ a b : A, D (a * b) = D a * b + a * D b

/-- Definitional unfolding of `IsBoundedDerivation`. -/
theorem isBoundedDerivation_def (D : A →L[ℂ] A) :
    IsBoundedDerivation D = (∀ a b : A, D (a * b) = D a * b + a * D b) := rfl

/-- Characterization of `IsBoundedDerivation`. -/
@[simp, grind =]
theorem isBoundedDerivation_iff {D : A →L[ℂ] A} :
    IsBoundedDerivation D ↔ ∀ a b : A, D (a * b) = D a * b + a * D b := Iff.rfl

end Defs

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The inner commutator operator `a ↦ X * a - a * X` on a normed complex associative algebra. -/
def commutatorDeriv (X : A) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ X * a - a * X
      map_add' := fun a b ↦ by simp only [mul_add, add_mul]; abel
      map_smul' := fun c a ↦ by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc,
        smul_sub] }
    (2 * ‖X‖)
    fun a ↦ by
      calc ‖X * a - a * X‖ ≤ ‖X * a‖ + ‖a * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖a‖ + ‖a‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (2 * ‖X‖) * ‖a‖ := by ring

/-- Definitional unfolding of `commutatorDeriv`. -/
theorem commutatorDeriv_def (X : A) :
    (commutatorDeriv X : A → A) = fun a ↦ X * a - a * X := rfl

@[simp, grind =]
theorem commutatorDeriv_apply (X a : A) : commutatorDeriv X a = X * a - a * X := rfl

/-- Operator-norm bound `‖commutatorDeriv X‖ ≤ 2 * ‖X‖`. -/
theorem norm_commutatorDeriv_le (X : A) : ‖commutatorDeriv X‖ ≤ 2 * ‖X‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Every inner commutator operator `commutatorDeriv X` is a bounded derivation. -/
theorem isBoundedDerivation_commutatorDeriv (X : A) :
    IsBoundedDerivation (commutatorDeriv X) := by
  intro a b
  simp only [commutatorDeriv_apply, mul_sub, sub_mul, mul_assoc]
  abel

end BoundedDerivation

/-! ### 2. Hom--Lie Banach Algebras and Twisted Commutators (§2.2) -/

/-- A *Hom-bracket Banach algebra* over `ℂ` is a complex Banach space `L` equipped with a
bounded linear twisting map `twistCLM : L →L[ℂ] L` and a continuous alternating complex-bilinear
bracket `bracketCLM : L →L[ℂ] L →L[ℂ] L`. It is a *Hom--Lie Banach algebra* when
`H.toHomBracketAlgebra.IsHomLie` holds. -/
@[ext]
structure HomBanachBracketAlgebra (L : Type*)
    [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L] where
  /-- The bounded complex-linear twisting endomorphism `α : L →L[ℂ] L`. -/
  twistCLM : L →L[ℂ] L
  /-- The continuous complex-bilinear bracket `[·, ·]_α : L →L[ℂ] L →L[ℂ] L`. -/
  bracketCLM : L →L[ℂ] L →L[ℂ] L
  /-- Alternating property: `[x, x]_α = 0` for all `x : L`. -/
  bracket_self : ∀ x : L, bracketCLM x x = 0

namespace HomBanachBracketAlgebra

section Core

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]

/-- Underlying algebraic `HomBracketAlgebra ℂ L` of a `HomBanachBracketAlgebra L`. -/
def toHomBracketAlgebra (H : HomBanachBracketAlgebra L) : HomBracketAlgebra ℂ L where
  twist := H.twistCLM.toLinearMap
  bracket :=
    { toFun := fun x ↦ (H.bracketCLM x).toLinearMap
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp }
  bracket_self := H.bracket_self

/-- Definitional evaluation of `toHomBracketAlgebra.twist`. -/
@[simp, grind =]
theorem toHomBracketAlgebra_twist (H : HomBanachBracketAlgebra L) (x : L) :
    H.toHomBracketAlgebra.twist x = H.twistCLM x := rfl

/-- Definitional evaluation of `toHomBracketAlgebra.bracket`. -/
@[simp, grind =]
theorem toHomBracketAlgebra_bracket (H : HomBanachBracketAlgebra L) (x y : L) :
    H.toHomBracketAlgebra.bracket x y = H.bracketCLM x y := rfl

/-- Skew-symmetry `[x, y] = -[y, x]` in a `HomBanachBracketAlgebra`. -/
theorem bracketCLM_skew (H : HomBanachBracketAlgebra L) (x y : L) :
    H.bracketCLM x y = -H.bracketCLM y x :=
  H.toHomBracketAlgebra.bracket_skew x y

variable (L) in
/-- Zero `HomBanachBracketAlgebra` with identity twist and zero bracket. -/
def zero : HomBanachBracketAlgebra L where
  twistCLM := ContinuousLinearMap.id ℂ L
  bracketCLM := 0
  bracket_self _ := rfl

@[simp, grind =] theorem zero_twistCLM (x : L) :
    (HomBanachBracketAlgebra.zero L).twistCLM x = x := rfl

@[simp, grind =] theorem zero_bracketCLM (x y : L) :
    (HomBanachBracketAlgebra.zero L).bracketCLM x y = 0 := rfl

instance instInhabited : Inhabited (HomBanachBracketAlgebra L) :=
  ⟨HomBanachBracketAlgebra.zero L⟩

end Core

section FromBanachAlgebra

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- Canonical twisted commutator bracket `[a, b]_α = α (a * b - b * a)` on a complex Banach
algebra `A` with respect to a bounded linear map `α : A →L[ℂ] A`. -/
def ofBanachAlgebra (α : A →L[ℂ] A) : HomBanachBracketAlgebra A where
  twistCLM := α
  bracketCLM :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℂ (fun x y : A ↦ α (x * y - y * x))
        (fun x₁ x₂ y ↦ by simp only [add_mul, mul_add, ← map_add]; congr 1; abel)
        (fun c x y ↦ by
          simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul])
        (fun x y₁ y₂ ↦ by simp only [mul_add, add_mul, ← map_add]; congr 1; abel)
        (fun c x y ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul]))
      (2 * ‖α‖)
      fun x y ↦ by
        calc ‖α (x * y - y * x)‖ ≤ ‖α‖ * ‖x * y - y * x‖ := α.le_opNorm _
          _ ≤ ‖α‖ * (‖x * y‖ + ‖y * x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg α)
          _ ≤ ‖α‖ * (‖x‖ * ‖y‖ + ‖y‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_nonneg α)
          _ = 2 * ‖α‖ * ‖x‖ * ‖y‖ := by ring
  bracket_self x := by simp

@[simp, grind =]
theorem ofBanachAlgebra_twistCLM (α : A →L[ℂ] A) :
    (ofBanachAlgebra A α).twistCLM = α := rfl

@[simp, grind =]
theorem ofBanachAlgebra_bracketCLM (α : A →L[ℂ] A) (x y : A) :
    (ofBanachAlgebra A α).bracketCLM x y = α (x * y - y * x) := rfl

/-- The underlying algebraic `HomBracketAlgebra` of `ofBanachAlgebra A α` equals the twist of
`HomBracketAlgebra.ofCommutator ℂ A` by `α.toLinearMap`. -/
@[simp, grind =]
theorem ofBanachAlgebra_toHomBracketAlgebra (α : A →L[ℂ] A) :
    (ofBanachAlgebra A α).toHomBracketAlgebra =
      (HomBracketAlgebra.ofCommutator ℂ A).twistBy α.toLinearMap := by
  ext x y <;> rfl

/-- If `α : A →L[ℂ] A` preserves commutators `α (x * y - y * x) = α x * α y - α y * α x`, then
`ofBanachAlgebra A α` is a Hom--Lie Banach algebra. -/
theorem isHomLie_ofBanachAlgebra_of_map_commutator (α : A →L[ℂ] A)
    (hα : ∀ x y : A, α (x * y - y * x) = α x * α y - α y * α x) :
    (ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie := by
  rw [ofBanachAlgebra_toHomBracketAlgebra]
  exact HomBracketAlgebra.IsHomLie.twistBy_of_map_bracket α.toLinearMap hα

/-- If `α : A →L[ℂ] A` is multiplicative (`∀ x y, α (x * y) = α x * α y`), then
`ofBanachAlgebra A α` is a Hom--Lie Banach algebra. -/
theorem isHomLie_ofBanachAlgebra_of_map_mul (α : A →L[ℂ] A)
    (hα : ∀ x y : A, α (x * y) = α x * α y) :
    (ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie :=
  isHomLie_ofBanachAlgebra_of_map_commutator A α fun x y ↦ by
    rw [map_sub, hα, hα]

/-- If `α : A →L[ℂ] A` satisfies the cyclic commutator morphism-defect condition, then
`ofBanachAlgebra A α` is a Hom--Lie Banach algebra. -/
theorem isHomLie_ofBanachAlgebra_of_cyclic (α : A →L[ℂ] A)
    (hcyc : ∀ x y z : A,
      (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (x * y - y * x) z +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (y * z - z * y) x +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (z * x - x * z) y = 0) :
    (ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie := by
  rw [ofBanachAlgebra_toHomBracketAlgebra]
  refine { hom_jacobi := fun x y z ↦ ?_ }
  rw [HomBracketAlgebra.twistBy_homJacobiator,
    HomBracketAlgebra.IsHomLie.hom_jacobi (H := HomBracketAlgebra.ofCommutator ℂ A)]
  simp only [HomBracketAlgebra.ofCommutator_bracket, HomBracketAlgebra.ofCommutator_twist,
    map_zero, zero_add]
  have hperm :
      (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (y * z - z * y) x +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (z * x - x * z) y +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (x * y - y * x) z = 0 := by
    have h := hcyc x y z
    abel_nf at h ⊢
    exact h
  rw [hperm, map_zero]

end FromBanachAlgebra

end HomBanachBracketAlgebra

/-! ### 3. Bounded $\alpha$-Twisted Derivations and Inner $\mathrm{ad}_\alpha(X)$ (§2.3) -/

section TwistedDerivation

section Defs

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- A bounded complex-linear operator `D : A →L[ℂ] A` is an *$\alpha$-twisted derivation* if
`D (a * b) = D a * α b + α a * D b` for all `a, b : A`. -/
def IsTwistedDerivation (α D : A →L[ℂ] A) : Prop :=
  ∀ a b : A, D (a * b) = D a * α b + α a * D b

/-- Definitional unfolding of `IsTwistedDerivation`. -/
theorem isTwistedDerivation_def (α D : A →L[ℂ] A) :
    IsTwistedDerivation α D = (∀ a b : A, D (a * b) = D a * α b + α a * D b) := rfl

/-- Characterization of `IsTwistedDerivation`. -/
@[simp, grind =]
theorem isTwistedDerivation_iff {α D : A →L[ℂ] A} :
    IsTwistedDerivation α D ↔ ∀ a b : A, D (a * b) = D a * α b + α a * D b := Iff.rfl

end Defs

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The inner $\alpha$-twisted commutator operator `adTwisted α X : a ↦ α (X * a - a * X)`. -/
def adTwisted (α : A →L[ℂ] A) (X : A) : A →L[ℂ] A :=
  α.comp (commutatorDeriv X)

/-- Definitional unfolding of `adTwisted`. -/
theorem adTwisted_def (α : A →L[ℂ] A) (X : A) :
    adTwisted α X = α.comp (commutatorDeriv X) := rfl

@[simp, grind =]
theorem adTwisted_apply (α : A →L[ℂ] A) (X a : A) :
    adTwisted α X a = α (X * a - a * X) := rfl

/-- Operator-norm bound `‖adTwisted α X‖ ≤ 2 * ‖α‖ * ‖X‖`. -/
theorem norm_adTwisted_le (α : A →L[ℂ] A) (X : A) :
    ‖adTwisted α X‖ ≤ 2 * ‖α‖ * ‖X‖ := by
  calc ‖adTwisted α X‖ = ‖α.comp (commutatorDeriv X)‖ := rfl
    _ ≤ ‖α‖ * ‖commutatorDeriv X‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖α‖ * (2 * ‖X‖) := mul_le_mul_of_nonneg_left (norm_commutatorDeriv_le X) (norm_nonneg α)
    _ = 2 * ‖α‖ * ‖X‖ := by ring

/-- When `α` is multiplicative (`∀ a b, α (a * b) = α a * α b`), `adTwisted α X` is an
`α`-twisted derivation. -/
theorem isTwistedDerivation_adTwisted_of_map_mul (α : A →L[ℂ] A)
    (hα : ∀ a b : A, α (a * b) = α a * α b) (X : A) :
    IsTwistedDerivation α (adTwisted α X) := by
  intro a b
  rw [adTwisted_apply, adTwisted_apply, adTwisted_apply,
    show X * (a * b) - a * b * X = (X * a - a * X) * b + a * (X * b - b * X) by
      simp only [sub_mul, mul_sub, mul_assoc]; abel,
    map_add, hα, hα]

/-- If `α` is multiplicative and fixes `X`, then `α` commutes with `adTwisted α X`. -/
theorem adTwisted_comm_twist_of_map_mul (α : A →L[ℂ] A)
    (hα : ∀ a b : A, α (a * b) = α a * α b) {X : A} (hX : α X = X) :
    α.comp (adTwisted α X) = (adTwisted α X).comp α := by
  ext a
  simp only [ContinuousLinearMap.comp_apply, adTwisted_apply, map_sub, hα, hX]

end TwistedDerivation

/-! ### 4. Hom--Lie Banach Morphisms and Closed Invariant Subalgebras (§6.1) -/

/-- A *Hom--Lie Banach morphism* between `HomBanachBracketAlgebra` structures `H₁` and `H₂` is
a bounded complex-linear map `toContinuousLinearMap : L₁ →L[ℂ] L₂` commuting with the twisting
maps and preserving the brackets. -/
@[ext]
structure HomBanachBracketHom
    {L₁ : Type*} [NormedAddCommGroup L₁] [NormedSpace ℂ L₁] [CompleteSpace L₁]
    {L₂ : Type*} [NormedAddCommGroup L₂] [NormedSpace ℂ L₂] [CompleteSpace L₂]
    (H₁ : HomBanachBracketAlgebra L₁) (H₂ : HomBanachBracketAlgebra L₂) where
  /-- The underlying bounded complex-linear map. -/
  toContinuousLinearMap : L₁ →L[ℂ] L₂
  /-- Commutation with the twisting maps: `φ (H₁.twistCLM x) = H₂.twistCLM (φ x)`. -/
  map_twist' : ∀ x : L₁, toContinuousLinearMap (H₁.twistCLM x) =
    H₂.twistCLM (toContinuousLinearMap x)
  /-- Preservation of the bracket: `φ (H₁.bracketCLM x y) = H₂.bracketCLM (φ x) (φ y)`. -/
  map_bracket' : ∀ x y : L₁, toContinuousLinearMap (H₁.bracketCLM x y) =
    H₂.bracketCLM (toContinuousLinearMap x) (toContinuousLinearMap y)

namespace HomBanachBracketHom

variable {L₁ : Type*} [NormedAddCommGroup L₁] [NormedSpace ℂ L₁] [CompleteSpace L₁]
variable {L₂ : Type*} [NormedAddCommGroup L₂] [NormedSpace ℂ L₂] [CompleteSpace L₂]
variable {L₃ : Type*} [NormedAddCommGroup L₃] [NormedSpace ℂ L₃] [CompleteSpace L₃]
variable {H₁ : HomBanachBracketAlgebra L₁} {H₂ : HomBanachBracketAlgebra L₂}
  {H₃ : HomBanachBracketAlgebra L₃}

/-- Coercion of a `HomBanachBracketHom` to a function `L₁ → L₂`. -/
instance : FunLike (HomBanachBracketHom H₁ H₂) L₁ L₂ where
  coe φ := φ.toContinuousLinearMap
  coe_injective φ ψ h := by
    cases φ; cases ψ
    congr
    exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_toContinuousLinearMap (φ : HomBanachBracketHom H₁ H₂) (x : L₁) :
    φ.toContinuousLinearMap x = φ x := rfl

@[simp] theorem map_add (φ : HomBanachBracketHom H₁ H₂) (x y : L₁) :
    φ (x + y) = φ x + φ y := φ.toContinuousLinearMap.map_add x y

@[simp] theorem map_zero (φ : HomBanachBracketHom H₁ H₂) :
    φ 0 = 0 := φ.toContinuousLinearMap.map_zero

@[simp] theorem map_neg (φ : HomBanachBracketHom H₁ H₂) (x : L₁) :
    φ (-x) = -φ x := φ.toContinuousLinearMap.map_neg x

@[simp] theorem map_sub (φ : HomBanachBracketHom H₁ H₂) (x y : L₁) :
    φ (x - y) = φ x - φ y := φ.toContinuousLinearMap.map_sub x y

@[simp] theorem map_smul (φ : HomBanachBracketHom H₁ H₂) (c : ℂ) (x : L₁) :
    φ (c • x) = c • φ x := φ.toContinuousLinearMap.map_smul c x

@[simp, grind =]
theorem map_twistCLM (φ : HomBanachBracketHom H₁ H₂) (x : L₁) :
    φ (H₁.twistCLM x) = H₂.twistCLM (φ x) := φ.map_twist' x

@[simp, grind =]
theorem map_bracketCLM (φ : HomBanachBracketHom H₁ H₂) (x y : L₁) :
    φ (H₁.bracketCLM x y) = H₂.bracketCLM (φ x) (φ y) := φ.map_bracket' x y

/-- Underlying algebraic `HomBracketHom` of a `HomBanachBracketHom`. -/
def toHomBracketHom (φ : HomBanachBracketHom H₁ H₂) :
    HomBracketHom H₁.toHomBracketAlgebra H₂.toHomBracketAlgebra where
  toLinearMap := φ.toContinuousLinearMap.toLinearMap
  map_twist' := φ.map_twist'
  map_bracket' := φ.map_bracket'

@[simp, grind =]
theorem coe_toHomBracketHom (φ : HomBanachBracketHom H₁ H₂) (x : L₁) :
    φ.toHomBracketHom x = φ x := rfl

/-- Identity `HomBanachBracketHom`. -/
def id (H : HomBanachBracketAlgebra L₁) : HomBanachBracketHom H H where
  toContinuousLinearMap := ContinuousLinearMap.id ℂ L₁
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem id_apply (H : HomBanachBracketAlgebra L₁) (x : L₁) :
    HomBanachBracketHom.id H x = x := rfl

/-- Composition of `HomBanachBracketHom` morphisms. -/
def comp (ψ : HomBanachBracketHom H₂ H₃) (φ : HomBanachBracketHom H₁ H₂) :
    HomBanachBracketHom H₁ H₃ where
  toContinuousLinearMap := ψ.toContinuousLinearMap.comp φ.toContinuousLinearMap
  map_twist' x := by change ψ (φ (H₁.twistCLM x)) = H₃.twistCLM (ψ (φ x)); simp
  map_bracket' x y := by
    change ψ (φ (H₁.bracketCLM x y)) = H₃.bracketCLM (ψ (φ x)) (ψ (φ y)); simp

@[simp, grind =]
theorem comp_apply (ψ : HomBanachBracketHom H₂ H₃) (φ : HomBanachBracketHom H₁ H₂) (x : L₁) :
    (ψ.comp φ) x = ψ (φ x) := rfl

end HomBanachBracketHom

namespace HomBanachBracketAlgebra

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]

/-- Restriction of a `HomBanachBracketAlgebra L` to a closed complex submodule `S` closed under
`H.twistCLM` and `H.bracketCLM`. -/
def restrict (H : HomBanachBracketAlgebra L) (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) :
    HomBanachBracketAlgebra S where
  twistCLM :=
    { toLinearMap := H.twistCLM.toLinearMap.restrict h_twist
      cont :=
        (H.twistCLM.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ h_twist x.1 x.2 }
  bracketCLM :=
    LinearMap.mkContinuous₂
      ((H.toHomBracketAlgebra.restrict S h_twist h_bracket).bracket)
      ‖H.bracketCLM‖
      fun x y ↦ by
        change ‖H.bracketCLM x.1 y.1‖ ≤ ‖H.bracketCLM‖ * ‖x.1‖ * ‖y.1‖
        exact (H.bracketCLM x.1).le_opNorm y.1 |>.trans
          (mul_le_mul_of_nonneg_right (H.bracketCLM.le_opNorm x.1) (norm_nonneg y.1))
  bracket_self x := Subtype.ext (H.bracket_self x.1)

@[simp, grind =]
theorem coe_restrict_twistCLM (H : HomBanachBracketAlgebra L) (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) (x : S) :
    ((H.restrict S h_twist h_bracket).twistCLM x : L) = H.twistCLM x := rfl

@[simp, grind =]
theorem coe_restrict_bracketCLM (H : HomBanachBracketAlgebra L) (S : Submodule ℂ L)
    [CompleteSpace S] (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) (x y : S) :
    ((H.restrict S h_twist h_bracket).bracketCLM x y : L) = H.bracketCLM x y := rfl

/-- Canonical inclusion `HomBanachBracketHom` of a closed invariant subalgebra into `H`. -/
def subtypeHom (H : HomBanachBracketAlgebra L) (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) :
    HomBanachBracketHom (H.restrict S h_twist h_bracket) H where
  toContinuousLinearMap := S.subtypeL
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem subtypeHom_apply (H : HomBanachBracketAlgebra L) (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) (x : S) :
    H.subtypeHom S h_twist h_bracket x = x := rfl

/-- Restriction of a Hom--Lie Banach algebra to a closed invariant submodule is Hom--Lie. -/
instance instIsHomLieRestrict (H : HomBanachBracketAlgebra L)
    [H.toHomBracketAlgebra.IsHomLie] (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) :
    (H.restrict S h_twist h_bracket).toHomBracketAlgebra.IsHomLie :=
  HomBracketAlgebra.IsHomLie.of_injective
    (H.subtypeHom S h_twist h_bracket).toHomBracketHom Subtype.coe_injective

/-- Restriction of a Hom--Banach--Malcev bracket algebra to a closed invariant submodule is
Hom--Malcev. -/
instance instIsHomMalcevRestrict (H : HomBanachBracketAlgebra L)
    [H.toHomBracketAlgebra.IsHomMalcev] (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) :
    (H.restrict S h_twist h_bracket).toHomBracketAlgebra.IsHomMalcev :=
  HomBracketAlgebra.IsHomMalcev.of_injective
    (H.subtypeHom S h_twist h_bracket).toHomBracketHom Subtype.coe_injective

/-- Restriction of a multiplicative `HomBanachBracketAlgebra` to a closed invariant submodule is
multiplicative. -/
instance instIsMultiplicativeRestrict (H : HomBanachBracketAlgebra L)
    [H.toHomBracketAlgebra.IsMultiplicative] (S : Submodule ℂ L) [CompleteSpace S]
    (h_twist : ∀ x ∈ S, H.twistCLM x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracketCLM x y ∈ S) :
    (H.restrict S h_twist h_bracket).toHomBracketAlgebra.IsMultiplicative :=
  HomBracketAlgebra.IsMultiplicative.of_injective
    (H.subtypeHom S h_twist h_bracket).toHomBracketHom Subtype.coe_injective

end HomBanachBracketAlgebra

end

end Papers.arxiv_2511_21026
