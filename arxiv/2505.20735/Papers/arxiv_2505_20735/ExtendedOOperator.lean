module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Novikov.Bimodule
public import Mathlib.Algebra.Field.Rat

/-!
# Extended $\mathcal{O}$-Operators, Twisted Bimodule Algebras, and Baxter Novikov Algebras

Formalization of Section 2.3 of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators,
Novikov Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`
(`Extended_O-operator-5-26-new.tex`, lines 781–1372), over arbitrary
commutative rings `R` (with field specializations where scalar cancellation or division by `2` is
used):

1. **Definition 2.19 & Remark 2.20**: `IsBalanced`, `IsAInvariant`, `IsBalancedBimoduleHom`,
   `IsEquivalentMass`, `IsExtendedOOperatorEq`, `IsExtendedOOperator`, and pure-bimodule
   `IsBimoduleExtendedOOperator` (no `[Mul V]`).
2. **Proposition 2.21, Remark 2.22 & Corollary 2.23**: `BilinCarrier`, `extendedMul` /
   `ExtendedMulAlg`, `doubleMul` / `DoubleMulAlg`, `bimoduleExtendedMul` /
   `BimoduleExtendedMulAlg`, `symmetrizer` / `antisymmetrizer`, and left-Novikov characterizations.
3. **Theorem 2.24**: descendant Novikov structures and homomorphism equivalences for `α ± β`.
4. **Theorem 2.25 & Corollary 2.26**: twisted `A`-bimodule Novikov algebras `TwistedBimoduleAlg`
   (`M_±` at `c = ∓2`) and `BimoduleTwistedAlg` (`V_±`), with weight-`1` $\mathcal{O}$-operator
   equivalences.
5. **Proposition 2.27 (repair & `ℚ`-counterexample) & Example 2.28**: adjoint specialization,
   sharp mass-`(-1, ±lam)` repair with `counterexample_prop_cons_mass_neg_one_zero` refuting mass
   `(-1, 0)`, and the two-dimensional Novikov algebra `BaiMeng2D R`.
6. **Corollary 2.29 & Baxter Novikov algebras**: `IsExtendedSelfOp`, `IsBaxterOperator`,
   Rota–Baxter equivalences for `T ± id`, and the non-scalar Baxter witness `baiMengBaxter`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra

/-! ### 1. Definition 2.19 & Remark 2.20: Extended $\mathcal{O}$-Operators -/

section DefExtendedOOp
variable {R A V M : Type*} [CommRing R]

section Balanced
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- A linear map `β : V →ₗ[R] A` is *balanced* if `lA (β u) v = rA (β v) u` (Def. 2.19(i)). -/
def IsBalanced (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) : Prop :=
  ∀ u v : V, lA (β u) v = rA (β v) u
/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    IsBalanced lA rA β = ∀ u v : V, lA (β u) v = rA (β v) u := rfl
/-- Equivalence unfolding `IsBalanced`. -/
@[simp, grind =] theorem isBalanced_iff {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} :
    IsBalanced lA rA β ↔ ∀ u v : V, lA (β u) v = rA (β v) u := Iff.rfl
/-- The zero map is balanced. -/
theorem isBalanced_zero (lA rA : A →ₗ[R] Module.End R V) :
    IsBalanced lA rA (0 : V →ₗ[R] A) := fun _ _ ↦ by simp
end Balanced

section AInvariantAndBimodule
variable [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup V] [Module R V]

/-- A linear map `β : V →ₗ[R] A` is *$A$-invariant of mass `κ`* if
`κ • (x * β u) = κ • β (lA x u)` and `κ • (β u * x) = κ • β (rA x u)` (Def. 2.19(ii)). -/
def IsAInvariant (lA rA : A →ₗ[R] Module.End R V) (κ : R) (β : V →ₗ[R] A) : Prop :=
  (∀ x : A, ∀ u : V, κ • (x * β u) = κ • β (lA x u)) ∧
    (∀ x : A, ∀ u : V, κ • (β u * x) = κ • β (rA x u))
/-- Definitional unfolding of `IsAInvariant`. -/
theorem isAInvariant_def (lA rA : A →ₗ[R] Module.End R V) (κ : R) (β : V →ₗ[R] A) :
    IsAInvariant lA rA κ β = ((∀ x : A, ∀ u : V, κ • (x * β u) = κ • β (lA x u)) ∧
      (∀ x : A, ∀ u : V, κ • (β u * x) = κ • β (rA x u))) := rfl
/-- Equivalence unfolding `IsAInvariant`. -/
@[simp, grind =] theorem isAInvariant_iff {lA rA : A →ₗ[R] Module.End R V} {κ : R} {β : V →ₗ[R] A} :
    IsAInvariant lA rA κ β ↔ (∀ x : A, ∀ u : V, κ • (x * β u) = κ • β (lA x u)) ∧
      (∀ x : A, ∀ u : V, κ • (β u * x) = κ • β (rA x u)) := Iff.rfl
/-- Every linear map is `A`-invariant of mass `0`. -/
theorem isAInvariant_zero_mass (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    IsAInvariant lA rA (0 : R) β := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- The zero map is `A`-invariant of every mass `κ`. -/
theorem isAInvariant_zero (lA rA : A →ₗ[R] Module.End R V) (κ : R) :
    IsAInvariant lA rA κ (0 : V →ₗ[R] A) := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- Every `A`-bimodule homomorphism is `A`-invariant of every mass `κ` (Remark 2.20). -/
theorem isAInvariant_of_isBimoduleHom [SMulCommClass R A A] [IsScalarTower R A A]
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A}
    (hβ : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (κ : R) : IsAInvariant lA rA κ β :=
  ⟨fun x u ↦ by rw [hβ.map_lA x u]; rfl, fun x u ↦ by rw [hβ.map_rA x u]; rfl⟩
/-- For `IsSMulRegular A κ`, `A`-invariance of mass `κ` coincides with `IsBimoduleHom`. -/
theorem isAInvariant_iff_isBimoduleHom_of_isSMulRegular [SMulCommClass R A A] [IsScalarTower R A A]
    {lA rA : A →ₗ[R] Module.End R V} {κ : R} {β : V →ₗ[R] A} (hκ : IsSMulRegular A κ) :
    IsAInvariant lA rA κ β ↔ IsBimoduleHom lA rA (mulLeft R) (mulRight R) β :=
  ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x u ↦ (hκ (hL x u)).symm, fun x u ↦ (hκ (hR x u)).symm⟩,
   fun h ↦ isAInvariant_of_isBimoduleHom h κ⟩
/-- Over an integral domain `R` with `NoZeroSMulDivisors R A`, `A`-invariance of mass `κ ≠ 0`
coincides with `IsBimoduleHom`. -/
theorem isAInvariant_iff_isBimoduleHom_of_noZeroSMulDivisors [IsDomain R] [NoZeroSMulDivisors R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {lA rA : A →ₗ[R] Module.End R V} {κ : R}
    {β : V →ₗ[R] A} (hκ : κ ≠ 0) :
    IsAInvariant lA rA κ β ↔ IsBimoduleHom lA rA (mulLeft R) (mulRight R) β :=
  isAInvariant_iff_isBimoduleHom_of_isSMulRegular fun _ _ h ↦ smul_right_injective A hκ h

/-- A *balanced `A`-bimodule homomorphism* `(V, lA, rA) → (A, L_A, R_A)` (Def. 2.19(ii)). -/
def IsBalancedBimoduleHom [SMulCommClass R A A] [IsScalarTower R A A]
    (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) : Prop :=
  IsBalanced lA rA β ∧ IsBimoduleHom lA rA (mulLeft R) (mulRight R) β
/-- Definitional unfolding of `IsBalancedBimoduleHom`. -/
theorem isBalancedBimoduleHom_def [SMulCommClass R A A] [IsScalarTower R A A]
    (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    IsBalancedBimoduleHom lA rA β =
      (IsBalanced lA rA β ∧ IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) := rfl
/-- Equivalence unfolding `IsBalancedBimoduleHom`. -/
@[simp, grind =] theorem isBalancedBimoduleHom_iff [SMulCommClass R A A] [IsScalarTower R A A]
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} :
    IsBalancedBimoduleHom lA rA β ↔
      IsBalanced lA rA β ∧ IsBimoduleHom lA rA (mulLeft R) (mulRight R) β := Iff.rfl
/-- Any balanced `A`-bimodule homomorphism is `A`-invariant of every mass `κ`. -/
theorem IsBalancedBimoduleHom.isAInvariant [SMulCommClass R A A] [IsScalarTower R A A]
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A}
    (h : IsBalancedBimoduleHom lA rA β) (κ : R) : IsAInvariant lA rA κ β :=
  isAInvariant_of_isBimoduleHom h.2 κ

/-- **Pure-bimodule extended $\mathcal{O}$-operator** associated to `(V, lA, rA)` (no `[Mul V]`). -/
def IsBimoduleExtendedOOperator (lA rA : A →ₗ[R] Module.End R V) (κ : R) (β α : V →ₗ[R] A) :
    Prop :=
  IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
    ∀ u v : V, α u * α v - α (lA (α u) v + rA (α v) u) = κ • (β u * β v)
/-- Definitional unfolding of `IsBimoduleExtendedOOperator`. -/
theorem isBimoduleExtendedOOperator_def (lA rA : A →ₗ[R] Module.End R V) (κ : R) (β α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA κ β α = (IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
      ∀ u v : V, α u * α v - α (lA (α u) v + rA (α v) u) = κ • (β u * β v)) := rfl
/-- Equivalence unfolding `IsBimoduleExtendedOOperator`. -/
@[simp, grind =] theorem isBimoduleExtendedOOperator_iff {lA rA : A →ₗ[R] Module.End R V} {κ : R}
    {β α : V →ₗ[R] A} :
    IsBimoduleExtendedOOperator lA rA κ β α ↔ IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
      ∀ u v : V, α u * α v - α (lA (α u) v + rA (α v) u) = κ • (β u * β v) := Iff.rfl
/-- For `β = 0`, a pure-bimodule extended $\mathcal{O}$-operator is a pure-bimodule
$\mathcal{O}$-operator. -/
theorem isBimoduleExtendedOOperator_zero_iff_isBimoduleOOperator (lA rA : A →ₗ[R] Module.End R V)
    (κ : R) (α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA κ (0 : V →ₗ[R] A) α ↔ IsBimoduleOOperator lA rA α := by
  simp only [isBimoduleExtendedOOperator_iff, isBalanced_zero, isAInvariant_zero,
    LinearMap.zero_apply, zero_mul, smul_zero, sub_eq_zero, true_and, isBimoduleOOperator_iff]
end AInvariantAndBimodule

section EquivalentAndExtendedM
variable [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing M] [Module R M]

/-- A linear map `β : M →ₗ[R] A` is *equivalent of mass `μ`* if
`μ • lA (β (u * v)) w = μ • ((lA (β u) v) * w)` and `μ • rA (β (v * w)) u = μ • (u * (rA (β w) v))`
(Def. 2.19(iii), Eq. `b:con3`). -/
def IsEquivalentMass (lA rA : A →ₗ[R] Module.End R M) (μ : R) (β : M →ₗ[R] A) : Prop :=
  (∀ u v w : M, μ • lA (β (u * v)) w = μ • ((lA (β u) v) * w)) ∧
    (∀ u v w : M, μ • rA (β (v * w)) u = μ • (u * (rA (β w) v)))
/-- Definitional unfolding of `IsEquivalentMass`. -/
theorem isEquivalentMass_def (lA rA : A →ₗ[R] Module.End R M) (μ : R) (β : M →ₗ[R] A) :
    IsEquivalentMass lA rA μ β = ((∀ u v w : M, μ • lA (β (u * v)) w = μ • ((lA (β u) v) * w)) ∧
      (∀ u v w : M, μ • rA (β (v * w)) u = μ • (u * (rA (β w) v)))) := rfl
/-- Equivalence unfolding `IsEquivalentMass`. -/
@[simp, grind =] theorem isEquivalentMass_iff {lA rA : A →ₗ[R] Module.End R M} {μ : R}
    {β : M →ₗ[R] A} :
    IsEquivalentMass lA rA μ β ↔ (∀ u v w : M, μ • lA (β (u * v)) w = μ • ((lA (β u) v) * w)) ∧
      (∀ u v w : M, μ • rA (β (v * w)) u = μ • (u * (rA (β w) v))) := Iff.rfl
/-- Every linear map is equivalent of mass `0`. -/
theorem isEquivalentMass_zero_mass (lA rA : A →ₗ[R] Module.End R M) (β : M →ₗ[R] A) :
    IsEquivalentMass lA rA (0 : R) β := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
/-- The zero map is equivalent of every mass `μ`. -/
theorem isEquivalentMass_zero (lA rA : A →ₗ[R] Module.End R M) (μ : R) :
    IsEquivalentMass lA rA μ (0 : M →ₗ[R] A) := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
/-- Equivalence of mass `-μ` coincides with equivalence of mass `μ`. -/
theorem isEquivalentMass_neg_mass {lA rA : A →ₗ[R] Module.End R M} {μ : R} {β : M →ₗ[R] A} :
    IsEquivalentMass lA rA (-μ) β ↔ IsEquivalentMass lA rA μ β := by
  simp only [isEquivalentMass_iff, neg_smul, neg_inj]
/-- On a trivial multiplication `M`, every linear map is equivalent of every mass `μ`. -/
theorem isEquivalentMass_of_isTrivial (lA rA : A →ₗ[R] Module.End R M) (μ : R) (β : M →ₗ[R] A)
    (htriv : IsTrivial M) : IsEquivalentMass lA rA μ β :=
  ⟨fun u v w ↦ by simp [htriv u v, htriv (lA (β u) v) w],
   fun u v w ↦ by simp [htriv v w, htriv u (rA (β w) v)]⟩

/-- Operator equation Eq. (`a ext b`) for an extended $\mathcal{O}$-operator. -/
def IsExtendedOOperatorEq (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R) (β α : M →ₗ[R] A) :
    Prop :=
  ∀ u v : M,
    α u * α v - α (lA (α u) v + rA (α v) u + lam • (u * v)) = κ • (β u * β v) + μ • β (u * v)
/-- Definitional unfolding of `IsExtendedOOperatorEq`. -/
theorem isExtendedOOperatorEq_def (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R) (β α : M →ₗ[R] A) :
    IsExtendedOOperatorEq lA rA lam κ μ β α = ∀ u v : M,
      α u * α v - α (lA (α u) v + rA (α v) u + lam • (u * v)) =
        κ • (β u * β v) + μ • β (u * v) := rfl
/-- Equivalence unfolding `IsExtendedOOperatorEq`. -/
@[simp, grind =] theorem isExtendedOOperatorEq_iff {lA rA : A →ₗ[R] Module.End R M} {lam κ μ : R}
    {β α : M →ₗ[R] A} :
    IsExtendedOOperatorEq lA rA lam κ μ β α ↔ ∀ u v : M,
      α u * α v - α (lA (α u) v + rA (α v) u + lam • (u * v)) =
        κ • (β u * β v) + μ • β (u * v) := Iff.rfl

/-- **Extended $\mathcal{O}$-operator of weight `lam` with extension `β` of mass `(κ, μ)`**
(Def. 2.19(iv), Eq. `a ext b`). -/
def IsExtendedOOperator (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R) (β α : M →ₗ[R] A) : Prop :=
  IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧ IsEquivalentMass lA rA μ β ∧
    IsExtendedOOperatorEq lA rA lam κ μ β α
/-- Definitional unfolding of `IsExtendedOOperator`. -/
theorem isExtendedOOperator_def (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R) (β α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam κ μ β α = (IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
      IsEquivalentMass lA rA μ β ∧ IsExtendedOOperatorEq lA rA lam κ μ β α) := rfl
/-- Equivalence unfolding `IsExtendedOOperator`. -/
@[simp, grind =] theorem isExtendedOOperator_iff {lA rA : A →ₗ[R] Module.End R M} {lam κ μ : R}
    {β α : M →ₗ[R] A} :
    IsExtendedOOperator lA rA lam κ μ β α ↔ IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
      IsEquivalentMass lA rA μ β ∧ ∀ u v : M,
        α u * α v - α (lA (α u) v + rA (α v) u + lam • (u * v)) =
          κ • (β u * β v) + μ • β (u * v) := Iff.rfl
/-- **Remark 2.20**: for `β = 0`, an extended $\mathcal{O}$-operator of weight `lam` and any mass
`(κ, μ)` is equivalently an $\mathcal{O}$-operator of weight `lam`. -/
theorem isExtendedOOperator_zero_iff_isOOperator (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R)
    (α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam κ μ (0 : M →ₗ[R] A) α ↔ IsOOperator lA rA lam α := by
  simp only [isExtendedOOperator_iff, isBalanced_zero, isAInvariant_zero, isEquivalentMass_zero,
    LinearMap.zero_apply, zero_mul, smul_zero, add_zero, sub_eq_zero, true_and, isOOperator_iff]
/-- On a trivial multiplication `M`, `IsExtendedOOperator` reduces to
`IsBimoduleExtendedOOperator`. -/
theorem isExtendedOOperator_iff_isBimoduleExtendedOOperator_of_isTrivial
    (lA rA : A →ₗ[R] Module.End R M) (lam κ μ : R) (β α : M →ₗ[R] A) (htriv : IsTrivial M) :
    IsExtendedOOperator lA rA lam κ μ β α ↔ IsBimoduleExtendedOOperator lA rA κ β α := by
  simp only [isExtendedOOperator_iff, isBimoduleExtendedOOperator_iff,
    isEquivalentMass_of_isTrivial lA rA μ β htriv, true_and, htriv _ _, smul_zero, add_zero,
    map_zero]
end EquivalentAndExtendedM

section SelfOps
variable [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- On `(A, L_A, R_A)`, `id` is balanced (Remark 2.20). -/
theorem isBalanced_id :
    IsBalanced (mulLeft R (A := A)) (mulRight R (A := A)) (LinearMap.id : A →ₗ[R] A) :=
  fun _ _ ↦ rfl
/-- On `(A, L_A, R_A)`, `id` is `A`-invariant of every mass `κ` (Remark 2.20). -/
theorem isAInvariant_id (κ : R) :
    IsAInvariant (mulLeft R (A := A)) (mulRight R (A := A)) κ (LinearMap.id : A →ₗ[R] A) :=
  isAInvariant_of_isBimoduleHom (isBimoduleHom_id _ _) κ
/-- On `(A, L_A, R_A)`, `id` is a balanced `A`-bimodule homomorphism. -/
theorem isBalancedBimoduleHom_id :
    IsBalancedBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (LinearMap.id : A →ₗ[R] A) :=
  ⟨isBalanced_id, isBimoduleHom_id _ _⟩
/-- On `(A, *, L_A, R_A)`, any `A`-invariant map of mass `μ` is equivalent of mass `μ`. -/
theorem isEquivalentMass_of_isAInvariant_self {μ : R} {β : A →ₗ[R] A}
    (hβ : IsAInvariant (mulLeft R (A := A)) (mulRight R (A := A)) μ β) :
    IsEquivalentMass (mulLeft R (A := A)) (mulRight R (A := A)) μ β := by
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · change μ • (β (u * v) * w) = μ • ((β u * v) * w)
    rw [← smul_mul_assoc, ← smul_mul_assoc]; exact congrArg (· * w) (hβ.2 v u).symm
  · change μ • (u * β (v * w)) = μ • (u * (v * β w))
    rw [← mul_smul_comm, ← mul_smul_comm]; exact congrArg (u * ·) (hβ.1 v w).symm
/-- On `(A, *, L_A, R_A)`, any `A`-bimodule endomorphism is equivalent of every mass `μ`. -/
theorem isEquivalentMass_of_isBimoduleHom_self {β : A →ₗ[R] A}
    (hβ : IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β)
    (μ : R) : IsEquivalentMass (mulLeft R (A := A)) (mulRight R (A := A)) μ β :=
  isEquivalentMass_of_isAInvariant_self (isAInvariant_of_isBimoduleHom hβ μ)
/-- On `(A, *, L_A, R_A)`, `id` is equivalent of every mass `μ` (Remark 2.20). -/
theorem isEquivalentMass_id (μ : R) :
    IsEquivalentMass (mulLeft R (A := A)) (mulRight R (A := A)) μ (LinearMap.id : A →ₗ[R] A) :=
  isEquivalentMass_of_isBimoduleHom_self (isBimoduleHom_id _ _) μ
end SelfOps
end DefExtendedOOp

section AInvariantField
variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [AddCommGroup V] [Module K V]

/-- Over a field `K`, `A`-invariance of mass `κ ≠ 0` coincides with `IsBimoduleHom`
(Def. 2.19(ii)). -/
theorem isAInvariant_iff_isBimoduleHom_of_ne_zero {lA rA : A →ₗ[K] Module.End K V} {κ : K}
    {β : V →ₗ[K] A} (hκ : κ ≠ 0) :
    IsAInvariant lA rA κ β ↔ IsBimoduleHom lA rA (mulLeft K) (mulRight K) β :=
  isAInvariant_iff_isBimoduleHom_of_isSMulRegular fun _ _ h ↦ by
    simpa [inv_smul_smul₀ hκ] using congrArg (κ⁻¹ • ·) h
/-- Over a field `K`, an `A`-invariant map of mass `κ ≠ 0` is an `A`-bimodule homomorphism. -/
theorem IsAInvariant.isBimoduleHom_of_ne_zero {lA rA : A →ₗ[K] Module.End K V} {κ : K}
    {β : V →ₗ[K] A} (hβ : IsAInvariant lA rA κ β) (hκ : κ ≠ 0) :
    IsBimoduleHom lA rA (mulLeft K) (mulRight K) β :=
  (isAInvariant_iff_isBimoduleHom_of_ne_zero hκ).mp hβ
end AInvariantField

/-! ### 2. Bilinear Carrier, Proposition 2.21, Remark 2.22 & Corollary 2.23 -/

/-- Data-only carrier equipping an `R`-module `W` with an `R`-bilinear product
`μ : W →ₗ[R] W →ₗ[R] W`. -/
@[ext]
structure BilinCarrier {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (μ : W →ₗ[R] W →ₗ[R] W) where
  /-- Underlying element of `W`. -/
  val : W

namespace BilinCarrier
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {μ : W →ₗ[R] W →ₗ[R] W}
/-- Zero element of `BilinCarrier μ`. -/
instance instZero : Zero (BilinCarrier μ) := ⟨⟨0⟩⟩
/-- Inhabited instance on `BilinCarrier μ`. -/
instance instInhabited : Inhabited (BilinCarrier μ) := ⟨0⟩
/-- Addition on `BilinCarrier μ`. -/
instance instAdd : Add (BilinCarrier μ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `BilinCarrier μ`. -/
instance instNeg : Neg (BilinCarrier μ) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `BilinCarrier μ`. -/
instance instSub : Sub (BilinCarrier μ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `BilinCarrier μ`. -/
instance instSMul {S : Type*} [SMul S W] : SMul S (BilinCarrier μ) := ⟨fun s x ↦ ⟨s • x.val⟩⟩
/-- Bilinear multiplication `x * y = ⟨μ x.val y.val⟩`. -/
instance instMul : Mul (BilinCarrier μ) := ⟨fun x y ↦ ⟨μ x.val y.val⟩⟩
@[simp, grind =] theorem zero_val : (0 : BilinCarrier μ).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : BilinCarrier μ) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : BilinCarrier μ) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : BilinCarrier μ) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val {S : Type*} [SMul S W] (s : S) (x : BilinCarrier μ) :
    (s • x).val = s • x.val := rfl
@[simp, grind =] theorem mul_val (x y : BilinCarrier μ) : (x * y).val = μ x.val y.val := rfl
/-- Additive commutative group structure on `BilinCarrier μ`. -/
instance instAddCommGroup : AddCommGroup (BilinCarrier μ) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ BilinCarrier.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `BilinCarrier μ`. -/
instance instModule : Module R (BilinCarrier μ) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ BilinCarrier.ext) (fun _ _ ↦ rfl)
/-- Non-unital nonassociative ring structure on `BilinCarrier μ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinCarrier μ) where
  left_distrib x y z := BilinCarrier.ext (map_add (μ x.val) y.val z.val)
  right_distrib x y z := BilinCarrier.ext <| by simp [map_add]
  zero_mul x := BilinCarrier.ext <| by simp
  mul_zero x := BilinCarrier.ext <| by simp
/-- Left scalar compatibility on `BilinCarrier μ`. -/
instance instIsScalarTower : IsScalarTower R (BilinCarrier μ) (BilinCarrier μ) where
  smul_assoc r x y := BilinCarrier.ext <| by change ((r • x) * y).val = (r • (x * y)).val; simp
/-- Right scalar compatibility on `BilinCarrier μ`. -/
instance instSMulCommClass : SMulCommClass R (BilinCarrier μ) (BilinCarrier μ) where
  smul_comm r x y := BilinCarrier.ext <| by change (r • (x * y)).val = (x * (r • y)).val; simp
/-- Canonical `R`-linear unwrapping map `BilinCarrier μ →ₗ[R] W`. -/
def toVal : BilinCarrier μ →ₗ[R] W := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear wrapping map `W →ₗ[R] BilinCarrier μ`. -/
def ofVal : W →ₗ[R] BilinCarrier μ := ⟨⟨fun w ↦ ⟨w⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem toVal_apply (x : BilinCarrier μ) : toVal x = x.val := rfl
@[simp, grind =] theorem ofVal_apply (w : W) : (ofVal w : BilinCarrier μ).val = w := rfl
/-- Transport of an `A`-action `φ` to `BilinCarrier μ`. -/
def transportAct {A : Type*} [AddCommGroup A] [Module R A] (μ : W →ₗ[R] W →ₗ[R] W)
    (φ : A →ₗ[R] Module.End R W) : A →ₗ[R] Module.End R (BilinCarrier μ) where
  toFun a := ofVal.comp ((φ a).comp toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
@[simp, grind =] theorem transportAct_apply_val {A : Type*} [AddCommGroup A] [Module R A]
    (μ : W →ₗ[R] W →ₗ[R] W) (φ : A →ₗ[R] Module.End R W) (a : A) (x : BilinCarrier μ) :
    (transportAct μ φ a x).val = φ a x.val := rfl
/-- The zero bilinear carrier `BilinCarrier 0` has trivial multiplication. -/
theorem isTrivial_zero : IsTrivial (BilinCarrier (0 : W →ₗ[R] W →ₗ[R] W)) :=
  fun _ _ ↦ BilinCarrier.ext rfl
/-- Transporting an Osborn Novikov bimodule `(lA, rA)` to `BilinCarrier μ` preserves
`IsBimodule`. -/
theorem isBimodule_transportAct {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (μ : W →ₗ[R] W →ₗ[R] W) {lA rA : A →ₗ[R] Module.End R W} [h : IsBimodule lA rA] :
    IsBimodule (transportAct μ lA) (transportAct μ rA) where
  lA_comm_mul a b x := BilinCarrier.ext <| h.lA_comm_mul a b x.val
  lA_rA_comm a b x := BilinCarrier.ext <| h.lA_rA_comm a b x.val
  lA_mul a b x := BilinCarrier.ext <| h.lA_mul a b x.val
  rA_comm a b x := BilinCarrier.ext <| h.rA_comm a b x.val
/-- Congruence of `IsLeftNovikovMul` for equal bilinear products on `BilinCarrier`. -/
theorem isLeftNovikovMul_congr {μ₁ μ₂ : W →ₗ[R] W →ₗ[R] W} (h : μ₁ = μ₂) :
    IsLeftNovikovMul (BilinCarrier μ₁) ↔ IsLeftNovikovMul (BilinCarrier μ₂) := by subst h; rfl
end BilinCarrier

section InducedMuls
section Ops
variable {R A M V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [AddCommGroup V] [Module R V]

/-- Induced binary product `u * v = lA (α u) v + rA (α v) u + lam • (u * v)` (Eq. `*Nov`). -/
def extendedMul (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) (u v : M) : M :=
  lA (α u) v + rA (α v) u + lam • (u * v)
/-- Definitional formula for `extendedMul`. -/
theorem extendedMul_def (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) (u v : M) :
    extendedMul lA rA lam α u v = lA (α u) v + rA (α v) u + lam • (u * v) := rfl
/-- Double-operator product `u ⋄ v = lA (δp u) v + rA (δm v) u + lam • (u * v)`
(Eq. `double Nov`). -/
def doubleMul (lA rA : A →ₗ[R] Module.End R M) (lam : R) (δp δm : M →ₗ[R] A) (u v : M) : M :=
  lA (δp u) v + rA (δm v) u + lam • (u * v)
/-- Definitional formula for `doubleMul`. -/
theorem doubleMul_def (lA rA : A →ₗ[R] Module.End R M) (lam : R) (δp δm : M →ₗ[R] A) (u v : M) :
    doubleMul lA rA lam δp δm u v = lA (δp u) v + rA (δm v) u + lam • (u * v) := rfl
/-- Pure-bimodule induced binary product `u * v = lA (α u) v + rA (α v) u` (no `[Mul V]`). -/
def bimoduleExtendedMul (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) (u v : V) : V :=
  lA (α u) v + rA (α v) u
/-- Definitional formula for `bimoduleExtendedMul`. -/
theorem bimoduleExtendedMul_def (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) (u v : V) :
    bimoduleExtendedMul lA rA α u v = lA (α u) v + rA (α v) u := rfl
/-- When `β` is balanced, `doubleMul lA rA lam (α + β) (α - β) = extendedMul lA rA lam α`. -/
theorem doubleMul_add_sub_eq_extendedMul {lA rA : A →ₗ[R] Module.End R M} {β : M →ₗ[R] A}
    (hβ : IsBalanced lA rA β) (lam : R) (α : M →ₗ[R] A) (u v : M) :
    doubleMul lA rA lam (α + β) (α - β) u v = extendedMul lA rA lam α u v := by
  have hb := hβ u v
  simp only [doubleMul_def, extendedMul_def, LinearMap.add_apply, LinearMap.sub_apply, map_add,
    map_sub]; grind

/-- Bundled `R`-bilinear map for `doubleMul`. -/
def doubleMulBilin [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (δp δm : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (doubleMul lA rA lam δp δm)
    (fun u₁ u₂ v ↦ by
      simp only [doubleMul_def, map_add, LinearMap.add_apply, add_mul, smul_add]; abel)
    (fun r u v ↦ by
      simp only [doubleMul_def, map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add,
        smul_smul, mul_comm lam r])
    (fun u v₁ v₂ ↦ by
      simp only [doubleMul_def, map_add, LinearMap.add_apply, mul_add, smul_add]; abel)
    (fun r u v ↦ by
      simp only [doubleMul_def, map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add,
        smul_smul, mul_comm r lam])
@[simp, grind =] theorem doubleMulBilin_apply [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (δp δm : M →ₗ[R] A) (u v : M) :
    doubleMulBilin lA rA lam δp δm u v = doubleMul lA rA lam δp δm u v := rfl
/-- Bundled `R`-bilinear map for `extendedMul` (specialization `δp = δm = α`). -/
abbrev extendedMulBilin [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  doubleMulBilin lA rA lam α α
/-- Bundled `R`-bilinear map for `bimoduleExtendedMul` (no `[Mul V]`). -/
def bimoduleExtendedMulBilin (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :
    V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (bimoduleExtendedMul lA rA α)
    (fun u₁ u₂ v ↦ by simp only [bimoduleExtendedMul_def, map_add, LinearMap.add_apply]; abel)
    (fun r u v ↦ by simp only [bimoduleExtendedMul_def, map_smul, LinearMap.smul_apply, smul_add])
    (fun u v₁ v₂ ↦ by simp only [bimoduleExtendedMul_def, map_add, LinearMap.add_apply]; abel)
    (fun r u v ↦ by simp only [bimoduleExtendedMul_def, map_smul, LinearMap.smul_apply, smul_add])
@[simp, grind =] theorem bimoduleExtendedMulBilin_apply (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (u v : V) :
    bimoduleExtendedMulBilin lA rA α u v = bimoduleExtendedMul lA rA α u v := rfl

/-- Data-only carrier `(M, *)` equipped with `extendedMul lA rA lam α`. -/
abbrev ExtendedMulAlg [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) :=
  BilinCarrier (extendedMulBilin lA rA lam α)
/-- Data-only carrier `(M, ⋄)` equipped with `doubleMul lA rA lam δp δm`. -/
abbrev DoubleMulAlg [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (δp δm : M →ₗ[R] A) :=
  BilinCarrier (doubleMulBilin lA rA lam δp δm)
/-- Data-only carrier `(V, *)` equipped with `bimoduleExtendedMul lA rA α` (no `[Mul V]`). -/
abbrev BimoduleExtendedMulAlg (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :=
  BilinCarrier (bimoduleExtendedMulBilin lA rA α)
end Ops

section SymmAntisymm
variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
/-- Symmetrizer `α = (δp + δm) / 2` of `δp, δm : V →ₗ[K] A` (Eq. `a and b`). -/
def symmetrizer (δp δm : V →ₗ[K] A) : V →ₗ[K] A := (2 : K)⁻¹ • (δp + δm)
/-- Antisymmetrizer `β = (δp - δm) / 2` of `δp, δm : V →ₗ[K] A` (Eq. `a and b`). -/
def antisymmetrizer (δp δm : V →ₗ[K] A) : V →ₗ[K] A := (2 : K)⁻¹ • (δp - δm)
/-- Recovering `δp = symmetrizer δp δm + antisymmetrizer δp δm` when `2 ≠ 0` in `K`. -/
theorem symmetrizer_add_antisymmetrizer [NeZero (2 : K)] (δp δm : V →ₗ[K] A) :
    symmetrizer δp δm + antisymmetrizer δp δm = δp := by
  ext v; simp only [symmetrizer, antisymmetrizer, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, ← smul_add]
  rw [show δp v + δm v + (δp v - δm v) = (2 : K) • δp v by rw [two_smul]; abel,
    inv_smul_smul₀ (NeZero.ne 2)]
/-- Recovering `δm = symmetrizer δp δm - antisymmetrizer δp δm` when `2 ≠ 0` in `K`. -/
theorem symmetrizer_sub_antisymmetrizer [NeZero (2 : K)] (δp δm : V →ₗ[K] A) :
    symmetrizer δp δm - antisymmetrizer δp δm = δm := by
  ext v; simp only [symmetrizer, antisymmetrizer, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, ← smul_sub]
  rw [show δp v + δm v - (δp v - δm v) = (2 : K) • δm v by rw [two_smul]; abel,
    inv_smul_smul₀ (NeZero.ne 2)]
end SymmAntisymm

section Prop221
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M]

/-- Right-commutator expansion for `extendedMul` (Proposition 2.21). -/
theorem extendedMul_right_comm_sub {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA]
    (lam : R) (α : M →ₗ[R] A) (u v w : M) :
    extendedMul lA rA lam α (extendedMul lA rA lam α u v) w -
      extendedMul lA rA lam α (extendedMul lA rA lam α u w) v =
      lA (α (extendedMul lA rA lam α u v) - α u * α v) w -
        lA (α (extendedMul lA rA lam α u w) - α u * α w) v := by
  have h1 := h.rA_comm (α w) (α v) u; have h2 := h.lA_mul (α u) (α w) v
  have h3 := h.lA_mul (α u) (α v) w; have h4 := h.rA_mul_assoc (α w) u v
  have h5 := h.rA_mul_assoc (α v) u w; have h6 := h.lA_mul_right_comm (α u) v w
  have h7 := h.mul_right_comm_M u v w
  simp only [extendedMul_def, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    add_mul, smul_mul_assoc, smul_add]; grind

/-- Left pre-Lie associator-symmetry expansion for `extendedMul` (Proposition 2.21). -/
theorem extendedMul_assoc_symm_sub [SMulCommClass R M M] {lA rA : A →ₗ[R] Module.End R M}
    [h : IsBimoduleAlgebra lA rA] (lam : R) (α : M →ₗ[R] A) (u v w : M) :
    (extendedMul lA rA lam α (extendedMul lA rA lam α u v) w -
      extendedMul lA rA lam α u (extendedMul lA rA lam α v w)) -
      (extendedMul lA rA lam α (extendedMul lA rA lam α v u) w -
        extendedMul lA rA lam α v (extendedMul lA rA lam α u w)) =
      lA (α (extendedMul lA rA lam α u v) - α u * α v) w -
        lA (α (extendedMul lA rA lam α v u) - α v * α u) w -
        rA (α (extendedMul lA rA lam α v w) - α v * α w) u +
        rA (α (extendedMul lA rA lam α u w) - α u * α w) v := by
  have h1 := h.lA_comm_mul (α u) (α v) w; rw [map_sub, LinearMap.sub_apply] at h1
  have h2 := h.lA_rA_comm (α u) (α w) v; have h3 := h.lA_rA_comm (α v) (α w) u
  have h4 := congrArg (lam • ·) (h.lA_mul_compat (α u) v w)
  have h5 := congrArg (lam • ·) (h.lA_mul_compat (α v) u w)
  have h6 := congrArg (lam • ·) (h.rA_mul_symm (α w) u v)
  have h7 := congrArg ((lam * lam) • ·) (h.assoc_symm_M u v w)
  simp only [associator_apply, smul_sub] at h4 h5 h6 h7
  simp only [extendedMul_def, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; grind

/-- **Proposition 2.21**: `(M, *)` defined by `extendedMul lA rA lam α` is a left
Novikov algebra iff Eqs. (`*con1`) and (`*con2`) hold. -/
theorem isLeftNovikovMul_extendedMulAlg_iff [SMulCommClass R M M] {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] (lam : R) (α : M →ₗ[R] A) :
    IsLeftNovikovMul (ExtendedMulAlg lA rA lam α) ↔
      (∀ u v w : M,
        lA (α (extendedMul lA rA lam α u v) - α u * α v) w =
          lA (α (extendedMul lA rA lam α u w) - α u * α w) v) ∧
        (∀ u v w : M,
          lA (α (extendedMul lA rA lam α u v) - α u * α v) w -
            lA (α (extendedMul lA rA lam α v u) - α v * α u) w =
            rA (α (extendedMul lA rA lam α v w) - α v * α w) u -
              rA (α (extendedMul lA rA lam α u w) - α u * α w) v) := by
  have hm : ∀ u v, doubleMul lA rA lam α α u v = extendedMul lA rA lam α u v := fun _ _ ↦ rfl
  refine ⟨fun ⟨hass, hrc⟩ ↦ ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩,
    fun ⟨hc1, hc2⟩ ↦ ⟨fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext ?_,
      fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext ?_⟩⟩
  · have h0 := sub_eq_zero.mpr (congrArg BilinCarrier.val (hrc ⟨u⟩ ⟨v⟩ ⟨w⟩))
    simp only [BilinCarrier.mul_val, doubleMulBilin_apply, hm] at h0
    rw [extendedMul_right_comm_sub] at h0; exact sub_eq_zero.mp h0
  · have h0 := sub_eq_zero.mpr (congrArg BilinCarrier.val (hass ⟨u⟩ ⟨v⟩ ⟨w⟩))
    simp only [associator_apply, BilinCarrier.sub_val, BilinCarrier.mul_val,
      doubleMulBilin_apply, hm] at h0; rw [extendedMul_assoc_symm_sub] at h0; grind
  · simp only [associator_apply, BilinCarrier.sub_val, BilinCarrier.mul_val,
      doubleMulBilin_apply, hm]
    apply sub_eq_zero.mp; rw [extendedMul_assoc_symm_sub]; have hc := hc2 u v w; grind
  · simp only [BilinCarrier.mul_val, doubleMulBilin_apply, hm]
    apply sub_eq_zero.mp; rw [extendedMul_right_comm_sub]; exact sub_eq_zero.mpr (hc1 u v w)

/-- **Remark 2.22**: every weighted $\mathcal{O}$-operator `α` induces a left Novikov algebra
structure on `ExtendedMulAlg lA rA lam α`. -/
theorem IsOOperator.isLeftNovikovMul_extendedMulAlg [SMulCommClass R M M]
    {lA rA : A →ₗ[R] Module.End R M} [IsBimoduleAlgebra lA rA] {lam : R} {α : M →ₗ[R] A}
    (hα : IsOOperator lA rA lam α) : IsLeftNovikovMul (ExtendedMulAlg lA rA lam α) := by
  rw [isLeftNovikovMul_extendedMulAlg_iff]
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩ <;>
    simp only [extendedMul_def, ← hα _ _, sub_self, map_zero, LinearMap.zero_apply]
/-- **Corollary 2.23 (commutative ring form)**: for `δp = α + β` and `δm = α - β` with `β`
balanced, `DoubleMulAlg lA rA lam (α + β) (α - β)` is left Novikov iff `ExtendedMulAlg` is. -/
theorem isLeftNovikovMul_doubleMulAlg_add_sub_iff [SMulCommClass R M M]
    {lA rA : A →ₗ[R] Module.End R M} {β : M →ₗ[R] A}
    (hβ : IsBalanced lA rA β) (lam : R) (α : M →ₗ[R] A) :
    IsLeftNovikovMul (DoubleMulAlg lA rA lam (α + β) (α - β)) ↔
      IsLeftNovikovMul (ExtendedMulAlg lA rA lam α) :=
  BilinCarrier.isLeftNovikovMul_congr <|
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ doubleMul_add_sub_eq_extendedMul hβ lam α u v
end Prop221

section Cor223Field
variable {K A M : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing M] [Module K M] [IsScalarTower K M M] [SMulCommClass K M M]
/-- **Corollary 2.23**: over a field `K` with `2 ≠ 0`, if `β = (δp - δm) / 2` is balanced, then
`(M, ⋄)` is a left Novikov algebra iff `α = (δp + δm) / 2` satisfies Eqs. (`*con1`) & (`*con2`). -/
theorem isLeftNovikovMul_doubleMulAlg_iff {lA rA : A →ₗ[K] Module.End K M}
    [IsBimoduleAlgebra lA rA] {δp δm : M →ₗ[K] A}
    (hβ : IsBalanced lA rA (antisymmetrizer δp δm)) (lam : K) :
    IsLeftNovikovMul (DoubleMulAlg lA rA lam δp δm) ↔
      let α := symmetrizer δp δm
      (∀ u v w : M,
        lA (α (extendedMul lA rA lam α u v) - α u * α v) w =
          lA (α (extendedMul lA rA lam α u w) - α u * α w) v) ∧
        (∀ u v w : M,
          lA (α (extendedMul lA rA lam α u v) - α u * α v) w -
            lA (α (extendedMul lA rA lam α v u) - α v * α u) w =
            rA (α (extendedMul lA rA lam α v w) - α v * α w) u -
              rA (α (extendedMul lA rA lam α u w) - α u * α w) v) := by
  have heq : doubleMulBilin lA rA lam δp δm = extendedMulBilin lA rA lam (symmetrizer δp δm) := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    have h1 := doubleMul_add_sub_eq_extendedMul hβ lam (symmetrizer δp δm) u v
    rwa [symmetrizer_add_antisymmetrizer, symmetrizer_sub_antisymmetrizer] at h1
  exact (BilinCarrier.isLeftNovikovMul_congr heq).trans
    (isLeftNovikovMul_extendedMulAlg_iff lam (symmetrizer δp δm))
end Cor223Field

section Prop221Bimodule
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Pure-bimodule version of Proposition 2.21 for `(V, lA, rA)` without `[Mul V]`. -/
theorem isLeftNovikovMul_bimoduleExtendedMulAlg_iff {lA rA : A →ₗ[R] Module.End R V}
    [IsBimodule lA rA] (α : V →ₗ[R] A) :
    IsLeftNovikovMul (BimoduleExtendedMulAlg lA rA α) ↔
      (∀ u v w : V,
        lA (α (bimoduleExtendedMul lA rA α u v) - α u * α v) w =
          lA (α (bimoduleExtendedMul lA rA α u w) - α u * α w) v) ∧
        (∀ u v w : V,
          lA (α (bimoduleExtendedMul lA rA α u v) - α u * α v) w -
            lA (α (bimoduleExtendedMul lA rA α v u) - α v * α u) w =
            rA (α (bimoduleExtendedMul lA rA α v w) - α v * α w) u -
              rA (α (bimoduleExtendedMul lA rA α u w) - α u * α w) v) := by
  let l0 := BilinCarrier.transportAct (0 : V →ₗ[R] V →ₗ[R] V) lA
  let r0 := BilinCarrier.transportAct (0 : V →ₗ[R] V →ₗ[R] V) rA
  let _ : IsBimoduleAlgebra l0 r0 :=
    (BilinCarrier.isBimodule_transportAct (0 : V →ₗ[R] V →ₗ[R] V)).isBimoduleAlgebra_of_isTrivial
      BilinCarrier.isTrivial_zero
  let α0 : BilinCarrier (0 : V →ₗ[R] V →ₗ[R] V) →ₗ[R] A := α.comp BilinCarrier.toVal
  have hm : ∀ u v : V, (doubleMul l0 r0 (0 : R) α0 α0 ⟨u⟩ ⟨v⟩).val =
      bimoduleExtendedMul lA rA α u v := fun u v ↦ by
    simp [doubleMul_def, bimoduleExtendedMul_def, l0, r0, α0]
  let p (x : ExtendedMulAlg l0 r0 (0 : R) α0) : V := x.val.val
  have hcar : IsLeftNovikovMul (BimoduleExtendedMulAlg lA rA α) ↔
      IsLeftNovikovMul (ExtendedMulAlg l0 r0 (0 : R) α0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩ ↦ BilinCarrier.ext (BilinCarrier.ext <| by
        simpa [associator_apply, hm] using congrArg BilinCarrier.val (h1 ⟨u⟩ ⟨v⟩ ⟨w⟩)),
      fun ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩ ↦ BilinCarrier.ext (BilinCarrier.ext <| by
        simpa [hm] using congrArg BilinCarrier.val (h2 ⟨u⟩ ⟨v⟩ ⟨w⟩))⟩,
     fun ⟨h1, h2⟩ ↦ ⟨fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
        simpa [associator_apply, hm, p] using congrArg p (h1 ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩),
      fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
        simpa [hm, p] using congrArg p (h2 ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩)⟩⟩
  rw [hcar, isLeftNovikovMul_extendedMulAlg_iff (lA := l0) (rA := r0) (0 : R) α0]
  have he : ∀ u v : V, (extendedMul l0 r0 (0 : R) α0 ⟨u⟩ ⟨v⟩).val =
      bimoduleExtendedMul lA rA α u v := hm
  exact ⟨fun ⟨hc1, hc2⟩ ↦
      ⟨fun u v w ↦ by simpa [l0, α0, he] using congrArg BilinCarrier.val (hc1 ⟨u⟩ ⟨v⟩ ⟨w⟩),
       fun u v w ↦ by simpa [l0, r0, α0, he] using congrArg BilinCarrier.val (hc2 ⟨u⟩ ⟨v⟩ ⟨w⟩)⟩,
    fun ⟨hc1, hc2⟩ ↦
      ⟨fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by simpa [l0, α0, he] using hc1 u v w,
       fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by simpa [l0, r0, α0, he] using hc2 u v w⟩⟩

/-- Pure-bimodule version of Remark 2.22. -/
theorem IsBimoduleOOperator.isLeftNovikovMul_bimoduleExtendedMulAlg
    {lA rA : A →ₗ[R] Module.End R V} [IsBimodule lA rA] {α : V →ₗ[R] A}
    (hα : IsBimoduleOOperator lA rA α) : IsLeftNovikovMul (BimoduleExtendedMulAlg lA rA α) := by
  rw [isLeftNovikovMul_bimoduleExtendedMulAlg_iff]
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩ <;>
    simp only [bimoduleExtendedMul_def, ← hα _ _, sub_self, map_zero, LinearMap.zero_apply]
end Prop221Bimodule
end InducedMuls

/-! ### 3. Theorem 2.24: Extended $\mathcal{O}$-Operators and Homomorphism Criteria -/

section Thm224
section HelperIdentities
variable {R A V M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [NonUnitalNonAssocRing M] [Module R M]
/-- For balanced `β`, `lA (β u * β v) w = lA (β u * β w) v`. -/
theorem lA_mul_balanced_right_comm {lA rA : A →ₗ[R] Module.End R V} [h : IsBimodule lA rA]
    {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β) (u v w : V) :
    lA (β u * β v) w = lA (β u * β w) v := by
  rw [h.lA_mul, hbal u w, h.rA_comm, ← hbal u v, ← h.lA_mul]
/-- For balanced, `A`-invariant `β` of mass `κ`, the `κ`-scaled commutator identity holds. -/
theorem smul_lA_comm_balanced_aInvariant {lA rA : A →ₗ[R] Module.End R V} [h : IsBimodule lA rA]
    {κ : R} {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β) (hinv : IsAInvariant lA rA κ β)
    (u v w : V) :
    κ • lA (β u * β v) w - κ • lA (β v * β u) w =
      κ • rA (β v * β w) u - κ • rA (β u * β w) v := by
  have h1 := h.lA_comm_mul (β u) (β v) w; rw [map_sub, LinearMap.sub_apply] at h1
  have h2 := congrArg (κ • ·) h1
  rw [smul_sub, smul_sub, hbal u (lA (β v) w), hbal v (lA (β u) w)] at h2
  have hL : ∀ x y z : V, κ • rA (β (lA (β x) y)) z = κ • rA (β x * β y) z := fun x y z ↦ by
    rw [← LinearMap.smul_apply, ← map_smul, ← hinv.1 (β x) y, map_smul, LinearMap.smul_apply]
  rw [hL v w u, hL u w v] at h2; exact h2
/-- For equivalent `β` of mass `μ`, `μ • lA (β (u * v)) w = μ • lA (β (u * w)) v`. -/
theorem smul_lA_equiv_right_comm {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA]
    {μ : R} {β : M →ₗ[R] A} (heq : IsEquivalentMass lA rA μ β) (u v w : M) :
    μ • lA (β (u * v)) w = μ • lA (β (u * w)) v := by
  rw [heq.1 u v w, h.lA_mul_right_comm (β u) v w, ← heq.1 u w v]
/-- For balanced, equivalent `β` of mass `μ`, the `μ`-scaled commutator identity holds. -/
theorem smul_lA_comm_balanced_equiv {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA]
    {μ : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β) (heq : IsEquivalentMass lA rA μ β)
    (u v w : M) :
    μ • lA (β (u * v)) w - μ • lA (β (v * u)) w =
      μ • rA (β (v * w)) u - μ • rA (β (u * w)) v := by
  have hc := congrArg (μ • ·) (h.lA_mul_compat (β u) v w); simp only [smul_sub] at hc
  calc μ • lA (β (u * v)) w - μ • lA (β (v * u)) w
      = μ • (lA (β u) v * w) - μ • (rA (β u) v * w) := by rw [heq.1 u v w, heq.1 v u w, hbal v u]
    _ = μ • lA (β u) (v * w) - μ • (v * lA (β u) w) := by grind
    _ = μ • rA (β (v * w)) u - μ • rA (β (u * w)) v := by
        rw [hbal u (v * w), hbal u w, ← heq.2 v u w]
end HelperIdentities

section PartI
variable {R A M V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
  [AddCommGroup V] [Module R V]
/-- **Theorem 2.24(i)**: every extended $\mathcal{O}$-operator `α` induces a
left Novikov algebra structure on `ExtendedMulAlg lA rA lam α`. -/
theorem IsExtendedOOperator.isLeftNovikovMul_extendedMulAlg {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam κ μ : R} {β α : M →ₗ[R] A}
    (hα : IsExtendedOOperator lA rA lam κ μ β α) :
    IsLeftNovikovMul (ExtendedMulAlg lA rA lam α) := by
  obtain ⟨hbal, hinv, heq, hop⟩ := hα
  have hdef : ∀ x y : M, α (extendedMul lA rA lam α x y) - α x * α y =
      -(κ • (β x * β y) + μ • β (x * y)) := fun x y ↦ by
    have h := hop x y; rw [← extendedMul_def] at h; grind
  rw [isLeftNovikovMul_extendedMulAlg_iff]; refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [hdef, map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [lA_mul_balanced_right_comm hbal u v w, smul_lA_equiv_right_comm heq u v w]
  · simp only [hdef, map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    have hκ := smul_lA_comm_balanced_aInvariant hbal hinv u v w
    have hμ := smul_lA_comm_balanced_equiv hbal heq u v w; grind
/-- Promoted `LeftNovikovRing` structure on `ExtendedMulAlg lA rA lam α`. -/
@[instance_reducible]
def IsExtendedOOperator.extendedMulAlgLeftNovikovRing {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam κ μ : R} {β α : M →ₗ[R] A}
    (hα : IsExtendedOOperator lA rA lam κ μ β α) : LeftNovikovRing (ExtendedMulAlg lA rA lam α) :=
  hα.isLeftNovikovMul_extendedMulAlg.toLeftNovikovRing
/-- Promoted `LeftNovikovAlgebra R` structure on `ExtendedMulAlg lA rA lam α`. -/
@[instance_reducible]
def IsExtendedOOperator.extendedMulAlgLeftNovikovAlgebra {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam κ μ : R} {β α : M →ₗ[R] A}
    (hα : IsExtendedOOperator lA rA lam κ μ β α) :
    @LeftNovikovAlgebra R (ExtendedMulAlg lA rA lam α) _ hα.extendedMulAlgLeftNovikovRing :=
  hα.isLeftNovikovMul_extendedMulAlg.toLeftNovikovAlgebra
/-- Pure-bimodule version of Theorem 2.24(i) (no `[Mul V]`). -/
theorem IsBimoduleExtendedOOperator.isLeftNovikovMul_bimoduleExtendedMulAlg
    {lA rA : A →ₗ[R] Module.End R V} [IsBimodule lA rA] {κ : R} {β α : V →ₗ[R] A}
    (hα : IsBimoduleExtendedOOperator lA rA κ β α) :
    IsLeftNovikovMul (BimoduleExtendedMulAlg lA rA α) := by
  obtain ⟨hbal, hinv, hop⟩ := hα
  have hdef : ∀ x y : V, α (bimoduleExtendedMul lA rA α x y) - α x * α y = -(κ • (β x * β y)) :=
    fun x y ↦ by have h := hop x y; rw [← bimoduleExtendedMul_def] at h; grind
  rw [isLeftNovikovMul_bimoduleExtendedMulAlg_iff]; refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [hdef, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
    rw [lA_mul_balanced_right_comm hbal u v w]
  · simp only [hdef, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
    have hκ := smul_lA_comm_balanced_aInvariant hbal hinv u v w; grind
end PartI

section PartII
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [NonUnitalNonAssocRing M] [Module R M]
/-- Sign-unified Theorem 2.24(ii) (`s * s = 1`): for an `A`-bimodule homomorphism `β`, Eq.
(`a ext b`) at mass `(-1, s * lam)` holds iff `α + s • β` intertwines `extendedMul` with `*`. -/
theorem isExtendedOOperatorEq_neg_one_sign_iff {lA rA : A →ₗ[R] Module.End R M} {β : M →ₗ[R] A}
    (hβ : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (lam : R) {s : R} (hs : s * s = 1)
    (α : M →ₗ[R] A) :
    IsExtendedOOperatorEq lA rA lam (-1 : R) (s * lam) β α ↔
      ∀ u v : M, (α + s • β) u * (α + s • β) v = (α + s • β) (extendedMul lA rA lam α u v) := by
  refine forall₂_congr fun u v ↦ ?_
  have hL : β (lA (α u) v) = α u * β v := hβ.map_lA (α u) v
  have hR : β (rA (α v) u) = β u * α v := hβ.map_rA (α v) u
  simp only [extendedMul_def, LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_add, smul_smul, hL, hR, hs,
    neg_smul, one_smul, mul_comm lam s]; constructor <;> intro h <;> grind
/-- **Theorem 2.24(ii) (`+` sign)**: Eq. (`a ext b`) at `κ = -1, μ = lam` holds iff `α + β`
intertwines `extendedMul` with `*` on `A`. -/
theorem isExtendedOOperatorEq_neg_one_pos_iff {lA rA : A →ₗ[R] Module.End R M} {β : M →ₗ[R] A}
    (hβ : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (lam : R) (α : M →ₗ[R] A) :
    IsExtendedOOperatorEq lA rA lam (-1 : R) lam β α ↔
      ∀ u v : M, (α + β) u * (α + β) v = (α + β) (extendedMul lA rA lam α u v) := by
  simpa only [one_mul, one_smul] using
    isExtendedOOperatorEq_neg_one_sign_iff hβ lam (s := (1 : R)) (one_mul 1) α
/-- **Theorem 2.24(ii) (`-` sign)**: Eq. (`a ext b`) at `κ = -1, μ = -lam` holds iff `α - β`
intertwines `extendedMul` with `*` on `A`. -/
theorem isExtendedOOperatorEq_neg_one_neg_iff {lA rA : A →ₗ[R] Module.End R M} {β : M →ₗ[R] A}
    (hβ : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (lam : R) (α : M →ₗ[R] A) :
    IsExtendedOOperatorEq lA rA lam (-1 : R) (-lam) β α ↔
      ∀ u v : M, (α - β) u * (α - β) v = (α - β) (extendedMul lA rA lam α u v) := by
  simpa only [neg_one_mul, neg_one_smul, ← sub_eq_add_neg] using
    isExtendedOOperatorEq_neg_one_sign_iff hβ lam (s := (-1 : R)) (by ring) α
end PartII
end Thm224

/-! ### 4. Theorem 2.25 & Corollary 2.26: Twisted $A$-Bimodule Novikov Algebras -/

section Thm225
section TwistedOps
variable {R A M V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [AddCommGroup V] [Module R V]
/-- Twisted multiplication `u ·_c v = lam • (u * v) + c • lA (β u) v` (`c = ∓2` for `·_±`). -/
def twistedMul (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) (u v : M) : M :=
  lam • (u * v) + c • lA (β u) v
/-- Definitional formula for `twistedMul`. -/
theorem twistedMul_def (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) (u v : M) :
    twistedMul lA lam c β u v = lam • (u * v) + c • lA (β u) v := rfl
/-- Plus-twisted product `u ·_+ v = lam • (u * v) - 2 • lA (β u) v` (Eq. `+-def`). -/
abbrev twistedMulPlus (lA : A →ₗ[R] Module.End R M) (lam : R) (β : M →ₗ[R] A) : M → M → M :=
  twistedMul lA lam (-2 : R) β
/-- Minus-twisted product `u ·_- v = lam • (u * v) + 2 • lA (β u) v` (Eq. `+-def`). -/
abbrev twistedMulMinus (lA : A →ₗ[R] Module.End R M) (lam : R) (β : M →ₗ[R] A) : M → M → M :=
  twistedMul lA lam (2 : R) β
/-- Explicit subtraction form of `twistedMulPlus`. -/
theorem twistedMulPlus_apply (lA : A →ₗ[R] Module.End R M) (lam : R) (β : M →ₗ[R] A) (u v : M) :
    twistedMulPlus lA lam β u v = lam • (u * v) - (2 : R) • lA (β u) v := by
  simp only [twistedMulPlus, twistedMul_def, neg_smul, sub_eq_add_neg]
/-- Explicit addition form of `twistedMulMinus`. -/
theorem twistedMulMinus_apply (lA : A →ₗ[R] Module.End R M) (lam : R) (β : M →ₗ[R] A) (u v : M) :
    twistedMulMinus lA lam β u v = lam • (u * v) + (2 : R) • lA (β u) v := rfl
/-- Pure-bimodule twisted product `u ·_c v = c • lA (β u) v` (Eq. `V:+-def`, `c = ∓2`). -/
def bimoduleTwistedMul (lA : A →ₗ[R] Module.End R V) (c : R) (β : V →ₗ[R] A) (u v : V) : V :=
  c • lA (β u) v
/-- Bundled `R`-bilinear map for `twistedMul`. -/
def twistedMulBilin [IsScalarTower R M M] [SMulCommClass R M M]
    (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (twistedMul lA lam c β)
    (fun u₁ u₂ v ↦ by
      simp only [twistedMul_def, map_add, LinearMap.add_apply, add_mul, smul_add]; abel)
    (fun r u v ↦ by
      simp only [twistedMul_def, map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add,
        smul_smul, mul_comm lam r, mul_comm c r])
    (fun u v₁ v₂ ↦ by simp only [twistedMul_def, map_add, mul_add, smul_add]; abel)
    (fun r u v ↦ by
      simp only [twistedMul_def, map_smul, mul_smul_comm, smul_add, smul_smul, mul_comm r lam,
        mul_comm r c])
@[simp, grind =] theorem twistedMulBilin_apply [IsScalarTower R M M] [SMulCommClass R M M]
    (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) (u v : M) :
    twistedMulBilin lA lam c β u v = lam • (u * v) + c • lA (β u) v := rfl
/-- Bundled `R`-bilinear map for `bimoduleTwistedMul` (no `[Mul V]`). -/
def bimoduleTwistedMulBilin (lA : A →ₗ[R] Module.End R V) (c : R) (β : V →ₗ[R] A) :
    V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (bimoduleTwistedMul lA c β)
    (fun u₁ u₂ v ↦ by simp only [bimoduleTwistedMul, map_add, LinearMap.add_apply, smul_add])
    (fun r u v ↦ by
      simp only [bimoduleTwistedMul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm c r])
    (fun u v₁ v₂ ↦ by simp only [bimoduleTwistedMul, map_add, smul_add])
    (fun r u v ↦ by simp only [bimoduleTwistedMul, map_smul, smul_smul, mul_comm r c])
@[simp, grind =] theorem bimoduleTwistedMulBilin_apply (lA : A →ₗ[R] Module.End R V) (c : R)
    (β : V →ₗ[R] A) (u v : V) : bimoduleTwistedMulBilin lA c β u v = c • lA (β u) v := rfl
/-- Carrier `(M_c, ·_c)` with twisted product `lam • (u * v) + c • lA (β u) v`. -/
abbrev TwistedBimoduleAlg [IsScalarTower R M M] [SMulCommClass R M M]
    (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) :=
  BilinCarrier (twistedMulBilin lA lam c β)
/-- Left action `lA` transported to `TwistedBimoduleAlg lA lam c β`. -/
abbrev twistedLeftAct [IsScalarTower R M M] [SMulCommClass R M M]
    (lA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) :
    A →ₗ[R] Module.End R (TwistedBimoduleAlg lA lam c β) :=
  BilinCarrier.transportAct (twistedMulBilin lA lam c β) lA
/-- Right action `rA` transported to `TwistedBimoduleAlg lA lam c β`. -/
abbrev twistedRightAct [IsScalarTower R M M] [SMulCommClass R M M]
    (lA rA : A →ₗ[R] Module.End R M) (lam c : R) (β : M →ₗ[R] A) :
    A →ₗ[R] Module.End R (TwistedBimoduleAlg lA lam c β) :=
  BilinCarrier.transportAct (twistedMulBilin lA lam c β) rA
/-- Pure-bimodule twisted carrier `(V_c, ·_c)` with product `c • lA (β u) v` (no `[Mul V]`). -/
abbrev BimoduleTwistedAlg (lA : A →ₗ[R] Module.End R V) (c : R) (β : V →ₗ[R] A) :=
  BilinCarrier (bimoduleTwistedMulBilin lA c β)
/-- Left action `lA` transported to `BimoduleTwistedAlg lA c β`. -/
abbrev bimoduleTwistedLeftAct (lA : A →ₗ[R] Module.End R V) (c : R) (β : V →ₗ[R] A) :
    A →ₗ[R] Module.End R (BimoduleTwistedAlg lA c β) :=
  BilinCarrier.transportAct (bimoduleTwistedMulBilin lA c β) lA
/-- Right action `rA` transported to `BimoduleTwistedAlg lA c β`. -/
abbrev bimoduleTwistedRightAct (lA rA : A →ₗ[R] Module.End R V) (c : R) (β : V →ₗ[R] A) :
    A →ₗ[R] Module.End R (BimoduleTwistedAlg lA c β) :=
  BilinCarrier.transportAct (bimoduleTwistedMulBilin lA c β) rA
end TwistedOps

section Thm225Core
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [NonUnitalNonAssocRing M] [Module R M]
  [IsScalarTower R M M] [SMulCommClass R M M]

/-- **Theorem 2.25(i)**: for a balanced `A`-bimodule homomorphism `β`
equivalent of mass `lam` and any twist scalar `c : R` (`c = ∓2` for `M_±`),
`TwistedBimoduleAlg lA lam c β` is an `A`-bimodule Novikov algebra. -/
theorem isBimoduleAlgebra_twistedBimoduleAlg {lA rA : A →ₗ[R] Module.End R M}
    [h : IsBimoduleAlgebra lA rA] {lam : R} {β : M →ₗ[R] A}
    (hbal : IsBalanced lA rA β) (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β)
    (heq : IsEquivalentMass lA rA lam β) (c : R) :
    IsBimoduleAlgebra (twistedLeftAct lA lam c β) (twistedRightAct lA rA lam c β) where
  toIsBimodule := BilinCarrier.isBimodule_transportAct _
  assoc_symm_M := fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have hM := congrArg ((lam * lam) • ·) (h.assoc_symm_M u v w)
    have hL := congrArg ((c * lam) • ·) (h.lA_mul_compat (β u) v w)
    have hC := h.lA_comm_mul (β u) (β v) w; rw [map_sub, LinearMap.sub_apply] at hC
    have hCc := congrArg ((c * c) • ·) hC
    simp only [associator_apply, smul_sub] at hM hL hCc
    have he1 : (c * lam) • lA (β (u * v)) w = (c * lam) • (lA (β u) v * w) := by
      rw [mul_smul, heq.1 u v w, ← mul_smul]
    have he2 : (c * lam) • lA (β (v * u)) w = (c * lam) • (rA (β u) v * w) := by
      rw [mul_smul, heq.1 v u w, hbal v u, ← mul_smul]
    have he3 : (c * lam) • (u * lA (β v) w) = (c * lam) • lA (β u) (v * w) := by
      rw [hbal v w, mul_smul, ← heq.2 u v w, ← hbal u (v * w), ← mul_smul]
    have he4 : (c * lam) • lA (β v) (u * w) = (c * lam) • (v * lA (β u) w) := by
      rw [hbal v (u * w), mul_smul, heq.2 v u w, ← hbal u w, ← mul_smul]
    have hb1 : β (lA (β u) v) = β u * β v := hhom.map_lA (β u) v
    have hb2 : β (lA (β v) u) = β v * β u := hhom.map_lA (β v) u
    simp only [associator_apply, BilinCarrier.sub_val, BilinCarrier.mul_val, twistedMulBilin_apply,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
      mul_comm lam c, hb1, hb2]; grind
  mul_right_comm_M := fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have h1 := congrArg ((lam * lam) • ·) (h.mul_right_comm_M u v w)
    have h2 := congrArg ((c * lam) • ·) (h.lA_mul_right_comm (β u) v w)
    have h3 : (c * lam) • lA (β (u * v)) w = (c * lam) • lA (β (u * w)) v := by
      rw [mul_smul, smul_lA_equiv_right_comm heq u v w, ← mul_smul]
    have h4 := congrArg ((c * c) • ·) (lA_mul_balanced_right_comm hbal u v w)
    have hb1 : β (lA (β u) v) = β u * β v := hhom.map_lA (β u) v
    have hb2 : β (lA (β u) w) = β u * β w := hhom.map_lA (β u) w
    simp only [BilinCarrier.mul_val, twistedMulBilin_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, smul_smul, mul_comm lam c, hb1, hb2, h1, h2, h3, h4]
  lA_mul_compat := fun a ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have h1 := congrArg (lam • ·) (h.lA_mul_compat a v w); have h2 := h.lA_rA_comm a (β w) v
    have h6 : lA (β v) (lA a w) = rA (a * β w) v := by rw [hbal v (lA a w), hhom.map_lA a w]; rfl
    have h2c : c • (rA (β w) (lA a v) - lA a (rA (β w) v)) =
        c • (rA (β w) (rA a v) - rA (a * β w) v) := congrArg (c • ·) (by grind)
    simp only [smul_sub] at h1 h2c
    simp only [BilinCarrier.sub_val, BilinCarrier.mul_val, twistedMulBilin_apply,
      BilinCarrier.transportAct_apply_val, map_add, map_smul, hbal (lA a v) w, hbal v w,
      hbal (rA a v) w, h6]; grind
  rA_mul_symm := fun a ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have h1 := congrArg (lam • ·) (h.rA_mul_symm a v w); have h2 := h.lA_rA_comm (β v) a w
    have h4 : lA (β w) (rA a v) = rA (β v * a) w := by rw [hbal w (rA a v), hhom.map_rA a v]; rfl
    have h2c : c • (rA a (lA (β v) w) - lA (β v) (rA a w)) =
        c • (rA a (rA (β v) w) - rA (β v * a) w) := congrArg (c • ·) (by grind)
    simp only [smul_sub] at h1 h2c
    simp only [BilinCarrier.sub_val, BilinCarrier.mul_val, twistedMulBilin_apply,
      BilinCarrier.transportAct_apply_val, map_add, map_smul, hbal w v, h4]; grind
  lA_mul_right_comm := fun a ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have h1 : lA (β (lA a v)) w = lA (β (lA a w)) v := by
      rw [hbal (lA a v) w, ← h.lA_mul a (β w) v, hhom.map_lA a w]; rfl
    simp only [BilinCarrier.mul_val, twistedMulBilin_apply, BilinCarrier.transportAct_apply_val,
      h.lA_mul_right_comm a v w, h1]
  rA_mul_assoc := fun a ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
    have h1 : rA a (lA (β v) w) = lA (β (rA a v)) w := by
      rw [← h.lA_mul (β v) a w, hhom.map_rA a v]; rfl
    simp only [BilinCarrier.mul_val, twistedMulBilin_apply, BilinCarrier.transportAct_apply_val,
      map_add, map_smul, h.rA_mul_assoc a v w, h1]

/-- Promoted `LeftNovikovRing` structure on `TwistedBimoduleAlg lA lam c β`. -/
@[instance_reducible]
def twistedBimoduleAlgLeftNovikovRing {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (heq : IsEquivalentMass lA rA lam β)
    (c : R) : LeftNovikovRing (TwistedBimoduleAlg lA lam c β) :=
  let _ := isBimoduleAlgebra_twistedBimoduleAlg hbal hhom heq c
  IsBimoduleAlgebra.toLeftNovikovRing (twistedLeftAct lA lam c β) (twistedRightAct lA rA lam c β)
/-- Promoted `LeftNovikovAlgebra R` structure on `TwistedBimoduleAlg lA lam c β`. -/
@[instance_reducible]
def twistedBimoduleAlgLeftNovikovAlgebra {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] {lam : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (heq : IsEquivalentMass lA rA lam β)
    (c : R) :
    @LeftNovikovAlgebra R (TwistedBimoduleAlg lA lam c β) _
      (twistedBimoduleAlgLeftNovikovRing hbal hhom heq c) :=
  let _ := isBimoduleAlgebra_twistedBimoduleAlg hbal hhom heq c
  (IsBimoduleAlgebra.isLeftNovikovMul (twistedLeftAct lA lam c β)
    (twistedRightAct lA rA lam c β)).toLeftNovikovAlgebra

/-- Sign-unified Theorem 2.25(ii) for `s * s = 1`, `c = -(2 * s)`, `μ = s * lam`. -/
theorem isExtendedOOperator_neg_one_sign_iff_isOOperator_twisted {lA rA : A →ₗ[R] Module.End R M}
    {lam : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (heq : IsEquivalentMass lA rA lam β)
    {s c μ : R} (hs : s * s = 1) (hc : c = -(2 * s)) (hμ : μ = s * lam) (α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam (-1 : R) μ β α ↔
      IsOOperator (twistedLeftAct lA lam c β) (twistedRightAct lA rA lam c β) (1 : R)
        ((α + s • β).comp BilinCarrier.toVal) := by
  subst hc; subst hμ
  have heqs : IsEquivalentMass lA rA (s * lam) β :=
    ⟨fun u v w ↦ by rw [mul_smul, heq.1 u v w, ← mul_smul],
     fun u v w ↦ by rw [mul_smul, heq.2 u v w, ← mul_smul]⟩
  have haux : IsExtendedOOperator lA rA lam (-1 : R) (s * lam) β α ↔
      IsExtendedOOperatorEq lA rA lam (-1 : R) (s * lam) β α :=
    ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hbal, isAInvariant_of_isBimoduleHom hhom (-1 : R), heqs, h⟩⟩
  rw [haux, isExtendedOOperatorEq_neg_one_sign_iff hhom lam hs α]
  have harg : ∀ u v : M,
      lA ((α + s • β) u) v + rA ((α + s • β) v) u +
        (1 : R) • (lam • (u * v) + (-(2 * s)) • lA (β u) v) =
        extendedMul lA rA lam α u v := fun u v ↦ by
    have hb := hbal u v
    simp only [extendedMul_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      one_smul, neg_smul, mul_smul, two_smul]; grind
  exact ⟨fun h ⟨u⟩ ⟨v⟩ ↦ by simpa only [LinearMap.comp_apply, BilinCarrier.toVal_apply,
      BilinCarrier.add_val, BilinCarrier.smul_val, BilinCarrier.mul_val,
      BilinCarrier.transportAct_apply_val, twistedMulBilin_apply, harg] using h u v,
    fun h u v ↦ by simpa only [LinearMap.comp_apply, BilinCarrier.toVal_apply, BilinCarrier.add_val,
      BilinCarrier.smul_val, BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val,
      twistedMulBilin_apply, harg] using h ⟨u⟩ ⟨v⟩⟩

/-- **Theorem 2.25(ii) (`+` sign)**: `α` is an extended $\mathcal{O}$-operator of weight `lam`
with extension `β` of mass `(-1, lam)` iff `α + β` is a weight-`1` $\mathcal{O}$-operator on
`M_+`. -/
theorem isExtendedOOperator_neg_one_pos_iff_isOOperator_twisted {lA rA : A →ₗ[R] Module.End R M}
    {lam : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (heq : IsEquivalentMass lA rA lam β)
    (α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam (-1 : R) lam β α ↔
      IsOOperator (twistedLeftAct lA lam (-2 : R) β) (twistedRightAct lA rA lam (-2 : R) β) (1 : R)
        ((α + β).comp BilinCarrier.toVal) := by
  simpa only [one_smul] using isExtendedOOperator_neg_one_sign_iff_isOOperator_twisted hbal hhom
    heq (s := (1 : R)) (c := (-2 : R)) (μ := lam) (by ring) (by ring) (by ring) α
/-- **Theorem 2.25(ii) (`-` sign)**: `α` is an extended $\mathcal{O}$-operator of weight `lam`
with extension `β` of mass `(-1, -lam)` iff `α - β` is a weight-`1` $\mathcal{O}$-operator on
`M_-`. -/
theorem isExtendedOOperator_neg_one_neg_iff_isOOperator_twisted {lA rA : A →ₗ[R] Module.End R M}
    {lam : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (heq : IsEquivalentMass lA rA lam β)
    (α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam (-1 : R) (-lam) β α ↔
      IsOOperator (twistedLeftAct lA lam (2 : R) β) (twistedRightAct lA rA lam (2 : R) β) (1 : R)
        ((α - β).comp BilinCarrier.toVal) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    isExtendedOOperator_neg_one_sign_iff_isOOperator_twisted hbal hhom heq (s := (-1 : R))
      (c := (2 : R)) (μ := -lam) (by ring) (by ring) (by ring) α
end Thm225Core

section Thm225Field
variable {K A M : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [NonUnitalNonAssocRing M] [Module K M]
  [IsScalarTower K M M] [SMulCommClass K M M]

/-- Field form of Theorem 2.25(i) assuming `A`-invariance of mass `κ ≠ 0`. -/
theorem isBimoduleAlgebra_twistedBimoduleAlg_of_ne_zero {lA rA : A →ₗ[K] Module.End K M}
    [IsBimoduleAlgebra lA rA] {lam κ : K} {β : M →ₗ[K] A} (hbal : IsBalanced lA rA β)
    (hinv : IsAInvariant lA rA κ β) (hκ : κ ≠ 0) (heq : IsEquivalentMass lA rA lam β) (c : K) :
    IsBimoduleAlgebra (twistedLeftAct lA lam c β) (twistedRightAct lA rA lam c β) :=
  isBimoduleAlgebra_twistedBimoduleAlg hbal (hinv.isBimoduleHom_of_ne_zero hκ) heq c
/-- Field form of Theorem 2.25(ii) (`+` sign) assuming `κ ≠ 0`. -/
theorem isExtendedOOperator_neg_one_pos_iff_of_ne_zero {lA rA : A →ₗ[K] Module.End K M}
    {lam κ : K} {β : M →ₗ[K] A} (hbal : IsBalanced lA rA β) (hinv : IsAInvariant lA rA κ β)
    (hκ : κ ≠ 0) (heq : IsEquivalentMass lA rA lam β) (α : M →ₗ[K] A) :
    IsExtendedOOperator lA rA lam (-1 : K) lam β α ↔
      IsOOperator (twistedLeftAct lA lam (-2 : K) β) (twistedRightAct lA rA lam (-2 : K) β) (1 : K)
        ((α + β).comp BilinCarrier.toVal) :=
  isExtendedOOperator_neg_one_pos_iff_isOOperator_twisted hbal (hinv.isBimoduleHom_of_ne_zero hκ)
    heq α
/-- Field form of Theorem 2.25(ii) (`-` sign) assuming `κ ≠ 0`. -/
theorem isExtendedOOperator_neg_one_neg_iff_of_ne_zero {lA rA : A →ₗ[K] Module.End K M}
    {lam κ : K} {β : M →ₗ[K] A} (hbal : IsBalanced lA rA β) (hinv : IsAInvariant lA rA κ β)
    (hκ : κ ≠ 0) (heq : IsEquivalentMass lA rA lam β) (α : M →ₗ[K] A) :
    IsExtendedOOperator lA rA lam (-1 : K) (-lam) β α ↔
      IsOOperator (twistedLeftAct lA lam (2 : K) β) (twistedRightAct lA rA lam (2 : K) β) (1 : K)
        ((α - β).comp BilinCarrier.toVal) :=
  isExtendedOOperator_neg_one_neg_iff_isOOperator_twisted hbal (hinv.isBimoduleHom_of_ne_zero hκ)
    heq α
end Thm225Field

section Cor226
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]

/-- **Corollary 2.26(i)**: for a pure `A`-bimodule `(V, lA, rA)` (no `[Mul V]`)
and a balanced `A`-bimodule homomorphism `β`, `BimoduleTwistedAlg lA c β` is an `A`-bimodule
Novikov algebra (`c = ∓2` for `V_±`). -/
theorem isBimoduleAlgebra_bimoduleTwistedAlg {lA rA : A →ₗ[R] Module.End R V} [IsBimodule lA rA]
    {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (c : R) :
    IsBimoduleAlgebra (bimoduleTwistedLeftAct lA c β) (bimoduleTwistedRightAct lA rA c β) := by
  let l0 := BilinCarrier.transportAct (0 : V →ₗ[R] V →ₗ[R] V) lA
  let r0 := BilinCarrier.transportAct (0 : V →ₗ[R] V →ₗ[R] V) rA
  let _ : IsBimoduleAlgebra l0 r0 :=
    (BilinCarrier.isBimodule_transportAct (0 : V →ₗ[R] V →ₗ[R] V)).isBimoduleAlgebra_of_isTrivial
      BilinCarrier.isTrivial_zero
  let β0 : BilinCarrier (0 : V →ₗ[R] V →ₗ[R] V) →ₗ[R] A := β.comp BilinCarrier.toVal
  have ht := isBimoduleAlgebra_twistedBimoduleAlg (lA := l0) (rA := r0) (lam := (0 : R)) (β := β0)
    (fun u v ↦ BilinCarrier.ext (hbal u.val v.val))
    ⟨fun a u ↦ hhom.map_lA a u.val, fun a u ↦ hhom.map_rA a u.val⟩
    (isEquivalentMass_zero_mass l0 r0 β0) c
  let p (x : TwistedBimoduleAlg l0 (0 : R) c β0) : V := x.val.val
  exact
    { toIsBimodule := BilinCarrier.isBimodule_transportAct _
      assoc_symm_M := fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
        simpa [associator_apply, l0, β0, p] using congrArg p (ht.assoc_symm_M ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩)
      mul_right_comm_M := fun ⟨u⟩ ⟨v⟩ ⟨w⟩ ↦ BilinCarrier.ext <| by
        simpa [l0, β0, p] using congrArg p (ht.mul_right_comm_M ⟨⟨u⟩⟩ ⟨⟨v⟩⟩ ⟨⟨w⟩⟩)
      lA_mul_compat := fun a ⟨u⟩ ⟨v⟩ ↦ BilinCarrier.ext <| by
        simpa [l0, r0, β0, p] using congrArg p (ht.lA_mul_compat a ⟨⟨u⟩⟩ ⟨⟨v⟩⟩)
      rA_mul_symm := fun a ⟨u⟩ ⟨v⟩ ↦ BilinCarrier.ext <| by
        simpa [l0, r0, β0, p] using congrArg p (ht.rA_mul_symm a ⟨⟨u⟩⟩ ⟨⟨v⟩⟩)
      lA_mul_right_comm := fun a ⟨u⟩ ⟨v⟩ ↦ BilinCarrier.ext <| by
        simpa [l0, β0, p] using congrArg p (ht.lA_mul_right_comm a ⟨⟨u⟩⟩ ⟨⟨v⟩⟩)
      rA_mul_assoc := fun a ⟨u⟩ ⟨v⟩ ↦ BilinCarrier.ext <| by
        simpa [l0, r0, β0, p] using congrArg p (ht.rA_mul_assoc a ⟨⟨u⟩⟩ ⟨⟨v⟩⟩) }

/-- Sign-unified Corollary 2.26(ii) for `s * s = 1` and `c = -(2 * s)`. -/
theorem isBimoduleExtendedOOperator_neg_one_sign_iff {lA rA : A →ₗ[R] Module.End R V}
    {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) {s c : R} (hs : s * s = 1)
    (hc : c = -(2 * s)) (α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA (-1 : R) β α ↔
      IsOOperator (bimoduleTwistedLeftAct lA c β) (bimoduleTwistedRightAct lA rA c β) (1 : R)
        ((α + s • β).comp BilinCarrier.toVal) := by
  subst hc
  have h1 : IsBimoduleExtendedOOperator lA rA (-1 : R) β α ↔
      ∀ u v : V, α u * α v - α (lA (α u) v + rA (α v) u) = (-1 : R) • (β u * β v) :=
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨hbal, isAInvariant_of_isBimoduleHom hhom (-1 : R), h⟩⟩
  have h2 : (∀ u v : V, α u * α v - α (lA (α u) v + rA (α v) u) = (-1 : R) • (β u * β v)) ↔
      ∀ u v : V, (α + s • β) u * (α + s • β) v = (α + s • β) (lA (α u) v + rA (α v) u) := by
    refine forall₂_congr fun u v ↦ ?_
    have hL : β (lA (α u) v) = α u * β v := hhom.map_lA (α u) v
    have hR : β (rA (α v) u) = β u * α v := hhom.map_rA (α v) u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, map_add, smul_add, smul_smul, hL, hR, hs, neg_smul, one_smul]
    constructor <;> intro h <;> grind
  rw [h1, h2]
  have harg : ∀ u v : V,
      lA ((α + s • β) u) v + rA ((α + s • β) v) u + (1 : R) • (-(2 * s)) • lA (β u) v =
        lA (α u) v + rA (α v) u := fun u v ↦ by
    have hb := hbal u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, one_smul, neg_smul,
      mul_smul, two_smul]; grind
  exact ⟨fun h ⟨u⟩ ⟨v⟩ ↦ by simpa only [LinearMap.comp_apply, BilinCarrier.toVal_apply,
      BilinCarrier.add_val, BilinCarrier.smul_val, BilinCarrier.mul_val,
      BilinCarrier.transportAct_apply_val, bimoduleTwistedMulBilin_apply, harg] using h u v,
    fun h u v ↦ by simpa only [LinearMap.comp_apply, BilinCarrier.toVal_apply, BilinCarrier.add_val,
      BilinCarrier.smul_val, BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val,
      bimoduleTwistedMulBilin_apply, harg] using h ⟨u⟩ ⟨v⟩⟩

/-- **Corollary 2.26(ii) (`+` sign)**: `α` is a pure-bimodule extended $\mathcal{O}$-operator with
extension `β` of mass `-1` iff `α + β` is a weight-`1` $\mathcal{O}$-operator on `V_+`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isOOperator_bimoduleTwistedPlus
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA (-1 : R) β α ↔
      IsOOperator (bimoduleTwistedLeftAct lA (-2 : R) β)
        (bimoduleTwistedRightAct lA rA (-2 : R) β) (1 : R)
        ((α + β).comp BilinCarrier.toVal) := by
  simpa only [one_smul] using isBimoduleExtendedOOperator_neg_one_sign_iff hbal hhom
    (s := (1 : R)) (c := (-2 : R)) (by ring) (by ring) α
/-- **Corollary 2.26(ii) (`-` sign)**: `α` is a pure-bimodule extended $\mathcal{O}$-operator with
extension `β` of mass `-1` iff `α - β` is a weight-`1` $\mathcal{O}$-operator on `V_-`. -/
theorem isBimoduleExtendedOOperator_neg_one_iff_isOOperator_bimoduleTwistedMinus
    {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β)
    (hhom : IsBimoduleHom lA rA (mulLeft R) (mulRight R) β) (α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA (-1 : R) β α ↔
      IsOOperator (bimoduleTwistedLeftAct lA (2 : R) β)
        (bimoduleTwistedRightAct lA rA (2 : R) β) (1 : R)
        ((α - β).comp BilinCarrier.toVal) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    isBimoduleExtendedOOperator_neg_one_sign_iff hbal hhom (s := (-1 : R)) (c := (2 : R))
      (by ring) (by ring) α
end Cor226

section Cor226Field
variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [AddCommGroup V] [Module K V]
/-- Field form of Corollary 2.26(i) assuming `A`-invariance of mass `κ ≠ 0`. -/
theorem isBimoduleAlgebra_bimoduleTwistedAlg_of_ne_zero {lA rA : A →ₗ[K] Module.End K V}
    [IsBimodule lA rA] {κ : K} {β : V →ₗ[K] A} (hbal : IsBalanced lA rA β)
    (hinv : IsAInvariant lA rA κ β) (hκ : κ ≠ 0) (c : K) :
    IsBimoduleAlgebra (bimoduleTwistedLeftAct lA c β) (bimoduleTwistedRightAct lA rA c β) :=
  isBimoduleAlgebra_bimoduleTwistedAlg hbal (hinv.isBimoduleHom_of_ne_zero hκ) c
end Cor226Field
end Thm225

/-! ### 5. Proposition 2.27 (Adjoint Specialization), Repair & Counterexample -/

section Prop227
section SelfResults
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
/-- **Proposition 2.27 (Part 1)**: an extended $\mathcal{O}$-operator `T` of
weight `lam` with extension `β` of mass `(κ, 0)` on `(A, *, L_A, R_A)` induces a left Novikov
structure `∘_T` on `A`. -/
theorem isLeftNovikovMul_extendedMulAlg_self {lam κ : R} {β T : A →ₗ[R] A}
    (hT : IsExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam κ (0 : R) β T) :
    IsLeftNovikovMul (ExtendedMulAlg (mulLeft R (A := A)) (mulRight R (A := A)) lam T) :=
  hT.isLeftNovikovMul_extendedMulAlg
/-- **Proposition 2.27 (Part 2)**: for a balanced `A`-bimodule endomorphism
`β`, `(A_c, ∘_c, L_A, R_A)` is an `A`-bimodule Novikov algebra (`c = ∓2` for `A_±`). -/
theorem isBimoduleAlgebra_twistedBimoduleAlg_self {β : A →ₗ[R] A}
    (hbal : IsBalanced (mulLeft R (A := A)) (mulRight R (A := A)) β)
    (hhom : IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β)
    (lam c : R) :
    IsBimoduleAlgebra (twistedLeftAct (mulLeft R (A := A)) lam c β)
      (twistedRightAct (mulLeft R (A := A)) (mulRight R (A := A)) lam c β) :=
  isBimoduleAlgebra_twistedBimoduleAlg hbal hhom (isEquivalentMass_of_isBimoduleHom_self hhom lam) c
end SelfResults

section SelfEquiv
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]
/-- **Proposition 2.27 (Part 3, repaired, `+` sign)**: `T` is an extended $\mathcal{O}$-operator of
weight `lam` with extension `β` of mass `(-1, lam)` iff `T + β` is a weight-`1`
$\mathcal{O}$-operator associated to `(A_+, ∘_+, L_A, R_A)`. -/
theorem isExtendedOOperator_self_neg_one_pos_iff {β : A →ₗ[R] A}
    (hbal : IsBalanced (mulLeft R (A := A)) (mulRight R (A := A)) β)
    (hhom : IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β)
    (lam : R) (T : A →ₗ[R] A) :
    IsExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam (-1 : R) lam β T ↔
      IsOOperator (twistedLeftAct (mulLeft R (A := A)) lam (-2 : R) β)
        (twistedRightAct (mulLeft R (A := A)) (mulRight R (A := A)) lam (-2 : R) β) (1 : R)
        ((T + β).comp BilinCarrier.toVal) :=
  isExtendedOOperator_neg_one_pos_iff_isOOperator_twisted hbal hhom
    (isEquivalentMass_of_isBimoduleHom_self hhom lam) T
/-- **Proposition 2.27 (Part 3, repaired, `-` sign)**: `T` is an extended $\mathcal{O}$-operator of
weight `lam` with extension `β` of mass `(-1, -lam)` iff `T - β` is a weight-`1`
$\mathcal{O}$-operator associated to `(A_-, ∘_-, L_A, R_A)`. -/
theorem isExtendedOOperator_self_neg_one_neg_iff {β : A →ₗ[R] A}
    (hbal : IsBalanced (mulLeft R (A := A)) (mulRight R (A := A)) β)
    (hhom : IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β)
    (lam : R) (T : A →ₗ[R] A) :
    IsExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam (-1 : R) (-lam) β T ↔
      IsOOperator (twistedLeftAct (mulLeft R (A := A)) lam (2 : R) β)
        (twistedRightAct (mulLeft R (A := A)) (mulRight R (A := A)) lam (2 : R) β) (1 : R)
        ((T - β).comp BilinCarrier.toVal) :=
  isExtendedOOperator_neg_one_neg_iff_isOOperator_twisted hbal hhom
    (isEquivalentMass_of_isBimoduleHom_self hhom lam) T
end SelfEquiv

/-- Field form of Proposition 2.27 (Part 2) assuming `A`-invariance of mass `κ ≠ 0`. -/
theorem isBimoduleAlgebra_twistedBimoduleAlg_self_of_ne_zero {K A : Type*} [Field K]
    [LeftNovikovRing A] [LeftNovikovAlgebra K A] {κ : K} {β : A →ₗ[K] A}
    (hbal : IsBalanced (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hinv : IsAInvariant (mulLeft K (A := A)) (mulRight K (A := A)) κ β) (hκ : κ ≠ 0)
    (lam c : K) :
    IsBimoduleAlgebra (twistedLeftAct (mulLeft K (A := A)) lam c β)
      (twistedRightAct (mulLeft K (A := A)) (mulRight K (A := A)) lam c β) :=
  isBimoduleAlgebra_twistedBimoduleAlg_self hbal (hinv.isBimoduleHom_of_ne_zero hκ) lam c
/-- **Counterexample to Proposition 2.27 (Part 3) with mass `(-1, 0)`**: on the genuine
one-dimensional left Novikov `ℚ`-algebra `A = ℚ` over the characteristic-zero field `ℚ`, with
`lam = 1`, `β = id`, and `T = 0`, `β` is a balanced `A`-bimodule endomorphism and `T + β = id` is a
weight-`1` $\mathcal{O}$-operator associated to `(A_+, ∘_+, L_A, R_A)`, yet `T = 0` is not an
extended $\mathcal{O}$-operator of weight `1` with extension `β` of mass `(-1, 0)`. -/
theorem counterexample_prop_cons_mass_neg_one_zero :
    let lA := mulLeft ℚ (A := ℚ)
    let rA := mulRight ℚ (A := ℚ)
    let β : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let T : ℚ →ₗ[ℚ] ℚ := 0
    IsLeftNovikovMul ℚ ∧ IsBalanced lA rA β ∧ IsBimoduleHom lA rA lA rA β ∧
      IsOOperator (twistedLeftAct lA (1 : ℚ) (-2 : ℚ) β)
        (twistedRightAct lA rA (1 : ℚ) (-2 : ℚ) β) (1 : ℚ) ((T + β).comp BilinCarrier.toVal) ∧
      ¬ IsExtendedOOperator lA rA (1 : ℚ) (-1 : ℚ) (0 : ℚ) β T := by
  refine ⟨⟨fun x y z ↦ by simp [associator_apply]; ring, fun x y z ↦ mul_right_comm x y z⟩,
    isBalanced_id, isBimoduleHom_id _ _, fun x y ↦ ?_, fun h ↦ ?_⟩
  · simp only [LinearMap.comp_apply, BilinCarrier.toVal_apply, BilinCarrier.add_val,
      BilinCarrier.smul_val, BilinCarrier.mul_val, BilinCarrier.transportAct_apply_val,
      twistedMulBilin_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearMap.id_coe, id_eq,
      LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul]; ring
  · have h11 := h.2.2.2 (1 : ℚ) (1 : ℚ)
    simp only [LinearMap.zero_apply, LinearMap.id_coe, id_eq, zero_mul, sub_zero, smul_eq_mul,
      mul_one, add_zero] at h11; norm_num at h11
end Prop227

/-! ### 6. Example 2.28: Explicit Two-Dimensional Novikov Algebra `BaiMeng2D R` -/

section Example228
variable (R : Type*) [CommRing R]

/-- Bilinear multiplication `(x₁, x₂) * (y₁, y₂) = (x₁ y₁, x₁ y₂ + x₂ y₁)` of the two-dimensional
Novikov algebra in Example 2.28. -/
def baiMengMulBilin : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
    (fun x₁ x₂ y ↦ Prod.ext (by simp [add_mul]) (by simp; ring))
    (fun r x y ↦ Prod.ext (by simp; ring) (by simp; ring))
    (fun x y₁ y₂ ↦ Prod.ext (by simp [mul_add]) (by simp; ring))
    (fun r x y ↦ Prod.ext (by simp; ring) (by simp; ring))
@[simp, grind =] theorem baiMengMulBilin_apply (x y : R × R) :
    baiMengMulBilin R x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl
/-- Two-dimensional left Novikov `R`-algebra from Example 2.28 (Bai–Meng), with basis `{e₁, e₂}`
and product `e₁ * e₁ = e₁`, `e₁ * e₂ = e₂ * e₁ = e₂`, `e₂ * e₂ = 0`. -/
abbrev BaiMeng2D := BilinCarrier (baiMengMulBilin R)
/-- Left Novikov ring structure on `BaiMeng2D R`. -/
instance instLeftNovikovRingBaiMeng2D : LeftNovikovRing (BaiMeng2D R) where
  assoc_symm' x y z := BilinCarrier.ext <| Prod.ext (by simp [associator_apply]; ring)
    (by simp [associator_apply]; ring)
  mul_right_comm' x y z := BilinCarrier.ext <| Prod.ext (by simp; ring) (by simp; ring)
/-- Left Novikov `R`-algebra structure on `BaiMeng2D R`. -/
instance instLeftNovikovAlgebraBaiMeng2D : LeftNovikovAlgebra R (BaiMeng2D R) where
/-- First basis vector `e₁ = (1, 0)` of `BaiMeng2D R`. -/
def baiMengE₁ : BaiMeng2D R := ⟨(1, 0)⟩
/-- Second basis vector `e₂ = (0, 1)` of `BaiMeng2D R`. -/
def baiMengE₂ : BaiMeng2D R := ⟨(0, 1)⟩
/-- Basis multiplication table `e₁ * e₁ = e₁`, `e₁ * e₂ = e₂ * e₁ = e₂`, `e₂ * e₂ = 0`. -/
theorem baiMeng_mul_table :
    baiMengE₁ R * baiMengE₁ R = baiMengE₁ R ∧ baiMengE₁ R * baiMengE₂ R = baiMengE₂ R ∧
      baiMengE₂ R * baiMengE₁ R = baiMengE₂ R ∧ baiMengE₂ R * baiMengE₂ R = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [baiMengE₁, baiMengE₂]
/-- Linear operator `T(e₁) = -2 e₁ + 4 e₂`, `T(e₂) = e₂` from Example 2.28. -/
def baiMengT : Module.End R (BaiMeng2D R) where
  toFun x := ⟨(-2 * x.val.1, 4 * x.val.1 + x.val.2)⟩
  map_add' x y := BilinCarrier.ext <| Prod.ext (by simp; ring) (by simp; ring)
  map_smul' r x := BilinCarrier.ext <| Prod.ext (by simp; ring) (by simp; ring)
/-- Extension map `β(e₁) = e₁ + 3 e₂`, `β(e₂) = e₂` from Example 2.28. -/
def baiMengBeta : Module.End R (BaiMeng2D R) where
  toFun x := ⟨(x.val.1, 3 * x.val.1 + x.val.2)⟩
  map_add' x y := BilinCarrier.ext <| Prod.ext (by simp) (by simp; ring)
  map_smul' r x := BilinCarrier.ext <| Prod.ext (by simp) (by simp; ring)
@[simp, grind =] theorem baiMengT_val (x : BaiMeng2D R) :
    (baiMengT R x).val = (-2 * x.val.1, 4 * x.val.1 + x.val.2) := rfl
@[simp, grind =] theorem baiMengBeta_val (x : BaiMeng2D R) :
    (baiMengBeta R x).val = (x.val.1, 3 * x.val.1 + x.val.2) := rfl
/-- Basis evaluations of `T` and `β` matching Example 2.28. -/
theorem baiMeng_basis_eval :
    baiMengT R (baiMengE₁ R) = (-2 : R) • baiMengE₁ R + (4 : R) • baiMengE₂ R ∧
      baiMengT R (baiMengE₂ R) = baiMengE₂ R ∧
      baiMengBeta R (baiMengE₁ R) = baiMengE₁ R + (3 : R) • baiMengE₂ R ∧
      baiMengBeta R (baiMengE₂ R) = baiMengE₂ R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [baiMengE₁, baiMengE₂]
/-- In Example 2.28, `β` is a balanced `A`-bimodule endomorphism of `BaiMeng2D R`. -/
theorem isBalancedBimoduleHom_baiMengBeta :
    IsBalancedBimoduleHom (mulLeft R (A := BaiMeng2D R)) (mulRight R (A := BaiMeng2D R))
      (baiMengBeta R) := by
  refine ⟨fun x y ↦ BilinCarrier.ext (Prod.ext ?_ ?_),
    ⟨fun x y ↦ BilinCarrier.ext (Prod.ext ?_ ?_),
     fun x y ↦ BilinCarrier.ext (Prod.ext ?_ ?_)⟩⟩ <;> simp [LinearMap.flip_apply] <;> ring
/-- In Example 2.28, `T` is an extended $\mathcal{O}$-operator of weight `1` with extension `β` of
mass `(-2, 0)` on `BaiMeng2D R`. -/
theorem isExtendedOOperator_baiMengT :
    IsExtendedOOperator (mulLeft R (A := BaiMeng2D R)) (mulRight R (A := BaiMeng2D R))
      (1 : R) (-2 : R) (0 : R) (baiMengBeta R) (baiMengT R) := by
  refine ⟨(isBalancedBimoduleHom_baiMengBeta R).1,
    (isBalancedBimoduleHom_baiMengBeta R).isAInvariant (-2 : R),
    isEquivalentMass_zero_mass _ _ _, fun x y ↦ BilinCarrier.ext (Prod.ext ?_ ?_)⟩ <;>
    simp [LinearMap.flip_apply] <;> ring
/-- In Example 2.28, `∘_T` defines a left Novikov algebra structure on `BaiMeng2D R`. -/
theorem isLeftNovikovMul_baiMengT :
    IsLeftNovikovMul (ExtendedMulAlg (mulLeft R (A := BaiMeng2D R))
      (mulRight R (A := BaiMeng2D R)) (1 : R) (baiMengT R)) :=
  isLeftNovikovMul_extendedMulAlg_self (isExtendedOOperator_baiMengT R)
/-- In Example 2.28, `(A_±, ∘_±, L_A, R_A)` are `BaiMeng2D R`-bimodule Novikov algebras. -/
theorem isBimoduleAlgebra_baiMengTwisted (c : R) :
    IsBimoduleAlgebra (twistedLeftAct (mulLeft R (A := BaiMeng2D R)) (1 : R) c (baiMengBeta R))
      (twistedRightAct (mulLeft R (A := BaiMeng2D R)) (mulRight R (A := BaiMeng2D R)) (1 : R) c
        (baiMengBeta R)) :=
  isBimoduleAlgebra_twistedBimoduleAlg_self (isBalancedBimoduleHom_baiMengBeta R).1
    (isBalancedBimoduleHom_baiMengBeta R).2 (1 : R) c
/-- Explicit multiplication table of `∘_T` in Example 2.28. -/
theorem baiMeng_extendedMul_table :
    let m := extendedMul (mulLeft R (A := BaiMeng2D R)) (mulRight R (A := BaiMeng2D R))
      (1 : R) (baiMengT R)
    m (baiMengE₁ R) (baiMengE₁ R) = (-3 : R) • baiMengE₁ R + (8 : R) • baiMengE₂ R ∧
      m (baiMengE₁ R) (baiMengE₂ R) = 0 ∧ m (baiMengE₂ R) (baiMengE₁ R) = 0 ∧
      m (baiMengE₂ R) (baiMengE₂ R) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [extendedMul_def, baiMengE₁, baiMengE₂, LinearMap.flip_apply] <;> ring
/-- Explicit multiplication tables of `∘_+` and `∘_-` in Example 2.28. -/
theorem baiMeng_twistedMul_tables :
    let mp := twistedMulPlus (mulLeft R (A := BaiMeng2D R)) (1 : R) (baiMengBeta R)
    let mm := twistedMulMinus (mulLeft R (A := BaiMeng2D R)) (1 : R) (baiMengBeta R)
    (mp (baiMengE₁ R) (baiMengE₁ R) =
        baiMengE₁ R - (2 : R) • (baiMengE₁ R + (3 : R) • baiMengE₂ R) ∧
      mp (baiMengE₁ R) (baiMengE₂ R) = baiMengE₂ R - (2 : R) • baiMengE₂ R ∧
      mp (baiMengE₂ R) (baiMengE₁ R) = baiMengE₂ R - (2 : R) • baiMengE₂ R ∧
      mp (baiMengE₂ R) (baiMengE₂ R) = 0) ∧
    (mm (baiMengE₁ R) (baiMengE₁ R) =
        baiMengE₁ R + (2 : R) • (baiMengE₁ R + (3 : R) • baiMengE₂ R) ∧
      mm (baiMengE₁ R) (baiMengE₂ R) = baiMengE₂ R + (2 : R) • baiMengE₂ R ∧
      mm (baiMengE₂ R) (baiMengE₁ R) = baiMengE₂ R + (2 : R) • baiMengE₂ R ∧
      mm (baiMengE₂ R) (baiMengE₂ R) = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    ext <;> simp [twistedMulPlus_apply, twistedMulMinus_apply, baiMengE₁, baiMengE₂]
end Example228

/-! ### 7. Corollary 2.29 and Baxter Novikov Algebras -/

section Cor229AndBaxter
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Extended self-operator equation Eq. (`T and hkappa`):
`T x * T y - T (T x * y + x * T y + lam • (x * y)) = κhat • (x * y)`. -/
def IsExtendedSelfOp (lam κhat : R) (T : Module.End R A) : Prop :=
  ∀ x y : A, T x * T y - T (T x * y + x * T y + lam • (x * y)) = κhat • (x * y)
/-- Definitional unfolding of `IsExtendedSelfOp`. -/
theorem isExtendedSelfOp_def (lam κhat : R) (T : Module.End R A) :
    IsExtendedSelfOp lam κhat T =
      ∀ x y : A, T x * T y - T (T x * y + x * T y + lam • (x * y)) = κhat • (x * y) := rfl
/-- Equivalence unfolding `IsExtendedSelfOp`. -/
@[simp, grind =] theorem isExtendedSelfOp_iff {lam κhat : R} {T : Module.End R A} :
    IsExtendedSelfOp lam κhat T ↔
      ∀ x y : A, T x * T y - T (T x * y + x * T y + lam • (x * y)) = κhat • (x * y) := Iff.rfl

/-- For `β = id` on `(A, *, L_A, R_A)`, `IsExtendedOOperator` of mass `(κ, μ)` is equivalent to
`IsExtendedSelfOp lam (κ + μ) T` (Eq. `T and hkappa`). -/
theorem isExtendedOOperator_id_iff_isExtendedSelfOp [SMulCommClass R A A] [IsScalarTower R A A]
    (lam κ μ : R) (T : Module.End R A) :
    IsExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam κ μ LinearMap.id T ↔
      IsExtendedSelfOp lam (κ + μ) T := by
  simp only [isExtendedOOperator_iff, isExtendedSelfOp_iff, isBalanced_id, isAInvariant_id,
    isEquivalentMass_id, true_and, LinearMap.id_coe, id_eq, LinearMap.mul_apply',
    LinearMap.flip_apply, add_smul]

/-- **Corollary 2.29 (`\label{cor:Bax}`, `+` sign)**: `T` satisfies Eq. (`T and hkappa`) with
`κhat = -1 + lam` iff `T + id` is a Rota–Baxter operator of weight `lam - 2`. -/
theorem isExtendedSelfOp_add_iff_isRotaBaxter (lam : R) (T : Module.End R A) :
    IsExtendedSelfOp lam (-1 + lam) T ↔ IsRotaBaxterOperator R (lam - 2) (T + LinearMap.id) := by
  refine forall₂_congr fun x y ↦ ?_
  have harg : (T x + x) * y + x * (T y + y) + (lam - 2) • (x * y) =
      T x * y + x * T y + lam • (x * y) := by
    simp only [add_mul, mul_add, sub_smul, two_smul]; abel
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq]; rw [harg]
  simp only [add_mul, mul_add, map_add, add_smul, neg_smul, one_smul]
  constructor <;> intro h <;> grind

/-- **Corollary 2.29 (`\label{cor:Bax}`, `-` sign)**: `T` satisfies Eq. (`T and hkappa`) with
`κhat = -1 - lam` iff `T - id` is a Rota–Baxter operator of weight `lam + 2`. -/
theorem isExtendedSelfOp_sub_iff_isRotaBaxter (lam : R) (T : Module.End R A) :
    IsExtendedSelfOp lam (-1 - lam) T ↔ IsRotaBaxterOperator R (lam + 2) (T - LinearMap.id) := by
  refine forall₂_congr fun x y ↦ ?_
  have harg : (T x - x) * y + x * (T y - y) + (lam + 2) • (x * y) =
      T x * y + x * T y + lam • (x * y) := by
    simp only [sub_mul, mul_sub, add_smul, two_smul]; abel
  simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq]; rw [harg]
  simp only [sub_mul, mul_sub, map_add, sub_smul, neg_smul, one_smul]
  constructor <;> intro h <;> grind

/-- **Baxter operator** on a (Novikov) algebra `A`: an `R`-linear endomorphism `T` satisfying
Eq. (`Bax bb=id k=-1`), `T x * T y - T (T x * y + x * T y) = -(x * y)`. -/
def IsBaxterOperator (T : Module.End R A) : Prop := IsExtendedSelfOp (0 : R) (-1 : R) T
/-- Definitional unfolding of `IsBaxterOperator`. -/
theorem isBaxterOperator_def (T : Module.End R A) :
    IsBaxterOperator T = IsExtendedSelfOp (0 : R) (-1 : R) T := rfl
/-- Equivalence unfolding `IsBaxterOperator`. -/
@[simp, grind =] theorem isBaxterOperator_iff {T : Module.End R A} :
    IsBaxterOperator T ↔ ∀ x y : A, T x * T y - T (T x * y + x * T y) = -(x * y) := by
  simp only [IsBaxterOperator, isExtendedSelfOp_iff, zero_smul, add_zero, neg_smul, one_smul]
/-- `T` is a Baxter operator iff `T + id` is a Rota–Baxter operator of weight `-2`. -/
theorem isBaxterOperator_iff_isRotaBaxter_add_id (T : Module.End R A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator R (-2 : R) (T + LinearMap.id) := by
  simpa only [IsBaxterOperator, add_zero, zero_sub] using
    isExtendedSelfOp_add_iff_isRotaBaxter (0 : R) T
/-- `T` is a Baxter operator iff `T - id` is a Rota–Baxter operator of weight `2`. -/
theorem isBaxterOperator_iff_isRotaBaxter_sub_id (T : Module.End R A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator R (2 : R) (T - LinearMap.id) := by
  simpa only [IsBaxterOperator, sub_zero, zero_add] using
    isExtendedSelfOp_sub_iff_isRotaBaxter (0 : R) T
/-- The identity map is a Baxter operator on any `NonUnitalNonAssocRing A`. -/
theorem isBaxterOperator_id : IsBaxterOperator (LinearMap.id : Module.End R A) := by
  rw [isBaxterOperator_iff_isRotaBaxter_sub_id, sub_self]; exact isRotaBaxterOperator_zero R (2 : R)
/-- The negative identity map `-id` is a Baxter operator on any `NonUnitalNonAssocRing A`. -/
theorem isBaxterOperator_neg_id : IsBaxterOperator (-LinearMap.id : Module.End R A) := by
  rw [isBaxterOperator_iff_isRotaBaxter_add_id, neg_add_cancel]
  exact isRotaBaxterOperator_zero R (-2 : R)
end Cor229AndBaxter

section BaxterWitness
variable (R : Type*) [CommRing R]
/-- A non-scalar Baxter operator `(x₁, x₂) ↦ (x₁, -x₂)` on `BaiMeng2D R`. -/
def baiMengBaxter : Module.End R (BaiMeng2D R) where
  toFun x := ⟨(x.val.1, -x.val.2)⟩
  map_add' x y := BilinCarrier.ext <| Prod.ext rfl (by simp; abel)
  map_smul' r x := BilinCarrier.ext <| Prod.ext rfl (by simp)
/-- Verification that `baiMengBaxter R` is a Baxter operator on `BaiMeng2D R`. -/
theorem isBaxterOperator_baiMengBaxter : IsBaxterOperator (baiMengBaxter R) := by
  rw [isBaxterOperator_iff]
  exact fun x y ↦ BilinCarrier.ext <| Prod.ext (by simp [baiMengBaxter])
    (by simp [baiMengBaxter]; ring)
end BaxterWitness

end Papers.arxiv_2505_20735
