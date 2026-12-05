module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.BimoduleHochschild
public import PaperLib.RingTheory.RotaBaxter.ComTriAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Papers.arxiv_2512_19322.Examples
public import Papers.arxiv_2512_19322.TriDendriformBimodule

/-!
# Associative Tensor Envelope and Tensor Bimodule for Tri-dendriform Algebras

Let $R$ be a commutative semiring, $(A, \ast, \bullet)$ a commutative triassociative algebra
(`C : RotaBaxter.ComTriAlgebra R A`), and $(B, \prec, \succ, \cdot)$ a Loday–Ronco tri-dendriform
algebra (`T : TridendriformAlgebra R B`). This module formalizes Section III (Theorem 5) and the
tensor-bimodule foundation of Section III (Theorem 6) of H. Alhussein, *A New Approach to Defining
Cochain Complexes for Tri-dendriform algebra* (`arXiv:2512.19322v1`), all under standard Lean
axioms:

1. **Associative tensor product multiplication**: the $R$-bilinear product `tensorEnvelopeMul C T`
   on $A \otimes_R B$ given on pure tensors by
   $$(a_1 \otimes b_1) \cdot (a_2 \otimes b_2) =
     (a_1 \ast a_2) \otimes (b_1 \prec b_2) + (a_2 \ast a_1) \otimes (b_1 \succ b_2) +
     (a_1 \bullet a_2) \otimes (b_1 \cdot b_2),$$
   together with its 9-term expansion and 7-grouping associativity proof on pure tensors
   (`tensorEnvelopeMul_tmul_assoc`) and on arbitrary tensors (`tensorEnvelopeMul_assoc`).
2. **Bundled associative algebra carrier `TensorEnvelope C T`**: a type wrapper around
   $A \otimes_R B$ indexed by `C` and `T` carrying diamond-free `AddCommMonoid`, `AddCommGroup`,
   `Module R`, `NonUnitalSemiring`, `NonUnitalRing`, `IsScalarTower`, and `SMulCommClass`
   instances, the canonical $R$-linear equivalence `TensorEnvelope.equivTensor`, pure-tensor
   constructor `TensorEnvelope.tmul`, universal bilinear lift `TensorEnvelope.lift`, and linear
   extensionality `TensorEnvelope.lhom_ext`.
3. **Associative tensor bimodule `tensorBimodule C M`**: for any tri-dendriform $B$-bimodule
   `M : Bimodule T N`, the associative `TensorEnvelope C T`-bimodule structure on $A \otimes_R N$
   deduced via the split-null extension `M.splitExtension`, its degree-$1$ Hochschild coboundary
   expansion, and its intertwining with `RotaBaxter.Bimodule.adjoint` when `M = Bimodule.regular T`.
4. **Non-vacuity witnesses**: nonzero idempotent and non-commutative multiplication witnesses on
   `TensorEnvelope` over $\mathbb{Z}$.

## Main declarations

- `Papers.«arxiv-2512.19322».tensorEnvelopeMul`,
  `Papers.«arxiv-2512.19322».tensorEnvelopeMul_tmul`,
  `Papers.«arxiv-2512.19322».tensorEnvelopeMul_tmul_assoc`,
  `Papers.«arxiv-2512.19322».tensorEnvelopeMul_assoc`: $R$-bilinear tensor-envelope product on
  $A \otimes_R B$ and its associativity.
- `Papers.«arxiv-2512.19322».TensorEnvelope`,
  `Papers.«arxiv-2512.19322».TensorEnvelope.equivTensor`,
  `Papers.«arxiv-2512.19322».TensorEnvelope.tmul`,
  `Papers.«arxiv-2512.19322».TensorEnvelope.tmul_mul_tmul`,
  `Papers.«arxiv-2512.19322».TensorEnvelope.lift`,
  `Papers.«arxiv-2512.19322».TensorEnvelope.lhom_ext`: bundled associative non-unital semiring/ring
  carrier for Hochschild cohomology.
- `Papers.«arxiv-2512.19322».tensorBimoduleLsmul`,
  `Papers.«arxiv-2512.19322».tensorBimoduleRsmul`,
  `Papers.«arxiv-2512.19322».tensorBimodule`,
  `Papers.«arxiv-2512.19322».equivTensor_intertwines_adjoint_regular`,
  `Papers.«arxiv-2512.19322».tensorBimodule_hochschildCoboundary_one_tmul`: associative
  `TensorEnvelope C T`-bimodule structure on $A \otimes_R N$, regular-bimodule compatibility, and
  degree-$1$ Hochschild coboundary expansion.
- `Papers.«arxiv-2512.19322».tensorEnvelope_oneDimExample_tmul_idempotent`,
  `Papers.«arxiv-2512.19322».tensorEnvelope_oneDimExample_mul_ne_zero`,
  `Papers.«arxiv-2512.19322».tensorEnvelope_fstProj_mul_not_comm`: concrete non-vacuity and
  non-commutativity witnesses over $\mathbb{Z}$.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`):
  - Section III, Theorem 5 (lines 199–352): `tensorEnvelopeMul`,
    `tensorEnvelopeMul_tmul`, `tensorEnvelopeMul_tmul_assoc`, `tensorEnvelopeMul_assoc`,
    `TensorEnvelope`, `TensorEnvelope.instNonUnitalSemiring`, `TensorEnvelope.instNonUnitalRing`,
    `TensorEnvelope.tmul_mul_tmul`.
  - Section III, Theorem 6 tensor-bimodule action and degree-$1$ Hochschild coboundary terms
    $T_0, T_1, T_2$ (lines 355–366, 401–435): `tensorBimoduleLsmul`, `tensorBimoduleRsmul`,
    `tensorBimodule`, `equivTensor_intertwines_adjoint_regular`,
    `tensorBimodule_hochschildCoboundary_one_tmul`.
-/

public section

namespace Papers.arxiv_2512_19322

open scoped TensorProduct
open RotaBaxter TridendriformAlgebra

/-! ### 1. Bilinear associative multiplication on `A ⊗[R] B` -/

section TensorEnvelopeMul

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

/-- The $R$-bilinear tensor-envelope product on $A \otimes_R B$ induced by a commutative
triassociative algebra `C : ComTriAlgebra R A` and a tri-dendriform algebra
`T : TridendriformAlgebra R B`, sending $(a_1 \otimes b_1, a_2 \otimes b_2)$ to
$(a_1 \ast a_2) \otimes (b_1 \prec b_2) + (a_2 \ast a_1) \otimes (b_1 \succ b_2) +
(a_1 \bullet a_2) \otimes (b_1 \cdot b_2)$. -/
def tensorEnvelopeMul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map₂ C.star T.prec + TensorProduct.map₂ C.star.flip T.succ +
    TensorProduct.map₂ C.bullet T.dot

theorem tensorEnvelopeMul_def (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B) :
    tensorEnvelopeMul C T =
      TensorProduct.map₂ C.star T.prec + TensorProduct.map₂ C.star.flip T.succ +
        TensorProduct.map₂ C.bullet T.dot := by rfl

/-- Pure-tensor evaluation of `tensorEnvelopeMul C T`. -/
@[simp, grind =]
theorem tensorEnvelopeMul_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (a₁ a₂ : A) (b₁ b₂ : B) :
    tensorEnvelopeMul C T (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      C.star a₁ a₂ ⊗ₜ[R] T.prec b₁ b₂ + C.star a₂ a₁ ⊗ₜ[R] T.succ b₁ b₂ +
        C.bullet a₁ a₂ ⊗ₜ[R] T.dot b₁ b₂ := by rfl

/-- Associativity of `tensorEnvelopeMul C T` on pure tensors
`((a₁ ⊗ b₁) · (a₂ ⊗ b₂)) · (a₃ ⊗ b₃) = (a₁ ⊗ b₁) · ((a₂ ⊗ b₂) · (a₃ ⊗ b₃))`, proved by
expanding both sides into nine pure-tensor terms `L1..L9` and `R1..R9` and matching the seven
groups `L1 = R1 + R4 + R7`, `L2 + L5 + L8 = R5`, `L3 = R6`, `L4 = R2`, `L6 = R8`, `L7 = R3`,
and `L9 = R9`. -/
theorem tensorEnvelopeMul_tmul_assoc (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (a₁ a₂ a₃ : A) (b₁ b₂ b₃ : B) :
    tensorEnvelopeMul C T (tensorEnvelopeMul C T (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂)) (a₃ ⊗ₜ[R] b₃) =
      tensorEnvelopeMul C T (a₁ ⊗ₜ[R] b₁)
        (tensorEnvelopeMul C T (a₂ ⊗ₜ[R] b₂) (a₃ ⊗ₜ[R] b₃)) := by
  simp only [tensorEnvelopeMul_tmul, map_add, LinearMap.add_apply]
  have h1 :
      C.star (C.star a₁ a₂) a₃ ⊗ₜ[R] T.prec (T.prec b₁ b₂) b₃ =
        C.star a₁ (C.star a₂ a₃) ⊗ₜ[R] T.prec b₁ (T.prec b₂ b₃) +
          C.star a₁ (C.star a₃ a₂) ⊗ₜ[R] T.prec b₁ (T.succ b₂ b₃) +
          C.star a₁ (C.bullet a₂ a₃) ⊗ₜ[R] T.prec b₁ (T.dot b₂ b₃) := by
    have ha32 : C.star a₁ (C.star a₃ a₂) = C.star a₁ (C.star a₂ a₃) :=
      (C.star_right_comm a₁ a₂ a₃).symm
    rw [C.star_star a₁ a₂ a₃, T.prec_prec b₁ b₂ b₃, map_add, map_add, TensorProduct.tmul_add,
      TensorProduct.tmul_add, ha32, C.star_bullet a₁ a₂ a₃]
  have h2 :
      C.star a₃ (C.star a₁ a₂) ⊗ₜ[R] T.succ (T.prec b₁ b₂) b₃ +
          C.star a₃ (C.star a₂ a₁) ⊗ₜ[R] T.succ (T.succ b₁ b₂) b₃ +
          C.star a₃ (C.bullet a₁ a₂) ⊗ₜ[R] T.succ (T.dot b₁ b₂) b₃ =
        C.star (C.star a₃ a₂) a₁ ⊗ₜ[R] T.succ b₁ (T.succ b₂ b₃) := by
    rw [C.star_star a₃ a₂ a₁, T.succ_succ b₁ b₂ b₃, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, TensorProduct.tmul_add, TensorProduct.tmul_add,
      C.star_right_comm a₃ a₁ a₂, C.star_bullet a₃ a₁ a₂, C.star_right_comm a₃ a₁ a₂]
  have h3 :
      C.bullet (C.star a₁ a₂) a₃ ⊗ₜ[R] T.dot (T.prec b₁ b₂) b₃ =
        C.bullet a₁ (C.star a₃ a₂) ⊗ₜ[R] T.dot b₁ (T.succ b₂ b₃) := by
    rw [C.bullet_star_comm a₁ a₂ a₃, T.dot_prec b₁ b₂ b₃]
  have h4 :
      C.star (C.star a₂ a₁) a₃ ⊗ₜ[R] T.prec (T.succ b₁ b₂) b₃ =
        C.star (C.star a₂ a₃) a₁ ⊗ₜ[R] T.succ b₁ (T.prec b₂ b₃) := by
    rw [C.star_star_right_comm a₂ a₁ a₃, T.prec_succ b₁ b₂ b₃]
  have h5 :
      C.bullet (C.star a₂ a₁) a₃ ⊗ₜ[R] T.dot (T.succ b₁ b₂) b₃ =
        C.star (C.bullet a₂ a₃) a₁ ⊗ₜ[R] T.succ b₁ (T.dot b₂ b₃) := by
    rw [C.bullet_star_left a₂ a₁ a₃, T.dot_succ b₁ b₂ b₃]
  have h6 :
      C.star (C.bullet a₁ a₂) a₃ ⊗ₜ[R] T.prec (T.dot b₁ b₂) b₃ =
        C.bullet a₁ (C.star a₂ a₃) ⊗ₜ[R] T.dot b₁ (T.prec b₂ b₃) := by
    rw [C.bullet_star a₁ a₂ a₃, T.prec_dot b₁ b₂ b₃]
  have h7 :
      C.bullet (C.bullet a₁ a₂) a₃ ⊗ₜ[R] T.dot (T.dot b₁ b₂) b₃ =
        C.bullet a₁ (C.bullet a₂ a₃) ⊗ₜ[R] T.dot b₁ (T.dot b₂ b₃) := by
    rw [C.bullet_assoc a₁ a₂ a₃, T.dot_dot b₁ b₂ b₃]
  rw [h1, h3, h4, h5, h6, h7, ← h2]
  abel

/-- Associativity of `tensorEnvelopeMul C T` on all elements `x y z : A ⊗[R] B`. -/
theorem tensorEnvelopeMul_assoc (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (x y z : A ⊗[R] B) :
    tensorEnvelopeMul C T (tensorEnvelopeMul C T x y) z =
      tensorEnvelopeMul C T x (tensorEnvelopeMul C T y z) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | tmul a₂ b₂ =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, hz₁, hz₂]
      | tmul a₃ b₃ =>
        exact tensorEnvelopeMul_tmul_assoc C T a₁ a₂ a₃ b₁ b₂ b₃

end TensorEnvelopeMul

/-! ### 2. Bundled associative algebra carrier `TensorEnvelope C T` -/

/-- Type synonym around $A \otimes_R B$ indexed by `C : ComTriAlgebra R A` and
`T : TridendriformAlgebra R B`, equipping the tensor product with its associative non-unital
semiring (or ring) structure without orphan instances. -/
@[expose]
def TensorEnvelope {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (_C : ComTriAlgebra R A) (_T : TridendriformAlgebra R B) :
    Type _ :=
  A ⊗[R] B

namespace TensorEnvelope

section Semiring

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] {C : ComTriAlgebra R A} {T : TridendriformAlgebra R B}

/-- Additive commutative monoid structure on `TensorEnvelope C T` inherited from $A \otimes_R B$. -/
instance instAddCommMonoid : AddCommMonoid (TensorEnvelope C T) :=
  inferInstanceAs (AddCommMonoid (A ⊗[R] B))

/-- Inhabited instance on `TensorEnvelope C T` given by zero. -/
instance instInhabited : Inhabited (TensorEnvelope C T) := ⟨0⟩

/-- $R$-module structure on `TensorEnvelope C T` inherited from $A \otimes_R B$. -/
instance instModule : Module R (TensorEnvelope C T) :=
  inferInstanceAs (Module R (A ⊗[R] B))

/-- Associative non-unital semiring structure on `TensorEnvelope C T` with multiplication given by
`tensorEnvelopeMul C T`. -/
instance instNonUnitalSemiring : NonUnitalSemiring (TensorEnvelope C T) where
  __ := instAddCommMonoid
  mul x y := tensorEnvelopeMul C T x y
  left_distrib x y z := map_add (tensorEnvelopeMul C T x) y z
  right_distrib x y z := (tensorEnvelopeMul C T).map_add₂ x y z
  zero_mul x := (tensorEnvelopeMul C T).map_zero₂ x
  mul_zero x := map_zero (tensorEnvelopeMul C T x)
  mul_assoc x y z := tensorEnvelopeMul_assoc C T x y z

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `TensorEnvelope C T`. -/
instance instIsScalarTower :
    IsScalarTower R (TensorEnvelope C T) (TensorEnvelope C T) where
  smul_assoc r x y := (tensorEnvelopeMul C T).map_smul₂ r x y

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `TensorEnvelope C T`. -/
instance instSMulCommClass :
    SMulCommClass R (TensorEnvelope C T) (TensorEnvelope C T) where
  smul_comm r x y := ((tensorEnvelopeMul C T x).map_smul r y).symm

variable (C T) in
/-- Canonical $R$-linear equivalence `TensorEnvelope C T ≃ₗ[R] (A ⊗[R] B)`. -/
def equivTensor : TensorEnvelope C T ≃ₗ[R] (A ⊗[R] B) :=
  LinearEquiv.refl R (A ⊗[R] B)

variable (C T) in
theorem equivTensor_def :
    equivTensor C T = LinearEquiv.refl R (A ⊗[R] B) := by rfl

variable (C T) in
/-- Canonical $R$-bilinear pure-tensor constructor `A →ₗ[R] B →ₗ[R] TensorEnvelope C T`. -/
def tmul : A →ₗ[R] B →ₗ[R] TensorEnvelope C T :=
  TensorProduct.mk R A B

variable (C T) in
theorem tmul_def :
    tmul C T = TensorProduct.mk R A B := by rfl

/-- `equivTensor C T` sends `tmul C T a b` to `a ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem equivTensor_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (a : A) (b : B) :
    equivTensor C T (tmul C T a b) = a ⊗ₜ[R] b := by rfl

/-- `(equivTensor C T).symm` sends `a ⊗ₜ[R] b` to `tmul C T a b`. -/
@[simp, grind =]
theorem equivTensor_symm_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (a : A) (b : B) :
    (equivTensor C T).symm (a ⊗ₜ[R] b) = tmul C T a b := by rfl

/-- `equivTensor C T` intertwines multiplication on `TensorEnvelope C T` with
`tensorEnvelopeMul C T`. -/
@[simp, grind =]
theorem equivTensor_mul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (x y : TensorEnvelope C T) :
    equivTensor C T (x * y) =
      tensorEnvelopeMul C T (equivTensor C T x) (equivTensor C T y) := by rfl

/-- `(equivTensor C T).symm` intertwines `tensorEnvelopeMul C T` with multiplication on
`TensorEnvelope C T`. -/
@[simp, grind =]
theorem equivTensor_symm_tensorEnvelopeMul (C : ComTriAlgebra R A)
    (T : TridendriformAlgebra R B) (x y : A ⊗[R] B) :
    (equivTensor C T).symm (tensorEnvelopeMul C T x y) =
      (equivTensor C T).symm x * (equivTensor C T).symm y := by rfl

/-- Multiplication of pure tensors in `TensorEnvelope C T`. -/
@[simp, grind =]
theorem tmul_mul_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul C T a₁ b₁ * tmul C T a₂ b₂ =
      tmul C T (C.star a₁ a₂) (T.prec b₁ b₂) +
        tmul C T (C.star a₂ a₁) (T.succ b₁ b₂) +
        tmul C T (C.bullet a₁ a₂) (T.dot b₁ b₂) := by
  apply (equivTensor C T).injective
  simp only [equivTensor_mul, equivTensor_tmul, tensorEnvelopeMul_tmul, map_add]

/-- Universal $R$-linear lift out of `TensorEnvelope C T` induced by an $R$-bilinear map
`f : A →ₗ[R] B →ₗ[R] M`. -/
def lift (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    {M : Type*} [AddCommMonoid M] [Module R M] (f : A →ₗ[R] B →ₗ[R] M) :
    TensorEnvelope C T →ₗ[R] M :=
  TensorProduct.lift f ∘ₗ (equivTensor C T).toLinearMap

theorem lift_def (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    {M : Type*} [AddCommMonoid M] [Module R M] (f : A →ₗ[R] B →ₗ[R] M) :
    lift C T f = TensorProduct.lift f ∘ₗ (equivTensor C T).toLinearMap := by rfl

/-- Evaluating `TensorEnvelope.lift C T f` on `tmul C T a b` yields `f a b`. -/
@[simp, grind =]
theorem lift_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    {M : Type*} [AddCommMonoid M] [Module R M] (f : A →ₗ[R] B →ₗ[R] M) (a : A) (b : B) :
    lift C T f (tmul C T a b) = f a b := by rfl

/-- Induction principle on `TensorEnvelope C T` via pure tensors `tmul C T a b` and sums. -/
theorem inductionOn {P : TensorEnvelope C T → Prop} (x : TensorEnvelope C T)
    (tmul_case : ∀ (a : A) (b : B), P (tmul C T a b))
    (add : ∀ x y : TensorEnvelope C T, P x → P y → P (x + y)) : P x :=
  TensorProduct.inductionOn x tmul_case add

/-- Two $R$-linear maps out of `TensorEnvelope C T` are equal if they agree on all pure tensors
`tmul C T a b`. -/
theorem lhom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TensorEnvelope C T →ₗ[R] M}
    (h : ∀ (a : A) (b : B), f (tmul C T a b) = g (tmul C T a b)) : f = g := by
  ext x
  induction x using TensorEnvelope.inductionOn with
  | tmul_case a b => exact h a b
  | add u v hu hv => simp only [map_add, hu, hv]

end Semiring

section Ring

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] {C : ComTriAlgebra R A} {T : TridendriformAlgebra R B}

/-- Additive commutative group structure on `TensorEnvelope C T` inherited from $A \otimes_R B$,
whose underlying `AddCommMonoid` is definitionally `TensorEnvelope.instAddCommMonoid`. -/
instance instAddCommGroup : AddCommGroup (TensorEnvelope C T) :=
  inferInstanceAs (AddCommGroup (A ⊗[R] B))

/-- Associative non-unital ring structure on `TensorEnvelope C T`. -/
instance instNonUnitalRing : NonUnitalRing (TensorEnvelope C T) where
  __ := instAddCommGroup
  __ := instNonUnitalSemiring

end Ring

end TensorEnvelope

/-! ### 3. Associative `TensorEnvelope C T`-bimodule structure on `A ⊗[R] N` -/

section TensorBimodule

variable {R A B N : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid N] [Module R N]

/-- Left $R$-bilinear action of `TensorEnvelope C T` on $A \otimes_R N$ induced by `C` and a
tri-dendriform $B$-bimodule `M : Bimodule T N`. -/
def tensorBimoduleLsmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) : TensorEnvelope C T →ₗ[R] (A ⊗[R] N) →ₗ[R] (A ⊗[R] N) :=
  (TensorProduct.map₂ C.star M.lprec + TensorProduct.map₂ C.star.flip M.lsucc +
      TensorProduct.map₂ C.bullet M.ldot) ∘ₗ
    (TensorEnvelope.equivTensor C T).toLinearMap

theorem tensorBimoduleLsmul_def {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    tensorBimoduleLsmul C M =
      (TensorProduct.map₂ C.star M.lprec + TensorProduct.map₂ C.star.flip M.lsucc +
          TensorProduct.map₂ C.bullet M.ldot) ∘ₗ
        (TensorEnvelope.equivTensor C T).toLinearMap := by rfl

/-- Pure-tensor evaluation of `tensorBimoduleLsmul C M`. -/
@[simp, grind =]
theorem tensorBimoduleLsmul_tmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) (a₁ a₂ : A) (b₁ : B) (m : N) :
    tensorBimoduleLsmul C M (TensorEnvelope.tmul C T a₁ b₁) (a₂ ⊗ₜ[R] m) =
      C.star a₁ a₂ ⊗ₜ[R] M.lprec b₁ m + C.star a₂ a₁ ⊗ₜ[R] M.lsucc b₁ m +
        C.bullet a₁ a₂ ⊗ₜ[R] M.ldot b₁ m := by rfl

/-- Right $R$-bilinear action of `TensorEnvelope C T` on $A \otimes_R N$ induced by `C` and a
tri-dendriform $B$-bimodule `M : Bimodule T N`. -/
def tensorBimoduleRsmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) : (A ⊗[R] N) →ₗ[R] TensorEnvelope C T →ₗ[R] (A ⊗[R] N) :=
  LinearMap.compl₂
    (TensorProduct.map₂ C.star M.rprec + TensorProduct.map₂ C.star.flip M.rsucc +
      TensorProduct.map₂ C.bullet M.rdot)
    (TensorEnvelope.equivTensor C T).toLinearMap

theorem tensorBimoduleRsmul_def {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    tensorBimoduleRsmul C M =
      LinearMap.compl₂
        (TensorProduct.map₂ C.star M.rprec + TensorProduct.map₂ C.star.flip M.rsucc +
          TensorProduct.map₂ C.bullet M.rdot)
        (TensorEnvelope.equivTensor C T).toLinearMap := by rfl

/-- Pure-tensor evaluation of `tensorBimoduleRsmul C M`. -/
@[simp, grind =]
theorem tensorBimoduleRsmul_tmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) (a₁ a₂ : A) (m : N) (b₂ : B) :
    tensorBimoduleRsmul C M (a₁ ⊗ₜ[R] m) (TensorEnvelope.tmul C T a₂ b₂) =
      C.star a₁ a₂ ⊗ₜ[R] M.rprec m b₂ + C.star a₂ a₁ ⊗ₜ[R] M.rsucc m b₂ +
        C.bullet a₁ a₂ ⊗ₜ[R] M.rdot m b₂ := by rfl

variable (R A B N) in
private def splitInl : (A ⊗[R] B) →ₗ[R] A ⊗[R] (B × N) :=
  TensorProduct.map LinearMap.id (LinearMap.inl R B N)

variable (R A B N) in
private def splitInr : (A ⊗[R] N) →ₗ[R] A ⊗[R] (B × N) :=
  TensorProduct.map LinearMap.id (LinearMap.inr R B N)

variable (R A B N) in
private def splitSnd : (A ⊗[R] (B × N)) →ₗ[R] (A ⊗[R] N) :=
  TensorProduct.map LinearMap.id (LinearMap.snd R B N)

private theorem splitSnd_splitInr (u : A ⊗[R] N) :
    splitSnd R A B N (splitInr R A B N u) = u := by
  have hcomp : splitSnd R A B N ∘ₗ splitInr R A B N = LinearMap.id := by
    apply TensorProduct.ext'
    intro a m
    rfl
  exact LinearMap.congr_fun hcomp u

private theorem tensorEnvelopeMul_splitExtension_inl_inl {T : TridendriformAlgebra R B}
    (C : ComTriAlgebra R A) (M : Bimodule T N) (x y : TensorEnvelope C T) :
    tensorEnvelopeMul C M.splitExtension
        (splitInl R A B N (TensorEnvelope.equivTensor C T x))
        (splitInl R A B N (TensorEnvelope.equivTensor C T y)) =
      splitInl R A B N (TensorEnvelope.equivTensor C T (x * y)) := by
  induction x using TensorEnvelope.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, hx₁, hx₂]
  | tmul_case a₁ b₁ =>
    induction y using TensorEnvelope.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, mul_add, hy₁, hy₂]
    | tmul_case a₂ b₂ =>
      simp [splitInl]

private theorem tensorEnvelopeMul_splitExtension_inl_inr {T : TridendriformAlgebra R B}
    (C : ComTriAlgebra R A) (M : Bimodule T N) (x : TensorEnvelope C T) (u : A ⊗[R] N) :
    tensorEnvelopeMul C M.splitExtension
        (splitInl R A B N (TensorEnvelope.equivTensor C T x))
        (splitInr R A B N u) =
      splitInr R A B N (tensorBimoduleLsmul C M x u) := by
  induction x using TensorEnvelope.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul_case a₁ b₁ =>
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | tmul a₂ m =>
      simp [splitInl, splitInr]

private theorem tensorEnvelopeMul_splitExtension_inr_inl {T : TridendriformAlgebra R B}
    (C : ComTriAlgebra R A) (M : Bimodule T N) (u : A ⊗[R] N) (y : TensorEnvelope C T) :
    tensorEnvelopeMul C M.splitExtension
        (splitInr R A B N u)
        (splitInl R A B N (TensorEnvelope.equivTensor C T y)) =
      splitInr R A B N (tensorBimoduleRsmul C M u y) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  | tmul a₁ m =>
    induction y using TensorEnvelope.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul_case a₂ b₂ =>
      simp [splitInl, splitInr]

/-- Left, middle, and right associativity of `(tensorBimoduleLsmul C M, tensorBimoduleRsmul C M)`
over `TensorEnvelope C T`, deduced from `tensorEnvelopeMul_assoc C M.splitExtension`. -/
theorem isBimodulePair_tensorBimodule {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    RotaBaxter.IsBimodulePair (tensorBimoduleLsmul C M) (tensorBimoduleRsmul C M) := by
  refine ⟨fun x y u ↦ ?_, fun x u y ↦ ?_, fun u x y ↦ ?_⟩
  · have h := tensorEnvelopeMul_assoc C M.splitExtension
      (splitInl R A B N (TensorEnvelope.equivTensor C T x))
      (splitInl R A B N (TensorEnvelope.equivTensor C T y))
      (splitInr R A B N u)
    rw [tensorEnvelopeMul_splitExtension_inl_inl, tensorEnvelopeMul_splitExtension_inl_inr,
      tensorEnvelopeMul_splitExtension_inl_inr, tensorEnvelopeMul_splitExtension_inl_inr] at h
    simpa only [splitSnd_splitInr] using congrArg (splitSnd R A B N) h
  · have h := tensorEnvelopeMul_assoc C M.splitExtension
      (splitInl R A B N (TensorEnvelope.equivTensor C T x))
      (splitInr R A B N u)
      (splitInl R A B N (TensorEnvelope.equivTensor C T y))
    rw [tensorEnvelopeMul_splitExtension_inl_inr, tensorEnvelopeMul_splitExtension_inr_inl,
      tensorEnvelopeMul_splitExtension_inr_inl, tensorEnvelopeMul_splitExtension_inl_inr] at h
    simpa only [splitSnd_splitInr] using congrArg (splitSnd R A B N) h
  · have h := tensorEnvelopeMul_assoc C M.splitExtension
      (splitInr R A B N u)
      (splitInl R A B N (TensorEnvelope.equivTensor C T x))
      (splitInl R A B N (TensorEnvelope.equivTensor C T y))
    rw [tensorEnvelopeMul_splitExtension_inr_inl, tensorEnvelopeMul_splitExtension_inr_inl,
      tensorEnvelopeMul_splitExtension_inl_inl, tensorEnvelopeMul_splitExtension_inr_inl] at h
    simpa only [splitSnd_splitInr] using congrArg (splitSnd R A B N) h

/-- Bundled associative `TensorEnvelope C T`-bimodule structure on $A \otimes_R N$ induced by
`C : ComTriAlgebra R A` and a tri-dendriform $B$-bimodule `M : Bimodule T N`. -/
def tensorBimodule {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) : RotaBaxter.Bimodule R (TensorEnvelope C T) (A ⊗[R] N) :=
  RotaBaxter.Bimodule.ofIsBimodulePair (tensorBimoduleLsmul C M) (tensorBimoduleRsmul C M)
    (isBimodulePair_tensorBimodule C M)

theorem tensorBimodule_def {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    tensorBimodule C M =
      RotaBaxter.Bimodule.ofIsBimodulePair (tensorBimoduleLsmul C M) (tensorBimoduleRsmul C M)
        (isBimodulePair_tensorBimodule C M) := by rfl

@[grind =]
theorem tensorBimodule_lsmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    (tensorBimodule C M).lsmul = tensorBimoduleLsmul C M := by rfl

@[grind =]
theorem tensorBimodule_rsmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) :
    (tensorBimodule C M).rsmul = tensorBimoduleRsmul C M := by rfl

/-- Left action of `tensorBimodule C M` on pure tensors. -/
@[simp, grind =]
theorem tensorBimodule_lsmul_tmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) (a₁ a₂ : A) (b₁ : B) (m : N) :
    (tensorBimodule C M).lsmul (TensorEnvelope.tmul C T a₁ b₁) (a₂ ⊗ₜ[R] m) =
      C.star a₁ a₂ ⊗ₜ[R] M.lprec b₁ m + C.star a₂ a₁ ⊗ₜ[R] M.lsucc b₁ m +
        C.bullet a₁ a₂ ⊗ₜ[R] M.ldot b₁ m := by rfl

/-- Right action of `tensorBimodule C M` on pure tensors. -/
@[simp, grind =]
theorem tensorBimodule_rsmul_tmul {T : TridendriformAlgebra R B} (C : ComTriAlgebra R A)
    (M : Bimodule T N) (a₁ a₂ : A) (m : N) (b₂ : B) :
    (tensorBimodule C M).rsmul (a₁ ⊗ₜ[R] m) (TensorEnvelope.tmul C T a₂ b₂) =
      C.star a₁ a₂ ⊗ₜ[R] M.rprec m b₂ + C.star a₂ a₁ ⊗ₜ[R] M.rsucc m b₂ +
        C.bullet a₁ a₂ ⊗ₜ[R] M.rdot m b₂ := by rfl

/-- For the regular tri-dendriform bimodule `Bimodule.regular T`, the left action of
`tensorBimodule C (Bimodule.regular T)` intertwines multiplication on `TensorEnvelope C T` via
`TensorEnvelope.equivTensor C T`. -/
@[simp, grind =]
theorem tensorBimodule_regular_lsmul_equivTensor (C : ComTriAlgebra R A)
    (T : TridendriformAlgebra R B) (x y : TensorEnvelope C T) :
    (tensorBimodule C (Bimodule.regular T)).lsmul x (TensorEnvelope.equivTensor C T y) =
      TensorEnvelope.equivTensor C T (x * y) := by
  induction x using TensorEnvelope.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, add_mul, LinearMap.add_apply, hx₁, hx₂]
  | tmul_case a₁ b₁ =>
    induction y using TensorEnvelope.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, mul_add, hy₁, hy₂]
    | tmul_case a₂ b₂ => simp

/-- For the regular tri-dendriform bimodule `Bimodule.regular T`, the right action of
`tensorBimodule C (Bimodule.regular T)` intertwines multiplication on `TensorEnvelope C T` via
`TensorEnvelope.equivTensor C T`. -/
@[simp, grind =]
theorem tensorBimodule_regular_rsmul_equivTensor (C : ComTriAlgebra R A)
    (T : TridendriformAlgebra R B) (x y : TensorEnvelope C T) :
    (tensorBimodule C (Bimodule.regular T)).rsmul (TensorEnvelope.equivTensor C T x) y =
      TensorEnvelope.equivTensor C T (x * y) := by
  induction x using TensorEnvelope.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, add_mul, LinearMap.add_apply, hx₁, hx₂]
  | tmul_case a₁ b₁ =>
    induction y using TensorEnvelope.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, mul_add, hy₁, hy₂]
    | tmul_case a₂ b₂ => simp

/-- `TensorEnvelope.equivTensor C T` intertwines
`RotaBaxter.Bimodule.adjoint R (TensorEnvelope C T)` with `tensorBimodule C (Bimodule.regular T)`
on both left and right actions. -/
theorem equivTensor_intertwines_adjoint_regular (C : ComTriAlgebra R A)
    (T : TridendriformAlgebra R B) (x y : TensorEnvelope C T) :
    (tensorBimodule C (Bimodule.regular T)).lsmul x (TensorEnvelope.equivTensor C T y) =
      TensorEnvelope.equivTensor C T
        ((RotaBaxter.Bimodule.adjoint R (TensorEnvelope C T)).lsmul x y) ∧
    (tensorBimodule C (Bimodule.regular T)).rsmul (TensorEnvelope.equivTensor C T x) y =
      TensorEnvelope.equivTensor C T
        ((RotaBaxter.Bimodule.adjoint R (TensorEnvelope C T)).rsmul x y) := by
  simp

end TensorBimodule

section TensorBimoduleHochschild

variable {R A B N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- Pushing cochains forward along `TensorEnvelope.equivTensor C T` intertwines the Hochschild
coboundary of `RotaBaxter.Bimodule.adjoint R (TensorEnvelope C T)` with that of
`tensorBimodule C (Bimodule.regular T)` in every degree `n`. -/
theorem equivTensor_comp_adjoint_hochschildCoboundary (C : ComTriAlgebra R A)
    (T : TridendriformAlgebra R B) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (TensorEnvelope C T)) :
    (TensorEnvelope.equivTensor C T).toLinearMap.compMultilinearMap
        ((RotaBaxter.Bimodule.adjoint R (TensorEnvelope C T)).hochschildCoboundary n ψ) =
      (tensorBimodule C (Bimodule.regular T)).hochschildCoboundary n
        ((TensorEnvelope.equivTensor C T).toLinearMap.compMultilinearMap ψ) := by
  ext x
  rw [LinearMap.compMultilinearMap_apply,
    RotaBaxter.Bimodule.hochschildCoboundary_apply_eq_add_sum_add,
    RotaBaxter.Bimodule.hochschildCoboundary_apply_eq_add_sum_add]
  simp

/-- Degree-$1$ Hochschild coboundary formula for `(tensorBimodule C M)` on the tensor-induced
unary cochain `a ⊗ b ↦ a ⊗ f b`, matching the three-term expansion $T_0 - T_1 + T_2$ in Section III
of the source paper. -/
theorem tensorBimodule_hochschildCoboundary_one_tmul {T : TridendriformAlgebra R B}
    (C : ComTriAlgebra R A) (M : Bimodule T N) (f : B →ₗ[R] N) (a₁ a₂ : A) (b₁ b₂ : B) :
    (tensorBimodule C M).hochschildCoboundary 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) (TensorEnvelope C T) (A ⊗[R] N) 0
          (TensorProduct.map LinearMap.id f ∘ₗ (TensorEnvelope.equivTensor C T).toLinearMap))
        ![TensorEnvelope.tmul C T a₁ b₁, TensorEnvelope.tmul C T a₂ b₂] =
      C.star a₁ a₂ ⊗ₜ[R] (M.lprec b₁ (f b₂) - f (T.prec b₁ b₂) + M.rprec (f b₁) b₂) +
        C.star a₂ a₁ ⊗ₜ[R] (M.lsucc b₁ (f b₂) - f (T.succ b₁ b₂) + M.rsucc (f b₁) b₂) +
        C.bullet a₁ a₂ ⊗ₜ[R] (M.ldot b₁ (f b₂) - f (T.dot b₁ b₂) + M.rdot (f b₁) b₂) := by
  rw [(tensorBimodule C M).hochschildCoboundary_ofSubsingleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorEnvelope.equivTensor_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    tensorBimodule_lsmul_tmul, tensorBimodule_rsmul_tmul, TensorEnvelope.tmul_mul_tmul,
    map_add, TensorProduct.tmul_sub, TensorProduct.tmul_add]
  abel

end TensorBimoduleHochschild

/-! ### 4. Concrete non-vacuity and non-commutativity witnesses over `ℤ` -/

section NonVacuity

/-- On `C = Prod.comTriAlgebra ℤ` and `T = oneDimExample ℤ`, the pure tensor
`tmul C T (1, 0) (oneDimBasisVec ℤ)` is an idempotent in `TensorEnvelope C T`. -/
theorem tensorEnvelope_oneDimExample_tmul_idempotent :
    TensorEnvelope.tmul (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) (1, 0) (oneDimBasisVec ℤ) *
        TensorEnvelope.tmul (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) (1, 0) (oneDimBasisVec ℤ) =
      TensorEnvelope.tmul (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) (1, 0) (oneDimBasisVec ℤ) := by
  rw [TensorEnvelope.tmul_mul_tmul, Prod.comTriAlgebra_star_apply, Prod.comTriAlgebra_bullet_apply,
    oneDimExample_prec_basis, oneDimExample_succ_basis, oneDimExample_dot_basis]
  simp only [mul_one, map_neg, add_neg_cancel_right]

/-- Non-vacuity witness: the associative multiplication on
`TensorEnvelope (Prod.comTriAlgebra ℤ) (oneDimExample ℤ)` is nonzero. -/
theorem tensorEnvelope_oneDimExample_mul_ne_zero :
    TensorEnvelope.tmul (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) (1, 0) (oneDimBasisVec ℤ) *
        TensorEnvelope.tmul (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) (1, 0) (oneDimBasisVec ℤ) ≠
      0 := by
  rw [tensorEnvelope_oneDimExample_tmul_idempotent]
  intro h
  let φ : (ℤ × ℤ) →ₗ[ℤ] (Fin 1 → ℤ) →ₗ[ℤ] ℤ :=
    LinearMap.compl₂ (LinearMap.mul ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ)
      (LinearMap.proj (0 : Fin 1))
  have h1 := congrArg (TensorEnvelope.lift (Prod.comTriAlgebra ℤ) (oneDimExample ℤ) φ) h
  simp only [TensorEnvelope.lift_tmul, map_zero, φ, LinearMap.compl₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, oneDimBasisVec_apply_zero,
    LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero h1

/-- Non-commutativity witness: on `C = Prod.comTriAlgebra ℤ` and
`T = (Prod.fstProjDendriformAlgebra ℤ).toTridendriformAlgebra`, the associative algebra
`TensorEnvelope C T` has genuinely non-commutative multiplication. -/
theorem tensorEnvelope_fstProj_mul_not_comm :
    let C := Prod.comTriAlgebra ℤ
    let T := (Prod.fstProjDendriformAlgebra ℤ).toTridendriformAlgebra
    TensorEnvelope.tmul C T (0, 1) (0, 1) * TensorEnvelope.tmul C T (1, 0) (0, 1) ≠
      TensorEnvelope.tmul C T (1, 0) (0, 1) * TensorEnvelope.tmul C T (0, 1) (0, 1) := by
  intro C T h
  let ψ : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    LinearMap.compl₂ (LinearMap.mul ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
  have h1 := congrArg (TensorEnvelope.lift C T ψ) h
  simp only [C, T, TensorEnvelope.tmul_mul_tmul, Prod.comTriAlgebra_star_apply,
    Prod.comTriAlgebra_bullet_apply, DendriformAlgebra.toTridendriformAlgebra_prec_apply,
    DendriformAlgebra.toTridendriformAlgebra_succ_apply,
    DendriformAlgebra.toTridendriformAlgebra_dot_apply,
    Prod.fstProjDendriformAlgebra_prec_apply, Prod.fstProjDendriformAlgebra_succ_apply,
    map_add, TensorEnvelope.lift_tmul, ψ, LinearMap.compl₂_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.mul_apply'] at h1
  omega

end NonVacuity

end Papers.arxiv_2512_19322
