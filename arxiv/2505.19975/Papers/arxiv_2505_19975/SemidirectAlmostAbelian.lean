
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana del Barco, Gustavo Infanti,
   Exequiel Rivas, Paul Schwahn, "Formalizing a classification theorem for low-dimensional
   solvable Lie algebras in Lean", arXiv:2505.19975, https://arxiv.org/abs/2505.19975. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.RingTheory.Finiteness.Prod
public import Papers.arxiv_2505_19975.Instances

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Semidirect Products and Almost Abelian Lie Algebras (`arXiv:2505.19975v1`, Section 5.3--5.4)

This module formalizes the semidirect product construction for Lie algebras and the theory of
almost abelian Lie algebras from Sections 5.3 and 5.4 of del Barco, Infanti, Rivas, and Schwahn
(`arXiv:2505.19975v1`):

* `LieSemidirectProduct L J φ` (with scoped notation `L ⋉[φ] J`): the semidirect product of Lie
  algebras `L` and `J` along a Lie algebra homomorphism `φ : L →ₗ⁅K⁆ LieDerivation K J J`, defined
  on the underlying product type `L × J` with bracket
  `⁅a, b⁆ = (⁅a.1, b.1⁆, φ a.1 b.2 - φ b.1 a.2 + ⁅a.2, b.2⁆)`.
* `LieSemidirectProduct.leftSubalgebra`, `LieSemidirectProduct.rightIdeal`,
  `LieSemidirectProduct.rightIdealEquiv`, `Prod.toLieSemidirectProduct`, and the canonical
  isomorphism `LieSemidirectProduct.equivSemiDirectSum` with Mathlib's
  `LieAlgebra.SemiDirectSum`.
* The general series of affine Lie algebras `GeneralAffine K n`
  ($\mathfrak{aff}(\mathbb{K}^n) = \mathrm{End}(\mathbb{K}^n) \ltimes \mathbb{K}^n$) and hyperbolic
  Lie algebras `GeneralHyperbolic K m`
  ($\mathfrak{hyp}_{m+1}(\mathbb{K}) = \mathbb{K} \ltimes \mathbb{K}^m$).
* `LieAlgebra.IsAlmostAbelian K L`: a Lie algebra `L` over a field `K` is almost abelian if it
  admits an abelian Lie ideal `I` of codimension one
  (`Module.finrank K L = Module.finrank K I + 1`).
* `LieSemidirectProduct.isAlmostAbelian`: any semidirect product `K ⋉[φ] L` with `[IsLieAbelian L]`
  is almost abelian.
* `LieAlgebra.semidirectProduct_of_codim_one_ideal`: any Lie algebra `L` over a field `K` with a
  codimension-one ideal `I` is isomorphic to a semidirect product `K ⋉[φ] I`.
* Semidirect product decompositions and `LieAlgebra.IsAlmostAbelian` proofs for all model Lie
  algebras of dimension 1, 2, and 3 from Table 1 (`Dim1.Abelian`, `Dim2.Abelian`, `Dim2.Affine`,
  `Dim3.Abelian`, `Dim3.Heisenberg`, `Dim3.AffinePlusAbelian`, `Dim3.Hyperbolic`, `Dim3.Family`).
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

/-! ### Section 5.3: The Semidirect Product of Lie Algebras -/

/-- **The semidirect product of two Lie algebras `L` and `J`** along a Lie algebra homomorphism
`φ : L →ₗ⁅K⁆ LieDerivation K J J` (`arXiv:2505.19975v1`, Section 5.3). Defined on the product
type `L × J` so that the underlying `K`-module structure agrees with `L × J`. -/
def LieSemidirectProduct {K : Type*} (L J : Type*) [CommRing K] [LieRing L] [LieRing J]
    [LieAlgebra K L] [LieAlgebra K J] (_φ : L →ₗ⁅K⁆ LieDerivation K J J) : Type _ :=
  L × J

/-- Scoped notation `L ⋉[φ] J` for `LieSemidirectProduct L J φ` (`arXiv:2505.19975v1`,
Section 5.3). -/
scoped notation:65 L " ⋉[" φ "] " J:65 => LieSemidirectProduct L J φ

namespace LieSemidirectProduct

variable {K L J : Type*} [CommRing K] [LieRing L] [LieRing J] [LieAlgebra K L] [LieAlgebra K J]
  {φ : L →ₗ⁅K⁆ LieDerivation K J J}

instance instAddCommGroup : AddCommGroup (L ⋉[φ] J) :=
  inferInstanceAs (AddCommGroup (L × J))

instance instModule : Module K (L ⋉[φ] J) :=
  inferInstanceAs (Module K (L × J))

instance instModuleFinite [Module.Finite K L] [Module.Finite K J] :
    Module.Finite K (L ⋉[φ] J) :=
  inferInstanceAs (Module.Finite K (L × J))

instance instModuleFree [Module.Free K L] [Module.Free K J] :
    Module.Free K (L ⋉[φ] J) :=
  inferInstanceAs (Module.Free K (L × J))

instance instBracket : Bracket (L ⋉[φ] J) (L ⋉[φ] J) where
  bracket a b := (⁅a.1, b.1⁆, φ a.1 b.2 - φ b.1 a.2 + ⁅a.2, b.2⁆)

@[ext]
theorem ext {a b : L ⋉[φ] J} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b :=
  Prod.ext h1 h2

@[simp] theorem zero_fst : (0 : L ⋉[φ] J).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : L ⋉[φ] J).2 = 0 := rfl
@[simp] theorem add_fst (a b : L ⋉[φ] J) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem add_snd (a b : L ⋉[φ] J) : (a + b).2 = a.2 + b.2 := rfl
@[simp] theorem sub_fst (a b : L ⋉[φ] J) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem sub_snd (a b : L ⋉[φ] J) : (a - b).2 = a.2 - b.2 := rfl
@[simp] theorem neg_fst (a : L ⋉[φ] J) : (-a).1 = -a.1 := rfl
@[simp] theorem neg_snd (a : L ⋉[φ] J) : (-a).2 = -a.2 := rfl
@[simp] theorem smul_fst (c : K) (a : L ⋉[φ] J) : (c • a).1 = c • a.1 := rfl
@[simp] theorem smul_snd (c : K) (a : L ⋉[φ] J) : (c • a).2 = c • a.2 := rfl
@[simp] theorem bracket_fst (a b : L ⋉[φ] J) : ⁅a, b⁆.1 = ⁅a.1, b.1⁆ := rfl

@[simp]
theorem bracket_snd (a b : L ⋉[φ] J) :
    ⁅a, b⁆.2 = φ a.1 b.2 - φ b.1 a.2 + ⁅a.2, b.2⁆ := rfl

instance instLieRing : LieRing (L ⋉[φ] J) where
  add_lie a b c := by
    ext
    · exact add_lie a.1 b.1 c.1
    · simp only [bracket_snd, add_fst, add_snd, map_add, LieDerivation.add_apply, add_lie]
      abel
  lie_add a b c := by
    ext
    · exact lie_add a.1 b.1 c.1
    · simp only [bracket_snd, add_fst, add_snd, map_add, LieDerivation.add_apply, lie_add]
      abel
  lie_self a := by
    ext
    · exact lie_self a.1
    · simp only [bracket_snd, sub_self, lie_self, add_zero, zero_snd]
  leibniz_lie a b c := by
    ext
    · exact leibniz_lie a.1 b.1 c.1
    · simp only [bracket_fst, bracket_snd, add_snd, map_add, map_sub, LieHom.map_lie,
        LieDerivation.apply_lie_eq_add, LieDerivation.lie_apply,
        lie_add, lie_sub, add_lie, sub_lie]
      have h1 : ⁅a.2, φ b.1 c.2⁆ = -⁅φ b.1 c.2, a.2⁆ := (lie_skew a.2 (φ b.1 c.2)).symm
      have h2 : ⁅a.2, φ c.1 b.2⁆ = -⁅φ c.1 b.2, a.2⁆ := (lie_skew a.2 (φ c.1 b.2)).symm
      have h3 : ⁅a.2, ⁅b.2, c.2⁆⁆ = ⁅⁅a.2, b.2⁆, c.2⁆ + ⁅b.2, ⁅a.2, c.2⁆⁆ :=
        leibniz_lie a.2 b.2 c.2
      have h4 : ⁅φ c.1 a.2, b.2⁆ = -⁅b.2, φ c.1 a.2⁆ := (lie_skew (φ c.1 a.2) b.2).symm
      rw [h1, h2, h3, h4]
      abel

instance instLieAlgebra : LieAlgebra K (L ⋉[φ] J) where
  lie_smul c a b := by
    ext
    · exact lie_smul c a.1 b.1
    · simp only [bracket_snd, smul_fst, smul_snd, map_smul, LieDerivation.smul_apply,
        lie_smul, smul_add, smul_sub]

@[simp]
theorem finrank_eq [Module.Finite K L] [Module.Finite K J] [Module.Free K L] [Module.Free K J]
    [StrongRankCondition K] :
    Module.finrank K (L ⋉[φ] J) = Module.finrank K L + Module.finrank K J :=
  Module.finrank_prod

/-- The left inclusion `L →ₗ⁅K⁆ L ⋉[φ] J` given by `x ↦ (x, 0)` (`arXiv:2505.19975v1`,
Section 5.3). -/
def inl : L →ₗ⁅K⁆ L ⋉[φ] J where
  toFun x := (x, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm
  map_lie' {x y} :=
    Prod.ext rfl (by change (0 : J) = φ x 0 - φ y 0 + ⁅(0 : J), 0⁆; simp)

@[simp] theorem inl_fst (x : L) : (inl (φ := φ) x).1 = x := rfl
@[simp] theorem inl_snd (x : L) : (inl (φ := φ) x).2 = 0 := rfl

/-- The first projection `L ⋉[φ] J →ₗ⁅K⁆ L` given by `a ↦ a.1` (`arXiv:2505.19975v1`,
Section 5.3). -/
def fst : L ⋉[φ] J →ₗ⁅K⁆ L where
  toFun a := a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

@[simp] theorem fst_apply (a : L ⋉[φ] J) : fst a = a.1 := rfl

/-- The right `K`-linear inclusion `J →ₗ[K] L ⋉[φ] J` given by `y ↦ (0, y)`. -/
def inr : J →ₗ[K] L ⋉[φ] J where
  toFun y := (0, y)
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_smul' c _ := Prod.ext (smul_zero c).symm rfl

@[simp] theorem inr_fst (y : J) : (inr (φ := φ) y).1 = 0 := rfl
@[simp] theorem inr_snd (y : J) : (inr (φ := φ) y).2 = y := rfl

/-- The right Lie algebra inclusion `J →ₗ⁅K⁆ L ⋉[φ] J` given by `y ↦ (0, y)`. -/
def inrLieHom : J →ₗ⁅K⁆ L ⋉[φ] J where
  __ := inr (φ := φ)
  map_lie' {x y} :=
    Prod.ext (lie_self 0).symm (by change ⁅x, y⁆ = φ 0 y - φ 0 x + ⁅x, y⁆; simp)

@[simp] theorem inrLieHom_fst (y : J) : (inrLieHom (φ := φ) y).1 = 0 := rfl
@[simp] theorem inrLieHom_snd (y : J) : (inrLieHom (φ := φ) y).2 = y := rfl

/-- **The acting Lie algebra `L` as a Lie subalgebra of `L ⋉[φ] J`** (`arXiv:2505.19975v1`,
Section 5.3). -/
def leftSubalgebra : LieSubalgebra K (L ⋉[φ] J) :=
  LieHom.range (inl (φ := φ))

/-- **The ideal `J` as a Lie ideal of `L ⋉[φ] J`** (`arXiv:2505.19975v1`, Section 5.3), defined
as the kernel of `fst : L ⋉[φ] J →ₗ⁅K⁆ L`. -/
def rightIdeal : LieIdeal K (L ⋉[φ] J) :=
  LieHom.ker (fst (φ := φ))

@[simp]
theorem mem_rightIdeal_iff (a : L ⋉[φ] J) : a ∈ rightIdeal (φ := φ) ↔ a.1 = 0 :=
  Iff.rfl

/-- **Canonical Lie algebra isomorphism `J ≃ₗ⁅K⁆ rightIdeal`** (`arXiv:2505.19975v1`,
Section 5.3). -/
def rightIdealEquiv : J ≃ₗ⁅K⁆ rightIdeal (φ := φ) where
  toFun y := ⟨(0, y), rfl⟩
  invFun a := a.1.2
  left_inv _ := rfl
  right_inv a := by
    ext
    · exact a.2.symm
    · rfl
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl)
  map_smul' c _ := Subtype.ext (Prod.ext (smul_zero c).symm rfl)
  map_lie' {x y} :=
    Subtype.ext (Prod.ext (lie_self 0).symm (by change ⁅x, y⁆ = φ 0 y - φ 0 x + ⁅x, y⁆; simp))

@[simp]
theorem coe_rightIdealEquiv_apply (y : J) :
    ((rightIdealEquiv (φ := φ) y : rightIdeal (φ := φ)) : L ⋉[φ] J) = (0, y) := rfl

@[simp]
theorem rightIdealEquiv_symm_apply (a : rightIdeal (φ := φ)) :
    (rightIdealEquiv (φ := φ)).symm a = a.1.2 := rfl

instance instIsLieAbelianRightIdeal [IsLieAbelian J] :
    IsLieAbelian (rightIdeal (φ := φ)) where
  trivial a b := by
    apply (rightIdealEquiv (φ := φ)).symm.injective
    have h := (rightIdealEquiv (φ := φ)).symm.map_lie a b
    rw [trivial_lie_zero J J, ← map_zero (rightIdealEquiv (φ := φ)).symm] at h
    exact h

@[simp]
theorem finrank_rightIdeal :
    Module.finrank K (rightIdeal (φ := φ)) = Module.finrank K J :=
  (rightIdealEquiv (φ := φ)).symm.toLinearEquiv.finrank_eq

/-- **Canonical Lie algebra isomorphism between `L ⋉[φ] J` and Mathlib's
`_root_.LieAlgebra.SemiDirectSum J L φ`** (`arXiv:2505.19975v1`, Section 5.3). -/
def equivSemiDirectSum : (L ⋉[φ] J) ≃ₗ⁅K⁆ _root_.LieAlgebra.SemiDirectSum J L φ where
  toFun a := ⟨a.2, a.1⟩
  invFun x := (x.right, x.left)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {a b} := by
    ext
    · change φ a.1 b.2 - φ b.1 a.2 + ⁅a.2, b.2⁆ = ⁅a.2, b.2⁆ + φ a.1 b.2 - φ b.1 a.2
      abel
    · rfl

end LieSemidirectProduct

/-- **For the zero representation `φ = 0`, the semidirect product reduces to the direct product**
(`arXiv:2505.19975v1`, Section 5.3). -/
def Prod.toLieSemidirectProduct {K L J : Type*} [CommRing K] [LieRing L] [LieRing J]
    [LieAlgebra K L] [LieAlgebra K J] :
    (L × J) ≃ₗ⁅K⁆ L ⋉[(0 : L →ₗ⁅K⁆ LieDerivation K J J)] J where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {a b} :=
    Prod.ext rfl
      (by
        change ⁅a.2, b.2⁆ =
          (0 : L →ₗ⁅K⁆ LieDerivation K J J) a.1 b.2 -
            (0 : L →ₗ⁅K⁆ LieDerivation K J J) b.1 a.2 + ⁅a.2, b.2⁆
        simp)

/-! ### General Affine and Hyperbolic Lie Algebra Series -/

section GeneralSeries

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance LieAlgebra.instSubsingletonMkAbelian {K V : Type*} [Subsingleton V] :
    Subsingleton (LieAlgebra.mkAbelian K V) :=
  inferInstanceAs (Subsingleton V)

@[simp]
theorem LieAlgebra.mkAbelian_zero_apply {K ι V : Type*} [AddCommGroup V]
    (i : ι) :
    (0 : LieAlgebra.mkAbelian K (ι → V)) i = 0 := rfl

@[simp]
theorem LieAlgebra.mkAbelian_add_apply {K ι V : Type*} [AddCommGroup V]
    (x y : LieAlgebra.mkAbelian K (ι → V)) (i : ι) :
    (x + y) i = x i + y i := rfl

@[simp]
theorem LieAlgebra.mkAbelian_sub_apply {K ι V : Type*} [AddCommGroup V]
    (x y : LieAlgebra.mkAbelian K (ι → V)) (i : ι) :
    (x - y) i = x i - y i := rfl

@[simp]
theorem LieAlgebra.mkAbelian_neg_apply {K ι V : Type*} [AddCommGroup V]
    (x : LieAlgebra.mkAbelian K (ι → V)) (i : ι) :
    (-x) i = -x i := rfl

@[simp]
theorem LieAlgebra.mkAbelian_smul_apply {K ι V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (c : K) (x : LieAlgebra.mkAbelian K (ι → V)) (i : ι) :
    (c • x) i = c • x i := rfl

/-- Any single Lie derivation `D : LieDerivation K J J` induces a Lie algebra homomorphism
`K →ₗ⁅K⁆ LieDerivation K J J` via `c ↦ c • D`, where `K` carries the commutative associative Lie
bracket (`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def LieDerivation.singletonHom {K J : Type*} [CommRing K] [LieRing J] [LieAlgebra K J]
    (D : LieDerivation K J J) : K →ₗ⁅K⁆ LieDerivation K J J where
  toFun c := c • D
  map_add' c₁ c₂ := add_smul c₁ c₂ D
  map_smul' c₁ c₂ := mul_smul c₁ c₂ D
  map_lie' {c₁ c₂} := by
    have hc : ⁅c₁, c₂⁆ = 0 := by
      change c₁ * c₂ - c₂ * c₁ = 0
      rw [mul_comm, sub_self]
    rw [hc, zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

@[simp]
theorem LieDerivation.singletonHom_apply {K J : Type*} [CommRing K] [LieRing J] [LieAlgebra K J]
    (D : LieDerivation K J J) (c : K) :
    LieDerivation.singletonHom D c = c • D := rfl

@[simp]
theorem LieDerivation.singletonHom_apply_apply {K J : Type*} [CommRing K] [LieRing J]
    [LieAlgebra K J] (D : LieDerivation K J J) (c : K) (y : J) :
    LieDerivation.singletonHom D c y = c • D y := rfl

/-- **The general affine Lie algebra $\mathfrak{aff}(\mathbb{K}^n) =
\mathrm{End}(\mathbb{K}^n) \ltimes \mathbb{K}^n$** (`arXiv:2505.19975v1`, Section 5.3). -/
abbrev GeneralAffine (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  Module.End K (LieAlgebra.mkAbelian K (Fin n → K)) ⋉[(Abelian.DerivationOfLinearMap K
    (LieAlgebra.mkAbelian K (Fin n → K))).toLieHom] LieAlgebra.mkAbelian K (Fin n → K)

/-- **The general hyperbolic Lie algebra $\mathfrak{hyp}_{m+1}(\mathbb{K}) =
\mathbb{K} \ltimes \mathbb{K}^m$** (`arXiv:2505.19975v1`, Section 5.3), where `1 : K` acts on the
abelian ideal `K^m` as the identity derivation. -/
abbrev GeneralHyperbolic (K : Type*) [CommRing K] (m : ℕ) : Type _ :=
  K ⋉[LieDerivation.singletonHom (Abelian.DerivationOfLinearMap K
    (LieAlgebra.mkAbelian K (Fin m → K)) LinearMap.id)]
    LieAlgebra.mkAbelian K (Fin m → K)

end GeneralSeries

/-! ### Section 5.4: Almost Abelian Lie Algebras -/

section AlmostAbelian

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **An almost abelian Lie algebra** (`arXiv:2505.19975v1`, Section 5.4) is a Lie algebra `L`
over a field `K` that contains an abelian Lie ideal `I` of codimension one
(`Module.finrank K L = Module.finrank K I + 1`). -/
def LieAlgebra.IsAlmostAbelian (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∃ I : LieIdeal K L, IsLieAbelian I ∧ Module.finrank K L = Module.finrank K I + 1

/-- **Being almost abelian is preserved under Lie algebra isomorphisms**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem LieAlgebra.IsAlmostAbelian.of_lieEquiv {K L L' : Type*} [Field K] [LieRing L] [LieRing L']
    [LieAlgebra K L] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') (h : LieAlgebra.IsAlmostAbelian K L) :
    LieAlgebra.IsAlmostAbelian K L' := by
  rcases h with ⟨I, hI_ab, hdim⟩
  let I' : LieIdeal K L' := LieIdeal.map e.toLieHom I
  let eI : I ≃ₗ⁅K⁆ I' := LieEquiv.ofIdeals e I I' rfl
  have hI'_ab : IsLieAbelian I' :=
    ⟨fun x y ↦ by
      apply eI.symm.injective
      have hxy := eI.symm.map_lie x y
      rw [trivial_lie_zero I I, ← map_zero eI.symm] at hxy
      exact hxy⟩
  refine ⟨I', hI'_ab, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq, ← eI.toLinearEquiv.finrank_eq, hdim]

/-- **Every semidirect product `K ⋉[φ] L` with an abelian ideal `L` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem LieSemidirectProduct.isAlmostAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {φ : K →ₗ⁅K⁆ LieDerivation K L L} [IsLieAbelian L] :
    LieAlgebra.IsAlmostAbelian K (K ⋉[φ] L) := by
  refine ⟨LieSemidirectProduct.rightIdeal (φ := φ), inferInstance, ?_⟩
  rw [LieSemidirectProduct.finrank_eq, LieSemidirectProduct.finrank_rightIdeal,
    Module.finrank_self, add_comm]

/-- **Structure theorem for Lie algebras with a codimension-one ideal** (`arXiv:2505.19975v1`,
Section 5.4): if a Lie algebra `L` over a field `K` has a Lie ideal `I` satisfying
`Module.finrank K L = Module.finrank K I + 1`, then `L` is isomorphic to a semidirect product
`K ⋉[φ] I`. -/
theorem LieAlgebra.semidirectProduct_of_codim_one_ideal {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (I : LieIdeal K L) (hdim : Module.finrank K L = Module.finrank K I + 1) :
    ∃ φ : K →ₗ⁅K⁆ LieDerivation K I I, Nonempty (L ≃ₗ⁅K⁆ K ⋉[φ] I) := by
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hne : I.toSubmodule ≠ ⊤ := by
    intro htop
    have htop_dim : Module.finrank K I = Module.finrank K L := by
      change Module.finrank K I.toSubmodule = Module.finrank K L
      rw [htop, finrank_top]
    omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : L, e₀ ∉ I := by
    by_contra! hall
    apply hne
    rw [eq_top_iff]
    intro x _
    exact hall x
  let D : LieDerivation K I I :=
    { toFun := fun y ↦ ⟨⁅e₀, y.1⁆, I.lie_mem y.2⟩
      map_add' := fun y₁ y₂ ↦ by ext; exact lie_add e₀ y₁.1 y₂.1
      map_smul' := fun c y ↦ by ext; exact lie_smul c e₀ y.1
      leibniz' := fun y₁ y₂ ↦ by
        ext
        change ⁅e₀, ⁅y₁.1, y₂.1⁆⁆ = ⁅y₁.1, ⁅e₀, y₂.1⁆⁆ - ⁅y₂.1, ⁅e₀, y₁.1⁆⁆
        rw [leibniz_lie, ← lie_skew y₂.1 ⁅e₀, y₁.1⁆]
        abel }
  let φ : K →ₗ⁅K⁆ LieDerivation K I I := LieDerivation.singletonHom D
  let f : (K ⋉[φ] I) →ₗ[K] L :=
    { toFun := fun p ↦ p.1 • e₀ + p.2.1
      map_add' := fun p q ↦ by
        change (p.1 + q.1) • e₀ + (p.2.1 + q.2.1) = (p.1 • e₀ + p.2.1) + (q.1 • e₀ + q.2.1)
        rw [add_smul]
        abel
      map_smul' := fun c p ↦ by
        change (c * p.1) • e₀ + c • p.2.1 = c • (p.1 • e₀ + p.2.1)
        rw [mul_smul, smul_add] }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    change p.1 • e₀ + p.2.1 = 0 at hp
    have hp1 : p.1 = 0 := by
      by_contra hc
      apply he₀
      have hce : p.1 • e₀ = -p.2.1 := eq_neg_of_add_eq_zero_left hp
      have he : e₀ = p.1⁻¹ • (-p.2.1) := by
        rw [← hce, inv_smul_smul₀ hc]
      rw [he]
      exact I.toSubmodule.smul_mem _ (I.toSubmodule.neg_mem p.2.2)
    have hp2 : p.2 = 0 := by
      ext
      have h0 : (0 : K) • e₀ + p.2.1 = 0 := by rw [← hp1]; exact hp
      simpa using h0
    exact LieSemidirectProduct.ext hp1 hp2
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hf_inj, LieSemidirectProduct.finrank_eq,
      Module.finrank_self, hdim, add_comm]
  let ψ : (K ⋉[φ] I) ≃ₗ[K] L := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let ψLie : (K ⋉[φ] I) ≃ₗ⁅K⁆ L :=
    { ψ with
      map_lie' := fun {p q} ↦ by
        change ⁅p.1, q.1⁆ • e₀ + (p.1 • ⁅e₀, q.2.1⁆ - q.1 • ⁅e₀, p.2.1⁆ + ⁅p.2.1, q.2.1⁆) =
          ⁅p.1 • e₀ + p.2.1, q.1 • e₀ + q.2.1⁆
        have hK : ⁅p.1, q.1⁆ = 0 := by
          change p.1 * q.1 - q.1 * p.1 = 0
          rw [mul_comm, sub_self]
        have hskew : ⁅p.2.1, e₀⁆ = -⁅e₀, p.2.1⁆ := (lie_skew p.2.1 e₀).symm
        rw [hK, zero_smul, zero_add]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hskew,
          smul_neg, smul_zero, zero_add]
        abel }
  exact ⟨φ, ⟨ψLie.symm⟩⟩

/-! ### Semidirect Product Decompositions and Almost-Abelianness of Low-Dimensional Models -/

/-- The 1-dimensional abelian Lie algebra `Dim1.Abelian K = K` is isomorphic to
`K ⋉[0] mkAbelian K (Fin 0 → K)`. -/
def Dim1.equivSemidirect (K : Type*) [CommRing K] :
    Dim1.Abelian K ≃ₗ⁅K⁆
      K ⋉[(0 : K →ₗ⁅K⁆ LieDerivation K (LieAlgebra.mkAbelian K (Fin 0 → K))
        (LieAlgebra.mkAbelian K (Fin 0 → K)))]
        LieAlgebra.mkAbelian K (Fin 0 → K) where
  toFun c := (c, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    ext
    · rfl
    · exact Subsingleton.elim _ _
  map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_lie' {_ _} := Prod.ext rfl (Subsingleton.elim _ _)

/-- **The 1-dimensional abelian Lie algebra `Dim1.Abelian K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim1.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim1.Abelian K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim1.equivSemidirect K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- The 2-dimensional abelian Lie algebra `Dim2.Abelian K` is isomorphic to
`K ⋉[0] mkAbelian K (Fin 1 → K)`. -/
def Dim2.Abelian.equivSemidirect (K : Type*) [CommRing K] :
    Dim2.Abelian K ≃ₗ⁅K⁆
      K ⋉[(0 : K →ₗ⁅K⁆ LieDerivation K (LieAlgebra.mkAbelian K (Fin 1 → K))
        (LieAlgebra.mkAbelian K (Fin 1 → K)))]
        LieAlgebra.mkAbelian K (Fin 1 → K) where
  toFun l := ((l 0, (fun _ ↦ l 1 : LieAlgebra.mkAbelian K (Fin 1 → K))) :
    K ⋉[(0 : K →ₗ⁅K⁆ LieDerivation K (LieAlgebra.mkAbelian K (Fin 1 → K))
      (LieAlgebra.mkAbelian K (Fin 1 → K)))] LieAlgebra.mkAbelian K (Fin 1 → K))
  invFun p := (![p.1, p.2 0] : Dim2.Abelian K)
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring
    · funext i; fin_cases i
      change (0 : K) = 0 - 0 + 0
      ring

/-- **The 2-dimensional abelian Lie algebra `Dim2.Abelian K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim2.Abelian.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim2.Abelian K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim2.Abelian.equivSemidirect K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- **The 2-dimensional affine Lie algebra `Dim2.Affine K` is isomorphic to
`GeneralHyperbolic K 1 = K ⋉[id] K`** (`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def Dim2.Affine.equivGeneralHyperbolic (K : Type*) [CommRing K] :
    Dim2.Affine K ≃ₗ⁅K⁆ GeneralHyperbolic K 1 where
  toFun l := ((l 0, (fun _ ↦ l 1 : LieAlgebra.mkAbelian K (Fin 1 → K))) : GeneralHyperbolic K 1)
  invFun p := (![p.1, p.2 0] : Dim2.Affine K)
  left_inv l := by ext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring
    · funext i; fin_cases i
      change l 0 * r 1 - r 0 * l 1 = l 0 * r 1 - r 0 * l 1 + 0
      ring

/-- **The 2-dimensional affine Lie algebra `Dim2.Affine K` is isomorphic to
`GeneralAffine K 1 = End(K) ⋉ K`** (`arXiv:2505.19975v1`, Section 5.3). -/
def Dim2.Affine.equivGeneralAffine (K : Type*) [CommRing K] :
    Dim2.Affine K ≃ₗ⁅K⁆ GeneralAffine K 1 where
  toFun l :=
    ((l 0 • (LinearMap.id : Module.End K (LieAlgebra.mkAbelian K (Fin 1 → K))),
      (fun _ ↦ l 1 : LieAlgebra.mkAbelian K (Fin 1 → K))) : GeneralAffine K 1)
  invFun p := (![(p.1 (fun _ ↦ (1 : K))) 0, p.2 0] : Dim2.Affine K)
  left_inv l := by
    ext i
    fin_cases i
    · change (l 0 * 1 : K) = l 0
      ring
    · rfl
  right_inv p := by
    ext x
    · funext i; fin_cases i
      have hx : x = x 0 • (fun _ : Fin 1 ↦ (1 : K)) := by
        funext j; fin_cases j; change x 0 = x 0 * 1; ring
      have hp : p.1 x = x 0 • p.1 (fun _ : Fin 1 ↦ (1 : K)) := by
        conv_lhs => rw [hx]
        exact map_smul p.1 (x 0) (fun _ : Fin 1 ↦ (1 : K))
      change (p.1 (fun _ ↦ (1 : K))) 0 * x 0 = (p.1 x) 0
      rw [hp]
      change (p.1 (fun _ ↦ (1 : K))) 0 * x 0 = x 0 * (p.1 (fun _ ↦ (1 : K))) 0
      ring
    · funext i; fin_cases i; rfl
  map_add' x y := by
    ext v
    · funext i
      change (x 0 + y 0) * v i = x 0 * v i + y 0 * v i
      ring
    · rfl
  map_smul' c x := by
    ext v
    · funext i
      change (c * x 0) * v i = c * (x 0 * v i)
      ring
    · rfl
  map_lie' {l r} := by
    ext v
    · funext i
      change (0 : K) * v i = l 0 * (r 0 * v i) - r 0 * (l 0 * v i)
      ring
    · funext i; fin_cases i
      change l 0 * r 1 - r 0 * l 1 = l 0 * r 1 - r 0 * l 1 + 0
      ring

/-- **The 2-dimensional affine Lie algebra `Dim2.Affine K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim2.Affine.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim2.Affine K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim2.Affine.equivGeneralHyperbolic K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- The 3-dimensional abelian Lie algebra `Dim3.Abelian K` is isomorphic to
`K ⋉[0] mkAbelian K (Fin 2 → K)`. -/
def Dim3.Abelian.equivSemidirect (K : Type*) [CommRing K] :
    Dim3.Abelian K ≃ₗ⁅K⁆
      K ⋉[(0 : K →ₗ⁅K⁆ LieDerivation K (LieAlgebra.mkAbelian K (Fin 2 → K))
        (LieAlgebra.mkAbelian K (Fin 2 → K)))]
        LieAlgebra.mkAbelian K (Fin 2 → K) where
  toFun l := ((l 0, (![l 1, l 2] : LieAlgebra.mkAbelian K (Fin 2 → K))) :
    K ⋉[(0 : K →ₗ⁅K⁆ LieDerivation K (LieAlgebra.mkAbelian K (Fin 2 → K))
      (LieAlgebra.mkAbelian K (Fin 2 → K)))] LieAlgebra.mkAbelian K (Fin 2 → K))
  invFun p := (![p.1, p.2 0, p.2 1] : Dim3.Abelian K)
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring
    · funext i; fin_cases i <;>
      · change (0 : K) = 0 - 0 + 0
        ring

/-- **The 3-dimensional abelian Lie algebra `Dim3.Abelian K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim3.Abelian.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim3.Abelian K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim3.Abelian.equivSemidirect K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- Linear endomorphism of `K²` encoding the derivation action in `Dim3.Heisenberg K`. -/
def Dim3.Heisenberg.derivationEndo (K : Type*) [CommRing K] :
    Module.End K (LieAlgebra.mkAbelian K (Fin 2 → K)) where
  toFun y := (![-y 1, 0] : LieAlgebra.mkAbelian K (Fin 2 → K))
  map_add' x y := by
    funext i; fin_cases i
    · change -(x 1 + y 1) = -x 1 + -y 1; ring
    · change (0 : K) = 0 + 0; ring
  map_smul' c y := by
    funext i; fin_cases i
    · change -(c * y 1) = c * -y 1; ring
    · change (0 : K) = c * 0; ring

/-- **Semidirect product decomposition of `Dim3.Heisenberg K` as `K ⋉[φ] K²`**
(`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def Dim3.Heisenberg.equivSemidirect (K : Type*) [CommRing K] :
    Dim3.Heisenberg K ≃ₗ⁅K⁆
      K ⋉[LieDerivation.singletonHom (Abelian.DerivationOfLinearMap K
        (LieAlgebra.mkAbelian K (Fin 2 → K)) (Dim3.Heisenberg.derivationEndo K))]
        LieAlgebra.mkAbelian K (Fin 2 → K) where
  toFun l := (l 2, (![l 0, l 1] : LieAlgebra.mkAbelian K (Fin 2 → K)))
  invFun p := (![p.2 0, p.2 1, p.1] : Dim3.Heisenberg K)
  left_inv l := by ext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 2 * r 2 - r 2 * l 2
      ring
    · funext i; fin_cases i
      · change l 1 * r 2 - l 2 * r 1 = l 2 * (-r 1) - r 2 * (-l 1) + 0
        ring
      · change (0 : K) = l 2 * 0 - r 2 * 0 + 0
        ring

/-- **The 3-dimensional Heisenberg Lie algebra `Dim3.Heisenberg K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim3.Heisenberg.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim3.Heisenberg K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim3.Heisenberg.equivSemidirect K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- Linear endomorphism of `K²` encoding the derivation action in `Dim3.AffinePlusAbelian K`. -/
def Dim3.AffinePlusAbelian.derivationEndo (K : Type*) [CommRing K] :
    Module.End K (LieAlgebra.mkAbelian K (Fin 2 → K)) where
  toFun y := (![0, -y 1] : LieAlgebra.mkAbelian K (Fin 2 → K))
  map_add' x y := by
    funext i; fin_cases i
    · change (0 : K) = 0 + 0; ring
    · change -(x 1 + y 1) = -x 1 + -y 1; ring
  map_smul' c y := by
    funext i; fin_cases i
    · change (0 : K) = c * 0; ring
    · change -(c * y 1) = c * -y 1; ring

/-- **Semidirect product decomposition of `Dim3.AffinePlusAbelian K` as `K ⋉[φ] K²`**
(`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def Dim3.AffinePlusAbelian.equivSemidirect (K : Type*) [CommRing K] :
    Dim3.AffinePlusAbelian K ≃ₗ⁅K⁆
      K ⋉[LieDerivation.singletonHom (Abelian.DerivationOfLinearMap K
        (LieAlgebra.mkAbelian K (Fin 2 → K)) (Dim3.AffinePlusAbelian.derivationEndo K))]
        LieAlgebra.mkAbelian K (Fin 2 → K) where
  toFun l := (l 2, (![l 0, l 1] : LieAlgebra.mkAbelian K (Fin 2 → K)))
  invFun p := (![p.2 0, p.2 1, p.1] : Dim3.AffinePlusAbelian K)
  left_inv l := by ext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 2 * r 2 - r 2 * l 2
      ring
    · funext i; fin_cases i
      · change (0 : K) = l 2 * 0 - r 2 * 0 + 0
        ring
      · change l 1 * r 2 - l 2 * r 1 = l 2 * (-r 1) - r 2 * (-l 1) + 0
        ring

/-- **Direct product decomposition of `Dim3.AffinePlusAbelian K` as `Dim2.Affine K × K`**
(`arXiv:2505.19975v1`, Section 5.3). -/
def Dim3.AffinePlusAbelian.equivProd (K : Type*) [CommRing K] :
    Dim3.AffinePlusAbelian K ≃ₗ⁅K⁆ Dim2.Affine K × K where
  toFun l := ((![-l 2, l 1] : Dim2.Affine K), l 0)
  invFun p := (![p.2, p.1 1, -p.1 0] : Dim3.AffinePlusAbelian K)
  left_inv l := by ext i; fin_cases i <;> simp
  right_inv p := by
    ext i
    · fin_cases i <;> simp
    · rfl
  map_add' x y := by
    ext i
    · fin_cases i
      · change -(x 2 + y 2) = -x 2 + -y 2; ring
      · rfl
    · rfl
  map_smul' c x := by
    ext i
    · fin_cases i
      · change -(c * x 2) = c * -x 2; ring
      · rfl
    · rfl
  map_lie' {l r} := by
    ext i
    · fin_cases i
      · change -(0 : K) = 0
        ring
      · change l 1 * r 2 - l 2 * r 1 = -l 2 * r 1 - -r 2 * l 1
        ring
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring

/-- **The 3-dimensional Lie algebra `Dim3.AffinePlusAbelian K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim3.AffinePlusAbelian.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim3.AffinePlusAbelian K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim3.AffinePlusAbelian.equivSemidirect K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- **The 3-dimensional hyperbolic Lie algebra `Dim3.Hyperbolic K` is isomorphic to
`GeneralHyperbolic K 2 = K ⋉[id] K²`** (`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def Dim3.Hyperbolic.equivGeneralHyperbolic (K : Type*) [CommRing K] :
    Dim3.Hyperbolic K ≃ₗ⁅K⁆ GeneralHyperbolic K 2 where
  toFun l := (l 0, (![l 1, l 2] : LieAlgebra.mkAbelian K (Fin 2 → K)))
  invFun p := (![p.1, p.2 0, p.2 1] : Dim3.Hyperbolic K)
  left_inv l := by ext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring
    · funext i; fin_cases i
      · change l 0 * r 1 - l 1 * r 0 = l 0 * r 1 - r 0 * l 1 + 0
        ring
      · change l 0 * r 2 - l 2 * r 0 = l 0 * r 2 - r 0 * l 2 + 0
        ring

/-- **The 3-dimensional hyperbolic Lie algebra `Dim3.Hyperbolic K` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim3.Hyperbolic.isAlmostAbelian (K : Type*) [Field K] :
    LieAlgebra.IsAlmostAbelian K (Dim3.Hyperbolic K) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim3.Hyperbolic.equivGeneralHyperbolic K).symm
    LieSemidirectProduct.isAlmostAbelian

/-- Linear endomorphism of `K²` encoding the derivation action in `Dim3.Family K α β`. -/
def Dim3.Family.derivationEndo (K : Type*) [CommRing K] (α β : K) :
    Module.End K (LieAlgebra.mkAbelian K (Fin 2 → K)) where
  toFun y := (![y 1 * α, y 1 * β + y 0] : LieAlgebra.mkAbelian K (Fin 2 → K))
  map_add' x y := by
    funext i; fin_cases i
    · change (x 1 + y 1) * α = x 1 * α + y 1 * α; ring
    · change (x 1 + y 1) * β + (x 0 + y 0) = (x 1 * β + x 0) + (y 1 * β + y 0); ring
  map_smul' c y := by
    funext i; fin_cases i
    · change (c * y 1) * α = c * (y 1 * α); ring
    · change (c * y 1) * β + c * y 0 = c * (y 1 * β + y 0); ring

/-- **Semidirect product decomposition of `Dim3.Family K α β` as `K ⋉[φ] K²`**
(`arXiv:2505.19975v1`, Section 5.3--5.4). -/
def Dim3.Family.equivSemidirect (K : Type*) [CommRing K] (α β : K) :
    Dim3.Family K α β ≃ₗ⁅K⁆
      K ⋉[LieDerivation.singletonHom (Abelian.DerivationOfLinearMap K
        (LieAlgebra.mkAbelian K (Fin 2 → K)) (Dim3.Family.derivationEndo K α β))]
        LieAlgebra.mkAbelian K (Fin 2 → K) where
  toFun l := (l 0, (![l 1, l 2] : LieAlgebra.mkAbelian K (Fin 2 → K)))
  invFun p := (![p.1, p.2 0, p.2 1] : Dim3.Family K α β)
  left_inv l := by ext i; fin_cases i <;> rfl
  right_inv p := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    ext
    · rfl
    · funext i; fin_cases i <;> rfl
  map_lie' {l r} := by
    ext
    · change (0 : K) = l 0 * r 0 - r 0 * l 0
      ring
    · funext i; fin_cases i
      · change (l 0 * r 2 - l 2 * r 0) * α = l 0 * (r 2 * α) - r 0 * (l 2 * α) + 0
        ring
      · change (l 0 * r 2 - l 2 * r 0) * β + l 0 * r 1 - l 1 * r 0 =
          l 0 * (r 2 * β + r 1) - r 0 * (l 2 * β + l 1) + 0
        ring

/-- **Every member of the two-parameter family `Dim3.Family K α β` is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4). -/
theorem Dim3.Family.isAlmostAbelian (K : Type*) [Field K] (α β : K) :
    LieAlgebra.IsAlmostAbelian K (Dim3.Family K α β) :=
  LieAlgebra.IsAlmostAbelian.of_lieEquiv (Dim3.Family.equivSemidirect K α β).symm
    LieSemidirectProduct.isAlmostAbelian

/-- **Every finite-dimensional solvable Lie algebra of positive dimension `n` over a field `K`
is a semidirect product of `K` and a solvable ideal of dimension `n - 1`**
(`arXiv:2505.19975v1`, Section 7). -/
theorem LieAlgebra.solvable_semidirectProduct_of_finrank_pos {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (hpos : 0 < Module.finrank K L) (hs : _root_.LieAlgebra.IsSolvable L) :
    ∃ (I : LieIdeal K L), _root_.LieAlgebra.IsSolvable I ∧
      Module.finrank K L = Module.finrank K I + 1 ∧
      ∃ φ : K →ₗ⁅K⁆ LieDerivation K I I, Nonempty (L ≃ₗ⁅K⁆ K ⋉[φ] I) := by
  have _ : Module.Finite K L := Module.finite_of_finrank_pos hpos
  have hcomm_ne_top : (LieAlgebra.commutator K L).toSubmodule ≠ ⊤ := by
    intro htop
    have hcomm_top : LieAlgebra.commutator K L = ⊤ := by
      rwa [← LieSubmodule.toSubmodule_inj]
    have hall : ∀ k : ℕ, _root_.LieAlgebra.derivedSeries K L k = ⊤ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [_root_.LieAlgebra.derivedSeries_def] at ih ⊢
        rw [_root_.LieAlgebra.derivedSeriesOfIdeal_succ, ih]
        exact hcomm_top
    obtain ⟨k, hk⟩ := (_root_.LieAlgebra.isSolvable_iff K L).mp hs
    have hbot : (⊤ : Submodule K L) = ⊥ :=
      congr_arg LieSubmodule.toSubmodule ((hall k).symm.trans hk)
    have h0 : Module.finrank K L = 0 := by
      rw [← finrank_top K L, hbot, finrank_bot]
    omega
  set Q := L ⧸ (LieAlgebra.commutator K L).toSubmodule
  have hQ_pos : 0 < Module.finrank K Q := by
    have hadd := Submodule.finrank_quotient_add_finrank (LieAlgebra.commutator K L).toSubmodule
    have hlt : Module.finrank K (LieAlgebra.commutator K L).toSubmodule < Module.finrank K L :=
      Submodule.finrank_lt hcomm_ne_top
    change 0 < Module.finrank K (L ⧸ (LieAlgebra.commutator K L).toSubmodule)
    omega
  let B_Q := Module.finBasis K Q
  let i₀ : Fin (Module.finrank K Q) := ⟨0, hQ_pos⟩
  let g : L →ₗ[K] K := (B_Q.coord i₀).comp (LieAlgebra.commutator K L).toSubmodule.mkQ
  have hg_surj : Function.Surjective g := by
    intro c
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LieAlgebra.commutator K L).toSubmodule (B_Q i₀)
    refine ⟨c • x, ?_⟩
    change B_Q.coord i₀ ((LieAlgebra.commutator K L).toSubmodule.mkQ (c • x)) = c
    rw [map_smul, hx, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  let I : LieIdeal K L :=
    { toSubmodule := LinearMap.ker g
      lie_mem := fun {x y} _ ↦ by
        change B_Q.coord i₀ ((LieAlgebra.commutator K L).toSubmodule.mkQ ⁅x, y⁆) = 0
        have hmem : ⁅x, y⁆ ∈ (LieAlgebra.commutator K L).toSubmodule :=
          LieAlgebra.lie_mem_commutator x y
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero] }
  have hdim : Module.finrank K L = Module.finrank K I + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, Module.finrank_self] at hrn
    change Module.finrank K L = Module.finrank K (LinearMap.ker g) + 1
    omega
  have hI_sol : _root_.LieAlgebra.IsSolvable I :=
    ((_root_.LieAlgebra.isSolvable_iff_ideal_quotient I).mp hs).1
  obtain ⟨φ, heq⟩ := LieAlgebra.semidirectProduct_of_codim_one_ideal I hdim
  exact ⟨I, hI_sol, hdim, φ, heq⟩

end AlmostAbelian

end Papers.arxiv_2505_19975
