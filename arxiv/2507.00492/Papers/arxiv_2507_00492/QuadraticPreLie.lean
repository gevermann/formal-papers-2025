module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2507_00492.AlgebraAffinization
public import Papers.arxiv_2507_00492.CompletedCoalgebra
public import Papers.arxiv_2507_00492.PreNovikovBialgebra
import Mathlib.Tactic.Ring

/-!
# Symplectic & Para-Kähler Lie Algebras, Quadratic Pre-Lie Algebras, and Induced Tensor Forms

Symplectic and para-Kähler Lie algebras, compatible quadratic pre-Lie products, para-Kähler
double characterization, and tensor quadratic pre-Lie characterization
from `arXiv:2507.00492v1`, proved under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing RightNovikovDialgebraRing
open Module (Dual)
open scoped TensorProduct

/-! ### 1. Symplectic & Para-Kähler Lie Algebras, Chu Product, and Quadratic Pre-Lie Algebras -/

section SymplecticAndParaKahlerDefs
variable {R G G₁ G₂ L : Type*} [CommRing R]

section BundledLie
variable [LieRing G] [LieAlgebra R G]

/-- Para-Kähler Lie `R`-algebra: symplectic `(G, ω)` decomposed into isotropic Lie subalgebras. -/
def IsParaKahlerLieAlgebra (G₁ G₂ : LieSubalgebra R G) (ω : LinearMap.BilinForm R G) : Prop :=
  LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R G) ω ∧
    IsCompl G₁.toSubmodule G₂.toSubmodule ∧
    (∀ x ∈ G₁, ∀ y ∈ G₁, ω x y = 0) ∧ (∀ x ∈ G₂, ∀ y ∈ G₂, ω x y = 0)
@[simp, grind =] theorem isParaKahlerLieAlgebra_iff
    (G₁ G₂ : LieSubalgebra R G) (ω : LinearMap.BilinForm R G) :
    IsParaKahlerLieAlgebra G₁ G₂ ω ↔
      LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R G) ω ∧
      IsCompl G₁.toSubmodule G₂.toSubmodule ∧
      (∀ x ∈ G₁, ∀ y ∈ G₁, ω x y = 0) ∧ (∀ x ∈ G₂, ∀ y ∈ G₂, ω x y = 0) := Iff.rfl
alias isParaKahlerLieAlgebra_def := isParaKahlerLieAlgebra_iff
/-- Symmetry of `IsParaKahlerLieAlgebra` under swapping `G₁` and `G₂`. -/
theorem IsParaKahlerLieAlgebra.symm {G₁ G₂ : LieSubalgebra R G} {ω : LinearMap.BilinForm R G}
    (h : IsParaKahlerLieAlgebra G₁ G₂ ω) : IsParaKahlerLieAlgebra G₂ G₁ ω :=
  ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩
end BundledLie

section UnbundledProd
variable [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
/-- Unbundled para-Kähler Lie bracket on `G₁ × G₂` with isotropic subalgebras `G₁ × 0`, `0 × G₂`. -/
def IsParaKahlerLieBracket (brk : (G₁ × G₂) →ₗ[R] (G₁ × G₂) →ₗ[R] (G₁ × G₂))
    (ω : LinearMap.BilinForm R (G₁ × G₂)) : Prop :=
  LinearMap.IsSymplecticLieAlgebra brk ω ∧
    (∀ x₁ y₁ : G₁, (brk (x₁, 0) (y₁, 0)).2 = 0) ∧ (∀ x₂ y₂ : G₂, (brk (0, x₂) (0, y₂)).1 = 0) ∧
    (∀ x₁ y₁ : G₁, ω (x₁, 0) (y₁, 0) = 0) ∧ (∀ x₂ y₂ : G₂, ω (0, x₂) (0, y₂) = 0)
@[simp, grind =] theorem isParaKahlerLieBracket_iff
    (brk : (G₁ × G₂) →ₗ[R] (G₁ × G₂) →ₗ[R] (G₁ × G₂)) (ω : LinearMap.BilinForm R (G₁ × G₂)) :
    IsParaKahlerLieBracket brk ω ↔ LinearMap.IsSymplecticLieAlgebra brk ω ∧
      (∀ x₁ y₁ : G₁, (brk (x₁, 0) (y₁, 0)).2 = 0) ∧ (∀ x₂ y₂ : G₂, (brk (0, x₂) (0, y₂)).1 = 0) ∧
      (∀ x₁ y₁ : G₁, ω (x₁, 0) (y₁, 0) = 0) ∧ (∀ x₂ y₂ : G₂, ω (0, x₂) (0, y₂) = 0) := Iff.rfl
alias isParaKahlerLieBracket_def := isParaKahlerLieBracket_iff

/-- Canonical `IsParaKahlerLieAlgebra` structure on `LinearMap.BilinLie brk` from `G₁ × G₂`. -/
theorem IsParaKahlerLieBracket.isParaKahlerLieAlgebra
    {brk : (G₁ × G₂) →ₗ[R] (G₁ × G₂) →ₗ[R] (G₁ × G₂)} {ω : LinearMap.BilinForm R (G₁ × G₂)}
    (h : IsParaKahlerLieBracket brk ω) :
    let hLie := (LinearMap.isLieBracket_iff.mp h.1.1)
    let _ : LieRing (LinearMap.BilinLie brk) := LinearMap.BilinLie.lieRing hLie.1 hLie.2
    let _ : LieAlgebra R (LinearMap.BilinLie brk) :=
      LinearMap.BilinLie.lieAlgebra hLie.1 hLie.2
    let e := LinearMap.toBilinLie brk
    let S₁ : LieSubalgebra R (LinearMap.BilinLie brk) :=
      { LinearMap.range (e.toLinearMap ∘ₗ LinearMap.inl R G₁ G₂) with
        lie_mem' := by rintro _ _ ⟨x₁, rfl⟩ ⟨y₁, rfl⟩; exact ⟨(brk (x₁, 0) (y₁, 0)).1,
          LinearMap.BilinLie.ext (Prod.ext rfl (h.2.1 x₁ y₁).symm)⟩ }
    let S₂ : LieSubalgebra R (LinearMap.BilinLie brk) :=
      { LinearMap.range (e.toLinearMap ∘ₗ LinearMap.inr R G₁ G₂) with
        lie_mem' := by rintro _ _ ⟨x₂, rfl⟩ ⟨y₂, rfl⟩; exact ⟨(brk (0, x₂) (0, y₂)).2,
          LinearMap.BilinLie.ext (Prod.ext (h.2.2.1 x₂ y₂).symm rfl)⟩ }
    IsParaKahlerLieAlgebra S₁ S₂ (LinearMap.BilinForm.congr e ω) := by
  have hLie := LinearMap.isLieBracket_iff.mp h.1.1
  let _ : LieRing (LinearMap.BilinLie brk) := LinearMap.BilinLie.lieRing hLie.1 hLie.2
  let _ : LieAlgebra R (LinearMap.BilinLie brk) := LinearMap.BilinLie.lieAlgebra hLie.1 hLie.2
  let e := LinearMap.toBilinLie brk
  have halt : (LinearMap.BilinForm.congr e ω).IsAlt := fun u ↦ h.1.2.1 u.val
  have hnd : (LinearMap.BilinForm.congr e ω).Nondegenerate := h.1.2.2.1.congr e
  have hcoc : (LinearMap.BilinForm.congr e ω).IsLieTwoCocycle := by
    rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
    exact fun u v w ↦ (LinearMap.isSymplecticCocycle_iff.mp h.1.2.2.2) u.val v.val w.val
  refine ⟨(LinearMap.isSymplecticLieAlgebra_lieBracket_iff _).mpr ⟨halt, hnd, hcoc⟩,
    ⟨disjoint_iff.mpr (Submodule.ext fun u ↦ ⟨fun ⟨⟨x₁, hux⟩, ⟨y₂, huy⟩⟩ ↦ ?_,
      fun hu ↦ by rw [Submodule.mem_bot] at hu; subst hu
                  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩),
      codisjoint_iff.mpr (Submodule.ext fun u ↦ ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩)⟩,
    by rintro _ ⟨x₁, rfl⟩ _ ⟨y₁, rfl⟩; exact h.2.2.2.1 x₁ y₁,
    by rintro _ ⟨x₂, rfl⟩ _ ⟨y₂, rfl⟩; exact h.2.2.2.2 x₂ y₂⟩
  · have hx1 : x₁ = 0 := congrArg Prod.fst (congrArg LinearMap.BilinLie.val (hux.trans huy.symm))
    rw [← hux, hx1]; exact Submodule.zero_mem _
  · exact Submodule.mem_sup.mpr ⟨⟨(u.val.1, 0)⟩, ⟨u.val.1, rfl⟩, ⟨(0, u.val.2)⟩, ⟨u.val.2, rfl⟩,
      LinearMap.BilinLie.ext (Prod.ext (add_zero _) (zero_add _))⟩
end UnbundledProd

/-- Unbundled quadratic pre-Lie invariance condition. -/
def IsQuadraticPreLieMul [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (ω : LinearMap.BilinForm R L) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧ ∀ x y z : L, ω (mul x y) z = -ω y (mul x z - mul z x)
@[simp, grind =] theorem isQuadraticPreLieMul_iff [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (ω : LinearMap.BilinForm R L) : IsQuadraticPreLieMul mul ω ↔
      IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
        ∀ x y z : L, ω (mul x y) z = -ω y (mul x z - mul z x) := Iff.rfl
alias isQuadraticPreLieMul_def := isQuadraticPreLieMul_iff

/-- Every left-symmetric quadratic pre-Lie multiplication makes its commutator bracket a
symplectic Lie algebra (`LinearMap.IsSymplecticLieAlgebra`) when `ω` is alternating. -/
theorem IsQuadraticPreLieMul.isSymplecticLieAlgebra [AddCommGroup L] [Module R L]
    {mul : L →ₗ[R] L →ₗ[R] L} {ω : LinearMap.BilinForm R L}
    (hLSA : LinearMap.IsLeftSymmetric mul) (halt : ω.IsAlt)
    (h : IsQuadraticPreLieMul mul ω) :
    LinearMap.IsSymplecticLieAlgebra (LinearMap.commBracket mul) ω := by
  refine ⟨hLSA.isLieAdmissible.isLieBracket_commBracket, halt, h.2.1, ?_⟩
  rw [LinearMap.isSymplecticCocycle_iff]; intro x y z
  simp only [LinearMap.commBracket_apply, LinearMap.BilinForm.sub_left]
  rw [h.2.2 x y z, h.2.2 y x z, h.1 y (mul x z - mul z x), h.1 x (mul y z - mul z y)]
  simp only [LinearMap.BilinForm.sub_left]; ring

section BundledPreLie
variable [LeftPreLieRing L] [LeftPreLieAlgebra R L]

/-- Quadratic pre-Lie `R`-algebra: `ω (x * y) z = -ω y (x * z - z * x)`. -/
def IsQuadraticPreLie (ω : LinearMap.BilinForm R L) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧ ∀ x y z : L, ω (x * y) z = -ω y (x * z - z * x)
@[simp, grind =] theorem isQuadraticPreLie_iff (ω : LinearMap.BilinForm R L) :
    IsQuadraticPreLie ω ↔ IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
      ∀ x y z : L, ω (x * y) z = -ω y (x * z - z * x) := Iff.rfl
alias isQuadraticPreLie_def := isQuadraticPreLie_iff

/-- Equivalence between `IsQuadraticPreLie ω` and `IsQuadraticPreLieMul (LinearMap.mul R L) ω`. -/
theorem isQuadraticPreLie_iff_mul (ω : LinearMap.BilinForm R L) :
    IsQuadraticPreLie ω ↔ IsQuadraticPreLieMul (LinearMap.mul R L) ω := Iff.rfl

/-- The sub-adjacent Lie algebra of any quadratic pre-Lie `R`-algebra with alternating `ω` is
symplectic (`LinearMap.IsSymplecticLieAlgebra`). -/
theorem IsQuadraticPreLie.isSymplecticLieAlgebra {ω : LinearMap.BilinForm R L}
    (halt : ω.IsAlt) (h : IsQuadraticPreLie ω) :
    LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω := by
  rw [← LieAdmissibleAlgebra.commBracket_mul_eq_lieBracket]
  exact IsQuadraticPreLieMul.isSymplecticLieAlgebra LeftPreLieAlgebra.isLeftSymmetric_mul halt h
end BundledPreLie
end SymplecticAndParaKahlerDefs

noncomputable section SymplecticPreLieConstruction
variable {k G : Type*} [Field k]

section OfBracket
variable [AddCommGroup G] [Module k G] [FiniteDimensional k G]

/-- Pre-Lie product induced on finite-dimensional `G` via `LinearMap.chuProduct`. -/
abbrev symplecticPreLieMulOfBracket (brk : G →ₗ[k] G →ₗ[k] G) (ω : LinearMap.BilinForm k G)
    (hnd : ω.Nondegenerate) : G →ₗ[k] G →ₗ[k] G :=
  LinearMap.chuProduct brk ω (ω.toDual hnd)

/-- `symplecticPreLieMulOfBracket` satisfies `LinearMap.IsChuProduct brk ω`. -/
theorem isChuProduct_symplecticPreLieMulOfBracket (brk : G →ₗ[k] G →ₗ[k] G)
    (ω : LinearMap.BilinForm k G) (hnd : ω.Nondegenerate) :
    LinearMap.IsChuProduct brk ω (symplecticPreLieMulOfBracket brk ω hnd) :=
  LinearMap.isChuProduct_chuProduct brk ω (ω.toDual hnd) (fun _ _ ↦ rfl)

/-- Compatibility `x ∘ y - y ∘ x = brk x y` of `symplecticPreLieMulOfBracket`. -/
theorem symplecticPreLieMulOfBracket_sub_comm {brk : G →ₗ[k] G →ₗ[k] G}
    {ω : LinearMap.BilinForm k G} (hω : LinearMap.IsSymplecticLieAlgebra brk ω) (x y : G) :
    symplecticPreLieMulOfBracket brk ω hω.2.2.1 x y -
      symplecticPreLieMulOfBracket brk ω hω.2.2.1 y x = brk x y := by
  have h := (isChuProduct_symplecticPreLieMulOfBracket brk ω hω.2.2.1).commBracket_eq
    hω.1.1 hω.2.1 hω.2.2.1.1 hω.2.2.2
  simpa only [LinearMap.commBracket_apply] using DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- Left-symmetry of `symplecticPreLieMulOfBracket`. -/
theorem isLeftSymmetric_symplecticPreLieMulOfBracket {brk : G →ₗ[k] G →ₗ[k] G}
    {ω : LinearMap.BilinForm k G} (hω : LinearMap.IsSymplecticLieAlgebra brk ω) :
    LinearMap.IsLeftSymmetric (symplecticPreLieMulOfBracket brk ω hω.2.2.1) :=
  (isChuProduct_symplecticPreLieMulOfBracket brk ω hω.2.2.1).isLeftSymmetric
    hω.1 hω.2.1 hω.2.2.1.1 hω.2.2.2

/-- `symplecticPreLieMulOfBracket` satisfies `IsQuadraticPreLieMul`. -/
theorem isQuadraticPreLieMul_symplecticPreLieMulOfBracket {brk : G →ₗ[k] G →ₗ[k] G}
    {ω : LinearMap.BilinForm k G} (hω : LinearMap.IsSymplecticLieAlgebra brk ω) :
    IsQuadraticPreLieMul (symplecticPreLieMulOfBracket brk ω hω.2.2.1) ω :=
  ⟨isSkewSymmBilin_of_isAlt hω.2.1, hω.2.2.1, fun x y z ↦ by
    rw [(isChuProduct_symplecticPreLieMulOfBracket brk ω hω.2.2.1) x y z,
      symplecticPreLieMulOfBracket_sub_comm hω x z]⟩
end OfBracket

section OfLieAlgebra
variable [LieRing G] [LieAlgebra k G] [FiniteDimensional k G]

/-- Compatible pre-Lie product `x ∘ y` on finite-dimensional `(G, ω)`. -/
abbrev symplecticPreLieMul (ω : LinearMap.BilinForm k G) (hnd : ω.Nondegenerate) :
    G →ₗ[k] G →ₗ[k] G :=
  symplecticPreLieMulOfBracket (LieAlgebra.lieBracket k G) ω hnd

/-- Compatibility `x ∘ y - y ∘ x = ⁅x, y⁆`. -/
theorem symplecticPreLieMul_sub_comm {ω : LinearMap.BilinForm k G}
    (hω : LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket k G) ω) (x y : G) :
    symplecticPreLieMul ω hω.2.2.1 x y - symplecticPreLieMul ω hω.2.2.1 y x = ⁅x, y⁆ :=
  symplecticPreLieMulOfBracket_sub_comm hω x y

/-- `symplecticPreLieMul` is left-symmetric. -/
theorem isLeftSymmetric_symplecticPreLieMul {ω : LinearMap.BilinForm k G}
    (hω : LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket k G) ω) :
    LinearMap.IsLeftSymmetric (symplecticPreLieMul ω hω.2.2.1) :=
  isLeftSymmetric_symplecticPreLieMulOfBracket hω

/-- `symplecticPreLieMul` satisfies `IsQuadraticPreLieMul`. -/
theorem isQuadraticPreLieMul_symplecticPreLieMul {ω : LinearMap.BilinForm k G}
    (hω : LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket k G) ω) :
    IsQuadraticPreLieMul (symplecticPreLieMul ω hω.2.2.1) ω :=
  isQuadraticPreLieMul_symplecticPreLieMulOfBracket hω

/-- Compatible quadratic pre-Lie product on para-Kähler `(G, ω)`. -/
theorem isQuadraticPreLieMul_of_paraKahlerLieAlgebra {G₁ G₂ : LieSubalgebra k G}
    {ω : LinearMap.BilinForm k G} (hPK : IsParaKahlerLieAlgebra G₁ G₂ ω) :
    IsQuadraticPreLieMul (symplecticPreLieMul ω hPK.1.2.2.1) ω :=
  isQuadraticPreLieMul_symplecticPreLieMul hPK.1

/-- The left isotropic Lie subalgebra `G₁` is closed under `symplecticPreLieMul`. -/
theorem symplecticPreLieMul_mem_left {G₁ G₂ : LieSubalgebra k G} {ω : LinearMap.BilinForm k G}
    (hPK : IsParaKahlerLieAlgebra G₁ G₂ ω) {x y : G} (hx : x ∈ G₁) (hy : y ∈ G₁) :
    symplecticPreLieMul ω hPK.1.2.2.1 x y ∈ G₁ := by
  let hnd := hPK.1.2.2.1; let u := symplecticPreLieMul ω hnd x y; change u ∈ G₁
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ :=
    Submodule.mem_sup.mp (hPK.2.1.sup_eq_top.symm ▸ Submodule.mem_top : u ∈ G₁.toSubmodule ⊔ _)
  suffices hu₂0 : u₂ = 0 by rw [← hu, hu₂0, add_zero]; exact hu₁
  refine hnd.1 u₂ fun z ↦ ?_
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ :=
    Submodule.mem_sup.mp (hPK.2.1.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ G₁.toSubmodule ⊔ _)
  rw [map_add, hPK.2.2.2 u₂ hu₂ z₂ hz₂, add_zero, show u₂ = u - u₁ from eq_sub_of_add_eq' hu,
    LinearMap.BilinForm.sub_left, hPK.2.2.1 u₁ hu₁ z₁ hz₁, sub_zero]
  rw [isChuProduct_symplecticPreLieMulOfBracket _ ω hnd x y z₁, LieAlgebra.lieBracket_apply,
    hPK.2.2.1 y hy ⁅x, z₁⁆ (G₁.lie_mem hx hz₁), neg_zero]

/-- The right isotropic Lie subalgebra `G₂` is closed under `symplecticPreLieMul`. -/
theorem symplecticPreLieMul_mem_right {G₁ G₂ : LieSubalgebra k G} {ω : LinearMap.BilinForm k G}
    (hPK : IsParaKahlerLieAlgebra G₁ G₂ ω) {x y : G} (hx : x ∈ G₂) (hy : y ∈ G₂) :
    symplecticPreLieMul ω hPK.1.2.2.1 x y ∈ G₂ :=
  symplecticPreLieMul_mem_left hPK.symm hx hy
end OfLieAlgebra
end SymplecticPreLieConstruction

/-! ### 2. Pre-Lie Bialgebras and Para-Kähler Lie Algebras -/

section ParaKahlerDoubleExplicit
variable {R A : Type*} [CommRing R]

/-- Agreement between `coalgDualMul` and `dualMulOfComul` for any `γ : A →ₗ[R] A ⊗[R] A`. -/
theorem coalgDualMul_eq_dualMulOfComul [AddCommGroup A] [Module R A] (γ : A →ₗ[R] A ⊗[R] A) :
    coalgDualMul γ = dualMulOfComul γ := by
  ext f g a; exact DFunLike.congr_fun
    (TensorProduct.ext' fun _ _ ↦ rfl : dualDistrib R A A (f ⊗ₜ[R] g) = dualPairForm f g) (γ a)
/-- Over any free `R`-module `A`, `IsPreLieCoalgebra δ ↔ IsLeftSymmetric (coalgDualMul δ)`. -/
theorem isPreLieCoalgebra_iff_isLeftSymmetric_coalgDualMul [AddCommGroup A] [Module R A]
    [Module.Free R A] (δ : A →ₗ[R] A ⊗[R] A) :
    IsPreLieCoalgebra δ ↔ LinearMap.IsLeftSymmetric (coalgDualMul δ) :=
  coalgDualMul_eq_dualMulOfComul δ ▸ isPreLieCoalgebra_iff_isLeftSymmetric_dual_of_free δ

section PreLieOps
variable [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Explicit coadjoint double bracket on `A × Dual R A` (`\label{t41}`, `[Bai1, Prop. 4.2]`). -/
def paraKahlerDoubleBracket (δ : A →ₗ[R] A ⊗[R] A) :
    (A × Dual R A) →ₗ[R] (A × Dual R A) →ₗ[R] (A × Dual R A) :=
  LinearMap.mk₂ R (fun u v ↦ ((u.1 * v.1 - v.1 * u.1) + contrLeft (δ u.1) v.2 -
      contrLeft (δ v.1) u.2, coalgDualMul δ u.2 v.2 - coalgDualMul δ v.2 u.2 +
      u.2 ∘ₗ LinearMap.mulLeft R v.1 - v.2 ∘ₗ LinearMap.mulLeft R u.1))
    (fun _ _ _ ↦ Prod.ext (by simp [add_mul, mul_add]; abel) (by ext; simp [add_mul]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add, smul_mul_assoc, mul_smul_comm])
      (by ext; simp [smul_eq_mul, smul_mul_assoc]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp [add_mul, mul_add]; abel) (by ext; simp [add_mul]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add, smul_mul_assoc, mul_smul_comm])
      (by ext; simp [smul_eq_mul, smul_mul_assoc]; ring))
@[simp, grind =] theorem paraKahlerDoubleBracket_fst (δ : A →ₗ[R] A ⊗[R] A) (u v : A × Dual R A) :
    (paraKahlerDoubleBracket δ u v).1 =
      (u.1 * v.1 - v.1 * u.1) + contrLeft (δ u.1) v.2 - contrLeft (δ v.1) u.2 := rfl
@[simp, grind =] theorem paraKahlerDoubleBracket_snd_apply (δ : A →ₗ[R] A ⊗[R] A)
    (u v : A × Dual R A) (c : A) : (paraKahlerDoubleBracket δ u v).2 c =
      coalgDualMul δ u.2 v.2 c - coalgDualMul δ v.2 u.2 c + u.2 (v.1 * c) - v.2 (u.1 * c) := rfl
theorem paraKahlerDoubleBracket_inl_inl (δ : A →ₗ[R] A ⊗[R] A) (a b : A) :
    paraKahlerDoubleBracket δ (a, 0) (b, 0) = (a * b - b * a, 0) := by ext <;> simp
theorem paraKahlerDoubleBracket_inr_inr (δ : A →ₗ[R] A ⊗[R] A) (f g : Dual R A) :
    paraKahlerDoubleBracket δ (0, f) (0, g) = (0, coalgDualMul δ f g - coalgDualMul δ g f) := by
  ext <;> simp
theorem paraKahlerDoubleBracket_inl_inr (δ : A →ₗ[R] A ⊗[R] A) (a : A) (g : Dual R A) :
    paraKahlerDoubleBracket δ (a, 0) (0, g) = (contrLeft (δ a) g, -(g ∘ₗ LinearMap.mulLeft R a)) :=
  by ext <;> simp
theorem paraKahlerDoubleBracket_inr_inl (δ : A →ₗ[R] A ⊗[R] A) (f : Dual R A) (b : A) :
    paraKahlerDoubleBracket δ (0, f) (b, 0) = (-contrLeft (δ b) f, f ∘ₗ LinearMap.mulLeft R b) := by
  ext <;> simp
private theorem pk_il (δ : A →ₗ[R] A ⊗[R] A) (a : A) (v : A × Dual R A) :
    paraKahlerDoubleBracket δ (a, 0) v =
      (a * v.1 - v.1 * a + contrLeft (δ a) v.2, -(v.2 ∘ₗ LinearMap.mulLeft R a)) := by ext <;> simp
private theorem pk_rl (δ : A →ₗ[R] A ⊗[R] A) (f : Dual R A) (v : A × Dual R A) :
    paraKahlerDoubleBracket δ (0, f) v = (-contrLeft (δ v.1) f,
      coalgDualMul δ f v.2 - coalgDualMul δ v.2 f + f ∘ₗ LinearMap.mulLeft R v.1) := by
  ext <;> simp
/-- `paraKahlerDoubleBracket δ` is alternating (`[u, u] = 0`) over any commutative ring `R`. -/
@[simp, grind =] theorem paraKahlerDoubleBracket_self (δ : A →ₗ[R] A ⊗[R] A) (u : A × Dual R A) :
    paraKahlerDoubleBracket δ u u = 0 := Prod.ext (by simp) (by ext; simp)
theorem paraKahlerDoubleBracket_skew (δ : A →ₗ[R] A ⊗[R] A) (u v : A × Dual R A) :
    paraKahlerDoubleBracket δ v u = -paraKahlerDoubleBracket δ u v :=
  LinearMap.bracket_skew_of_self (paraKahlerDoubleBracket_self δ) u v
/-- `canonicalDualSympForm R A` is unconditionally a 2-cocycle for `paraKahlerDoubleBracket δ`. -/
theorem canonicalDualSympForm_cocycle_paraKahlerDoubleBracket (δ : A →ₗ[R] A ⊗[R] A) :
    LinearMap.IsSymplecticCocycle (paraKahlerDoubleBracket δ) (canonicalDualSympForm R A) := by
  rw [LinearMap.isSymplecticCocycle_iff]
  rintro ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩; simp; ring
end PreLieOps
end ParaKahlerDoubleExplicit

noncomputable section ParaKahlerDoubleEquivalence
variable {k A : Type*} [Field k] [LeftPreLieRing A] [LeftPreLieAlgebra k A]

section PrivateFieldHelpers
private theorem vec_eq_of_forall_dual' (K : Type*) {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {x y : V} (h : ∀ f : Dual K V, f x = f y) : x = y :=
  sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff K (x - y)).mp fun f ↦ by
    rw [map_sub, h f, sub_self]
@[simp] private theorem ap_mul_cl (f h : Dual k A) (a : A) (t : A ⊗[k] A) :
    h (a * contrLeft t f) = dualDistrib k A A (f ⊗ₜ[k] (h ∘ₗ LinearMap.mulLeft k a)) t :=
  apply_contrLeft t f (h ∘ₗ LinearMap.mulLeft k a)
@[simp] private theorem ap_cl_mul (f h : Dual k A) (a : A) (t : A ⊗[k] A) :
    h (contrLeft t f * a) = dualDistrib k A A (f ⊗ₜ[k] (h ∘ₗ LinearMap.mulRight k a)) t :=
  apply_contrLeft t f (h ∘ₗ LinearMap.mulRight k a)
private theorem dd_cl_pk (f h g : Dual k A) (δ : A →ₗ[k] A ⊗[k] A) (t : A ⊗[k] A) :
    dualDistrib k A A (f ⊗ₜ[k] h) (δ (contrLeft t g)) =
      dualDistrib k A A (g ⊗ₜ[k] coalgDualMul δ f h) t :=
  apply_contrLeft t g (coalgDualMul δ f h)

private def jacT {M : Type*} [AddCommGroup M] [Module k M] (B : M →ₗ[k] M →ₗ[k] M) (u v w : M) :
    M := B u (B v w) + B v (B w u) + B w (B u v)

private theorem isLieBracket_prod_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂] (B : (M₁ × M₂) →ₗ[k] (M₁ × M₂) →ₗ[k] (M₁ × M₂))
    (hself : ∀ u, B u u = 0) :
    LinearMap.IsLieBracket B ↔ (∀ a b c : M₁, jacT B (a, 0) (b, 0) (c, 0) = 0) ∧
      (∀ f g h : M₂, jacT B (0, f) (0, g) (0, h) = 0) ∧
      (∀ (a b : M₁) (f : M₂), jacT B (a, 0) (b, 0) (0, f) = 0) ∧
      (∀ (a : M₁) (f g : M₂), jacT B (a, 0) (0, f) (0, g) = 0) := by
  have hskew : ∀ u v, B v u = -B u v := LinearMap.bracket_skew_of_self hself
  have hcyc : ∀ u v w, jacT B v w u = jacT B u v w := fun _ _ _ ↦ by dsimp [jacT]; abel
  have hswap : ∀ u v w, jacT B v u w = -jacT B u v w := fun u v w ↦ by
    simp only [jacT, hskew v u, hskew u w, hskew w v, map_neg]; abel
  rw [LinearMap.isLieBracket_iff]
  refine ⟨fun ⟨_, hj⟩ ↦ ⟨fun _ _ _ ↦ hj _ _ _, fun _ _ _ ↦ hj _ _ _, fun _ _ _ ↦ hj _ _ _,
      fun _ _ _ ↦ hj _ _ _⟩, fun ⟨h111, h222, h112, h122⟩ ↦ ⟨hself, fun u v w ↦ ?_⟩⟩
  change jacT B u v w = 0
  have d (p : M₁ × M₂) : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  have h121 (a f b) := (hcyc (b, 0) (a, 0) (0, f)).trans (h112 b a f)
  have h211 (f a b) := (hcyc (0, f) (a, 0) (b, 0)).symm.trans (h112 a b f)
  have h212 (f a g) : jacT B (0, f) (a, 0) (0, g) = 0 := by
    rw [hswap (a, 0) (0, f) (0, g), h122 a f g, neg_zero]
  have h221 (f g a) :=
    (hcyc (0, f) (0, g) (a, 0)).symm.trans ((hcyc (0, g) (a, 0) (0, f)).symm.trans (h122 a f g))
  have ha1 (u₁ u₂ x y) : jacT B (u₁ + u₂) x y = jacT B u₁ x y + jacT B u₂ x y := by
    simp only [jacT, map_add, LinearMap.add_apply]; abel
  have ha2 (x v₁ v₂ y) : jacT B x (v₁ + v₂) y = jacT B x v₁ y + jacT B x v₂ y := by
    simp only [jacT, map_add, LinearMap.add_apply]; abel
  have ha3 (x y w₁ w₂) : jacT B x y (w₁ + w₂) = jacT B x y w₁ + jacT B x y w₂ := by
    simp only [jacT, map_add, LinearMap.add_apply]; abel
  rw [d u, d v, d w, ha1, ha2, ha2, ha3, ha3, ha3, ha3, h111, h112, h121, h122, h211, h212, h221,
    h222]; abel
end PrivateFieldHelpers

section FiniteDimDouble
variable [FiniteDimensional k A]

private theorem tensor_eq_zero_iff_dd (t : A ⊗[k] A) :
    t = 0 ↔ ∀ f g : Dual k A, dualDistrib k A A (f ⊗ₜ[k] g) t = 0 := by
  refine ⟨fun h _ _ ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff k]; intro φ
  obtain ⟨u, rfl⟩ := (dualDistribEquiv k A A).surjective φ
  change (dualDistribEquiv k A A).toLinearMap u t = 0; rw [toLinearMap_dualDistribEquiv]
  induction u using TensorProduct.inductionOn with
  | tmul f g => exact h f g
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]

private theorem prod_zero_snd_iff' (p : A → A → Dual k A → A × Dual k A) (rhs : A → A → A ⊗[k] A)
    (h2 : ∀ a b f c, (p a b f).2 c = 0)
    (h1 : ∀ a b f g, g (p a b f).1 = -dualDistrib k A A (f ⊗ₜ[k] g) (rhs a b)) :
    (∀ a b f, p a b f = 0) ↔ ∀ a b, rhs a b = 0 :=
  ⟨fun H a b ↦ (tensor_eq_zero_iff_dd _).mpr fun f g ↦ neg_eq_zero.mp <| by
      rw [← h1 a b f g, congrArg (fun q ↦ g q.1) (H a b f), Prod.fst_zero, map_zero],
    fun H a b f ↦ Prod.ext (vec_eq_of_forall_dual' k fun g ↦ by
        rw [Prod.fst_zero, map_zero, h1 a b f g, H a b, map_zero, neg_zero])
      (LinearMap.ext (h2 a b f))⟩

private theorem prod_zero_fst_iff' (p : A → Dual k A → Dual k A → A × Dual k A)
    (rhs : A → A → A ⊗[k] A) (h1 : ∀ (a : A) (f g h : Dual k A), h (p a f g).1 = 0)
    (h2 : ∀ a b f g, (p a f g).2 b = -dualDistrib k A A (f ⊗ₜ[k] g) (rhs a b)) :
    (∀ a f g, p a f g = 0) ↔ ∀ a b, rhs a b = 0 :=
  ⟨fun H a b ↦ (tensor_eq_zero_iff_dd _).mpr fun f g ↦ neg_eq_zero.mp <| by
      rw [← h2 a b f g, congrArg (fun q ↦ q.2 b) (H a f g), Prod.snd_zero, LinearMap.zero_apply],
    fun H a f g ↦ Prod.ext (vec_eq_of_forall_dual' k fun h ↦ by
        rw [Prod.fst_zero, map_zero, h1 a f g h])
      (LinearMap.ext fun b ↦ by
        rw [Prod.snd_zero, LinearMap.zero_apply, h2 a b f g, H a b, map_zero, neg_zero])⟩

/-- `(A, *)` and `(Dual k A, coalgDualMul δ)` are pre-Lie subalgebras under the double product. -/
theorem subalgebra_symplecticPreLieMul_paraKahlerDoubleBracket (δ : A →ₗ[k] A ⊗[k] A) :
    let ω := canonicalDualSympForm k A; let hnd := nondegenerate_canonicalDualSympForm k A
    let B := paraKahlerDoubleBracket δ
    (∀ a b : A, symplecticPreLieMulOfBracket B ω hnd (a, 0) (b, 0) = (a * b, 0)) ∧
      (∀ f g : Dual k A,
        symplecticPreLieMulOfBracket B ω hnd (0, f) (0, g) = (0, coalgDualMul δ f g)) := by
  dsimp only; have hnd := nondegenerate_canonicalDualSympForm k A
  have hchu := isChuProduct_symplecticPreLieMulOfBracket (paraKahlerDoubleBracket δ)
    (canonicalDualSympForm k A) hnd
  refine ⟨fun a b ↦ eq_of_forall_bilin_right hnd fun ⟨c, h⟩ ↦ ?_,
    fun f g ↦ eq_of_forall_bilin_right hnd fun ⟨c, h⟩ ↦ ?_⟩
  · rw [hchu (a, 0) (b, 0) (c, h)]; simp [paraKahlerDoubleBracket]
  · rw [hchu (0, f) (0, g) (c, h)]; simp [paraKahlerDoubleBracket]

/-- Para-Kähler Lie bracket on `(A × Dual k A, canonicalDualSympForm k A)` restricting to `(A, *)`
and `(Dual k A, coalgDualMul δ)` under `symplecticPreLieMulOfBracket`. -/
def IsDoubleParaKahlerPreLie (δ : A →ₗ[k] A ⊗[k] A)
    (brk : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)) : Prop :=
  let ω := canonicalDualSympForm k A; let hnd := nondegenerate_canonicalDualSympForm k A
  IsParaKahlerLieBracket brk ω ∧
    (∀ a b : A, symplecticPreLieMulOfBracket brk ω hnd (a, 0) (b, 0) = (a * b, 0)) ∧
    (∀ f g : Dual k A,
      symplecticPreLieMulOfBracket brk ω hnd (0, f) (0, g) = (0, coalgDualMul δ f g))
@[simp, grind =] theorem isDoubleParaKahlerPreLie_iff (δ : A →ₗ[k] A ⊗[k] A)
    (brk : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)) :
    IsDoubleParaKahlerPreLie δ brk ↔
      IsParaKahlerLieBracket brk (canonicalDualSympForm k A) ∧
        (∀ a b : A, symplecticPreLieMulOfBracket brk (canonicalDualSympForm k A)
          (nondegenerate_canonicalDualSympForm k A) (a, 0) (b, 0) = (a * b, 0)) ∧
        (∀ f g : Dual k A, symplecticPreLieMulOfBracket brk (canonicalDualSympForm k A)
          (nondegenerate_canonicalDualSympForm k A) (0, f) (0, g) = (0, coalgDualMul δ f g)) :=
  Iff.rfl
alias isDoubleParaKahlerPreLie_def := isDoubleParaKahlerPreLie_iff

/-- Any `brk` satisfying `IsDoubleParaKahlerPreLie δ brk` equals `paraKahlerDoubleBracket δ`. -/
theorem eq_paraKahlerDoubleBracket_of_isDoubleParaKahlerPreLie {δ : A →ₗ[k] A ⊗[k] A}
    {brk : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)}
    (h : IsDoubleParaKahlerPreLie δ brk) : brk = paraKahlerDoubleBracket δ := by
  obtain ⟨⟨hSymp, _, _, _, _⟩, hA, hD⟩ := h; let ω := canonicalDualSympForm k A
  have hcomm := symplecticPreLieMulOfBracket_sub_comm hSymp
  have hAA (a b) : brk (a, 0) (b, 0) = paraKahlerDoubleBracket δ (a, 0) (b, 0) := by
    rw [← hcomm (a, 0) (b, 0), hA a b, hA b a, paraKahlerDoubleBracket_inl_inl]; ext <;> simp
  have hDD (f g) : brk (0, f) (0, g) = paraKahlerDoubleBracket δ (0, f) (0, g) := by
    rw [← hcomm (0, f) (0, g), hD f g, hD g f, paraKahlerDoubleBracket_inr_inr]; ext <;> simp
  have hAD (a g) : brk (a, 0) (0, g) = paraKahlerDoubleBracket δ (a, 0) (0, g) := by
    refine Prod.ext (vec_eq_of_forall_dual' k fun h ↦ ?_) (LinearMap.ext fun b ↦ ?_)
    · have ht := isChuProduct_symplecticPreLieMulOfBracket brk ω hSymp.2.2.1 (0, g) (0, h) (a, 0)
      rw [hD g h, hSymp.1.skew (a, 0) (0, g)] at ht
      simpa [ω, paraKahlerDoubleBracket_inl_inr] using ht.symm
    · have ht := isChuProduct_symplecticPreLieMulOfBracket brk ω hSymp.2.2.1 (a, 0) (b, 0) (0, g)
      rw [hA a b] at ht; simp [ω, paraKahlerDoubleBracket_inl_inr] at ht ⊢; grind
  have hDA (f b) : brk (0, f) (b, 0) = paraKahlerDoubleBracket δ (0, f) (b, 0) := by
    rw [hSymp.1.skew (b, 0) (0, f), paraKahlerDoubleBracket_skew δ (b, 0) (0, f), hAD b f]
  refine LinearMap.ext fun ⟨a, f⟩ ↦ LinearMap.ext fun ⟨b, g⟩ ↦ ?_
  have d (u : A × Dual k A) : u = (u.1, 0) + (0, u.2) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [d (a, f), d (b, g)]; simp only [map_add, LinearMap.add_apply, hAA, hAD, hDA, hDD]

private theorem paraKahlerDouble_compat2_iff (δ : A →ₗ[k] A ⊗[k] A) :
    (∀ (a b : A) (f : Dual k A), jacT (paraKahlerDoubleBracket δ) (a, 0) (b, 0) (0, f) = 0) ↔
      IsPreLieBialgebraCompat2 δ := by
  change _ ↔ ∀ a b : A, δ (a * b - b * a) -
    (LinearMap.mulRight k b - LinearMap.mulLeft k b).lTensor A (δ a) -
    (LinearMap.mulLeft k a - LinearMap.mulRight k a).lTensor A (δ b) -
    (LinearMap.mulLeft k a).rTensor A (δ b) + (LinearMap.mulLeft k b).rTensor A (δ a) = 0
  refine prod_zero_snd_iff' _ _ (fun a b f c ↦ ?_) (fun a b f g ↦ ?_)
  · simp only [jacT, pk_il, pk_rl]; have hass := congrArg f (LeftPreLieRing.assoc_symm a b c)
    simp only [associator_apply, map_sub] at hass; simp [sub_mul]; grind
  · simp only [jacT, pk_il, pk_rl]; simp; ring

private theorem paraKahlerDouble_compat1_iff {δ : A →ₗ[k] A ⊗[k] A} (hco : IsPreLieCoalgebra δ) :
    (∀ (a : A) (f g : Dual k A), jacT (paraKahlerDoubleBracket δ) (a, 0) (0, f) (0, g) = 0) ↔
      IsPreLieBialgebraCompat1 δ := by
  have hd := (LinearMap.isLeftSymmetric_iff _).mp
    ((isPreLieCoalgebra_iff_isLeftSymmetric_coalgDualMul δ).mp hco)
  let τ := (TensorProduct.comm k A A).toLinearMap
  change _ ↔ ∀ a b : A, (δ - τ ∘ₗ δ) (a * b) -
    (LinearMap.mulLeft k a).rTensor A ((δ - τ ∘ₗ δ) b) -
    (LinearMap.mulLeft k a).lTensor A ((δ - τ ∘ₗ δ) b) -
    (LinearMap.mulRight k b).lTensor A (δ a) + (LinearMap.mulRight k b).rTensor A (τ (δ a)) = 0
  refine prod_zero_fst_iff' _ _ (fun a f g h ↦ ?_) (fun a b f g ↦ ?_)
  · simp only [jacT, pk_il, pk_rl]; have hh := DFunLike.congr_fun (hd f g h) a
    simp only [LinearMap.sub_apply] at hh; simp [dd_cl_pk] at hh ⊢; grind
  · simp only [jacT, pk_il, pk_rl]; simp [τ]; ring

/-- Characterization of pre-Lie bialgebras via the para-Kähler double Lie bracket. -/
theorem isPreLieBialgebra_iff_paraKahlerDouble {δ : A →ₗ[k] A ⊗[k] A} (hco : IsPreLieCoalgebra δ) :
    IsPreLieBialgebra δ ↔ LinearMap.IsLieBracket (paraKahlerDoubleBracket δ) := by
  have hd := (isPreLieCoalgebra_iff_isLeftSymmetric_coalgDualMul δ).mp hco
  have h111 (a b c : A) : jacT (paraKahlerDoubleBracket δ) (a, 0) (b, 0) (c, 0) = 0 :=
    Prod.ext (by
        have h := LeftPreLieAlgebra.isLeftSymmetric_mul (R := k) (A := A).isLieAdmissible a b c
        simpa [jacT, paraKahlerDoubleBracket_inl_inl, LinearMap.commBracket_apply, sub_mul] using h)
      (by ext; simp [jacT, paraKahlerDoubleBracket_inl_inl])
  have h222 (f g h : Dual k A) : jacT (paraKahlerDoubleBracket δ) (0, f) (0, g) (0, h) = 0 :=
    Prod.ext (by simp [jacT, paraKahlerDoubleBracket_inr_inr])
      (by simpa [jacT, paraKahlerDoubleBracket_inr_inr, LinearMap.commBracket_apply] using
        hd.isLieAdmissible f g h)
  rw [isLieBracket_prod_iff (paraKahlerDoubleBracket δ) (paraKahlerDoubleBracket_self δ),
    paraKahlerDouble_compat2_iff δ, paraKahlerDouble_compat1_iff hco, isPreLieBialgebra_iff]
  exact ⟨fun ⟨_, hc1, hc2⟩ ↦ ⟨h111, h222, hc2, hc1⟩, fun ⟨_, _, hc2, hc1⟩ ↦ ⟨hco, hc1, hc2⟩⟩

/-- `IsPreLieBialgebra δ` iff `A × Dual k A` admits a para-Kähler Lie bracket compatible with
`(A, *)` and `(Dual k A, coalgDualMul δ)` (`\label{t41}`, `[Bai1, Prop. 4.2]`). -/
theorem isPreLieBialgebra_iff_exists_paraKahlerBracket {δ : A →ₗ[k] A ⊗[k] A}
    (hco : IsPreLieCoalgebra δ) :
    IsPreLieBialgebra δ ↔ ∃ brk, IsDoubleParaKahlerPreLie δ brk := by
  refine ⟨fun hb ↦ ⟨paraKahlerDoubleBracket δ, ?_⟩, fun ⟨brk, hbrk⟩ ↦ ?_⟩
  · have hsub := subalgebra_symplecticPreLieMul_paraKahlerDoubleBracket δ
    refine ⟨⟨⟨(isPreLieBialgebra_iff_paraKahlerDouble hco).mp hb,
        isAlt_canonicalDualSympForm k A, nondegenerate_canonicalDualSympForm k A,
        canonicalDualSympForm_cocycle_paraKahlerDoubleBracket δ⟩,
      fun _ _ ↦ by ext; simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
      hsub.1, hsub.2⟩
  · have hLie := hbrk.1.1.1
    rw [eq_paraKahlerDoubleBracket_of_isDoubleParaKahlerPreLie hbrk] at hLie
    exact (isPreLieBialgebra_iff_paraKahlerDouble hco).mpr hLie
end FiniteDimDouble
end ParaKahlerDoubleEquivalence

/-! ### 3. Tensor Bilinear Form & Dialgebra Obstruction -/

section TensorBilinFormGeneral
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Tensor product bilinear form `ω_p` on `A ⊗[R] B`. -/
def tensorBilinForm (ω : LinearMap.BilinForm R A) (form : LinearMap.BilinForm R B) :
    LinearMap.BilinForm R (A ⊗[R] B) :=
  TensorProduct.dualDistrib R A B ∘ₗ TensorProduct.map ω form
theorem tensorBilinForm_def (ω : LinearMap.BilinForm R A) (form : LinearMap.BilinForm R B) :
    tensorBilinForm ω form = TensorProduct.dualDistrib R A B ∘ₗ TensorProduct.map ω form := rfl
@[simp, grind =] theorem tensorBilinForm_tmul (ω : LinearMap.BilinForm R A)
    (form : LinearMap.BilinForm R B) (a b : A) (x y : B) :
    tensorBilinForm ω form (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = ω a b * form x y := rfl
@[simp] theorem tensorBilinForm_flip (ω : LinearMap.BilinForm R A)
    (form : LinearMap.BilinForm R B) :
    (tensorBilinForm ω form).flip = tensorBilinForm ω.flip form.flip :=
  TensorProduct.ext' fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ rfl

/-- Skew-symmetry of `ω` and symmetry of `form` imply skew-symmetry of `tensorBilinForm ω form`. -/
theorem isSkewSymmBilin_tensorBilinForm_of_isSymm {ω : LinearMap.BilinForm R A}
    {form : LinearMap.BilinForm R B} (hω : IsSkewSymmBilin ω) (hB : form.IsSymm) :
    IsSkewSymmBilin (tensorBilinForm ω form) := by
  have hflip : (tensorBilinForm ω form).flip = -tensorBilinForm ω form :=
    TensorProduct.ext' fun a x ↦ TensorProduct.ext' fun b y ↦ by
      change ω b a * form y x = -(ω a b * form x y); rw [hω b a, hB.eq y x, neg_mul]
  exact fun u v ↦ DFunLike.congr_fun (DFunLike.congr_fun hflip v) u

/-- Left-separating property of `tensorBilinForm ω form` when `B` is free over `R`. -/
theorem separatingLeft_tensorBilinForm [Module.Free R B] {ω : LinearMap.BilinForm R A}
    {form : LinearMap.BilinForm R B} (hω : ω.SeparatingLeft) (hB : form.SeparatingLeft) :
    (tensorBilinForm ω form).SeparatingLeft := by
  classical
  let bB := Module.Free.chooseBasis R B
  let ec (c : A) : A ⊗[R] B →ₗ[R] B := (TensorProduct.lid R B).toLinearMap ∘ₗ (ω.flip c).rTensor B
  intro u hu; have hec (c : A) : ec c u = 0 := hB (ec c u) fun y ↦
    (DFunLike.congr_fun (TensorProduct.ext' fun a x ↦ by simp [ec, smul_eq_mul] :
      form.flip y ∘ₗ ec c = (tensorBilinForm ω form).flip (c ⊗ₜ[R] y)) u).trans (hu (c ⊗ₜ[R] y))
  apply (TensorProduct.equivFinsuppOfBasisRight bB).injective; rw [map_zero]; ext j
  rw [Finsupp.zero_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  let ψj : A ⊗[R] B →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ (bB.coord j).lTensor A
  refine hω (ψj u) fun c ↦ ?_
  have hlin : (ω.flip c ∘ₗ ψj) u = (bB.coord j ∘ₗ ec c) u :=
    DFunLike.congr_fun (TensorProduct.ext' fun a x ↦ by simp [ψj, ec, smul_eq_mul, mul_comm]) u
  change (ω.flip c ∘ₗ ψj) u = 0; rw [hlin, LinearMap.comp_apply, hec c, map_zero]

/-- Nondegeneracy of `tensorBilinForm ω form` when `B` is free over `R` (e.g. over any field). -/
theorem nondegenerate_tensorBilinForm [Module.Free R B] {ω : LinearMap.BilinForm R A}
    {form : LinearMap.BilinForm R B} (hω : ω.Nondegenerate) (hB : form.Nondegenerate) :
    (tensorBilinForm ω form).Nondegenerate :=
  ⟨separatingLeft_tensorBilinForm hω.1 hB.1, show (tensorBilinForm ω form).flip.SeparatingLeft from
    (tensorBilinForm_flip ω form).symm ▸ separatingLeft_tensorBilinForm hω.2 hB.2⟩

private def quadPreLieTensorLinear (ωp : LinearMap.BilinForm R (A ⊗[R] B))
    (M : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B)) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ ωp (M u v) + ωp v ∘ₗ (M u - M.flip u))
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add, mul_sub])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])

private theorem quadPreLieTensor_iff_tmul (ωp : LinearMap.BilinForm R (A ⊗[R] B))
    (M : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B)) :
    (∀ u v w : A ⊗[R] B, ωp (M u v) w = -ωp v (M u w - M w u)) ↔ ∀ (a b c : A) (x y z : B),
      ωp (M (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)) (c ⊗ₜ[R] z) +
        ωp (b ⊗ₜ[R] y) (M (a ⊗ₜ[R] x) (c ⊗ₜ[R] z) - M (c ⊗ₜ[R] z) (a ⊗ₜ[R] x)) = 0 := by
  refine ⟨fun H a b c x y z ↦ by rw [H]; exact neg_add_cancel _, fun H u v w ↦ ?_⟩
  have hT0 : quadPreLieTensorLinear ωp M = 0 := TensorProduct.ext' fun a x ↦
    TensorProduct.ext' fun b y ↦ TensorProduct.ext' fun c z ↦ H a b c x y z
  exact eq_neg_of_add_eq_zero_left (by simp [hT0] : quadPreLieTensorLinear ωp M u v w = 0)
end TensorBilinFormGeneral

section Prop314AndRemark316
/-- Quasi-Frobenius Novikov identity for `circ` in any quadratic pre-Novikov `R`-algebra. -/
theorem IsQuadraticPreNovikov.omega_circ_quasiFrobenius {R A : Type*} [CommRing R]
    [PreNovikovRing A] [PreNovikovAlgebra R A] {ω : LinearMap.BilinForm R A}
    (hω : IsQuadraticPreNovikov ω) (u v w : A) :
    ω (circ u v) w - ω (circ u w + circ w u) v + ω (circ w v) u = 0 := by
  rw [circ_def u v, LinearMap.BilinForm.add_left, hω.2.2.2 u v w, hω.2.2.1 u v w,
    hω.1 u (circ w v)]; ring

/-- Over a field `k` with `[Nontrivial A]`, skew-symmetry and nondegeneracy of `ω` imply
`IsSkewSymmBilin (tensorBilinForm ω form) ↔ form.IsSymm`. -/
theorem isSkewSymmBilin_tensorBilinForm_iff {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [Nontrivial A] [AddCommGroup B] [Module k B] {ω : LinearMap.BilinForm k A}
    (hω : IsSkewSymmBilin ω) (hndA : ω.Nondegenerate) (form : LinearMap.BilinForm k B) :
    IsSkewSymmBilin (tensorBilinForm ω form) ↔ form.IsSymm := by
  refine ⟨fun hskew ↦ ⟨fun x y ↦ ?_⟩, isSkewSymmBilin_tensorBilinForm_of_isSymm hω⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨b, hab⟩ : ∃ b : A, ω a b ≠ 0 := by by_contra! hall; exact ha (hndA.1 a hall)
  have h := hskew (a ⊗ₜ[k] x) (b ⊗ₜ[k] y)
  simp only [tensorBilinForm_tmul, hω b a, neg_mul, neg_neg] at h; exact mul_left_cancel₀ hab h

/-- Specialization of `isSkewSymmBilin_tensorBilinForm_iff` to a quadratic pre-Novikov algebra. -/
theorem isSkewSymmBilin_tensorBilinForm_iff_of_isQuadraticPreNovikov {k A B : Type*} [Field k]
    [PreNovikovRing A] [PreNovikovAlgebra k A] [Nontrivial A] [AddCommGroup B] [Module k B]
    {ω : LinearMap.BilinForm k A} (hω : IsQuadraticPreNovikov ω) (form : LinearMap.BilinForm k B) :
    IsSkewSymmBilin (tensorBilinForm ω form) ↔ form.IsSymm :=
  isSkewSymmBilin_tensorBilinForm_iff hω.1 hω.2.1 form

section DialgebraTensorIdentity
variable {R A B : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
  [RightNovikovDialgebraRing B] [RightNovikovDialgebra R B]

/-- Transfer of `tensorBilinForm ω form` onto `InducedPreLie R A B`. -/
def inducedPreLieBilinForm (ω : LinearMap.BilinForm R A) (form : LinearMap.BilinForm R B) :
    LinearMap.BilinForm R (InducedPreLie R A B) :=
  LinearMap.BilinForm.congr (LinearMap.toBilinAlg (inducedPreLieMul R A B)) (tensorBilinForm ω form)
@[simp, grind =] theorem inducedPreLieBilinForm_apply (ω : LinearMap.BilinForm R A)
    (form : LinearMap.BilinForm R B) (u v : InducedPreLie R A B) :
    inducedPreLieBilinForm ω form u v = tensorBilinForm ω form u.val v.val := rfl

/-- Core calculation of the quadratic tensor identity for induced pre-Lie products. -/
theorem tensorBilinForm_inducedPreLieMul_add_comm {ω : LinearMap.BilinForm R A}
    (hω : IsQuadraticPreNovikov ω) (form : LinearMap.BilinForm R B) (a b c : A) (x y z : B) :
    tensorBilinForm ω form (inducedPreLieMul R A B (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)) (c ⊗ₜ[R] z) +
      tensorBilinForm ω form (b ⊗ₜ[R] y) (inducedPreLieMul R A B (a ⊗ₜ[R] x) (c ⊗ₜ[R] z) -
        inducedPreLieMul R A B (c ⊗ₜ[R] z) (a ⊗ₜ[R] x)) =
      ω (circ b c) a * (-form y (barRight x z) - form y (barLeft z x) +
          form y (barRight z x) + form y (barLeft x z)) +
        ω (circ c b) a * (-form y (barLeft z x) + form y (barRight z x)) +
        ω (circ a c) b * (form (barRight x y) z - form y (barRight x z)) +
        ω (circ c a) b * (form (barRight x y) z + form (barLeft y x) z + form y (barLeft z x)) := by
  have ht1 : ω (succ a b) c = ω (circ a c) b + ω (circ c a) b := by
    rw [hω.2.2.1 a b c, LinearMap.BilinForm.add_left]
  have ht2 : ω (prec b a) c = -ω (circ c a) b := by rw [hω.2.2.2 b a c, hω.1 b (circ c a)]
  have ht3 : ω b (succ a c) = -ω (circ a c) b - ω (circ b c) a := by
    have hqf := hω.omega_circ_quasiFrobenius a c b; rw [hω.1 b (succ a c), hω.2.2.1 a c b]; grind
  have ht4 : ω b (prec c a) = ω (circ b c) a + ω (circ c b) a - ω (circ c a) b := by
    have hqf := hω.omega_circ_quasiFrobenius c a b; rw [LinearMap.BilinForm.add_left] at hqf
    rw [hω.1 b (prec c a), hω.2.2.2 c a b, hω.1 c (circ b a), neg_neg]; grind
  have ht5 : ω b (succ c a) = -ω (circ b c) a - ω (circ c b) a := by
    rw [hω.1 b (succ c a), hω.2.2.1 c a b, LinearMap.BilinForm.add_left]; abel
  have ht6 : ω b (prec a c) = ω (circ b c) a := by
    rw [hω.1 b (prec a c), hω.2.2.2 a c b, hω.1 a (circ b c), neg_neg]
  simp only [inducedPreLieMul_tmul, map_sub, LinearMap.sub_apply, tensorBilinForm_tmul,
    ht1, ht2, ht3, ht4, ht5, ht6]; ring
end DialgebraTensorIdentity

section Prop314Field
variable {k A B : Type*} [Field k] [PreNovikovRing A] [PreNovikovAlgebra k A] [Nontrivial A]
  [RightNovikovDialgebraRing B] [RightNovikovDialgebra k B]
  {ω : LinearMap.BilinForm k A} {form : LinearMap.BilinForm k B}

/-- Unbundled quadratic characterization of `inducedPreLieMul k A B`. -/
theorem isQuadraticPreLieMul_inducedPreLieMul_iff
    (hω : IsQuadraticPreNovikov ω) (hndB : form.Nondegenerate) :
    IsQuadraticPreLieMul (inducedPreLieMul k A B) (tensorBilinForm ω form) ↔
      form.IsSymm ∧ ∀ (a b c : A) (x y z : B),
        ω (circ b c) a * (-form y (barRight x z) - form y (barLeft z x) +
            form y (barRight z x) + form y (barLeft x z)) +
          ω (circ c b) a * (-form y (barLeft z x) + form y (barRight z x)) +
          ω (circ a c) b * (form (barRight x y) z - form y (barRight x z)) +
          ω (circ c a) b * (form (barRight x y) z + form (barLeft y x) z +
            form y (barLeft z x)) = 0 := by
  rw [isQuadraticPreLieMul_iff, isSkewSymmBilin_tensorBilinForm_iff_of_isQuadraticPreNovikov hω,
    and_iff_right (nondegenerate_tensorBilinForm hω.2.1 hndB), quadPreLieTensor_iff_tmul]
  simp_rw [tensorBilinForm_inducedPreLieMul_add_comm hω form]

/-- `InducedPreLie k A B` with `inducedPreLieBilinForm ω form` is a quadratic pre-Lie
`k`-algebra iff `form` is symmetric and the four-term identity holds. -/
theorem isQuadraticPreLie_inducedPreLie_iff
    (hω : IsQuadraticPreNovikov ω) (hndB : form.Nondegenerate) :
    IsQuadraticPreLie (inducedPreLieBilinForm ω form) ↔
      form.IsSymm ∧ ∀ (a b c : A) (x y z : B),
        ω (circ b c) a * (-form y (barRight x z) - form y (barLeft z x) +
            form y (barRight z x) + form y (barLeft x z)) +
          ω (circ c b) a * (-form y (barLeft z x) + form y (barRight z x)) +
          ω (circ a c) b * (form (barRight x y) z - form y (barRight x z)) +
          ω (circ c a) b * (form (barRight x y) z + form (barLeft y x) z +
            form y (barLeft z x)) = 0 := by
  let e := LinearMap.toBilinAlg (inducedPreLieMul k A B)
  exact ⟨fun ⟨hs, hnd, hq⟩ ↦ (isQuadraticPreLieMul_inducedPreLieMul_iff hω hndB).mp
      ⟨fun u v ↦ hs (e u) (e v), (LinearMap.BilinForm.nondegenerate_congr_iff e).mp hnd,
        fun u v w ↦ hq (e u) (e v) (e w)⟩,
    fun h ↦ let ⟨hs, hnd, hq⟩ := (isQuadraticPreLieMul_inducedPreLieMul_iff hω hndB).mpr h
      ⟨fun u v ↦ hs u.val v.val, hnd.congr e, fun u v w ↦ hq u.val v.val w.val⟩⟩
end Prop314Field

/-- On a right Novikov `R`-dialgebra `B` with symmetric nondegenerate `form`, the four coefficient
equations hold iff `barLeft = barRight` and
`form (barRight x y) z = -form x (barRight y z + barRight z y)`. -/
theorem dialgebraFourEqs_iff_eq_and_quadratic {R B : Type*} [CommRing R]
    [RightNovikovDialgebraRing B] [RightNovikovDialgebra R B]
    {form : LinearMap.BilinForm R B} (hSymm : form.IsSymm) (hnd : form.Nondegenerate) :
    ((∀ x y z : B, -form y (barRight x z) - form y (barLeft z x) +
          form y (barRight z x) + form y (barLeft x z) = 0) ∧
      (∀ x y z : B, -form y (barLeft z x) + form y (barRight z x) = 0) ∧
      (∀ x y z : B, form (barRight x y) z - form y (barRight x z) = 0) ∧
      (∀ x y z : B, form (barRight x y) z + form (barLeft y x) z + form y (barLeft z x) = 0)) ↔
      (barLeft : B → B → B) = barRight ∧
        ∀ x y z : B, form (barRight x y) z = -form x (barRight y z + barRight z y) := by
  refine ⟨fun ⟨_, h2, h3, h4⟩ ↦ ?_, fun ⟨hbar, hinv⟩ ↦ ?_⟩
  · have hbar : (barLeft : B → B → B) = barRight := funext fun z ↦ funext fun x ↦
      sub_eq_zero.mp <| hnd.2 (barLeft z x - barRight z x) fun y ↦ by
        have h := h2 x y z; rw [LinearMap.BilinForm.sub_right]; grind
    refine ⟨hbar, fun x y z ↦ ?_⟩
    have h3' := h3 y x z; have h4' := h4 y x z; rw [hbar] at h4'; rw [map_add]; grind
  · rw [hbar]; have h3 (x y z : B) : form (barRight x y) z - form y (barRight x z) = 0 := by
      rw [hinv x y z, hSymm.eq y (barRight x z), hinv x z y, add_comm (barRight z y)]; ring
    refine ⟨fun _ _ _ ↦ by ring, fun _ _ _ ↦ by ring, h3, fun x y z ↦ ?_⟩
    have h3xy := h3 x y z; have hinv_yx := hinv y x z; rw [map_add] at hinv_yx; grind

section RightNovikovInducedForm
variable {R k A B : Type*} [PreNovikovRing A] [RightNovikovRing B]

/-- Transfer of `tensorBilinForm ω form` onto `InducedPreLieRightNovikov R A B`. -/
def inducedPreLieRightNovikovBilinForm [CommRing R] [PreNovikovAlgebra R A]
    [RightNovikovAlgebra R B] (ω : LinearMap.BilinForm R A) (form : LinearMap.BilinForm R B) :
    LinearMap.BilinForm R (InducedPreLieRightNovikov R A B) :=
  LinearMap.BilinForm.congr (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov R A B))
    (tensorBilinForm ω form)
@[simp, grind =] theorem inducedPreLieRightNovikovBilinForm_apply [CommRing R]
    [PreNovikovAlgebra R A] [RightNovikovAlgebra R B] (ω : LinearMap.BilinForm R A)
    (form : LinearMap.BilinForm R B) (u v : InducedPreLieRightNovikov R A B) :
    inducedPreLieRightNovikovBilinForm ω form u v = tensorBilinForm ω form u.val v.val := rfl

section FieldRightNovikov
variable [Field k] [PreNovikovAlgebra k A] [RightNovikovAlgebra k B]
  {ω : LinearMap.BilinForm k A} {form : LinearMap.BilinForm k B}

/-- Unbundled quadratic pre-Lie property for `inducedPreLieMulRightNovikov`. -/
theorem isQuadraticPreLieMul_inducedPreLieMulRightNovikov
    (hω : IsQuadraticPreNovikov ω) (hB : IsQuadraticRightNovikov form) :
    IsQuadraticPreLieMul (inducedPreLieMulRightNovikov k A B) (tensorBilinForm ω form) := by
  let _ : RightNovikovDialgebraRing B := RightNovikovRing.toRightNovikovDialgebraRing
  let _ : RightNovikovDialgebra k B := RightNovikovAlgebra.toRightNovikovDialgebra
  have hfour := (dialgebraFourEqs_iff_eq_and_quadratic hB.1 hB.2.1).mpr ⟨rfl, hB.2.2⟩
  refine ⟨isSkewSymmBilin_tensorBilinForm_of_isSymm hω.1 hB.1,
    nondegenerate_tensorBilinForm hω.2.1 hB.2.1, ?_⟩
  rw [show inducedPreLieMulRightNovikov k A B = inducedPreLieMul k A B from rfl,
    quadPreLieTensor_iff_tmul]; intro a b c x y z
  rw [tensorBilinForm_inducedPreLieMul_add_comm hω form a b c x y z, hfour.1 x y z,
    hfour.2.1 x y z, hfour.2.2.1 x y z, hfour.2.2.2 x y z]; ring

/-- `InducedPreLieRightNovikov k A B` is a quadratic pre-Lie algebra when `A` is quadratic
pre-Novikov and `B` is quadratic right Novikov. -/
theorem isQuadraticPreLie_inducedPreLieRightNovikov
    (hω : IsQuadraticPreNovikov ω) (hB : IsQuadraticRightNovikov form) :
    IsQuadraticPreLie (inducedPreLieRightNovikovBilinForm ω form) :=
  let ⟨hs, hnd, hq⟩ := isQuadraticPreLieMul_inducedPreLieMulRightNovikov hω hB
  ⟨fun u v ↦ hs u.val v.val, hnd.congr (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)),
    fun u v w ↦ hq u.val v.val w.val⟩
end FieldRightNovikov
end RightNovikovInducedForm
end Prop314AndRemark316

end Papers.arxiv_2507_00492
