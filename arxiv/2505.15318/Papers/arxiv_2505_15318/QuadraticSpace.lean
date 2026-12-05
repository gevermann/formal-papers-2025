module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Quadratic Inner-Product Space and Operator Norm

Formalizes the weighted inner-product space
$(\mathbb{R}^n, \langle \cdot, \cdot \rangle_{\mathbf{D}})$, quadratic norm
$\|\cdot\|_{\mathbf{D}}$, induced operator norm $\|\cdot\|_{\mathbf{D}}$, and
similarity isometry $\mathbf{x} \mapsto \mathbf{D}^{1/2}\mathbf{x}$ for
`arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.dInner`, `dNorm`, `dOpNorm`: quadratic inner product
  $\langle x, y \rangle_D = x^\top D y$, norm $\|x\|_D$, and operator norm $\|M\|_D$.
* `Papers.arxiv_2505_15318.QuadraticSpace`, `toQuadratic`, `toQuadraticCLM`: finite-dimensional
  real inner-product space carrier and continuous linear endomorphism lift.
* `Papers.arxiv_2505_15318.quadraticDiagonalEquiv`, `dOpNorm_diagonal_eq_l2_opNorm`: isometric
  identification with `EuclideanSpace ℝ ι` when $D = \mathrm{diag}(d)$ has positive diagonal.

## Source correspondence

* `manuscript.tex` equations `Dnorm` (L356), `D-ip-norm` (L361), self-adjointness / similarity
  identities (L307, L414, L552, L588, L658, L869).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Quadratic Inner Product, Norm, and Space (`Dnorm`, `D-ip-norm`) -/

section QuadraticForms

variable {ι : Type*} [Fintype ι]

/-- Quadratic bilinear form $\langle x, y \rangle_D = x^\top D y$ on `ι → ℝ`. -/
def dInner (D : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  x ⬝ᵥ (D *ᵥ y)

theorem dInner_def (D : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dInner D x y = x ⬝ᵥ (D *ᵥ y) := by rfl

@[simp]
theorem dInner_zero_left (D : Matrix ι ι ℝ) (y : ι → ℝ) : dInner D 0 y = 0 := by
  simp [dInner]

@[simp]
theorem dInner_zero_right (D : Matrix ι ι ℝ) (x : ι → ℝ) : dInner D x 0 = 0 := by
  simp [dInner]

theorem dInner_add_left (D : Matrix ι ι ℝ) (x₁ x₂ y : ι → ℝ) :
    dInner D (x₁ + x₂) y = dInner D x₁ y + dInner D x₂ y := by
  simp [dInner, add_dotProduct]

theorem dInner_add_right (D : Matrix ι ι ℝ) (x y₁ y₂ : ι → ℝ) :
    dInner D x (y₁ + y₂) = dInner D x y₁ + dInner D x y₂ := by
  simp [dInner, mulVec_add, dotProduct_add]

theorem dInner_sub_left (D : Matrix ι ι ℝ) (x₁ x₂ y : ι → ℝ) :
    dInner D (x₁ - x₂) y = dInner D x₁ y - dInner D x₂ y := by
  simp [dInner, sub_dotProduct]

theorem dInner_sub_right (D : Matrix ι ι ℝ) (x y₁ y₂ : ι → ℝ) :
    dInner D x (y₁ - y₂) = dInner D x y₁ - dInner D x y₂ := by
  simp [dInner, mulVec_sub, dotProduct_sub]

@[simp]
theorem dInner_smul_left (D : Matrix ι ι ℝ) (c : ℝ) (x y : ι → ℝ) :
    dInner D (c • x) y = c * dInner D x y := by
  simp [dInner]

@[simp]
theorem dInner_smul_right (D : Matrix ι ι ℝ) (c : ℝ) (x y : ι → ℝ) :
    dInner D x (c • y) = c * dInner D x y := by
  simp [dInner, mulVec_smul]

@[simp]
theorem dInner_neg_left (D : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dInner D (-x) y = -dInner D x y := by
  simp [dInner]

@[simp]
theorem dInner_neg_right (D : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dInner D x (-y) = -dInner D x y := by
  simp [dInner, mulVec_neg]

theorem dInner_comm {D : Matrix ι ι ℝ} (hD : D.IsSymm) (x y : ι → ℝ) :
    dInner D x y = dInner D y x := by
  rw [dInner, dInner, dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]

theorem dInner_diagonal [DecidableEq ι] (d x y : ι → ℝ) :
    dInner (diagonal d) x y = ∑ i, d i * x i * y i := by
  simp only [dInner, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic norm $\|x\|_D = \sqrt{\langle x, x \rangle_D}$ on `ι → ℝ`. -/
noncomputable def dNorm (D : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (dInner D x x)

theorem dNorm_def (D : Matrix ι ι ℝ) (x : ι → ℝ) :
    dNorm D x = Real.sqrt (dInner D x x) := by rfl

@[simp]
theorem dNorm_nonneg (D : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ dNorm D x :=
  Real.sqrt_nonneg _

@[simp]
theorem dNorm_zero (D : Matrix ι ι ℝ) : dNorm D 0 = 0 := by
  simp [dNorm]

@[simp]
theorem dNorm_neg (D : Matrix ι ι ℝ) (x : ι → ℝ) : dNorm D (-x) = dNorm D x := by
  simp [dNorm]

theorem dNorm_smul (D : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    dNorm D (c • x) = |c| * dNorm D x := by
  rw [dNorm, dInner_smul_left, dInner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, dNorm]

theorem dInner_self_nonneg {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x : ι → ℝ) :
    0 ≤ dInner D x x := by
  simpa [dInner] using hD.re_dotProduct_nonneg x

theorem dNorm_sq_eq {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (x : ι → ℝ) :
    dNorm D x ^ 2 = dInner D x x :=
  Real.sq_sqrt (dInner_self_nonneg hD x)

theorem dInner_self_pos {D : Matrix ι ι ℝ} (hD : D.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dInner D x x := by
  simpa [dInner] using hD.re_dotProduct_pos hx

theorem dNorm_pos_of_ne_zero {D : Matrix ι ι ℝ} (hD : D.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dNorm D x :=
  Real.sqrt_pos.mpr (dInner_self_pos hD hx)

theorem dNorm_eq_zero_iff {D : Matrix ι ι ℝ} (hD : D.PosDef) {x : ι → ℝ} :
    dNorm D x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hx
    exact (dNorm_pos_of_ne_zero hD hx).ne' h0
  · rintro rfl
    exact dNorm_zero D

theorem dNorm_diagonal_sq [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (x : ι → ℝ) :
    dNorm (diagonal d) x ^ 2 = ∑ i, d i * x i ^ 2 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [dNorm_sq_eq (posSemidef_diagonal_iff.mpr hd), dInner_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end QuadraticForms

section QuadraticSpaceCarrier

variable {ι : Type*}

/-- The vector space `ι → ℝ` tagged with a matrix `D`, equipped with the quadratic inner product
$\langle x, y \rangle_D = x^\top D y$ when `[Fintype ι] [Fact D.PosDef]`. -/
@[ext]
structure QuadraticSpace (D : Matrix ι ι ℝ) where
  /-- Underlying coordinate vector in `ι → ℝ`. -/
  ofQuadratic : ι → ℝ

/-- Additive group structure on `QuadraticSpace D`. -/
@[expose, instance_reducible]
def instAddCommGroupQuadraticSpace (D : Matrix ι ι ℝ) :
    AddCommGroup (QuadraticSpace D) where
  zero := ⟨0⟩
  add x y := ⟨x.ofQuadratic + y.ofQuadratic⟩
  neg x := ⟨-x.ofQuadratic⟩
  sub x y := ⟨x.ofQuadratic - y.ofQuadratic⟩
  nsmul n x := ⟨n • x.ofQuadratic⟩
  zsmul z x := ⟨z • x.ofQuadratic⟩
  add_assoc x y z := QuadraticSpace.ext (add_assoc x.ofQuadratic y.ofQuadratic z.ofQuadratic)
  zero_add x := QuadraticSpace.ext (zero_add x.ofQuadratic)
  add_zero x := QuadraticSpace.ext (add_zero x.ofQuadratic)
  neg_add_cancel x := QuadraticSpace.ext (neg_add_cancel x.ofQuadratic)
  add_comm x y := QuadraticSpace.ext (add_comm x.ofQuadratic y.ofQuadratic)
  sub_eq_add_neg x y := QuadraticSpace.ext (sub_eq_add_neg x.ofQuadratic y.ofQuadratic)
  nsmul_zero x := QuadraticSpace.ext (zero_smul ℕ x.ofQuadratic)
  nsmul_succ n x := QuadraticSpace.ext (succ_nsmul x.ofQuadratic n)
  zsmul_zero' x := QuadraticSpace.ext (zero_smul ℤ x.ofQuadratic)
  zsmul_succ' n x := QuadraticSpace.ext (SubNegMonoid.zsmul_succ' n x.ofQuadratic)
  zsmul_neg' n x := QuadraticSpace.ext (SubNegMonoid.zsmul_neg' n x.ofQuadratic)

attribute [instance] instAddCommGroupQuadraticSpace

/-- Real module structure on `QuadraticSpace D`. -/
@[expose, instance_reducible]
def instModuleQuadraticSpace (D : Matrix ι ι ℝ) :
    Module ℝ (QuadraticSpace D) where
  smul c x := ⟨c • x.ofQuadratic⟩
  one_smul x := QuadraticSpace.ext (one_smul ℝ x.ofQuadratic)
  mul_smul a b x := QuadraticSpace.ext (mul_smul a b x.ofQuadratic)
  smul_zero a := QuadraticSpace.ext (smul_zero a)
  smul_add a x y := QuadraticSpace.ext (smul_add a x.ofQuadratic y.ofQuadratic)
  add_smul a b x := QuadraticSpace.ext (add_smul a b x.ofQuadratic)
  zero_smul x := QuadraticSpace.ext (zero_smul ℝ x.ofQuadratic)

attribute [instance] instModuleQuadraticSpace

@[simp]
theorem ofQuadratic_zero (D : Matrix ι ι ℝ) : (0 : QuadraticSpace D).ofQuadratic = 0 := by rfl

@[simp]
theorem ofQuadratic_add (D : Matrix ι ι ℝ) (x y : QuadraticSpace D) :
    (x + y).ofQuadratic = x.ofQuadratic + y.ofQuadratic := by rfl

@[simp]
theorem ofQuadratic_sub (D : Matrix ι ι ℝ) (x y : QuadraticSpace D) :
    (x - y).ofQuadratic = x.ofQuadratic - y.ofQuadratic := by rfl

@[simp]
theorem ofQuadratic_neg (D : Matrix ι ι ℝ) (x : QuadraticSpace D) :
    (-x).ofQuadratic = -x.ofQuadratic := by rfl

@[simp]
theorem ofQuadratic_smul (D : Matrix ι ι ℝ) (c : ℝ) (x : QuadraticSpace D) :
    (c • x).ofQuadratic = c • x.ofQuadratic := by rfl

/-- Canonical linear equivalence between `ι → ℝ` and `QuadraticSpace D`. -/
@[expose]
def toQuadratic (D : Matrix ι ι ℝ) : (ι → ℝ) ≃ₗ[ℝ] QuadraticSpace D where
  toFun x := ⟨x⟩
  invFun y := y.ofQuadratic
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ofQuadratic_toQuadratic (D : Matrix ι ι ℝ) (x : ι → ℝ) :
    (toQuadratic D x).ofQuadratic = x := by rfl

@[simp]
theorem toQuadratic_ofQuadratic (D : Matrix ι ι ℝ) (x : QuadraticSpace D) :
    toQuadratic D x.ofQuadratic = x := by rfl

@[simp]
theorem toQuadratic_symm_apply (D : Matrix ι ι ℝ) (x : QuadraticSpace D) :
    (toQuadratic D).symm x = x.ofQuadratic := by rfl

instance instFiniteDimensionalQuadraticSpace [Finite ι] (D : Matrix ι ι ℝ) :
    FiniteDimensional ℝ (QuadraticSpace D) :=
  Module.Finite.equiv (toQuadratic D)

end QuadraticSpaceCarrier

section QuadraticSpaceMetric

variable {ι : Type*} [Fintype ι]

/-- Inner-product core on `QuadraticSpace D` induced by a positive definite matrix $D$. -/
@[expose, instance_reducible]
noncomputable def quadraticSpaceCore (D : Matrix ι ι ℝ) [hD : Fact D.PosDef] :
    InnerProductSpace.Core ℝ (QuadraticSpace D) where
  inner x y := dInner D x.ofQuadratic y.ofQuadratic
  conj_inner_symm x y := by
    simpa using dInner_comm hD.out.isHermitian y.ofQuadratic x.ofQuadratic
  re_inner_nonneg x := dInner_self_nonneg hD.out.posSemidef x.ofQuadratic
  definite x hx := by
    ext i
    have h0 : x.ofQuadratic = 0 := by
      by_contra hne
      exact (dInner_self_pos hD.out hne).ne' hx
    simp [h0]
  add_left x y z := dInner_add_left D x.ofQuadratic y.ofQuadratic z.ofQuadratic
  smul_left x y r := by simp

/-- Normed group structure on `QuadraticSpace D` induced by $\langle \cdot, \cdot \rangle_D$. -/
@[expose, instance_reducible]
noncomputable def instNormedAddCommGroupQuadraticSpace (D : Matrix ι ι ℝ)
    [Fact D.PosDef] : NormedAddCommGroup (QuadraticSpace D) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (QuadraticSpace D) _ _ _ (quadraticSpaceCore D)

attribute [instance] instNormedAddCommGroupQuadraticSpace

/-- Real inner-product space structure on `QuadraticSpace D` induced by $D$. -/
@[expose, instance_reducible]
noncomputable def instInnerProductSpaceQuadraticSpace (D : Matrix ι ι ℝ)
    [Fact D.PosDef] : InnerProductSpace ℝ (QuadraticSpace D) :=
  InnerProductSpace.ofCore (quadraticSpaceCore D).toCore

attribute [instance] instInnerProductSpaceQuadraticSpace

@[simp]
theorem inner_quadraticSpace (D : Matrix ι ι ℝ) [Fact D.PosDef] (x y : QuadraticSpace D) :
    ⟪x, y⟫ = dInner D x.ofQuadratic y.ofQuadratic := by rfl

@[simp]
theorem norm_quadraticSpace (D : Matrix ι ι ℝ) [Fact D.PosDef] (x : QuadraticSpace D) :
    ‖x‖ = dNorm D x.ofQuadratic := by rfl

theorem dist_quadraticSpace (D : Matrix ι ι ℝ) [Fact D.PosDef] (x y : QuadraticSpace D) :
    dist x y = dNorm D (x.ofQuadratic - y.ofQuadratic) := by
  rw [dist_eq_norm, norm_quadraticSpace, ofQuadratic_sub]

/-- Continuous linear endomorphism on `QuadraticSpace D` induced by a matrix `M`. -/
noncomputable def toQuadraticCLM (D : Matrix ι ι ℝ) [Fact D.PosDef] (M : Matrix ι ι ℝ) :
    QuadraticSpace D →L[ℝ] QuadraticSpace D :=
  LinearMap.toContinuousLinearMap
    ((toQuadratic D).toLinearMap.comp ((mulVecLin M).comp (toQuadratic D).symm.toLinearMap))

@[simp]
theorem toQuadraticCLM_apply (D : Matrix ι ι ℝ) [Fact D.PosDef]
    (M : Matrix ι ι ℝ) (x : QuadraticSpace D) :
    toQuadraticCLM D M x = toQuadratic D (M *ᵥ x.ofQuadratic) := by
  simp [toQuadraticCLM]

theorem ofQuadratic_toQuadraticCLM (D : Matrix ι ι ℝ) [Fact D.PosDef]
    (M : Matrix ι ι ℝ) (x : QuadraticSpace D) :
    (toQuadraticCLM D M x).ofQuadratic = M *ᵥ x.ofQuadratic := by
  simp

@[simp]
theorem toQuadraticCLM_zero (D : Matrix ι ι ℝ) [Fact D.PosDef] :
    toQuadraticCLM D (0 : Matrix ι ι ℝ) = 0 := by
  ext x i
  simp

@[simp]
theorem toQuadraticCLM_one [DecidableEq ι] (D : Matrix ι ι ℝ) [Fact D.PosDef] :
    toQuadraticCLM D (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (QuadraticSpace D) := by
  ext x i
  simp

theorem toQuadraticCLM_add (D : Matrix ι ι ℝ) [Fact D.PosDef] (M N : Matrix ι ι ℝ) :
    toQuadraticCLM D (M + N) = toQuadraticCLM D M + toQuadraticCLM D N := by
  ext x i
  simp [add_mulVec]

theorem toQuadraticCLM_sub (D : Matrix ι ι ℝ) [Fact D.PosDef] (M N : Matrix ι ι ℝ) :
    toQuadraticCLM D (M - N) = toQuadraticCLM D M - toQuadraticCLM D N := by
  ext x i
  simp [sub_mulVec]

theorem toQuadraticCLM_smul (D : Matrix ι ι ℝ) [Fact D.PosDef] (c : ℝ) (M : Matrix ι ι ℝ) :
    toQuadraticCLM D (c • M) = c • toQuadraticCLM D M := by
  ext x i
  simp [smul_mulVec]

theorem toQuadraticCLM_mul (D : Matrix ι ι ℝ) [Fact D.PosDef] (M N : Matrix ι ι ℝ) :
    toQuadraticCLM D (M * N) = (toQuadraticCLM D M).comp (toQuadraticCLM D N) := by
  ext x i
  simp [mulVec_mulVec]

theorem isSymmetric_toQuadraticCLM_iff (D : Matrix ι ι ℝ) [hD : Fact D.PosDef]
    (M : Matrix ι ι ℝ) :
    (toQuadraticCLM D M : QuadraticSpace D →ₗ[ℝ] QuadraticSpace D).IsSymmetric ↔
      (D * M).IsSymm := by
  classical
  have hDsym : Dᵀ = D := hD.out.isHermitian.eq
  constructor
  · intro hsym
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    have hij := hsym (toQuadratic D (Pi.single j 1)) (toQuadratic D (Pi.single i 1))
    simp only [ContinuousLinearMap.coe_coe, toQuadraticCLM_apply, inner_quadraticSpace,
      ofQuadratic_toQuadratic, dInner] at hij
    have hL : (M *ᵥ Pi.single j 1) ⬝ᵥ (D *ᵥ Pi.single i 1) = (D * M) i j := by
      calc
        (M *ᵥ Pi.single j 1) ⬝ᵥ (D *ᵥ Pi.single i 1)
            = ((M *ᵥ Pi.single j 1) ᵥ* D) ⬝ᵥ Pi.single i 1 := dotProduct_mulVec _ _ _
        _ = (Dᵀ *ᵥ (M *ᵥ Pi.single j 1)) ⬝ᵥ Pi.single i 1 := by rw [← mulVec_transpose]
        _ = Pi.single i 1 ⬝ᵥ ((D * M) *ᵥ Pi.single j 1) := by
              rw [hDsym, mulVec_mulVec, dotProduct_comm]
        _ = (D * M) i j := by simp
    have hR : Pi.single j 1 ⬝ᵥ (D *ᵥ (M *ᵥ Pi.single i 1)) = (D * M) j i := by
      rw [mulVec_mulVec]
      simp
    linarith
  · intro hDM x y
    simp only [ContinuousLinearMap.coe_coe, toQuadraticCLM_apply, inner_quadraticSpace,
      ofQuadratic_toQuadratic, dInner]
    calc
      (M *ᵥ x.ofQuadratic) ⬝ᵥ (D *ᵥ y.ofQuadratic)
          = (x.ofQuadratic ᵥ* Mᵀ) ⬝ᵥ (D *ᵥ y.ofQuadratic) := by rw [← vecMul_transpose]
      _ = x.ofQuadratic ⬝ᵥ (Mᵀ *ᵥ (D *ᵥ y.ofQuadratic)) := (dotProduct_mulVec _ _ _).symm
      _ = x.ofQuadratic ⬝ᵥ ((Mᵀ * D) *ᵥ y.ofQuadratic) := by rw [mulVec_mulVec]
      _ = x.ofQuadratic ⬝ᵥ ((D * M) *ᵥ y.ofQuadratic) := by
            have heq : Mᵀ * D = D * M := by
              calc
                Mᵀ * D = Mᵀ * Dᵀ := by rw [hDsym]
                _ = (D * M)ᵀ := (transpose_mul D M).symm
                _ = D * M := hDM.eq
            rw [heq]
      _ = x.ofQuadratic ⬝ᵥ (D *ᵥ (M *ᵥ y.ofQuadratic)) := by rw [mulVec_mulVec]

theorem isSelfAdjoint_toQuadraticCLM_iff (D : Matrix ι ι ℝ) [Fact D.PosDef]
    (M : Matrix ι ι ℝ) :
    IsSelfAdjoint (toQuadraticCLM D M) ↔ (D * M).IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSymmetric_toQuadraticCLM_iff]

theorem spectrum_toQuadraticCLM [DecidableEq ι] (D : Matrix ι ι ℝ) [Fact D.PosDef]
    (M : Matrix ι ι ℝ) :
    spectrum ℝ (toQuadraticCLM D M) = spectrum ℝ M := by
  have hconj :
      (LinearEquiv.conjAlgEquiv ℝ (toQuadratic D).symm)
        (toQuadraticCLM D M : Module.End ℝ (QuadraticSpace D)) = Matrix.toLinAlgEquiv' M := by
    ext x i
    simp [LinearEquiv.conjAlgEquiv_apply]
  have hlin :
      spectrum ℝ (toQuadraticCLM D M : Module.End ℝ (QuadraticSpace D)) =
        spectrum ℝ (Matrix.toLinAlgEquiv' M) := by
    rw [← hconj, AlgEquiv.spectrum_eq]
  rw [ContinuousLinearMap.spectrum_eq, hlin, AlgEquiv.spectrum_eq]

/-- Operator norm $\|M\|_D = \sup_{\|x\|_D = 1} \|Mx\|_D$ induced by
$\langle \cdot, \cdot \rangle_D$ for positive definite $D$ (`0` otherwise). -/
noncomputable def dOpNorm (D M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if hD : D.PosDef then
    have : Fact D.PosDef := ⟨hD⟩
    ‖toQuadraticCLM D M‖
  else 0

theorem dOpNorm_eq_norm_toQuadraticCLM (D : Matrix ι ι ℝ) [hD : Fact D.PosDef]
    (M : Matrix ι ι ℝ) :
    dOpNorm D M = ‖toQuadraticCLM D M‖ := by
  classical
  simp [dOpNorm, hD.out]

@[simp]
theorem dOpNorm_nonneg (D M : Matrix ι ι ℝ) : 0 ≤ dOpNorm D M := by
  classical
  by_cases hD : D.PosDef
  · have : Fact D.PosDef := ⟨hD⟩
    rw [dOpNorm_eq_norm_toQuadraticCLM]
    exact norm_nonneg _
  · simp [dOpNorm, hD]

theorem dNorm_mulVec_le {D : Matrix ι ι ℝ} (hD : D.PosDef) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    dNorm D (M *ᵥ x) ≤ dOpNorm D M * dNorm D x := by
  have : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM]
  simpa using (toQuadraticCLM D M).le_opNorm (toQuadratic D x)

theorem dOpNorm_le_bound {D : Matrix ι ι ℝ} (hD : D.PosDef) (M : Matrix ι ι ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : ι → ℝ, dNorm D (M *ᵥ x) ≤ C * dNorm D x) :
    dOpNorm D M ≤ C := by
  have : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM]
  exact (toQuadraticCLM D M).opNorm_le_bound hC fun x ↦ h (QuadraticSpace.ofQuadratic x)

theorem dOpNorm_mul_le {D : Matrix ι ι ℝ} (hD : D.PosDef) (M N : Matrix ι ι ℝ) :
    dOpNorm D (M * N) ≤ dOpNorm D M * dOpNorm D N := by
  have : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, dOpNorm_eq_norm_toQuadraticCLM,
    dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_mul]
  exact (toQuadraticCLM D M).opNorm_comp_le (toQuadraticCLM D N)

theorem dOpNorm_add_le {D : Matrix ι ι ℝ} (hD : D.PosDef) (M N : Matrix ι ι ℝ) :
    dOpNorm D (M + N) ≤ dOpNorm D M + dOpNorm D N := by
  have : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, dOpNorm_eq_norm_toQuadraticCLM,
    dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_add]
  exact norm_add_le _ _

theorem dOpNorm_smul {D : Matrix ι ι ℝ} (hD : D.PosDef) (c : ℝ) (M : Matrix ι ι ℝ) :
    dOpNorm D (c • M) = |c| * dOpNorm D M := by
  have : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_smul,
    norm_smul, Real.norm_eq_abs]

/-- Isometric equivalence between `QuadraticSpace (diagonal d)` and `EuclideanSpace ℝ ι`
via multiplication by $D^{1/2} = \mathrm{diag}(\sqrt{d})$. -/
noncomputable def quadraticDiagonalEquiv [DecidableEq ι] (d : ι → ℝ)
    [hd : Fact (diagonal d).PosDef] :
    QuadraticSpace (diagonal d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * x.ofQuadratic i
  invFun y := toQuadratic (diagonal d) fun i ↦ (Real.sqrt (d i))⁻¹ * y.ofLp i
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]
  left_inv x := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    ext i
    have hd_pos : 0 < d i := posDef_diagonal_iff.mp hd.out i
    have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    simp [← mul_assoc, inv_mul_cancel₀ hne]
  right_inv y := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    ext i
    have hd_pos : 0 < d i := posDef_diagonal_iff.mp hd.out i
    have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    simp [← mul_assoc, mul_inv_cancel₀ hne]
  norm_map' x := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ (posDef_diagonal_iff.mp hd.out i).le
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, norm_quadraticSpace, dNorm_diagonal_sq hd_nn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_pow, Real.sq_sqrt (hd_nn i)]

theorem dOpNorm_diagonal_eq_l2_opNorm [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (M : Matrix ι ι ℝ) :
    dOpNorm (diagonal d) M =
      ‖diagonal (fun i ↦ Real.sqrt (d i)) * M *
        diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)‖ := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have : Fact (diagonal d).PosDef := ⟨posDef_diagonal_iff.mpr hd⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM]
  let e := quadraticDiagonalEquiv d
  let S := diagonal (fun i ↦ Real.sqrt (d i)) * M * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  let T := toEuclideanCLM (𝕜 := ℝ) (n := ι) S
  let Q := toQuadraticCLM (diagonal d) M
  rw [← l2_opNorm_toEuclideanCLM S]
  have hTQ : ∀ x : QuadraticSpace (diagonal d), T (e x) = e (Q x) := by
    intro x
    ext i
    have hd_ne : ∀ j, Real.sqrt (d j) ≠ 0 := fun j ↦ (Real.sqrt_pos.mpr (hd j)).ne'
    simp only [T, S, Q, ofLp_toEuclideanCLM, e, quadraticDiagonalEquiv, toQuadraticCLM_apply]
    simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, ofQuadratic_toQuadratic]
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hcancel :
        (diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) *ᵥ fun j ↦ Real.sqrt (d j) * x.ofQuadratic j) =
          x.ofQuadratic := by
      ext j
      simp [mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hd_ne j)]
    rw [hcancel, mulVec_diagonal]
  refine le_antisymm ?_ ?_
  · refine Q.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
    rw [← e.norm_map (Q x), ← hTQ x]
    exact (T.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
  · refine T.opNorm_le_bound (norm_nonneg Q) fun y ↦ ?_
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, hTQ (e.symm y), e.norm_map, e.norm_map]
    exact Q.le_opNorm (e.symm y)

theorem dOpNorm_one_matrix [DecidableEq ι] (M : Matrix ι ι ℝ) :
    dOpNorm (1 : Matrix ι ι ℝ) M = ‖M‖ := by
  have h1 : (1 : Matrix ι ι ℝ) = diagonal (fun _ : ι ↦ (1 : ℝ)) := diagonal_one.symm
  rw [h1, dOpNorm_diagonal_eq_l2_opNorm (fun _ ↦ one_pos)]
  simp

theorem dOpNorm_id [DecidableEq ι] [Nonempty ι] {D : Matrix ι ι ℝ} (hD : D.PosDef) :
    dOpNorm D (1 : Matrix ι ι ℝ) = 1 := by
  have : Fact D.PosDef := ⟨hD⟩
  have _ : Nontrivial (QuadraticSpace D) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨toQuadratic D 0, toQuadratic D (Pi.single i₀ 1), fun h ↦ ?_⟩⟩
    have hi := congr_fun (congr_arg QuadraticSpace.ofQuadratic h) i₀
    simp at hi
  rw [dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_one]
  exact ContinuousLinearMap.norm_id

end QuadraticSpaceMetric

end Papers.arxiv_2505_15318
