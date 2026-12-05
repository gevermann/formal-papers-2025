module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2Archimedean
public import Papers.arxiv_2507_09979.GL2DiscreteOp

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Global $\mathrm{GL}_2$ Hecke--Baxter Operator, Completed Zeta Eigenvalue, and Congruence Limit

Formalizes the global $\mathrm{GL}_2$ Hecke--Baxter kernels $\widehat{Q}_s^{\mathrm{GL}_2}$ and
$\tilde{Q}_s^{\mathrm{GL}_2}$, operators on $\mathrm{GL}_2(\mathbb{R})$ and
$\mathrm{GL}_2(\mathbb{R}) / \mathrm{GL}_2(\mathbb{Z})$, the eigenfunction identity on
`gl2Eisenstein` with eigenvalue $\xi^{\mathrm{GL}_2}(s \mid \gamma)$, the two-sided theta-kernel
functional equation, and the congruence-semigroup limit $N \to \infty$ from
`arXiv:2507.09979v2`. All declarations are verified under standard Lean axioms.

## Main declarations

- Section 1 (`gl2GlobalKernel`, `summable_gl2GlobalKernel_term`, `gl2GlobalTildeKernel`,
  `gl2GlobalKernel_eq_tsum_gl2ArchKernel`, `tsum_gl2ZSubgroup_gl2GlobalKernel`,
  `gl2GlobalTildeKernel_mul_gl2ZSubgroup`, `gl2GlobalOp`, `gl2GlobalQuotIntegrand`,
  `gl2GlobalOpQuot`, `integrable_gl2GlobalQuotIntegrand`, `gl2GlobalOpQuot_eq_gl2GlobalOp`).
- Section 2 (`integrable_gl2GlobalOp_gl2Eisenstein`, `gl2GlobalOp_gl2Eisenstein_eq_discrete_arch`,
  `gl2GlobalOp_gl2Eisenstein`, `gl2GlobalOpQuot_gl2Eisenstein`,
  `gl2GlobalOp_gl2Eisenstein_three_twoI_zero_ne_zero`).
- Section 3 (`gl2FullKernel`, `gl2FullKernel_functional_equation`, `congruenceMatSemigroup`,
  `one_mem_congruenceMatSemigroup`, `mul_mem_congruenceMatSemigroup`,
  `det_ne_zero_of_mem_congruenceMatSemigroup`, `not_congruenceMatSemigroup_subset_isUnit`,
  `gl2CongruenceKernel`, `gl2CongruenceKernel_one`, `tendsto_gl2CongruenceKernel_atTop`).

## Source correspondence (`HBGL2Qv2.tex`, `arXiv:2507.09979v2`)

- Eqs. `(4.32)`–`(4.35)` (`\label{GHBO1}`, `\label{GHBO}`, `\label{GHBO1x}`, `\label{GHBOx}`):
  `gl2GlobalKernel`, `gl2GlobalTildeKernel`, `gl2GlobalOp`, `gl2GlobalOpQuot`,
  `gl2GlobalOpQuot_eq_gl2GlobalOp`.
- Theorem 4.1 (`\label{TH1}`, `\label{GlobalL}`): `integrable_gl2GlobalOp_gl2Eisenstein`,
  `gl2GlobalOp_gl2Eisenstein_eq_discrete_arch`, `gl2GlobalOp_gl2Eisenstein`,
  `gl2GlobalOpQuot_gl2Eisenstein`.
- Eqs. `(4.42)`–`(4.44)`: `gl2FullKernel`, `gl2FullKernel_functional_equation`,
  `congruenceMatSemigroup`, `not_congruenceMatSemigroup_subset_isUnit`, `gl2CongruenceKernel`,
  `tendsto_gl2CongruenceKernel_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open MeasureTheory Measure Set Filter Real
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Global Hecke--Baxter kernels and operators on `GL₂(ℝ)` and `GL₂(ℝ) / GL₂(ℤ)` -/

private lemma posDef_transpose_mul_self_gl (g : GL (Fin 2) ℝ) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [Matrix.mul_apply, mul_comm])
    fun x hx ↦ ?_
  set y := (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec x
  have hy : y ≠ 0 := fun h0 ↦
    hx <| Matrix.mulVec_injective_of_isUnit g.isUnit (h0.trans (Matrix.mulVec_zero _).symm)
  rw [show star x ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * g).mulVec x = y 0 ^ 2 + y 1 ^ 2 by
    simp [y, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring]
  by_contra hle; exact hy <| funext fun i ↦ by
    have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    fin_cases i <;> assumption

private lemma posDef_self_mul_transpose_gl (g : GL (Fin 2) ℝ) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).PosDef := by
  simpa only [transposeGL_coe, Matrix.transpose_transpose] using
    posDef_transpose_mul_self_gl (transposeGL g)

private lemma posDef_smul_one_gl {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x = c * (x 0 ^ 2 + x 1 ^ 2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.one_apply]; ring]
  refine mul_pos hc ?_; by_contra hle; exact hx <| funext fun i ↦ by
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    fin_cases i <;> assumption

private lemma trace_gram_sandwich (G X GT : Matrix (Fin 2) (Fin 2) ℝ) :
    (Gᵀ * G * X * (GT * GTᵀ) * Xᵀ).trace = ((G * X * GT)ᵀ * (G * X * GT)).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc (Gᵀ * G * X * (GT * GTᵀ) * Xᵀ).trace
      = (Gᵀ * (G * X * GT * GTᵀ * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((G * X * GT * GTᵀ * Xᵀ) * Gᵀ).trace := Matrix.trace_mul_comm _ _
    _ = ((G * X * GT) * (GTᵀ * Xᵀ * Gᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((GTᵀ * Xᵀ * Gᵀ) * (G * X * GT)).trace := Matrix.trace_mul_comm _ _
    _ = (GTᵀ * (Xᵀ * Gᵀ) * (G * X * GT)).trace := by simp only [Matrix.mul_assoc]

private lemma mat2StarRepMat_injective : Function.Injective mat2StarRepMat := fun t₁ t₂ h ↦
  (Prod.ext_iff.mp (mat2StarEquivGL2ZProd.injective (a₁ := (1, t₁)) (a₂ := (1, t₂))
    (Subtype.ext (by simp [mat2StarEquivGL2ZProd_coe, h])))).2

private def gl2TwoSidedExp (gTilde g : GL (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
    (g : Matrix (Fin 2) (Fin 2) ℝ) * (M.map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
      (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * (M.map Int.cast)ᵀ).trace : ℝ))

private lemma gl2TwoSidedExp_conj_gl2Z (gTilde g : GL (Fin 2) ℝ) (γ₀ : GL (Fin 2) ℤ)
    (t : Mat2StarRepIndex) :
    gl2TwoSidedExp gTilde (g * (gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ)) (mat2StarRepMat t) =
      gl2TwoSidedExp gTilde g (mat2StarEquivGL2ZProd (γ₀, t)).1 := by
  set A := (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * g
  set B := (gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast
  set M : Matrix (Fin 2) (Fin 2) ℝ := (mat2StarRepMat t).map Int.cast
  have hgγ : (((g * (gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ((g * (gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) :
        GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) = Γᵀ * A * Γ := by
    have hcoe : ((gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Γ := by
      change ((gl2ZToSubgroup γ₀ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Γ
      rw [gl2ZToSubgroup_coe]; rfl
    rw [Units.val_mul, hcoe, Matrix.transpose_mul]; simp only [A, Matrix.mul_assoc]
  have hcast : ((mat2StarEquivGL2ZProd (γ₀, t)).1.map (Int.cast : ℤ → ℝ)) = Γ * M := by
    simpa only [mat2StarEquivGL2ZProd_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      (Int.castRingHom ℝ).mapMatrix.map_mul (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) (mat2StarRepMat t)
  simp only [gl2TwoSidedExp]; congr 3; rw [hgγ, hcast, Matrix.transpose_mul]
  calc (Γᵀ * A * Γ * M * B * Mᵀ).trace
      = (Γᵀ * (A * Γ * M * B * Mᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * Γ * M * B * Mᵀ) * Γᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (A * (Γ * M) * B * (Mᵀ * Γᵀ)).trace := by simp only [Matrix.mul_assoc]

/-- The global $\mathrm{GL}_2$ Hecke--Baxter integral kernel $\widehat{Q}_s^{\mathrm{GL}_2}$. -/
def gl2GlobalKernel (s : ℂ) (gTilde g : GL (Fin 2) ℝ) : ℂ :=
  ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
    ∑' t : Mat2StarRepIndex, Complex.exp (-(Real.pi : ℂ) *
      (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mat2StarRepMat t).map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
          (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ))

/-- Defining equation for `gl2GlobalKernel`. -/
theorem gl2GlobalKernel_def (s : ℂ) (gTilde g : GL (Fin 2) ℝ) : gl2GlobalKernel s gTilde g =
    ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
      ∑' t : Mat2StarRepIndex, Complex.exp (-(Real.pi : ℂ) *
        (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
          ((mat2StarRepMat t).map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
            (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
          ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ)) := by rw [gl2GlobalKernel]

/-- Absolute convergence of the representative sum in `gl2GlobalKernel`. -/
theorem summable_gl2GlobalKernel_term (gTilde g : GL (Fin 2) ℝ) :
    Summable fun t : Mat2StarRepIndex ↦ Complex.exp (-(Real.pi : ℂ) *
      (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mat2StarRepMat t).map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
          (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ)) :=
  (summable_gl2ThetaHat_term (posDef_transpose_mul_self_gl g)
    (posDef_self_mul_transpose_gl gTilde)).comp_injective mat2StarRepMat_injective

/-- Decomposition of `gl2GlobalKernel` into shifted Archimedean kernels `gl2ArchKernel`. -/
theorem gl2GlobalKernel_eq_tsum_gl2ArchKernel (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    gl2GlobalKernel s gTilde g = ∑' t : Mat2StarRepIndex,
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
        gl2ArchKernel s (g * mat2StarRepGL t * gTilde) := by
  rw [gl2GlobalKernel_def, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
  set n : ℕ := t.1.1 * t.1.2.2
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_pos t.2.1 t.2.2.1).ne'
  have hdet : |((g * mat2StarRepGL t * gTilde : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
      |(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| * (n : ℝ) := by
    simp only [Units.val_mul, Matrix.det_mul, abs_mul, mat2StarRepGL_det_abs]
    change _ * ((n : ℕ) : ℝ) * _ = _; ring
  have hpow : (n : ℂ) ^ (-(s + 1 / 2)) * ((|((g * mat2StarRepGL t * gTilde : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) =
      ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) := by
    rw [hdet, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, ← mul_assoc, mul_comm ((n : ℂ) ^ (-(s + 1 / 2))), mul_assoc,
      ← Complex.cpow_add _ _ hn_ne, neg_add_cancel, Complex.cpow_zero, mul_one]
  have hexp : gl2TwoSidedExp gTilde g (mat2StarRepMat t) =
      (Real.exp (-Real.pi * (((g * mat2StarRepGL t * gTilde : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ((g * mat2StarRepGL t * gTilde : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ) := by
    rw [gl2TwoSidedExp, Complex.ofReal_exp, ← mat2StarRepGL_coe t, trace_gram_sandwich _ _ _]
    simp only [Units.val_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  change _ * gl2TwoSidedExp gTilde g (mat2StarRepMat t) = _
  rw [gl2ArchKernel_def, hexp, ← mul_assoc, hpow]

/-- The $\mathrm{GL}_2(\mathbb{Z})$-automorphized global kernel $\tilde{Q}_s^{\mathrm{GL}_2}$. -/
def gl2GlobalTildeKernel (s : ℂ) (gTilde g : GL (Fin 2) ℝ) : ℂ :=
  ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
    ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 }, Complex.exp (-(Real.pi : ℂ) *
      (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) * (α.1.map Int.cast) *
        ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
        (α.1.map Int.cast)ᵀ).trace : ℝ))

/-- Defining equation for `gl2GlobalTildeKernel`. -/
theorem gl2GlobalTildeKernel_def (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    gl2GlobalTildeKernel s gTilde g =
      ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
        ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 }, Complex.exp (-(Real.pi : ℂ) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
            (α.1.map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
              (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
            (α.1.map Int.cast)ᵀ).trace : ℝ)) := by rw [gl2GlobalTildeKernel]

/-- Summing `gl2GlobalKernel s gTilde (g * γ)` over `γ : gl2ZSubgroup` unfolds to
`gl2GlobalTildeKernel s gTilde g`. -/
theorem tsum_gl2ZSubgroup_gl2GlobalKernel (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    ∑' γ : gl2ZSubgroup, gl2GlobalKernel s gTilde (g * γ) = gl2GlobalTildeKernel s gTilde g := by
  have hsum_all : Summable fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } ↦
      gl2TwoSidedExp gTilde g α.1 :=
    (summable_gl2ThetaHat_term (posDef_transpose_mul_self_gl g)
      (posDef_self_mul_transpose_gl gTilde)).subtype _
  have hdet_γ : ∀ γ : gl2ZSubgroup,
      |(gTilde * (g * (γ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
        |(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| := fun γ ↦ by
    rw [Units.val_mul, ← Matrix.mul_assoc, Matrix.det_mul, abs_mul, gl2ZSubgroup_det_abs, mul_one]
  simp_rw [gl2GlobalKernel_def, hdet_γ]; rw [tsum_mul_left, gl2GlobalTildeKernel_def]; congr 1
  have hsum_prod : Summable fun p : GL (Fin 2) ℤ × Mat2StarRepIndex ↦
      gl2TwoSidedExp gTilde g (mat2StarEquivGL2ZProd p).1 :=
    mat2StarEquivGL2ZProd.summable_iff.mpr hsum_all
  change _ = ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 }, gl2TwoSidedExp gTilde g α.1
  rw [← mat2StarEquivGL2ZProd.tsum_eq, hsum_prod.tsum_prod, ← gl2ZToSubgroup.toEquiv.tsum_eq]
  exact tsum_congr fun γ₀ ↦ tsum_congr fun t ↦ gl2TwoSidedExp_conj_gl2Z gTilde g γ₀ t

/-- Right `gl2ZSubgroup`-invariance of `gl2GlobalTildeKernel` in the integration variable `g`. -/
theorem gl2GlobalTildeKernel_mul_gl2ZSubgroup (s : ℂ) (gTilde g : GL (Fin 2) ℝ)
    (γ : gl2ZSubgroup) :
    gl2GlobalTildeKernel s gTilde (g * γ) = gl2GlobalTildeKernel s gTilde g := by
  rw [← tsum_gl2ZSubgroup_gl2GlobalKernel, ← tsum_gl2ZSubgroup_gl2GlobalKernel]
  conv_rhs => rw [← (Equiv.mulLeft γ).tsum_eq]
  exact tsum_congr fun δ ↦ by simp [mul_assoc]

/-- The global $\mathrm{GL}_2$ Hecke--Baxter integral operator $\widehat{Q}_s^{\mathrm{GL}_2}$. -/
@[expose] def gl2GlobalOp (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) : ℂ :=
  ∫ g : GL (Fin 2) ℝ, gl2GlobalKernel s gTilde g * Φ g⁻¹ ∂gl2Haar

/-- Function-level defining equation for `gl2GlobalOp`. -/
theorem gl2GlobalOp_def (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ) : gl2GlobalOp s Φ =
    fun gTilde ↦ ∫ g : GL (Fin 2) ℝ, gl2GlobalKernel s gTilde g * Φ g⁻¹ ∂gl2Haar := rfl

/-- Pointwise evaluation of `gl2GlobalOp`. -/
@[simp] theorem gl2GlobalOp_apply (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) :
    gl2GlobalOp s Φ gTilde = ∫ g : GL (Fin 2) ℝ, gl2GlobalKernel s gTilde g * Φ g⁻¹ ∂gl2Haar := rfl

/-- Quotient integrand $\tilde{Q}_s^{\mathrm{GL}_2}(\tilde{g}, g)\,\Phi(g^{-1})$ on
`GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
def gl2GlobalQuotIntegrand (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    (gTilde : GL (Fin 2) ℝ) : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℂ :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦ gl2GlobalTildeKernel s gTilde g * Φ g⁻¹)
    (fun g₁ g₂ hrel ↦ by
      let γ : gl2ZSubgroup := ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
      have hg₂ : g₂ = g₁ * (γ : GL (Fin 2) ℝ) := by simp [γ]
      obtain ⟨γ₀, hγ₀⟩ := gl2ZToSubgroup.surjective γ
      have hinv : g₂⁻¹ = Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ₀⁻¹ * g₁⁻¹ := by
        rw [hg₂, mul_inv_rev, ← hγ₀, gl2ZToSubgroup_coe, map_inv]
      rw [hg₂, gl2GlobalTildeKernel_mul_gl2ZSubgroup, ← hg₂, hinv, hΦ])

/-- Evaluation of `gl2GlobalQuotIntegrand` on the coset of `g : GL (Fin 2) ℝ`. -/
@[simp] theorem gl2GlobalQuotIntegrand_mk (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    (gTilde g : GL (Fin 2) ℝ) :
    gl2GlobalQuotIntegrand s Φ hΦ gTilde (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) =
      gl2GlobalTildeKernel s gTilde g * Φ g⁻¹ := by rw [gl2GlobalQuotIntegrand]; rfl

private lemma gl2GlobalQuotIntegrand_eq_automorphize (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    (gTilde : GL (Fin 2) ℝ) :
    gl2GlobalQuotIntegrand s Φ hΦ gTilde = QuotientGroup.automorphize (Γ := gl2ZSubgroup)
      (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * Φ g⁻¹) := by
  ext x; induction x using QuotientGroup.induction_on with | H g =>
  rw [gl2GlobalQuotIntegrand_mk, QuotientGroup.automorphize_mk_eq_tsum_mul]
  have hinv : ∀ γ : gl2ZSubgroup, Φ (g * (γ : GL (Fin 2) ℝ))⁻¹ = Φ g⁻¹ := fun γ ↦ by
    obtain ⟨γ₀, rfl⟩ := gl2ZToSubgroup.surjective γ
    rw [mul_inv_rev, gl2ZToSubgroup_coe, ← map_inv, hΦ]
  simp_rw [hinv, tsum_mul_right, tsum_gl2ZSubgroup_gl2GlobalKernel]

/-- Quotient presentation of the global $\mathrm{GL}_2$ Hecke--Baxter operator. -/
@[expose] def gl2GlobalOpQuot (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    (gTilde : GL (Fin 2) ℝ) : ℂ :=
  ∫ x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup, gl2GlobalQuotIntegrand s Φ hΦ gTilde x ∂gl2QuotientHaar

/-- Function-level defining equation for `gl2GlobalOpQuot`. -/
theorem gl2GlobalOpQuot_def (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h) :
    gl2GlobalOpQuot s Φ hΦ = fun gTilde ↦ ∫ x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup,
      gl2GlobalQuotIntegrand s Φ hΦ gTilde x ∂gl2QuotientHaar := rfl

/-- Pointwise evaluation of `gl2GlobalOpQuot`. -/
@[simp] theorem gl2GlobalOpQuot_apply (s : ℂ) (Φ : GL (Fin 2) ℝ → ℂ)
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    (gTilde : GL (Fin 2) ℝ) : gl2GlobalOpQuot s Φ hΦ gTilde = ∫ x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup,
      gl2GlobalQuotIntegrand s Φ hΦ gTilde x ∂gl2QuotientHaar := rfl

/-- Integrability of `gl2GlobalQuotIntegrand` on `gl2QuotientHaar`. -/
theorem integrable_gl2GlobalQuotIntegrand {s : ℂ} {Φ : GL (Fin 2) ℝ → ℂ}
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    {gTilde : GL (Fin 2) ℝ}
    (hf : Integrable (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * Φ g⁻¹) gl2Haar) :
    Integrable (gl2GlobalQuotIntegrand s Φ hΦ gTilde) gl2QuotientHaar := by
  rw [gl2GlobalQuotIntegrand_eq_automorphize, gl2QuotientHaar_def]
  exact QuotientGroup.integrable_automorphize isFundamentalDomain_gl2ZFundDomain hf

/-- Equivalence of `gl2GlobalOpQuot` and `gl2GlobalOp`. -/
theorem gl2GlobalOpQuot_eq_gl2GlobalOp {s : ℂ} {Φ : GL (Fin 2) ℝ → ℂ}
    (hΦ : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      Φ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = Φ h)
    {gTilde : GL (Fin 2) ℝ}
    (hf : Integrable (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * Φ g⁻¹) gl2Haar) :
    gl2GlobalOpQuot s Φ hΦ gTilde = gl2GlobalOp s Φ gTilde := by
  rw [gl2GlobalOpQuot_apply, gl2GlobalQuotIntegrand_eq_automorphize, gl2QuotientHaar_def,
    QuotientGroup.integral_automorphize isFundamentalDomain_gl2ZFundDomain hf, gl2GlobalOp_apply]

/-! ### 2. Global Eisenstein eigenfunction identity and completed $\mathrm{GL}_2$ zeta value -/

private lemma row_sq_pos_of_isPrimitiveRep (h : GL (Fin 2) ℝ)
    (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    0 < ((p.1.2 : ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          (p.1.1 : ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
        ((p.1.2 : ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
          (p.1.1 : ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 := by
  by_contra hle; set M := (h : Matrix (Fin 2) (Fin 2) ℝ)
  set u : ℝ := (p.1.2 : ℝ) * M 0 0 + (p.1.1 : ℝ) * M 1 0
  set v : ℝ := (p.1.2 : ℝ) * M 0 1 + (p.1.1 : ℝ) * M 1 1
  have h1 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have h2 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [M, Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero h
  have hn0 : p.1.2 = 0 := Int.cast_eq_zero.mp <| mul_right_cancel₀ hdet <| by
    linear_combination M 1 1 * h1 - M 1 0 * h2
  have hm0 : p.1.1 = 0 := Int.cast_eq_zero.mp <| mul_right_cancel₀ hdet <| by
    linear_combination M 0 0 * h2 - M 0 1 * h1
  have hgcd := p.2.1; rw [hm0, hn0] at hgcd; simp at hgcd

private lemma gl2EisensteinTerm_imag_eq_norm (γ₁ γ₂ : ℂ) (h : GL (Fin 2) ℝ)
    (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    gl2EisensteinTerm (Complex.I * (γ₁.im : ℂ)) (Complex.I * (γ₂.im : ℂ)) h p.1.2 p.1.1 =
      ((‖gl2EisensteinTerm γ₁ γ₂ h p.1.2 p.1.1‖ : ℝ) : ℂ) := by
  have hD := abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero h)
  have hQ := row_sq_pos_of_isPrimitiveRep h p
  have he1 : Complex.I * (Complex.I * (γ₂.im : ℂ)) + 1 / 2 =
      (((Complex.I * γ₂ + 1 / 2).re : ℝ) : ℂ) := by
    simp [Complex.add_re, Complex.mul_re]; linear_combination (γ₂.im : ℂ) * Complex.I_sq
  have he2 : (Complex.I * (Complex.I * (γ₁.im : ℂ) - Complex.I * (γ₂.im : ℂ)) - 1) / 2 =
      ((((Complex.I * (γ₁ - γ₂) - 1) / 2).re : ℝ) : ℂ) := by
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.one_re, Complex.sub_im]
    push_cast; linear_combination ((γ₁.im : ℂ) - (γ₂.im : ℂ)) * Complex.I_sq / 2
  rw [gl2EisensteinTerm_def, gl2EisensteinTerm_def, he1, he2, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hD, Complex.norm_cpow_eq_rpow_re_of_pos hQ,
    Complex.ofReal_mul, Complex.ofReal_cpow hD.le, Complex.ofReal_cpow hQ.le]

private lemma norm_gl2Eisenstein_le_imag_re {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (h : GL (Fin 2) ℝ) : ‖gl2Eisenstein γ₁ γ₂ h‖ ≤
      (gl2Eisenstein (Complex.I * (γ₁.im : ℂ)) (Complex.I * (γ₂.im : ℂ)) h).re := by
  calc ‖gl2Eisenstein γ₁ γ₂ h‖
      ≤ ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
          ‖gl2EisensteinTerm γ₁ γ₂ h p.1.2 p.1.1‖ := by
        rw [gl2Eisenstein_def]
        exact norm_tsum_le_tsum_norm (summable_gl2EisensteinTerm γ₁ γ₂ hγ h).norm
    _ = (gl2Eisenstein (Complex.I * (γ₁.im : ℂ)) (Complex.I * (γ₂.im : ℂ)) h).re := by
        rw [gl2Eisenstein_def]; simp_rw [gl2EisensteinTerm_imag_eq_norm]
        rw [← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma gl2ArchKernel_ofReal_eq_norm (s : ℂ) (g : GL (Fin 2) ℝ) :
    gl2ArchKernel (s.re : ℂ) g = ((‖gl2ArchKernel s g‖ : ℝ) : ℂ) := by
  have hD := abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)
  rw [gl2ArchKernel_def, gl2ArchKernel_def, show (s.re : ℂ) + 1 / 2 = (((s + 1 / 2).re : ℝ) : ℂ)
      by simp, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_mul, Complex.ofReal_cpow hD.le]

private def globalEisensteinTerm (s γ₁ γ₂ : ℂ) (gTilde : GL (Fin 2) ℝ)
    (t : Mat2StarRepIndex) (g : GL (Fin 2) ℝ) : ℂ :=
  ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
    gl2ArchKernel s (g * mat2StarRepGL t * gTilde) * gl2Eisenstein γ₁ γ₂ g⁻¹

private lemma integrable_and_integral_globalEisensteinTerm {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 0 < (s - Complex.I * γ₁).re)
    (h₂ : 0 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) (t : Mat2StarRepIndex) :
    Integrable (globalEisensteinTerm s γ₁ γ₂ gTilde t) gl2Haar ∧
      (∫ g : GL (Fin 2) ℝ, globalEisensteinTerm s γ₁ γ₂ gTilde t g ∂gl2Haar =
        ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
          gl2ArchOp s (gl2Eisenstein γ₁ γ₂) (mat2StarRepGL t * gTilde)) ∧
      (∫ g : GL (Fin 2) ℝ, ‖globalEisensteinTerm s γ₁ γ₂ gTilde t g‖ ∂gl2Haar =
        ‖((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))‖ * ∫ g' : GL (Fin 2) ℝ,
          ‖gl2ArchKernel s g' * gl2Eisenstein γ₁ γ₂ (mat2StarRepGL t * gTilde * (g')⁻¹)‖
            ∂gl2Haar) := by
  set c : GL (Fin 2) ℝ := mat2StarRepGL t * gTilde
  let F : GL (Fin 2) ℝ → ℂ := fun g' ↦ ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
    (gl2ArchKernel s g' * gl2Eisenstein γ₁ γ₂ (c * (g')⁻¹))
  have hcomp : globalEisensteinTerm s γ₁ γ₂ gTilde t = fun g ↦ F (g * c) := by
    ext g; dsimp [globalEisensteinTerm, F, c]; simp [mul_assoc, mul_inv_rev]
  have hmp := measurePreserving_mul_right gl2Haar c
  have hF_int : Integrable F gl2Haar := (integrable_gl2ArchOp_gl2Eisenstein hγ h₁ h₂ c).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp]
    exact (hmp.integrable_comp_emb (Homeomorph.mulRight c).measurableEmbedding).mpr hF_int
  · rw [hcomp]; exact (hmp.integral_comp' (f := (Homeomorph.mulRight c).toMeasurableEquiv) F).trans
      (by simp [F, integral_const_mul, ← gl2ArchOp_def])
  · rw [hcomp]; exact (hmp.integral_comp' (f := (Homeomorph.mulRight c).toMeasurableEquiv)
      (fun x ↦ ‖F x‖)).trans (by simp [F, integral_const_mul])

private lemma summable_integral_norm_globalEisensteinTerm {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) :
    Summable fun t : Mat2StarRepIndex ↦
      ∫ g : GL (Fin 2) ℝ, ‖globalEisensteinTerm s γ₁ γ₂ gTilde t g‖ ∂gl2Haar := by
  set s₀ : ℂ := (s.re : ℂ); set γ₁₀ : ℂ := Complex.I * (γ₁.im : ℂ)
  set γ₂₀ : ℂ := Complex.I * (γ₂.im : ℂ)
  have hγ₀ : 1 < (γ₁₀ - γ₂₀).im := by simpa [γ₁₀, γ₂₀] using hγ
  have h₁₀ : 1 < (s₀ - Complex.I * γ₁₀).re := by simpa [s₀, γ₁₀] using h₁
  have h₂₀ : 1 < (s₀ - Complex.I * γ₂₀).re := by simpa [s₀, γ₂₀] using h₂
  have hmaj : Summable fun t : Mat2StarRepIndex ↦ ‖gl2ArchLFactor s₀ γ₁₀ γ₂₀‖ *
      ‖((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s₀ + 1 / 2)) *
        gl2Eisenstein γ₁₀ γ₂₀ (mat2StarRepGL t * gTilde)‖ :=
    ((summable_gl2DiscreteOp_gl2Eisenstein hγ₀ h₁₀ h₂₀ gTilde).norm).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  rw [(integrable_and_integral_globalEisensteinTerm hγ (by linarith) (by linarith) gTilde t).2.2]
  set c : GL (Fin 2) ℝ := mat2StarRepGL t * gTilde
  have hpow_eq : ‖((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2))‖ =
      ‖((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s₀ + 1 / 2))‖ := by
    have hpos := mul_pos t.2.1 t.2.2.1
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.norm_natCast_cpow_of_pos hpos]; simp [s₀]
  have hint0 := integrable_gl2ArchOp_gl2Eisenstein hγ₀ (by linarith) (by linarith) c
  have hint_le : (∫ g' : GL (Fin 2) ℝ,
      ‖gl2ArchKernel s g' * gl2Eisenstein γ₁ γ₂ (c * (g')⁻¹)‖ ∂gl2Haar) ≤
      ‖gl2ArchLFactor s₀ γ₁₀ γ₂₀‖ * ‖gl2Eisenstein γ₁₀ γ₂₀ c‖ := by
    calc (∫ g' : GL (Fin 2) ℝ, ‖gl2ArchKernel s g' * gl2Eisenstein γ₁ γ₂ (c * (g')⁻¹)‖ ∂gl2Haar)
        ≤ ∫ g' : GL (Fin 2) ℝ,
            (gl2ArchKernel s₀ g' * gl2Eisenstein γ₁₀ γ₂₀ (c * (g')⁻¹)).re ∂gl2Haar :=
          integral_mono (integrable_gl2ArchOp_gl2Eisenstein hγ (by linarith) (by linarith) c).norm
            (Complex.reCLM.integrable_comp hint0) fun g' ↦ by
              rw [norm_mul, gl2ArchKernel_ofReal_eq_norm s g', Complex.re_ofReal_mul]
              exact mul_le_mul_of_nonneg_left (norm_gl2Eisenstein_le_imag_re hγ _) (norm_nonneg _)
      _ = (gl2ArchOp s₀ (gl2Eisenstein γ₁₀ γ₂₀) c).re := by
          rw [gl2ArchOp_def]; exact Complex.reCLM.integral_comp_comm hint0
      _ ≤ ‖gl2ArchOp s₀ (gl2Eisenstein γ₁₀ γ₂₀) c‖ := Complex.re_le_norm _
      _ = ‖gl2ArchLFactor s₀ γ₁₀ γ₂₀‖ * ‖gl2Eisenstein γ₁₀ γ₂₀ c‖ := by
          rw [gl2ArchOp_gl2Eisenstein hγ₀ (by linarith) (by linarith) c, norm_mul]
  rw [hpow_eq, norm_mul]
  exact (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)).trans_eq (by ring)

/-- Integrability of `g ↦ gl2GlobalKernel s gTilde g * gl2Eisenstein γ₁ γ₂ g⁻¹` on `gl2Haar`. -/
theorem integrable_gl2GlobalOp_gl2Eisenstein {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) : Integrable
      (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * gl2Eisenstein γ₁ γ₂ g⁻¹) gl2Haar := by
  have hterm_int : ∀ t : Mat2StarRepIndex,
      Integrable (globalEisensteinTerm s γ₁ γ₂ gTilde t) gl2Haar := fun t ↦
    (integrable_and_integral_globalEisensteinTerm hγ (by linarith) (by linarith) gTilde t).1
  have htsum_eq : (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * gl2Eisenstein γ₁ γ₂ g⁻¹) =
      fun g : GL (Fin 2) ℝ ↦ ∑' t : Mat2StarRepIndex, globalEisensteinTerm s γ₁ γ₂ gTilde t g :=
    funext fun g ↦ by rw [gl2GlobalKernel_eq_tsum_gl2ArchKernel, ← tsum_mul_right]; rfl
  rw [htsum_eq]; refine ⟨AEStronglyMeasurable.tsum fun t ↦ (hterm_int t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]; refine lt_of_le_of_lt (lintegral_mono fun _ ↦
    eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum fun t ↦ (hterm_int t).aestronglyMeasurable.eNorm]
  simp_rw [← ofReal_norm, fun t ↦ (ofReal_integral_eq_lintegral_ofReal (hterm_int t).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _)).symm]
  exact (summable_integral_norm_globalEisensteinTerm hγ h₁ h₂ gTilde).tsum_ofReal_lt_top

/-- Factorization of `gl2GlobalOp` on `gl2Eisenstein` as `gl2DiscreteOp s ∘ gl2ArchOp s`. -/
theorem gl2GlobalOp_gl2Eisenstein_eq_discrete_arch {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) :
    gl2GlobalOp s (gl2Eisenstein γ₁ γ₂) gTilde =
      gl2DiscreteOp s (gl2ArchOp s (gl2Eisenstein γ₁ γ₂)) gTilde := by
  have hinfo := fun t ↦ integrable_and_integral_globalEisensteinTerm hγ
    (by linarith : 0 < (s - Complex.I * γ₁).re) (by linarith : 0 < (s - Complex.I * γ₂).re) gTilde t
  have htsum_eq : (fun g : GL (Fin 2) ℝ ↦ gl2GlobalKernel s gTilde g * gl2Eisenstein γ₁ γ₂ g⁻¹) =
      fun g : GL (Fin 2) ℝ ↦ ∑' t : Mat2StarRepIndex, globalEisensteinTerm s γ₁ γ₂ gTilde t g :=
    funext fun g ↦ by rw [gl2GlobalKernel_eq_tsum_gl2ArchKernel, ← tsum_mul_right]; rfl
  rw [gl2GlobalOp_apply, htsum_eq, ← integral_tsum_of_summable_integral_norm (fun t ↦ (hinfo t).1)
    (summable_integral_norm_globalEisensteinTerm hγ h₁ h₂ gTilde), gl2DiscreteOp_apply]
  exact tsum_congr fun t ↦ (hinfo t).2.1

/-- Global eigenfunction identity on $\mathrm{GL}_2(\mathbb{R})$ with eigenvalue
`gl2CompletedZeta s γ₁ γ₂`. -/
theorem gl2GlobalOp_gl2Eisenstein {s γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (h₁ : 1 < (s - Complex.I * γ₁).re) (h₂ : 1 < (s - Complex.I * γ₂).re)
    (gTilde : GL (Fin 2) ℝ) : gl2GlobalOp s (gl2Eisenstein γ₁ γ₂) gTilde =
      gl2CompletedZeta s γ₁ γ₂ * gl2Eisenstein γ₁ γ₂ gTilde := by
  rw [gl2GlobalOp_gl2Eisenstein_eq_discrete_arch hγ h₁ h₂ gTilde]
  have harch : gl2ArchOp s (gl2Eisenstein γ₁ γ₂) =
      fun h ↦ gl2ArchLFactor s γ₁ γ₂ * gl2Eisenstein γ₁ γ₂ h :=
    funext (gl2ArchOp_gl2Eisenstein hγ (by linarith) (by linarith))
  rw [harch, gl2DiscreteOp_apply]
  simp_rw [← mul_assoc, mul_comm _ (gl2ArchLFactor s γ₁ γ₂), mul_assoc]
  rw [tsum_mul_left, ← gl2DiscreteOp_apply, gl2DiscreteOp_gl2Eisenstein hγ h₁ h₂ gTilde,
    ← mul_assoc, gl2ZetaGamma_def,
    ← gl2CompletedZeta_eq_mul_riemannZeta_of_re_pos (by linarith) (by linarith)]

/-- Quotient form of the global eigenfunction identity. -/
theorem gl2GlobalOpQuot_gl2Eisenstein {s γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (h₁ : 1 < (s - Complex.I * γ₁).re) (h₂ : 1 < (s - Complex.I * γ₂).re)
    (gTilde : GL (Fin 2) ℝ) :
    gl2GlobalOpQuot s (gl2Eisenstein γ₁ γ₂) (gl2Eisenstein_gl2Z_mul γ₁ γ₂) gTilde =
      gl2CompletedZeta s γ₁ γ₂ * gl2Eisenstein γ₁ γ₂ gTilde := by
  rw [gl2GlobalOpQuot_eq_gl2GlobalOp (gl2Eisenstein_gl2Z_mul γ₁ γ₂)
    (integrable_gl2GlobalOp_gl2Eisenstein hγ h₁ h₂ gTilde), gl2GlobalOp_gl2Eisenstein hγ h₁ h₂]

/-- Non-vacuity witness at `(s, γ₁, γ₂, gTilde) = (3, 2 * I, 0, 1)`. -/
theorem gl2GlobalOp_gl2Eisenstein_three_twoI_zero_ne_zero :
    1 < ((2 * Complex.I : ℂ) - 0).im ∧ 1 < ((3 : ℂ) - Complex.I * (2 * Complex.I)).re ∧
      1 < ((3 : ℂ) - Complex.I * 0).re ∧
      gl2GlobalOp 3 (gl2Eisenstein (2 * Complex.I) 0) 1 ≠ 0 := by
  obtain ⟨hγ, h₁, h₂, hdisc_ne⟩ := gl2DiscreteOp_gl2Eisenstein_three_twoI_zero_ne_zero
  refine ⟨hγ, h₁, h₂, ?_⟩
  rw [gl2GlobalOp_gl2Eisenstein hγ h₁ h₂ 1,
    gl2CompletedZeta_eq_mul_riemannZeta_of_re_pos (by linarith) (by linarith),
    ← gl2ZetaGamma_def, mul_assoc, ← gl2DiscreteOp_gl2Eisenstein hγ h₁ h₂ 1, gl2ArchLFactor_def]
  exact mul_ne_zero (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
    (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))) hdisc_ne

/-! ### 3. Two-sided theta kernel functional equation and congruence-semigroup limit -/

/-- Full $\mathrm{Mat}_2(\mathbb{Z})$ two-sided global kernel. -/
def gl2FullKernel (s : ℂ) (gTilde g : GL (Fin 2) ℝ) : ℂ :=
  ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
    gl2ThetaHat ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))
      ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)

/-- Defining equation for `gl2FullKernel`. -/
theorem gl2FullKernel_def (s : ℂ) (gTilde g : GL (Fin 2) ℝ) : gl2FullKernel s gTilde g =
    ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
      gl2ThetaHat ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))
        ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
  rw [gl2FullKernel]

private lemma gramInvGL_self_mul_transpose (g : GL (Fin 2) ℝ) :
    (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ) * (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)⁻¹ := by
  symm; apply Matrix.inv_eq_left_inv
  rw [gramInvGL_coe, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ),
    Units.inv_mul, Matrix.one_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Functional equation for `gl2FullKernel` under $s \mapsto 1 - s$ and the Gram involution. -/
theorem gl2FullKernel_functional_equation (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    gl2FullKernel (1 - s) (gramInvGL gTilde) (gramInvGL g) = gl2FullKernel s gTilde g := by
  set A := (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)
  set B := (gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  set D : ℝ := |(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det|
  have hD_pos : 0 < D := abs_pos.mpr <| by
    rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero gTilde)
      (Matrix.GeneralLinearGroup.det_ne_zero g)
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hAB_det : A.det * B.det = D ^ 2 := by
    simp only [A, B, D, Matrix.det_mul, Matrix.det_transpose, sq_abs]; ring
  have htheta : gl2ThetaHat A⁻¹ B⁻¹ = ((D : ℂ) ^ (2 : ℂ)) * gl2ThetaHat A B := by
    have hinv :=
      gl2ThetaHat_inv (posDef_transpose_mul_self_gl g) (posDef_self_mul_transpose_gl gTilde)
    rw [hAB_det] at hinv
    have h1 : ((D ^ 2 : ℝ) : ℂ) * gl2ThetaHat A B = gl2ThetaHat A⁻¹ B⁻¹ := by
      rw [hinv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hD_pos).ne'), one_mul]
    rw [← h1, Complex.ofReal_pow, ← Complex.cpow_natCast]; rfl
  have hdet_inv : |(gramInvGL gTilde * gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ).det| = D⁻¹ := by
    simp only [D, Matrix.det_mul, gramInvGL_det, abs_mul, abs_inv, mul_inv]
  rw [gl2FullKernel_def, gl2FullKernel_def, hdet_inv, gramInvGL_transpose_mul_self,
    gramInvGL_self_mul_transpose, htheta, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hD_pos.le, ← Complex.cpow_neg, ← mul_assoc,
    ← Complex.cpow_add _ _ hD_ne]; congr 2; ring

/-- The level-`N` congruence matrix semigroup $\Gamma(N) = I_2 + N\,\mathrm{Mat}_2(\mathbb{Z})$. -/
def congruenceMatSemigroup (N : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  { γ | ∃ M : Matrix (Fin 2) (Fin 2) ℤ, γ = 1 + (N : ℤ) • M }

/-- Defining equation for `congruenceMatSemigroup`. -/
theorem congruenceMatSemigroup_def (N : ℕ) : congruenceMatSemigroup N =
    { γ | ∃ M : Matrix (Fin 2) (Fin 2) ℤ, γ = 1 + (N : ℤ) • M } := by rw [congruenceMatSemigroup]

/-- Membership characterization for `congruenceMatSemigroup N`. -/
@[simp] theorem mem_congruenceMatSemigroup_iff (N : ℕ) (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    γ ∈ congruenceMatSemigroup N ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, γ = 1 + (N : ℤ) • M := by
  rw [congruenceMatSemigroup]; rfl

/-- The identity matrix belongs to `congruenceMatSemigroup N` for every `N`. -/
theorem one_mem_congruenceMatSemigroup (N : ℕ) :
    (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ congruenceMatSemigroup N := ⟨0, by simp⟩

/-- Multiplicative closure of `congruenceMatSemigroup N`. -/
theorem mul_mem_congruenceMatSemigroup {N : ℕ} {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : γ₁ ∈ congruenceMatSemigroup N) (h₂ : γ₂ ∈ congruenceMatSemigroup N) :
    γ₁ * γ₂ ∈ congruenceMatSemigroup N := by
  rcases h₁ with ⟨M₁, rfl⟩; rcases h₂ with ⟨M₂, rfl⟩
  exact ⟨M₁ + M₂ + (N : ℤ) • (M₁ * M₂), by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, add_assoc]⟩

/-- For `2 ≤ N`, every matrix in `congruenceMatSemigroup N` is nonsingular (`γ.det ≠ 0`). -/
theorem det_ne_zero_of_mem_congruenceMatSemigroup {N : ℕ} (hN : 2 ≤ N)
    {γ : Matrix (Fin 2) (Fin 2) ℤ} (hγ : γ ∈ congruenceMatSemigroup N) : γ.det ≠ 0 := by
  rcases hγ with ⟨M, rfl⟩; intro h0; rw [Matrix.det_fin_two] at h0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
    zero_add] at h0
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
    ⟨-(M 0 0 + M 1 1 + (N : ℤ) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)), by linear_combination h0⟩
  omega

/-- Erratum counterexample: for `1 ≤ N`, `(1 + N) • 1 ∈ congruenceMatSemigroup N` is non-unit. -/
theorem not_congruenceMatSemigroup_subset_isUnit {N : ℕ} (hN : 1 ≤ N) :
    ∃ γ ∈ congruenceMatSemigroup N, ¬ IsUnit γ.det := by
  refine ⟨1 + (N : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ), ⟨1, rfl⟩, fun hu ↦ ?_⟩
  have hdet : (1 + (N : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = (1 + (N : ℤ)) ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, mul_one, mul_zero, zero_add]; ring
  rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> rw [hdet] at *
  · have : (2 : ℤ) ≤ 1 + (N : ℤ) := by omega
    nlinarith
  · nlinarith [sq_nonneg (1 + (N : ℤ))]

/-- Level-`N` congruence-semigroup global Hecke--Baxter kernel. -/
def gl2CongruenceKernel (s : ℂ) (N : ℕ) (gTilde g : GL (Fin 2) ℝ) : ℂ :=
  ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
    ∑' M : Matrix (Fin 2) (Fin 2) ℤ, Complex.exp (-(Real.pi : ℂ) *
      (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 + (N : ℤ) • M).map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
          (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * ((1 + (N : ℤ) • M).map Int.cast)ᵀ).trace : ℝ))

/-- Defining equation for `gl2CongruenceKernel`. -/
theorem gl2CongruenceKernel_def (s : ℂ) (N : ℕ) (gTilde g : GL (Fin 2) ℝ) :
    gl2CongruenceKernel s N gTilde g =
      ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
        ∑' M : Matrix (Fin 2) (Fin 2) ℤ, Complex.exp (-(Real.pi : ℂ) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) *
            ((1 + (N : ℤ) • M).map Int.cast) * ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) *
              (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
            ((1 + (N : ℤ) • M).map Int.cast)ᵀ).trace : ℝ)) := by rw [gl2CongruenceKernel]

/-- At level `N = 1`, `gl2CongruenceKernel` coincides with `gl2FullKernel`. -/
@[simp] theorem gl2CongruenceKernel_one (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    gl2CongruenceKernel s 1 gTilde g = gl2FullKernel s gTilde g := by
  rw [gl2CongruenceKernel_def, gl2FullKernel_def, gl2ThetaHat_def]
  congr 1; simp only [Nat.cast_one, one_smul]
  exact (Equiv.addLeft (1 : Matrix (Fin 2) (Fin 2) ℤ)).tsum_eq fun α ↦ gl2TwoSidedExp gTilde g α

private lemma frob_trace_mul_le (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ((P * Q)ᵀ * (P * Q)).trace ≤ (Pᵀ * P).trace * (Qᵀ * Q).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Fin.isValue]
  nlinarith [sq_nonneg (P 0 0 * Q 1 0 - P 0 1 * Q 0 0), sq_nonneg (P 0 0 * Q 1 1 - P 0 1 * Q 0 1),
    sq_nonneg (P 1 0 * Q 1 0 - P 1 1 * Q 0 0), sq_nonneg (P 1 0 * Q 1 1 - P 1 1 * Q 0 1)]

private lemma frob_trace_pos_gl (h : GL (Fin 2) ℝ) :
    0 < ((h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (h : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  by_contra hle; set M := (h : Matrix (Fin 2) (Fin 2) ℝ)
  have htr : (Mᵀ * M).trace = M 0 0 ^ 2 + M 1 0 ^ 2 + M 0 1 ^ 2 + M 1 1 ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h00 : M 0 0 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  apply Matrix.GeneralLinearGroup.det_ne_zero h
  rw [Matrix.det_fin_two]; change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0; simp [h00, h01]

private lemma sq_le_sq_one_add_nat_mul {N : ℕ} (hN : 2 ≤ N) (n : ℤ) :
    (n : ℝ) ^ 2 ≤ (1 + (N : ℝ) * n) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlow : |(n : ℝ)| ≤ |1 + (N : ℝ) * n| := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hneg' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [abs_of_neg (by linarith), abs_of_nonpos (by nlinarith)]; nlinarith
    · have hpos' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
      rw [abs_of_pos (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith
  rw [← sq_abs (n : ℝ), ← sq_abs (1 + (N : ℝ) * n)]; exact pow_le_pow_left₀ (abs_nonneg _) hlow 2

private lemma congruence_trace_lb (gTilde g : GL (Fin 2) ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℝ, c * (Xᵀ * X).trace ≤
      ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) * X *
        ((gTilde : Matrix (Fin 2) (Fin 2) ℝ) * (gTilde : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
        Xᵀ).trace := by
  set G := (g : Matrix (Fin 2) (Fin 2) ℝ); set GT := (gTilde : Matrix (Fin 2) (Fin 2) ℝ)
  set GI := ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  set GTI := ((gTilde⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  set K : ℝ := (GIᵀ * GI).trace * (GTIᵀ * GTI).trace
  have hK : 0 < K := mul_pos (frob_trace_pos_gl g⁻¹) (frob_trace_pos_gl gTilde⁻¹)
  refine ⟨K⁻¹, inv_pos.mpr hK, fun X ↦ ?_⟩; rw [trace_gram_sandwich G X GT]
  refine (inv_mul_le_iff₀ hK).mpr ?_
  have hX : X = GI * (G * X * GT) * GTI := by
    simp only [G, GT, GI, GTI, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  conv_lhs => rw [hX]
  refine (frob_trace_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (frob_trace_mul_le _ _)
    (frob_trace_pos_gl gTilde⁻¹).le).trans_eq (by dsimp only [K]; ring)

/-- Regularization limit of `gl2CongruenceKernel` as $N \to \infty$. -/
theorem tendsto_gl2CongruenceKernel_atTop (s : ℂ) (gTilde g : GL (Fin 2) ℝ) :
    Tendsto (fun N : ℕ ↦ gl2CongruenceKernel s N gTilde g)
      atTop (nhds (gl2ArchKernel s (g * gTilde))) := by
  set G := (g : Matrix (Fin 2) (Fin 2) ℝ); set GT := (gTilde : Matrix (Fin 2) (Fin 2) ℝ)
  let castR : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun M ↦ M.map Int.cast
  obtain ⟨c, hc_pos, hquad_lb⟩ := congruence_trace_lb gTilde g
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℤ → ℂ := fun N M ↦ gl2TwoSidedExp gTilde g (1 + (N : ℤ) • M)
  let limTerm : Matrix (Fin 2) (Fin 2) ℤ → ℂ := fun M ↦
    if M = 0 then Complex.exp (-(Real.pi : ℂ) * (((G * GT)ᵀ * (G * GT)).trace : ℝ)) else 0
  let bound : Matrix (Fin 2) (Fin 2) ℤ → ℝ := fun M ↦ ‖Complex.exp (-(Real.pi : ℂ) *
    (((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * castR M * (castR M)ᵀ).trace : ℝ))‖
  have hsum_bound : Summable bound := (summable_gl2Theta_term (posDef_smul_one_gl hc_pos)).norm
  have hf_norm : ∀ N M, ‖f N M‖ = Real.exp (-Real.pi *
      (Gᵀ * G * castR (1 + (N : ℤ) • M) * (GT * GTᵀ) * (castR (1 + (N : ℤ) • M))ᵀ).trace) :=
    fun N M ↦ by simp [f, gl2TwoSidedExp, Complex.norm_exp, G, GT, castR]
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ‖f N M‖ ≤ bound M := by
    filter_upwards [eventually_ge_atTop 2] with N hN M
    have hb_eq : bound M = Real.exp (-Real.pi * (c * ((castR M)ᵀ * castR M).trace)) := by
      dsimp only [bound]
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm, Complex.norm_exp]; simp
    rw [hf_norm, hb_eq, Real.exp_le_exp]
    have hentry : ((castR M)ᵀ * castR M).trace ≤
        ((castR (1 + (N : ℤ) • M))ᵀ * castR (1 + (N : ℤ) • M)).trace := by
      simp only [castR, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Fin.sum_univ_two, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        one_ne_zero, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
        zero_add, ← sq]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hN2_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hsq : ∀ x : ℝ, x ^ 2 ≤ ((N : ℝ) * x) ^ 2 := fun x ↦ by
        rw [mul_pow]; nlinarith [mul_nonneg (sub_nonneg.mpr hN2_sq) (sq_nonneg x)]
      linarith [sq_le_sq_one_add_nat_mul hN (M 0 0), sq_le_sq_one_add_nat_mul hN (M 1 1),
        hsq (M 0 1), hsq (M 1 0)]
    have h1 := (mul_le_mul_of_nonneg_left hentry hc_pos.le).trans (hquad_lb _)
    nlinarith [Real.pi_pos]
  have hlim : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      Tendsto (fun N : ℕ ↦ f N M) atTop (nhds (limTerm M)) := fun M ↦ by
    by_cases hM : M = 0
    · subst hM
      have h1map : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
        ext i j; simp [Matrix.one_apply]
      have htr1 : (Gᵀ * G * 1 * (GT * GTᵀ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace =
          ((G * GT)ᵀ * (G * GT)).trace := by rw [trace_gram_sandwich G 1 GT, Matrix.mul_one]
      dsimp only [G, GT] at htr1
      simp only [f, gl2TwoSidedExp, limTerm, ↓reduceIte, smul_zero, add_zero, h1map]
      rw [htr1]; exact tendsto_const_nhds
    · simp only [limTerm, hM, ↓reduceIte]; rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin 2, M i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hM (Matrix.ext hall)
      set a₀ : ℝ := ((1 : Matrix (Fin 2) (Fin 2) ℤ) i₀ j₀ : ℝ)
      have hlin : Tendsto (fun N : ℕ ↦ |a₀ + (N : ℝ) * (M i₀ j₀ : ℝ)|) atTop atTop := by
        refine tendsto_atTop_mono (fun N : ℕ ↦ ?_) ((tendsto_natCast_atTop_atTop.atTop_mul_const
          (abs_pos.mpr (Int.cast_ne_zero.mpr hij))).atTop_add (tendsto_const_nhds (x := -|a₀|)))
        rw [add_comm a₀, ← sub_eq_add_neg, show (N : ℝ) * |(M i₀ j₀ : ℝ)| =
          |(N : ℝ) * (M i₀ j₀ : ℝ)| by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]]
        exact abs_sub_abs_le_abs_add _ _
      have htr_atTop : Tendsto (fun N : ℕ ↦ (Gᵀ * G * castR (1 + (N : ℤ) • M) *
          (GT * GTᵀ) * (castR (1 + (N : ℤ) • M))ᵀ).trace) atTop atTop := by
        refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
          (((tendsto_pow_atTop two_ne_zero).comp hlin).const_mul_atTop hc_pos)
        refine (mul_le_mul_of_nonneg_left ?_ hc_pos.le).trans (hquad_lb _)
        set X := castR (1 + (N : ℤ) • M)
        have hXi : X i₀ j₀ = a₀ + (N : ℝ) * (M i₀ j₀ : ℝ) := by
          simp only [X, castR, a₀, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        dsimp only [Function.comp_def]; rw [sq_abs, ← hXi]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.isValue, ← sq]
        fin_cases i₀ <;> fin_cases j₀ <;> dsimp <;>
          nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 1 0), sq_nonneg (X 0 1), sq_nonneg (X 1 1)]
      simp_rw [hf_norm]; exact Real.tendsto_exp_atBot.comp
        (htr_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have htannery := (tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound).const_mul
    (((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2))
  have hlim_eq : ((|(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
      ∑' M, limTerm M = gl2ArchKernel s (g * gTilde) := by
    simp only [limTerm, tsum_ite_eq, gl2ArchKernel_def]
    have hdet : |((g * gTilde : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
        |(gTilde * g : Matrix (Fin 2) (Fin 2) ℝ).det| := by simp [Matrix.det_mul, mul_comm]
    rw [hdet, Complex.ofReal_exp]; simp [Units.val_mul, G, GT]
  rw [hlim_eq] at htannery; exact htannery.congr fun N ↦ (gl2CongruenceKernel_def s N gTilde g).symm

end HeckeBaxter
end Papers.arxiv_2507_09979
