module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2505_12985.ElectrostaticRGUP
public import Papers.arxiv_2505_12985.HydrogenRadial

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Degenerate $n = 2$ Hydrogen Stark Splitting under RGUP Modifications

Formalizes the degenerate $n = 2$ Stark-effect analysis of
`GS_St.tex` (`arXiv:2505.12985v1`, lines 327–377) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Azimuthal `rotZ` equivariance, `lzOp` eigenvalues, `[L_z, g] = 0`, `[L_z, Δ] = 0`, and the
   $L_z$ selection rule (`GS_St.tex:333-346`).
2. Exact $L^2(\mathbb{R}^3)$ matrix elements and `M`/`P` missing-`1/(2m_e)` erratum
   (`GS_St.tex:350-355`).
3. `4 × 4` `starkN2Matrix`, exact `charpoly` splitting, spectrum/eigenvectors, formal disproof of
   `Δ' = 0` and `Δ'' = -4β(mc)²P`, `O(β²)` match of Eq. (375), `β → 0` limit, and witness
   (`GS_St.tex:358-377`).
-/

public section
noncomputable section
namespace Papers.arxiv_2505_12985

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Matrix Polynomial Topology
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Azimuthal Rotation, $L_z$ Commutation, and Selection Rule -/

/-- Azimuthal rotation by `θ` in the `(x 0, x 1)`-plane fixing `x 2` on `E3`. -/
def rotZ (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv x := by ext i; fin_cases i <;> dsimp <;>
    first | linear_combination x 0 * Real.cos_sq_add_sin_sq θ
          | linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  right_inv x := by ext i; fin_cases i <;> dsimp <;>
    first | linear_combination x 0 * Real.cos_sq_add_sin_sq θ
          | linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 + (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 +
      x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
theorem rotZ_def (θ : ℝ) : (rotZ θ : E3 → E3) = fun x ↦ WithLp.toLp 2 ![Real.cos θ * x 0 -
    Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := by ext x i; rw [rotZ]; rfl
@[simp] theorem rotZ_apply (θ : ℝ) (x : E3) (i : Fin 3) : rotZ θ x i =
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] i := by
  rw [rotZ]; rfl
/-- First coordinate of `rotZ θ x`. -/
theorem rotZ_apply_zero (θ : ℝ) (x : E3) :
    rotZ θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by simp
/-- Second coordinate of `rotZ θ x`. -/
theorem rotZ_apply_one (θ : ℝ) (x : E3) :
    rotZ θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by simp
/-- Third coordinate of `rotZ θ x`, invariant under azimuthal rotation. -/
theorem rotZ_apply_two (θ : ℝ) (x : E3) : rotZ θ x 2 = x 2 := by simp
/-- `rotZ θ` preserves the Euclidean norm on `E3`. -/
theorem norm_rotZ (θ : ℝ) (x : E3) : ‖rotZ θ x‖ = ‖x‖ := (rotZ θ).norm_map x

/-- `psi200` is invariant under `rotZ θ` ($m = 0$). -/
theorem psi200_rotZ (a₀ θ : ℝ) (x : E3) : psi200 a₀ (rotZ θ x) = psi200 a₀ x := by
  simp only [psi200_apply, norm_rotZ]
/-- `psi210` is invariant under `rotZ θ` ($m = 0$). -/
theorem psi210_rotZ (a₀ θ : ℝ) (x : E3) : psi210 a₀ (rotZ θ x) = psi210 a₀ x := by
  simp only [psi210_apply, norm_rotZ, rotZ_apply_two]
/-- `psi21m1` transforms with character $e^{-i\theta}$ under `rotZ θ` ($m = -1$). -/
theorem psi21m1_rotZ (a₀ θ : ℝ) (x : E3) :
    psi21m1 a₀ (rotZ θ x) = Complex.exp (-Complex.I * (θ : ℂ)) * psi21m1 a₀ x := by
  simp only [psi21m1_apply, norm_rotZ, rotZ_apply_zero, rotZ_apply_one]
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast; linear_combination -((↑(Real.sqrt (64 * Real.pi * a₀ ^ 3)))⁻¹ * ↑(x 1) *
    Complex.sin ↑θ * (↑a₀)⁻¹ * Complex.exp (-(↑‖x‖ / (2 * ↑a₀)))) * Complex.I_sq
/-- `psi211` transforms with character $e^{+i\theta}$ under `rotZ θ` ($m = +1$). -/
theorem psi211_rotZ (a₀ θ : ℝ) (x : E3) :
    psi211 a₀ (rotZ θ x) = Complex.exp (Complex.I * (θ : ℂ)) * psi211 a₀ x := by
  simp only [psi211_apply, norm_rotZ, rotZ_apply_zero, rotZ_apply_one]
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  push_cast; linear_combination ((↑(Real.sqrt (64 * Real.pi * a₀ ^ 3)))⁻¹ * ↑(x 1) *
    Complex.sin ↑θ * (↑a₀)⁻¹ * Complex.exp (-(↑‖x‖ / (2 * ↑a₀)))) * Complex.I_sq

private lemma laplacian_const_mul_complex (c : ℂ) (hc : c ≠ 0) (f : E3 → ℂ) :
    Δ (fun y ↦ c * f y) = fun y ↦ c * Δ f y :=
  laplacian_CLE_comp_left (l := {
    toFun := fun z ↦ c * z, invFun := fun z ↦ c⁻¹ * z
    map_add' := fun _ _ ↦ mul_add _ _ _, map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
    left_inv := fun z ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    right_inv := fun z ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id : ℂ ≃L[ℝ] ℂ })

private lemma laplacian_lie_scale (L : E3 ≃ₗᵢ[ℝ] E3) {c : ℂ} (hc : c ≠ 0) {w : E3 → ℂ}
    (hw : ∀ x, w (L x) = c * w x) (x : E3) : Δ w (L x) = c * Δ w x := by
  have hL := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right L w) x
  rw [Function.comp_apply, show w ∘ L = fun y ↦ c * w y from funext hw,
    laplacian_const_mul_complex c hc w] at hL; exact hL.symm

/-- If `v (rotZ θ x) = c * v x` (`c ≠ 0`), then `Δ v` and `Δ (Δ v)` scale by `c`. -/
theorem laplacian_rotZ_equivariant {θ : ℝ} {c : ℂ} (hc : c ≠ 0) {v : E3 → ℂ}
    (hv : ∀ x : E3, v (rotZ θ x) = c * v x) :
    (∀ x : E3, Δ v (rotZ θ x) = c * Δ v x) ∧ (∀ x : E3, Δ (Δ v) (rotZ θ x) = c * Δ (Δ v) x) :=
  ⟨laplacian_lie_scale (rotZ θ) hc hv,
    laplacian_lie_scale (rotZ θ) hc (laplacian_lie_scale (rotZ θ) hc hv)⟩

private lemma integral_eq_zero_of_rotZ_scale {θ : ℝ} {c₁ c₂ : ℂ}
    (hc : starRingEnd ℂ c₁ * c₂ ≠ 1) {u w : E3 → ℂ}
    (hu : ∀ x : E3, u (rotZ θ x) = c₁ * u x) (hw : ∀ x : E3, w (rotZ θ x) = c₂ * w x) :
    ∫ x : E3, starRingEnd ℂ (u x) * w x = 0 := by
  have hcomp := (rotZ θ).measurePreserving.integral_comp' (f := (rotZ θ).toMeasurableEquiv)
    (fun x ↦ starRingEnd ℂ (u x) * w x)
  have hscale : (∫ x : E3, starRingEnd ℂ (u (rotZ θ x)) * w (rotZ θ x)) =
      (starRingEnd ℂ c₁ * c₂) * ∫ x : E3, starRingEnd ℂ (u x) * w x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hu x, hw x, map_mul]; ring)
  have hdiff : (1 - starRingEnd ℂ c₁ * c₂) * ∫ x : E3, starRingEnd ℂ (u x) * w x = 0 := by
    rw [sub_mul, one_mul, ← hscale]; exact sub_eq_zero.mpr hcomp.symm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc.symm)

private lemma conj_exp_mul_exp (m₁ m₂ : ℤ) (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ))) *
      Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)) =
      Complex.exp ((((m₂ - m₁ : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Azimuthal selection rule under a single $\pi / 2$ rotation for $m_1, m_2 \in \{-1, 0, 1\}$. -/
theorem azimuthal_selection_rule_pi_div_two {m₁ m₂ : ℤ}
    (hm1 : m₁ = -1 ∨ m₁ = 0 ∨ m₁ = 1) (hm2 : m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1) (hne : m₁ ≠ m₂)
    {u w : E3 → ℂ} (hu : ∀ x : E3, u (rotZ (Real.pi / 2) x) =
      Complex.exp (Complex.I * (m₁ : ℂ) * (Real.pi / 2 : ℝ)) * u x)
    (hw : ∀ x : E3, w (rotZ (Real.pi / 2) x) =
      Complex.exp (Complex.I * (m₂ : ℂ) * (Real.pi / 2 : ℝ)) * w x) :
    ∫ x : E3, starRingEnd ℂ (u x) * w x = 0 := by
  refine integral_eq_zero_of_rotZ_scale ?_ hu hw
  rw [conj_exp_mul_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro heq; rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
    try exact absurd rfl hne
  all_goals
    simp only [Int.reduceSub, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at heq
    try rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at heq
    norm_num [Complex.ext_iff, Real.cos_pi_div_two, Real.sin_pi_div_two] at heq

/-- General azimuthal selection rule for distinct integer magnetic quantum numbers
$m_1 \neq m_2$. -/
theorem azimuthal_selection_rule {m₁ m₂ : ℤ} (hm : m₁ ≠ m₂) {u w : E3 → ℂ}
    (hu : ∀ θ x, u (rotZ θ x) = Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ)) * u x)
    (hw : ∀ θ x, w (rotZ θ x) = Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)) * w x) :
    ∫ x : E3, starRingEnd ℂ (u x) * w x = 0 := by
  let k : ℤ := m₂ - m₁; let θ : ℝ := Real.pi / ((Int.natAbs k : ℝ) + 1)
  have hθpos : 0 < θ := div_pos Real.pi_pos (by positivity)
  refine integral_eq_zero_of_rotZ_scale ?_ (hu θ) (hw θ)
  rw [conj_exp_mul_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro heq; have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, Complex.one_im, Complex.ofReal_re, zero_add] at him
  have habs : |(k : ℝ) * θ| < Real.pi := by
    rw [abs_mul, abs_of_pos hθpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    dsimp [θ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (k.natAbs : ℝ) + 1)]
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (mul_ne_zero
    (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hm.symm)) hθpos.ne')) habs
  rcases le_or_gt 0 ((k : ℝ) * θ) with h | h
  · rw [abs_of_nonneg h, him] at hsin; exact lt_irrefl 0 hsin
  · rw [abs_of_neg h, Real.sin_neg, him, neg_zero] at hsin; exact lt_irrefl 0 hsin

/-- Operator form of the azimuthal selection rule: for any `rotZ`-equivariant, nonzero-scalar
homogeneous operator `T`, `⟨u, T v⟩ = 0`, `⟨Δ u, Δ v⟩ = 0`, and `⟨u, Δ (Δ v)⟩ = 0` when
$m_1 \neq m_2$. -/
theorem azimuthal_selection_rule_operator {m₁ m₂ : ℤ} (hm : m₁ ≠ m₂)
    (T : (E3 → ℂ) → (E3 → ℂ)) (hT_rot : ∀ θ f x, T (f ∘ rotZ θ) x = T f (rotZ θ x))
    (hT_smul : ∀ (c : ℂ) (f : E3 → ℂ), c ≠ 0 → T (fun y ↦ c * f y) = fun y ↦ c * T f y)
    {u v : E3 → ℂ} (hu : ∀ θ x, u (rotZ θ x) = Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ)) * u x)
    (hv : ∀ θ x, v (rotZ θ x) = Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)) * v x) :
    (∫ x : E3, starRingEnd ℂ (u x) * T v x = 0) ∧
      (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ v x = 0) ∧
      (∫ x : E3, starRingEnd ℂ (u x) * Δ (Δ v) x = 0) :=
  ⟨azimuthal_selection_rule hm hu fun θ x ↦ by
      rw [← hT_rot θ v x, show v ∘ rotZ θ = fun y ↦ _ * v y from funext (hv θ),
        hT_smul _ v (Complex.exp_ne_zero _)],
    azimuthal_selection_rule hm (fun θ ↦ (laplacian_rotZ_equivariant (Complex.exp_ne_zero _)
      (hu θ)).1) (fun θ ↦ (laplacian_rotZ_equivariant (Complex.exp_ne_zero _) (hv θ)).1),
    azimuthal_selection_rule hm hu (fun θ ↦ (laplacian_rotZ_equivariant (Complex.exp_ne_zero _)
      (hv θ)).2)⟩

/-- Differential azimuthal generator $x_0 \partial_1 - x_1 \partial_0 = \frac{i}{\hbar} L_z$. -/
def lzGenerator (f : E3 → ℂ) (x : E3) : ℂ :=
  (x 0 : ℂ) * fderiv ℝ f x (EuclideanSpace.single 1 1) -
    (x 1 : ℂ) * fderiv ℝ f x (EuclideanSpace.single 0 1)
theorem lzGenerator_def (f : E3 → ℂ) : lzGenerator f = fun x : E3 ↦ (x 0 : ℂ) *
    fderiv ℝ f x (EuclideanSpace.single 1 1) - (x 1 : ℂ) *
    fderiv ℝ f x (EuclideanSpace.single 0 1) := by funext x; rw [lzGenerator]
@[simp] theorem lzGenerator_apply (f : E3 → ℂ) (x : E3) : lzGenerator f x =
    (x 0 : ℂ) * fderiv ℝ f x (EuclideanSpace.single 1 1) -
      (x 1 : ℂ) * fderiv ℝ f x (EuclideanSpace.single 0 1) := by rw [lzGenerator]

/-- Azimuthal angular momentum operator $L_z = -i \hbar (x_0 \partial_1 - x_1 \partial_0)$. -/
def lzOp (ħ : ℝ) (f : E3 → ℂ) (x : E3) : ℂ := (-Complex.I * (ħ : ℂ)) * lzGenerator f x
theorem lzOp_def (ħ : ℝ) (f : E3 → ℂ) :
    lzOp ħ f = fun x : E3 ↦ (-Complex.I * (ħ : ℂ)) * lzGenerator f x := by funext x; rw [lzOp]
@[simp] theorem lzOp_apply (ħ : ℝ) (f : E3 → ℂ) (x : E3) :
    lzOp ħ f x = -(Complex.I * (ħ : ℂ) * lzGenerator f x) := by rw [lzOp, neg_mul, neg_mul]

private def azimuthalVecCLM : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun x ↦ (-x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      x 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma lzGenerator_eq_fderiv_azimuthalVec (f : E3 → ℂ) (x : E3) :
    lzGenerator f x = fderiv ℝ f x (azimuthalVecCLM x) := by
  rw [lzGenerator_apply]; change _ = fderiv ℝ f x ((-x 1) • EuclideanSpace.single 0 1 +
    x 0 • EuclideanSpace.single 1 1)
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring

private lemma lzGenerator_eq_deriv_rotZ {f : E3 → ℂ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun θ : ℝ ↦ f (rotZ θ x)) (lzGenerator f x) 0 := by
  have hd0 := ((Real.hasDerivAt_cos 0).mul_const (x 0)).fun_sub
    ((Real.hasDerivAt_sin 0).mul_const (x 1))
  have hd1 := ((Real.hasDerivAt_sin 0).mul_const (x 0)).fun_add
    ((Real.hasDerivAt_cos 0).mul_const (x 1))
  have hrot : HasDerivAt (fun θ : ℝ ↦ rotZ θ x) (azimuthalVecCLM x) 0 := by
    rw [show (fun θ : ℝ ↦ rotZ θ x) = fun θ ↦ (Real.cos θ * x 0 - Real.sin θ * x 1) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + (Real.sin θ * x 0 + Real.cos θ * x 1) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + x 2 •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun θ ↦ by
      ext i; fin_cases i <;> simp [rotZ_apply]]
    exact (((hd0.smul_const _).fun_add (hd1.smul_const _)).fun_add
      (hasDerivAt_const (0 : ℝ) _)).congr_deriv (by simp [azimuthalVecCLM])
  have h0 : rotZ 0 x = x := by ext i; fin_cases i <;> simp [rotZ_apply]
  rw [lzGenerator_eq_fderiv_azimuthalVec]
  exact (by rw [h0]; exact hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f x) (rotZ 0 x)).comp_hasDerivAt 0 hrot

/-- Eigenvalue equations for $L_z = -i\hbar (x_0 \partial_1 - x_1 \partial_0)$ on the four
$n = 2$ hydrogen states away from the origin ($x \neq 0$). -/
theorem lzOp_n2_eigenvalues (ħ a₀ : ℝ) {x : E3} (hx : x ≠ 0) :
    lzOp ħ (psi200 a₀) x = 0 ∧ lzOp ħ (psi210 a₀) x = 0 ∧
      lzOp ħ (psi21m1 a₀) x = -(ħ : ℂ) * psi21m1 a₀ x ∧
      lzOp ħ (psi211 a₀) x = (ħ : ℂ) * psi211 a₀ x := by
  have hn := (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  have hp (j : Fin 3) : DifferentiableAt ℝ (fun y : E3 ↦ y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hder (f : E3 → ℂ) (c : ℂ) (hf : DifferentiableAt ℝ f x)
      (hrot : ∀ θ : ℝ, f (rotZ θ x) = Complex.exp (c * (θ : ℂ)) * f x) :
      lzGenerator f x = c * f x := by
    refine HasDerivAt.unique (by simpa only [hrot] using lzGenerator_eq_deriv_rotZ hf) ?_
    simpa using HasDerivAt.mul_const
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_id' 0)).const_mul c).cexp (f x)
  have h200 := hder (psi200 a₀) 0 (by rw [psi200_def]; fun_prop (disch := exact hn))
    fun θ ↦ by rw [psi200_rotZ]; simp
  have h210 := hder (psi210 a₀) 0
    (by rw [psi210_def]; fun_prop (disch := first | exact hn | exact hp 2))
    fun θ ↦ by rw [psi210_rotZ]; simp
  have h21m1 := hder (psi21m1 a₀) (-Complex.I)
    (by rw [psi21m1_def]; fun_prop (disch := first | exact hn | exact hp 0 | exact hp 1))
    fun θ ↦ by simpa using psi21m1_rotZ a₀ θ x
  have h211 := hder (psi211 a₀) Complex.I
    (by rw [psi211_def]; fun_prop (disch := first | exact hn | exact hp 0 | exact hp 1))
    fun θ ↦ by simpa using psi211_rotZ a₀ θ x
  refine ⟨by rw [lzOp_apply, h200, zero_mul, mul_zero, neg_zero],
    by rw [lzOp_apply, h210, zero_mul, mul_zero, neg_zero], ?_, ?_⟩
  · rw [lzOp_apply, h21m1]; linear_combination (ħ : ℂ) * psi21m1 a₀ x * Complex.I_sq
  · rw [lzOp_apply, h211]; linear_combination -(ħ : ℂ) * psi211 a₀ x * Complex.I_sq

/-- Commutation $[L_z, g] = 0$ for any differentiable `rotZ`-invariant scalar potential `g`. -/
theorem lzOp_comm_rotZ_invariant (ħ : ℝ) {g u : E3 → ℂ} {x : E3}
    (hg_inv : ∀ (θ : ℝ) (y : E3), g (rotZ θ y) = g y)
    (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x) :
    lzOp ħ (fun y ↦ g y * u y) x = g x * lzOp ħ u x := by
  have hg_gen := HasDerivAt.unique
    (by simpa only [hg_inv] using lzGenerator_eq_deriv_rotZ hg) (hasDerivAt_const (0 : ℝ) (g x))
  have h0 : rotZ 0 x = x := by ext i; fin_cases i <;> simp [rotZ_apply]
  have hprod := (lzGenerator_eq_deriv_rotZ (hg.fun_mul hu)).unique (by
    simpa only [h0] using (lzGenerator_eq_deriv_rotZ hg).fun_mul (lzGenerator_eq_deriv_rotZ hu))
  rw [lzOp_apply, lzOp_apply, hprod, hg_gen, zero_mul, zero_add]; ring

/-- Specialization of `[L_z, g] = 0` to $z = x_2$. -/
theorem lzOp_comm_z (ħ : ℝ) {u : E3 → ℂ} {x : E3} (hu : DifferentiableAt ℝ u x) :
    lzOp ħ (fun y ↦ (y 2 : ℂ) * u y) x = (x 2 : ℂ) * lzOp ħ u x :=
  lzOp_comm_rotZ_invariant ħ (fun _ _ ↦ by simp)
    (Complex.ofRealCLM.differentiableAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt)
    hu

private lemma hasFDerivAt_sndFDeriv_eval {φ : E3 → E3 →L[ℝ] ℂ} {x : E3}
    (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x) (v w : E3) :
    HasFDerivAt (fun y ↦ fderiv ℝ φ y v w) (((fderiv ℝ (fderiv ℝ φ) x).flip v).flip w) x := by
  have ha : HasFDerivAt (fun y ↦ fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := by
    simpa using hφ'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using ha.clm_apply (hasFDerivAt_const w x)

/-- Commutation $[L_z, \Delta] = 0$ on $C^3$ functions `u : E3 → ℂ`. -/
theorem lzOp_comm_laplacian (ħ : ℝ) {u : E3 → ℂ} {x : E3} (hu : ContDiffAt ℝ 3 u x) :
    lzOp ħ (Δ u) x = Δ (lzOp ħ u) x := by
  set φ : E3 → E3 →L[ℝ] ℂ := fderiv ℝ u
  have hφ : ContDiffAt ℝ 2 φ x := hu.fderiv_right (by norm_num)
  have hφd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let p (k : Fin 3) : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)
  have hgen_cd : ContDiffAt ℝ 2 (lzGenerator u) x := by
    rw [show lzGenerator u = fun y ↦ p 0 y * φ y (EuclideanSpace.single 1 1) -
        p 1 y * φ y (EuclideanSpace.single 0 1) from funext (lzGenerator_apply u)]
    have hc (k : Fin 3) (v : E3) := (p k).contDiff.contDiffAt.mul
      ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp x hφ)
    exact (hc 0 _).sub (hc 1 _)
  have hgen : lzGenerator (Δ u) x = Δ (lzGenerator u) x := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hsymm : ∀ᶠ y in 𝓝 x, ∀ v w : E3, fderiv ℝ φ y v w = fderiv ℝ φ y w v := by
      filter_upwards [(hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with y hy v w
      exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
    have hΔu_d : fderiv ℝ (Δ u) x (azimuthalVecCLM x) =
        ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ φ) x (azimuthalVecCLM x) (b i)) (b i) := by
      have hΔu : Δ u = ∑ i : Fin 3, fun y ↦ fderiv ℝ φ y (b i) (b i) := by
        ext y; rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) y,
          Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedFDeriv_two_apply]; rfl
      rw [hΔu, fderiv_sum fun i _ ↦ (hφ'.clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _), sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(hasFDerivAt_sndFDeriv_eval hφ' (b i) (b i)).fderiv]; rfl
    have hL_fd : fderiv ℝ (lzGenerator u) =ᶠ[𝓝 x]
        fun y ↦ (φ y).comp azimuthalVecCLM + (fderiv ℝ φ y).flip (azimuthalVecCLM y) := by
      filter_upwards [hφd] with y hy
      rw [show lzGenerator u = fun z ↦ φ z (azimuthalVecCLM z) from
        funext (lzGenerator_eq_fderiv_azimuthalVec u)]
      exact (hy.hasFDerivAt.clm_apply azimuthalVecCLM.hasFDerivAt).fderiv
    have hL_term (v : E3) : iteratedFDeriv ℝ 2 (lzGenerator u) x ![v, v] =
        (fderiv ℝ (fderiv ℝ φ) x v v) (azimuthalVecCLM x) +
          2 • (fderiv ℝ φ x v (azimuthalVecCLM v)) := by
      have hd_eq : (fun y ↦ fderiv ℝ (lzGenerator u) y v) =ᶠ[𝓝 x]
          fun y ↦ φ y (azimuthalVecCLM v) + (fderiv ℝ φ y v) (azimuthalVecCLM y) :=
        hL_fd.mono fun y hy ↦ by simp [hy]
      have hL_diff := (hgen_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have ha : HasFDerivAt (fun y ↦ fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := by
        simpa using hφ'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
      rw [iteratedFDeriv_two_apply, show ((fderiv ℝ (fderiv ℝ (lzGenerator u)) x) (![v, v] 0))
          (![v, v] 1) = fderiv ℝ (fun y ↦ fderiv ℝ (lzGenerator u) y v) x v by
          simp [fderiv_clm_apply hL_diff (differentiableAt_const v)],
        hd_eq.fderiv_eq, fderiv_fun_add (hφd.self_of_nhds.clm_apply (differentiableAt_const _))
          ((hφ'.clm_apply (differentiableAt_const v)).clm_apply azimuthalVecCLM.differentiableAt),
        add_apply, (ha.clm_apply azimuthalVecCLM.hasFDerivAt).fderiv,
        (hφd.self_of_nhds.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
      simp [ContinuousLinearMap.flip_apply, two_smul]; abel
    have hD3 (i : Fin 3) : (fderiv ℝ (fderiv ℝ φ) x (b i) (b i)) (azimuthalVecCLM x) =
        (fderiv ℝ (fderiv ℝ φ) x (azimuthalVecCLM x) (b i)) (b i) := by
      have hsymm_eq : (fun y ↦ fderiv ℝ φ y (b i) (azimuthalVecCLM x)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ φ y (azimuthalVecCLM x) (b i) :=
        hsymm.mono fun y hy ↦ hy (b i) (azimuthalVecCLM x)
      have hder := congrArg (fun L : E3 →L[ℝ] ℂ ↦ L (b i))
        ((hasFDerivAt_sndFDeriv_eval hφ' (b i) (azimuthalVecCLM x)).fderiv.symm.trans
          (hsymm_eq.fderiv_eq.trans
            (hasFDerivAt_sndFDeriv_eval hφ' (azimuthalVecCLM x) (b i)).fderiv))
      change (fderiv ℝ (fderiv ℝ φ) x (b i) (b i)) (azimuthalVecCLM x) =
        (fderiv ℝ (fderiv ℝ φ) x (b i) (azimuthalVecCLM x)) (b i) at hder
      exact hder.trans ((hφ.isSymmSndFDerivAt (by norm_num)).eq (b i) (azimuthalVecCLM x) ▸ rfl)
    have hanti : (∑ i : Fin 3, fderiv ℝ φ x (b i) (azimuthalVecCLM (b i))) = 0 := by
      have h012 : azimuthalVecCLM (b 0) = b 1 ∧ azimuthalVecCLM (b 1) = -b 0 ∧
          azimuthalVecCLM (b 2) = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
          simp [b, azimuthalVecCLM, EuclideanSpace.basisFun_apply]
      rw [Fin.sum_univ_three, h012.1, h012.2.1, h012.2.2, ContinuousLinearMap.map_neg,
        ContinuousLinearMap.map_zero, hsymm.self_of_nhds (b 0) (b 1)]; abel
    rw [lzGenerator_eq_fderiv_azimuthalVec (Δ u) x, hΔu_d,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (lzGenerator u) b) x]
    simp_rw [hL_term, Finset.sum_add_distrib, ← Finset.smul_sum, hanti, smul_zero, add_zero, hD3]
  have hlz : lzOp ħ u = (-(Complex.I * (ħ : ℂ))) • lzGenerator u := by
    ext y; simp [lzOp_apply, smul_eq_mul]
  rw [lzOp_apply, hgen, hlz, laplacian_smul _ hgen_cd]; simp [smul_eq_mul]

/-! ### 2. Exact $L^2(\mathbb{R}^3)$ Matrix Elements for $n = 2$ -/

private lemma complex_exp_neg_div_two (r a₀ : ℝ) :
    Complex.exp (-(r / (2 * a₀) : ℂ)) = (Real.exp (-(r / (2 * a₀))) : ℂ) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_neg, Complex.ofReal_exp]

private lemma contDiffAt_exp_neg_mul_norm {c : ℝ} {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E3 ↦ Real.exp (-c * ‖y‖)) x :=
  (by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-c * r)).contDiffAt.comp x
    (contDiffAt_norm ℝ hx)

private lemma laplacian_linear_comb {𝕜 : Type*} [RCLike 𝕜] {f g : E3 → 𝕜} {x : E3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : 𝕜) :
    Δ (fun y ↦ a * f y + b * g y) x = a * Δ f x + b * Δ g x := by
  change Δ ((fun y ↦ a • f y) + (fun y ↦ b • g y)) x = _
  rw [(hf.const_smul a).laplacian_add (hg.const_smul b),
    show (fun y ↦ a • f y) = a • f from rfl, show (fun y ↦ b • g y) = b • g from rfl,
    laplacian_smul a hf, laplacian_smul b hg, smul_eq_mul, smul_eq_mul]

private lemma coord_exp_complex_cd_and_laplacian {a₀ : ℝ} (ha₀ : 0 < a₀) (j : Fin 3) {x : E3}
    (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E3 ↦ (y j : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ))) x ∧
      Δ (fun y : E3 ↦ (y j : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ))) x =
        ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) *
          ((x j : ℂ) * Complex.exp (-(‖x‖ / (2 * a₀) : ℂ))) := by
  let g : E3 → ℝ := fun y ↦ y j * Real.exp (-(1 / (2 * a₀)) * ‖y‖)
  have hg : ContDiffAt ℝ 2 g x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.mul (contDiffAt_exp_neg_mul_norm hx)
  have heq : (fun y : E3 ↦ (y j : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ))) =
      Complex.ofRealCLM ∘ g := funext fun y ↦ by
    rw [complex_exp_neg_div_two, Function.comp_apply, Complex.ofRealCLM_apply]
    dsimp [g]; push_cast; congr 2; ring
  refine ⟨heq ▸ Complex.ofRealCLM.contDiff.contDiffAt.comp x hg, ?_⟩
  rw [heq, hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM), Function.comp_apply,
    Complex.ofRealCLM_apply]; dsimp only [g]; rw [laplacian_coord_mul_exp_neg_mul_norm j hx]
  push_cast; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]; ring

/-- Exact pointwise Laplacian of `psi200 a₀` away from `0`. -/
theorem laplacian_psi200 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (psi200 a₀) x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * psi200 a₀ x := by
  let c : ℝ := 1 / (2 * a₀); let N : ℂ := (((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℝ) : ℂ)
  let g₀ : E3 → ℝ := fun y ↦ Real.exp (-c * ‖y‖)
  let g₁ : E3 → ℝ := fun y ↦ ‖y‖ * Real.exp (-c * ‖y‖)
  have hg₀ := contDiffAt_exp_neg_mul_norm (c := c) hx
  have hg₁ : ContDiffAt ℝ 2 g₁ x := (contDiffAt_norm ℝ hx).mul hg₀
  have hg : ContDiffAt ℝ 2 (fun y ↦ 2 * g₀ y + (-1 / a₀) * g₁ y) x :=
    (contDiffAt_const.mul hg₀).add (contDiffAt_const.mul hg₁)
  have hΔg : Δ (fun y ↦ 2 * g₀ y + (-1 / a₀) * g₁ y) x =
      (1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖)) * (2 * g₀ x + (-1 / a₀) * g₁ x) := by
    rw [laplacian_linear_comb hg₀ hg₁ 2 (-1 / a₀)]; dsimp [g₀, g₁]
    rw [laplacian_exp_neg_mul_norm hx, laplacian_norm_mul_exp_neg_mul_norm hx]
    dsimp [c]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]; ring
  rw [show psi200 a₀ = fun y : E3 ↦ N * (Complex.ofRealCLM ∘
      fun w ↦ 2 * g₀ w + (-1 / a₀) * g₁ w) y from funext fun y ↦ by
      rw [psi200_apply, complex_exp_neg_div_two]; dsimp [N, g₀, g₁, c]; push_cast; ring_nf,
    laplacian_const_mul_complex N (Complex.ofReal_ne_zero.mpr (by positivity))]
  dsimp only; rw [hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM)]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, hΔg]; push_cast; ring

/-- Exact pointwise Laplacian of `psi210 a₀` away from `0`. -/
theorem laplacian_psi210 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (psi210 a₀) x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * psi210 a₀ x := by
  let C : ℂ := (((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ * a₀⁻¹ : ℝ) : ℂ)
  rw [show psi210 a₀ = fun y ↦ C * ((y 2 : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ))) from
      funext fun y ↦ by simp only [psi210_apply, C]; push_cast; ring,
    laplacian_const_mul_complex C (Complex.ofReal_ne_zero.mpr (by positivity))]
  dsimp only; rw [(coord_exp_complex_cd_and_laplacian ha₀ 2 hx).2]; ring

private lemma laplacian_psi21pm1_aux {a₀ : ℝ} (ha₀ : 0 < a₀) (σ s : ℂ) (hσ : σ ≠ 0)
    {ψ : E3 → ℂ} (hψ : ∀ y : E3, ψ y = σ * ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      (((y 0 : ℂ) + s * (y 1 : ℂ)) / a₀) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ)))
    {x : E3} (hx : x ≠ 0) :
    Δ ψ x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * ψ x := by
  let C : ℂ := σ * (((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ * a₀⁻¹ : ℝ) : ℂ)
  rw [show ψ = fun y ↦ C * ((y 0 : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ)) +
      s * ((y 1 : ℂ) * Complex.exp (-(‖y‖ / (2 * a₀) : ℂ)))) from
      funext fun y ↦ by rw [hψ y]; dsimp [C]; push_cast; ring,
    laplacian_const_mul_complex C (mul_ne_zero hσ (Complex.ofReal_ne_zero.mpr (by positivity)))]
  have h0 := coord_exp_complex_cd_and_laplacian ha₀ 0 hx
  have h1 := coord_exp_complex_cd_and_laplacian ha₀ 1 hx
  have hcomb := laplacian_linear_comb h0.1 h1.1 1 s
  simp only [one_mul] at hcomb; dsimp only; rw [hcomb, h0.2, h1.2]; ring

/-- Exact pointwise Laplacian of `psi21m1 a₀` away from `0`. -/
theorem laplacian_psi21m1 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (psi21m1 a₀) x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * psi21m1 a₀ x :=
  laplacian_psi21pm1_aux ha₀ 1 (-Complex.I) one_ne_zero
    (fun y ↦ by simp only [psi21m1_apply]; ring) hx
/-- Exact pointwise Laplacian of `psi211 a₀` away from `0`. -/
theorem laplacian_psi211 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (psi211 a₀) x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * psi211 a₀ x :=
  laplacian_psi21pm1_aux ha₀ (-1) Complex.I (by norm_num)
    (fun y ↦ by simp only [psi211_apply]; ring) hx

/-- Exact $n = 2$ dipole matrix element $\langle \psi_{200}, z \psi_{210} \rangle = -3 a_0$. -/
theorem integral_conj_psi200_mul_z_mul_psi210 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, starRingEnd ℂ (psi200 a₀ x) * (x 2 : ℂ) * psi210 a₀ x = (-3 * a₀ : ℂ) := by
  let g : ℝ → ℝ := fun r ↦ (2 - r / a₀) * Real.exp (-(1 / a₀) * r)
  have hA := (integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity)).const_mul 2
  have hB := (integrable_norm_pow_mul_exp_neg_mul 3 (a := 1 / a₀) (by positivity)).const_mul
    (1 / a₀)
  have h_real : (∫ x : E3, x 2 ^ 2 * g ‖x‖) = -96 * Real.pi * a₀ ^ 5 := by
    rw [integral_coord_sq_mul_radial 2
        ((hA.sub hB).congr (ae_of_all _ fun x ↦ by dsimp [g]; ring)),
      show (fun x : E3 ↦ ‖x‖ ^ 2 * g ‖x‖) = fun x : E3 ↦ 2 * (‖x‖ ^ 2 *
          Real.exp (-(1 / a₀) * ‖x‖)) - (1 / a₀) * (‖x‖ ^ 3 * Real.exp (-(1 / a₀) * ‖x‖)) from
        funext fun x ↦ by dsimp [g]; ring, integral_sub hA hB, integral_const_mul,
      integral_const_mul, integral_norm_pow_mul_exp_neg_mul 2 (by positivity),
      integral_norm_pow_mul_exp_neg_mul 3 (by positivity)]
    norm_num [Nat.factorial]; field_simp [ha₀.ne']; ring
  have heq : (fun x : E3 ↦ starRingEnd ℂ (psi200 a₀ x) * (x 2 : ℂ) * psi210 a₀ x) =
      fun x : E3 ↦ (((32 * Real.pi * a₀ ^ 4)⁻¹ : ℝ) : ℂ) * RCLike.ofReal (x 2 ^ 2 * g ‖x‖) := by
    ext x; rw [psi200_apply, psi210_apply, complex_exp_neg_div_two]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, RCLike.ofReal_eq_complex_ofReal]
    have hr : (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * a₀⁻¹ = (32 * Real.pi * a₀ ^ 4)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) ^ 2 = (Real.exp (-(1 / a₀) * ‖x‖) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
    dsimp [g]; calc _ = (((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * a₀⁻¹ : ℝ) : ℂ) *
          ((2 - ‖x‖ / a₀ : ℝ) : ℂ) * ((x 2 ^ 2 : ℝ) : ℂ) *
          (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) ^ 2 := by push_cast; ring
      _ = _ := by rw [hr, hexp]; push_cast; ring
  rw [heq, integral_const_mul, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, h_real]
  push_cast; field_simp [Real.pi_ne_zero, ha₀.ne']; ring

/-- Exact symmetric dipole matrix element $\langle \psi_{210}, z \psi_{200} \rangle = -3 a_0$. -/
theorem integral_conj_psi210_mul_z_mul_psi200 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, starRingEnd ℂ (psi210 a₀ x) * (x 2 : ℂ) * psi200 a₀ x = (-3 * a₀ : ℂ) := by
  rw [show (fun x : E3 ↦ starRingEnd ℂ (psi210 a₀ x) * (x 2 : ℂ) * psi200 a₀ x) =
      fun x : E3 ↦ starRingEnd ℂ (psi200 a₀ x) * (x 2 : ℂ) * psi210 a₀ x by
    ext x; simp only [psi200_apply, psi210_apply, complex_exp_neg_div_two, map_mul, map_inv₀,
      Complex.conj_ofReal]; ring, integral_conj_psi200_mul_z_mul_psi210 ha₀]

private lemma psi21_expectations_of_moments {a₀ r2 : ℝ} (ha₀ : 0 < a₀) {ψ : E3 → ℂ}
    (hΔ : ∀ x : E3, x ≠ 0 → Δ ψ x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * ψ x)
    (hint0 : Integrable (fun x : E3 ↦ ‖ψ x‖ ^ 2))
    (hint1 : Integrable (fun x : E3 ↦ ‖x‖⁻¹ * ‖ψ x‖ ^ 2))
    (hint2 : Integrable (fun x : E3 ↦ (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2))
    (h0 : ∫ x : E3, ‖ψ x‖ ^ 2 = 1) (h1 : ∫ x : E3, ‖x‖⁻¹ * ‖ψ x‖ ^ 2 = 1 / (4 * a₀))
    (h2 : ∫ x : E3, (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2 = r2) :
    (∫ x : E3, starRingEnd ℂ (ψ x) * (-Δ ψ x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ ψ x‖ ^ 2 = 1 / (16 * a₀ ^ 4) - 1 / (4 * a₀ ^ 4) + 4 / a₀ ^ 2 * r2) := by
  refine ⟨?_, ?_⟩
  · have heq : (fun x : E3 ↦ starRingEnd ℂ (ψ x) * (-Δ ψ x)) =ᵐ[volume] fun x ↦ RCLike.ofReal
        (-(1 / (4 * a₀ ^ 2)) * ‖ψ x‖ ^ 2 + (2 / a₀) * (‖x‖⁻¹ * ‖ψ x‖ ^ 2)) := by
      filter_upwards [ae_ne_zero_e3] with x hx
      rw [hΔ x hx, RCLike.ofReal_eq_complex_ofReal,
        show starRingEnd ℂ (ψ x) * -(((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * ψ x) =
          -((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) by ring,
        Complex.conj_mul']; push_cast; ring
    rw [integral_congr_ae heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
      integral_add (hint0.const_mul _) (hint1.const_mul _), integral_const_mul,
      integral_const_mul, h0, h1]; push_cast; field_simp [ha₀.ne']; ring
  · have h12 : Integrable (fun x : E3 ↦
        (1 / (16 * a₀ ^ 4)) * ‖ψ x‖ ^ 2 - (1 / a₀ ^ 3) * (‖x‖⁻¹ * ‖ψ x‖ ^ 2)) :=
      (hint0.const_mul _).sub (hint1.const_mul _)
    have heq : (fun x : E3 ↦ ‖Δ ψ x‖ ^ 2) =ᵐ[volume] fun x ↦
        ((1 / (16 * a₀ ^ 4)) * ‖ψ x‖ ^ 2 - (1 / a₀ ^ 3) * (‖x‖⁻¹ * ‖ψ x‖ ^ 2)) +
          (4 / a₀ ^ 2) * ((‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2) := by
      filter_upwards [ae_ne_zero_e3] with x hx
      rw [hΔ x hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]; ring
    rw [integral_congr_ae heq, integral_add h12 (hint2.const_mul _),
      integral_sub (hint0.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, h0, h1, h2]
    field_simp [ha₀.ne']

private lemma psi21_coord_moment_sq {a₀ : ℝ} (ha₀ : 0 < a₀) (j : Fin 3) {d k : ℕ}
    (hdk : d + k = 2) :
    Integrable (fun x : E3 ↦ (‖x‖ ^ d)⁻¹ * (x j ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) ∧
      (∫ x : E3, (‖x‖ ^ d)⁻¹ * (x j ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) =
        4 * Real.pi * ((k + 2).factorial : ℝ) / (1 / a₀) ^ (k + 3) / 3) := by
  have hk := integrable_norm_pow_mul_exp_neg_mul k (a := 1 / a₀) (by positivity)
  have hi : Integrable (fun x : E3 ↦ (‖x‖ ^ d)⁻¹ * (x j ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) := by
    refine hk.mono' (by fun_prop) ?_; filter_upwards [ae_ne_zero_e3] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (‖x‖ ^ d)⁻¹ * x j ^ 2 ≤ ‖x‖ ^ k := by
      have h : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      rw [inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) d), ← pow_add, hdk]
      nlinarith [sq_abs (x j), abs_nonneg (x j)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  let g : ℝ → ℝ := fun r ↦ (r ^ d)⁻¹ * Real.exp (-(1 / a₀) * r)
  have hgrad : (fun x : E3 ↦ ‖x‖ ^ 2 * g ‖x‖) =ᵐ[volume]
      fun x : E3 ↦ ‖x‖ ^ k * Real.exp (-(1 / a₀) * ‖x‖) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    dsimp [g]; rw [← hdk, pow_add]; field_simp [(pow_pos (norm_pos_iff.mpr hx) d).ne']
  refine ⟨hi, ?_⟩
  rw [show (fun x : E3 ↦ (‖x‖ ^ d)⁻¹ * (x j ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) =
      fun x ↦ x j ^ 2 * g ‖x‖ from funext fun x ↦ by dsimp [g]; ring,
    integral_coord_sq_mul_radial j (hk.congr hgrad.symm), integral_congr_ae hgrad,
    integral_norm_pow_mul_exp_neg_mul k (by positivity)]; ring

private lemma psi21_p_moments {a₀ c₀ c₁ c₂ : ℝ} (ha₀ : 0 < a₀) {ψ : E3 → ℂ}
    (hsum : c₀ + c₁ + c₂ = (32 * Real.pi * a₀ ^ 5)⁻¹)
    (hΔ : ∀ x : E3, x ≠ 0 → Δ ψ x = ((1 / (4 * a₀ ^ 2) - 2 / (a₀ * ‖x‖) : ℝ) : ℂ) * ψ x)
    (hsq : ∀ x : E3, ‖ψ x‖ ^ 2 =
      (c₀ * x 0 ^ 2 + c₁ * x 1 ^ 2 + c₂ * x 2 ^ 2) * Real.exp (-(1 / a₀) * ‖x‖)) :
    (∫ x : E3, starRingEnd ℂ (ψ x) * (-Δ ψ x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ ψ x‖ ^ 2 = 7 / (48 * a₀ ^ 4)) := by
  have hmom (d k : ℕ) (hdk : d + k = 2) :
      Integrable (fun x : E3 ↦ (‖x‖ ^ d)⁻¹ * ‖ψ x‖ ^ 2) ∧
        (∫ x : E3, (‖x‖ ^ d)⁻¹ * ‖ψ x‖ ^ 2 =
          (c₀ + c₁ + c₂) * (4 * Real.pi * ((k + 2).factorial : ℝ) / (1 / a₀) ^ (k + 3) / 3)) := by
    obtain ⟨i0, m0⟩ := psi21_coord_moment_sq ha₀ 0 hdk
    obtain ⟨i1, m1⟩ := psi21_coord_moment_sq ha₀ 1 hdk
    obtain ⟨i2, m2⟩ := psi21_coord_moment_sq ha₀ 2 hdk
    have h01 : Integrable (fun x : E3 ↦
        c₀ * ((‖x‖ ^ d)⁻¹ * (x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) +
        c₁ * ((‖x‖ ^ d)⁻¹ * (x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)))) :=
      (i0.const_mul c₀).add (i1.const_mul c₁)
    have heq : (fun x : E3 ↦ (‖x‖ ^ d)⁻¹ * ‖ψ x‖ ^ 2) = fun x ↦
        (c₀ * ((‖x‖ ^ d)⁻¹ * (x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) +
         c₁ * ((‖x‖ ^ d)⁻¹ * (x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)))) +
        c₂ * ((‖x‖ ^ d)⁻¹ * (x 2 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) := by
      ext x; rw [hsq x]; ring
    refine ⟨heq ▸ h01.add (i2.const_mul c₂), ?_⟩
    rw [heq, integral_add h01 (i2.const_mul c₂), integral_add (i0.const_mul c₀) (i1.const_mul c₁),
      integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2]; ring
  obtain ⟨j0, m0⟩ := hmom 0 2 rfl; obtain ⟨j1, m1⟩ := hmom 1 1 rfl
  obtain ⟨j2, m2⟩ := hmom 2 0 rfl
  simp only [pow_zero, inv_one, one_mul, pow_one] at j0 m0 j1 m1; rw [hsum] at m0 m1 m2
  have hm2 : ∫ x : E3, (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2 = 1 / (12 * a₀ ^ 2) := by
    rw [m2]; norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring
  obtain ⟨hk, hs⟩ := psi21_expectations_of_moments ha₀ hΔ j0 j1 j2
    (by rw [m0]; norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring)
    (by rw [m1]; norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring) hm2
  refine ⟨hk, ?_⟩; rw [hs]; field_simp [ha₀.ne']; ring

/-- Exact kinetic expectation $\langle \psi_{200}, (-\Delta)\psi_{200} \rangle = 1/(4a_0^2)$ and
fourth-order expectation $\lVert \Delta \psi_{200} \rVert^2 = 13/(16a_0^4)$ (`GS_St.tex:350`). -/
theorem integral_psi200_laplacian_moments {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∫ x : E3, starRingEnd ℂ (psi200 a₀ x) * (-Δ (psi200 a₀) x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ (psi200 a₀) x‖ ^ 2 = 13 / (16 * a₀ ^ 4)) := by
  have hnorm1 : ∫ x : E3, ‖psi200 a₀ x‖ ^ 2 = 1 := by
    have h1 := (orthonormal_n2Basis ha₀).1 0; simp only [Matrix.cons_val_zero] at h1
    rw [← norm_toLp_sq_eq_integral (memLp_psi200 ha₀), ← psi200Lp_def a₀ ha₀, h1, one_pow]
  have hint0 : Integrable (fun x : E3 ↦ ‖psi200 a₀ x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (by rw [psi200_def]; fun_prop)).mp (memLp_psi200 ha₀)
  let N : ℝ := (32 * Real.pi * a₀ ^ 3)⁻¹
  have hsq (x : E3) : ‖psi200 a₀ x‖ ^ 2 = N * (4 * Real.exp (-(1 / a₀) * ‖x‖) -
      (4 / a₀) * (‖x‖ * Real.exp (-(1 / a₀) * ‖x‖)) +
      (1 / a₀ ^ 2) * (‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) := by
    rw [psi200_apply, complex_exp_neg_div_two, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 2 * -(‖x‖ / (2 * a₀)) = -(1 / a₀) * ‖x‖ by ring]; dsimp [N]; ring
  have hmom {g₀ g₁ g₂ f : E3 → ℝ} {v₀ v₁ v₂ : ℝ} (h0 : Integrable g₀) (h1 : Integrable g₁)
      (h2 : Integrable g₂) (i0 : ∫ x, g₀ x = v₀) (i1 : ∫ x, g₁ x = v₁) (i2 : ∫ x, g₂ x = v₂)
      (hfg : f =ᵐ[volume] fun x ↦ N * (4 * g₀ x - (4 / a₀) * g₁ x + (1 / a₀ ^ 2) * g₂ x)) :
      Integrable f ∧ ∫ x, f x = N * (4 * v₀ - (4 / a₀) * v₁ + (1 / a₀ ^ 2) * v₂) := by
    have h12 : Integrable (fun x ↦ 4 * g₀ x - (4 / a₀) * g₁ x) :=
      (h0.const_mul 4).sub (h1.const_mul (4 / a₀))
    refine ⟨((h12.add (h2.const_mul (1 / a₀ ^ 2))).const_mul N).congr hfg.symm, ?_⟩
    rw [integral_congr_ae hfg, integral_const_mul, integral_add h12 (h2.const_mul (1 / a₀ ^ 2)),
      integral_sub (h0.const_mul 4) (h1.const_mul (4 / a₀)), integral_const_mul,
      integral_const_mul, integral_const_mul, i0, i1, i2]
  obtain ⟨hc1, he1⟩ := hmom (f := fun x : E3 ↦ ‖x‖⁻¹ * ‖psi200 a₀ x‖ ^ 2)
    (integrable_inv_norm_mul_exp_neg_mul (a := 1 / a₀) (by positivity))
    (integrable_norm_pow_mul_exp_neg_mul 0 (a := 1 / a₀) (by positivity))
    (integrable_norm_pow_mul_exp_neg_mul 1 (a := 1 / a₀) (by positivity))
    (integral_inv_norm_mul_exp_neg_mul (by positivity))
    (integral_norm_pow_mul_exp_neg_mul 0 (by positivity))
    (integral_norm_pow_mul_exp_neg_mul 1 (by positivity))
    (by filter_upwards [ae_ne_zero_e3] with x hx; rw [hsq x]; simp only [pow_zero, one_mul,
        pow_one]; field_simp [norm_ne_zero_iff.mpr hx, ha₀.ne'])
  obtain ⟨hc2, he2⟩ := hmom (f := fun x : E3 ↦ (‖x‖ ^ 2)⁻¹ * ‖psi200 a₀ x‖ ^ 2)
    (integrable_inv_norm_sq_mul_exp_neg_mul (a := 1 / a₀) (by positivity))
    (integrable_inv_norm_mul_exp_neg_mul (a := 1 / a₀) (by positivity))
    (integrable_norm_pow_mul_exp_neg_mul 0 (a := 1 / a₀) (by positivity))
    (integral_inv_norm_sq_mul_exp_neg_mul (by positivity))
    (integral_inv_norm_mul_exp_neg_mul (by positivity))
    (integral_norm_pow_mul_exp_neg_mul 0 (by positivity))
    (by filter_upwards [ae_ne_zero_e3] with x hx; rw [hsq x]; simp only [pow_zero, one_mul]
        field_simp [norm_ne_zero_iff.mpr hx, ha₀.ne'])
  have hm2 : ∫ x : E3, (‖x‖ ^ 2)⁻¹ * ‖psi200 a₀ x‖ ^ 2 = 1 / (4 * a₀ ^ 2) := by
    rw [he2]; norm_num [Nat.factorial]; dsimp [N]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring
  obtain ⟨hk, hs⟩ := psi21_expectations_of_moments ha₀ (fun _ hx ↦ laplacian_psi200 ha₀ hx)
    hint0 hc1 hc2 hnorm1
    (by rw [he1]; norm_num [Nat.factorial]; dsimp [N]
        field_simp [Real.pi_ne_zero, ha₀.ne']; ring) hm2
  refine ⟨hk, ?_⟩; rw [hs]; field_simp [ha₀.ne']; ring

/-- Exact kinetic expectation $\langle -\Delta \rangle = 1/(4a_0^2)$ and fourth-order norm
$\lVert \Delta \psi_{210} \rVert^2 = 7/(48a_0^4)$ (`GS_St.tex:354`). -/
theorem integral_psi210_laplacian_moments {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∫ x : E3, starRingEnd ℂ (psi210 a₀ x) * (-Δ (psi210 a₀) x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ (psi210 a₀) x‖ ^ 2 = 7 / (48 * a₀ ^ 4)) := by
  refine psi21_p_moments ha₀ (c₀ := 0) (c₁ := 0) (c₂ := (32 * Real.pi * a₀ ^ 5)⁻¹) (by ring)
    (fun _ hx ↦ laplacian_psi210 ha₀ hx) fun x ↦ ?_
  rw [psi210_apply, complex_exp_neg_div_two, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat, div_pow,
    show 2 * -(‖x‖ / (2 * a₀)) = -(1 / a₀) * ‖x‖ by ring]; ring

/-- Exact kinetic expectations $\langle -\Delta \rangle = 1/(4a_0^2)$ and fourth-order norms
$\lVert \Delta \psi_{2,1,\pm 1} \rVert^2 = 7/(48a_0^4)$ (`GS_St.tex:352, 355`). -/
theorem integral_psi21pm1_laplacian_moments {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∫ x : E3, starRingEnd ℂ (psi21m1 a₀ x) * (-Δ (psi21m1 a₀) x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ (psi21m1 a₀) x‖ ^ 2 = 7 / (48 * a₀ ^ 4)) ∧
      (∫ x : E3, starRingEnd ℂ (psi211 a₀ x) * (-Δ (psi211 a₀) x) = (1 / (4 * a₀ ^ 2) : ℂ)) ∧
      (∫ x : E3, ‖Δ (psi211 a₀) x‖ ^ 2 = 7 / (48 * a₀ ^ 4)) := by
  let N : ℝ := (64 * Real.pi * a₀ ^ 5)⁻¹
  have hsum : N + N + 0 = (32 * Real.pi * a₀ ^ 5)⁻¹ := by dsimp [N]; ring
  have hm_sq (x : E3) : ‖psi21m1 a₀ x‖ ^ 2 =
      (N * x 0 ^ 2 + N * x 1 ^ 2 + 0 * x 2 ^ 2) * Real.exp (-(1 / a₀) * ‖x‖) := by
    rw [psi21m1_apply, complex_exp_neg_div_two, ← Complex.ofReal_inv, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, div_pow, abs_inv,
      inv_pow, sq_abs, Real.sq_sqrt (by positivity), sq_abs, sq_abs, ← Real.exp_nat_mul,
      Nat.cast_ofNat, show ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring,
      show 2 * -(‖x‖ / (2 * a₀)) = -(1 / a₀) * ‖x‖ by ring]; dsimp [N]; ring
  have hp_sq (x : E3) : ‖psi211 a₀ x‖ ^ 2 =
      (N * x 0 ^ 2 + N * x 1 ^ 2 + 0 * x 2 ^ 2) * Real.exp (-(1 / a₀) * ‖x‖) := by
    have hxy : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ = ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp
    rw [← hm_sq x, psi211_apply, psi21m1_apply]; simp only [norm_mul, norm_neg, norm_div, hxy]
  have hm := psi21_p_moments ha₀ hsum (fun _ hx ↦ laplacian_psi21m1 ha₀ hx) hm_sq
  have hp := psi21_p_moments ha₀ hsum (fun _ hx ↦ laplacian_psi211 ha₀ hx) hp_sq
  exact ⟨hm.1, hm.2, hp.1, hp.2⟩

/-- Canonical ordered $n = 2$ hydrogen basis functions `(ψ₂₀₀, ψ₂,₁,-1, ψ₂,₁,0, ψ₂,₁,1)`. -/
def n2BasisFun (a₀ : ℝ) (i : Fin 4) (x : E3) : ℂ :=
  ![psi200 a₀, psi21m1 a₀, psi210 a₀, psi211 a₀] i x
theorem n2BasisFun_def (a₀ : ℝ) : n2BasisFun a₀ =
    fun i x ↦ ![psi200 a₀, psi21m1 a₀, psi210 a₀, psi211 a₀] i x := by ext i x; rw [n2BasisFun]
@[simp] theorem n2BasisFun_apply (a₀ : ℝ) (i : Fin 4) (x : E3) :
    n2BasisFun a₀ i x = ![psi200 a₀, psi21m1 a₀, psi210 a₀, psi211 a₀] i x := by rw [n2BasisFun]

/-- Links the orthonormal $L^2(\mathbb{R}^3)$ basis in `orthonormal_n2Basis` a.e. to
`n2BasisFun`. -/
theorem n2BasisFun_coeFn_orthonormal_n2Basis {a₀ : ℝ} (ha₀ : 0 < a₀) (i : Fin 4) :
    (![psi200Lp a₀ ha₀, psi21m1Lp a₀ ha₀, psi210Lp a₀ ha₀, psi211Lp a₀ ha₀] i : E3 → ℂ)
      =ᵐ[volume] n2BasisFun a₀ i := by
  have he (k : Fin 4) : n2BasisFun a₀ k = ![psi200 a₀, psi21m1 a₀, psi210 a₀, psi211 a₀] k := by
    ext x; simp
  fin_cases i <;> rw [he]
  · exact psi200Lp_coeFn a₀ ha₀
  · exact psi21m1Lp_coeFn a₀ ha₀
  · exact psi210Lp_coeFn a₀ ha₀
  · exact psi211Lp_coeFn a₀ ha₀

private lemma n2BasisFun_rotZ (a₀ : ℝ) (i : Fin 4) (θ : ℝ) (x : E3) : n2BasisFun a₀ i
    (rotZ θ x) = Complex.exp (Complex.I * ((![0, -1, 0, 1] : Fin 4 → ℤ) i : ℂ) * (θ : ℂ)) *
      n2BasisFun a₀ i x := by
  rw [n2BasisFun_apply, n2BasisFun_apply]; fin_cases i <;> dsimp
  · rw [psi200_rotZ]; simp
  · rw [psi21m1_rotZ]; congr 2; push_cast; ring
  · rw [psi210_rotZ]; simp
  · rw [psi211_rotZ]; congr 2; push_cast; ring

private lemma n2_neg_comp_coordFlip2 {f : E3 → ℂ} (hf : ∀ x : E3, f (coordFlip 2 x) = -f x) :
    ∫ x : E3, f x = 0 := by
  have hcomp :=
    (coordFlip 2).measurePreserving.integral_comp' (f := (coordFlip 2).toMeasurableEquiv) f
  have hneg : (∫ x : E3, f (coordFlip 2 x)) = -∫ x : E3, f x := by simp_rw [hf, integral_neg]
  have hsum : (2 : ℂ) * ∫ x : E3, f x = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr (hcomp.symm.trans hneg)
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- Complete $n = 2$ matrix elements of $z$, $-\Delta$, and $\langle \Delta \cdot, \Delta \cdot
\rangle$ on `n2BasisFun a₀` for `0 < a₀`. -/
theorem n2BasisFun_matrix_elements {a₀ : ℝ} (ha₀ : 0 < a₀) (i j : Fin 4) :
    (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (x 2 : ℂ) * n2BasisFun a₀ j x =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (-3 * a₀ : ℂ) else 0) ∧
    (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (-Δ (n2BasisFun a₀ j) x) =
      if i = j then (1 / (4 * a₀ ^ 2) : ℂ) else 0) ∧
    (∫ x : E3, starRingEnd ℂ (Δ (n2BasisFun a₀ i) x) * Δ (n2BasisFun a₀ j) x =
      if i = j then (if i = 0 then (13 / (16 * a₀ ^ 4) : ℂ) else (7 / (48 * a₀ ^ 4) : ℂ))
      else 0) := by
  let m : Fin 4 → ℤ := ![0, -1, 0, 1]
  by_cases hm : m i ≠ m j
  · obtain ⟨hz, hΔ, _⟩ := azimuthal_selection_rule_operator hm (fun f y ↦ (y 2 : ℂ) * f y)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by ext y; ring)
      (n2BasisFun_rotZ a₀ i) (n2BasisFun_rotZ a₀ j)
    have hk := (azimuthal_selection_rule_operator hm (fun f ↦ -Δ f)
      (fun θ f x ↦ by
        simp [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (rotZ θ) f) x])
      (fun c f hc ↦ by ext y; simp [laplacian_const_mul_complex c hc])
      (n2BasisFun_rotZ a₀ i) (n2BasisFun_rotZ a₀ j)).1
    have h02 : ¬((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hm rfl
    simp only [h02, show i ≠ j from fun h ↦ hm (congrArg m h), ite_false]
    exact ⟨by simpa [mul_assoc] using hz, by simpa [mul_neg] using hk, hΔ⟩
  · have h200f : ∀ x, psi200 a₀ (coordFlip 2 x) = psi200 a₀ x := fun x ↦ by simp [psi200_apply]
    have h210f : ∀ x, psi210 a₀ (coordFlip 2 x) = -psi210 a₀ x := fun x ↦ by
      simp only [psi210_apply, norm_coordFlip, coordFlip_apply, ite_true]; push_cast; ring
    have he (k : Fin 4) :
        n2BasisFun a₀ k = ![psi200 a₀, psi21m1 a₀, psi210 a₀, psi211 a₀] k := by ext x; simp
    have hnsq (ψ : E3 → ℂ) :
        ∫ x : E3, starRingEnd ℂ (Δ ψ x) * Δ ψ x = ((∫ x : E3, ‖Δ ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (fun x : E3 ↦ starRingEnd ℂ (Δ ψ x) * Δ ψ x) = fun x : E3 ↦ RCLike.ofReal
          (‖Δ ψ x‖ ^ 2) from funext fun x ↦ by rw [Complex.conj_mul', ← Complex.ofReal_pow]; rfl,
        integral_ofReal, RCLike.ofReal_eq_complex_ofReal]
    have hpair {f g : E3 → ℂ} {s₁ s₂ : ℂ} (hs1 : s₁ ≠ 0) (hs2 : s₂ ≠ 0)
        (hs : starRingEnd ℂ s₁ * s₂ = -1)
        (hf : ∀ x, f (coordFlip 2 x) = s₁ * f x) (hg : ∀ x, g (coordFlip 2 x) = s₂ * g x) :
        (∫ x : E3, starRingEnd ℂ (f x) * (-Δ g x) = 0) ∧
        (∫ x : E3, starRingEnd ℂ (Δ f x) * Δ g x = 0) :=
      ⟨n2_neg_comp_coordFlip2 fun x ↦ by
        rw [hf x, laplacian_lie_scale (coordFlip 2) hs2 hg x, map_mul,
          show starRingEnd ℂ s₁ * starRingEnd ℂ (f x) * -(s₂ * Δ g x) =
            (starRingEnd ℂ s₁ * s₂) * (starRingEnd ℂ (f x) * (-Δ g x)) by ring, hs]; ring,
       n2_neg_comp_coordFlip2 fun x ↦ by
        rw [laplacian_lie_scale (coordFlip 2) hs1 hf x,
          laplacian_lie_scale (coordFlip 2) hs2 hg x, map_mul,
          show starRingEnd ℂ s₁ * starRingEnd ℂ (Δ f x) * (s₂ * Δ g x) =
            (starRingEnd ℂ s₁ * s₂) * (starRingEnd ℂ (Δ f x) * Δ g x) by ring, hs]; ring⟩
    have hm' : m i = m j := not_not.mp hm
    fin_cases i <;> fin_cases j <;> simp only [he] <;> dsimp [m] at hm' ⊢ <;>
      try exact absurd hm' (by decide)
    · exact ⟨n2_neg_comp_coordFlip2 fun x ↦ by rw [h200f]; simp,
        (integral_psi200_laplacian_moments ha₀).1,
        by rw [hnsq, (integral_psi200_laplacian_moments ha₀).2]; push_cast; rfl⟩
    · exact ⟨integral_conj_psi200_mul_z_mul_psi210 ha₀,
        hpair (s₁ := 1) (s₂ := -1) one_ne_zero (by norm_num) (by simp)
          (fun y ↦ by rw [h200f]; ring) (fun y ↦ by rw [h210f]; ring)⟩
    · exact ⟨n2_neg_comp_coordFlip2 fun x ↦ by simp [psi21m1_apply, coordFlip_apply],
        (integral_psi21pm1_laplacian_moments ha₀).1,
        by rw [hnsq, (integral_psi21pm1_laplacian_moments ha₀).2.1]; push_cast; rfl⟩
    · exact ⟨integral_conj_psi210_mul_z_mul_psi200 ha₀,
        hpair (s₁ := -1) (s₂ := 1) (by norm_num) one_ne_zero (by simp)
          (fun y ↦ by rw [h210f]; ring) (fun y ↦ by rw [h200f]; ring)⟩
    · exact ⟨n2_neg_comp_coordFlip2 fun x ↦ by rw [h210f]; simp,
        (integral_psi210_laplacian_moments ha₀).1,
        by rw [hnsq, (integral_psi210_laplacian_moments ha₀).2]; push_cast; rfl⟩
    · exact ⟨n2_neg_comp_coordFlip2 fun x ↦ by simp [psi211_apply, coordFlip_apply],
        (integral_psi21pm1_laplacian_moments ha₀).2.2.1,
        by rw [hnsq, (integral_psi21pm1_laplacian_moments ha₀).2.2.2]; push_cast; rfl⟩

/-- Paper expression $M$ from Eq. (350), omitting $1/(2 m_e)$ on the kinetic term. -/
def paperM (ħ m_e c a₀ : ℝ) : ℝ :=
  ħ ^ 2 / (4 * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2))
theorem paperM_def : paperM = fun ħ m_e c a₀ ↦ ħ ^ 2 / (4 * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) *
    (ħ ^ 4 / (8 * m_e * c ^ 2)) := by funext ħ m_e c a₀; rw [paperM]
@[simp] theorem paperM_apply (ħ m_e c a₀ : ℝ) : paperM ħ m_e c a₀ =
    ħ ^ 2 / (4 * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by rw [paperM]

/-- Paper expression $P$ from Eqs. (352, 354, 355), omitting $1/(2 m_e)$ on the kinetic term. -/
def paperP (ħ m_e c a₀ : ℝ) : ℝ :=
  ħ ^ 2 / (4 * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2))
theorem paperP_def : paperP = fun ħ m_e c a₀ ↦ ħ ^ 2 / (4 * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) *
    (ħ ^ 4 / (8 * m_e * c ^ 2)) := by funext ħ m_e c a₀; rw [paperP]
@[simp] theorem paperP_apply (ħ m_e c a₀ : ℝ) : paperP ħ m_e c a₀ =
    ħ ^ 2 / (4 * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by rw [paperP]

/-- Exact $M$ from evaluating `paperStarkPerturbation` on `2s`. -/
def exactPaperKineticM (ħ m_e c a₀ : ℝ) : ℝ :=
  ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2))
theorem exactPaperKineticM_def : exactPaperKineticM = fun ħ m_e c a₀ ↦
    ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by
  funext ħ m_e c a₀; rw [exactPaperKineticM]
@[simp] theorem exactPaperKineticM_apply (ħ m_e c a₀ : ℝ) : exactPaperKineticM ħ m_e c a₀ =
    ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 13 / (16 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by
  rw [exactPaperKineticM]

/-- Exact $P$ from evaluating `paperStarkPerturbation` on `2p_m`. -/
def exactPaperKineticP (ħ m_e c a₀ : ℝ) : ℝ :=
  ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2))
theorem exactPaperKineticP_def : exactPaperKineticP = fun ħ m_e c a₀ ↦
    ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by
  funext ħ m_e c a₀; rw [exactPaperKineticP]
@[simp] theorem exactPaperKineticP_apply (ħ m_e c a₀ : ℝ) : exactPaperKineticP ħ m_e c a₀ =
    ħ ^ 2 / (8 * m_e * a₀ ^ 2) - 7 / (48 * a₀ ^ 4) * (ħ ^ 4 / (8 * m_e * c ^ 2)) := by
  rw [exactPaperKineticP]

/-- Exact agreement of `correctedVrgup` (`1/(2m_e)`, $(1-4\beta)$, $8m_e^3c^2$) with the
$n = 2$ matrix-element coefficients. -/
theorem trueCorrected_eq_correctedVrgup (β m c a₀ e E_mag ħ z : ℝ) :
    correctedVrgup β m c e E_mag (ħ ^ 2 / (4 * a₀ ^ 2)) (13 * ħ ^ 4 / (16 * a₀ ^ 4)) z =
        -2 * β * (m * c) ^ 2 *
          (ħ ^ 2 / (8 * m * a₀ ^ 2) - 2 * (13 / (16 * a₀ ^ 4)) * (ħ ^ 4 / (8 * m ^ 3 * c ^ 2))) -
          e * E_mag * z * (1 - β * (m * c) ^ 2) ∧
      correctedVrgup β m c e E_mag (ħ ^ 2 / (4 * a₀ ^ 2)) (7 * ħ ^ 4 / (48 * a₀ ^ 4)) z =
        -2 * β * (m * c) ^ 2 *
          (ħ ^ 2 / (8 * m * a₀ ^ 2) - 2 * (7 / (48 * a₀ ^ 4)) * (ħ ^ 4 / (8 * m ^ 3 * c ^ 2))) -
          e * E_mag * z * (1 - β * (m * c) ^ 2) := by
  simp only [correctedVrgup_apply]; constructor <;> ring

/-- Erratum (Eqs. 350, 352, 354, 355): `paperM` and `paperP` drop $1/(2 m_e)$ on kinetic term. -/
theorem paperM_paperP_missing_mass_erratum {ħ m_e c a₀ : ℝ}
    (hħ : ħ ≠ 0) (hm : m_e ≠ 0) (hm2 : 2 * m_e ≠ 1) (ha₀ : a₀ ≠ 0) :
    (paperM ħ m_e c a₀ - exactPaperKineticM ħ m_e c a₀ =
      ħ ^ 2 * (2 * m_e - 1) / (8 * m_e * a₀ ^ 2)) ∧
      (paperP ħ m_e c a₀ - exactPaperKineticP ħ m_e c a₀ =
        ħ ^ 2 * (2 * m_e - 1) / (8 * m_e * a₀ ^ 2)) ∧
      paperM ħ m_e c a₀ ≠ exactPaperKineticM ħ m_e c a₀ ∧
      paperP ħ m_e c a₀ ≠ exactPaperKineticP ħ m_e c a₀ := by
  have h1 : paperM ħ m_e c a₀ - exactPaperKineticM ħ m_e c a₀ =
      ħ ^ 2 * (2 * m_e - 1) / (8 * m_e * a₀ ^ 2) := by
    simp only [paperM_apply, exactPaperKineticM_apply]; field_simp [hm, ha₀]; ring
  have h2 : paperP ħ m_e c a₀ - exactPaperKineticP ħ m_e c a₀ =
      ħ ^ 2 * (2 * m_e - 1) / (8 * m_e * a₀ ^ 2) := by
    simp only [paperP_apply, exactPaperKineticP_apply]; field_simp [hm, ha₀]; ring
  have hne : ħ ^ 2 * (2 * m_e - 1) / (8 * m_e * a₀ ^ 2) ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 hħ) (sub_ne_zero.mpr hm2))
    (mul_ne_zero (mul_ne_zero (by norm_num) hm) (pow_ne_zero 2 ha₀))
  exact ⟨h1, h2, sub_ne_zero.mp (h1 ▸ hne), sub_ne_zero.mp (h2 ▸ hne)⟩

/-! ### 3. `4 × 4` Perturbation Matrix, Characteristic Polynomial, Eigenvalues, and Disproofs -/

/-- Exact $L^2(\mathbb{R}^3)$ matrix element of the RGUP Stark perturbation on `n2BasisFun a₀`. -/
def n2PerturbationEntry (β m c a₀ e E_mag ħ : ℝ) (i j : Fin 4) : ℂ :=
  -(2 * (β : ℂ) * ((m : ℂ) * c) ^ 2 * (((ħ : ℂ) ^ 2 / (2 * m)) *
      (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (-Δ (n2BasisFun a₀ j) x)) -
    ((ħ : ℂ) ^ 4 / (8 * m * c ^ 2)) *
      (∫ x : E3, starRingEnd ℂ (Δ (n2BasisFun a₀ i) x) * Δ (n2BasisFun a₀ j) x))) -
    ((e : ℂ) * E_mag * (1 - β * (m * c) ^ 2)) *
      (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (x 2 : ℂ) * n2BasisFun a₀ j x)
theorem n2PerturbationEntry_def (β m c a₀ e E_mag ħ : ℝ) :
    n2PerturbationEntry β m c a₀ e E_mag ħ = fun i j : Fin 4 ↦
      -(2 * (β : ℂ) * ((m : ℂ) * c) ^ 2 * (((ħ : ℂ) ^ 2 / (2 * m)) *
          (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (-Δ (n2BasisFun a₀ j) x)) -
        ((ħ : ℂ) ^ 4 / (8 * m * c ^ 2)) *
          (∫ x : E3, starRingEnd ℂ (Δ (n2BasisFun a₀ i) x) * Δ (n2BasisFun a₀ j) x))) -
        ((e : ℂ) * E_mag * (1 - β * (m * c) ^ 2)) *
          (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (x 2 : ℂ) * n2BasisFun a₀ j x) := by
  funext i j; rw [n2PerturbationEntry]
@[simp] theorem n2PerturbationEntry_apply (β m c a₀ e E_mag ħ : ℝ) (i j : Fin 4) :
    n2PerturbationEntry β m c a₀ e E_mag ħ i j = -(2 * (β : ℂ) * ((m : ℂ) * c) ^ 2 *
      (((ħ : ℂ) ^ 2 / (2 * m)) * (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) *
          (-Δ (n2BasisFun a₀ j) x)) - ((ħ : ℂ) ^ 4 / (8 * m * c ^ 2)) *
        (∫ x : E3, starRingEnd ℂ (Δ (n2BasisFun a₀ i) x) * Δ (n2BasisFun a₀ j) x))) -
      ((e : ℂ) * E_mag * (1 - β * (m * c) ^ 2)) *
        (∫ x : E3, starRingEnd ℂ (n2BasisFun a₀ i x) * (x 2 : ℂ) * n2BasisFun a₀ j x) := by
  rw [n2PerturbationEntry]

/-- The $4 \times 4$ RGUP Stark perturbation matrix in `{|2,0,0⟩, |2,1,-1⟩, |2,1,0⟩, |2,1,1⟩}`
(`GS_St.tex:359-365`). -/
def starkN2Matrix (β m c a₀ e E_mag M P : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(2 * β * (m * c) ^ 2 * M), 0, 3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0;
     0, -(2 * β * (m * c) ^ 2 * P), 0, 0;
     3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0, -(2 * β * (m * c) ^ 2 * P), 0;
     0, 0, 0, -(2 * β * (m * c) ^ 2 * P)]
theorem starkN2Matrix_def (β m c a₀ e E_mag M P : ℝ) : starkN2Matrix β m c a₀ e E_mag M P =
    !![-(2 * β * (m * c) ^ 2 * M), 0, 3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0;
       0, -(2 * β * (m * c) ^ 2 * P), 0, 0;
       3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0, -(2 * β * (m * c) ^ 2 * P), 0;
       0, 0, 0, -(2 * β * (m * c) ^ 2 * P)] := by ext i j; rw [starkN2Matrix]
@[simp] theorem starkN2Matrix_apply (β m c a₀ e E_mag M P : ℝ) (i j : Fin 4) :
    starkN2Matrix β m c a₀ e E_mag M P i j =
      !![-(2 * β * (m * c) ^ 2 * M), 0, 3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0;
         0, -(2 * β * (m * c) ^ 2 * P), 0, 0;
         3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag, 0, -(2 * β * (m * c) ^ 2 * P), 0;
         0, 0, 0, -(2 * β * (m * c) ^ 2 * P)] i j := by rw [starkN2Matrix]

/-- `starkN2Matrix` is real symmetric, hence Hermitian. -/
theorem starkN2Matrix_isHermitian (β m c a₀ e E_mag M P : ℝ) :
    (starkN2Matrix β m c a₀ e E_mag M P).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [starkN2Matrix_apply, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The $L^2(\mathbb{R}^3)$ matrix elements on `orthonormal_n2Basis` coincide with
`starkN2Matrix` at `exactPaperKineticM` and `exactPaperKineticP`. -/
theorem n2PerturbationEntry_eq_starkN2Matrix {a₀ : ℝ} (ha₀ : 0 < a₀)
    (β m c e E_mag ħ : ℝ) (i j : Fin 4) :
    n2PerturbationEntry β m c a₀ e E_mag ħ i j =
      (starkN2Matrix β m c a₀ e E_mag (exactPaperKineticM ħ m c a₀)
        (exactPaperKineticP ħ m c a₀) i j : ℂ) := by
  obtain ⟨hz, hkin, hΔ⟩ := n2BasisFun_matrix_elements ha₀ i j
  rw [n2PerturbationEntry_apply, hz, hkin, hΔ, starkN2Matrix_apply, exactPaperKineticM_apply,
    exactPaperKineticP_apply]
  fin_cases i <;> fin_cases j <;>
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      repeat' (first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
                     | rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))])
      push_cast; simp_rw [div_eq_mul_inv, mul_inv]; ring

/-- Exact factorization of the characteristic polynomial of `starkN2Matrix`. -/
theorem starkN2Matrix_charpoly (β m c a₀ e E_mag M P : ℝ) :
    (starkN2Matrix β m c a₀ e E_mag M P).charpoly =
      (X + C (2 * β * (m * c) ^ 2 * P)) ^ 2 *
        (X ^ 2 + C (2 * β * (m * c) ^ 2 * (M + P)) * X +
          C (4 * β ^ 2 * (m * c) ^ 4 * M * P -
            9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Fin.isValue, ne_eq,
    Fin.reduceEq, not_false_eq_true, starkN2Matrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.C_0, neg_zero, mul_zero, zero_mul, sub_zero, add_zero,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow,
    Polynomial.C_ofNat]; ring

/-- True doubly-degenerate eigenvalue $-2\beta(mc)^2 P$ of `starkN2Matrix`. -/
def trueN2DegenerateEigenvalue (β m c P : ℝ) : ℝ := -(2 * β * (m * c) ^ 2 * P)
theorem trueN2DegenerateEigenvalue_def : trueN2DegenerateEigenvalue = fun β m c P ↦
    -(2 * β * (m * c) ^ 2 * P) := by funext β m c P; rw [trueN2DegenerateEigenvalue]
@[simp] theorem trueN2DegenerateEigenvalue_apply (β m c P : ℝ) :
    trueN2DegenerateEigenvalue β m c P = -(2 * β * (m * c) ^ 2 * P) := by
  rw [trueN2DegenerateEigenvalue]

/-- True upper split eigenvalue $\lambda_+$ of the $\{|2,0,0\rangle, |2,1,0\rangle\}$ block. -/
def trueN2SplitPlus (β m c a₀ e E_mag M P : ℝ) : ℝ := -(β * (m * c) ^ 2 * (M + P)) +
  Real.sqrt (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
    9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2)
theorem trueN2SplitPlus_def : trueN2SplitPlus = fun β m c a₀ e E_mag M P ↦
    -(β * (m * c) ^ 2 * (M + P)) + Real.sqrt (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
      9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) := by
  funext β m c a₀ e E_mag M P; rw [trueN2SplitPlus]
@[simp] theorem trueN2SplitPlus_apply (β m c a₀ e E_mag M P : ℝ) :
    trueN2SplitPlus β m c a₀ e E_mag M P = -(β * (m * c) ^ 2 * (M + P)) + Real.sqrt
      (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
        9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) := by rw [trueN2SplitPlus]

/-- True lower split eigenvalue $\lambda_-$ of the $\{|2,0,0\rangle, |2,1,0\rangle\}$ block. -/
def trueN2SplitMinus (β m c a₀ e E_mag M P : ℝ) : ℝ := -(β * (m * c) ^ 2 * (M + P)) -
  Real.sqrt (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
    9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2)
theorem trueN2SplitMinus_def : trueN2SplitMinus = fun β m c a₀ e E_mag M P ↦
    -(β * (m * c) ^ 2 * (M + P)) - Real.sqrt (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
      9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) := by
  funext β m c a₀ e E_mag M P; rw [trueN2SplitMinus]
@[simp] theorem trueN2SplitMinus_apply (β m c a₀ e E_mag M P : ℝ) :
    trueN2SplitMinus β m c a₀ e E_mag M P = -(β * (m * c) ^ 2 * (M + P)) - Real.sqrt
      (β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
        9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) := by rw [trueN2SplitMinus]

private lemma split_vieta (β m c a₀ e E_mag M P : ℝ) :
    trueN2SplitPlus β m c a₀ e E_mag M P + trueN2SplitMinus β m c a₀ e E_mag M P =
      -2 * β * (m * c) ^ 2 * (M + P) ∧
    trueN2SplitPlus β m c a₀ e E_mag M P * trueN2SplitMinus β m c a₀ e E_mag M P =
      4 * β ^ 2 * (m * c) ^ 4 * M * P -
        9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2 := by
  let D : ℝ := β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
    9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by dsimp [D]; positivity)
  refine ⟨by simp only [trueN2SplitPlus_apply, trueN2SplitMinus_apply]; ring, ?_⟩
  simp only [trueN2SplitPlus_apply, trueN2SplitMinus_apply]
  change (-(β * (m * c) ^ 2 * (M + P)) + Real.sqrt D) *
    (-(β * (m * c) ^ 2 * (M + P)) - Real.sqrt D) = _; linear_combination -hsq

/-- Complete splitting of `(starkN2Matrix ...).charpoly` into linear factors over `ℝ[X]`. -/
theorem starkN2Matrix_charpoly_splits (β m c a₀ e E_mag M P : ℝ) :
    (starkN2Matrix β m c a₀ e E_mag M P).charpoly =
      (X - C (trueN2DegenerateEigenvalue β m c P)) ^ 2 *
        (X - C (trueN2SplitPlus β m c a₀ e E_mag M P)) *
        (X - C (trueN2SplitMinus β m c a₀ e E_mag M P)) := by
  obtain ⟨hsum, hprod⟩ := split_vieta β m c a₀ e E_mag M P
  rw [starkN2Matrix_charpoly, show X + C (2 * β * (m * c) ^ 2 * P) =
      X - C (trueN2DegenerateEigenvalue β m c P) by
    rw [trueN2DegenerateEigenvalue_apply, Polynomial.C_neg, sub_neg_eq_add],
    show X ^ 2 + C (2 * β * (m * c) ^ 2 * (M + P)) * X +
        C (4 * β ^ 2 * (m * c) ^ 4 * M * P -
          9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) =
        (X - C (trueN2SplitPlus β m c a₀ e E_mag M P)) *
          (X - C (trueN2SplitMinus β m c a₀ e E_mag M P)) by
      rw [← hprod, ← show -(trueN2SplitPlus β m c a₀ e E_mag M P +
          trueN2SplitMinus β m c a₀ e E_mag M P) = 2 * β * (m * c) ^ 2 * (M + P) by linarith,
        Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring, mul_assoc]

/-- Exact multiset of eigenvalues, spectrum, and explicit eigenvectors of `starkN2Matrix`. -/
theorem starkN2Matrix_spectrum_and_eigenvectors (β m c a₀ e E_mag M P : ℝ) :
    let A := starkN2Matrix β m c a₀ e E_mag M P
    let hA := starkN2Matrix_isHermitian β m c a₀ e E_mag M P
    let mu0 := trueN2DegenerateEigenvalue β m c P
    let muP := trueN2SplitPlus β m c a₀ e E_mag M P
    let muM := trueN2SplitMinus β m c a₀ e E_mag M P
    (Multiset.map hA.eigenvalues Finset.univ.val = {mu0, mu0, muP, muM}) ∧
      (spectrum ℝ A = {mu0, muP, muM}) ∧
      (A *ᵥ Pi.single (1 : Fin 4) 1 = mu0 • Pi.single (1 : Fin 4) 1) ∧
      (A *ᵥ Pi.single (3 : Fin 4) 1 = mu0 • Pi.single (3 : Fin 4) 1) ∧
      (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = muP • v) ∧
      (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = muM • v) := by
  intro A hA mu0 muP muM
  have hroots : A.charpoly.roots = {mu0, mu0, muP, muM} := by
    rw [show A = starkN2Matrix β m c a₀ e E_mag M P from rfl, starkN2Matrix_charpoly_splits]
    have hnz : ∀ r : ℝ, X - C r ≠ 0 := Polynomial.X_sub_C_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hnz mu0)) (hnz muP))
        (hnz muM)), Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 (hnz mu0)) (hnz muP)),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    simp [Multiset.nsmul_singleton, Multiset.insert_eq_cons]
  have hmult : Multiset.map hA.eigenvalues Finset.univ.val = {mu0, mu0, muP, muM} := by
    rw [show (Finset.univ : Finset (Fin 4)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ {3} : Multiset (Fin 4))
        from by decide, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton]
    exact hA.roots_charpoly_eq_eigenvalues.symm.trans hroots
  have hspec : spectrum ℝ A = {mu0, muP, muM} := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; ext μ
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hm : hA.eigenvalues i ∈ ({mu0, mu0, muP, muM} : Multiset ℝ) := by
        rw [← hmult]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa using hm
    · intro hμ
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (by
        rw [hmult]; rcases hμ with rfl | rfl | rfl <;> simp :
        μ ∈ Multiset.map hA.eigenvalues Finset.univ.val)
      exact ⟨i, hi⟩
  let a := -2 * β * (m * c) ^ 2 * M; let b := 3 * a₀ * (1 - β * (m * c) ^ 2) * e * E_mag
  let d := -2 * β * (m * c) ^ 2 * P
  have hmv (v : Fin 4 → ℝ) : A *ᵥ v = ![a * v 0 + b * v 2, d * v 1, b * v 0 + d * v 2,
      d * v 3] := by
    ext i; fin_cases i <;> simp [A, a, b, d, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have heig (μ : ℝ) (hμ : μ = muP ∨ μ = muM) : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
    obtain ⟨hsum, hprod⟩ := split_vieta β m c a₀ e E_mag M P
    have hpoly : μ ^ 2 - (a + d) * μ + (a * d - b ^ 2) = 0 := by
      have h1 : muP + muM = a + d := by dsimp [muP, muM, a, d]; rw [hsum]; ring
      have h2 : muP * muM = a * d - b ^ 2 := by dsimp [muP, muM, a, b, d]; rw [hprod]; ring
      rw [show μ ^ 2 - (a + d) * μ + (a * d - b ^ 2) = (μ - muP) * (μ - muM) by
        linear_combination μ * h1 - h2]
      rcases hμ with rfl | rfl <;> simp
    by_cases hb : b = 0
    · by_cases hμa : μ = a
      · exact ⟨Pi.single 0 1, by simp, by rw [hmv]; ext i; fin_cases i <;> simp [hb, hμa]⟩
      · have hμd : μ = d := sub_eq_zero.mp ((mul_eq_zero.mp (by
          linear_combination hpoly + hb * b)).resolve_left (sub_ne_zero.mpr hμa))
        exact ⟨Pi.single 2 1, by simp, by rw [hmv]; ext i; fin_cases i <;>
          simp [hb, hμd, Matrix.cons_val_two, Matrix.cons_val_three]⟩
    · refine ⟨![b, 0, μ - a, 0], fun hv ↦ by simpa [hb] using congrFun hv 0, ?_⟩
      rw [hmv]; ext i; fin_cases i <;> simp [Matrix.cons_val_two, Matrix.cons_val_three]
      · ring
      · linear_combination -hpoly
  exact ⟨hmult, hspec, by rw [hmv]; ext i; fin_cases i <;> simp [mu0, d],
    by rw [hmv]; ext i; fin_cases i <;> simp [mu0, d],
    heig muP (Or.inl rfl), heig muM (Or.inr rfl)⟩

/-- Paper's truncated characteristic polynomial from `GS_St.tex:369`. -/
def paperN2Charpoly (β m c a₀ e E_mag M P : ℝ) : ℝ[X] :=
  X * (X + C (4 * β * (m * c) ^ 2 * P)) * (X ^ 2 + C (2 * β * (m * c) ^ 2 * (M + P)) * X -
    C (9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - 2 * β * (m * c) ^ 2)))
theorem paperN2Charpoly_def : paperN2Charpoly = fun β m c a₀ e E_mag M P ↦ X *
    (X + C (4 * β * (m * c) ^ 2 * P)) * (X ^ 2 + C (2 * β * (m * c) ^ 2 * (M + P)) * X -
      C (9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - 2 * β * (m * c) ^ 2))) := by
  funext β m c a₀ e E_mag M P; rw [paperN2Charpoly]
@[simp] theorem paperN2Charpoly_apply (β m c a₀ e E_mag M P : ℝ) :
    paperN2Charpoly β m c a₀ e E_mag M P = X * (X + C (4 * β * (m * c) ^ 2 * P)) *
      (X ^ 2 + C (2 * β * (m * c) ^ 2 * (M + P)) * X -
        C (9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - 2 * β * (m * c) ^ 2))) := by
  rw [paperN2Charpoly]

/-- Paper roots $\Delta' = 0$ (Eq. 373) and $\Delta'' = -4\beta(mc)^2 P$ (Eq. 374) vanish on
`paperN2Charpoly`, and `paperN2Charpoly` agrees with the true charpoly up to
$\mathcal{O}(\beta^2)$. -/
theorem paperN2Charpoly_roots_and_isBigO (m c a₀ e E_mag M P : ℝ) :
    (∀ β : ℝ, (paperN2Charpoly β m c a₀ e E_mag M P).eval 0 = 0 ∧
      (paperN2Charpoly β m c a₀ e E_mag M P).eval (-4 * β * (m * c) ^ 2 * P) = 0) ∧
      (∀ k : ℕ, (fun β : ℝ ↦ ((starkN2Matrix β m c a₀ e E_mag M P).charpoly -
        paperN2Charpoly β m c a₀ e E_mag M P).coeff k) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) := by
  refine ⟨fun β ↦ ⟨by simp, by simp [paperN2Charpoly_apply]⟩, fun k ↦ ?_⟩
  let q₂ : ℝ := (m * c) ^ 4 * (4 * P ^ 2 + 4 * M * P - 9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2)
  let q₁ (β : ℝ) : ℝ := 4 * β * (m * c) ^ 6 * P *
    (2 * P * (M + P) + (4 * M * P - 9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2))
  let q₀ (β : ℝ) : ℝ := 4 * (m * c) ^ 4 * P ^ 2 *
    (-9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - 2 * β * (m * c) ^ 2) +
      β ^ 2 * (m * c) ^ 4 * (4 * M * P - 9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2))
  let q : ℕ → ℝ → ℝ := fun j β ↦ match j with | 0 => q₀ β | 1 => q₁ β | 2 => q₂ | _ + 3 => 0
  have hdiff (β : ℝ) : (starkN2Matrix β m c a₀ e E_mag M P).charpoly -
      paperN2Charpoly β m c a₀ e E_mag M P =
      C (β ^ 2) * (C q₂ * X ^ 2 + C (q₁ β) * X + C (q₀ β)) := by
    rw [starkN2Matrix_charpoly, paperN2Charpoly_apply]; dsimp [q₂, q₁, q₀]
    simp only [Polynomial.C_1, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
      Polynomial.C_neg, Polynomial.C_pow, Polynomial.C_ofNat]; ring
  have hfn : (fun β : ℝ ↦ ((starkN2Matrix β m c a₀ e E_mag M P).charpoly -
      paperN2Charpoly β m c a₀ e E_mag M P).coeff k) = fun β ↦ β ^ 2 * q k β := funext fun β ↦ by
    rw [hdiff β, Polynomial.coeff_C_mul]
    rcases k with _ | _ | _ | k <;> simp [q, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hqc : ContinuousAt (q k) 0 := by rcases k with _ | _ | _ | k <;> dsimp [q] <;> fun_prop
  rw [hfn]; simpa using (isBigO_refl (fun β : ℝ ↦ β ^ 2) (𝓝 0)).mul hqc.isBigO

private lemma not_isLittleO_linear_id {k : ℝ} (hk : k ≠ 0) :
    ¬((fun β : ℝ ↦ k * β) =o[𝓝 (0 : ℝ)] (fun β ↦ β)) := by
  intro ho
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.eventually_nhds_iff.mp (ho.bound (div_pos (abs_pos.mpr hk) two_pos))
  have hpt := hb (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)] at hpt
  linarith [le_of_mul_le_mul_right hpt (half_pos hδ), abs_pos.mpr hk]

/-- Formal disproof of `GS_St.tex:373` ($\Delta' = 0$) and `GS_St.tex:374`
($\Delta'' = -4\beta(mc)^2 P$): neither is an eigenvalue of `starkN2Matrix`, and both deviate
from `-2β(mc)²P` at order $\beta$ (`¬ =o(β)`). -/
theorem disproof_paper_spurious_eigenvalues {β m c a₀ e E_mag M P : ℝ}
    (hP : β * (m * c) ^ 2 * P ≠ 0)
    (hdet0 : 4 * β ^ 2 * (m * c) ^ 4 * M * P -
      9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2 ≠ 0)
    (hdet4 : 4 * β ^ 2 * (m * c) ^ 4 * P * (2 * P - M) -
      9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2 ≠ 0) :
    let A := starkN2Matrix β m c a₀ e E_mag M P
    let hA := starkN2Matrix_isHermitian β m c a₀ e E_mag M P
    (A.charpoly.eval 0 ≠ 0 ∧ 0 ∉ spectrum ℝ A ∧ ∀ i : Fin 4, hA.eigenvalues i ≠ 0) ∧
      (A.charpoly.eval (-4 * β * (m * c) ^ 2 * P) ≠ 0 ∧
        (-4 * β * (m * c) ^ 2 * P) ∉ spectrum ℝ A ∧
        ∀ i : Fin 4, hA.eigenvalues i ≠ -4 * β * (m * c) ^ 2 * P) ∧
      ¬((fun x : ℝ ↦ trueN2DegenerateEigenvalue x m c P - 0) =o[𝓝 (0 : ℝ)] (fun x ↦ x)) ∧
      ¬((fun x : ℝ ↦ trueN2DegenerateEigenvalue x m c P - (-4 * x * (m * c) ^ 2 * P))
          =o[𝓝 (0 : ℝ)] (fun x ↦ x)) := by
  intro A hA
  have h2P : 2 * β * (m * c) ^ 2 * P ≠ 0 := by
    rw [mul_assoc, mul_assoc]; exact mul_ne_zero (by norm_num) (by simpa [mul_assoc] using hP)
  have hp0 : A.charpoly.eval 0 ≠ 0 := by
    dsimp [A]; rw [starkN2Matrix_charpoly]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add, mul_zero,
      zero_pow two_ne_zero, add_zero]; exact mul_ne_zero (pow_ne_zero 2 h2P) hdet0
  have hp4 : A.charpoly.eval (-4 * β * (m * c) ^ 2 * P) ≠ 0 := by
    dsimp [A]; rw [starkN2Matrix_charpoly]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
    rw [show -4 * β * (m * c) ^ 2 * P + 2 * β * (m * c) ^ 2 * P = -(2 * β * (m * c) ^ 2 * P)
        by ring,
      show (-4 * β * (m * c) ^ 2 * P) ^ 2 + 2 * β * (m * c) ^ 2 * (M + P) *
        (-4 * β * (m * c) ^ 2 * P) + (4 * β ^ 2 * (m * c) ^ 4 * M * P -
          9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2) =
        4 * β ^ 2 * (m * c) ^ 4 * P * (2 * P - M) -
          9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - β * (m * c) ^ 2) ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr h2P)) hdet4
  have hnot_spec (μ : ℝ) (hne : A.charpoly.eval μ ≠ 0) :
      μ ∉ spectrum ℝ A ∧ ∀ i : Fin 4, hA.eigenvalues i ≠ μ := by
    have hsp := (starkN2Matrix_spectrum_and_eigenvectors β m c a₀ e E_mag M P).2.1
    rw [show A = starkN2Matrix β m c a₀ e E_mag M P from rfl,
      starkN2Matrix_charpoly_splits] at hne
    have hnot : μ ∉ spectrum ℝ A := fun hm ↦ by
      rw [hsp] at hm; rcases hm with rfl | rfl | rfl <;> simp at hne
    exact ⟨hnot, fun i hi ↦ hnot (hi ▸ hA.eigenvalues_mem_spectrum_real i)⟩
  have hmP : (m * c) ^ 2 * P ≠ 0 := right_ne_zero_of_mul (by simpa [mul_assoc] using hP)
  refine ⟨⟨hp0, hnot_spec 0 hp0⟩, ⟨hp4, hnot_spec (-4 * β * (m * c) ^ 2 * P) hp4⟩, ?_, ?_⟩
  · rw [show (fun x : ℝ ↦ trueN2DegenerateEigenvalue x m c P - 0) =
      fun x ↦ (-2 * (m * c) ^ 2 * P) * x from funext fun x ↦ by
        simp [trueN2DegenerateEigenvalue_apply]; ring]
    exact not_isLittleO_linear_id (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hmP)
  · rw [show (fun x : ℝ ↦ trueN2DegenerateEigenvalue x m c P - (-4 * x * (m * c) ^ 2 * P)) =
      fun x ↦ (2 * (m * c) ^ 2 * P) * x from funext fun x ↦ by
        simp [trueN2DegenerateEigenvalue_apply]; ring]
    exact not_isLittleO_linear_id (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hmP)

/-- Paper's upper split shift $\Delta'''_+$ from Eq. (375) (`\label{li}`). -/
def paperN2SplitPlus (β m c a₀ e E_mag M P : ℝ) : ℝ := (-(2 * β * (m * c) ^ 2 * (M + P)) +
  6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2
theorem paperN2SplitPlus_def : paperN2SplitPlus = fun β m c a₀ e E_mag M P ↦
    (-(2 * β * (m * c) ^ 2 * (M + P)) +
      6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2 := by
  funext β m c a₀ e E_mag M P; rw [paperN2SplitPlus]
@[simp] theorem paperN2SplitPlus_apply (β m c a₀ e E_mag M P : ℝ) :
    paperN2SplitPlus β m c a₀ e E_mag M P = (-(2 * β * (m * c) ^ 2 * (M + P)) +
      6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2 := by rw [paperN2SplitPlus]

/-- Paper's lower split shift $\Delta'''_-$ from Eq. (375) (`\label{li}`). -/
def paperN2SplitMinus (β m c a₀ e E_mag M P : ℝ) : ℝ := (-(2 * β * (m * c) ^ 2 * (M + P)) -
  6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2
theorem paperN2SplitMinus_def : paperN2SplitMinus = fun β m c a₀ e E_mag M P ↦
    (-(2 * β * (m * c) ^ 2 * (M + P)) -
      6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2 := by
  funext β m c a₀ e E_mag M P; rw [paperN2SplitMinus]
@[simp] theorem paperN2SplitMinus_apply (β m c a₀ e E_mag M P : ℝ) :
    paperN2SplitMinus β m c a₀ e E_mag M P = (-(2 * β * (m * c) ^ 2 * (M + P)) -
      6 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2)) / 2 := by rw [paperN2SplitMinus]

/-- Eq. (375) agrees with `trueN2SplitPlus` and `trueN2SplitMinus` up to $\mathcal{O}(\beta^2)$
as $\beta \to 0$ when $a_0 e |\vec{E}| > 0$. -/
theorem isBigO_trueN2Split_sub_paper (m c a₀ e E_mag M P : ℝ) (hpos : 0 < a₀ * e * |E_mag|) :
    ((fun β : ℝ ↦ trueN2SplitPlus β m c a₀ e E_mag M P -
        paperN2SplitPlus β m c a₀ e E_mag M P) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) ∧
      ((fun β : ℝ ↦ trueN2SplitMinus β m c a₀ e E_mag M P -
        paperN2SplitMinus β m c a₀ e E_mag M P) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) := by
  let K : ℝ := 3 * (a₀ * e * |E_mag|); have hK : 0 < K := by positivity
  have hK2 : K ^ 2 = 9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 := by
    dsimp [K]; rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  let u (β : ℝ) : ℝ := β ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 + K ^ 2 * (1 - β * (m * c) ^ 2) ^ 2
  let v (β : ℝ) : ℝ := K ^ 2 * (1 - 2 * β * (m * c) ^ 2)
  have hsqrt : (fun β : ℝ ↦ Real.sqrt (u β) - Real.sqrt (v β)) =O[𝓝 (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
    let C : ℝ := (Real.sqrt 2 / K) * (m * c) ^ 4 * ((M - P) ^ 2 + K ^ 2)
    refine IsBigO.of_bound C ?_
    have hc : ContinuousAt (fun β : ℝ ↦ 1 - 2 * β * (m * c) ^ 2) 0 := by fun_prop
    filter_upwards [hc.eventually (Ioi_mem_nhds
      (by norm_num : (1 / 2 : ℝ) < 1 - 2 * 0 * (m * c) ^ 2))] with β hβ
    have hsv : K / Real.sqrt 2 ≤ Real.sqrt (v β) := by
      rw [← Real.sqrt_sq hK.le, ← Real.sqrt_div (sq_nonneg K)]
      exact Real.sqrt_le_sqrt (by dsimp [v]; nlinarith [sq_nonneg K])
    have hdp : 0 < Real.sqrt (u β) + Real.sqrt (v β) :=
      lt_of_lt_of_le (div_pos hK (Real.sqrt_pos.mpr two_pos))
        (by linarith [Real.sqrt_nonneg (u β)])
    have hrat : Real.sqrt (u β) - Real.sqrt (v β) =
        ((m * c) ^ 4 * ((M - P) ^ 2 + K ^ 2) * β ^ 2) / (Real.sqrt (u β) + Real.sqrt (v β)) := by
      rw [eq_div_iff hdp.ne', show (Real.sqrt (u β) - Real.sqrt (v β)) *
          (Real.sqrt (u β) + Real.sqrt (v β)) = Real.sqrt (u β) ^ 2 - Real.sqrt (v β) ^ 2 by ring,
        Real.sq_sqrt (by dsimp [u]; positivity),
        Real.sq_sqrt (by dsimp [v]; nlinarith [sq_nonneg K])]; dsimp [u, v]; ring
    rw [hrat, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hdp,
      abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg β)), abs_of_nonneg (sq_nonneg β),
      div_le_iff₀ hdp]
    calc (m * c) ^ 4 * ((M - P) ^ 2 + K ^ 2) * β ^ 2 = C * β ^ 2 * (K / Real.sqrt 2) := by
          dsimp [C]; field_simp [hK.ne', Real.sqrt_ne_zero'.mpr two_pos]
      _ ≤ C * β ^ 2 * (Real.sqrt (u β) + Real.sqrt (v β)) := by
          gcongr; linarith [Real.sqrt_nonneg (u β)]
  have hrv (β : ℝ) : Real.sqrt (v β) =
      3 * e * |E_mag| * a₀ * Real.sqrt (1 - 2 * β * (m * c) ^ 2) := by
    dsimp [v]; rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]; dsimp [K]; ring
  rw [show (fun β : ℝ ↦ trueN2SplitPlus β m c a₀ e E_mag M P -
        paperN2SplitPlus β m c a₀ e E_mag M P) = fun β ↦ Real.sqrt (u β) - Real.sqrt (v β) from
      funext fun β ↦ by
        simp only [trueN2SplitPlus_apply, paperN2SplitPlus_apply, ← hK2, hrv]; ring,
    show (fun β : ℝ ↦ trueN2SplitMinus β m c a₀ e E_mag M P -
        paperN2SplitMinus β m c a₀ e E_mag M P) =
        fun β ↦ -(Real.sqrt (u β) - Real.sqrt (v β)) from
      funext fun β ↦ by
        simp only [trueN2SplitMinus_apply, paperN2SplitMinus_apply, ← hK2, hrv]; ring]
  exact ⟨hsqrt, hsqrt.neg_left⟩

/-- Standard linear Stark limit $\beta \to 0$: eigenvalues converge to
`{0, 0, ± 3 |a₀ e E_mag|}`. -/
theorem tendsto_trueN2Eigenvalues_zero (m c a₀ e E_mag M P : ℝ) :
    Tendsto (fun β : ℝ ↦ trueN2DegenerateEigenvalue β m c P) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ ↦ trueN2SplitPlus β m c a₀ e E_mag M P) (𝓝 0)
        (𝓝 (3 * |a₀ * e * E_mag|)) ∧
      Tendsto (fun β : ℝ ↦ trueN2SplitMinus β m c a₀ e E_mag M P) (𝓝 0)
        (𝓝 (-(3 * |a₀ * e * E_mag|))) := by
  have hrt : Real.sqrt (0 ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 +
      9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 * (1 - 0 * (m * c) ^ 2) ^ 2) = 3 * |a₀ * e * E_mag| := by
    rw [show 0 ^ 2 * (m * c) ^ 4 * (M - P) ^ 2 + 9 * a₀ ^ 2 * e ^ 2 * E_mag ^ 2 *
        (1 - 0 * (m * c) ^ 2) ^ 2 = (3 * (a₀ * e * E_mag)) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨by simpa using (by simp_rw [trueN2DegenerateEigenvalue_apply]; fun_prop :
      Continuous (fun β : ℝ ↦ trueN2DegenerateEigenvalue β m c P)).tendsto 0, ?_, ?_⟩
  · have hp0 : trueN2SplitPlus 0 m c a₀ e E_mag M P = 3 * |a₀ * e * E_mag| := by
      rw [trueN2SplitPlus_apply, hrt]; ring
    simpa only [← hp0] using (by simp_rw [trueN2SplitPlus_apply]; fun_prop :
      Continuous (fun β : ℝ ↦ trueN2SplitPlus β m c a₀ e E_mag M P)).tendsto 0
  · have hm0 : trueN2SplitMinus 0 m c a₀ e E_mag M P = -(3 * |a₀ * e * E_mag|) := by
      rw [trueN2SplitMinus_apply, hrt]; ring
    simpa only [← hm0] using (by simp_rw [trueN2SplitMinus_apply]; fun_prop :
      Continuous (fun β : ℝ ↦ trueN2SplitMinus β m c a₀ e E_mag M P)).tendsto 0

/-- Concrete non-vacuity witness at `a₀ = 1, m = 1, c = 1, e = 1, E_mag = 1, ħ = 1, β = 1 / 100`,
instantiated from the $L^2(\mathbb{R}^3)$ hydrogen integrals and confirming non-membership of `0`
and `-4 * β * (m * c) ^ 2 * P` in `spectrum ℝ`. -/
theorem degenerateStark_physical_witness :
    let β : ℝ := 1 / 100
    let M : ℝ := exactPaperKineticM 1 1 1 1
    let P : ℝ := exactPaperKineticP 1 1 1 1
    let A := starkN2Matrix β 1 1 1 1 1 M P
    M = 3 / 128 ∧ P = 41 / 384 ∧ M ≠ paperM 1 1 1 1 ∧ P ≠ paperP 1 1 1 1 ∧
      (∀ i j : Fin 4, n2PerturbationEntry β 1 1 1 1 1 1 i j = (A i j : ℂ)) ∧
      (0 ∉ spectrum ℝ A) ∧ (-4 * β * (1 * 1) ^ 2 * P ∉ spectrum ℝ A) ∧
      trueN2DegenerateEigenvalue β 1 1 P ∈ spectrum ℝ A ∧
      trueN2SplitPlus β 1 1 1 1 1 M P ∈ spectrum ℝ A ∧
      trueN2SplitMinus β 1 1 1 1 1 M P ∈ spectrum ℝ A := by
  intro β M P A
  have hM : M = 3 / 128 := by dsimp [M]; norm_num [exactPaperKineticM_apply]
  have hP : P = 41 / 384 := by dsimp [P]; norm_num [exactPaperKineticP_apply]
  have hMP := paperM_paperP_missing_mass_erratum (ħ := 1) (m_e := 1) (c := 1) (a₀ := 1)
    one_ne_zero one_ne_zero (by norm_num) one_ne_zero
  have hdis := disproof_paper_spurious_eigenvalues (β := β) (m := 1) (c := 1) (a₀ := 1) (e := 1)
    (E_mag := 1) (M := M) (P := P) (by rw [hP]; dsimp [β]; norm_num)
    (by rw [hM, hP]; dsimp [β]; norm_num) (by rw [hM, hP]; dsimp [β]; norm_num)
  have hspec := (starkN2Matrix_spectrum_and_eigenvectors β 1 1 1 1 1 M P).2.1
  refine ⟨hM, hP, hMP.2.2.1.symm, hMP.2.2.2.symm,
    fun i j ↦ n2PerturbationEntry_eq_starkN2Matrix one_pos β 1 1 1 1 1 i j,
    hdis.1.2.1, hdis.2.1.2.1, by rw [hspec]; simp, by rw [hspec]; simp, by rw [hspec]; simp⟩

end Papers.arxiv_2505_12985
