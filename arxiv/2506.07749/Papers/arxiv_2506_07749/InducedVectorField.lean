module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco A. Colque-Choquecallata, Efrain
   Cruz-Mullisaca, Victor H. Patty-Yujra, "Controllability of induced bilinear systems on the
   sphere", arXiv:2506.07749, https://arxiv.org/abs/2506.07749. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_07749/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Induced Vector Fields on the Two-Sphere

Formalizes Section 1 and Section 2 (Lemmas 2.1–2.2, Propositions 2.1–2.2, Observation 2.1) of
Colque-Choquecallata, Cruz-Mullisaca, and Patty-Yujra,
*Controllability of induced bilinear systems on the sphere* (`arXiv:2506.07749`, 2025).

Given a `3 × 3` real matrix `A : Matrix (Fin 3) (Fin 3) ℝ`, radial projection of the linear
vector field `x ↦ A x` onto the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
yields the induced tangent vector field `h_A(s) = A s - ⟪A s, s⟫_ℝ • s`.

## Main declarations

* `Papers.arxiv_2506_07749.inducedField`: radial projection `h_A(s) = A s - ⟪A s, s⟫_ℝ • s`.
* `Papers.arxiv_2506_07749.inducedField_of_skewSymmetric`: `h_A(s) = A s` when `Aᵀ = -A`.
* `Papers.arxiv_2506_07749.inducedField_eq_zero_iff_eigenvector`: zeros of `h_A` on `𝕊²` are
  precisely unit eigenvectors of `A` (Lemma 2.1).
* `Papers.arxiv_2506_07749.inducedField_lieBracket`:
  `h_[A, B](s) = dh_A(s)(h_B(s)) - dh_B(s)(h_A(s))` on `𝕊²` (Lemma 2.2).
* `Papers.arxiv_2506_07749.inducedFieldLieHom`: Lie algebra homomorphism from
  `Matrix (Fin 3) (Fin 3) ℝ` to smooth tangent vector fields on `𝕊²`
  (Proposition 2.1).
* `Papers.arxiv_2506_07749.linearIndependent_inducedField_iff`: linear independence of
  `{x, Ax, Bx}` in `ℝ³` is equivalent to linear independence of `{h_A(s), h_B(s)}` at
  `s = ‖x‖⁻¹ • x` (Proposition 2.2).

## Source correspondence

* `paper_MColque_ECruz_VPatty_2025.tex`: `\label{sbi}`, `\label{ldepen1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07749

open scoped InnerProductSpace Matrix

/-- The vector field `h_A(s) = A s - ⟪A s, s⟫_ℝ • s` on `ℝ³` induced by radial projection of
`x ↦ A x` onto the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def inducedField (A : Matrix (Fin 3) (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin A s - ⟪Matrix.toEuclideanLin A s, s⟫_ℝ • s

theorem inducedField_def (A : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField A s = Matrix.toEuclideanLin A s - ⟪Matrix.toEuclideanLin A s, s⟫_ℝ • s := by
  unfold inducedField
  rfl

@[simp]
theorem inducedField_zero (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField 0 s = 0 := by
  simp [inducedField_def]

@[simp]
theorem inducedField_add (A B : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField (A + B) s = inducedField A s + inducedField B s := by
  simp only [inducedField_def, map_add, LinearMap.add_apply, inner_add_left, add_smul]
  abel

@[simp]
theorem inducedField_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField (A - B) s = inducedField A s - inducedField B s := by
  simp only [inducedField_def, map_sub, LinearMap.sub_apply, inner_sub_left, sub_smul]
  abel

@[simp]
theorem inducedField_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField (c • A) s = c • inducedField A s := by
  simp only [inducedField_def, map_smul, LinearMap.smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_sub, smul_smul]

@[simp]
theorem inducedField_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField (-A) s = -inducedField A s := by
  simpa using inducedField_smul (-1) A s

private lemma real_inner_self_of_mem_sphere {s : EuclideanSpace ℝ (Fin 3)}
    (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪s, s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hs, one_pow]

/-- The identity matrix acts as the identity on `EuclideanSpace ℝ (Fin 3)`. -/
theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- The induced field of the identity matrix vanishes identically on the unit sphere
(Proposition 2.1). -/
theorem inducedField_one {s : EuclideanSpace ℝ (Fin 3)}
    (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    inducedField 1 s = 0 := by
  rw [inducedField_def, toEuclideanLin_one_apply, real_inner_self_of_mem_sphere hs,
    one_smul, sub_self]

/-- At every point `s` of the unit sphere, `h_A(s)` is orthogonal to `s` (hence lies in
`T_s 𝕊²`). -/
theorem inner_inducedField_self (A : Matrix (Fin 3) (Fin 3) ℝ) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪inducedField A s, s⟫_ℝ = 0 := by
  rw [inducedField_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_of_mem_sphere hs, mul_one, sub_self]

/-- Matrix multiplication corresponds to composition under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The transpose `Aᵀ` is the Euclidean adjoint of `Matrix.toEuclideanLin A`. -/
theorem inner_toEuclideanLin_transpose (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪Matrix.toEuclideanLin A x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.transpose_apply]
  ring

/-- For a skew-symmetric matrix `Aᵀ = -A`, `⟪A x, x⟫_ℝ = 0` for all
`x : EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_toEuclideanLin_self_of_skewSymmetric {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪Matrix.toEuclideanLin A x, x⟫_ℝ = 0 := by
  have h1 := inner_toEuclideanLin_transpose A x x
  rw [hA, map_neg, LinearMap.neg_apply, inner_neg_right,
    real_inner_comm x (Matrix.toEuclideanLin A x)] at h1
  rw [real_inner_comm]
  linarith

/-- When `A` is skew-symmetric (`Aᵀ = -A`), the induced vector field on `𝕊²` coincides with `A s`
(Equation `\eqref{sbi1}`). -/
theorem inducedField_of_skewSymmetric {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField A s = Matrix.toEuclideanLin A s := by
  simp [inducedField_def, inner_toEuclideanLin_self_of_skewSymmetric hA s]

/-- Orthogonal conjugation `P⁻¹ A P` with `P ∈ O(3)` intertwines `inducedField` via `Pᵀ`. -/
theorem inducedField_conj_orthogonal (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    inducedField (P.1⁻¹ * A * P.1) (Matrix.toEuclideanLin P.1ᵀ s) =
      Matrix.toEuclideanLin P.1ᵀ (inducedField A s) := by
  have hP_orth : P.1ᵀ * P.1 = 1 := P.2.1
  have hP_inv : P.1⁻¹ = P.1ᵀ := Matrix.inv_eq_left_inv hP_orth
  have hP_mul_tr : P.1 * P.1ᵀ = 1 := P.2.2
  have hlin1 : Matrix.toEuclideanLin (P.1⁻¹ * A * P.1) (Matrix.toEuclideanLin P.1ᵀ s) =
      Matrix.toEuclideanLin P.1ᵀ (Matrix.toEuclideanLin A s) := by
    rw [hP_inv, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc, Matrix.mul_assoc, hP_mul_tr, Matrix.mul_one]
  have hinner : ⟪Matrix.toEuclideanLin P.1ᵀ (Matrix.toEuclideanLin A s),
      Matrix.toEuclideanLin P.1ᵀ s⟫_ℝ = ⟪Matrix.toEuclideanLin A s, s⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose, Matrix.transpose_transpose, ← toEuclideanLin_mul_apply,
      hP_mul_tr, toEuclideanLin_one_apply]
  rw [inducedField_def, inducedField_def, hlin1, hinner, map_sub, map_smul]

/-- Norm-squared identity `‖h_A(s)‖² = ‖A s‖² - ⟪A s, s⟫_ℝ²` for `s ∈ 𝕊²` (Lagrange identity
step in Lemma 2.1). -/
theorem norm_inducedField_sq (A : Matrix (Fin 3) (Fin 3) ℝ) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖inducedField A s‖ ^ 2 =
      ‖Matrix.toEuclideanLin A s‖ ^ 2 - ⟪Matrix.toEuclideanLin A s, s⟫_ℝ ^ 2 := by
  have hss : ⟪s, s⟫_ℝ = 1 := real_inner_self_of_mem_sphere hs
  rw [inducedField_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, hss]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm s (Matrix.toEuclideanLin A s)]
  ring

/-- **Lemma 2.1**: For `s ∈ 𝕊²`, `h_A(s) = 0` if and only if `s` is an
eigenvector of `A` (`∃ lam : ℝ, A s = lam • s`). -/
theorem inducedField_eq_zero_iff_eigenvector (A : Matrix (Fin 3) (Fin 3) ℝ)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    inducedField A s = 0 ↔ ∃ lam : ℝ, Matrix.toEuclideanLin A s = lam • s := by
  constructor
  · intro h
    refine ⟨⟪Matrix.toEuclideanLin A s, s⟫_ℝ, ?_⟩
    exact sub_eq_zero.mp h
  · rintro ⟨lam, hlam⟩
    rw [inducedField_def, hlam, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_of_mem_sphere hs, mul_one, sub_self]

/-- The explicit Fréchet derivative `d(h_A)_x(v) = A v - ⟪A v, x⟫ x - ⟪A x, v⟫ x - ⟪A x, x⟫ v`
of the induced vector field on `ℝ³` (Lemma 2.2 proof). -/
noncomputable def inducedFieldFDeriv (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  L - ((innerSL ℝ x).comp L).smulRight x
    - (innerSL ℝ (L x)).smulRight x
    - (⟪L x, x⟫_ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))

theorem inducedFieldFDeriv_apply (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    inducedFieldFDeriv A x v =
      Matrix.toEuclideanLin A v - ⟪Matrix.toEuclideanLin A v, x⟫_ℝ • x -
        ⟪Matrix.toEuclideanLin A x, v⟫_ℝ • x - ⟪Matrix.toEuclideanLin A x, x⟫_ℝ • v := by
  simp only [inducedFieldFDeriv, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [real_inner_comm x (Matrix.toEuclideanLin A v)]

/-- `inducedField A` is everywhere Fréchet differentiable on `ℝ³` with derivative
`inducedFieldFDeriv A x`. -/
theorem hasFDerivAt_inducedField (A : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (inducedField A) (inducedFieldFDeriv A x) x := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL : HasFDerivAt (fun y ↦ L y) L x := L.hasFDerivAt
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := hasFDerivAt_id x
  have hinner : HasFDerivAt (fun y ↦ ⟪L y, y⟫_ℝ)
      (fderivInnerCLM ℝ (L x, x) ∘SL
        L.prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x :=
    hL.inner ℝ hid
  have hsmul : HasFDerivAt (fun y ↦ ⟪L y, y⟫_ℝ • y)
      (⟪L x, x⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderivInnerCLM ℝ (L x, x) ∘SL
          L.prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))).smulRight x) x :=
    hinner.smul hid
  refine (hL.fun_sub hsmul).congr_fderiv ?_
  ext v
  simp only [inducedFieldFDeriv_apply, sub_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', L, add_smul]
  abel_nf

theorem differentiable_inducedField (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Differentiable ℝ (inducedField A) :=
  fun x ↦ (hasFDerivAt_inducedField A x).differentiableAt

theorem fderiv_inducedField (A : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (inducedField A) x = inducedFieldFDeriv A x :=
  (hasFDerivAt_inducedField A x).fderiv

/-- **Lemma 2.2**: For all `A, B : Matrix (Fin 3) (Fin 3) ℝ` and all
`s : EuclideanSpace ℝ (Fin 3)`,
`dh_A(s)(h_B(s)) - dh_B(s)(h_A(s)) = h_[A, B](s)`. -/
theorem inducedField_lieBracket (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {s : EuclideanSpace ℝ (Fin 3)} :
    fderiv ℝ (inducedField A) s (inducedField B s) -
      fderiv ℝ (inducedField B) s (inducedField A s) = inducedField ⁅A, B⁆ s := by
  rw [fderiv_inducedField, fderiv_inducedField, inducedFieldFDeriv_apply, inducedFieldFDeriv_apply]
  simp only [inducedField_def, Ring.lie_def, map_sub, LinearMap.sub_apply, map_smul,
    toEuclideanLin_mul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, sub_smul, smul_sub, smul_smul]
  rw [real_inner_comm (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin A s),
    mul_comm (⟪Matrix.toEuclideanLin B s, s⟫_ℝ) (⟪Matrix.toEuclideanLin A s, s⟫_ℝ)]
  abel

/-- Formulation of Lemma 2.2 in terms of `VectorField.lieBracket ℝ` (which uses the opposite
sign convention `dW(V) - dV(W)`), valid for all `s : EuclideanSpace ℝ (Fin 3)`. -/
theorem vectorField_lieBracket_inducedField (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {s : EuclideanSpace ℝ (Fin 3)} :
    VectorField.lieBracket ℝ (inducedField A) (inducedField B) s = -inducedField ⁅A, B⁆ s := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [← neg_sub, inducedField_lieBracket A B]

private lemma fderiv_eq_zero_of_eq_zero_on_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 3) → F} (hf : Differentiable ℝ f)
    {s w : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hw : ⟪w, s⟫_ℝ = 0)
    (hvan : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f y = 0) :
    fderiv ℝ f s w = 0 := by
  let g : ℝ → ℝ := fun t ↦ ‖s + t • w‖ ^ 2
  have hg_val : ∀ t, g t = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    dsimp [g]
    have hsw : ⟪s, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_of_mem_sphere hs, hsw, hw, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    ring
  have hg_pos : ∀ t, 0 < g t := by
    intro t
    rw [hg_val]
    have : 0 ≤ t ^ 2 * ‖w‖ ^ 2 := by positivity
    linarith
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (Real.sqrt (g t))⁻¹ • (s + t • w)
  have hc_sphere : ∀ t, c t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm]
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (hg_pos t))]
    have hnorm : ‖s + t • w‖ = Real.sqrt (g t) := by
      dsimp [g]
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hnorm, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hg_pos t)))]
  have hg_deriv : HasDerivAt g 0 0 := by
    have : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖w‖ ^ 2) (0 + (2 * (0 : ℝ) ^ 1) * ‖w‖ ^ 2) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
    simpa [funext hg_val] using this
  have hsqrt_deriv : HasDerivAt (fun t ↦ (Real.sqrt (g t))⁻¹) 0 0 := by
    refine ((hg_deriv.sqrt (ne_of_gt (hg_pos 0))).inv
      (ne_of_gt (Real.sqrt_pos.mpr (hg_pos 0)))).congr_deriv ?_
    simp
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ s + t • w) w 0 := by
    refine ((hasDerivAt_const (0 : ℝ) s).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const w)).congr_deriv ?_
    simp
  have hc_deriv : HasDerivAt c w 0 := by
    have h0 : g 0 = 1 := by simp [hg_val]
    refine (hsqrt_deriv.smul hlin_deriv).congr_deriv ?_
    simp [h0]
  have hc0 : c 0 = s := by
    have h0 : g 0 = 1 := by simp [hg_val]
    simp [c, h0]
  have hfc : HasFDerivAt f (fderiv ℝ f (c 0)) (c 0) := (hf (c 0)).hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (c t)) (fderiv ℝ f s w) 0 := by
    have h1 := hfc.comp_hasDerivAt 0 hc_deriv
    rwa [hc0] at h1
  have hzero_fun : (fun t ↦ f (c t)) = fun _ ↦ 0 := funext fun t ↦ hvan (c t) (hc_sphere t)
  rw [hzero_fun] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : F))

/-- Smooth vector fields on `ℝ³` tangent to the unit sphere `𝕊²`. -/
structure SphereVectorField where
  /-- Underlying smooth vector field on `ℝ³`. -/
  toFun : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Smoothness on `ℝ³`. -/
  contDiff' : ContDiff ℝ ⊤ toFun
  /-- Tangency to `𝕊²`. -/
  tangent' : ∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ⟪toFun s, s⟫_ℝ = 0

/-- Equivalence of smooth tangent vector fields agreeing pointwise on `𝕊²`. -/
@[expose] def SphereVectorField.setoid : Setoid SphereVectorField where
  r V W := ∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, V.toFun s = W.toFun s
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h s hs ↦ (h s hs).symm,
    fun h₁ h₂ s hs ↦ (h₁ s hs).trans (h₂ s hs)⟩

instance : Setoid SphereVectorField := SphereVectorField.setoid

/-- The Lie algebra `χ(𝕊²)` of smooth tangent vector fields on `𝕊²`, equipped with the bracket
`[V, W](s) = dV(s)(W(s)) - dW(s)(V(s))`. -/
abbrev SphereVF := Quotient SphereVectorField.setoid

/-- Raw Lie bracket `[V, W](x) = dV(x)(W(x)) - dW(x)(V(x))` of smooth tangent vector fields. -/
noncomputable def SphereVectorField.bracket (V W : SphereVectorField) : SphereVectorField where
  toFun x := fderiv ℝ V.toFun x (W.toFun x) - fderiv ℝ W.toFun x (V.toFun x)
  contDiff' :=
    ((V.contDiff'.fderiv_right le_top).clm_apply W.contDiff').sub
      ((W.contDiff'.fderiv_right le_top).clm_apply V.contDiff')
  tangent' s hs := by
    have horth (U Z : SphereVectorField) :
        ⟪fderiv ℝ U.toFun s (Z.toFun s), s⟫_ℝ + ⟪U.toFun s, Z.toFun s⟫_ℝ = 0 := by
      have hd : Differentiable ℝ (fun x ↦ ⟪U.toFun x, x⟫_ℝ) :=
        (U.contDiff'.differentiable (by simp)).inner ℝ differentiable_id
      have h0 := fderiv_eq_zero_of_eq_zero_on_sphere hd hs (Z.tangent' s hs) U.tangent'
      have hfd : HasFDerivAt (fun x ↦ ⟪U.toFun x, x⟫_ℝ)
          (fderivInnerCLM ℝ (U.toFun s, s) ∘SL
            (fderiv ℝ U.toFun s).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) s :=
        ((U.contDiff'.differentiable (by simp) s).hasFDerivAt).inner ℝ (hasFDerivAt_id s)
      rw [hfd.fderiv] at h0
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at h0
      linarith
    have h1 := horth V W
    have h2 := horth W V
    rw [inner_sub_left, real_inner_comm (W.toFun s) (V.toFun s)] at *
    linarith

/-- Congruence of `SphereVectorField.bracket` under equality on `𝕊²`. -/
theorem SphereVectorField.bracket_congr {V₁ V₂ W₁ W₂ : SphereVectorField}
    (hV : ∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, V₁.toFun s = V₂.toFun s)
    (hW : ∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W₁.toFun s = W₂.toFun s) :
    ∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (V₁.bracket W₁).toFun s = (V₂.bracket W₂).toFun s := by
  intro s hs
  dsimp [SphereVectorField.bracket]
  have hdV : fderiv ℝ V₁.toFun s (W₁.toFun s) = fderiv ℝ V₂.toFun s (W₂.toFun s) := by
    rw [hW s hs]
    have hdiff : Differentiable ℝ (V₁.toFun - V₂.toFun) :=
      (V₁.contDiff'.differentiable (by simp)).sub (V₂.contDiff'.differentiable (by simp))
    have h0 := fderiv_eq_zero_of_eq_zero_on_sphere hdiff hs (W₂.tangent' s hs)
      (fun y hy ↦ sub_eq_zero.mpr (hV y hy))
    rw [fderiv_sub (V₁.contDiff'.differentiable (by simp) s)
      (V₂.contDiff'.differentiable (by simp) s)] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  have hdW : fderiv ℝ W₁.toFun s (V₁.toFun s) = fderiv ℝ W₂.toFun s (V₂.toFun s) := by
    rw [hV s hs]
    have hdiff : Differentiable ℝ (W₁.toFun - W₂.toFun) :=
      (W₁.contDiff'.differentiable (by simp)).sub (W₂.contDiff'.differentiable (by simp))
    have h0 := fderiv_eq_zero_of_eq_zero_on_sphere hdiff hs (V₂.tangent' s hs)
      (fun y hy ↦ sub_eq_zero.mpr (hW y hy))
    rw [fderiv_sub (W₁.contDiff'.differentiable (by simp) s)
      (W₂.contDiff'.differentiable (by simp) s)] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  rw [hdV, hdW]

/-- The induced vector field `inducedField A` is smooth on `ℝ³`. -/
theorem contDiff_inducedField (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (inducedField A) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ L x) := L.contDiff
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪L x, x⟫_ℝ) :=
    h1.inner ℝ contDiff_id
  exact h1.sub (h2.smul contDiff_id)

noncomputable instance : Zero SphereVF where
  zero := Quotient.mk SphereVectorField.setoid ⟨0, contDiff_const, fun _ _ ↦ by simp⟩

noncomputable instance : Add SphereVF where
  add := Quotient.map₂ (fun V W ↦ ⟨V.toFun + W.toFun, V.contDiff'.add W.contDiff',
    fun s hs ↦ by simp [inner_add_left, V.tangent' s hs, W.tangent' s hs]⟩)
    (fun _ _ hV _ _ hW s hs ↦ by simp [hV s hs, hW s hs])

noncomputable instance : Neg SphereVF where
  neg := Quotient.map (fun V ↦ ⟨-V.toFun, V.contDiff'.neg,
    fun s hs ↦ by simp [inner_neg_left, V.tangent' s hs]⟩)
    (fun _ _ hV s hs ↦ by simp [hV s hs])

noncomputable instance : Sub SphereVF where
  sub := Quotient.map₂ (fun V W ↦ ⟨V.toFun - W.toFun, V.contDiff'.sub W.contDiff',
    fun s hs ↦ by simp [inner_sub_left, V.tangent' s hs, W.tangent' s hs]⟩)
    (fun _ _ hV _ _ hW s hs ↦ by simp [hV s hs, hW s hs])

noncomputable instance : SMul ℝ SphereVF where
  smul c := Quotient.map (fun V ↦ ⟨c • V.toFun, contDiff_const.smul V.contDiff',
    fun s hs ↦ by simp [inner_smul_left, V.tangent' s hs]⟩)
    (fun _ _ hV s hs ↦ by simp [hV s hs])

noncomputable instance : Bracket SphereVF SphereVF where
  bracket := Quotient.map₂ SphereVectorField.bracket
    (fun _ _ hV _ _ hW ↦ SphereVectorField.bracket_congr hV hW)

noncomputable instance : AddCommGroup SphereVF where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    apply Quotient.sound
    intro s _
    exact add_assoc (a.toFun s) (b.toFun s) (c.toFun s)
  zero_add := by
    rintro ⟨a⟩
    apply Quotient.sound
    intro s _
    exact zero_add (a.toFun s)
  add_zero := by
    rintro ⟨a⟩
    apply Quotient.sound
    intro s _
    exact add_zero (a.toFun s)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by
    rintro ⟨a⟩
    apply Quotient.sound
    intro s _
    exact neg_add_cancel (a.toFun s)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    apply Quotient.sound
    intro s _
    exact add_comm (a.toFun s) (b.toFun s)
  sub_eq_add_neg := by
    rintro ⟨a⟩ ⟨b⟩
    apply Quotient.sound
    intro s _
    exact sub_eq_add_neg (a.toFun s) (b.toFun s)

noncomputable instance : Module ℝ SphereVF where
  one_smul := by
    rintro ⟨a⟩
    apply Quotient.sound
    intro s _
    exact one_smul ℝ (a.toFun s)
  mul_smul := by
    intro r s
    rintro ⟨a⟩
    apply Quotient.sound
    intro x _
    exact mul_smul r s (a.toFun x)
  smul_zero := by
    intro r
    apply Quotient.sound
    intro s _
    exact smul_zero r
  smul_add := by
    intro r
    rintro ⟨a⟩ ⟨b⟩
    apply Quotient.sound
    intro s _
    exact smul_add r (a.toFun s) (b.toFun s)
  add_smul := by
    intro r s
    rintro ⟨a⟩
    apply Quotient.sound
    intro x _
    exact add_smul r s (a.toFun x)
  zero_smul := by
    rintro ⟨a⟩
    apply Quotient.sound
    intro s _
    exact zero_smul ℝ (a.toFun s)

noncomputable instance : LieRing SphereVF where
  add_lie := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    apply Quotient.sound
    intro s _
    change fderiv ℝ (u.toFun + v.toFun) s (w.toFun s) -
        fderiv ℝ w.toFun s ((u.toFun + v.toFun) s) =
      (fderiv ℝ u.toFun s (w.toFun s) - fderiv ℝ w.toFun s (u.toFun s)) +
        (fderiv ℝ v.toFun s (w.toFun s) - fderiv ℝ w.toFun s (v.toFun s))
    rw [fderiv_add (u.contDiff'.differentiable (by simp) s)
      (v.contDiff'.differentiable (by simp) s)]
    simp only [Pi.add_apply, add_apply, map_add]
    abel
  lie_add := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    apply Quotient.sound
    intro s _
    change fderiv ℝ u.toFun s ((v.toFun + w.toFun) s) -
        fderiv ℝ (v.toFun + w.toFun) s (u.toFun s) =
      (fderiv ℝ u.toFun s (v.toFun s) - fderiv ℝ v.toFun s (u.toFun s)) +
        (fderiv ℝ u.toFun s (w.toFun s) - fderiv ℝ w.toFun s (u.toFun s))
    rw [fderiv_add (v.contDiff'.differentiable (by simp) s)
      (w.contDiff'.differentiable (by simp) s)]
    simp only [Pi.add_apply, add_apply, map_add]
    abel
  lie_self := by
    rintro ⟨v⟩
    apply Quotient.sound
    intro s _
    exact sub_self _
  leibniz_lie := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    apply Quotient.sound
    intro s _
    have hu2 : ContDiffAt ℝ (minSmoothness ℝ 2) u.toFun s :=
      (u.contDiff'.of_le le_top).contDiffAt
    have hv2 : ContDiffAt ℝ (minSmoothness ℝ 2) v.toFun s :=
      (v.contDiff'.of_le le_top).contDiffAt
    have hw2 : ContDiffAt ℝ (minSmoothness ℝ 2) w.toFun s :=
      (w.contDiff'.of_le le_top).contDiffAt
    have hjac := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) le_rfl hu2 hv2 hw2
    change (u.bracket (v.bracket w)).toFun s =
      ((u.bracket v).bracket w).toFun s + (v.bracket (u.bracket w)).toFun s
    dsimp [SphereVectorField.bracket] at hjac ⊢
    simp only [VectorField.lieBracket_eq] at hjac
    have hneg_uv : (fun x ↦ fderiv ℝ v.toFun x (u.toFun x) - fderiv ℝ u.toFun x (v.toFun x)) =
        -(fun x ↦ fderiv ℝ u.toFun x (v.toFun x) - fderiv ℝ v.toFun x (u.toFun x)) := by
      ext x; simp [neg_sub]
    have hneg_vw : (fun x ↦ fderiv ℝ w.toFun x (v.toFun x) - fderiv ℝ v.toFun x (w.toFun x)) =
        -(fun x ↦ fderiv ℝ v.toFun x (w.toFun x) - fderiv ℝ w.toFun x (v.toFun x)) := by
      ext x; simp [neg_sub]
    have hneg_uw : (fun x ↦ fderiv ℝ w.toFun x (u.toFun x) - fderiv ℝ u.toFun x (w.toFun x)) =
        -(fun x ↦ fderiv ℝ u.toFun x (w.toFun x) - fderiv ℝ w.toFun x (u.toFun x)) := by
      ext x; simp [neg_sub]
    rw [hneg_uv, hneg_vw, hneg_uw, fderiv_neg, fderiv_neg, fderiv_neg] at hjac
    simp only [neg_apply, map_sub] at hjac ⊢
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i) hjac
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hi ⊢
    linarith [hi]

noncomputable instance : LieAlgebra ℝ SphereVF where
  lie_smul := by
    intro c
    refine Quotient.ind₂ (motive := fun x y : SphereVF ↦ ⁅x, c • y⁆ = c • ⁅x, y⁆) fun v w ↦ ?_
    apply Quotient.sound
    intro s _
    change fderiv ℝ v.toFun s ((c • w.toFun) s) -
        fderiv ℝ (c • w.toFun) s (v.toFun s) =
      c • (fderiv ℝ v.toFun s (w.toFun s) - fderiv ℝ w.toFun s (v.toFun s))
    rw [fderiv_const_smul (w.contDiff'.differentiable (by simp) s)]
    simp only [Pi.smul_apply, smul_apply, map_smul, smul_sub]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Proposition 2.1**: The map `Φ : gl(3, ℝ) → χ(𝕊²)` sending `A` to
`h_A` is a homomorphism of Lie algebras, with `Φ(1) = 0`. -/
noncomputable def inducedFieldLieHom : Matrix (Fin 3) (Fin 3) ℝ →ₗ⁅ℝ⁆ SphereVF where
  toFun A := Quotient.mk SphereVectorField.setoid ⟨inducedField A, contDiff_inducedField A,
    fun _ hs ↦ inner_inducedField_self A hs⟩
  map_add' A B := Quotient.sound fun s _ ↦ inducedField_add A B s
  map_smul' c A := Quotient.sound fun s _ ↦ inducedField_smul c A s
  map_lie' {A B} := Quotient.sound fun _ _ ↦ (inducedField_lieBracket A B).symm

/-- Evaluation formula for `inducedFieldLieHom A` as a quotient class in `SphereVF`. -/
theorem inducedFieldLieHom_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    inducedFieldLieHom A = Quotient.mk SphereVectorField.setoid
      ⟨inducedField A, contDiff_inducedField A, fun _ hs ↦ inner_inducedField_self A hs⟩ := by
  unfold inducedFieldLieHom
  rfl

/-- **Lemma 2.2** in `SphereVF`: the Lie homomorphism `inducedFieldLieHom`
intertwines the matrix commutator with the Lie bracket on `SphereVF`. -/
theorem inducedFieldLieHom_lie (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    inducedFieldLieHom ⁅A, B⁆ = ⁅inducedFieldLieHom A, inducedFieldLieHom B⁆ :=
  inducedFieldLieHom.map_lie A B

@[simp]
theorem inducedFieldLieHom_one : inducedFieldLieHom 1 = 0 :=
  Quotient.sound fun _ hs ↦ inducedField_one hs

/-- **Proposition 2.2**: For `x ∈ ℝ³ \ {0}` and `s = ‖x‖⁻¹ • x ∈ 𝕊²`,
`{x, Ax, Bx}` is linearly independent in `ℝ³` if and only if `{h_A(s), h_B(s)}` is linearly
independent in `T_s 𝕊²`. -/
theorem linearIndependent_inducedField_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    LinearIndependent ℝ ![x, Matrix.toEuclideanLin A x, Matrix.toEuclideanLin B x] ↔
      LinearIndependent ℝ ![inducedField A ((‖x‖⁻¹) • x), inducedField B ((‖x‖⁻¹) • x)] := by
  set s : EuclideanSpace ℝ (Fin 3) := (‖x‖⁻¹) • x
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [s, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hs_ne : s ≠ 0 := by
    rintro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hs
    norm_num at hs
  rw [← not_iff_not]
  constructor
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep ⊢
    rcases hdep with ⟨g, hsum, i, hi⟩
    rw [Fin.sum_univ_three] at hsum
    change g 0 • x + g 1 • Matrix.toEuclideanLin A x + g 2 • Matrix.toEuclideanLin B x = 0 at hsum
    have hlin_s :
        g 0 • s + g 1 • Matrix.toEuclideanLin A s + g 2 • Matrix.toEuclideanLin B s = 0 := by
      have : (‖x‖⁻¹) • (g 0 • x + g 1 • Matrix.toEuclideanLin A x +
          g 2 • Matrix.toEuclideanLin B x) = 0 := by rw [hsum, smul_zero]
      simp only [smul_add] at this
      have h0 : (‖x‖⁻¹) • (g 0 • x) = g 0 • s := by
        dsimp [s]
        rw [smul_comm]
      have h1 : (‖x‖⁻¹) • (g 1 • Matrix.toEuclideanLin A x) = g 1 • Matrix.toEuclideanLin A s := by
        dsimp [s]
        rw [map_smul, smul_comm]
      have h2 : (‖x‖⁻¹) • (g 2 • Matrix.toEuclideanLin B x) = g 2 • Matrix.toEuclideanLin B s := by
        dsimp [s]
        rw [map_smul, smul_comm]
      rw [h0, h1, h2] at this
      exact this
    have hind : g 1 • inducedField A s + g 2 • inducedField B s = 0 := by
      have h0 := congrArg (fun v ↦ v - ⟪v, s⟫_ℝ • s) hlin_s
      simp only [zero_sub, inner_zero_left, zero_smul, add_sub_assoc, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_of_mem_sphere hs,
        mul_one, add_smul, mul_smul] at h0
      rw [inducedField_def, inducedField_def, smul_sub, smul_sub]
      abel_nf at h0 ⊢
      exact h0
    refine ⟨![g 1, g 2], ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      exact hind
    · fin_cases i
      · by_cases hg1 : g 1 = 0
        · refine ⟨1, ?_⟩
          change g 2 ≠ 0
          intro hg2
          rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at hlin_s
          exact hlin_s.elim hi hs_ne
        · exact ⟨0, hg1⟩
      · exact ⟨0, hi⟩
      · exact ⟨1, hi⟩
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep ⊢
    rcases hdep with ⟨g, hsum, j, hj⟩
    rw [Fin.sum_univ_two] at hsum
    change g 0 • inducedField A s + g 1 • inducedField B s = 0 at hsum
    have heq : inducedField (g 0 • A + g 1 • B) s = 0 := by
      simpa [inducedField_add, inducedField_smul] using hsum
    obtain ⟨lam, hlam⟩ := (inducedField_eq_zero_iff_eigenvector (g 0 • A + g 1 • B) hs).mp heq
    have hlam_x : Matrix.toEuclideanLin (g 0 • A + g 1 • B) x = lam • x := by
      have hx_eq : x = ‖x‖ • s := by simp [s, smul_smul, mul_inv_cancel₀ hnorm_ne]
      rw [hx_eq, map_smul, hlam, smul_comm]
    refine ⟨![-lam, g 0, g 1], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change (-lam) • x + g 0 • Matrix.toEuclideanLin A x + g 1 • Matrix.toEuclideanLin B x = 0
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at hlam_x
      rw [neg_smul, ← hlam_x]
      abel
    · fin_cases j
      · exact ⟨1, hj⟩
      · exact ⟨2, hj⟩

/-- **Observation 2.1**: If `x₀ ≠ 0` is an eigenvector of `A` or `B`, then
`{h_A(s), h_B(s)}` is linearly dependent at `s = ‖x₀‖⁻¹ • x₀ ∈ 𝕊²`. -/
theorem not_linearIndependent_inducedField_of_eigenvector (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ≠ 0)
    (heig : (∃ lam : ℝ, Matrix.toEuclideanLin A x₀ = lam • x₀) ∨
      (∃ lam : ℝ, Matrix.toEuclideanLin B x₀ = lam • x₀)) :
    ¬ LinearIndependent ℝ ![inducedField A ((‖x₀‖⁻¹) • x₀), inducedField B ((‖x₀‖⁻¹) • x₀)] := by
  rw [← linearIndependent_inducedField_iff A B hx₀, Fintype.not_linearIndependent_iff]
  rcases heig with ⟨lam, hlam⟩ | ⟨lam, hlam⟩
  · refine ⟨![-lam, 1, 0], ?_, ⟨1, by simp⟩⟩
    rw [Fin.sum_univ_three]
    change (-lam) • x₀ + (1 : ℝ) • Matrix.toEuclideanLin A x₀ +
      (0 : ℝ) • Matrix.toEuclideanLin B x₀ = 0
    simp [hlam]
  · refine ⟨![-lam, 0, 1], ?_, ⟨2, by simp⟩⟩
    rw [Fin.sum_univ_three]
    change (-lam) • x₀ + (0 : ℝ) • Matrix.toEuclideanLin A x₀ +
      (1 : ℝ) • Matrix.toEuclideanLin B x₀ = 0
    simp [hlam]

/-- **Observation 2.1**: If `x₀ ≠ 0` is an eigenvector of `A` or `B`, then
`h_A(s) = 0` or `h_B(s) = 0` at `s = ‖x₀‖⁻¹ • x₀ ∈ 𝕊²`. -/
theorem inducedField_eq_zero_or_of_eigenvector (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ≠ 0)
    (heig : (∃ lam : ℝ, Matrix.toEuclideanLin A x₀ = lam • x₀) ∨
      (∃ lam : ℝ, Matrix.toEuclideanLin B x₀ = lam • x₀)) :
    inducedField A ((‖x₀‖⁻¹) • x₀) = 0 ∨ inducedField B ((‖x₀‖⁻¹) • x₀) = 0 := by
  have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hs : (‖x₀‖⁻¹) • x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnorm_ne]
  rcases heig with ⟨lam, hlam⟩ | ⟨lam, hlam⟩
  · left
    refine (inducedField_eq_zero_iff_eigenvector A hs).mpr ⟨lam, ?_⟩
    rw [map_smul, hlam, smul_comm]
  · right
    refine (inducedField_eq_zero_iff_eigenvector B hs).mpr ⟨lam, ?_⟩
    rw [map_smul, hlam, smul_comm]

/-- **Radial projection ODE**: If `x : ℝ → ℝ³` satisfies `x'(t) = (A + u B) x(t)`
at `t` with `x(t) ≠ 0`, then `s(t) = ‖x(t)‖⁻¹ • x(t) ∈ 𝕊²` satisfies
`s'(t) = h_A(s(t)) + u • h_B(s(t))`. -/
theorem hasDerivAt_radialProj_of_bilinear {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t u : ℝ} (hx0 : x t ≠ 0)
    (hderiv : HasDerivAt x (Matrix.toEuclideanLin (A + u • B) (x t)) t) :
    HasDerivAt (fun τ ↦ (‖x τ‖⁻¹) • x τ)
      (inducedField A ((‖x t‖⁻¹) • x t) + u • inducedField B ((‖x t‖⁻¹) • x t)) t := by
  have hnorm_ne : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hnorm_pos : 0 < ‖x t‖ := norm_pos_iff.mpr hx0
  have hsq : HasDerivAt (fun τ ↦ ⟪x τ, x τ⟫_ℝ)
      (2 * ⟪Matrix.toEuclideanLin (A + u • B) (x t), x t⟫_ℝ) t := by
    convert hderiv.inner ℝ hderiv using 1
    rw [real_inner_comm (x t) _]
    ring
  have hsq_eq : (fun τ ↦ ⟪x τ, x τ⟫_ℝ) = (fun τ ↦ ‖x τ‖ ^ 2) :=
    funext fun τ ↦ real_inner_self_eq_norm_sq (x τ)
  rw [hsq_eq] at hsq
  have hnorm_sq_pos : 0 < ‖x t‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (‖x τ‖ ^ 2))
      ((2 * ⟪Matrix.toEuclideanLin (A + u • B) (x t), x t⟫_ℝ) / (2 * Real.sqrt (‖x t‖ ^ 2))) t :=
    hsq.sqrt (ne_of_gt hnorm_sq_pos)
  have hsqrt_eq : (fun τ ↦ Real.sqrt (‖x τ‖ ^ 2)) = (fun τ ↦ ‖x τ‖) :=
    funext fun τ ↦ Real.sqrt_sq (norm_nonneg (x τ))
  rw [hsqrt_eq, Real.sqrt_sq (norm_nonneg (x t))] at hsqrt
  have hinv : HasDerivAt (fun τ ↦ ‖x τ‖⁻¹)
      (-((2 * ⟪Matrix.toEuclideanLin (A + u • B) (x t), x t⟫_ℝ) / (2 * ‖x t‖)) / ‖x t‖ ^ 2) t :=
    hsqrt.inv hnorm_ne
  have hprod := hinv.smul hderiv
  convert hprod using 1
  set s := (‖x t‖⁻¹) • x t
  rw [← inducedField_smul u B s, ← inducedField_add A (u • B) s, inducedField_def]
  have hL : Matrix.toEuclideanLin (A + u • B) s =
      (‖x t‖⁻¹) • Matrix.toEuclideanLin (A + u • B) (x t) := by
    dsimp [s]
    rw [map_smul]
  rw [hL, inner_smul_left, RCLike.conj_to_real]
  dsimp [s]
  rw [inner_smul_right, sub_eq_add_neg, ← neg_smul, smul_smul]
  congr 1
  congr 1
  field_simp [hnorm_ne]

end Papers.arxiv_2506_07749
