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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2506_07749.InducedVectorField
public import Papers.arxiv_2506_07749.LARC

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Trajectories and Eigenvalue Analysis on the Two-Sphere

Formalizes Section 3 (characteristic polynomial, eigenvector computation, explicit trajectories for
`u = 0` and `u ≠ 0`, equatorial circle trajectories, pole-reaching controls, and linear
skew-symmetric ODE uniqueness) of Colque-Choquecallata, Cruz-Mullisaca, and Patty-Yujra,
*Controllability of induced bilinear systems on the sphere* (`arXiv:2506.07749`, 2025).

## Main declarations

* `Papers.arxiv_2506_07749.alpha`, `Papers.arxiv_2506_07749.beta`: spectral parameters
  `α = b₂² + b₃²` and `β = √((a + u b₁)² + (u b₂)² + (u b₃)²)`.
* `Papers.arxiv_2506_07749.charpoly_canonicalPair`: characteristic polynomial
  `λ (λ² + (a + u b₁)² + (u b₂)² + (u b₃)²)` of `A + u B` in canonical skew-symmetric form.
* `Papers.arxiv_2506_07749.trajZeroGeneral`, `Papers.arxiv_2506_07749.trajZero`,
  `Papers.arxiv_2506_07749.dist_trajZero_center`,
  `Papers.arxiv_2506_07749.exists_pos_trajZero_eq`:
  explicit horizontal-circle trajectories for `u = 0` and positive-time reachability between any
  two sphere points of equal third coordinate.
* `Papers.arxiv_2506_07749.trajNonzeroGeneral`, `Papers.arxiv_2506_07749.trajEquatorial`:
  explicit trajectories for `u ≠ 0`, including the `b₃`-free equatorial trajectory starting at
  `eqPoint b₂ b₃ = (b₃ / √α, -b₂ / √α, 0)`.
* `Papers.arxiv_2506_07749.trajEquatorial_pi_div_beta_case1`,
  `Papers.arxiv_2506_07749.trajEquatorial_pi_div_beta_case2`,
  `Papers.arxiv_2506_07749.exists_pole_reaching_traj`: explicit nonzero controls steering
  equatorial points to `(0, 0, 1)` and `(0, 0, -1)` at time `T = π / β`.
* `Papers.arxiv_2506_07749.eq_of_hasDerivAt_skewSymmetric`: uniqueness and norm invariance for
  solutions of `γ'(t) = C γ(t)` with `Cᵀ = -C`.

## Source correspondence

* `paper_MColque_ECruz_VPatty_2025.tex`: `\label{sistemajordan1}`, and Cases 1–2 of
  `\label{teocontrol}` (lines 411–576).

## Formalization Notes

* Line 420 prints `\beta := \sqrt{(a+ub_1)^2 + (ub_2^2) + (ub_3)^2}` (`u b₂²` instead of
  `(u b₂)²`); `charpoly_canonicalPair` and every subsequent use require `(u b₂)²`.
* Line 537 writes `u` instead of `u²` in the second coordinate of `P₀` (disproved for `u = 2` in
  `paper_center_not_equidistant`), and line 539 gives radius `|a₀ (a + u b₁) / (b₃ β)|` missing
  a factor of `√α` (disproved for `α = 2` in `paper_radius_false_of_alpha_ne_one`).

## Formalization notes

* Lines 527–540 and 557–562 write `a₀ = b₃ / √α` and divide by `b₃` under only
  `α = b₂² + b₃² ≠ 0`; canceling `a₀ / b₃ = 1 / √α` algebraically eliminates `b₃` from
  denominators so `trajEquatorial` and all downstream results hold uniformly for every
  `(b₂, b₃) ≠ (0, 0)`, including `b₃ = 0` (where the literal unsimplified formula
  `trajNonzeroEqPaper` evaluates to `0` under Lean's totalized division).
-/

public section

namespace Papers.arxiv_2506_07749

open scoped InnerProductSpace Matrix

private lemma skewAB_transpose (a b₁ b₂ b₃ u : ℝ) :
    (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)ᵀ =
      -(canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, canonicalSkewA_transpose,
    canonicalSkewB_transpose]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma toEuclideanLin_skewA (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (canonicalSkewA a) x =
      WithLp.toLp 2 ![a * x 1, -(a * x 0), 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, canonicalSkewA_apply]

private lemma toEuclideanLin_skewB (b₁ b₂ b₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (canonicalSkewB b₁ b₂ b₃) x =
      WithLp.toLp 2
        ![b₁ * x 1 + b₂ * x 2, -(b₁ * x 0) + b₃ * x 2, -(b₂ * x 0) - b₃ * x 1] := by
  ext i
  fin_cases i
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, canonicalSkewB_apply]
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, canonicalSkewB_apply, neg_mul]
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, canonicalSkewB_apply, sub_eq_add_neg, neg_mul]

private lemma toEuclideanLin_skewAB (a b₁ b₂ b₃ u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃) x =
      WithLp.toLp 2
        ![(a + u * b₁) * x 1 + u * b₂ * x 2,
          -(a + u * b₁) * x 0 + u * b₃ * x 2,
          -(u * b₂) * x 0 - u * b₃ * x 1] := by
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_skewA, toEuclideanLin_skewB]
  ext i
  fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp
      ring

private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (F := EuclideanSpace ℝ (Fin 3))
      (fun τ ↦ WithLp.toLp 2 ![f₀ τ, f₁ τ, f₂ τ])
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  let e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun τ (i : Fin 3) ↦ ![f₀ τ, f₁ τ, f₂ τ] i) ![d₀, d₁, d₂] t :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  change HasDerivAt (F := EuclideanSpace ℝ (Fin 3))
    (fun τ ↦ e (fun i ↦ ![f₀ τ, f₁ τ, f₂ τ] i)) (e ![d₀, d₁, d₂]) t
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-! ### Spectral parameters, characteristic polynomial, and eigenvectors -/

/-- Squared off-diagonal parameter `α = b₂² + b₃²` governing `[A, B] ≠ 0`. -/
def alpha (b₂ b₃ : ℝ) : ℝ := b₂ ^ 2 + b₃ ^ 2

theorem alpha_def (b₂ b₃ : ℝ) : alpha b₂ b₃ = b₂ ^ 2 + b₃ ^ 2 := by
  unfold alpha; rfl

theorem alpha_nonneg (b₂ b₃ : ℝ) : 0 ≤ alpha b₂ b₃ := by
  rw [alpha_def]
  positivity

theorem alpha_pos_iff (b₂ b₃ : ℝ) : 0 < alpha b₂ b₃ ↔ alpha b₂ b₃ ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨alpha_nonneg b₂ b₃, h.symm⟩⟩

/-- Frequency parameter `β = √((a + u b₁)² + (u b₂)² + (u b₃)²)` of `A + u B`. -/
noncomputable def beta (a b₁ b₂ b₃ u : ℝ) : ℝ :=
  Real.sqrt ((a + u * b₁) ^ 2 + (u * b₂) ^ 2 + (u * b₃) ^ 2)

theorem beta_def (a b₁ b₂ b₃ u : ℝ) :
    beta a b₁ b₂ b₃ u = Real.sqrt ((a + u * b₁) ^ 2 + (u * b₂) ^ 2 + (u * b₃) ^ 2) := by
  unfold beta; rfl

theorem beta_nonneg (a b₁ b₂ b₃ u : ℝ) : 0 ≤ beta a b₁ b₂ b₃ u := by
  rw [beta_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem beta_sq (a b₁ b₂ b₃ u : ℝ) :
    beta a b₁ b₂ b₃ u ^ 2 = (a + u * b₁) ^ 2 + (u * b₂) ^ 2 + (u * b₃) ^ 2 := by
  rw [beta_def, Real.sq_sqrt (by positivity)]

theorem beta_sq_eq_alpha (a b₁ b₂ b₃ u : ℝ) :
    beta a b₁ b₂ b₃ u ^ 2 = (a + u * b₁) ^ 2 + u ^ 2 * alpha b₂ b₃ := by
  rw [beta_sq, alpha_def]
  ring

theorem beta_pos_of_ne_zero (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0) (hα : alpha b₂ b₃ ≠ 0) :
    0 < beta a b₁ b₂ b₃ u := by
  rw [beta_def, Real.sqrt_pos]
  have hα_pos : 0 < alpha b₂ b₃ := (alpha_pos_iff b₂ b₃).mpr hα
  have hu_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have h1 : 0 ≤ (a + u * b₁) ^ 2 := sq_nonneg _
  have h2 : (a + u * b₁) ^ 2 + (u * b₂) ^ 2 + (u * b₃) ^ 2 =
      (a + u * b₁) ^ 2 + u ^ 2 * alpha b₂ b₃ := by rw [alpha_def]; ring
  rw [h2]
  nlinarith [mul_pos hu_pos hα_pos]

@[simp]
theorem beta_zero_right {a : ℝ} (ha : 0 ≤ a) (b₁ b₂ b₃ : ℝ) :
    beta a b₁ b₂ b₃ 0 = a := by
  simp [beta_def, Real.sqrt_sq ha]

/-- Witness that the literal print expression `√((a + u b₁)² + u b₂² + (u b₃)²)` differs from
`beta a b₁ b₂ b₃ u` at `a = 1, b₁ = 0, b₂ = 1, b₃ = 0, u = 2`. -/
theorem beta_typo_discrepancy :
    Real.sqrt ((1 + 2 * 0) ^ 2 + 2 * 1 ^ 2 + (2 * 0) ^ 2) ≠ beta 1 0 1 0 2 := by
  intro h
  have hsq := congrArg (· ^ 2) h
  norm_num [beta_def] at hsq

/-- Characteristic polynomial of `A + u B` in canonical skew-symmetric form is
`X * (X ^ 2 + C ((a + u * b₁) ^ 2 + (u * b₂) ^ 2 + (u * b₃) ^ 2))`. -/
theorem charpoly_canonicalPair (a b₁ b₂ b₃ u : ℝ) :
    (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 2 + Polynomial.C (beta a b₁ b₂ b₃ u ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
    canonicalSkewA_apply, canonicalSkewB_apply, smul_eq_mul, beta_sq, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_sub, zero_add, add_zero, mul_zero, Polynomial.C_0, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg]
  ring

/-- Canonical `0`-eigenvector `(0, 0, 1)` of `A` when `u = 0`. -/
def eigenvecZero0 : Fin 3 → ℝ := ![0, 0, 1]

theorem mulVec_eigenvecZero0 (a : ℝ) :
    canonicalSkewA a *ᵥ eigenvecZero0 = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, canonicalSkewA_apply, eigenvecZero0]

/-- Canonical `i a`-eigenvector `(-i, 1, 0)` of `A` over `ℂ`. -/
noncomputable def eigenvecZeroI : Fin 3 → ℂ := ![-Complex.I, 1, 0]

theorem mulVec_eigenvecZeroI (a : ℝ) :
    (canonicalSkewA a).map (algebraMap ℝ ℂ) *ᵥ eigenvecZeroI =
      (Complex.I * (a : ℂ)) • eigenvecZeroI := by
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      canonicalSkewA_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue]
    dsimp [eigenvecZeroI]
    change (0 : ℂ) * _ + (a : ℂ) * 1 + 0 * 0 = _
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      canonicalSkewA_apply, eigenvecZeroI, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    change (-a : ℝ) * (-Complex.I) + (0 : ℂ) * 1 + 0 * 0 = _
    push_cast
    ring
  · simp [Matrix.mulVec, dotProduct, canonicalSkewA_apply, eigenvecZeroI]

/-- Canonical `0`-eigenvector `(u b₃, -u b₂, a + u b₁)` of `A + u B` for any parameters. -/
def eigenvecNonzero0 (a b₁ b₂ b₃ u : ℝ) : Fin 3 → ℝ := ![u * b₃, -(u * b₂), a + u * b₁]

theorem mulVec_eigenvecNonzero0 (a b₁ b₂ b₃ u : ℝ) :
    (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃) *ᵥ
      eigenvecNonzero0 a b₁ b₂ b₃ u = 0 := by
  ext i
  fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, canonicalSkewA_apply,
        canonicalSkewB_apply, eigenvecNonzero0]
      ring

/-- Complex eigenvector `v₂ + i v₃` associated with `i β` when `u ≠ 0` and `α = b₂² + b₃² ≠ 0`. -/
noncomputable def eigenvecNonzeroI (a b₁ b₂ b₃ u : ℝ) : Fin 3 → ℂ :=
  ![(-(b₃ * (a + u * b₁)) / (u * alpha b₂ b₃) : ℂ) -
      Complex.I * (b₂ * beta a b₁ b₂ b₃ u / (u * alpha b₂ b₃)),
    ((b₂ * (a + u * b₁)) / (u * alpha b₂ b₃) : ℂ) -
      Complex.I * (b₃ * beta a b₁ b₂ b₃ u / (u * alpha b₂ b₃)),
    1]

theorem mulVec_eigenvecNonzeroI (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0) (hα : alpha b₂ b₃ ≠ 0) :
    (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃).map (algebraMap ℝ ℂ) *ᵥ
      eigenvecNonzeroI a b₁ b₂ b₃ u =
      (Complex.I * (beta a b₁ b₂ b₃ u : ℂ)) • eigenvecNonzeroI a b₁ b₂ b₃ u := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hαC : (alpha b₂ b₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hβsq : ((beta a b₁ b₂ b₃ u : ℂ)) ^ 2 =
      ((a + u * b₁ : ℂ)) ^ 2 + (u : ℂ) ^ 2 * (alpha b₂ b₃ : ℂ) := by
    exact_mod_cast beta_sq_eq_alpha a b₁ b₂ b₃ u
  have hα_def : (alpha b₂ b₃ : ℂ) = (b₂ : ℂ) ^ 2 + (b₃ : ℂ) ^ 2 := by
    exact_mod_cast alpha_def b₂ b₃
  ext i
  fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Fin.isValue,
        canonicalSkewA_apply, canonicalSkewB_apply]
      dsimp [eigenvecNonzeroI]
      push_cast
      field_simp [huC, hαC]
      ring_nf
      try rw [hβsq]
      rw [hα_def]
      try simp only [Complex.I_sq]
      ring

/-! ### Linear skew-symmetric ODE invariance and uniqueness -/

/-- Any global solution of `γ'(t) = C γ(t)` for a skew-symmetric matrix `Cᵀ = -C` has constant
Euclidean norm squared. -/
theorem norm_sq_const_of_hasDerivAt_skewSymmetric {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : Cᵀ = -C) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (Matrix.toEuclideanLin C (γ t)) t) (t t₀ : ℝ) :
    ‖γ t‖ ^ 2 = ‖γ t₀‖ ^ 2 := by
  let g : ℝ → ℝ := fun τ ↦ ⟪γ τ, γ τ⟫_ℝ
  have hg_deriv : ∀ τ, HasDerivAt g 0 τ := fun τ ↦ by
    have h1 := (hγ τ).inner ℝ (hγ τ)
    have h0 : ⟪Matrix.toEuclideanLin C (γ τ), γ τ⟫_ℝ = 0 :=
      inner_toEuclideanLin_self_of_skewSymmetric hC (γ τ)
    have h0' : ⟪γ τ, Matrix.toEuclideanLin C (γ τ)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact h0
    simpa [g, h0, h0'] using h1
  have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
  have hg_zero : ∀ τ, deriv g τ = 0 := fun τ ↦ (hg_deriv τ).deriv
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_zero t t₀
  simpa [g, real_inner_self_eq_norm_sq] using hconst

/-- Any global solution of `γ'(t) = C γ(t)` with `Cᵀ = -C` preserves Euclidean norm. -/
theorem norm_const_of_hasDerivAt_skewSymmetric {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : Cᵀ = -C) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (Matrix.toEuclideanLin C (γ t)) t) (t t₀ : ℝ) :
    ‖γ t‖ = ‖γ t₀‖ := by
  have hsq := norm_sq_const_of_hasDerivAt_skewSymmetric hC hγ t t₀
  nlinarith [norm_nonneg (γ t), norm_nonneg (γ t₀)]

/-- Any global solution of `γ'(t) = C γ(t)` with `Cᵀ = -C` starting on `𝕊²` remains on `𝕊²`. -/
theorem mem_sphere_of_hasDerivAt_skewSymmetric {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : Cᵀ = -C) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (Matrix.toEuclideanLin C (γ t)) t) {t₀ : ℝ}
    (hs₀ : γ t₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm] at hs₀ ⊢
  rw [norm_const_of_hasDerivAt_skewSymmetric hC hγ t t₀, hs₀]

/-- Uniqueness of solutions for the linear skew-symmetric ODE `γ'(t) = C γ(t)` on `ℝ`. -/
theorem eq_of_hasDerivAt_skewSymmetric {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : Cᵀ = -C) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ t, HasDerivAt γ₁ (Matrix.toEuclideanLin C (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (Matrix.toEuclideanLin C (γ₂ t)) t)
    {t₀ : ℝ} (heq : γ₁ t₀ = γ₂ t₀) (t : ℝ) :
    γ₁ t = γ₂ t := by
  have hdiff : ∀ τ, HasDerivAt (fun s ↦ γ₁ s - γ₂ s)
      (Matrix.toEuclideanLin C (γ₁ τ - γ₂ τ)) τ := fun τ ↦ by
    rw [map_sub]
    exact (h₁ τ).sub (h₂ τ)
  have hnorm := norm_const_of_hasDerivAt_skewSymmetric hC hdiff t t₀
  rw [heq, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

/-- Negating a solution of `γ'(t) = C γ(t)` yields another solution of the same linear ODE. -/
theorem hasDerivAt_neg_linear {C : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : HasDerivAt γ (Matrix.toEuclideanLin C (γ t)) t) :
    HasDerivAt (fun τ ↦ -γ τ) (Matrix.toEuclideanLin C (-γ t)) t := by
  rw [map_neg]
  exact hγ.neg

/-! ### Case `u = 0`: circular trajectories on horizontal latitudes -/

/-- General family of trajectories for `u = 0` parametrized by `(c₁, c₂, c₃)`. -/
noncomputable def trajZeroGeneral (a c₁ c₂ c₃ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![c₂ * Real.sin (a * t) - c₃ * Real.cos (a * t),
      c₂ * Real.cos (a * t) + c₃ * Real.sin (a * t),
      c₁]

theorem trajZeroGeneral_def (a c₁ c₂ c₃ t : ℝ) :
    trajZeroGeneral a c₁ c₂ c₃ t =
      WithLp.toLp 2
        ![c₂ * Real.sin (a * t) - c₃ * Real.cos (a * t),
          c₂ * Real.cos (a * t) + c₃ * Real.sin (a * t),
          c₁] := by
  unfold trajZeroGeneral; rfl

/-- Explicit trajectory `s(t; s₀, 0)` for control `u = 0` and initial condition `s₀`. -/
noncomputable def trajZero (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![s₀ 1 * Real.sin (a * t) + s₀ 0 * Real.cos (a * t),
      s₀ 1 * Real.cos (a * t) - s₀ 0 * Real.sin (a * t),
      s₀ 2]

theorem trajZero_def (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trajZero a s₀ t =
      WithLp.toLp 2
        ![s₀ 1 * Real.sin (a * t) + s₀ 0 * Real.cos (a * t),
          s₀ 1 * Real.cos (a * t) - s₀ 0 * Real.sin (a * t),
          s₀ 2] := by
  unfold trajZero; rfl

theorem trajZero_eq_general (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trajZero a s₀ t = trajZeroGeneral a (s₀ 2) (s₀ 1) (-s₀ 0) t := by
  ext i
  fin_cases i <;>
    simp [trajZero_def, trajZeroGeneral_def, sub_eq_add_neg, neg_mul, Matrix.cons_val_two]

@[simp]
theorem trajZero_zero (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) :
    trajZero a s₀ 0 = s₀ := by
  ext i
  fin_cases i <;> simp [trajZero_def, Matrix.cons_val_two]

@[simp]
theorem trajZero_third (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trajZero a s₀ t 2 = s₀ 2 := by
  simp [trajZero_def, Matrix.cons_val_two]

/-- Along `trajZero`, the sphere condition `s₀ ∈ 𝕊²` is preserved for all `t : ℝ`. -/
theorem trajZero_mem_sphere (a : ℝ) {s₀ : EuclideanSpace ℝ (Fin 3)}
    (hs₀ : s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    trajZero a s₀ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm] at hs₀ ⊢
  have hsq : ‖s₀‖ ^ 2 = 1 := by rw [hs₀, one_pow]
  have hsum : s₀ 0 ^ 2 + s₀ 1 ^ 2 + s₀ 2 ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    linarith
  have hsq' : ‖trajZero a s₀ t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    have htrig := Real.sin_sq_add_cos_sq (a * t)
    calc
      (s₀ 1 * Real.sin (a * t) + s₀ 0 * Real.cos (a * t)) ^ 2 +
          (s₀ 1 * Real.cos (a * t) - s₀ 0 * Real.sin (a * t)) ^ 2 + s₀ 2 ^ 2
        = (s₀ 0 ^ 2 + s₀ 1 ^ 2) * (Real.sin (a * t) ^ 2 + Real.cos (a * t) ^ 2) + s₀ 2 ^ 2 := by
          ring
      _ = s₀ 0 ^ 2 + s₀ 1 ^ 2 + s₀ 2 ^ 2 := by rw [htrig, mul_one]
      _ = 1 := hsum
  nlinarith [norm_nonneg (trajZero a s₀ t)]

/-- `trajZero a s₀` solves the ODE `s'(t) = A s(t)` at every `t : ℝ`. -/
theorem hasDerivAt_trajZero (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (trajZero a s₀)
      (Matrix.toEuclideanLin (canonicalSkewA a) (trajZero a s₀ t)) t := by
  have hlin : HasDerivAt (fun τ ↦ a * τ) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hsin : HasDerivAt (fun τ ↦ Real.sin (a * τ)) (Real.cos (a * t) * a) t :=
    hlin.sin
  have hcos : HasDerivAt (fun τ ↦ Real.cos (a * τ)) (-Real.sin (a * t) * a) t :=
    hlin.cos
  have h0 : HasDerivAt (fun τ ↦ s₀ 1 * Real.sin (a * τ) + s₀ 0 * Real.cos (a * τ))
      (a * (s₀ 1 * Real.cos (a * t) - s₀ 0 * Real.sin (a * t))) t := by
    convert ((hsin.const_mul (s₀ 1)).add (hcos.const_mul (s₀ 0))) using 1
    ring
  have h1 : HasDerivAt (fun τ ↦ s₀ 1 * Real.cos (a * τ) - s₀ 0 * Real.sin (a * τ))
      (-(a * (s₀ 1 * Real.sin (a * t) + s₀ 0 * Real.cos (a * t)))) t := by
    convert ((hcos.const_mul (s₀ 1)).sub (hsin.const_mul (s₀ 0))) using 1
    ring
  have h2 : HasDerivAt (fun _ : ℝ ↦ s₀ 2) 0 t := hasDerivAt_const t (s₀ 2)
  have ht := hasDerivAt_toLp_fin3 h0 h1 h2
  convert ht using 1
  · ext τ; simp [trajZero_def]
  · rw [toEuclideanLin_skewA]
    ext i
    fin_cases i <;> simp [trajZero_def, Matrix.cons_val_two]

/-- `trajZeroGeneral a c₁ c₂ c₃` solves the ODE `s'(t) = A s(t)` at every `t : ℝ`. -/
theorem hasDerivAt_trajZeroGeneral (a c₁ c₂ c₃ t : ℝ) :
    HasDerivAt (trajZeroGeneral a c₁ c₂ c₃)
      (Matrix.toEuclideanLin (canonicalSkewA a) (trajZeroGeneral a c₁ c₂ c₃ t)) t := by
  have hfun : trajZeroGeneral a c₁ c₂ c₃ = trajZero a (WithLp.toLp 2 ![-c₃, c₂, c₁]) := by
    ext τ i
    fin_cases i <;>
      simp [trajZeroGeneral_def, trajZero_def, sub_eq_add_neg, Matrix.cons_val_two]
  rw [hfun]
  exact hasDerivAt_trajZero a (WithLp.toLp 2 ![-c₃, c₂, c₁]) t

/-- `trajZero a s₀` solves the induced sphere vector field ODE `s'(t) = h_A(s(t))`. -/
theorem hasDerivAt_trajZero_inducedField (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (trajZero a s₀)
      (inducedField (canonicalSkewA a) (trajZero a s₀ t)) t := by
  rw [inducedField_of_skewSymmetric (canonicalSkewA_transpose a)]
  exact hasDerivAt_trajZero a s₀ t

/-- `trajZero a s₀` traces a horizontal circle centered at `(0, 0, s₀ 2)` of radius
`√(s₀ 0 ^ 2 + s₀ 1 ^ 2)`. -/
theorem dist_trajZero_center (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    dist (trajZero a s₀ t) (WithLp.toLp 2 ![0, 0, s₀ 2]) =
      Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2) := by
  have hd_sq : dist (trajZero a s₀ t) (WithLp.toLp 2 ![0, 0, s₀ 2]) ^ 2 =
      s₀ 0 ^ 2 + s₀ 1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sub_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
    have htrig := Real.sin_sq_add_cos_sq (a * t)
    calc
      (s₀ 1 * Real.sin (a * t) + s₀ 0 * Real.cos (a * t)) ^ 2 +
          (s₀ 1 * Real.cos (a * t) - s₀ 0 * Real.sin (a * t)) ^ 2
        = (s₀ 0 ^ 2 + s₀ 1 ^ 2) * (Real.sin (a * t) ^ 2 + Real.cos (a * t) ^ 2) := by ring
      _ = s₀ 0 ^ 2 + s₀ 1 ^ 2 := by rw [htrig, mul_one]
  rw [← Real.sqrt_sq dist_nonneg, hd_sq]

/-- Flow/semigroup law `trajZero a (trajZero a s₀ t₁) t₂ = trajZero a s₀ (t₁ + t₂)`. -/
theorem trajZero_add (a : ℝ) (s₀ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    trajZero a (trajZero a s₀ t₁) t₂ = trajZero a s₀ (t₁ + t₂) := by
  ext i
  fin_cases i
  · simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue]
    dsimp
    rw [mul_add, Real.sin_add, Real.cos_add]
    ring
  · simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue]
    dsimp
    rw [mul_add, Real.sin_add, Real.cos_add]
    ring
  · simp [trajZero_def, Matrix.cons_val_two]

/-- Any two points `s₀, s₁ ∈ 𝕊²` sharing the same third coordinate are connected in strictly
positive time `T > 0` by a `u = 0` trajectory when `a > 0`. -/
theorem exists_pos_trajZero_eq {a : ℝ} (ha : 0 < a) {s₀ s₁ : EuclideanSpace ℝ (Fin 3)}
    (hs₀ : s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hs₁ : s₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hz : s₀ 2 = s₁ 2) :
    ∃ T > 0, trajZero a s₀ T = s₁ := by
  let z₀ : ℂ := ⟨s₀ 0, s₀ 1⟩
  let z₁ : ℂ := ⟨s₁ 0, s₁ 1⟩
  have hn0 : ‖s₀‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hs₀, one_pow]
  have hn1 : ‖s₁‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hs₁, one_pow]
  have hsum0 : s₀ 0 ^ 2 + s₀ 1 ^ 2 + s₀ 2 ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn0; linarith
  have hsum1 : s₁ 0 ^ 2 + s₁ 1 ^ 2 + s₁ 2 ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn1; linarith
  have hz_sq : s₀ 0 ^ 2 + s₀ 1 ^ 2 = s₁ 0 ^ 2 + s₁ 1 ^ 2 := by
    rw [hz] at hsum0; linarith
  have hnorm_sq : ‖z₀‖ ^ 2 = ‖z₁‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, z₀, z₁]
    linarith
  have hnorm : ‖z₀‖ = ‖z₁‖ := by nlinarith [norm_nonneg z₀, norm_nonneg z₁]
  by_cases hz₀ : z₀ = 0
  · have hz₁ : z₁ = 0 := by
      rw [← norm_eq_zero, ← hnorm, norm_eq_zero]
      exact hz₀
    have hs₀_0 : s₀ 0 = 0 := congrArg Complex.re hz₀
    have hs₀_1 : s₀ 1 = 0 := congrArg Complex.im hz₀
    have hs₁_0 : s₁ 0 = 0 := congrArg Complex.re hz₁
    have hs₁_1 : s₁ 1 = 0 := congrArg Complex.im hz₁
    refine ⟨2 * Real.pi / a, div_pos (by positivity) ha, ?_⟩
    ext i
    fin_cases i <;>
      simp [trajZero_def, hs₀_0, hs₀_1, hs₁_0, hs₁_1, hz, Matrix.cons_val_two]
  · refine ⟨(z₀.arg - z₁.arg + 4 * Real.pi) / a, ?_, ?_⟩
    · have h0_gt : -Real.pi < z₀.arg := Complex.neg_pi_lt_arg z₀
      have h1_le : z₁.arg ≤ Real.pi := Complex.arg_le_pi z₁
      exact div_pos (by linarith [Real.pi_pos]) ha
    · have haT : a * ((z₀.arg - z₁.arg + 4 * Real.pi) / a) = z₀.arg - z₁.arg + 4 * Real.pi :=
        mul_div_cancel₀ _ ha.ne'
      have hcos0 : ‖z₀‖ * Real.cos z₀.arg = s₀ 0 := Complex.norm_mul_cos_arg z₀
      have hsin0 : ‖z₀‖ * Real.sin z₀.arg = s₀ 1 := Complex.norm_mul_sin_arg z₀
      have hcos1 : ‖z₀‖ * Real.cos z₁.arg = s₁ 0 := by
        rw [hnorm]; exact Complex.norm_mul_cos_arg z₁
      have hsin1 : ‖z₀‖ * Real.sin z₁.arg = s₁ 1 := by
        rw [hnorm]; exact Complex.norm_mul_sin_arg z₁
      have hcos_eq : Real.cos (z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi)) = Real.cos z₁.arg := by
        have hsub : z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi) =
            z₁.arg - (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [hsub, Real.cos_sub_nat_mul_two_pi]
      have hsin_eq : Real.sin (z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi)) = Real.sin z₁.arg := by
        have hsub : z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi) =
            z₁.arg - (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [hsub, Real.sin_sub_nat_mul_two_pi]
      ext i
      fin_cases i
      · simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue, haT]
        dsimp
        calc
          s₀ 1 * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi) +
              s₀ 0 * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi)
            = (‖z₀‖ * Real.sin z₀.arg) * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi) +
                (‖z₀‖ * Real.cos z₀.arg) * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi) := by
                rw [hsin0, hcos0]
          _ = ‖z₀‖ * (Real.cos z₀.arg * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi) +
                Real.sin z₀.arg * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi)) := by ring
          _ = ‖z₀‖ * Real.cos (z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi)) := by
                rw [Real.cos_sub]
          _ = ‖z₀‖ * Real.cos z₁.arg := by rw [hcos_eq]
          _ = s₁ 0 := hcos1
      · simp only [trajZero_def, PiLp.toLp_apply, Fin.isValue, haT]
        dsimp
        calc
          s₀ 1 * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi) -
              s₀ 0 * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi)
            = (‖z₀‖ * Real.sin z₀.arg) * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi) -
                (‖z₀‖ * Real.cos z₀.arg) * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi) := by
                rw [hsin0, hcos0]
          _ = ‖z₀‖ * (Real.sin z₀.arg * Real.cos (z₀.arg - z₁.arg + 4 * Real.pi) -
                Real.cos z₀.arg * Real.sin (z₀.arg - z₁.arg + 4 * Real.pi)) := by ring
          _ = ‖z₀‖ * Real.sin (z₀.arg - (z₀.arg - z₁.arg + 4 * Real.pi)) := by
                rw [Real.sin_sub]
          _ = ‖z₀‖ * Real.sin z₁.arg := by rw [hsin_eq]
          _ = s₁ 1 := hsin1
      · simp [trajZero_def, hz, Matrix.cons_val_two]

/-! ### Case `u ≠ 0`: general trajectories and `b₃`-free equatorial circle -/

/-- General family of trajectories for `u ≠ 0` and `α = b₂² + b₃² ≠ 0` parametrized by
`(c₁, c₂, c₃)`. -/
noncomputable def trajNonzeroGeneral (a b₁ b₂ b₃ u c₁ c₂ c₃ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let α := alpha b₂ b₃
  let d := a + u * b₁
  let β := beta a b₁ b₂ b₃ u
  WithLp.toLp 2
    ![c₁ * b₃ * u - ((b₃ * c₂ * d + b₂ * c₃ * β) / (u * α)) * Real.cos (β * t) +
        ((b₂ * c₂ * β - b₃ * c₃ * d) / (u * α)) * Real.sin (β * t),
      -(c₁ * b₂ * u) + ((b₂ * c₂ * d - b₃ * c₃ * β) / (u * α)) * Real.cos (β * t) +
        ((b₃ * c₂ * β + b₂ * c₃ * d) / (u * α)) * Real.sin (β * t),
      c₁ * d + c₂ * Real.cos (β * t) + c₃ * Real.sin (β * t)]

theorem trajNonzeroGeneral_def (a b₁ b₂ b₃ u c₁ c₂ c₃ t : ℝ) :
    trajNonzeroGeneral a b₁ b₂ b₃ u c₁ c₂ c₃ t =
      let α := alpha b₂ b₃
      let d := a + u * b₁
      let β := beta a b₁ b₂ b₃ u
      WithLp.toLp 2
        ![c₁ * b₃ * u - ((b₃ * c₂ * d + b₂ * c₃ * β) / (u * α)) * Real.cos (β * t) +
            ((b₂ * c₂ * β - b₃ * c₃ * d) / (u * α)) * Real.sin (β * t),
          -(c₁ * b₂ * u) + ((b₂ * c₂ * d - b₃ * c₃ * β) / (u * α)) * Real.cos (β * t) +
            ((b₃ * c₂ * β + b₂ * c₃ * d) / (u * α)) * Real.sin (β * t),
          c₁ * d + c₂ * Real.cos (β * t) + c₃ * Real.sin (β * t)] := by
  unfold trajNonzeroGeneral; rfl

/-- When `u ≠ 0` and `α = b₂² + b₃² ≠ 0`, `trajNonzeroGeneral` solves `s'(t) = (A + u B) s(t)` at
every `t : ℝ`. -/
theorem hasDerivAt_trajNonzeroGeneral (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (c₁ c₂ c₃ t : ℝ) :
    HasDerivAt (trajNonzeroGeneral a b₁ b₂ b₃ u c₁ c₂ c₃)
      (Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)
        (trajNonzeroGeneral a b₁ b₂ b₃ u c₁ c₂ c₃ t)) t := by
  set α := alpha b₂ b₃
  set d := a + u * b₁
  set β := beta a b₁ b₂ b₃ u
  have hlin : HasDerivAt (fun τ ↦ β * τ) β t := by
    simpa using (hasDerivAt_id t).const_mul β
  have hcos : HasDerivAt (fun τ ↦ Real.cos (β * τ)) (-Real.sin (β * t) * β) t := hlin.cos
  have hsin : HasDerivAt (fun τ ↦ Real.sin (β * τ)) (Real.cos (β * t) * β) t := hlin.sin
  have h0 := ((hasDerivAt_const t (c₁ * b₃ * u)).sub
    (hcos.const_mul ((b₃ * c₂ * d + b₂ * c₃ * β) / (u * α)))).add
    (hsin.const_mul ((b₂ * c₂ * β - b₃ * c₃ * d) / (u * α)))
  have h1 := ((hasDerivAt_const t (-(c₁ * b₂ * u))).add
    (hcos.const_mul ((b₂ * c₂ * d - b₃ * c₃ * β) / (u * α)))).add
    (hsin.const_mul ((b₃ * c₂ * β + b₂ * c₃ * d) / (u * α)))
  have h2 := ((hasDerivAt_const t (c₁ * d)).add (hcos.const_mul c₂)).add (hsin.const_mul c₃)
  have ht := hasDerivAt_toLp_fin3 h0 h1 h2
  convert ht using 1
  · ext τ; simp [trajNonzeroGeneral_def, α, d, β]
  · rw [toEuclideanLin_skewAB]
    ext i
    fin_cases i <;>
      · simp only [trajNonzeroGeneral_def, PiLp.toLp_apply, Fin.isValue]
        dsimp
        dsimp only [α, d, β]
        have hα' : b₂ ^ 2 + b₃ ^ 2 ≠ 0 := hα
        field_simp [hu, hα]
        ring_nf
        try rw [beta_sq_eq_alpha]
        rw [alpha_def]
        field_simp [hα']
        ring

/-- Equatorial initial point `s₀ = (b₃ / √α, -b₂ / √α, 0)` on `𝕊²`. -/
noncomputable def eqPoint (b₂ b₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b₃ / Real.sqrt (alpha b₂ b₃), -(b₂ / Real.sqrt (alpha b₂ b₃)), 0]

theorem eqPoint_def (b₂ b₃ : ℝ) :
    eqPoint b₂ b₃ =
      WithLp.toLp 2 ![b₃ / Real.sqrt (alpha b₂ b₃), -(b₂ / Real.sqrt (alpha b₂ b₃)), 0] := by
  unfold eqPoint; rfl

@[simp]
theorem eqPoint_third (b₂ b₃ : ℝ) : eqPoint b₂ b₃ 2 = 0 := by
  simp [eqPoint_def, Matrix.cons_val_two]

/-- `eqPoint b₂ b₃` lies on the unit sphere `𝕊²` whenever `α = b₂² + b₃² ≠ 0`. -/
theorem eqPoint_mem_sphere {b₂ b₃ : ℝ} (hα : alpha b₂ b₃ ≠ 0) :
    eqPoint b₂ b₃ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hα_pos : 0 < alpha b₂ b₃ := (alpha_pos_iff b₂ b₃).mpr hα
  have hsq : ‖eqPoint b₂ b₃‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [eqPoint_def, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      even_two, Even.neg_pow]
    rw [div_pow, div_pow, Real.sq_sqrt hα_pos.le, ← add_div, add_comm (b₃ ^ 2),
      ← alpha_def b₂ b₃, div_self hα]
  nlinarith [norm_nonneg (eqPoint b₂ b₃)]

/-- The `b₃`-free equatorial trajectory starting at `eqPoint b₂ b₃`, obtained by substituting
`a₀ / b₃ = 1 / √α` into the `u ≠ 0` equatorial solution so it holds even when `b₃ = 0`. -/
noncomputable def trajEquatorial (a b₁ b₂ b₃ u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let α := alpha b₂ b₃
  let d := a + u * b₁
  let β := beta a b₁ b₂ b₃ u
  WithLp.toLp 2
    ![(b₃ / Real.sqrt α) * ((u ^ 2 * α + d ^ 2 * Real.cos (β * t)) / β ^ 2) -
        (b₂ * d / (Real.sqrt α * β)) * Real.sin (β * t),
      -(b₂ / Real.sqrt α) * ((u ^ 2 * α + d ^ 2 * Real.cos (β * t)) / β ^ 2) -
        (b₃ * d / (Real.sqrt α * β)) * Real.sin (β * t),
      (u * Real.sqrt α * d / β ^ 2) * (1 - Real.cos (β * t))]

theorem trajEquatorial_def (a b₁ b₂ b₃ u t : ℝ) :
    trajEquatorial a b₁ b₂ b₃ u t =
      let α := alpha b₂ b₃
      let d := a + u * b₁
      let β := beta a b₁ b₂ b₃ u
      WithLp.toLp 2
        ![(b₃ / Real.sqrt α) * ((u ^ 2 * α + d ^ 2 * Real.cos (β * t)) / β ^ 2) -
            (b₂ * d / (Real.sqrt α * β)) * Real.sin (β * t),
          -(b₂ / Real.sqrt α) * ((u ^ 2 * α + d ^ 2 * Real.cos (β * t)) / β ^ 2) -
            (b₃ * d / (Real.sqrt α * β)) * Real.sin (β * t),
          (u * Real.sqrt α * d / β ^ 2) * (1 - Real.cos (β * t))] := by
  unfold trajEquatorial; rfl

@[simp]
theorem trajEquatorial_third (a b₁ b₂ b₃ u t : ℝ) :
    trajEquatorial a b₁ b₂ b₃ u t 2 =
      (u * Real.sqrt (alpha b₂ b₃) * (a + u * b₁) / beta a b₁ b₂ b₃ u ^ 2) *
        (1 - Real.cos (beta a b₁ b₂ b₃ u * t)) := by
  simp [trajEquatorial_def, Matrix.cons_val_two]

@[simp]
theorem trajEquatorial_zero (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0) (hα : alpha b₂ b₃ ≠ 0) :
    trajEquatorial a b₁ b₂ b₃ u 0 = eqPoint b₂ b₃ := by
  have hβ_pos : 0 < beta a b₁ b₂ b₃ u := beta_pos_of_ne_zero a b₁ hu hα
  have hβsq : beta a b₁ b₂ b₃ u ^ 2 = (a + u * b₁) ^ 2 + u ^ 2 * alpha b₂ b₃ :=
    beta_sq_eq_alpha a b₁ b₂ b₃ u
  have hratio : (u ^ 2 * alpha b₂ b₃ + (a + u * b₁) ^ 2) / beta a b₁ b₂ b₃ u ^ 2 = 1 := by
    rw [add_comm, ← hβsq, div_self (pow_ne_zero 2 hβ_pos.ne')]
  ext i
  fin_cases i
  · simp only [trajEquatorial_def, eqPoint_def, PiLp.toLp_apply]
    dsimp
    rw [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, hratio, mul_one]
  · simp only [trajEquatorial_def, eqPoint_def, PiLp.toLp_apply]
    dsimp
    rw [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, hratio, mul_one]
  · simp [trajEquatorial_def, eqPoint_def, Matrix.cons_val_two]

theorem trajEquatorial_eq_trajNonzeroGeneral (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (t : ℝ) :
    trajEquatorial a b₁ b₂ b₃ u t =
      trajNonzeroGeneral a b₁ b₂ b₃ u
        (u * Real.sqrt (alpha b₂ b₃) / beta a b₁ b₂ b₃ u ^ 2)
        (-(u * Real.sqrt (alpha b₂ b₃) * (a + u * b₁) / beta a b₁ b₂ b₃ u ^ 2)) 0 t := by
  have hα_pos : 0 < alpha b₂ b₃ := (alpha_pos_iff b₂ b₃).mpr hα
  have hsqrt_ne : Real.sqrt (alpha b₂ b₃) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα_pos)
  have hsqrt_sq : Real.sqrt (alpha b₂ b₃) ^ 2 = alpha b₂ b₃ := Real.sq_sqrt hα_pos.le
  have hβ_pos : 0 < beta a b₁ b₂ b₃ u := beta_pos_of_ne_zero a b₁ hu hα
  have hβ_ne : beta a b₁ b₂ b₃ u ≠ 0 := hβ_pos.ne'
  ext i
  fin_cases i
  · simp only [trajEquatorial_def, trajNonzeroGeneral_def, PiLp.toLp_apply]
    dsimp
    field_simp [hu, hα, hsqrt_ne, hβ_ne]
    ring_nf
    rw [hsqrt_sq]
    ring
  · simp only [trajEquatorial_def, trajNonzeroGeneral_def, PiLp.toLp_apply]
    dsimp
    field_simp [hu, hα, hsqrt_ne, hβ_ne]
    ring_nf
    rw [hsqrt_sq]
    ring
  · simp only [trajEquatorial_def, trajNonzeroGeneral_def, PiLp.toLp_apply]
    dsimp
    ring

/-- For any `u ≠ 0` and `α = b₂² + b₃² ≠ 0` (even if `b₃ = 0`), `trajEquatorial` solves the
ODE `s'(t) = (A + u B) s(t)` at every `t : ℝ`. -/
theorem hasDerivAt_trajEquatorial (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (t : ℝ) :
    HasDerivAt (trajEquatorial a b₁ b₂ b₃ u)
      (Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)
        (trajEquatorial a b₁ b₂ b₃ u t)) t := by
  have hfun : trajEquatorial a b₁ b₂ b₃ u =
      trajNonzeroGeneral a b₁ b₂ b₃ u
        (u * Real.sqrt (alpha b₂ b₃) / beta a b₁ b₂ b₃ u ^ 2)
        (-(u * Real.sqrt (alpha b₂ b₃) * (a + u * b₁) / beta a b₁ b₂ b₃ u ^ 2)) 0 :=
    funext fun τ ↦ trajEquatorial_eq_trajNonzeroGeneral a b₁ hu hα τ
  rw [hfun]
  exact hasDerivAt_trajNonzeroGeneral a b₁ hu hα _ _ _ t

/-- `trajEquatorial` solves the induced sphere vector field ODE
`s'(t) = h_A(s(t)) + u h_B(s(t))`. -/
theorem hasDerivAt_trajEquatorial_inducedField (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (t : ℝ) :
    HasDerivAt (trajEquatorial a b₁ b₂ b₃ u)
      (inducedField (canonicalSkewA a) (trajEquatorial a b₁ b₂ b₃ u t) +
        u • inducedField (canonicalSkewB b₁ b₂ b₃) (trajEquatorial a b₁ b₂ b₃ u t)) t := by
  have hA : inducedField (canonicalSkewA a) (trajEquatorial a b₁ b₂ b₃ u t) =
      Matrix.toEuclideanLin (canonicalSkewA a) (trajEquatorial a b₁ b₂ b₃ u t) :=
    inducedField_of_skewSymmetric (canonicalSkewA_transpose a) _
  have hB : inducedField (canonicalSkewB b₁ b₂ b₃) (trajEquatorial a b₁ b₂ b₃ u t) =
      Matrix.toEuclideanLin (canonicalSkewB b₁ b₂ b₃) (trajEquatorial a b₁ b₂ b₃ u t) :=
    inducedField_of_skewSymmetric (canonicalSkewB_transpose b₁ b₂ b₃) _
  rw [hA, hB, ← LinearMap.smul_apply, ← LinearMap.add_apply, ← map_smul, ← map_add]
  exact hasDerivAt_trajEquatorial a b₁ hu hα t

/-- `trajEquatorial` stays on the unit sphere `𝕊²` for all `t : ℝ`. -/
theorem trajEquatorial_mem_sphere (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (t : ℝ) :
    trajEquatorial a b₁ b₂ b₃ u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  refine mem_sphere_of_hasDerivAt_skewSymmetric (skewAB_transpose a b₁ b₂ b₃ u)
    (fun τ ↦ hasDerivAt_trajEquatorial a b₁ hu hα τ) (t₀ := 0) ?_ t
  rw [trajEquatorial_zero a b₁ hu hα]
  exact eqPoint_mem_sphere hα

/-- Literal equatorial trajectory formula printed with `b₃` in denominators. -/
noncomputable def trajNonzeroEqPaper (a b₁ b₂ b₃ u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let α := alpha b₂ b₃
  let a₀ := b₃ / Real.sqrt α
  let d := a + u * b₁
  let β := beta a b₁ b₂ b₃ u
  WithLp.toLp 2
    ![a₀ * u ^ 2 * α / β ^ 2 + a₀ * d ^ 2 / β ^ 2 * Real.cos (β * t) -
        a₀ * b₂ * d / (b₃ * β) * Real.sin (β * t),
      -(a₀ * b₂ * u ^ 2 * α / (b₃ * β ^ 2)) - a₀ * b₂ * d ^ 2 / (b₃ * β ^ 2) * Real.cos (β * t) -
        a₀ * d / β * Real.sin (β * t),
      a₀ * u * α * d / (b₃ * β ^ 2) - a₀ * u * α * d / (b₃ * β ^ 2) * Real.cos (β * t)]

/-- Whenever `b₃ ≠ 0`, the literal paper formula `trajNonzeroEqPaper` equals `trajEquatorial`. -/
theorem trajNonzeroEqPaper_eq_trajEquatorial (a b₁ b₂ : ℝ) {b₃ : ℝ} (hb₃ : b₃ ≠ 0) (u t : ℝ) :
    trajNonzeroEqPaper a b₁ b₂ b₃ u t = trajEquatorial a b₁ b₂ b₃ u t := by
  have hα_pos : 0 < alpha b₂ b₃ := by
    rw [alpha_def]; positivity
  have hsqrt_ne : Real.sqrt (alpha b₂ b₃) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα_pos)
  have hsqrt_sq : Real.sqrt (alpha b₂ b₃) ^ 2 = alpha b₂ b₃ := Real.sq_sqrt hα_pos.le
  ext i
  fin_cases i
  · simp only [trajNonzeroEqPaper, trajEquatorial_def, PiLp.toLp_apply]
    dsimp
    field_simp [hb₃, hsqrt_ne]
  · simp only [trajNonzeroEqPaper, trajEquatorial_def, PiLp.toLp_apply]
    dsimp
    field_simp [hb₃, hsqrt_ne]
    ring
  · simp only [trajNonzeroEqPaper, trajEquatorial_def, PiLp.toLp_apply]
    dsimp
    field_simp [hb₃, hsqrt_ne]
    rw [hsqrt_sq]
    ring

/-- When `b₃ = 0` and `b₂ ≠ 0`, the literal formula `trajNonzeroEqPaper` degenerates identically
to `0 ∉ 𝕊²` because Lean totalizes division by `0`. -/
theorem trajNonzeroEqPaper_eq_zero_of_b3_zero (a b₁ b₂ u t : ℝ) :
    trajNonzeroEqPaper a b₁ b₂ 0 u t = 0 := by
  ext i
  fin_cases i <;> simp [trajNonzeroEqPaper, Matrix.cons_val_two]

/-- Corrected Euclidean center `c₁ v₁` of the circular trajectory `trajEquatorial`. -/
noncomputable def trajEquatorialCenter (a b₁ b₂ b₃ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let α := alpha b₂ b₃
  let β := beta a b₁ b₂ b₃ u
  WithLp.toLp 2
    ![u ^ 2 * Real.sqrt α * b₃ / β ^ 2,
      -(u ^ 2 * Real.sqrt α * b₂ / β ^ 2),
      u * Real.sqrt α * (a + u * b₁) / β ^ 2]

/-- `trajEquatorial` traces a circle on `𝕊²` centered at `trajEquatorialCenter` with radius
`|(a + u b₁) / β|`. -/
theorem dist_trajEquatorial_center (a b₁ : ℝ) {b₂ b₃ u : ℝ} (hu : u ≠ 0)
    (hα : alpha b₂ b₃ ≠ 0) (t : ℝ) :
    dist (trajEquatorial a b₁ b₂ b₃ u t) (trajEquatorialCenter a b₁ b₂ b₃ u) =
      |(a + u * b₁) / beta a b₁ b₂ b₃ u| := by
  set α := alpha b₂ b₃
  set d := a + u * b₁
  set β := beta a b₁ b₂ b₃ u
  have hα_pos : 0 < α := (alpha_pos_iff b₂ b₃).mpr hα
  have hsqrt_ne : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα_pos)
  have hsqrt_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hsqrt_p4 : Real.sqrt α ^ 4 = α ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqrt_sq]
  have hβ_pos : 0 < β := beta_pos_of_ne_zero a b₁ hu hα
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hsin_sq : Real.sin (beta a b₁ b₂ b₃ u * t) ^ 2 =
      1 - Real.cos (beta a b₁ b₂ b₃ u * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (beta a b₁ b₂ b₃ u * t)]
  have hd_sq : dist (trajEquatorial a b₁ b₂ b₃ u t) (trajEquatorialCenter a b₁ b₂ b₃ u) ^ 2 =
      (d / β) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [trajEquatorial_def, trajEquatorialCenter, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sq_abs]
    dsimp only [α, d, β] at hsqrt_ne hsqrt_sq hsqrt_p4 hβ_ne ⊢
    field_simp [hsqrt_ne, hβ_ne]
    ring_nf
    rw [hsqrt_p4, hsqrt_sq, beta_sq_eq_alpha, alpha_def]
    ring_nf
    rw [hsin_sq]
    ring
  rw [← Real.sqrt_sq dist_nonneg, hd_sq, Real.sqrt_sq_eq_abs]

/-- Literal printed center `P₀` from line 537 (with `u` instead of `u²` in coordinate 2). -/
noncomputable def trajEquatorialCenterPaper (a b₁ b₂ b₃ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let α := alpha b₂ b₃
  let a₀ := b₃ / Real.sqrt α
  let β := beta a b₁ b₂ b₃ u
  WithLp.toLp 2
    ![a₀ * u ^ 2 * α / β ^ 2,
      -(a₀ * b₂ * u * α / (b₃ * β ^ 2)),
      a₀ * u * α * (a + u * b₁) / (b₃ * β ^ 2)]

/-- Disproof of the literal center formula at `a = 1, b₁ = 0, b₂ = 1, b₃ = 1, u = 2`:
`s(0)` and `s(π / β)` have unequal distances to `trajEquatorialCenterPaper`. -/
theorem paper_center_not_equidistant :
    let P₀ := trajEquatorialCenterPaper 1 0 1 1 2
    let β := beta 1 0 1 1 2
    dist (trajEquatorial 1 0 1 1 2 0) P₀ ≠ dist (trajEquatorial 1 0 1 1 2 (Real.pi / β)) P₀ := by
  intro P₀ β
  have hβ : β = 3 := by
    dsimp [β]
    rw [beta_def]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα : alpha 1 1 = 2 := by norm_num [alpha_def]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by norm_num
  have hsq0 : dist (trajEquatorial 1 0 1 1 2 0) P₀ ^ 2 = 7 / 27 := by
    rw [trajEquatorial_zero 1 0 (by norm_num) (by norm_num [alpha_def])]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [eqPoint_def, P₀, trajEquatorialCenterPaper, hα, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sq_abs]
    rw [show beta 1 0 1 1 2 = 3 from hβ]
    field_simp [hsqrt2_ne]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqPi : dist (trajEquatorial 1 0 1 1 2 (Real.pi / β)) P₀ ^ 2 = 13 / 81 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [trajEquatorial_def, P₀, trajEquatorialCenterPaper, hα, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sq_abs]
    rw [show β = 3 from hβ, show beta 1 0 1 1 2 = 3 from hβ,
      mul_div_cancel₀ _ (by norm_num), Real.cos_pi, Real.sin_pi]
    field_simp [hsqrt2_ne]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [hsq0, hsqPi] at hsq
  norm_num at hsq

/-- Disproof of the literal radius formula `|a₀ (a + u b₁) / (b₃ β)|` at
`a = 1, b₁ = 0, b₂ = 1, b₃ = 1, u = 1` (even where `u = u²` so the two centers coincide). -/
theorem paper_radius_false_of_alpha_ne_one :
    let a₀ := (1 : ℝ) / Real.sqrt (alpha 1 1)
    let β := beta 1 0 1 1 1
    dist (trajEquatorial 1 0 1 1 1 0) (trajEquatorialCenter 1 0 1 1 1) ≠
      |a₀ * (1 + 1 * 0) / (1 * β)| := by
  intro a₀ β
  have hdist : dist (trajEquatorial 1 0 1 1 1 0) (trajEquatorialCenter 1 0 1 1 1) =
      |(1 + 1 * 0) / β| :=
    dist_trajEquatorial_center 1 0 (by norm_num) (by norm_num [alpha_def]) 0
  rw [hdist]
  have hα : alpha 1 1 = 2 := by norm_num [alpha_def]
  have hβ_pos : 0 < β := beta_pos_of_ne_zero 1 0 (by norm_num) (by norm_num [alpha_def])
  intro h
  have hsq := congrArg (· ^ 2) h
  simp only [sq_abs, a₀, hα, mul_one, one_mul, add_zero, div_pow, one_pow] at hsq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  field_simp [hβ_ne] at hsq
  norm_num at hsq

/-! ### Pole-reaching trajectories (`T = π / β`) -/

/-- Case 1 (`√α - b₁ ≠ 0`): taking `u = a / (√α - b₁) ≠ 0` and `T = π / β > 0` steers
`eqPoint b₂ b₃` to `(0, 0, 1)` and `-eqPoint b₂ b₃` to `(0, 0, -1)`. -/
theorem trajEquatorial_pi_div_beta_case1 {a : ℝ} (ha : 0 < a) {b₁ b₂ b₃ : ℝ}
    (hα : alpha b₂ b₃ ≠ 0) (hcase : Real.sqrt (alpha b₂ b₃) - b₁ ≠ 0) :
    let u := a / (Real.sqrt (alpha b₂ b₃) - b₁)
    let T := Real.pi / beta a b₁ b₂ b₃ u
    u ≠ 0 ∧ 0 < T ∧
      trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, 1] ∧
      -trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, -1] := by
  intro u T
  have hu : u ≠ 0 := div_ne_zero ha.ne' hcase
  have hβ_pos : 0 < beta a b₁ b₂ b₃ u := beta_pos_of_ne_zero a b₁ hu hα
  have hT_pos : 0 < T := div_pos Real.pi_pos hβ_pos
  have hα_pos : 0 < alpha b₂ b₃ := (alpha_pos_iff b₂ b₃).mpr hα
  have hsqrt_ne : Real.sqrt (alpha b₂ b₃) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα_pos)
  have hsqrt_sq : Real.sqrt (alpha b₂ b₃) ^ 2 = alpha b₂ b₃ := Real.sq_sqrt hα_pos.le
  have hd_eq : a + u * b₁ = u * Real.sqrt (alpha b₂ b₃) := by
    dsimp [u]
    field_simp [hcase]
    ring
  have hdsq : (a + u * b₁) ^ 2 = u ^ 2 * alpha b₂ b₃ := by
    rw [hd_eq, mul_pow, hsqrt_sq]
  have hβsq : beta a b₁ b₂ b₃ u ^ 2 = 2 * (u ^ 2 * alpha b₂ b₃) := by
    rw [beta_sq_eq_alpha, hdsq]
    ring
  have hpi : beta a b₁ b₂ b₃ u * T = Real.pi := mul_div_cancel₀ _ hβ_pos.ne'
  have htraj : trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    fin_cases i
    · simp [trajEquatorial_def, hpi, hdsq]
    · simp [trajEquatorial_def, hpi, hdsq]
    · simp only [trajEquatorial_def, PiLp.toLp_apply]
      dsimp
      rw [hpi, Real.cos_pi, hd_eq, hβsq]
      field_simp [hu, hα, hsqrt_ne]
      rw [hsqrt_sq]
      ring
  refine ⟨hu, hT_pos, htraj, ?_⟩
  rw [htraj]
  ext i
  fin_cases i <;> simp [Matrix.cons_val_two]

/-- Case 2 (`√α - b₁ = 0`): taking `u = -a / (2 √α) ≠ 0` and `T = π / β > 0` steers
`eqPoint b₂ b₃` to `(0, 0, -1)` and `-eqPoint b₂ b₃` to `(0, 0, 1)`. -/
theorem trajEquatorial_pi_div_beta_case2 {a : ℝ} (ha : 0 < a) {b₁ b₂ b₃ : ℝ}
    (hα : alpha b₂ b₃ ≠ 0) (hcase : Real.sqrt (alpha b₂ b₃) - b₁ = 0) :
    let u := -a / (2 * Real.sqrt (alpha b₂ b₃))
    let T := Real.pi / beta a b₁ b₂ b₃ u
    u ≠ 0 ∧ 0 < T ∧
      trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, -1] ∧
      -trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, 1] := by
  intro u T
  have hα_pos : 0 < alpha b₂ b₃ := (alpha_pos_iff b₂ b₃).mpr hα
  have hsqrt_pos : 0 < Real.sqrt (alpha b₂ b₃) := Real.sqrt_pos.mpr hα_pos
  have hsqrt_sq : Real.sqrt (alpha b₂ b₃) ^ 2 = alpha b₂ b₃ := Real.sq_sqrt hα_pos.le
  have hb₁ : b₁ = Real.sqrt (alpha b₂ b₃) := (sub_eq_zero.mp hcase).symm
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha.ne') (by positivity)
  have hβ_pos : 0 < beta a b₁ b₂ b₃ u := beta_pos_of_ne_zero a b₁ hu hα
  have hT_pos : 0 < T := div_pos Real.pi_pos hβ_pos
  have hd_eq : a + u * b₁ = a / 2 := by
    dsimp [u]
    rw [hb₁]
    field_simp [hsqrt_pos.ne']
    ring
  have husqrt : u * Real.sqrt (alpha b₂ b₃) = -(a / 2) := by
    dsimp [u]
    field_simp [hsqrt_pos.ne']
  have hdsq : (a + u * b₁) ^ 2 = u ^ 2 * alpha b₂ b₃ := by
    rw [hd_eq, ← hsqrt_sq, ← mul_pow, husqrt, neg_sq]
  have hβsq : beta a b₁ b₂ b₃ u ^ 2 = 2 * (a / 2) ^ 2 := by
    rw [beta_sq_eq_alpha, ← hdsq, hd_eq]
    ring
  have hpi : beta a b₁ b₂ b₃ u * T = Real.pi := mul_div_cancel₀ _ hβ_pos.ne'
  have htraj : trajEquatorial a b₁ b₂ b₃ u T = WithLp.toLp 2 ![0, 0, -1] := by
    ext i
    fin_cases i
    · simp only [trajEquatorial_def, PiLp.toLp_apply]
      dsimp
      rw [hpi, Real.cos_pi, Real.sin_pi, ← hdsq]
      ring
    · simp only [trajEquatorial_def, PiLp.toLp_apply]
      dsimp
      rw [hpi, Real.cos_pi, Real.sin_pi, ← hdsq]
      ring
    · simp only [trajEquatorial_def, PiLp.toLp_apply]
      dsimp
      rw [hpi, Real.cos_pi, husqrt, hd_eq, hβsq]
      field_simp [ha.ne']
      ring
  refine ⟨hu, hT_pos, htraj, ?_⟩
  rw [htraj]
  ext i
  fin_cases i <;> simp [Matrix.cons_val_two]

/-- Unified pole-reaching trajectories on `𝕊²`: when `a > 0` and `α = b₂² + b₃² ≠ 0`, there exist
a nonzero control `u`, period `T > 0`, antipodal equatorial points `Pnorth` and `Psouth = -Pnorth`,
and global solutions `γnorth, γsouth` of `s'(t) = (A + u B) s(t)` remaining on `𝕊²` such that
`γnorth` goes from `Pnorth` through `(0, 0, 1)` at `T` back to `Pnorth` at `2 T`, while `γsouth`
goes from `Psouth` through `(0, 0, -1)` at `T` back to `Psouth` at `2 T`. -/
theorem exists_pole_reaching_traj {a : ℝ} (ha : 0 < a) {b₁ b₂ b₃ : ℝ}
    (hα : alpha b₂ b₃ ≠ 0) :
    ∃ u : ℝ, u ≠ 0 ∧ ∃ T : ℝ, T > 0 ∧ ∃ Pnorth Psouth : EuclideanSpace ℝ (Fin 3),
      ∃ γnorth γsouth : ℝ → EuclideanSpace ℝ (Fin 3),
        Pnorth ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        Psouth ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        Pnorth 2 = 0 ∧ Psouth 2 = 0 ∧
        (∀ t, γnorth t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (∀ t, γsouth t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (∀ t, HasDerivAt γnorth
          (Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)
            (γnorth t)) t) ∧
        (∀ t, HasDerivAt γsouth
          (Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)
            (γsouth t)) t) ∧
        γnorth 0 = Pnorth ∧ γnorth T = WithLp.toLp 2 ![0, 0, 1] ∧ γnorth (2 * T) = Pnorth ∧
        γsouth 0 = Psouth ∧ γsouth T = WithLp.toLp 2 ![0, 0, -1] ∧ γsouth (2 * T) = Psouth := by
  have hperiod (u : ℝ) (hu : u ≠ 0) :
      trajEquatorial a b₁ b₂ b₃ u (2 * (Real.pi / beta a b₁ b₂ b₃ u)) = eqPoint b₂ b₃ := by
    have hβ_pos : 0 < beta a b₁ b₂ b₃ u := beta_pos_of_ne_zero a b₁ hu hα
    have h2pi : beta a b₁ b₂ b₃ u * (2 * (Real.pi / beta a b₁ b₂ b₃ u)) = 2 * Real.pi := by
      field_simp [hβ_pos.ne']
    have hβsq : beta a b₁ b₂ b₃ u ^ 2 = (a + u * b₁) ^ 2 + u ^ 2 * alpha b₂ b₃ :=
      beta_sq_eq_alpha a b₁ b₂ b₃ u
    have hratio : (u ^ 2 * alpha b₂ b₃ + (a + u * b₁) ^ 2) / beta a b₁ b₂ b₃ u ^ 2 = 1 := by
      rw [add_comm, ← hβsq, div_self (pow_ne_zero 2 hβ_pos.ne')]
    ext i
    fin_cases i
    · simp only [trajEquatorial_def, eqPoint_def, PiLp.toLp_apply]
      dsimp
      rw [h2pi, Real.cos_two_pi, mul_one, Real.sin_two_pi, mul_zero, sub_zero, hratio, mul_one]
    · simp only [trajEquatorial_def, eqPoint_def, PiLp.toLp_apply]
      dsimp
      rw [h2pi, Real.cos_two_pi, mul_one, Real.sin_two_pi, mul_zero, sub_zero, hratio, mul_one]
    · simp [trajEquatorial_def, eqPoint_def, h2pi, Matrix.cons_val_two]
  have hneg_mem {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
      (hmem : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
      -γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hmem t
  by_cases hcase : Real.sqrt (alpha b₂ b₃) - b₁ ≠ 0
  · obtain ⟨hu, hT, hhit, hhit_neg⟩ := trajEquatorial_pi_div_beta_case1 ha hα hcase
    set u := a / (Real.sqrt (alpha b₂ b₃) - b₁)
    set T := Real.pi / beta a b₁ b₂ b₃ u
    refine ⟨u, hu, T, hT, eqPoint b₂ b₃, -eqPoint b₂ b₃,
      trajEquatorial a b₁ b₂ b₃ u, fun t ↦ -trajEquatorial a b₁ b₂ b₃ u t,
      eqPoint_mem_sphere hα, ?_, eqPoint_third b₂ b₃, by simp,
      fun t ↦ trajEquatorial_mem_sphere a b₁ hu hα t,
      hneg_mem (fun t ↦ trajEquatorial_mem_sphere a b₁ hu hα t),
      fun t ↦ hasDerivAt_trajEquatorial a b₁ hu hα t,
      fun t ↦ hasDerivAt_neg_linear (hasDerivAt_trajEquatorial a b₁ hu hα t),
      trajEquatorial_zero a b₁ hu hα, hhit, hperiod u hu,
      by simp [trajEquatorial_zero a b₁ hu hα], hhit_neg, ?_⟩
    · simpa [mem_sphere_zero_iff_norm] using eqPoint_mem_sphere hα
    · dsimp; rw [hperiod u hu]
  · have hcase' : Real.sqrt (alpha b₂ b₃) - b₁ = 0 := not_ne_iff.mp hcase
    obtain ⟨hu, hT, hhit, hhit_neg⟩ := trajEquatorial_pi_div_beta_case2 ha hα hcase'
    set u := -a / (2 * Real.sqrt (alpha b₂ b₃))
    set T := Real.pi / beta a b₁ b₂ b₃ u
    refine ⟨u, hu, T, hT, -eqPoint b₂ b₃, eqPoint b₂ b₃,
      fun t ↦ -trajEquatorial a b₁ b₂ b₃ u t, trajEquatorial a b₁ b₂ b₃ u,
      ?_, eqPoint_mem_sphere hα, by simp, eqPoint_third b₂ b₃,
      hneg_mem (fun t ↦ trajEquatorial_mem_sphere a b₁ hu hα t),
      fun t ↦ trajEquatorial_mem_sphere a b₁ hu hα t,
      fun t ↦ hasDerivAt_neg_linear (hasDerivAt_trajEquatorial a b₁ hu hα t),
      fun t ↦ hasDerivAt_trajEquatorial a b₁ hu hα t,
      by simp [trajEquatorial_zero a b₁ hu hα], hhit_neg, ?_,
      trajEquatorial_zero a b₁ hu hα, hhit, hperiod u hu⟩
    · simpa [mem_sphere_zero_iff_norm] using eqPoint_mem_sphere hα
    · dsimp; rw [hperiod u hu]

end Papers.arxiv_2506_07749
