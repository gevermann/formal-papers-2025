module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2506_19666.HybridFaFLSQR

import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Generalized Hybrid Fast Flexible LSQR (Penalty Matrix $J_k$)

Formalization of generalized Tikhonov inner regularization of the projected FaFLSQR problem with an
arbitrary penalty matrix $J_k$ from Section 3.4 (`\eqref{generalhybridFLSQR}`) of Eva Mikušová and
Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale
Regularization" (`arXiv:2506.19666v1`):

1. **Generalized objective and stacked least-squares reformulation (`\eqref{generalhybridFLSQR}`)**:
   `genHybridFaflsqrObjective`, `genHybridFaflsqrStackedMat`, `genHybridFaflsqrStackedRHS`,
   `genHybridFaflsqrCoeff`, and `genHybridFaflsqrIterate`, together with the exact quadratic excess
   formula `genHybridFaflsqrObjective_sub_min`.
2. **Gram positive definiteness and unique optimality**: positive definiteness of
   $N_{k+}^T N_{k+} + \lambda^2 J^T J$ under either `FFGKNoBreakdown` (for all $\lambda \in
   \mathbb{R}$) or injectivity of $J$ with $\lambda \neq 0$, closed-form normal-equation solution,
   and unique global optimality on both projected coordinates and iterates.
3. **Reductions**: specialization $J = I$ recovering standard Hybrid FaFLSQR (both for
   $\lambda \neq 0$ unconditionally and for all $\lambda \in \mathbb{R}$ under `FFGKNoBreakdown`),
   and $\lambda = 0$ recovering `faflsqrIterate`.

## Main declarations

* `Papers.«arxiv-2506.19666».genHybridFaflsqrObjective`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrStackedMat`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrStackedRHS`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate`.
* `Papers.«arxiv-2506.19666».genHybridFaflsqrObjective_eq_stacked`,
  `Papers.«arxiv-2506.19666».isLeast_genHybridFaflsqrObjective`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrObjective_sub_min`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqr_gram_posDef_iff_stacked_injective`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqr_gram_posDef_of_injective`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqr_gram_posDef_of_noBreakdown`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff_eq_normal_inv`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff_unique_minimizer`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff_existsUnique_minimizer`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate_unique_minimizer`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate_existsUnique_minimizer`.
* `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff_one_eq_hybrid`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate_one_eq_hybrid`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrCoeff_zero_param`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate_zero_param`,
  `Papers.«arxiv-2506.19666».genHybridFaflsqrIterate_one_eq_hybrid_of_noBreakdown`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.4 (`\eqref{generalhybridFLSQR}`).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma toEuclideanLin_mul_same_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℝ) (M₂ : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma mulVec_injective_of_toEuclideanLin {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hB : Function.Injective B.toEuclideanLin) : Function.Injective B.mulVec := fun x y hxy ↦ by
  have hlin : B.toEuclideanLin (WithLp.toLp 2 x) = B.toEuclideanLin (WithLp.toLp 2 y) := by
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hxy i
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) (hB hlin)

private lemma fromRows_norm_sq {r p k : ℕ} (N : Matrix (Fin r) (Fin k) ℝ)
    (P : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k))
    (rhs : EuclideanSpace ℝ (Fin r)) :
    ‖(Matrix.fromRows N P).toEuclideanLin y -
        WithLp.toLp 2 (Sum.elim rhs.ofLp (fun _ : Fin p ↦ (0 : ℝ)))‖ ^ 2 =
      ‖N.toEuclideanLin y - rhs‖ ^ 2 + ‖P.toEuclideanLin y‖ ^ 2 := by
  let S := Matrix.fromRows N P
  let w : EuclideanSpace ℝ (Fin r ⊕ Fin p) :=
    S.toEuclideanLin y - WithLp.toLp 2 (Sum.elim rhs.ofLp (fun _ : Fin p ↦ (0 : ℝ)))
  have hinl : ∀ i : Fin r, w (Sum.inl i) = (N.toEuclideanLin y - rhs) i := fun i ↦ by
    simp [w, S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hinr : ∀ i : Fin p, w (Sum.inr i) = (P.toEuclideanLin y) i := fun i ↦ by
    simp [w, S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change ‖w‖ ^ 2 = _
  have hsuml :
      ∑ i : Fin r, ‖w (Sum.inl i)‖ ^ 2 = ∑ i : Fin r, ‖(N.toEuclideanLin y - rhs) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hinl i]
  have hsumr :
      ∑ i : Fin p, ‖w (Sum.inr i)‖ ^ 2 = ∑ i : Fin p, ‖(P.toEuclideanLin y) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hinr i]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, hsuml, hsumr]

private lemma norm_toEuclideanLin_sq_eq_dotProduct {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖M.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ v.ofLp) := by
  have h1 : ‖M.toEuclideanLin v‖ ^ 2 = ⟪M.toEuclideanLin v, M.toEuclideanLin v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
  have hadj : LinearMap.adjoint M.toEuclideanLin = Mᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, ← LinearMap.adjoint_inner_left, hadj, ← toEuclideanLin_mul_same_apply, real_inner_comm]
  simp only [PiLp.inner_apply, dotProduct, mul_comm, RCLike.inner_apply]
  rfl

private lemma fromRows_gram_posDef_iff_injective {r p k : ℕ} (N : Matrix (Fin r) (Fin k) ℝ)
    (P : Matrix (Fin p) (Fin k) ℝ) :
    (Nᵀ * N + Pᵀ * P).PosDef ↔
      Function.Injective (Matrix.fromRows N P).toEuclideanLin := by
  have hzero : WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Fin r)).ofLp
      (fun _ : Fin p ↦ (0 : ℝ))) = 0 := by
    ext i; rcases i with i | i <;> rfl
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin k),
      ‖(Matrix.fromRows N P).toEuclideanLin v‖ ^ 2 =
        v.ofLp ⬝ᵥ ((Nᵀ * N + Pᵀ * P) *ᵥ v.ofLp) := by
    intro v
    have h := fromRows_norm_sq N P v 0
    rw [hzero, sub_zero, sub_zero, norm_toEuclideanLin_sq_eq_dotProduct,
      norm_toEuclideanLin_sq_eq_dotProduct] at h
    rw [h, Matrix.add_mulVec, dotProduct_add]
  have hsymm : (Nᵀ * N + Pᵀ * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  constructor
  · intro hpd
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv0 (WithLp.ofLp_injective 2 (by simpa using h))
    have hpos : 0 < v.ofLp ⬝ᵥ ((Nᵀ * N + Pᵀ * P) *ᵥ v.ofLp) := hpd.re_dotProduct_pos hv_lp
    rw [← hnorm_sq, hv, norm_zero, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hinj
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
    rw [star_trivial, ← hnorm_sq (WithLp.toLp 2 x)]
    have hne : (Matrix.fromRows N P).toEuclideanLin (WithLp.toLp 2 x) ≠ 0 := by
      intro h0
      have hx0 : WithLp.toLp 2 x = 0 := hinj (h0.trans (map_zero _).symm)
      exact hx (congrArg WithLp.ofLp hx0)
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

private lemma fromRows_pinv_elim {r p k : ℕ} (N : Matrix (Fin r) (Fin k) ℝ)
    (P : Matrix (Fin p) (Fin k) ℝ) (rhs : EuclideanSpace ℝ (Fin r))
    (hpd : (Nᵀ * N + Pᵀ * P).PosDef) :
    (Matrix.fromRows N P).pinv.toEuclideanLin
        (WithLp.toLp 2 (Sum.elim rhs.ofLp (fun _ : Fin p ↦ (0 : ℝ)))) =
      ((Nᵀ * N + Pᵀ * P)⁻¹ * Nᵀ).toEuclideanLin rhs := by
  let S := Matrix.fromRows N P
  let b' : EuclideanSpace ℝ (Fin r ⊕ Fin p) :=
    WithLp.toLp 2 (Sum.elim rhs.ofLp (fun _ : Fin p ↦ (0 : ℝ)))
  let G := Nᵀ * N + Pᵀ * P
  let yStar : EuclideanSpace ℝ (Fin k) := (G⁻¹ * Nᵀ).toEuclideanLin rhs
  have hGmul : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hpd.isUnit)
  have hnorm_eq : G.toEuclideanLin yStar = Nᵀ.toEuclideanLin rhs := by
    rw [← toEuclideanLin_mul_same_apply, ← Matrix.mul_assoc, hGmul, Matrix.one_mul]
  have horth : ∀ z : EuclideanSpace ℝ (Fin k),
      ⟪S.toEuclideanLin yStar - b', S.toEuclideanLin z⟫_ℝ = 0 := by
    intro z
    have hsuml :
        ∑ i : Fin r,
            (S.toEuclideanLin z) (Sum.inl i) *
              starRingEnd ℝ ((S.toEuclideanLin yStar - b') (Sum.inl i)) =
          ⟪N.toEuclideanLin yStar - rhs, N.toEuclideanLin z⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : (S.toEuclideanLin yStar - b') (Sum.inl i) =
          (N.toEuclideanLin yStar - rhs) i := by
        simp [S, b', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hri : (S.toEuclideanLin z) (Sum.inl i) = (N.toEuclideanLin z) i := by
        simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hli, hri]
    have hsumr :
        ∑ i : Fin p,
            (S.toEuclideanLin z) (Sum.inr i) *
              starRingEnd ℝ ((S.toEuclideanLin yStar - b') (Sum.inr i)) =
          ⟪P.toEuclideanLin yStar, P.toEuclideanLin z⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : (S.toEuclideanLin yStar - b') (Sum.inr i) = (P.toEuclideanLin yStar) i := by
        simp [S, b', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hri : (S.toEuclideanLin z) (Sum.inr i) = (P.toEuclideanLin z) i := by
        simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hli, hri]
    have h1 : ⟪S.toEuclideanLin yStar - b', S.toEuclideanLin z⟫_ℝ =
        ⟪N.toEuclideanLin yStar - rhs, N.toEuclideanLin z⟫_ℝ +
          ⟪P.toEuclideanLin yStar, P.toEuclideanLin z⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) hsuml hsumr
    have hadjN : LinearMap.adjoint N.toEuclideanLin = Nᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hadjP : LinearMap.adjoint P.toEuclideanLin = Pᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hGlin : (Nᵀ * N).toEuclideanLin yStar + (Pᵀ * P).toEuclideanLin yStar =
        G.toEuclideanLin yStar := by
      simp only [G, Matrix.toEuclideanLin, map_add, LinearMap.add_apply]
    rw [h1, ← LinearMap.adjoint_inner_left, hadjN, ← LinearMap.adjoint_inner_left, hadjP,
      ← inner_add_left, map_sub, ← toEuclideanLin_mul_same_apply Nᵀ N yStar,
      ← toEuclideanLin_mul_same_apply Pᵀ P yStar, sub_add_eq_add_sub, hGlin,
      hnorm_eq, sub_self, inner_zero_left]
  have hyStar_ls : S.IsLeastSquaresSol b' yStar := by
    intro y
    have hsplit : S.toEuclideanLin y - b' =
        (S.toEuclideanLin yStar - b') + S.toEuclideanLin (y - yStar) := by
      rw [map_sub]; abel
    have hpyth := norm_add_sq_real (S.toEuclideanLin yStar - b') (S.toEuclideanLin (y - yStar))
    rw [← hsplit, horth (y - yStar), mul_zero, add_zero] at hpyth
    have hle : ‖S.toEuclideanLin yStar - b'‖ ^ 2 ≤ ‖S.toEuclideanLin y - b'‖ ^ 2 := by
      linarith [sq_nonneg ‖S.toEuclideanLin (y - yStar)‖]
    nlinarith [norm_nonneg (S.toEuclideanLin yStar - b'), norm_nonneg (S.toEuclideanLin y - b')]
  have hlin_eq : S.toEuclideanLin (S.pinv.toEuclideanLin b') = S.toEuclideanLin yStar := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (Matrix.isLeastSquaresSol_pinv S b'),
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hyStar_ls]
  exact ((fromRows_gram_posDef_iff_injective N P).mp hpd) hlin_eq

end Helpers

section GeneralizedHybridFaFLSQR

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Generalized Hybrid FaFLSQR objective:
$\|N_{k+} y - \beta_0 e_0\|^2 + \lambda^2 \|J y\|^2$. -/
noncomputable def genHybridFaflsqrObjective (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
      ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 +
    lam ^ 2 * ‖J.toEuclideanLin y‖ ^ 2

/-- Definitional formula for `genHybridFaflsqrObjective`. -/
theorem genHybridFaflsqrObjective_def (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k lam J y =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
          ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 +
        lam ^ 2 * ‖J.toEuclideanLin y‖ ^ 2 := by rfl

@[simp, grind =] theorem genHybridFaflsqrObjective_zero_param (k : ℕ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k 0 J y =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
        ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 := by
  simp [genHybridFaflsqrObjective]

@[simp, grind =] theorem genHybridFaflsqrObjective_at_zero (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrObjective A b x₀ M k lam J 0 = ffgkBeta A b x₀ M 0 ^ 2 := by
  simp [genHybridFaflsqrObjective, norm_smul, PiLp.norm_single]

/-- With `J = 1`, `genHybridFaflsqrObjective` reduces to `hybridFaflsqrObjective`. -/
theorem genHybridFaflsqrObjective_one_eq (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k lam (1 : Matrix (Fin k) (Fin k) ℝ) y =
      hybridFaflsqrObjective A b x₀ M k lam y := by
  simp [genHybridFaflsqrObjective, hybridFaflsqrObjective_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_one]

/-- Stacked matrix `[N_{k+}; λ J]` for the generalized Hybrid FaFLSQR reformulation. -/
noncomputable def genHybridFaflsqrStackedMat (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    Matrix (Fin (k + 1) ⊕ Fin p) (Fin k) ℝ :=
  Matrix.fromRows (ffgkNMat A b x₀ M k) (lam • J)

/-- Definitional formula for `genHybridFaflsqrStackedMat`. -/
theorem genHybridFaflsqrStackedMat_def (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrStackedMat A b x₀ M k lam J =
      Matrix.fromRows (ffgkNMat A b x₀ M k) (lam • J) := by rfl

/-- Stacked right-hand side `[β₀ e₀; 0]` for the generalized Hybrid FaFLSQR reformulation. -/
noncomputable def genHybridFaflsqrStackedRHS (k p : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1) ⊕ Fin p) :=
  WithLp.toLp 2 (Sum.elim (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1).ofLp (fun _ ↦ 0))

/-- Definitional formula for `genHybridFaflsqrStackedRHS`. -/
theorem genHybridFaflsqrStackedRHS_def (k p : ℕ) :
    genHybridFaflsqrStackedRHS A b x₀ M k p =
      WithLp.toLp 2 (Sum.elim (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1).ofLp
        (fun _ ↦ 0)) := by rfl

/-- **Stacked least-squares identity.**
`genHybridFaflsqrObjective A b x₀ M k lam J y` equals the squared residual norm of
`[N_{k+}; λ J] y ≈ [β₀ e₀; 0]`. -/
theorem genHybridFaflsqrObjective_eq_stacked (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k lam J y =
      ‖(genHybridFaflsqrStackedMat A b x₀ M k lam J).toEuclideanLin y -
        genHybridFaflsqrStackedRHS A b x₀ M k p‖ ^ 2 := by
  rw [genHybridFaflsqrStackedMat_def, genHybridFaflsqrStackedRHS_def, fromRows_norm_sq]
  have hlin : (lam • J).toEuclideanLin y = lam • J.toEuclideanLin y := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, genHybridFaflsqrObjective_def]

/-- Gram matrix of `[N_{k+}; λ J]`:
`Sᵀ * S = N_{k+}ᵀ * N_{k+} + lam ^ 2 • (Jᵀ * J)`. -/
theorem genHybridFaflsqrStackedMat_transpose_mul_self (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    (genHybridFaflsqrStackedMat A b x₀ M k lam J)ᵀ *
        genHybridFaflsqrStackedMat A b x₀ M k lam J =
      (ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J) := by
  rw [genHybridFaflsqrStackedMat_def, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]

/-- Canonical generalized Hybrid FaFLSQR coefficient vector $y_k(\lambda, J)$ via the
Moore–Penrose pseudoinverse of `[N_{k+}; λ J] y ≈ [β₀ e₀; 0]`. -/
noncomputable def genHybridFaflsqrCoeff (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) : EuclideanSpace ℝ (Fin k) :=
  (genHybridFaflsqrStackedMat A b x₀ M k lam J).pinv.toEuclideanLin
    (genHybridFaflsqrStackedRHS A b x₀ M k p)

/-- Definitional formula for `genHybridFaflsqrCoeff`. -/
theorem genHybridFaflsqrCoeff_def (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrCoeff A b x₀ M k lam J =
      (genHybridFaflsqrStackedMat A b x₀ M k lam J).pinv.toEuclideanLin
        (genHybridFaflsqrStackedRHS A b x₀ M k p) := by rfl

/-- Generalized Hybrid FaFLSQR iterate $x_k(\lambda, J) = x_0 + Z_k y_k(\lambda, J)$. -/
noncomputable def genHybridFaflsqrIterate (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) : EuclideanSpace ℝ (Fin n) :=
  x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (genHybridFaflsqrCoeff A b x₀ M k lam J)

/-- Definitional formula for `genHybridFaflsqrIterate`. -/
theorem genHybridFaflsqrIterate_def (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrIterate A b x₀ M k lam J =
      x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (genHybridFaflsqrCoeff A b x₀ M k lam J) := by rfl

@[simp, grind =] theorem genHybridFaflsqrIterate_zero (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin 0) ℝ) :
    genHybridFaflsqrIterate A b x₀ M 0 lam J = x₀ := by
  have hc : genHybridFaflsqrCoeff A b x₀ M 0 lam J = 0 := Subsingleton.elim _ _
  rw [genHybridFaflsqrIterate_def, hc, map_zero, add_zero]

/-- The displacement `genHybridFaflsqrIterate A b x₀ M k lam J - x₀` lies in
`span {z_0, ..., z_{k-1}}`. -/
theorem genHybridFaflsqrIterate_sub_mem_span (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrIterate A b x₀ M k lam J - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
  rw [genHybridFaflsqrIterate_def, add_sub_cancel_left, ← range_ffgkZMat_eq_span]
  exact ⟨genHybridFaflsqrCoeff A b x₀ M k lam J, rfl⟩

/-- `genHybridFaflsqrCoeff A b x₀ M k lam J` always attains the global minimum of
`genHybridFaflsqrObjective A b x₀ M k lam J`. -/
theorem isLeast_genHybridFaflsqrObjective (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    IsLeast (Set.range (genHybridFaflsqrObjective A b x₀ M k lam J))
      (genHybridFaflsqrObjective A b x₀ M k lam J (genHybridFaflsqrCoeff A b x₀ M k lam J)) := by
  let S := genHybridFaflsqrStackedMat A b x₀ M k lam J
  let rhs := genHybridFaflsqrStackedRHS A b x₀ M k p
  refine ⟨⟨genHybridFaflsqrCoeff A b x₀ M k lam J, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [genHybridFaflsqrObjective_eq_stacked, genHybridFaflsqrObjective_eq_stacked]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.isLeastSquaresSol_pinv S rhs y) 2

/-- **Exact quadratic excess identity for generalized Hybrid FaFLSQR.** -/
theorem genHybridFaflsqrObjective_sub_min (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    let yStar := genHybridFaflsqrCoeff A b x₀ M k lam J
    genHybridFaflsqrObjective A b x₀ M k lam J y -
        genHybridFaflsqrObjective A b x₀ M k lam J yStar =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin (y - yStar)‖ ^ 2 +
        lam ^ 2 * ‖J.toEuclideanLin (y - yStar)‖ ^ 2 := by
  intro yStar
  let S := genHybridFaflsqrStackedMat A b x₀ M k lam J
  let rhs := genHybridFaflsqrStackedRHS A b x₀ M k p
  have h1 := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv S rhs y
  have h2 := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv S rhs yStar
  have hyStar_eq : S.pinv.toEuclideanLin rhs = yStar := rfl
  rw [hyStar_eq, sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at h2
  rw [genHybridFaflsqrObjective_eq_stacked, genHybridFaflsqrObjective_eq_stacked, h1, h2,
    hyStar_eq, add_sub_cancel_right]
  have hnorm := fromRows_norm_sq (ffgkNMat A b x₀ M k) (lam • J) (y - yStar) 0
  have hzero : WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Fin (k + 1))).ofLp
      (fun _ : Fin p ↦ (0 : ℝ))) = 0 := by
    ext i; rcases i with i | i <;> rfl
  rw [hzero, sub_zero, sub_zero] at hnorm
  have hlin : (lam • J).toEuclideanLin (y - yStar) = lam • J.toEuclideanLin (y - yStar) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hS : S = Matrix.fromRows (ffgkNMat A b x₀ M k) (lam • J) := rfl
  rw [hS, hnorm, hlin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Characterization of positive definiteness of $N_{k+}^T N_{k+} + \lambda^2 J^T J$ via
injectivity of `[N_{k+}; λ J]`. -/
theorem genHybridFaflsqr_gram_posDef_iff_stacked_injective (k : ℕ) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef ↔
      Function.Injective (genHybridFaflsqrStackedMat A b x₀ M k lam J).toEuclideanLin := by
  have hgram :
      (ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J) =
        (ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + (lam • J)ᵀ * (lam • J) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  rw [hgram, genHybridFaflsqrStackedMat_def]
  exact fromRows_gram_posDef_iff_injective (ffgkNMat A b x₀ M k) (lam • J)

/-- Whenever `lam ≠ 0` and `J.toEuclideanLin` is injective,
$N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive definite. -/
theorem genHybridFaflsqr_gram_posDef_of_injective (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    {p : ℕ} {J : Matrix (Fin p) (Fin k) ℝ} (hJ : Function.Injective J.toEuclideanLin) :
    ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef := by
  have hJJ : (Jᵀ * J).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self J (mulVec_injective_of_toEuclideanLin hJ)
  have hN : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact (hJJ.smul (sq_pos_of_ne_zero hlam)).posSemidef_add hN

variable {A} {b} {x₀} {M}

/-- When $\beta_j > 0$ for all $j \le k$, `genHybridFaflsqrObjective` equals
$\|b - A(x_0 + Z_k y)\|^2 + \lambda^2 \|J y\|^2$. -/
theorem genHybridFaflsqrObjective_eq_full {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k lam J y =
      ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)‖ ^ 2 +
        lam ^ 2 * ‖J.toEuclideanLin y‖ ^ 2 := by
  rw [genHybridFaflsqrObjective_def, faflsqr_norm_residual_eq hβ]

/-- Under `FFGKNoBreakdown A b x₀ M k`, $N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive
definite for every $\lambda \in \mathbb{R}$ and penalty matrix $J$. -/
theorem genHybridFaflsqr_gram_posDef_of_noBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef := by
  have hN : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self (ffgkNMat A b x₀ M k)
      (mulVec_injective_of_toEuclideanLin (ffgkNMat_toEuclideanLin_injective A b x₀ M hnb))
  have hJ : (lam ^ 2 • (Jᵀ * J)).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_conjTranspose_mul_self J).smul (sq_nonneg lam)
  exact hN.add_posSemidef hJ

/-- Closed-form normal-equation formula for `genHybridFaflsqrCoeff` whenever
$N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive definite. -/
theorem genHybridFaflsqrCoeff_eq_normal_inv {k : ℕ} {lam : ℝ}
    {p : ℕ} {J : Matrix (Fin p) (Fin k) ℝ}
    (hpd : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef) :
    genHybridFaflsqrCoeff A b x₀ M k lam J =
      (((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J))⁻¹ *
        (ffgkNMat A b x₀ M k)ᵀ).toEuclideanLin
          (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) := by
  have hgram :
      (ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + (lam • J)ᵀ * (lam • J) =
        (ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  have hpd' :
      ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + (lam • J)ᵀ * (lam • J)).PosDef := by
    rwa [hgram]
  rw [genHybridFaflsqrCoeff_def, genHybridFaflsqrStackedMat_def, genHybridFaflsqrStackedRHS_def,
    fromRows_pinv_elim (ffgkNMat A b x₀ M k) (lam • J) _ hpd', hgram]

/-- **Unique global minimization of generalized Hybrid FaFLSQR coefficients.** Whenever
$N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive definite, `genHybridFaflsqrCoeff` is the unique
global minimizer of `genHybridFaflsqrObjective`. -/
theorem genHybridFaflsqrCoeff_unique_minimizer {k : ℕ} {lam : ℝ}
    {p : ℕ} {J : Matrix (Fin p) (Fin k) ℝ}
    (hpd : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef)
    (y : EuclideanSpace ℝ (Fin k)) :
    genHybridFaflsqrObjective A b x₀ M k lam J y =
        genHybridFaflsqrObjective A b x₀ M k lam J
          (genHybridFaflsqrCoeff A b x₀ M k lam J) ↔
      y = genHybridFaflsqrCoeff A b x₀ M k lam J := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (genHybridFaflsqrObjective A b x₀ M k lam J) h⟩
  let yStar := genHybridFaflsqrCoeff A b x₀ M k lam J
  have hinj := (genHybridFaflsqr_gram_posDef_iff_stacked_injective A b x₀ M k lam J).mp hpd
  have hsub := genHybridFaflsqrObjective_sub_min A b x₀ M k lam J y
  dsimp only at hsub; rw [heq, sub_self] at hsub
  have hnorm := fromRows_norm_sq (ffgkNMat A b x₀ M k) (lam • J) (y - yStar) 0
  have hzero : WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Fin (k + 1))).ofLp
      (fun _ : Fin p ↦ (0 : ℝ))) = 0 := by
    ext i; rcases i with i | i <;> rfl
  have hlin : (lam • J).toEuclideanLin (y - yStar) = lam • J.toEuclideanLin (y - yStar) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hzero, sub_zero, sub_zero, hlin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hnorm
  have hsq0 : ‖(genHybridFaflsqrStackedMat A b x₀ M k lam J).toEuclideanLin (y - yStar)‖ ^ 2 =
      0 := by
    rw [genHybridFaflsqrStackedMat_def, hnorm]; exact hsub.symm
  exact sub_eq_zero.mp (hinj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).trans (map_zero _).symm))

/-- Existence and uniqueness of the minimizer of `genHybridFaflsqrObjective A b x₀ M k lam J`
whenever $N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive definite. -/
theorem genHybridFaflsqrCoeff_existsUnique_minimizer {k : ℕ} {lam : ℝ}
    {p : ℕ} {J : Matrix (Fin p) (Fin k) ℝ}
    (hpd : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef) :
    ∃! y : EuclideanSpace ℝ (Fin k),
      ∀ z : EuclideanSpace ℝ (Fin k),
        genHybridFaflsqrObjective A b x₀ M k lam J y ≤
          genHybridFaflsqrObjective A b x₀ M k lam J z :=
  ⟨genHybridFaflsqrCoeff A b x₀ M k lam J,
    fun z ↦ (isLeast_genHybridFaflsqrObjective A b x₀ M k lam J).2 ⟨z, rfl⟩,
    fun y hy ↦ (genHybridFaflsqrCoeff_unique_minimizer hpd y).mp
      (le_antisymm (hy _) ((isLeast_genHybridFaflsqrObjective A b x₀ M k lam J).2 ⟨y, rfl⟩))⟩

/-- **Unique optimality of the generalized Hybrid FaFLSQR iterate.** Whenever
$\beta_j > 0$ for all $j \le k$ and $N_{k+}^T N_{k+} + \lambda^2 J^T J$ is positive definite,
`genHybridFaflsqrIterate A b x₀ M k lam J` is the unique point $x_0 + Z_k y$ minimizing
`‖b - A(x₀ + Z_k y)‖² + λ² ‖J y‖²`. -/
theorem genHybridFaflsqrIterate_unique_minimizer {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) {lam : ℝ}
    {p : ℕ} {J : Matrix (Fin p) (Fin k) ℝ}
    (hpd : ((ffgkNMat A b x₀ M k)ᵀ * ffgkNMat A b x₀ M k + lam ^ 2 • (Jᵀ * J)).PosDef)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin k)}
    (hx : x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)
    (hmin : ∀ z : EuclideanSpace ℝ (Fin k),
      ‖b - A.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖J.toEuclideanLin y‖ ^ 2 ≤
        ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin z)‖ ^ 2 +
          lam ^ 2 * ‖J.toEuclideanLin z‖ ^ 2) :
    x = genHybridFaflsqrIterate A b x₀ M k lam J := by
  have hy_min : ∀ z : EuclideanSpace ℝ (Fin k),
      genHybridFaflsqrObjective A b x₀ M k lam J y ≤
        genHybridFaflsqrObjective A b x₀ M k lam J z := by
    intro z
    rw [genHybridFaflsqrObjective_eq_full hβ, genHybridFaflsqrObjective_eq_full hβ, ← hx]
    exact hmin z
  have hy_eq : y = genHybridFaflsqrCoeff A b x₀ M k lam J :=
    (genHybridFaflsqrCoeff_unique_minimizer hpd y).mp
      (le_antisymm (hy_min _) ((isLeast_genHybridFaflsqrObjective A b x₀ M k lam J).2 ⟨y, rfl⟩))
  rw [hx, hy_eq, genHybridFaflsqrIterate_def]

/-- **Existence and uniqueness of the generalized Hybrid FaFLSQR iterate.** Under
`FFGKNoBreakdown A b x₀ M k`, there exists a unique point $x = x_0 + Z_k y$ minimizing the
generalized Tikhonov objective `‖b - A x‖² + lam² ‖J y‖²`. -/
theorem genHybridFaflsqrIterate_existsUnique_minimizer {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin n), ∃ y : EuclideanSpace ℝ (Fin k),
      x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y ∧
      ∀ z : EuclideanSpace ℝ (Fin k),
        ‖b - A.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖J.toEuclideanLin y‖ ^ 2 ≤
          ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin z)‖ ^ 2 +
            lam ^ 2 * ‖J.toEuclideanLin z‖ ^ 2 := by
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb.beta_pos hj
  refine ⟨genHybridFaflsqrIterate A b x₀ M k lam J,
    ⟨genHybridFaflsqrCoeff A b x₀ M k lam J, rfl, fun z ↦ ?_⟩, ?_⟩
  · rw [genHybridFaflsqrIterate_def, ← genHybridFaflsqrObjective_eq_full hβ,
      ← genHybridFaflsqrObjective_eq_full hβ]
    exact (isLeast_genHybridFaflsqrObjective A b x₀ M k lam J).2 ⟨z, rfl⟩
  · rintro x ⟨y, hx, hmin⟩
    exact genHybridFaflsqrIterate_unique_minimizer hβ
      (genHybridFaflsqr_gram_posDef_of_noBreakdown hnb lam J) hx hmin

/-- For `J = 1` and `lam ≠ 0`, `genHybridFaflsqrCoeff` coincides with `hybridFaflsqrCoeff`. -/
theorem genHybridFaflsqrCoeff_one_eq_hybrid (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    genHybridFaflsqrCoeff A b x₀ M k lam (1 : Matrix (Fin k) (Fin k) ℝ) =
      hybridFaflsqrCoeff A b x₀ M k lam := by
  have h1inj : Function.Injective (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin := by
    have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin = LinearMap.id := by
      ext v i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [h1]; exact Function.injective_id
  have hpd := genHybridFaflsqr_gram_posDef_of_injective A b x₀ M k hlam h1inj
  rw [genHybridFaflsqrCoeff_eq_normal_inv hpd, hybridFaflsqrCoeff_def, Matrix.tikhonovMatrix_def]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For `J = 1` and `lam ≠ 0`, `genHybridFaflsqrIterate` coincides with
`hybridFaflsqrIterate`. -/
theorem genHybridFaflsqrIterate_one_eq_hybrid (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    genHybridFaflsqrIterate A b x₀ M k lam (1 : Matrix (Fin k) (Fin k) ℝ) =
      hybridFaflsqrIterate A b x₀ M k lam := by
  rw [genHybridFaflsqrIterate_def, genHybridFaflsqrCoeff_one_eq_hybrid A b x₀ M k hlam,
    hybridFaflsqrIterate_def]

/-- Under `FFGKNoBreakdown A b x₀ M k`, evaluating `genHybridFaflsqrCoeff` at `lam = 0`
recovers `faflsqrCoeff`. -/
theorem genHybridFaflsqrCoeff_zero_param {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrCoeff A b x₀ M k 0 J = faflsqrCoeff A b x₀ M k := by
  have hpd := genHybridFaflsqr_gram_posDef_of_noBreakdown hnb 0 J
  have hpinv := Matrix.pinv_eq_of_mulVec_injective
    (mulVec_injective_of_toEuclideanLin (ffgkNMat_toEuclideanLin_injective A b x₀ M hnb))
  rw [genHybridFaflsqrCoeff_eq_normal_inv hpd, faflsqrCoeff_def, hpinv]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Under `FFGKNoBreakdown A b x₀ M k`, evaluating `genHybridFaflsqrIterate` at `lam = 0`
recovers the unregularized iterate `faflsqrIterate`. -/
theorem genHybridFaflsqrIterate_zero_param {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k)
    {p : ℕ} (J : Matrix (Fin p) (Fin k) ℝ) :
    genHybridFaflsqrIterate A b x₀ M k 0 J = faflsqrIterate A b x₀ M k := by
  rw [genHybridFaflsqrIterate_def, genHybridFaflsqrCoeff_zero_param hnb, faflsqrIterate_def]

/-- Under `FFGKNoBreakdown A b x₀ M k`, for **every** `lam : ℝ` (including `lam = 0`),
`genHybridFaflsqrIterate` at `J = 1` coincides with `hybridFaflsqrIterate`. -/
theorem genHybridFaflsqrIterate_one_eq_hybrid_of_noBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) :
    genHybridFaflsqrIterate A b x₀ M k lam (1 : Matrix (Fin k) (Fin k) ℝ) =
      hybridFaflsqrIterate A b x₀ M k lam := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [genHybridFaflsqrIterate_zero_param hnb, hybridFaflsqrIterate_zero_param hnb]
  · exact genHybridFaflsqrIterate_one_eq_hybrid k hlam

end GeneralizedHybridFaFLSQR

end Papers.arxiv_2506_19666
