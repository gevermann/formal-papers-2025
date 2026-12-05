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

public import Papers.arxiv_2506_19666.FastFlexibleLSQRQR

/-!
# Fast Flexible LSQR: Direction Vectors and Iterative Update Recurrence

Formalization of the short-term direction-vector update and iterative solution update from
Section 3.3 (`\eqref{updateExpression}`, `\label{AlgorithmFaFLSQR}`) of Eva Mikušová and Iveta
Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"
(`arXiv:2506.19666v1`):

1. **Direction matrix and update vectors**: `faflsqrDMat` ($D_k = Z_k G_k^{-1}$) and
   `faflsqrD` ($d_k$, the last column of $D_{k+1}$), together with $D_k G_k = Z_k$,
   $G_k^T D_k^T = Z_k^T$, and prefix invariance `D_{k+1} = [D_k, d_k]`.
2. **Direction recurrence (`\eqref{updateExpression}`)**: under `FFGKNoBreakdown`,
   $d_k = g_{k,k}^{-1} (z_k - \sum_{i < k} g_{i,k} d_i)$.
3. **Iterative solution update (`\label{AlgorithmFaFLSQR}`)**: `faflsqrIterUpdate` satisfies
   `faflsqrIterUpdate A b x₀ M k = faflsqrIterate A b x₀ M k` and
   `‖b - A (faflsqrIterUpdate A b x₀ M k)‖ = |faflsqrQRPhi A b x₀ M k|` under `FFGKNoBreakdown`.

## Main declarations

* `Papers.«arxiv-2506.19666».faflsqrDMat`, `Papers.«arxiv-2506.19666».faflsqrD`,
  `Papers.«arxiv-2506.19666».faflsqrIterUpdate`,
  `Papers.«arxiv-2506.19666».faflsqrIterUpdate_eq_sum`.
* `Papers.«arxiv-2506.19666».faflsqrDMat_mul_qrG`,
  `Papers.«arxiv-2506.19666».faflsqrQRG_transpose_mul_DMat_transpose`,
  `Papers.«arxiv-2506.19666».faflsqrDMat_apply_castSucc`,
  `Papers.«arxiv-2506.19666».faflsqrDMat_apply_col`,
  `Papers.«arxiv-2506.19666».faflsqrDMat_toEuclideanLin_eq_sum`.
* `Papers.«arxiv-2506.19666».faflsqrD_recurrence`,
  `Papers.«arxiv-2506.19666».faflsqrIterUpdate_eq_faflsqrIterate`,
  `Papers.«arxiv-2506.19666».faflsqrIterUpdate_norm_residual_eq_abs_phi`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.3 (`\eqref{updateExpression}`, `\label{AlgorithmFaFLSQR}`).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma toEuclideanLin_coord {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) (r : Fin p) :
    (M.toEuclideanLin v) r = ∑ c : Fin q, M r c * v c := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_same_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℝ) (M₂ : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma blockUpper_inv_eq {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    {GNext : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hG : IsUnit G) {g : Fin k → ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    (hcc : ∀ i j : Fin k, GNext i.castSucc j.castSucc = G i j)
    (hcl : ∀ i : Fin k, GNext i.castSucc (Fin.last k) = g i)
    (hlc : ∀ j : Fin k, GNext (Fin.last k) j.castSucc = 0)
    (hll : GNext (Fin.last k) (Fin.last k) = γ) :
    GNext⁻¹ =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases γ⁻¹ (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (-γ⁻¹ * (G⁻¹ *ᵥ g) i') (fun j' ↦ G⁻¹ i' j') j) i := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [hlc, hll, mul_inv_cancel₀ hγ]
    | cast j' => simp [hlc, hll, (Fin.castSucc_lt_last j').ne']
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      have hGi : ∑ t : Fin k, GNext i'.castSucc t.castSucc * (-γ⁻¹ * (G⁻¹ *ᵥ g) t) =
          -γ⁻¹ * g i' := by
        calc ∑ t : Fin k, GNext i'.castSucc t.castSucc * (-γ⁻¹ * (G⁻¹ *ᵥ g) t)
            = (-γ⁻¹) * ∑ t : Fin k, G i' t * (G⁻¹ *ᵥ g) t := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [hcc i' t]; ring
          _ = (-γ⁻¹) * (G *ᵥ (G⁻¹ *ᵥ g)) i' := rfl
          _ = (-γ⁻¹) * g i' := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
      simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        Matrix.one_apply, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
      rw [hGi, hcl i']; ring
    | cast j' =>
      have hGGinv : ∑ t : Fin k, GNext i'.castSucc t.castSucc * G⁻¹ t j' = (G * G⁻¹) i' j' := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hcc i' t]
      simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero,
        add_zero, Matrix.one_apply, Fin.castSucc_inj]
      rw [hGGinv, Matrix.mul_nonsing_inv G hdet]
      simp [Matrix.one_apply]

end Helpers

section UpdateRecurrence

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Direction matrix $D_k = Z_k G_k^{-1} \in \mathbb{R}^{n \times k}$ of the iterative
FaFLSQR update. -/
noncomputable def faflsqrDMat (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  ffgkZMat A b x₀ M k * (faflsqrQRG A b x₀ M k)⁻¹

/-- Definitional formula for `faflsqrDMat`. -/
theorem faflsqrDMat_def (k : ℕ) :
    faflsqrDMat A b x₀ M k = ffgkZMat A b x₀ M k * (faflsqrQRG A b x₀ M k)⁻¹ := by rfl

/-- Direction vector $d_k \in \mathbb{R}^n$ (0-based: last column of $D_{k+1}$). -/
noncomputable def faflsqrD (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun r : Fin n ↦ faflsqrDMat A b x₀ M (k + 1) r (Fin.last k))

/-- Definitional formula for `faflsqrD`. -/
theorem faflsqrD_def (k : ℕ) :
    faflsqrD A b x₀ M k =
      WithLp.toLp 2 (fun r : Fin n ↦ faflsqrDMat A b x₀ M (k + 1) r (Fin.last k)) := by rfl

/-- Iterative FaFLSQR solution update: $x_0$ at $k = 0$, and
$x_{k+1} = x_k + f_{k+1}(k) d_k$. -/
noncomputable def faflsqrIterUpdate : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
      faflsqrIterUpdate k +
        faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k

/-- Definitional formula for `faflsqrIterUpdate`. -/
theorem faflsqrIterUpdate_def (k : ℕ) :
    faflsqrIterUpdate A b x₀ M k =
      Nat.rec x₀
        (fun j xj ↦ xj + faflsqrQRf A b x₀ M (j + 1) (Fin.last j) • faflsqrD A b x₀ M j)
        k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change faflsqrIterUpdate A b x₀ M k +
        faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k =
      Nat.rec x₀ _ k +
        faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k
    rw [ih]

@[simp, grind =] theorem faflsqrIterUpdate_zero :
    faflsqrIterUpdate A b x₀ M 0 = x₀ := by rfl

@[simp, grind =] theorem faflsqrIterUpdate_succ (k : ℕ) :
    faflsqrIterUpdate A b x₀ M (k + 1) =
      faflsqrIterUpdate A b x₀ M k +
        faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k := by rfl

/-- Closed sum expansion `faflsqrIterUpdate A b x₀ M k = x₀ + ∑ j, f_k(j) • d_j`. -/
theorem faflsqrIterUpdate_eq_sum (k : ℕ) :
    faflsqrIterUpdate A b x₀ M k =
      x₀ + ∑ j : Fin k, faflsqrQRf A b x₀ M k j • faflsqrD A b x₀ M j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [faflsqrIterUpdate_succ, ih, Fin.sum_univ_castSucc, ← add_assoc]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [faflsqrQRf_castSucc, Fin.val_castSucc]

private lemma faflsqrQRG_inv_eq {k : ℕ}
    (hβ : ∀ j : Fin (k + 1), 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1)) :
    let G := faflsqrQRG A b x₀ M k
    let γ := faflsqrQRG A b x₀ M (k + 1) (Fin.last k) (Fin.last k)
    let g : Fin k → ℝ := fun i ↦ faflsqrQRG A b x₀ M (k + 1) i.castSucc (Fin.last k)
    (faflsqrQRG A b x₀ M (k + 1))⁻¹ =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases γ⁻¹ (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (-γ⁻¹ * (G⁻¹ *ᵥ g) i') (fun j' ↦ G⁻¹ i' j') j) i :=
  blockUpper_inv_eq (faflsqrQRG_isUnit_of_beta A b x₀ M (fun i ↦ hβ i.castSucc))
    (faflsqrQRG_diag_pos_of_beta A b x₀ M hβ (Fin.last k)).ne'
    (faflsqrQRG_castSucc A b x₀ M k) (fun _ ↦ rfl)
    (faflsqrQRG_last_castSucc A b x₀ M k) rfl

private lemma faflsqrDMat_apply_castSucc_of_beta {k : ℕ}
    (hβ : ∀ j : Fin (k + 1), 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1))
    (r : Fin n) (j : Fin k) :
    faflsqrDMat A b x₀ M (k + 1) r j.castSucc = faflsqrDMat A b x₀ M k r j := by
  rw [faflsqrDMat_def, faflsqrDMat_def, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, faflsqrQRG_inv_eq A b x₀ M hβ]
  simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [ffgkZMat_apply]

private lemma faflsqrDMat_apply_col_of_beta {k : ℕ}
    (hβ : ∀ j : Fin k, 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1))
    (r : Fin n) (j : Fin k) :
    faflsqrDMat A b x₀ M k r j = faflsqrD A b x₀ M j r := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      rw [faflsqrDMat_apply_castSucc_of_beta A b x₀ M hβ]
      exact ih (fun i ↦ hβ i.castSucc) j'

variable {A} {b} {x₀} {M}

/-- Under `FFGKNoBreakdown A b x₀ M k`, $D_k G_k = Z_k$. -/
theorem faflsqrDMat_mul_qrG {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    faflsqrDMat A b x₀ M k * faflsqrQRG A b x₀ M k = ffgkZMat A b x₀ M k := by
  have hdet : IsUnit (faflsqrQRG A b x₀ M k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (faflsqrQRG_isUnit hnb)
  rw [faflsqrDMat_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Under `FFGKNoBreakdown A b x₀ M k`, $G_k^T D_k^T = Z_k^T$. -/
theorem faflsqrQRG_transpose_mul_DMat_transpose {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    (faflsqrQRG A b x₀ M k)ᵀ * (faflsqrDMat A b x₀ M k)ᵀ = (ffgkZMat A b x₀ M k)ᵀ := by
  rw [← Matrix.transpose_mul, faflsqrDMat_mul_qrG hnb]

/-- Column prefix invariance: the first `k` columns of `faflsqrDMat A b x₀ M (k + 1)` coincide
with `faflsqrDMat A b x₀ M k`. -/
theorem faflsqrDMat_apply_castSucc {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M (k + 1))
    (r : Fin n) (j : Fin k) :
    faflsqrDMat A b x₀ M (k + 1) r j.castSucc = faflsqrDMat A b x₀ M k r j :=
  faflsqrDMat_apply_castSucc_of_beta A b x₀ M (fun i ↦ hnb.beta_pos i.isLt) r j

/-- Every column `j : Fin k` of `faflsqrDMat A b x₀ M k` equals `faflsqrD A b x₀ M j`. -/
theorem faflsqrDMat_apply_col {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k)
    (r : Fin n) (j : Fin k) :
    faflsqrDMat A b x₀ M k r j = faflsqrD A b x₀ M j r :=
  faflsqrDMat_apply_col_of_beta A b x₀ M (fun i ↦ hnb.beta_pos i.isLt) r j

/-- Column linear-combination expansion of `(faflsqrDMat A b x₀ M k).toEuclideanLin y`. -/
theorem faflsqrDMat_toEuclideanLin_eq_sum {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k)
    (y : EuclideanSpace ℝ (Fin k)) :
    (faflsqrDMat A b x₀ M k).toEuclideanLin y =
      ∑ j : Fin k, y j • faflsqrD A b x₀ M j := by
  apply WithLp.ofLp_injective 2; ext r
  rw [toEuclideanLin_coord, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, faflsqrDMat_apply_col hnb, mul_comm]

/-- **Direction-vector update recurrence.**
Under `FFGKNoBreakdown A b x₀ M (k + 1)`,
$d_k = g_{k,k}^{-1} (z_k - \sum_{i < k} g_{i,k} d_i)$. -/
theorem faflsqrD_recurrence {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) :
    faflsqrD A b x₀ M k =
      (faflsqrQRG A b x₀ M (k + 1) (Fin.last k) (Fin.last k))⁻¹ •
        (ffgkZ A b x₀ M k -
          ∑ i : Fin k, faflsqrQRG A b x₀ M (k + 1) i.castSucc (Fin.last k) •
            faflsqrD A b x₀ M i) := by
  let hβ : ∀ j : Fin (k + 1), 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1) :=
    fun i ↦ hnb.beta_pos i.isLt
  let G := faflsqrQRG A b x₀ M k
  let γ := faflsqrQRG A b x₀ M (k + 1) (Fin.last k) (Fin.last k)
  let g : Fin k → ℝ := fun i ↦ faflsqrQRG A b x₀ M (k + 1) i.castSucc (Fin.last k)
  apply WithLp.ofLp_injective 2; ext r
  rw [faflsqrD_def, faflsqrDMat_def, WithLp.ofLp_toLp, Matrix.mul_apply, Fin.sum_univ_castSucc,
    faflsqrQRG_inv_eq A b x₀ M hβ]
  simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, ffgkZMat_apply,
    Fin.val_last, Fin.val_castSucc]
  have hsum :
      ∑ t : Fin k, ffgkZ A b x₀ M t r * (-γ⁻¹ * (G⁻¹ *ᵥ g) t) =
        -γ⁻¹ * ∑ i : Fin k, g i * faflsqrD A b x₀ M i r := by
    calc ∑ t : Fin k, ffgkZ A b x₀ M t r * (-γ⁻¹ * (G⁻¹ *ᵥ g) t)
        = (-γ⁻¹) * ∑ t : Fin k, ffgkZ A b x₀ M t r * ∑ i : Fin k, G⁻¹ t i * g i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct]; ring
      _ = (-γ⁻¹) * ∑ i : Fin k, g i * ∑ t : Fin k, ffgkZMat A b x₀ M k r t * G⁻¹ t i := by
            congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
              rw [ffgkZMat_apply]; ring
      _ = (-γ⁻¹) * ∑ i : Fin k, g i * faflsqrD A b x₀ M i r := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcol : ∑ t : Fin k, ffgkZMat A b x₀ M k r t * G⁻¹ t i =
                faflsqrDMat A b x₀ M k r i := by rw [faflsqrDMat_def, Matrix.mul_apply]
            rw [hcol, faflsqrDMat_apply_col_of_beta A b x₀ M (fun t ↦ hβ t.castSucc)]
  change ∑ t : Fin k, ffgkZ A b x₀ M t r * (-γ⁻¹ * (G⁻¹ *ᵥ g) t) + ffgkZ A b x₀ M k r * γ⁻¹ = _
  rw [hsum]
  simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  change -γ⁻¹ * ∑ i : Fin k, g i * faflsqrD A b x₀ M i r + ffgkZ A b x₀ M k r * γ⁻¹ =
    γ⁻¹ * (ffgkZ A b x₀ M k r - ∑ i : Fin k, g i * faflsqrD A b x₀ M i r)
  ring

/-- **Equivalence of iterative update and direct FaFLSQR.** Under
`FFGKNoBreakdown A b x₀ M k`, `faflsqrIterUpdate A b x₀ M k = faflsqrIterate A b x₀ M k`. -/
theorem faflsqrIterUpdate_eq_faflsqrIterate {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    faflsqrIterUpdate A b x₀ M k = faflsqrIterate A b x₀ M k := by
  rw [faflsqrIterUpdate_eq_sum, faflsqrIterate_def,
    faflsqrCoeff_eq_qrG_inv_mul_qrF hnb, ← toEuclideanLin_mul_same_apply,
    ← faflsqrDMat_def, faflsqrDMat_toEuclideanLin_eq_sum hnb]

/-- **Residual norm of the iterative update.** Under `FFGKNoBreakdown A b x₀ M k`,
`‖b - A (faflsqrIterUpdate A b x₀ M k)‖ = |faflsqrQRPhi A b x₀ M k|`. -/
theorem faflsqrIterUpdate_norm_residual_eq_abs_phi {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) :
    ‖b - A.toEuclideanLin (faflsqrIterUpdate A b x₀ M k)‖ = |faflsqrQRPhi A b x₀ M k| := by
  rw [faflsqrIterUpdate_eq_faflsqrIterate hnb]
  exact faflsqrIterate_norm_residual_eq_abs_phi (fun j hj ↦ hnb.beta_pos hj)

end UpdateRecurrence

end Papers.arxiv_2506_19666
