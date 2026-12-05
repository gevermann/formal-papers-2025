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

public import Papers.arxiv_2506_19666.FastFlexibleLSQR

/-!
# Fast Flexible LSQR: Constructive Givens QR Factorization

Formalization of the incremental Givens QR factorization of the upper Hessenberg matrix $N_{k+}$
and its reduced right-hand side from Section 3.3 (`\eqref{qrDecompositionL}`) of Eva Mikušová and
Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale
Regularization" (`arXiv:2506.19666v1`):

1. **Inductive Givens QR state**: explicit construction of `faflsqrQRQ`, `faflsqrQRG`,
   `faflsqrQRf`, and `faflsqrQRPhi` via `Matrix.givensMatrix`, `Matrix.givensCos`, and
   `Matrix.givensSin`.
2. **Orthogonality and upper triangularity**: membership of `faflsqrQRQ` in
   `Matrix.unitaryGroup` and `Matrix.orthogonalGroup`, upper triangularity and prefix invariance of
   `faflsqrQRG`, and prefix invariance of `faflsqrQRf`.
3. **Exact factorization and residual formula**: $Q_k N_{k+} = [G_k; 0]$,
   $Q_k (\beta_0 e_0) = [f_k; \Phi_{k+1}]$, invertibility of `G_k` and `G_k y_k = f_k` under
   `FFGKNoBreakdown`, and `‖b - A x_k‖ = |Φ_{k+1}|`.

## Main declarations

* `Papers.«arxiv-2506.19666».faflsqrQRQ`, `Papers.«arxiv-2506.19666».faflsqrQRG`,
  `Papers.«arxiv-2506.19666».faflsqrQRf`, `Papers.«arxiv-2506.19666».faflsqrQRPhi`.
* `Papers.«arxiv-2506.19666».faflsqrQRQ_mem_unitaryGroup`,
  `Papers.«arxiv-2506.19666».faflsqrQRQ_mem_orthogonalGroup`,
  `Papers.«arxiv-2506.19666».faflsqrQRG_isUpperTriangular`,
  `Papers.«arxiv-2506.19666».faflsqrQRG_prefix`,
  `Papers.«arxiv-2506.19666».faflsqrQRf_prefix`.
* `Papers.«arxiv-2506.19666».faflsqrQRQ_mul_NMat`,
  `Papers.«arxiv-2506.19666».faflsqrQRQ_toEuclideanLin_beta_single`,
  `Papers.«arxiv-2506.19666».faflsqr_norm_projected_residual_sq_eq`,
  `Papers.«arxiv-2506.19666».faflsqrQRG_diag_pos`,
  `Papers.«arxiv-2506.19666».faflsqrQRG_isUnit`,
  `Papers.«arxiv-2506.19666».faflsqrCoeff_eq_qrG_inv_mul_qrF`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_norm_residual_eq_abs_phi`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.3 (`\eqref{qrDecompositionL}`).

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

private def liftLastMat {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ Q i' j') j) i

@[simp] private lemma liftLastMat_castSucc_castSucc {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : liftLastMat Q i.castSucc j.castSucc = Q i j := by simp [liftLastMat]

@[simp] private lemma liftLastMat_castSucc_last {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (i : Fin k) : liftLastMat Q i.castSucc (Fin.last k) = 0 := by simp [liftLastMat]

@[simp] private lemma liftLastMat_last_castSucc {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (j : Fin k) : liftLastMat Q (Fin.last k) j.castSucc = 0 := by simp [liftLastMat]

@[simp] private lemma liftLastMat_last_last {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    liftLastMat Q (Fin.last k) (Fin.last k) = 1 := by simp [liftLastMat]

private lemma liftLastMat_mem_unitaryGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin k) ℝ) :
    liftLastMat Q ∈ Matrix.unitaryGroup (Fin (k + 1)) ℝ := by
  have hconj : (liftLastMat Q)ᴴ = liftLastMat Qᴴ := by
    ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp
  have hmul : liftLastMat Qᴴ * liftLastMat Q = liftLastMat (Qᴴ * Q) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.mul_apply]
  have hone : liftLastMat (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
    ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [Matrix.one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hconj, hmul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ, hone]

private lemma liftLastMat_mulVec_castSucc {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (k + 1) → ℝ) (i : Fin k) :
    (liftLastMat Q *ᵥ v) i.castSucc = (Q *ᵥ fun t ↦ v t.castSucc) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_castSucc]; simp

private lemma liftLastMat_mulVec_last {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (k + 1) → ℝ) :
    (liftLastMat Q *ᵥ v) (Fin.last k) = v (Fin.last k) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp

private lemma givensMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) (c s : ℝ) (v : I → ℝ) (r : I) :
    (Matrix.givensMatrix p q c s *ᵥ v) r =
      if r = p then c * v p + s * v q
      else if r = q then -s * v p + c * v q
      else v r := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hrp : r = p
  · subst hrp; simp only [↓reduceIte]
    have hsum :
        ∑ t : I, Matrix.givensMatrix r q c s r t * v t =
          Matrix.givensMatrix r q c s r r * v r + Matrix.givensMatrix r q c s r q * v q := by
      rw [← Finset.sum_subset (Finset.subset_univ ({r, q} : Finset I)), Finset.sum_pair hpq]
      intro t _ ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      rw [Matrix.givensMatrix_apply_of_ne_col ht.1 ht.2,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm ht.1)), zero_mul]
    rw [hsum, Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  · by_cases hrq : r = q
    · subst hrq; simp only [hrp, ↓reduceIte]
      have hsum :
          ∑ t : I, Matrix.givensMatrix p r c s r t * v t =
            Matrix.givensMatrix p r c s r p * v p + Matrix.givensMatrix p r c s r r * v r := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p, r} : Finset I)), Finset.sum_pair hpq]
        intro t _ ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        rw [Matrix.givensMatrix_apply_of_ne_col ht.1 ht.2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm ht.2)), zero_mul]
      rw [hsum, Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq, star_trivial,
        star_trivial]
    · simp only [hrp, hrq, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      · intro t _ htr; rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm htr)), zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma givens_liftLast_mulVec_cast {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (c s : ℝ) (v : Fin (k + 2) → ℝ) (i : Fin k) :
    ((Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s * liftLastMat Q) *ᵥ v)
        i.castSucc.castSucc =
      (Q *ᵥ fun t ↦ v t.castSucc) i.castSucc := by
  have hpq : (Fin.last k).castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  have h1 : i.castSucc.castSucc ≠ (Fin.last k).castSucc :=
    Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i))
  have h2 : i.castSucc.castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  rw [← Matrix.mulVec_mulVec, givensMatrix_mulVec hpq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
    liftLastMat_mulVec_castSucc]

private lemma givens_liftLast_mulVec_penult {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (c s : ℝ) (v : Fin (k + 2) → ℝ) :
    ((Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s * liftLastMat Q) *ᵥ v)
        (Fin.last k).castSucc =
      c * (Q *ᵥ fun t ↦ v t.castSucc) (Fin.last k) + s * v (Fin.last (k + 1)) := by
  have hpq : (Fin.last k).castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  rw [← Matrix.mulVec_mulVec, givensMatrix_mulVec hpq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    liftLastMat_mulVec_castSucc, liftLastMat_mulVec_last]

private lemma givens_liftLast_mulVec_last {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (c s : ℝ) (v : Fin (k + 2) → ℝ) :
    ((Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s * liftLastMat Q) *ᵥ v)
        (Fin.last (k + 1)) =
      -s * (Q *ᵥ fun t ↦ v t.castSucc) (Fin.last k) + c * v (Fin.last (k + 1)) := by
  have hpq : (Fin.last k).castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  rw [← Matrix.mulVec_mulVec, givensMatrix_mulVec hpq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq.symm), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    liftLastMat_mulVec_castSucc, liftLastMat_mulVec_last]

private lemma ffgkNMat_castSucc_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    ffgkNMat A b x₀ M (k + 1) i.castSucc j.castSucc = ffgkNMat A b x₀ M k i j := by
  simp [ffgkNMat_apply]

private lemma ffgkNMat_last_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin k) :
    ffgkNMat A b x₀ M (k + 1) (Fin.last (k + 1)) j.castSucc = 0 := by
  rw [ffgkNMat_apply]
  have h1 : ¬ ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≤ (j.castSucc : ℕ) := by
    simp only [Fin.val_last, Fin.val_castSucc]; omega
  have h2 : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≠ (j.castSucc : ℕ) + 1 := by
    simp only [Fin.val_last, Fin.val_castSucc]; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

private lemma ffgkNMat_castSucc_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin (k + 1)) :
    ffgkNMat A b x₀ M (k + 1) i.castSucc (Fin.last k) = ffgkNCoeff A b x₀ M i k := by
  rw [ffgkNMat_apply]
  have h1 : (i.castSucc : ℕ) ≤ (Fin.last k : ℕ) := by
    simp only [Fin.val_castSucc, Fin.val_last]; omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  simp only [Fin.val_castSucc, Fin.val_last]

private lemma ffgkNMat_last_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ffgkNMat A b x₀ M (k + 1) (Fin.last (k + 1)) (Fin.last k) = ffgkBeta A b x₀ M (k + 1) := by
  rw [ffgkNMat_apply]
  have h1 : ¬ ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≤ (Fin.last k : ℕ) := by
    simp only [Fin.val_last]; omega
  have h2 : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) = (Fin.last k : ℕ) + 1 := by
    simp only [Fin.val_last]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  simp only [Fin.val_last]

end Helpers

section GivensQR

variable {m n : ℕ}

private noncomputable def faflsqrQRState (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ×
      Matrix (Fin k) (Fin k) ℝ ×
      EuclideanSpace ℝ (Fin k) ×
      ℝ
  | 0 => (1, 0, 0, ffgkBeta A b x₀ M 0)
  | k + 1 =>
    let prev := faflsqrQRState A b x₀ M k
    let Qk := prev.1
    let Gk := prev.2.1
    let fk := prev.2.2.1
    let phik := prev.2.2.2
    let w : Fin (k + 1) → ℝ := Qk *ᵥ fun i ↦ ffgkNCoeff A b x₀ M i k
    let a : ℝ := w (Fin.last k)
    let bNew : ℝ := ffgkBeta A b x₀ M (k + 1)
    let c : ℝ := Matrix.givensCos a bNew
    let s : ℝ := Matrix.givensSin a bNew
    let J := Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s
    let GNext : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (Real.sqrt (a ^ 2 + bNew ^ 2)) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (w i'.castSucc) (fun j' ↦ Gk i' j') j) i
    (J * liftLastMat Qk, GNext, WithLp.toLp 2 (Fin.snoc fk.ofLp (c * phik)), -s * phik)

variable (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Explicit `(k + 1) × (k + 1)` orthogonal Givens QR rotation product $Q_k$ for $N_{k+}$. -/
noncomputable def faflsqrQRQ (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (faflsqrQRState A b x₀ M k).1

/-- Explicit `k × k` upper triangular factor $G_k$ in $Q_k N_{k+} = [G_k; 0]$. -/
noncomputable def faflsqrQRG (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (faflsqrQRState A b x₀ M k).2.1

/-- Transformed right-hand-side prefix $f_k \in \mathbb{R}^k$ in
$Q_k (\beta_0 e_0) = [f_k; \Phi_{k+1}]$. -/
noncomputable def faflsqrQRf (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  (faflsqrQRState A b x₀ M k).2.2.1

/-- Scalar trailing component $\Phi_{k+1} \in \mathbb{R}$ in
$Q_k (\beta_0 e_0) = [f_k; \Phi_{k+1}]$. -/
noncomputable def faflsqrQRPhi (k : ℕ) : ℝ :=
  (faflsqrQRState A b x₀ M k).2.2.2

@[simp, grind =] theorem faflsqrQRQ_zero : faflsqrQRQ A b x₀ M 0 = 1 := by rfl

/-- Step recurrence for `faflsqrQRQ`: extending $Q_k$ by `1` in index $k + 1$ and
left-multiplying by the Givens rotation annihilating $\beta_{k+1}$ in rows `(k, k + 1)`. -/
theorem faflsqrQRQ_succ (k : ℕ) :
    let a := (faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k)
    let bNew := ffgkBeta A b x₀ M (k + 1)
    let extQ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases 0 (fun j' ↦ faflsqrQRQ A b x₀ M k i' j') j) i
    faflsqrQRQ A b x₀ M (k + 1) =
      Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1))
        (Matrix.givensCos a bNew) (Matrix.givensSin a bNew) * extQ := by rfl

@[simp, grind =] theorem faflsqrQRPhi_zero :
    faflsqrQRPhi A b x₀ M 0 = ffgkBeta A b x₀ M 0 := by rfl

@[simp, grind =] theorem faflsqrQRG_castSucc (k : ℕ) (i j : Fin k) :
    faflsqrQRG A b x₀ M (k + 1) i.castSucc j.castSucc = faflsqrQRG A b x₀ M k i j := by
  simp [faflsqrQRG, faflsqrQRState]

@[simp, grind =] theorem faflsqrQRG_last_castSucc (k : ℕ) (j : Fin k) :
    faflsqrQRG A b x₀ M (k + 1) (Fin.last k) j.castSucc = 0 := by
  simp [faflsqrQRG, faflsqrQRState]

/-- Last column (strictly above diagonal) entry of `faflsqrQRG A b x₀ M (k + 1)`. -/
theorem faflsqrQRG_castSucc_last (k : ℕ) (i : Fin k) :
    faflsqrQRG A b x₀ M (k + 1) i.castSucc (Fin.last k) =
      (faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) i.castSucc := by
  simp [faflsqrQRG, faflsqrQRQ, faflsqrQRState]

/-- Last diagonal entry of `faflsqrQRG A b x₀ M (k + 1)`. -/
theorem faflsqrQRG_last_last (k : ℕ) :
    faflsqrQRG A b x₀ M (k + 1) (Fin.last k) (Fin.last k) =
      Real.sqrt
        (((faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k)) ^ 2 +
          ffgkBeta A b x₀ M (k + 1) ^ 2) := by
  simp [faflsqrQRG, faflsqrQRQ, faflsqrQRState]

/-- Prefix invariance of `faflsqrQRG`: `G_j` is the leading `j × j` principal submatrix of `G_k`
for every `j ≤ k`. -/
theorem faflsqrQRG_prefix {j k : ℕ} (hjk : j ≤ k) (r s : Fin j) :
    faflsqrQRG A b x₀ M k (Fin.castLE hjk r) (Fin.castLE hjk s) =
      faflsqrQRG A b x₀ M j r s := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact Fin.elim0 r
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · exact (faflsqrQRG_castSucc A b x₀ M k _ _).trans (ih (Nat.lt_succ_iff.mp hlt))

@[simp, grind =] theorem faflsqrQRf_castSucc (k : ℕ) (i : Fin k) :
    faflsqrQRf A b x₀ M (k + 1) i.castSucc = faflsqrQRf A b x₀ M k i := by
  simp [faflsqrQRf, faflsqrQRState]

@[simp, grind =] theorem faflsqrQRf_last (k : ℕ) :
    faflsqrQRf A b x₀ M (k + 1) (Fin.last k) =
      Matrix.givensCos
        ((faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k))
        (ffgkBeta A b x₀ M (k + 1)) * faflsqrQRPhi A b x₀ M k := by
  simp [faflsqrQRf, faflsqrQRQ, faflsqrQRPhi, faflsqrQRState]

/-- Prefix invariance of `faflsqrQRf`: `f_j` is the leading length-`j` prefix of `f_k` for every
`j ≤ k`. -/
theorem faflsqrQRf_prefix {j k : ℕ} (hjk : j ≤ k) (i : Fin j) :
    faflsqrQRf A b x₀ M k (Fin.castLE hjk i) = faflsqrQRf A b x₀ M j i := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · exact (faflsqrQRf_castSucc A b x₀ M k _).trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Step recurrence for `faflsqrQRPhi`. -/
theorem faflsqrQRPhi_succ (k : ℕ) :
    faflsqrQRPhi A b x₀ M (k + 1) =
      -Matrix.givensSin
        ((faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k))
        (ffgkBeta A b x₀ M (k + 1)) * faflsqrQRPhi A b x₀ M k := by
  simp [faflsqrQRPhi, faflsqrQRQ, faflsqrQRState]

/-- The constructive Givens rotation product `faflsqrQRQ A b x₀ M k` belongs to
`Matrix.unitaryGroup (Fin (k + 1)) ℝ`. -/
theorem faflsqrQRQ_mem_unitaryGroup (k : ℕ) :
    faflsqrQRQ A b x₀ M k ∈ Matrix.unitaryGroup (Fin (k + 1)) ℝ := by
  induction k with
  | zero => rw [faflsqrQRQ_zero]; exact Submonoid.one_mem _
  | succ k ih =>
    let a := (faflsqrQRQ A b x₀ M k *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k)
    let bNew := ffgkBeta A b x₀ M (k + 1)
    have hpq : (Fin.last k).castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
    have hJ := Matrix.givensMatrix_mem_unitaryGroup hpq
      (Matrix.norm_sq_givensCos_add_norm_sq_givensSin a bNew)
    change Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1))
        (Matrix.givensCos a bNew) (Matrix.givensSin a bNew) *
      liftLastMat (faflsqrQRQ A b x₀ M k) ∈ Matrix.unitaryGroup (Fin (k + 2)) ℝ
    exact Submonoid.mul_mem _ hJ (liftLastMat_mem_unitaryGroup ih)

/-- The constructive Givens rotation product `faflsqrQRQ A b x₀ M k` belongs to
`Matrix.orthogonalGroup (Fin (k + 1)) ℝ`. -/
theorem faflsqrQRQ_mem_orthogonalGroup (k : ℕ) :
    faflsqrQRQ A b x₀ M k ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h := Matrix.mem_unitaryGroup_iff.mp (faflsqrQRQ_mem_unitaryGroup A b x₀ M k)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Orthogonality relation $Q_k^T Q_k = I_{k+1}$. -/
@[simp] theorem faflsqrQRQ_transpose_mul_self (k : ℕ) :
    (faflsqrQRQ A b x₀ M k)ᵀ * faflsqrQRQ A b x₀ M k = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp
    (faflsqrQRQ_mem_orthogonalGroup A b x₀ M k)

/-- Orthogonality relation $Q_k Q_k^T = I_{k+1}$. -/
@[simp] theorem faflsqrQRQ_mul_transpose_self (k : ℕ) :
    faflsqrQRQ A b x₀ M k * (faflsqrQRQ A b x₀ M k)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp
    (faflsqrQRQ_mem_orthogonalGroup A b x₀ M k)

/-- Applying `faflsqrQRQ A b x₀ M k` preserves Euclidean norms. -/
theorem faflsqrQRQ_norm_toEuclideanLin (k : ℕ) (w : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖(faflsqrQRQ A b x₀ M k).toEuclideanLin w‖ = ‖w‖ :=
  (Matrix.IsUnitaryCols.of_mem_unitaryGroup
    (faflsqrQRQ_mem_unitaryGroup A b x₀ M k)).norm_toEuclideanLin w

/-- The factor `faflsqrQRG A b x₀ M k` is upper triangular. -/
theorem faflsqrQRG_isUpperTriangular (k : ℕ) :
    (faflsqrQRG A b x₀ M k).IsUpperTriangular := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro i j hji
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd hji (lt_irrefl _)
      | cast j' => exact faflsqrQRG_last_castSucc A b x₀ M k j'
    | cast i' =>
      cases j using Fin.lastCases with
      | last => exact absurd hji (Fin.castSucc_lt_last i').not_gt
      | cast j' => rw [faflsqrQRG_castSucc]; exact ih (Fin.castSucc_lt_castSucc_iff.mp hji)

/-- **Exact Givens QR factorization of $N_{k+}$.**
Unconditionally, $Q_k N_{k+} = [G_k; 0]$. -/
theorem faflsqrQRQ_mul_NMat (k : ℕ) :
    faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k =
      Matrix.of fun i j ↦ Fin.lastCases 0 (fun i' ↦ faflsqrQRG A b x₀ M k i' j) i := by
  induction k with
  | zero => ext i j; exact Fin.elim0 j
  | succ k ih =>
    let Qk := faflsqrQRQ A b x₀ M k
    let Gk := faflsqrQRG A b x₀ M k
    let nCol : Fin (k + 1) → ℝ := fun r ↦ ffgkNCoeff A b x₀ M r k
    let a := (Qk *ᵥ nCol) (Fin.last k)
    let bNew := ffgkBeta A b x₀ M (k + 1)
    let c := Matrix.givensCos a bNew
    let s := Matrix.givensSin a bNew
    let J := Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s
    have hQ_step : faflsqrQRQ A b x₀ M (k + 1) = J * liftLastMat Qk := rfl
    ext i j
    have hcol :
        (faflsqrQRQ A b x₀ M (k + 1) * ffgkNMat A b x₀ M (k + 1)) i j =
          ((J * liftLastMat Qk) *ᵥ (ffgkNMat A b x₀ M (k + 1)).col j) i := by
      rw [hQ_step]; rfl
    rw [hcol]
    cases j using Fin.lastCases with
    | last =>
      have hcast : (fun t : Fin (k + 1) ↦
          (ffgkNMat A b x₀ M (k + 1)).col (Fin.last k) t.castSucc) = nCol :=
        funext fun t ↦ ffgkNMat_castSucc_last A b x₀ M k t
      have hbot : (ffgkNMat A b x₀ M (k + 1)).col (Fin.last k) (Fin.last (k + 1)) = bNew :=
        ffgkNMat_last_last A b x₀ M k
      cases i using Fin.lastCases with
      | last =>
        rw [givens_liftLast_mulVec_last, hcast, hbot]
        have hann := Matrix.neg_star_givensSin_mul_add_star_givensCos_mul a bNew
        simp only [star_trivial] at hann
        rw [Matrix.of_apply, Fin.lastCases_last]; exact hann
      | cast i' =>
        cases i' using Fin.lastCases with
        | last =>
          rw [givens_liftLast_mulVec_penult, hcast, hbot, Matrix.of_apply, Fin.lastCases_castSucc,
            faflsqrQRG_last_last]
          have hcomp := Matrix.givensCos_mul_add_givensSin_mul a bNew
          simp only [Real.norm_eq_abs, sq_abs] at hcomp
          exact hcomp
        | cast i'' =>
          rw [givens_liftLast_mulVec_cast, hcast, Matrix.of_apply, Fin.lastCases_castSucc,
            faflsqrQRG_castSucc_last]
    | cast j' =>
      have hcast : (fun t : Fin (k + 1) ↦
          (ffgkNMat A b x₀ M (k + 1)).col j'.castSucc t.castSucc) =
          (ffgkNMat A b x₀ M k).col j' :=
        funext fun t ↦ ffgkNMat_castSucc_castSucc A b x₀ M k t j'
      have hbot : (ffgkNMat A b x₀ M (k + 1)).col j'.castSucc (Fin.last (k + 1)) = 0 :=
        ffgkNMat_last_castSucc A b x₀ M k j'
      have hih : ∀ r : Fin (k + 1), (Qk *ᵥ (ffgkNMat A b x₀ M k).col j') r =
          Fin.lastCases 0 (fun r' ↦ Gk r' j') r := fun r ↦ by
        simpa [Qk, Gk, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
          congrFun (congrFun ih r) j'
      cases i using Fin.lastCases with
      | last => rw [givens_liftLast_mulVec_last, hcast, hih, hbot]; simp
      | cast i' =>
        cases i' using Fin.lastCases with
        | last =>
          rw [givens_liftLast_mulVec_penult, hcast, hih, hbot, Matrix.of_apply,
            Fin.lastCases_castSucc, faflsqrQRG_last_castSucc]; simp
        | cast i'' =>
          rw [givens_liftLast_mulVec_cast, hcast, hih, Matrix.of_apply, Fin.lastCases_castSucc,
            Fin.lastCases_castSucc, faflsqrQRG_castSucc]

/-- Upper `k` rows of `Q_k * N_{k+}` equal `G_k`. -/
theorem faflsqrQRQ_mul_NMat_castSucc (k : ℕ) (i j : Fin k) :
    (faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k) i.castSucc j = faflsqrQRG A b x₀ M k i j := by
  rw [faflsqrQRQ_mul_NMat]; simp

/-- Bottom row of `Q_k * N_{k+}` equals `0`. -/
theorem faflsqrQRQ_mul_NMat_last (k : ℕ) (j : Fin k) :
    (faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k) (Fin.last k) j = 0 := by
  rw [faflsqrQRQ_mul_NMat]; simp

/-- **Exact Givens transformation of $\beta_0 e_0$.**
Unconditionally, $Q_k (\beta_0 e_0) = [f_k; \Phi_{k+1}]$. -/
theorem faflsqrQRQ_toEuclideanLin_beta_single (k : ℕ) :
    (faflsqrQRQ A b x₀ M k).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) =
      WithLp.toLp 2 (Fin.snoc (faflsqrQRf A b x₀ M k).ofLp (faflsqrQRPhi A b x₀ M k)) := by
  induction k with
  | zero =>
    apply WithLp.ofLp_injective 2; ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [faflsqrQRQ_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    simp [Fin.snoc]
  | succ k ih =>
    let Qk := faflsqrQRQ A b x₀ M k
    let fk := faflsqrQRf A b x₀ M k
    let phik := faflsqrQRPhi A b x₀ M k
    let a := (Qk *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r k) (Fin.last k)
    let bNew := ffgkBeta A b x₀ M (k + 1)
    let c := Matrix.givensCos a bNew
    let s := Matrix.givensSin a bNew
    let J := Matrix.givensMatrix (Fin.last k).castSucc (Fin.last (k + 1)) c s
    have hQ_step : faflsqrQRQ A b x₀ M (k + 1) = J * liftLastMat Qk := rfl
    let rhsNext : Fin (k + 2) → ℝ :=
      (ffgkBeta A b x₀ M 0 • (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ))).ofLp
    let rhsPrev : Fin (k + 1) → ℝ :=
      (ffgkBeta A b x₀ M 0 • (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ))).ofLp
    have hrhs_cast : (fun t : Fin (k + 1) ↦ rhsNext t.castSucc) = rhsPrev := by
      ext t; by_cases ht : t = 0
      · subst ht; simp [rhsNext, rhsPrev]
      · have hne : t.castSucc ≠ (0 : Fin (k + 2)) := fun h ↦
          ht (Fin.ext (by simpa using congrArg Fin.val h))
        simp [rhsNext, rhsPrev, ht, hne]
    have hrhs_last : rhsNext (Fin.last (k + 1)) = 0 := by
      have hne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      simp [rhsNext, hne]
    have hih_vec : Qk *ᵥ rhsPrev = Fin.snoc fk.ofLp phik := by
      have h := congrArg WithLp.ofLp ih
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h
    apply WithLp.ofLp_injective 2; ext i
    have hlhs :
        ((faflsqrQRQ A b x₀ M (k + 1)).toEuclideanLin
          (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)).ofLp i =
          ((J * liftLastMat Qk) *ᵥ rhsNext) i := by
      rw [hQ_step]; rfl
    rw [hlhs, WithLp.ofLp_toLp]
    cases i using Fin.lastCases with
    | last =>
      rw [givens_liftLast_mulVec_last, hrhs_cast, hih_vec, hrhs_last, Fin.snoc_last,
        Fin.snoc_last, faflsqrQRPhi_succ]
      ring
    | cast i' =>
      cases i' using Fin.lastCases with
      | last =>
        rw [givens_liftLast_mulVec_penult, hrhs_cast, hih_vec, hrhs_last, Fin.snoc_last,
          Fin.snoc_castSucc, faflsqrQRf_last]
        change c * phik + s * 0 = Matrix.givensCos a bNew * phik; ring
      | cast i'' =>
        rw [givens_liftLast_mulVec_cast, hrhs_cast, hih_vec, Fin.snoc_castSucc, Fin.snoc_castSucc,
          faflsqrQRf_castSucc]

/-- Upper `k` coordinates of $Q_k (\beta_0 e_0)$ equal `faflsqrQRf A b x₀ M k`. -/
theorem faflsqrQRQ_toEuclideanLin_beta_single_castSucc (k : ℕ) (i : Fin k) :
    ((faflsqrQRQ A b x₀ M k).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)) i.castSucc =
      faflsqrQRf A b x₀ M k i := by
  rw [faflsqrQRQ_toEuclideanLin_beta_single]; simp

/-- Last coordinate of $Q_k (\beta_0 e_0)$ equals `faflsqrQRPhi A b x₀ M k`. -/
theorem faflsqrQRQ_toEuclideanLin_beta_single_last (k : ℕ) :
    ((faflsqrQRQ A b x₀ M k).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)) (Fin.last k) =
      faflsqrQRPhi A b x₀ M k := by
  rw [faflsqrQRQ_toEuclideanLin_beta_single]; simp

/-- **Pythagorean Givens QR residual identity.** Unconditionally for every
`y : EuclideanSpace ℝ (Fin k)`,
`‖N_{k+} y - β₀ e₀‖² = ‖G_k y - f_k‖² + Φ_{k+1}²`. -/
theorem faflsqr_norm_projected_residual_sq_eq (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
        ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 =
      ‖(faflsqrQRG A b x₀ M k).toEuclideanLin y - faflsqrQRf A b x₀ M k‖ ^ 2 +
        faflsqrQRPhi A b x₀ M k ^ 2 := by
  have hQnorm := faflsqrQRQ_norm_toEuclideanLin A b x₀ M k
    ((ffgkNMat A b x₀ M k).toEuclideanLin y -
      ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)
  rw [← hQnorm, map_sub, ← toEuclideanLin_mul_same_apply, faflsqrQRQ_toEuclideanLin_beta_single,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord :
        ((faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k).toEuclideanLin y) i.castSucc =
          ((faflsqrQRG A b x₀ M k).toEuclideanLin y) i := by
      rw [toEuclideanLin_coord, toEuclideanLin_coord]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [faflsqrQRQ_mul_NMat_castSucc]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hcoord, Fin.snoc_castSucc]
  · have hlast :
        ((faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k).toEuclideanLin y) (Fin.last k) = 0 := by
      rw [toEuclideanLin_coord]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [faflsqrQRQ_mul_NMat_last, zero_mul]
    have hsub :
        (((faflsqrQRQ A b x₀ M k * ffgkNMat A b x₀ M k).toEuclideanLin y -
            WithLp.toLp 2 (Fin.snoc (faflsqrQRf A b x₀ M k).ofLp
              (faflsqrQRPhi A b x₀ M k))).ofLp (Fin.last k)) =
          -faflsqrQRPhi A b x₀ M k := by
      simp only [PiLp.sub_apply, Fin.snoc_last]
      rw [hlast, zero_sub]
    rw [Real.norm_eq_abs, sq_abs, hsub, neg_sq]

/-- Every diagonal entry of `faflsqrQRG A b x₀ M k` dominates $\beta_{j+1}$:
`ffgkBeta A b x₀ M (j + 1) ≤ faflsqrQRG A b x₀ M k j j`. -/
theorem ffgkBeta_le_faflsqrQRG_diag (k : ℕ) (j : Fin k) :
    ffgkBeta A b x₀ M ((j : ℕ) + 1) ≤ faflsqrQRG A b x₀ M k j j := by
  have hle : (j : ℕ) + 1 ≤ k := j.isLt
  have hpref := faflsqrQRG_prefix A b x₀ M hle (Fin.last (j : ℕ)) (Fin.last (j : ℕ))
  have hcast : Fin.castLE hle (Fin.last (j : ℕ)) = j := by ext; simp
  rw [hcast] at hpref; rw [hpref, faflsqrQRG_last_last]
  have hsq : ffgkBeta A b x₀ M ((j : ℕ) + 1) ^ 2 ≤
      ((faflsqrQRQ A b x₀ M j *ᵥ fun r ↦ ffgkNCoeff A b x₀ M r j) (Fin.last j)) ^ 2 +
        ffgkBeta A b x₀ M ((j : ℕ) + 1) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  calc ffgkBeta A b x₀ M ((j : ℕ) + 1)
      = Real.sqrt (ffgkBeta A b x₀ M ((j : ℕ) + 1) ^ 2) :=
          (Real.sqrt_sq (ffgkBeta_nonneg A b x₀ M ((j : ℕ) + 1))).symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq

/-- Whenever $\beta_{i+1} > 0$ for all `i : Fin k`, every diagonal entry of `faflsqrQRG A b x₀ M k`
is strictly positive. -/
theorem faflsqrQRG_diag_pos_of_beta {k : ℕ}
    (hβ : ∀ j : Fin k, 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1)) (j : Fin k) :
    0 < faflsqrQRG A b x₀ M k j j :=
  lt_of_lt_of_le (hβ j) (ffgkBeta_le_faflsqrQRG_diag A b x₀ M k j)

/-- Whenever $\beta_{i+1} > 0$ for all `i : Fin k`, `faflsqrQRG A b x₀ M k` is invertible. -/
theorem faflsqrQRG_isUnit_of_beta {k : ℕ}
    (hβ : ∀ j : Fin k, 0 < ffgkBeta A b x₀ M ((j : ℕ) + 1)) :
    IsUnit (faflsqrQRG A b x₀ M k) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (faflsqrQRG_isUpperTriangular A b x₀ M k), isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (faflsqrQRG_diag_pos_of_beta A b x₀ M hβ j).ne'

variable {A} {b} {x₀} {M}

/-- Under `FFGKNoBreakdown A b x₀ M k`, every diagonal entry of `faflsqrQRG A b x₀ M k` is
strictly positive. -/
theorem faflsqrQRG_diag_pos {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) (j : Fin k) :
    0 < faflsqrQRG A b x₀ M k j j :=
  faflsqrQRG_diag_pos_of_beta A b x₀ M (fun i ↦ hnb.beta_pos i.isLt) j

/-- Under `FFGKNoBreakdown A b x₀ M k`, `0 < (faflsqrQRG A b x₀ M k).det`. -/
theorem faflsqrQRG_det_pos {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    0 < (faflsqrQRG A b x₀ M k).det := by
  rw [Matrix.det_of_isUpperTriangular (faflsqrQRG_isUpperTriangular A b x₀ M k)]
  exact Finset.prod_pos fun j _ ↦ faflsqrQRG_diag_pos hnb j

/-- Under `FFGKNoBreakdown A b x₀ M k`, `faflsqrQRG A b x₀ M k` is invertible (`IsUnit`). -/
theorem faflsqrQRG_isUnit {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    IsUnit (faflsqrQRG A b x₀ M k) :=
  faflsqrQRG_isUnit_of_beta A b x₀ M (fun i ↦ hnb.beta_pos i.isLt)

/-- Under `FFGKNoBreakdown A b x₀ M k`, `faflsqrCoeff` solves $G_k y_k = f_k$:
`faflsqrCoeff A b x₀ M k = (faflsqrQRG A b x₀ M k)⁻¹.toEuclideanLin (faflsqrQRf A b x₀ M k)`. -/
theorem faflsqrCoeff_eq_qrG_inv_mul_qrF {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    faflsqrCoeff A b x₀ M k =
      (faflsqrQRG A b x₀ M k)⁻¹.toEuclideanLin (faflsqrQRf A b x₀ M k) := by
  let G := faflsqrQRG A b x₀ M k
  let f := faflsqrQRf A b x₀ M k
  let yStar := G⁻¹.toEuclideanLin f
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp (faflsqrQRG_isUnit hnb)
  have hGy : G.toEuclideanLin yStar = f := by
    dsimp [yStar]
    rw [← toEuclideanLin_mul_same_apply, Matrix.mul_nonsing_inv G hdet,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hmin := pow_le_pow_left₀ (norm_nonneg _) (faflsqrCoeff_isLeastSquaresSol A b x₀ M k yStar) 2
  rw [faflsqr_norm_projected_residual_sq_eq, faflsqr_norm_projected_residual_sq_eq, hGy,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hmin
  have hzero : ‖G.toEuclideanLin (faflsqrCoeff A b x₀ M k) - f‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (G.toEuclideanLin (faflsqrCoeff A b x₀ M k) - f)])
      (norm_nonneg _)
  have hGc : G.toEuclideanLin (faflsqrCoeff A b x₀ M k) = f :=
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  calc faflsqrCoeff A b x₀ M k
      = (G⁻¹ * G).toEuclideanLin (faflsqrCoeff A b x₀ M k) := by
          rw [Matrix.nonsing_inv_mul G hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
            LinearMap.id_apply]
    _ = G⁻¹.toEuclideanLin (G.toEuclideanLin (faflsqrCoeff A b x₀ M k)) :=
          toEuclideanLin_mul_same_apply G⁻¹ G _
    _ = yStar := by rw [hGc]

/-- **Residual norm from the trailing Givens entry.** When $\beta_j > 0$ for all $j \le k$,
`‖b - A (faflsqrIterate A b x₀ M k)‖ = |faflsqrQRPhi A b x₀ M k|`. -/
theorem faflsqrIterate_norm_residual_eq_abs_phi {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) :
    ‖b - A.toEuclideanLin (faflsqrIterate A b x₀ M k)‖ = |faflsqrQRPhi A b x₀ M k| := by
  let G := faflsqrQRG A b x₀ M k
  let f := faflsqrQRf A b x₀ M k
  let yStar := G⁻¹.toEuclideanLin f
  have hunit : IsUnit G := faflsqrQRG_isUnit_of_beta A b x₀ M (fun i ↦ hβ ((i : ℕ) + 1) i.isLt)
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hunit
  have hGy : G.toEuclideanLin yStar = f := by
    dsimp [yStar]
    rw [← toEuclideanLin_mul_same_apply, Matrix.mul_nonsing_inv G hdet,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hsq1 :
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin (faflsqrCoeff A b x₀ M k) -
          ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 ≤
        faflsqrQRPhi A b x₀ M k ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (faflsqrCoeff_isLeastSquaresSol A b x₀ M k yStar) 2
    rw [faflsqr_norm_projected_residual_sq_eq, faflsqr_norm_projected_residual_sq_eq, hGy,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hpow
    rw [faflsqr_norm_projected_residual_sq_eq]
    nlinarith [sq_nonneg ‖G.toEuclideanLin (faflsqrCoeff A b x₀ M k) - f‖]
  have hsq2 :
      faflsqrQRPhi A b x₀ M k ^ 2 ≤
        ‖(ffgkNMat A b x₀ M k).toEuclideanLin (faflsqrCoeff A b x₀ M k) -
          ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 := by
    rw [faflsqr_norm_projected_residual_sq_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsq :
      ‖b - A.toEuclideanLin (faflsqrIterate A b x₀ M k)‖ ^ 2 = |faflsqrQRPhi A b x₀ M k| ^ 2 := by
    rw [faflsqrIterate_def, faflsqr_norm_residual_eq hβ, sq_abs]
    exact le_antisymm hsq1 hsq2
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

end GivensQR

end Papers.arxiv_2506_19666
