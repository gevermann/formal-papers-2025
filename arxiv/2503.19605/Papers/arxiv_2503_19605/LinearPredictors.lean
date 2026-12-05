module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19605.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear Predictors with $\ell_2$ and $\ell_1$ Regularization

Formalizes the empirical Rademacher complexity upper bounds for $\ell_2$- and $\ell_1$-regularized
linear predictor classes on finite-dimensional coordinate spaces.

## Main declarations

- `Papers.«arxiv-2503.19605».linear_predictor_l2_bound`: $O(XW / \sqrt{n})$ empirical Rademacher
  complexity bound for $\ell_2$-norm-bounded linear predictors on `EuclideanSpace ℝ (Fin d)` via
  Cauchy--Schwarz and Rademacher sign orthogonality.
- `Papers.«arxiv-2503.19605».L1Ball`: the closed $\ell_1$ ball $\{w \in \mathbb{R}^d :
  \sum_j |w_j| \le W\}$.
- `Papers.«arxiv-2503.19605».LinftyBall`: the closed $\ell_\infty$ ball $\{x \in \mathbb{R}^d :
  \forall j, |x_j| \le X_\infty\}$, together with `linftyBall_eq_closedBall` identifying it with
  `Metric.closedBall (0 : Fin d → ℝ) Xinf` when $0 \le X_\infty$.
- `Papers.«arxiv-2503.19605».linear_predictor_l1_bound`:
  $O((X_\infty W / \sqrt{n})\sqrt{2 \log(2d)})$ empirical Rademacher complexity bound for
  $\ell_1$-bounded weights and $\ell_\infty$-bounded inputs via $\ell_1/\ell_\infty$ duality and
  Massart's finite-class lemma on the $2d$-element signed coordinate projection class.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Section 5, "Linear Predictors with
$\ell_2$ and $\ell_1$ Regularization"):
- `linear_predictor_l2_bound` (Section 5)
- `L1Ball` and `LinftyBall` (Section 5)
- `linear_predictor_l1_bound` (Section 5)
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2503_19605

/-! ### 1. $\ell_2$-Bounded Linear Predictors -/

private theorem sum_signs_inner_eq {n d : ℕ} (σ : Signs n)
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin n, ((σ k : ℤ) : ℝ) * ⟪w, x k⟫_ℝ =
      ⟪w, ∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k⟫_ℝ := by
  simp_rw [← inner_smul_right, ← inner_sum]

private theorem abs_rademacher_inner_le {n d : ℕ} {W : ℝ}
    (w : EuclideanSpace ℝ (Fin d)) (hw_norm : ‖w‖ ≤ W)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : Signs n) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * ⟪w, x k⟫_ℝ| ≤
      (n : ℝ)⁻¹ * W * ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ := by
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [abs_mul, abs_of_nonneg hn_nonneg, sum_signs_inner_eq]
  calc
    (n : ℝ)⁻¹ * |⟪w, ∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k⟫_ℝ|
      ≤ (n : ℝ)⁻¹ * (‖w‖ * ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hn_nonneg
    _ ≤ (n : ℝ)⁻¹ * (W * ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)) hn_nonneg
    _ = (n : ℝ)⁻¹ * W * ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ := by ring

private theorem sum_signs_norm_sq_eq {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ ^ 2 =
      (Fintype.card (Signs n) : ℝ) * ∑ k : Fin n, ‖x k‖ ^ 2 := by
  have h_expand : ∀ σ : Signs n,
      ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ ^ 2 =
        ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          (((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ)) * ⟪x k₁, x k₂⟫_ℝ := by
    intro σ
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  simp_rw [h_expand]
  rw [Finset.sum_comm]
  have h_swap :
      (∑ k₁ : Fin n, ∑ σ : Signs n, ∑ k₂ : Fin n,
        (((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ)) * ⟪x k₁, x k₂⟫_ℝ) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        (∑ σ : Signs n, ((σ k₁ : ℤ) : ℝ) * ((σ k₂ : ℤ) : ℝ)) * ⟪x k₁, x k₂⟫_ℝ := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_eq_single k₁]
  · have hdiag : ∑ _σ : Signs n, ((_σ k₁ : ℤ) : ℝ) * ((_σ k₁ : ℤ) : ℝ) =
        (Fintype.card (Signs n) : ℝ) := by
      have hsq : ∀ σ : Signs n, ((σ k₁ : ℤ) : ℝ) * ((σ k₁ : ℤ) : ℝ) = 1 := fun σ ↦ by
        rw [← sq, sign_val_sq]
      simp_rw [hsq]
      simp
    rw [hdiag, real_inner_self_eq_norm_sq]
  · intro k₂ _ hne
    rw [sum_signs_mul_eq_zero hne.symm, zero_mul]
  · intro hk₁
    exact False.elim (hk₁ (Finset.mem_univ k₁))

private theorem sum_signs_norm_le {n d : ℕ} {X : ℝ} (hx : 0 ≤ X)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx_norm : ∀ k, ‖x k‖ ≤ X) :
    ∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ ≤
      (Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X) := by
  have hcs :
      (∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) ^ 2 ≤
        (Fintype.card (Signs n) : ℝ) *
          ∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Signs n))
      (fun _ : Signs n ↦ (1 : ℝ)) (fun σ : Signs n ↦ ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖)
    simpa using h
  have hsum_x : ∑ k : Fin n, ‖x k‖ ^ 2 ≤ (n : ℝ) * X ^ 2 := by
    calc
      ∑ k : Fin n, ‖x k‖ ^ 2 ≤ ∑ _k : Fin n, X ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_norm k) 2
      _ = (n : ℝ) * X ^ 2 := by simp
  have hsq_bound :
      (∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) ^ 2 ≤
        ((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X)) ^ 2 := by
    calc
      (∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) ^ 2
        ≤ (Fintype.card (Signs n) : ℝ) *
            ((Fintype.card (Signs n) : ℝ) * ∑ k : Fin n, ‖x k‖ ^ 2) := by
            rw [← sum_signs_norm_sq_eq]
            exact hcs
      _ ≤ (Fintype.card (Signs n) : ℝ) * ((Fintype.card (Signs n) : ℝ) * ((n : ℝ) * X ^ 2)) := by
            gcongr
      _ = ((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X)) ^ 2 := by
            have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc
              (Fintype.card (Signs n) : ℝ) * ((Fintype.card (Signs n) : ℝ) * ((n : ℝ) * X ^ 2))
                = (Fintype.card (Signs n) : ℝ) ^ 2 * (Real.sqrt (n : ℝ) ^ 2 * X ^ 2) := by
                    rw [hnsq]; ring
              _ = ((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X)) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ (Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X) := by
    positivity
  calc
    ∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖
      = Real.sqrt ((∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • x k‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt (((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_bound
    _ = (Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X) :=
          Real.sqrt_sq hrhs_nonneg

/-- Empirical Rademacher complexity bound for $\ell_2$-norm-bounded linear predictors on
`EuclideanSpace ℝ (Fin d)`. -/
theorem linear_predictor_l2_bound
    {ι : Type*} [Nonempty ι] {n : ℕ} (d : ℕ) (W X : ℝ) (hx : 0 ≤ X) (hw : 0 ≤ W)
    (Y' : Fin n → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) X)
    (w' : ι → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W) :
    empiricalRademacherComplexity
      n (fun (i : ι) a ↦ ⟪(w' i : EuclideanSpace ℝ (Fin d)), a⟫_ℝ)
      (fun k ↦ (Y' k : EuclideanSpace ℝ (Fin d))) ≤
      X * W / Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalRademacherComplexity_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Signs n) : ℝ) := by
    rw [card_signs]
    positivity
  have hx_norm : ∀ k : Fin n, ‖(Y' k : EuclideanSpace ℝ (Fin d))‖ ≤ X := fun k ↦ by
    have h := (Y' k).2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  have hw_norm : ∀ i : ι, ‖(w' i : EuclideanSpace ℝ (Fin d))‖ ≤ W := fun i ↦ by
    have h := (w' i).2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  rw [empiricalRademacherComplexity_def]
  have hsup : ∀ σ : Signs n,
      (⨆ i : ι, |(n : ℝ)⁻¹ * ∑ k : Fin n,
        ((σ k : ℤ) : ℝ) * ⟪(w' i : EuclideanSpace ℝ (Fin d)),
          (Y' k : EuclideanSpace ℝ (Fin d))⟫_ℝ|) ≤
        (n : ℝ)⁻¹ * W * ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • (Y' k : EuclideanSpace ℝ (Fin d))‖ :=
    fun σ ↦ Real.iSup_le
      (fun i ↦ abs_rademacher_inner_le _ (hw_norm i) _ σ)
      (by positivity)
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i : ι, |(n : ℝ)⁻¹ * ∑ k : Fin n,
          ((σ k : ℤ) : ℝ) * ⟪(w' i : EuclideanSpace ℝ (Fin d)),
            (Y' k : EuclideanSpace ℝ (Fin d))⟫_ℝ|
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n, ((n : ℝ)⁻¹ * W *
            ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • (Y' k : EuclideanSpace ℝ (Fin d))‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup σ)
            (inv_nonneg.mpr hcard_pos.le)
    _ = (Fintype.card (Signs n) : ℝ)⁻¹ * ((n : ℝ)⁻¹ * W) *
          ∑ σ : Signs n, ‖∑ k : Fin n, ((σ k : ℤ) : ℝ) • (Y' k : EuclideanSpace ℝ (Fin d))‖ := by
          rw [← Finset.mul_sum]
          ring
    _ ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ((n : ℝ)⁻¹ * W) *
          ((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X)) :=
          mul_le_mul_of_nonneg_left
            (sum_signs_norm_le hx (fun k ↦ (Y' k : EuclideanSpace ℝ (Fin d))) hx_norm)
            (by positivity)
    _ = X * W / Real.sqrt (n : ℝ) := by
          have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc
            (Fintype.card (Signs n) : ℝ)⁻¹ * ((n : ℝ)⁻¹ * W) *
                ((Fintype.card (Signs n) : ℝ) * (Real.sqrt (n : ℝ) * X))
              = ((Fintype.card (Signs n) : ℝ)⁻¹ * (Fintype.card (Signs n) : ℝ)) *
                  ((n : ℝ)⁻¹ * Real.sqrt (n : ℝ) * (X * W)) := by ring
            _ = 1 * ((Real.sqrt (n : ℝ) ^ 2)⁻¹ * Real.sqrt (n : ℝ) * (X * W)) := by
                  rw [inv_mul_cancel₀ hcard_pos.ne', hnsq]
            _ = X * W / Real.sqrt (n : ℝ) := by
                  field_simp [hsqrt_ne]

/-! ### 2. $\ell_1$ and $\ell_\infty$ Balls and $\ell_1$-Bounded Linear Predictors -/

/-- The closed $\ell_1$ ball of radius `W` in `Fin d → ℝ`. -/
@[expose] def L1Ball (d : ℕ) (W : ℝ) : Set (Fin d → ℝ) :=
  {w : Fin d → ℝ | ∑ j : Fin d, |w j| ≤ W}

/-- Definitional expansion of `L1Ball`. -/
lemma l1Ball_def (d : ℕ) (W : ℝ) :
    L1Ball d W = {w : Fin d → ℝ | ∑ j : Fin d, |w j| ≤ W} := rfl

/-- Membership characterization for `L1Ball`. -/
@[simp] theorem mem_l1Ball_iff {d : ℕ} {W : ℝ} {w : Fin d → ℝ} :
    w ∈ L1Ball d W ↔ ∑ j : Fin d, |w j| ≤ W := Iff.rfl

/-- The closed $\ell_\infty$ ball of radius `Xinf` in `Fin d → ℝ`. -/
@[expose] def LinftyBall (d : ℕ) (Xinf : ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ j : Fin d, |x j| ≤ Xinf}

/-- Definitional expansion of `LinftyBall`. -/
lemma linftyBall_def (d : ℕ) (Xinf : ℝ) :
    LinftyBall d Xinf = {x : Fin d → ℝ | ∀ j : Fin d, |x j| ≤ Xinf} := rfl

/-- Membership characterization for `LinftyBall`. -/
@[simp] theorem mem_linftyBall_iff {d : ℕ} {Xinf : ℝ} {x : Fin d → ℝ} :
    x ∈ LinftyBall d Xinf ↔ ∀ j : Fin d, |x j| ≤ Xinf := Iff.rfl

/-- For `0 ≤ Xinf`, `LinftyBall d Xinf` coincides with `Metric.closedBall (0 : Fin d → ℝ) Xinf`. -/
theorem linftyBall_eq_closedBall {d : ℕ} {Xinf : ℝ} (hX : 0 ≤ Xinf) :
    LinftyBall d Xinf = Metric.closedBall (0 : Fin d → ℝ) Xinf := by
  ext x
  simp only [mem_linftyBall_iff, Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg hX]
  simp [Real.norm_eq_abs]

private def signedCoordSample {n d : ℕ} (x : Fin n → Fin d → ℝ) (p : Fin 2 × Fin d) :
    Fin n → ℝ :=
  fun k ↦ if p.1 = 0 then x k p.2 else -x k p.2

private theorem abs_rademacher_l1_sum_le {n d : ℕ} (d_pos : 0 < d) {W : ℝ}
    (w : Fin d → ℝ) (hw : ∑ j : Fin d, |w j| ≤ W) (x : Fin n → Fin d → ℝ) (σ : Signs n) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * ∑ j : Fin d, w j * x k j| ≤
      (n : ℝ)⁻¹ * W *
        Finset.univ.sup' ⟨⟨0, ⟨0, d_pos⟩⟩, Finset.mem_univ _⟩
          (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k) := by
  let hP : (Finset.univ : Finset (Fin 2 × Fin d)).Nonempty :=
    ⟨⟨0, ⟨0, d_pos⟩⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hP
    (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k)
  have hz_le : ∀ j : Fin d, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j| ≤ M := fun j ↦ by
    have hpos : ∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j ≤ M := by
      have hmem := Finset.le_sup'
        (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k)
        (Finset.mem_univ ((0 : Fin 2), j))
      have heq : ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x ((0 : Fin 2), j) k =
          ∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j := by
        simp [signedCoordSample]
      linarith
    have hneg : -(∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j) ≤ M := by
      have hmem := Finset.le_sup'
        (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k)
        (Finset.mem_univ ((1 : Fin 2), j))
      have heq : ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x ((1 : Fin 2), j) k =
          -(∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j) := by
        simp [signedCoordSample, mul_neg, Finset.sum_neg_distrib]
      linarith
    exact abs_le.mpr ⟨by linarith, hpos⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hz_le ⟨0, d_pos⟩)
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hswap :
      (∑ k : Fin n, ((σ k : ℤ) : ℝ) * ∑ j : Fin d, w j * x k j) =
        ∑ j : Fin d, w j * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [abs_mul, abs_of_nonneg hn_nonneg, hswap]
  calc
    (n : ℝ)⁻¹ * |∑ j : Fin d, w j * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j|
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin d, |w j * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn_nonneg
    _ = (n : ℝ)⁻¹ * ∑ j : Fin d, |w j| * |∑ k : Fin n, ((σ k : ℤ) : ℝ) * x k j| := by
          simp_rw [abs_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin d, |w j| * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hn_nonneg
          exact mul_le_mul_of_nonneg_left (hz_le j) (abs_nonneg _)
    _ = (n : ℝ)⁻¹ * ((∑ j : Fin d, |w j|) * M) := by
          rw [← Finset.sum_mul]
    _ ≤ (n : ℝ)⁻¹ * (W * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hM_nonneg) hn_nonneg
    _ = (n : ℝ)⁻¹ * W * M := by ring

private theorem signedCoordSample_eucl_le {n d : ℕ} {Xinf : ℝ} (hX : 0 ≤ Xinf)
    (x : Fin n → Fin d → ℝ) (hx : ∀ k j, |x k j| ≤ Xinf) (p : Fin 2 × Fin d) :
    Real.sqrt (∑ k : Fin n, (signedCoordSample x p k) ^ 2) ≤ Xinf * Real.sqrt (n : ℝ) := by
  have hsq : ∑ k : Fin n, (signedCoordSample x p k) ^ 2 ≤ (n : ℝ) * Xinf ^ 2 := by
    calc
      ∑ k : Fin n, (signedCoordSample x p k) ^ 2
        ≤ ∑ _k : Fin n, Xinf ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk : (signedCoordSample x p k) ^ 2 = |x k p.2| ^ 2 := by
              by_cases hp : p.1 = 0 <;> simp [signedCoordSample, hp, sq_abs]
            rw [hk]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx k p.2) 2
      _ = (n : ℝ) * Xinf ^ 2 := by simp
  calc
    Real.sqrt (∑ k : Fin n, (signedCoordSample x p k) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * Xinf ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n : ℝ) * Real.sqrt (Xinf ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Xinf * Real.sqrt (n : ℝ) := by rw [Real.sqrt_sq hX, mul_comm]

private theorem expect_sup'_signedCoordSample_le {n d : ℕ} (d_pos : 0 < d)
    {Xinf : ℝ} (hX : 0 ≤ Xinf) (x : Fin n → Fin d → ℝ) (hx : ∀ k j, |x k j| ≤ Xinf) :
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, Finset.univ.sup' ⟨⟨0, ⟨0, d_pos⟩⟩, Finset.mem_univ _⟩
          (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k) ≤
      (Xinf * Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
  classical
  let hP : (Finset.univ : Finset (Fin 2 × Fin d)).Nonempty :=
    ⟨⟨0, ⟨0, d_pos⟩⟩, Finset.mem_univ _⟩
  let A : Finset (Fin n → ℝ) := Finset.univ.image (signedCoordSample x)
  have hA : A.Nonempty := hP.image _
  have hR : 0 ≤ Xinf * Real.sqrt (n : ℝ) := by positivity
  have ha : ∀ a ∈ A, Real.sqrt (∑ k : Fin n, (a k) ^ 2) ≤ Xinf * Real.sqrt (n : ℝ) := by
    intro a ha_mem
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ha_mem
    exact signedCoordSample_eucl_le hX x hx p
  have hmassart := ProbabilityTheory.expect_sup'_sum_rademacher_le hA hR ha
  have hsup_eq : ∀ σ : Signs n,
      Finset.univ.sup' hP
          (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k) =
        A.sup' hA (fun a : Fin n → ℝ ↦
          ∑ k : Fin n, ((signsEquivUnits n σ k : ℤ) : ℝ) * a k) := fun σ ↦ by
    dsimp only [A]
    rw [Finset.sup'_image]
    simp only [Function.comp_apply, signsEquivUnits_apply_coe_real]
  have hexp_eq :
      (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n, Finset.univ.sup' hP
            (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample x p k) =
        𝔼 ε : Fin n → ℤˣ, A.sup' hA (fun a : Fin n → ℝ ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * a k) := by
    simp_rw [hsup_eq]
    have hexp :
        (𝔼 σ : Signs n, A.sup' hA (fun a : Fin n → ℝ ↦
          ∑ k : Fin n, ((signsEquivUnits n σ k : ℤ) : ℝ) * a k)) =
        𝔼 ε : Fin n → ℤˣ, A.sup' hA (fun a : Fin n → ℝ ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * a k) :=
      Fintype.expect_equiv (signsEquivUnits n) _ _ fun _ ↦ rfl
    rw [← hexp, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hcard_le : (A.card : ℝ) ≤ 2 * (d : ℝ) := by
    have hnat : A.card ≤ 2 * d := by
      calc
        A.card ≤ (Finset.univ : Finset (Fin 2 × Fin d)).card := Finset.card_image_le
        _ = 2 * d := by simp [Fintype.card_prod]
    exact_mod_cast hnat
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hlog_le : Real.log (A.card : ℝ) ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_le_log hcard_pos hcard_le
  rw [hexp_eq]
  refine hmassart.trans ?_
  gcongr

/-- Empirical Rademacher complexity bound for $\ell_1$-norm-bounded linear predictors on
$\ell_\infty$-norm-bounded inputs. -/
theorem linear_predictor_l1_bound
    {ι : Type*} {n : ℕ} (d : ℕ) (Xinf W : ℝ)
    (hX : 0 ≤ Xinf) (hW : 0 ≤ W) (d_pos : 0 < d) (n_pos : 0 < n)
    (Y' : Fin n → LinftyBall d Xinf)
    (w' : ι → L1Ball d W) :
    empiricalRademacherComplexity n
      (fun i a ↦ ∑ j : Fin d, (w' i : Fin d → ℝ) j * a j)
      (fun k ↦ (Y' k : Fin d → ℝ)) ≤
      (Xinf * W / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n_pos
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Signs n) : ℝ) := by
    rw [card_signs]
    positivity
  let hP : (Finset.univ : Finset (Fin 2 × Fin d)).Nonempty :=
    ⟨⟨0, ⟨0, d_pos⟩⟩, Finset.mem_univ _⟩
  let M : Signs n → ℝ := fun σ ↦ Finset.univ.sup' hP
    (fun p : Fin 2 × Fin d ↦
      ∑ k : Fin n, ((σ k : ℤ) : ℝ) * signedCoordSample (fun k ↦ (Y' k : Fin d → ℝ)) p k)
  have hM_nonneg : ∀ σ : Signs n, 0 ≤ M σ := fun σ ↦ by
    let j₀ : Fin d := ⟨0, d_pos⟩
    have hmem := Finset.le_sup'
      (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n,
        ((σ k : ℤ) : ℝ) * signedCoordSample (fun k ↦ (Y' k : Fin d → ℝ)) p k)
      (Finset.mem_univ ((0 : Fin 2), j₀))
    have hmem' := Finset.le_sup'
      (fun p : Fin 2 × Fin d ↦ ∑ k : Fin n,
        ((σ k : ℤ) : ℝ) * signedCoordSample (fun k ↦ (Y' k : Fin d → ℝ)) p k)
      (Finset.mem_univ ((1 : Fin 2), j₀))
    have heq : ∑ k : Fin n, ((σ k : ℤ) : ℝ) *
        signedCoordSample (fun k ↦ (Y' k : Fin d → ℝ)) ((0 : Fin 2), j₀) k =
        ∑ k : Fin n, ((σ k : ℤ) : ℝ) * (Y' k : Fin d → ℝ) j₀ := by
      simp [signedCoordSample]
    have heq' : ∑ k : Fin n, ((σ k : ℤ) : ℝ) *
        signedCoordSample (fun k ↦ (Y' k : Fin d → ℝ)) ((1 : Fin 2), j₀) k =
        -(∑ k : Fin n, ((σ k : ℤ) : ℝ) * (Y' k : Fin d → ℝ) j₀) := by
      simp [signedCoordSample, mul_neg, Finset.sum_neg_distrib]
    linarith
  rw [empiricalRademacherComplexity_def]
  have hsup : ∀ σ : Signs n,
      (⨆ i : ι, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) *
        ∑ j : Fin d, (w' i : Fin d → ℝ) j * (Y' k : Fin d → ℝ) j|) ≤
        (n : ℝ)⁻¹ * W * M σ := fun σ ↦
    Real.iSup_le
      (fun i ↦ abs_rademacher_l1_sum_le d_pos (w' i : Fin d → ℝ) (w' i).2
        (fun k ↦ (Y' k : Fin d → ℝ)) σ)
      (mul_nonneg (mul_nonneg hn_nonneg hW) (hM_nonneg σ))
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i : ι, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) *
          ∑ j : Fin d, (w' i : Fin d → ℝ) j * (Y' k : Fin d → ℝ) j|
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ((n : ℝ)⁻¹ * W * M σ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup σ)
            (inv_nonneg.mpr hcard_pos.le)
    _ = ((n : ℝ)⁻¹ * W) * ((Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, M σ) := by
          rw [← Finset.mul_sum]
          ring
    _ ≤ ((n : ℝ)⁻¹ * W) *
          ((Xinf * Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (expect_sup'_signedCoordSample_le d_pos hX
              (fun k ↦ (Y' k : Fin d → ℝ)) (fun k j ↦ (Y' k).2 j))
            (mul_nonneg hn_nonneg hW)
    _ = (Xinf * W / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
          have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc
            ((n : ℝ)⁻¹ * W) *
                ((Xinf * Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ))))
              = ((n : ℝ)⁻¹ * Real.sqrt (n : ℝ)) *
                  (Xinf * W * Real.sqrt (2 * Real.log (2 * (d : ℝ)))) := by ring
            _ = ((Real.sqrt (n : ℝ) ^ 2)⁻¹ * Real.sqrt (n : ℝ)) *
                  (Xinf * W * Real.sqrt (2 * Real.log (2 * (d : ℝ)))) := by rw [hnsq]
            _ = (Xinf * W / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
                  field_simp [hsqrt_ne]

end Papers.arxiv_2503_19605
