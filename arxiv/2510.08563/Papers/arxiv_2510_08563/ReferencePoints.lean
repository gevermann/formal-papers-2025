module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Houcine Bergou, Soumia Boucherouite,
   Aritra Dutta, Xin Li, Anna Ma, "Where Have All the Kaczmarz Iterates Gone?",
   arXiv:2510.08563, https://arxiv.org/abs/2510.08563. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08563.Defs

/-!
# Reference-Point Convergence Bounds for Randomized Kaczmarz on Doubly Noisy Systems

This module formalizes the classical convergence theorems reviewed in Section 1 and the
arbitrary-reference-point convergence theory developed in Section 2 of Bergou, Boucherouite,
Dutta, Li, and Ma, *"Where Have All the Kaczmarz Iterates Gone?"* (`arXiv:2510.08563`).
All declarations reside in `Papers.arxiv_2510_08563` and are proved in Lean with standard Lean
axioms.

## Main declarations

- **Master arbitrary-reference-point contraction**:
  `expected_norm_sq_sub_nullProj_sub_rowProj_le_tight`,
  `expected_norm_sq_sub_nullProj_sub_rowProj_le`.
- **Consistent-pair specialization, unconditional bound, and quantifier counterexample**:
  `expected_norm_sq_sub_leastSquaresSol_unconditional`,
  `expected_norm_sq_sub_leastSquaresSol_of_isConsistent_tight`,
  `expected_norm_sq_sub_leastSquaresSol_of_isConsistent`,
  `exists_counterexample_unguarded_doublyNoisy_x0`,
  `not_forall_expected_norm_sq_sub_leastSquaresSol_le`.
- **Doubly noisy least-squares convergence**:
  `bergou_expected_norm_sq_sub_leastSquaresSol_le`.
- **Right-hand-side noisy convergence (consistent and inconsistent systems)**:
  `leastSquaresSol_toEuclideanLin_leastSquaresSol`,
  `zouzias_freris_expected_norm_sq_le`,
  `zouzias_freris_inconsistent_expected_norm_sq_le`.
- **Full-column-rank consistent convergence (Strohmer–Vershynin)**:
  `existsUnique_toEuclideanLin_eq_of_injective`,
  `strohmer_vershynin_expected_norm_sq_le`,
  `strohmer_vershynin_tendsto_expected_norm_sq`,
  `strohmer_vershynin_tendsto_expected_iterate`.

## Source correspondence

- `\label{thm:DoublyNoisy_x}` and `\label{rate1}` (`Final_SIMAX_Submission_2025.tex`, Section
  `\label{sec:refpoints}`): `expected_norm_sq_sub_nullProj_sub_rowProj_le_tight`,
  `expected_norm_sq_sub_nullProj_sub_rowProj_le`.
- `\label{thm:DoublyNoisy_x0}` and `\label{rate1_x0}` (Section `\label{sec:refpoints}`):
  `expected_norm_sq_sub_leastSquaresSol_of_isConsistent_tight`,
  `expected_norm_sq_sub_leastSquaresSol_of_isConsistent`,
  `expected_norm_sq_sub_leastSquaresSol_unconditional`,
  `exists_counterexample_unguarded_doublyNoisy_x0`,
  `not_forall_expected_norm_sq_sub_leastSquaresSol_le`.
- `\label{thm:bergou}` (Section 1): `bergou_expected_norm_sq_sub_leastSquaresSol_le`.
- `\label{thm:zouzias}` (Section 1): `zouzias_freris_expected_norm_sq_le`,
  `zouzias_freris_inconsistent_expected_norm_sq_le`.
- `\label{thm:SV}` (Section 1): `existsUnique_toEuclideanLin_eq_of_injective`,
  `strohmer_vershynin_expected_norm_sq_le`,
  `strohmer_vershynin_tendsto_expected_norm_sq`,
  `strohmer_vershynin_tendsto_expected_iterate`.

## Formalization Notes

- **Missing consistency hypothesis in `\label{thm:DoublyNoisy_x0}` (`arXiv:2510.08563v1`)**:
  The opening prose of Section 2 (`Final_SIMAX_Submission_2025.tex`) fixes a noisy system
  `\widetilde{A} x \approx \widetilde{b}` and chooses an underlying consistent system `A x = b`
  with `E = \widetilde{A} - A` and `\epsilon = \widetilde{b} - b`. However, the displayed
  statement of `\label{thm:DoublyNoisy_x0}` omits the hypothesis that
  `A x = b` is consistent and quantifies over all `A \in \mathbb{R}^{m \times n}` and all
  `b \in \mathbb{R}^m`. When `A x = b` is inconsistent, `A x_{\mathrm{LS}} \neq b`, so the
  actual residual `\|\widetilde{A} x_{\mathrm{LS}} - \widetilde{b}\|` in `\label{rate1}` differs
  from `\|E x_{\mathrm{LS}} - \epsilon\|` by the nonzero term `A x_{\mathrm{LS}} - b`. The
  explicit `3 \times 2` full-column-rank system constructed in
  `exists_counterexample_unguarded_doublyNoisy_x0` satisfies all non-degeneracy conditions
  (`A \neq 0`, `\widetilde{A} \neq 0`, all rows nonzero, injective linear maps, `E \neq 0`,
  `\epsilon \neq 0`, inconsistent `\widetilde{A} x \approx \widetilde{b}`) with
  `E x_{\mathrm{LS}} - \epsilon = 0` and `x_0 = x_{\mathrm{LS}}`, yielding right-hand side `0`
  while the expected squared error at `k = 1` is strictly positive
  (`not_forall_expected_norm_sq_sub_leastSquaresSol_le`). Adding `IsConsistent A b` restores the
  bound (`expected_norm_sq_sub_leastSquaresSol_of_isConsistent`), and the full unconditional
  bound holds with `A x_{\mathrm{LS}} - b` retained
  (`expected_norm_sq_sub_leastSquaresSol_unconditional`).
-/

public section

namespace Papers.arxiv_2510_08563

open scoped Matrix InnerProductSpace

/-! ### 1. Master arbitrary-reference-point convergence bound -/

section ArbitraryReferencePoint

variable {m n : ℕ}

private lemma one_sub_inv_scaledCondNumber_mul_horizon {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x_star : EuclideanSpace ℝ (Fin n)) :
    (1 - (1 - 1 / scaledCondNumber A_tilde)) *
        (‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2) =
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / frobeniusNorm A_tilde ^ 2 := by
  have hσ_ne : A_tilde.minPosSingularValue ≠ 0 :=
    (Matrix.minPosSingularValue_pos_iff.mpr hA_tilde).ne'
  have hF_ne : frobeniusNorm A_tilde ≠ 0 :=
    (frobeniusNorm_pos_iff.mpr hA_tilde).ne'
  rw [sub_sub_cancel, inv_scaledCondNumber_eq]
  field_simp [hσ_ne, hF_ne]

/-- Tight geometric-sum convergence bound for randomized Kaczmarz iterates relative to the
projection `nullProj A_tilde x₀ + rowProj A_tilde x_star` of any initial point `x₀` and any
reference point `x_star`. -/
theorem expected_norm_sq_sub_nullProj_sub_rowProj_le_tight
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
      (1 - (1 - 1 / scaledCondNumber A_tilde) ^ k) *
        (‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2) := by
  set μ := rkMeasure A_tilde hA_tilde
  set r : ℝ := 1 - 1 / scaledCondNumber A_tilde
  set H : ℝ := ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2
  set c : ℝ := ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / frobeniusNorm A_tilde ^ 2
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖x - nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2
  have hr_nn : 0 ≤ r := one_sub_inv_scaledCondNumber_nonneg hA_tilde
  have hc_eq : (1 - r) * H = c := one_sub_inv_scaledCondNumber_mul_horizon hA_tilde b_tilde x_star
  induction k with
  | zero =>
    have hx₀ : x₀ - nullProj A_tilde x₀ = rowProj A_tilde x₀ :=
      sub_eq_of_eq_add (rowProj_add_nullProj A_tilde x₀).symm
    change ∫ ω, g (rkTrajectory A_tilde b_tilde x₀ 0 ω) ∂μ ≤
      r ^ 0 * ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 + (1 - r ^ 0) * H
    rw [integral_comp_rkTrajectory_zero hA_tilde b_tilde x₀ g]
    simp [g, hx₀]
  | succ k ih =>
    let stepSum : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ∑ i : Fin m, rkRowProb A_tilde i • g (rkStep A_tilde b_tilde i x)
    let rhsFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ r * g x + c
    have hint_step :
        MeasureTheory.Integrable (fun ω ↦ stepSum (rkTrajectory A_tilde b_tilde x₀ k ω)) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k stepSum
    have hint_rhs :
        MeasureTheory.Integrable (fun ω ↦ rhsFun (rkTrajectory A_tilde b_tilde x₀ k ω)) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k rhsFun
    have hint_g :
        MeasureTheory.Integrable (fun ω ↦ g (rkTrajectory A_tilde b_tilde x₀ k ω)) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k g
    have hpt : ∀ ω : ℕ → Fin m,
        stepSum (rkTrajectory A_tilde b_tilde x₀ k ω) ≤
          rhsFun (rkTrajectory A_tilde b_tilde x₀ k ω) := by
      intro ω
      simpa only [stepSum, rhsFun, smul_eq_mul, g, c] using
        sum_rkRowProb_norm_rkStep_error_sq_le hA_tilde b_tilde
          (nullProj_rkTrajectory A_tilde b_tilde x₀ k ω) x_star
    have hstep_int :
        ∫ ω, g (rkTrajectory A_tilde b_tilde x₀ (k + 1) ω) ∂μ ≤
          r * (∫ ω, g (rkTrajectory A_tilde b_tilde x₀ k ω) ∂μ) + c := by
      calc ∫ ω, g (rkTrajectory A_tilde b_tilde x₀ (k + 1) ω) ∂μ
          = ∫ ω, stepSum (rkTrajectory A_tilde b_tilde x₀ k ω) ∂μ :=
            integral_comp_rkTrajectory_succ hA_tilde b_tilde x₀ k g
        _ ≤ ∫ ω, rhsFun (rkTrajectory A_tilde b_tilde x₀ k ω) ∂μ :=
            MeasureTheory.integral_mono hint_step hint_rhs hpt
        _ = (∫ ω, r * g (rkTrajectory A_tilde b_tilde x₀ k ω) ∂μ) + ∫ _ : ℕ → Fin m, c ∂μ :=
            MeasureTheory.integral_add (hint_g.const_mul r) (MeasureTheory.integrable_const c)
        _ = r * (∫ ω, g (rkTrajectory A_tilde b_tilde x₀ k ω) ∂μ) + c := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul]
    calc ∫ ω, g (rkTrajectory A_tilde b_tilde x₀ (k + 1) ω) ∂μ
        ≤ r * (r ^ k * ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 + (1 - r ^ k) * H) +
            (1 - r) * H := by
          rw [hc_eq]
          exact hstep_int.trans (add_le_add (mul_le_mul_of_nonneg_left ih hr_nn) le_rfl)
      _ = r ^ (k + 1) * ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
            (1 - r ^ (k + 1)) * H := by
          ring

/-- Convergence bound for randomized Kaczmarz iterates relative to `nullProj A_tilde x₀ +
rowProj A_tilde x_star` for any initialization `x₀` and any reference point `x_star`. -/
theorem expected_norm_sq_sub_nullProj_sub_rowProj_le
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 := by
  have htight :=
    expected_norm_sq_sub_nullProj_sub_rowProj_le_tight hA_tilde b_tilde x₀ x_star k
  have hcoeff : 1 - (1 - 1 / scaledCondNumber A_tilde) ^ k ≤ 1 := by
    have hpow_nn : 0 ≤ (1 - 1 / scaledCondNumber A_tilde) ^ k :=
      pow_nonneg (one_sub_inv_scaledCondNumber_nonneg hA_tilde) k
    linarith
  have hH_nn :
      0 ≤ ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hhorizon :
      (1 - (1 - 1 / scaledCondNumber A_tilde) ^ k) *
          (‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2) ≤
        ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff hH_nn
  exact htight.trans (add_le_add le_rfl hhorizon)

end ArbitraryReferencePoint

/-! ### 2. Least-squares specialization, unconditional bound, and `3 × 2` counterexample -/

section LeastSquaresReferencePoint

variable {m n : ℕ}

private lemma residual_decomp_eq (A_tilde A : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    A_tilde.toEuclideanLin x - b_tilde =
      ((A_tilde - A).toEuclideanLin x - (b_tilde - b)) + (A.toEuclideanLin x - b) := by
  rw [map_sub]
  simp only [LinearMap.sub_apply]
  abel

/-- Unconditional convergence bound relative to `nullProj A_tilde x₀ +
rowProj A_tilde (leastSquaresSol A b)` for arbitrary `A` and `b`, retaining the residual
`A.toEuclideanLin (leastSquaresSol A b) - b` when `A x = b` is not assumed consistent. -/
theorem expected_norm_sq_sub_leastSquaresSol_unconditional
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℝ) (b_tilde b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀ -
        rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 +
      ‖((A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)) +
          (A.toEuclideanLin (leastSquaresSol A b) - b)‖ ^ 2 /
        A_tilde.minPosSingularValue ^ 2 := by
  rw [← residual_decomp_eq A_tilde A b_tilde b (leastSquaresSol A b)]
  exact expected_norm_sq_sub_nullProj_sub_rowProj_le hA_tilde b_tilde x₀ (leastSquaresSol A b) k

/-- Tight geometric-sum specialization of the reference-point bound when `(A, b)` is consistent
and `x_star = leastSquaresSol A b`. -/
theorem expected_norm_sq_sub_leastSquaresSol_of_isConsistent_tight
    {A_tilde A : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    {b_tilde b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀ -
        rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 +
      (1 - (1 - 1 / scaledCondNumber A_tilde) ^ k) *
        (‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ ^ 2 /
          A_tilde.minPosSingularValue ^ 2) := by
  have hres : A_tilde.toEuclideanLin (leastSquaresSol A b) - b_tilde =
      (A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b) := by
    rw [residual_decomp_eq A_tilde A b_tilde b (leastSquaresSol A b),
      toEuclideanLin_leastSquaresSol_of_isConsistent hcons, sub_self, add_zero]
  rw [← hres]
  exact expected_norm_sq_sub_nullProj_sub_rowProj_le_tight hA_tilde b_tilde x₀
    (leastSquaresSol A b) k

/-- Reference-point convergence bound relative to `nullProj A_tilde x₀ +
rowProj A_tilde (leastSquaresSol A b)` when `(A, b)` is consistent. -/
theorem expected_norm_sq_sub_leastSquaresSol_of_isConsistent
    {A_tilde A : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    {b_tilde b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀ -
        rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 +
      ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ ^ 2 /
        A_tilde.minPosSingularValue ^ 2 := by
  have hres : A.toEuclideanLin (leastSquaresSol A b) - b = 0 :=
    sub_eq_zero.mpr (toEuclideanLin_leastSquaresSol_of_isConsistent hcons)
  simpa only [hres, add_zero] using
    expected_norm_sq_sub_leastSquaresSol_unconditional hA_tilde A b_tilde b x₀ k

private def cexA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1, -1]]

private def cexATilde : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![2, 0], ![0, 1], ![1, -1]]

private def cexB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2, -1, 0]

private def cexBTilde : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![3, -1, 0]

private def cexX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private lemma cexA_ne_zero : cexA ≠ 0 := by
  intro h
  have h00 : cexA 0 0 = 0 := by simp [h]
  simp [cexA] at h00

private lemma cexATilde_ne_zero : cexATilde ≠ 0 := by
  intro h
  have h00 : cexATilde 0 0 = 0 := by simp [h]
  simp [cexATilde] at h00

private lemma cexA_injective : Function.Injective cexA.toEuclideanLin := by
  intro u v huv
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) huv
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) huv
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, cexA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, zero_add] at h0 h1
  ext j
  fin_cases j
  · exact h0
  · exact h1

private lemma cexATilde_injective : Function.Injective cexATilde.toEuclideanLin := by
  intro u v huv
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) huv
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) huv
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, cexATilde, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, zero_add] at h0 h1
  have h0' : u.ofLp 0 = v.ofLp 0 := by linarith
  ext j
  fin_cases j
  · exact h0'
  · exact h1

private lemma cexA_rows_ne_zero (i : Fin 3) : rowVec cexA i ≠ 0 := by
  intro h
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [cexA] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [cexA] at h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [cexA] at h0

private lemma cexATilde_rows_ne_zero (i : Fin 3) : rowVec cexATilde i ≠ 0 := by
  intro h
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [cexATilde] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [cexATilde] at h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [cexATilde] at h0

private lemma cexATilde_sub_cexA_ne_zero : cexATilde - cexA ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
  simp [cexATilde, cexA] at h00
  norm_num at h00

private lemma cexBTilde_sub_cexB_ne_zero : cexBTilde - cexB ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  simp [cexBTilde, cexB] at h0
  norm_num at h0

private lemma not_isConsistent_cexATilde_cexBTilde : ¬ IsConsistent cexATilde cexBTilde := by
  rw [isConsistent_def]
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) hx
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) hx
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) hx
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, cexATilde, cexBTilde, Matrix.of_apply, Fin.isValue] at h0 h1 h2
  norm_num [Fin.isValue] at h0 h1 h2
  linarith

private lemma leastSquaresSol_cexA_cexB : leastSquaresSol cexA cexB = cexX0 := by
  have hnorm : (cexAᴴ * cexA) *ᵥ cexX0.ofLp = cexAᴴ *ᵥ cexB.ofLp := by
    ext i
    fin_cases i <;>
      simp [cexA, cexB, cexX0, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hls : cexA.IsLeastSquaresSol cexB cexX0 :=
    Matrix.isLeastSquaresSol_iff_normal_mulVec.mpr hnorm
  have hker : cexX0 - leastSquaresSol cexA cexB ∈ nullSpace cexA :=
    isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace.mp hls
  have hlin : cexA.toEuclideanLin (leastSquaresSol cexA cexB) = cexA.toEuclideanLin cexX0 := by
    have h0 := (mem_nullSpace_iff cexA _).mp hker
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  exact cexA_injective hlin

private lemma cex_diff_residual_eq_zero :
    (cexATilde - cexA).toEuclideanLin (leastSquaresSol cexA cexB) - (cexBTilde - cexB) = 0 := by
  rw [leastSquaresSol_cexA_cexB]
  ext i
  fin_cases i <;>
    simp [cexATilde, cexA, cexBTilde, cexB, cexX0, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  norm_num

private lemma cex_lhs_pos :
    0 < ∫ ω, ‖rkTrajectory cexATilde cexBTilde cexX0 1 ω - nullProj cexATilde cexX0 -
        rowProj cexATilde (leastSquaresSol cexA cexB)‖ ^ 2
      ∂rkMeasure cexATilde cexATilde_ne_zero := by
  have htop : rowSpace cexATilde = ⊤ := rowSpace_eq_top_of_injective cexATilde_injective
  have hnull0 : nullProj cexATilde cexX0 = 0 :=
    (nullProj_eq_zero_iff cexATilde cexX0).mpr (htop ▸ Submodule.mem_top)
  have hrowLS : rowProj cexATilde (leastSquaresSol cexA cexB) = cexX0 := by
    rw [leastSquaresSol_cexA_cexB,
      (rowProj_eq_self_iff cexATilde cexX0).mpr (htop ▸ Submodule.mem_top)]
  simp_rw [hnull0, hrowLS, sub_zero]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - cexX0‖ ^ 2
  change 0 < ∫ ω, g (rkTrajectory cexATilde cexBTilde cexX0 1 ω)
    ∂rkMeasure cexATilde cexATilde_ne_zero
  rw [integral_comp_rkTrajectory_succ cexATilde_ne_zero cexBTilde cexX0 0 g]
  simp_rw [rkTrajectory_zero, smul_eq_mul]
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hterm_nn : ∀ i : Fin 3,
      0 ≤ rkRowProb cexATilde i * g (rkStep cexATilde cexBTilde i cexX0) := fun i ↦
    mul_nonneg (rkRowProb_nonneg cexATilde i) (sq_nonneg _)
  have hle : rkRowProb cexATilde 1 * g (rkStep cexATilde cexBTilde 1 cexX0) ≤
      ∑ i : Fin 3, rkRowProb cexATilde i * g (rkStep cexATilde cexBTilde i cexX0) :=
    Finset.single_le_sum (f := fun i : Fin 3 ↦
      rkRowProb cexATilde i * g (rkStep cexATilde cexBTilde i cexX0))
      (fun i _ ↦ hterm_nn i) (Finset.mem_univ 1)
  have hrow1_norm : ‖rowVec cexATilde 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [cexATilde]
  have hprob1_pos : 0 < rkRowProb cexATilde 1 := by
    rw [rkRowProb_def, hrow1_norm]
    exact div_pos zero_lt_one (pow_pos (frobeniusNorm_pos_iff.mpr cexATilde_ne_zero) 2)
  have hstep1 : rkStep cexATilde cexBTilde 1 cexX0 - cexX0 = -rowVec cexATilde 1 := by
    have hinner : inner ℝ (rowVec cexATilde 1) cexX0 = 0 := by
      rw [inner_rowVec]
      simp [cexATilde, cexX0, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hb1 : cexBTilde.ofLp 1 = -1 := by simp [cexBTilde]
    rw [rkStep_def, hinner, hb1, hrow1_norm]
    simp only [sub_neg_eq_add, zero_add, div_one, one_smul]
    abel_nf
  have hg1_pos : 0 < g (rkStep cexATilde cexBTilde 1 cexX0) := by
    simp only [g, hstep1, norm_neg, hrow1_norm]
    exact zero_lt_one
  exact (mul_pos hprob1_pos hg1_pos).trans_le hle

/-- Explicit non-degenerate `3 × 2` doubly noisy witness satisfying full column rank, nonzero
rows, nonzero perturbations, and inconsistency of `(A_tilde, b_tilde)`, while violating the
unguarded least-squares reference-point bound at `k = 1` when consistency of `(A, b)` is
omitted. -/
theorem exists_counterexample_unguarded_doublyNoisy_x0 :
    ∃ (A_tilde : Matrix (Fin 3) (Fin 2) ℝ) (b_tilde : EuclideanSpace ℝ (Fin 3))
      (A : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (hA_tilde : A_tilde ≠ 0),
      A ≠ 0 ∧
      Function.Injective A_tilde.toEuclideanLin ∧
      Function.Injective A.toEuclideanLin ∧
      (∀ i, rowVec A_tilde i ≠ 0) ∧
      (∀ i, rowVec A i ≠ 0) ∧
      A_tilde - A ≠ 0 ∧
      b_tilde - b ≠ 0 ∧
      ¬ IsConsistent A_tilde b_tilde ∧
      (1 - 1 / scaledCondNumber A_tilde) ^ 1 *
          ‖rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 +
        ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ ^ 2 /
          A_tilde.minPosSingularValue ^ 2 <
      ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ 1 ω - nullProj A_tilde x₀ -
          rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 ∂rkMeasure A_tilde hA_tilde := by
  refine ⟨cexATilde, cexBTilde, cexA, cexB, cexX0, cexATilde_ne_zero,
    cexA_ne_zero, cexATilde_injective, cexA_injective,
    cexATilde_rows_ne_zero, cexA_rows_ne_zero,
    cexATilde_sub_cexA_ne_zero, cexBTilde_sub_cexB_ne_zero,
    not_isConsistent_cexATilde_cexBTilde, ?_⟩
  have hproj0 : rowProj cexATilde cexX0 - rowProj cexATilde (leastSquaresSol cexA cexB) = 0 := by
    rw [leastSquaresSol_cexA_cexB, sub_self]
  rw [hproj0, cex_diff_residual_eq_zero]
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
  exact cex_lhs_pos

/-- Negation of the unguarded universal quantification over arbitrary `(A, b)` without an
`IsConsistent A b` hypothesis. -/
theorem not_forall_expected_norm_sq_sub_leastSquaresSol_le :
    ¬ ∀ {m n : ℕ} {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
      (A : Matrix (Fin m) (Fin n) ℝ) (b_tilde b : EuclideanSpace ℝ (Fin m))
      (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀ -
          rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 ∂rkMeasure A_tilde hA_tilde ≤
        (1 - 1 / scaledCondNumber A_tilde) ^ k *
          ‖rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b)‖ ^ 2 +
        ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ ^ 2 /
          A_tilde.minPosSingularValue ^ 2 := by
  intro hall
  obtain ⟨A_tilde, b_tilde, A, b, x₀, hA_tilde, -, -, -, -, -, -, -, -, hlt⟩ :=
    exists_counterexample_unguarded_doublyNoisy_x0
  exact (not_le_of_gt hlt) (hall hA_tilde A b_tilde b x₀ 1)

end LeastSquaresReferencePoint

/-! ### 3. Doubly noisy least-squares convergence (Bergou et al.) -/

section DoublyNoisyLeastSquares

variable {m n : ℕ}

/-- Doubly noisy randomized Kaczmarz expected squared-error bound relative to
`leastSquaresSol A b` when `(A, b)` is consistent and `x₀ - leastSquaresSol A b ∈ rowSpace A_tilde`.
-/
theorem bergou_expected_norm_sq_sub_leastSquaresSol_le
    {A_tilde A : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    {b_tilde b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ - leastSquaresSol A b ∈ rowSpace A_tilde) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - leastSquaresSol A b‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde ≤
      (1 - A_tilde.minPosSingularValue ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k *
        ‖x₀ - leastSquaresSol A b‖ ^ 2 +
      ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ ^ 2 /
        A_tilde.minPosSingularValue ^ 2 := by
  have hnull : nullProj A_tilde x₀ = nullProj A_tilde (leastSquaresSol A b) :=
    (sub_mem_rowSpace_iff_nullProj_eq A_tilde x₀ (leastSquaresSol A b)).mp hx₀
  have href : nullProj A_tilde x₀ + rowProj A_tilde (leastSquaresSol A b) =
      leastSquaresSol A b := by
    rw [hnull, nullProj_add_rowProj]
  have hrow_diff :
      rowProj A_tilde x₀ - rowProj A_tilde (leastSquaresSol A b) = x₀ - leastSquaresSol A b := by
    rw [← rowProj_sub]
    exact (rowProj_eq_self_iff A_tilde _).mpr hx₀
  have hbound := expected_norm_sq_sub_leastSquaresSol_of_isConsistent hA_tilde hcons x₀ k
    (b_tilde := b_tilde)
  simp_rw [sub_sub, href] at hbound
  rw [hrow_diff, inv_scaledCondNumber_eq] at hbound
  exact hbound

end DoublyNoisyLeastSquares

/-! ### 4. Right-hand-side noisy convergence (Zouzias–Freris) -/

section ZouziasFreris

variable {m n : ℕ}

/-- Projecting `b_tilde` onto `range A` via `A.toEuclideanLin (leastSquaresSol A b_tilde)`
preserves the minimum-norm least-squares solution. -/
theorem leastSquaresSol_toEuclideanLin_leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) :
    leastSquaresSol A (A.toEuclideanLin (leastSquaresSol A b_tilde)) =
      leastSquaresSol A b_tilde := by
  rw [leastSquaresSol_def, leastSquaresSol_def]
  have hmul : A.pinv.toEuclideanLin (A.toEuclideanLin (A.pinv.toEuclideanLin b_tilde)) =
      (A.pinv * A * A.pinv).toEuclideanLin b_tilde := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul, Matrix.pinv_mul_self_mul_pinv]

/-- Zouzias–Freris expected squared-error bound for randomized Kaczmarz on `A x ≈ b + ε` when
`(A, b)` is consistent and `x₀ ∈ rowSpace A`. -/
theorem zouzias_freris_expected_norm_sq_le
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    (ε : EuclideanSpace ℝ (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ rowSpace A) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A (b + ε) x₀ k ω - leastSquaresSol A b‖ ^ 2 ∂rkMeasure A hA ≤
      (1 - A.minPosSingularValue ^ 2 / frobeniusNorm A ^ 2) ^ k *
        ‖x₀ - leastSquaresSol A b‖ ^ 2 +
      ‖ε‖ ^ 2 / A.minPosSingularValue ^ 2 := by
  have hx₀_diff : x₀ - leastSquaresSol A b ∈ rowSpace A :=
    (rowSpace A).sub_mem hx₀ (leastSquaresSol_mem_rowSpace A b)
  have hbound := bergou_expected_norm_sq_sub_leastSquaresSol_le hA hcons hx₀_diff k
    (b_tilde := b + ε)
  simpa only [sub_self, map_zero, LinearMap.zero_apply, add_sub_cancel_left, zero_sub,
    norm_neg] using hbound

/-- Zouzias–Freris expected squared-error bound for an arbitrary (possibly inconsistent) system
`A x ≈ b_tilde` when `x₀ ∈ rowSpace A`. -/
theorem zouzias_freris_inconsistent_expected_norm_sq_le
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ rowSpace A) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A b_tilde x₀ k ω - leastSquaresSol A b_tilde‖ ^ 2 ∂rkMeasure A hA ≤
      (1 - A.minPosSingularValue ^ 2 / frobeniusNorm A ^ 2) ^ k *
        ‖x₀ - leastSquaresSol A b_tilde‖ ^ 2 +
      ‖b_tilde - A.toEuclideanLin (leastSquaresSol A b_tilde)‖ ^ 2 /
        A.minPosSingularValue ^ 2 := by
  let b : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin (leastSquaresSol A b_tilde)
  let ε : EuclideanSpace ℝ (Fin m) := b_tilde - b
  have hcons : IsConsistent A b := (isConsistent_def A b).mpr ⟨leastSquaresSol A b_tilde, rfl⟩
  have hbe : b + ε = b_tilde := add_sub_cancel b b_tilde
  have hls : leastSquaresSol A b = leastSquaresSol A b_tilde :=
    leastSquaresSol_toEuclideanLin_leastSquaresSol A b_tilde
  simpa only [hbe, hls] using zouzias_freris_expected_norm_sq_le hA hcons ε hx₀ k

end ZouziasFreris

/-! ### 5. Full-column-rank consistent convergence (Strohmer–Vershynin) -/

section StrohmerVershynin

variable {m n : ℕ}

/-- When `A` has full column rank (`Function.Injective A.toEuclideanLin`) and `(A, b)` is
consistent, `A.toEuclideanLin x = b` admits a unique solution. -/
theorem existsUnique_toEuclideanLin_eq_of_injective
    {A : Matrix (Fin m) (Fin n) ℝ} (hinj : Function.Injective A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b) :
    ∃! x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x = b := by
  obtain ⟨x, hx⟩ := (isConsistent_def A b).mp hcons
  exact ⟨x, hx, fun y hy ↦ hinj (hy.trans hx.symm)⟩

/-- Strohmer–Vershynin exponential contraction in expected squared error for randomized Kaczmarz
on a consistent full-column-rank system `A x = b`. -/
theorem strohmer_vershynin_expected_norm_sq_le
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂rkMeasure A hA ≤
      (1 - A.minSingularValue ^ 2 / frobeniusNorm A ^ 2) ^ k * ‖x₀ - x‖ ^ 2 := by
  have hcons : IsConsistent A b := (isConsistent_def A b).mpr ⟨x, hx⟩
  have hx₀ : x₀ ∈ rowSpace A := by
    rw [rowSpace_eq_top_of_injective hinj]
    exact Submodule.mem_top
  have hbound := zouzias_freris_expected_norm_sq_le hA hcons 0 hx₀ k
  rw [add_zero, leastSquaresSol_eq_of_injective hinj hx,
    Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj] at hbound
  simpa only [norm_zero, zero_pow two_ne_zero, zero_div, add_zero] using hbound

/-- For a consistent full-column-rank system `A x = b`, the expected squared error of randomized
Kaczmarz iterates converges to `0`. -/
theorem strohmer_vershynin_tendsto_expected_norm_sq
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun k ↦ ∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂rkMeasure A hA)
      Filter.atTop (nhds 0) := by
  let r : ℝ := 1 - A.minSingularValue ^ 2 / frobeniusNorm A ^ 2
  have hr_eq : r = 1 - 1 / scaledCondNumber A := by
    dsimp only [r]
    rw [inv_scaledCondNumber_eq, Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj]
  have hr_nn : 0 ≤ r := hr_eq ▸ one_sub_inv_scaledCondNumber_nonneg hA
  have hr_lt : r < 1 := hr_eq ▸ one_sub_inv_scaledCondNumber_lt_one hA
  have hr_tendsto : Filter.Tendsto (fun k ↦ r ^ k * ‖x₀ - x‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const (‖x₀ - x‖ ^ 2)
  exact squeeze_zero
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ strohmer_vershynin_expected_norm_sq_le hA hinj hx x₀ k)
    hr_tendsto

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hf2 : MeasureTheory.Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, f ω ∂μ
  have h1 : MeasureTheory.Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ :=
    hf2.sub (hf.const_mul (2 * c))
  have h2 : MeasureTheory.Integrable (fun _ : α ↦ c ^ 2) μ := MeasureTheory.integrable_const _
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (f ω - c) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) - c ^ 2 := by
    calc ∫ ω, (f ω - c) ^ 2 ∂μ
        = ∫ ω, ((f ω ^ 2 - 2 * c * f ω) + c ^ 2) ∂μ := by
          refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun ω ↦ ?_)
          ring
      _ = (∫ ω, (f ω ^ 2 - 2 * c * f ω) ∂μ) + ∫ _ : α, c ^ 2 ∂μ :=
          MeasureTheory.integral_add h1 h2
      _ = ((∫ ω, f ω ^ 2 ∂μ) - 2 * c * (∫ ω, f ω ∂μ)) + c ^ 2 := by
          rw [MeasureTheory.integral_sub hf2 (hf.const_mul (2 * c)),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
            MeasureTheory.probReal_univ, one_smul]
      _ = (∫ ω, f ω ^ 2 ∂μ) - c ^ 2 := by
          dsimp only [c]
          ring
  linarith

/-- For a consistent full-column-rank system `A x = b`, the expected randomized Kaczmarz iterate
converges to the unique solution `x`. -/
theorem strohmer_vershynin_tendsto_expected_iterate
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun k ↦ ∫ ω, rkTrajectory A b x₀ k ω ∂rkMeasure A hA)
      Filter.atTop (nhds x) := by
  set μ := rkMeasure A hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ k : ℕ,
      ‖(∫ ω, rkTrajectory A b x₀ k ω ∂μ) - x‖ ≤
        Real.sqrt (∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂μ) := by
    intro k
    have hint_traj : MeasureTheory.Integrable (fun ω ↦ rkTrajectory A b x₀ k ω) μ :=
      integrable_comp_rkTrajectory hA b x₀ k id
    have hint_x : MeasureTheory.Integrable (fun _ : ℕ → Fin m ↦ x) μ :=
      MeasureTheory.integrable_const x
    have hint_norm : MeasureTheory.Integrable (fun ω ↦ ‖rkTrajectory A b x₀ k ω - x‖) μ :=
      integrable_comp_rkTrajectory hA b x₀ k (fun y ↦ ‖y - x‖)
    have hint_norm_sq :
        MeasureTheory.Integrable (fun ω ↦ ‖rkTrajectory A b x₀ k ω - x‖ ^ 2) μ :=
      integrable_comp_rkTrajectory hA b x₀ k (fun y ↦ ‖y - x‖ ^ 2)
    have hdiff : (∫ ω, rkTrajectory A b x₀ k ω ∂μ) - x =
        ∫ ω, (rkTrajectory A b x₀ k ω - x) ∂μ := by
      rw [MeasureTheory.integral_sub hint_traj hint_x, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul]
    have hnorm_le : ‖(∫ ω, rkTrajectory A b x₀ k ω ∂μ) - x‖ ≤
        ∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ∂μ := by
      rw [hdiff]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hsq_le : ‖(∫ ω, rkTrajectory A b x₀ k ω ∂μ) - x‖ ^ 2 ≤
        ∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂μ :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (sq_integral_le_integral_sq hint_norm hint_norm_sq)
    exact Real.le_sqrt_of_sq_le hsq_le
  have hsqrt_tendsto : Filter.Tendsto
      (fun k ↦ Real.sqrt (∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂μ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun k ↦ ∫ ω, ‖rkTrajectory A b x₀ k ω - x‖ ^ 2 ∂μ) Filter.atTop (nhds 0) :=
      strohmer_vershynin_tendsto_expected_norm_sq hA hinj hx x₀
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
  exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hsqrt_tendsto

end StrohmerVershynin

end Papers.arxiv_2510_08563
