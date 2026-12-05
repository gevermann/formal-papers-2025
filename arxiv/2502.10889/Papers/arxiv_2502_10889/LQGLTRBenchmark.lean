module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10889.FeedbackLinearizationControl
public import Papers.arxiv_2502_10889.LQGLTRControl
public import Papers.arxiv_2502_10889.LQGLTRFilterAsymptotics
public import Papers.arxiv_2502_10889.SMIBLinearization

import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section VI Benchmark Stability, LQG/LTR Closed-Loop Certificates, and Filter Asymptotics

Formalization of open-loop and closed-loop Hurwitz stability for the linearized SMIB benchmark
matrices at Operating Points I and II, instantiation of the `10 × 10` LQG separation and
trajectory convergence theorems for the Section VI gain `benchmarkLQG_K` and benchmark filter
CARE gains (`q ∈ {0, 9.0005, 100, 5.25}`), and instantiation of the asymptotic LTR Kalman filter
recovery theorem `smib_ltrFilterCARE_tendsto` at both operating points.

## Main declarations

- **Open-loop & LQR closed-loop Hurwitz stability**: `smibLinearA_opPoint1_isHurwitzStable`,
  `smibLinearA_opPoint2_isHurwitzStable`, `smibLinearA_opPointIExact_isHurwitzStable`,
  `smibLinearA_opPointIIExact_isHurwitzStable`,
  `smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable`,
  `smib_opPoint2_benchmark_feedbackClosedLoop_isHurwitzStable`.
- **Coupled `10 × 10` LQG/LTR closed-loop stability & convergence**:
  `smib_opPoint1_benchmark_lqgClosedLoop_of_posDef`,
  `smib_opPoint2_benchmark_lqgClosedLoop_of_posDef`, `smib_opPoint1_benchmark_lqgClosedLoop`,
  `smib_opPoint2_benchmark_lqgClosedLoop`, `smib_opPoint1_q100_coupled_lqg_isHurwitzStable`.
- **Benchmark asymptotic LTR filter CARE instantiation**:
  `smib_opPoint1_benchmark_ltrFilterCARE_tendsto`,
  `smib_opPoint2_benchmark_ltrFilterCARE_tendsto`, `smib_benchmark_ltrFilterCARE_cdm_hf`.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`: Section V, Steps 2–4
  (`\eqref{LTR4}`–`\eqref{LTR7}`, Table 1) and Section VI (`tab2`, Cases 1, 4, 5).

## Frequency-domain vs. coupled MIMO stability at OP I (`q = 100`)

- Section V, Step 4 (`fig4`) infers closed-loop instability at `q = 100` from the scalar Nyquist
  encirclements of the diagonal loop-transfer entries $H_{11}(s)$ and $H_{22}(s)$.
  `smib_opPoint1_q100_coupled_lqg_isHurwitzStable` establishes that for the coupled $2 \times 2$
  MIMO LQG/LTR system `\eqref{LTR7}`, both $A - B K$ and $A - H(100) C$, and hence the full
  $10 \times 10$ closed-loop matrix `smibLQGClosedLoopMatrix`, remain strictly Hurwitz stable
  with uniform exponential state-and-observer convergence to equilibrium.
-/

public section

namespace Papers.arxiv_2502_10889

open Filter Matrix Topology

/-! ### 1. Trigonometric Bounds and Rational Lyapunov Perturbation Helpers -/

private lemma sqrt_two_bounds : (1.4142135 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142136 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma trig_approx_of_pi_div_four_add {θ : ℝ} (y₀ y₁ sf cf e : ℝ)
    (hy0 : y₀ ≤ θ - Real.pi / 4) (hy1 : θ - Real.pi / 4 ≤ y₁) (h0 : 0 ≤ y₀) (h1 : y₁ ≤ 1)
    (hpos1 : 0 ≤ (y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100) + (1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96)))
    (hpos2 : 0 ≤ (1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96)) - (y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100))
    (hs_lo : sf - e ≤ (1.4142135 / 2) *
      ((y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100) + (1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96))))
    (hs_hi : (1.4142136 / 2) *
      ((y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100) + (1 - y₀ ^ 2 / 2 + y₁ ^ 4 * (5 / 96))) ≤ sf + e)
    (hc_lo : cf - e ≤ (1.4142135 / 2) *
      ((1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96)) - (y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100)))
    (hc_hi : (1.4142136 / 2) *
      ((1 - y₀ ^ 2 / 2 + y₁ ^ 4 * (5 / 96)) - (y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100)) ≤ cf + e) :
    |Real.sin θ - sf| ≤ e ∧ |Real.cos θ - cf| ≤ e := by
  set y : ℝ := θ - Real.pi / 4
  have hy_nn : 0 ≤ y := h0.trans hy0
  have hy_le1 : y ≤ 1 := hy1.trans h1
  have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy_le1⟩
  have hy2_lo : y₀ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h0 hy0 2
  have hy2_hi : y ^ 2 ≤ y₁ ^ 2 := pow_le_pow_left₀ hy_nn hy1 2
  have hy3_lo : y₀ ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ h0 hy0 3
  have hy3_hi : y ^ 3 ≤ y₁ ^ 3 := pow_le_pow_left₀ hy_nn hy1 3
  have hy4_hi : |y| ^ 4 ≤ y₁ ^ 4 := by
    rw [abs_of_nonneg hy_nn]; exact pow_le_pow_left₀ hy_nn hy1 4
  have hy5_hi : |y| ^ 5 ≤ y₁ ^ 5 := by
    rw [abs_of_nonneg hy_nn]; exact pow_le_pow_left₀ hy_nn hy1 5
  have hsb := abs_le.mp (Real.sin_bound hy_abs)
  have hcb := abs_le.mp (Real.cos_bound hy_abs)
  have hsin_lo : y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100 ≤ Real.sin y := by linarith
  have hsin_hi : Real.sin y ≤ y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100 := by linarith
  have hcos_lo : 1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96) ≤ Real.cos y := by linarith
  have hcos_hi : Real.cos y ≤ 1 - y₀ ^ 2 / 2 + y₁ ^ 4 * (5 / 96) := by linarith
  obtain ⟨hr2_lo, hr2_hi⟩ := sqrt_two_bounds
  have hr_lo : (1.4142135 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by linarith
  have hr_hi : Real.sqrt 2 / 2 ≤ (1.4142136 / 2 : ℝ) := by linarith
  have hr_nn : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hθ_eq : θ = Real.pi / 4 + y := by dsimp only [y]; ring
  have hsin_θ : Real.sin θ = (Real.sqrt 2 / 2) * (Real.sin y + Real.cos y) := by
    rw [hθ_eq, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hcos_θ : Real.cos θ = (Real.sqrt 2 / 2) * (Real.cos y - Real.sin y) := by
    rw [hθ_eq, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  constructor
  · rw [abs_le, hsin_θ]
    have h1 : (1.4142135 / 2 : ℝ) *
        ((y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100) + (1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96))) ≤
        (Real.sqrt 2 / 2) * (Real.sin y + Real.cos y) :=
      mul_le_mul hr_lo (add_le_add hsin_lo hcos_lo) hpos1 hr_nn
    have h2 : (Real.sqrt 2 / 2) * (Real.sin y + Real.cos y) ≤ (1.4142136 / 2 : ℝ) *
        ((y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100) + (1 - y₀ ^ 2 / 2 + y₁ ^ 4 * (5 / 96))) :=
      mul_le_mul hr_hi (add_le_add hsin_hi hcos_hi) (by linarith) (by norm_num)
    constructor <;> linarith
  · rw [abs_le, hcos_θ]
    have h1 : (1.4142135 / 2 : ℝ) *
        ((1 - y₁ ^ 2 / 2 - y₁ ^ 4 * (5 / 96)) - (y₁ - y₀ ^ 3 / 6 + y₁ ^ 5 / 100)) ≤
        (Real.sqrt 2 / 2) * (Real.cos y - Real.sin y) :=
      mul_le_mul hr_lo (sub_le_sub hcos_lo hsin_hi) hpos2 hr_nn
    have h2 : (Real.sqrt 2 / 2) * (Real.cos y - Real.sin y) ≤ (1.4142136 / 2 : ℝ) *
        ((1 - y₀ ^ 2 / 2 + y₁ ^ 4 * (5 / 96)) - (y₀ - y₁ ^ 3 / 6 - y₁ ^ 5 / 100)) :=
      mul_le_mul hr_hi (sub_le_sub hcos_hi hsin_lo) (by linarith) (by norm_num)
    constructor <;> linarith

private lemma abs_sq_sub_sq_le {a b e : ℝ} (h : |a - b| ≤ e) :
    |a ^ 2 - b ^ 2| ≤ e * (2 * |b| + e) := by
  have heq : a ^ 2 - b ^ 2 = (a - b) * (2 * b + (a - b)) := by ring
  rw [heq, abs_mul]
  have h2 : |2 * b + (a - b)| ≤ 2 * |b| + e :=
    (abs_add_le (2 * b) (a - b)).trans (by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      exact add_le_add le_rfl h)
  exact mul_le_mul h h2 (abs_nonneg _) ((abs_nonneg _).trans h)

private lemma abs_mul_sub_mul_le {a b c d e : ℝ} (hab : |a - b| ≤ e) (hcd : |c - d| ≤ e) :
    |a * c - b * d| ≤ e * (|d| + e + |b|) := by
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  have hc : |c| ≤ |d| + e := by
    have := abs_add_le d (c - d)
    rw [add_sub_cancel] at this
    linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hab
  calc |a * c - b * d| = |(a - b) * c + b * (c - d)| := by rw [heq]
    _ ≤ |(a - b) * c| + |b * (c - d)| := abs_add_le _ _
    _ = |a - b| * |c| + |b| * |c - d| := by simp only [abs_mul]
    _ ≤ e * (|d| + e) + |b| * e :=
        add_le_add (mul_le_mul hab hc (abs_nonneg _) he)
          (mul_le_mul_of_nonneg_left hcd (abs_nonneg _))
    _ = e * (|d| + e + |b|) := by ring

private lemma sq_sum_abs_le_five_mul_dot (x : Fin 5 → ℝ) :
    (∑ i : Fin 5, |x i|) ^ 2 ≤ 5 * (x ⬝ᵥ x) := by
  simp only [Fin.sum_univ_five, dotProduct]
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|),
    sq_nonneg (|x 0| - |x 3|), sq_nonneg (|x 0| - |x 4|),
    sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|),
    sq_nonneg (|x 1| - |x 4|), sq_nonneg (|x 2| - |x 3|),
    sq_nonneg (|x 2| - |x 4|), sq_nonneg (|x 3| - |x 4|),
    abs_mul_abs_self (x 0), abs_mul_abs_self (x 1), abs_mul_abs_self (x 2),
    abs_mul_abs_self (x 3), abs_mul_abs_self (x 4)]

private lemma abs_dotProduct_mulVec_le (M : Matrix (Fin 5) (Fin 5) ℝ) {c : ℝ}
    (hM : ∀ i j : Fin 5, |M i j| ≤ c) (x : Fin 5 → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ 5 * c * (x ⬝ᵥ x) := by
  have h1 : |x ⬝ᵥ (M *ᵥ x)| ≤ ∑ i : Fin 5, ∑ j : Fin 5, c * (|x i| * |x j|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |x i| |M i j|, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : (∑ i : Fin 5, ∑ j : Fin 5, c * (|x i| * |x j|)) = c * (∑ i : Fin 5, |x i|) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hc : 0 ≤ c := (abs_nonneg (M 0 0)).trans (hM 0 0)
  calc |x ⬝ᵥ (M *ᵥ x)|
      ≤ c * (∑ i : Fin 5, |x i|) ^ 2 := h1.trans_eq h2
    _ ≤ c * (5 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (sq_sum_abs_le_five_mul_dot x) hc
    _ = 5 * c * (x ⬝ᵥ x) := by ring

private lemma isHurwitzStable_of_rat_cert
    (A : Matrix (Fin 5) (Fin 5) ℝ)
    (Aq CP CW Pq : Matrix (Fin 5) (Fin 5) ℚ)
    {δP δW p_bd r_bd e_max : ℚ}
    (hδP : 0 < δP)
    (hPq : CPᵀ * CP + δP • (1 : Matrix (Fin 5) (Fin 5) ℚ) = Pq)
    (hp_bd : ∀ i j : Fin 5, |Pq i j| ≤ p_bd)
    (hr_bd : ∀ i j : Fin 5,
      |(-(Aqᵀ * Pq + Pq * Aq) - (CWᵀ * CW + δW • (1 : Matrix (Fin 5) (Fin 5) ℚ))) i j| ≤ r_bd)
    (herr : ∀ i j : Fin 5, |A i j - (Aq i j : ℝ)| ≤ (e_max : ℝ))
    (hgap : 5 * (10 * e_max * p_bd + r_bd) < δW) :
    A.IsHurwitzStable := by
  let Remq : Matrix (Fin 5) (Fin 5) ℚ := -(Aqᵀ * Pq + Pq * Aq) - (CWᵀ * CW + δW • 1)
  let CP_R : Matrix (Fin 5) (Fin 5) ℝ := CP.map (↑)
  let CW_R : Matrix (Fin 5) (Fin 5) ℝ := CW.map (↑)
  let Aq_R : Matrix (Fin 5) (Fin 5) ℝ := Aq.map (↑)
  let P : Matrix (Fin 5) (Fin 5) ℝ := CP_Rᵀ * CP_R + (δP : ℝ) • 1
  let Rem : Matrix (Fin 5) (Fin 5) ℝ := Remq.map (↑)
  have hP_entry : ∀ i j : Fin 5, P i j = (Pq i j : ℝ) := fun i j ↦ by
    rw [← hPq]
    simp only [P, CP_R, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
    push_cast; split_ifs <;> simp
  have hP_pos : P.PosDef := by
    have h1 : ((δP : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (Rat.cast_pos.mpr hδP)
    have h2 : (CP_Rᵀ * CP_R).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self CP_R
    rw [show P = (δP : ℝ) • 1 + CP_Rᵀ * CP_R from add_comm _ _]
    exact h1.add_posSemidef h2
  have hP_symm : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_pos.isHermitian.eq
  let W : Matrix (Fin 5) (Fin 5) ℝ := -(Aᵀ * P + P * A)
  have hW_herm : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [W, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP_symm]
    abel
  let E : Matrix (Fin 5) (Fin 5) ℝ := A - Aq_R
  let D : Matrix (Fin 5) (Fin 5) ℝ := Rem - (Eᵀ * P + P * E)
  have hW_split : W = CW_Rᵀ * CW_R + (δW : ℝ) • 1 + D := by
    have hRem_eq : -(Aq_Rᵀ * P + P * Aq_R) - (CW_Rᵀ * CW_R + (δW : ℝ) • 1) = Rem := by
      ext i j
      simp only [Rem, Remq, Aq_R, CW_R, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, hP_entry, smul_eq_mul]
      push_cast; split_ifs <;> simp
    have hA_eq : A = Aq_R + E := by simp [E]
    calc W = -(Aq_Rᵀ * P + P * Aq_R) - (Eᵀ * P + P * E) := by
          dsimp only [W]; rw [hA_eq, Matrix.transpose_add]
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
      _ = (CW_Rᵀ * CW_R + (δW : ℝ) • 1 + Rem) - (Eᵀ * P + P * E) := by
          rw [← hRem_eq]; abel
      _ = CW_Rᵀ * CW_R + (δW : ℝ) • 1 + D := by dsimp only [D]; abel
  have he_nn : 0 ≤ (e_max : ℝ) := (abs_nonneg _).trans (herr 0 0)
  have hp_nn : 0 ≤ (p_bd : ℝ) := by exact_mod_cast (abs_nonneg (Pq 0 0)).trans (hp_bd 0 0)
  have hP_bd : ∀ i j : Fin 5, |P i j| ≤ (p_bd : ℝ) := fun i j ↦ by
    rw [hP_entry i j, ← Rat.cast_abs]
    exact Rat.cast_le.mpr (hp_bd i j)
  have hE_bd : ∀ i j : Fin 5, |E i j| ≤ (e_max : ℝ) := fun i j ↦ by
    simpa only [E, Aq_R, Matrix.sub_apply, Matrix.map_apply] using herr i j
  have hRem_bd : ∀ i j : Fin 5, |Rem i j| ≤ (r_bd : ℝ) := fun i j ↦ by
    simp only [Rem, Matrix.map_apply, ← Rat.cast_abs]
    exact Rat.cast_le.mpr (hr_bd i j)
  have hEP_bd : ∀ i j : Fin 5, |(Eᵀ * P) i j| ≤ 5 * (e_max : ℝ) * (p_bd : ℝ) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ k : Fin 5, E k i * P k j|
        ≤ ∑ k : Fin 5, |E k i * P k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 5, |E k i| * |P k j| := by simp only [abs_mul]
      _ ≤ ∑ _k : Fin 5, (e_max : ℝ) * (p_bd : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hE_bd k i) (hP_bd k j) (abs_nonneg _) he_nn
      _ = 5 * (e_max : ℝ) * (p_bd : ℝ) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hPE_bd : ∀ i j : Fin 5, |(P * E) i j| ≤ 5 * (e_max : ℝ) * (p_bd : ℝ) := fun i j ↦ by
    simp only [Matrix.mul_apply]
    calc |∑ k : Fin 5, P i k * E k j|
        ≤ ∑ k : Fin 5, |P i k * E k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 5, |P i k| * |E k j| := by simp only [abs_mul]
      _ ≤ ∑ _k : Fin 5, (p_bd : ℝ) * (e_max : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hP_bd i k) (hE_bd k j) (abs_nonneg _) hp_nn
      _ = 5 * (e_max : ℝ) * (p_bd : ℝ) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hD_bd : ∀ i j : Fin 5, |D i j| ≤ ((10 * e_max * p_bd + r_bd : ℚ) : ℝ) := fun i j ↦ by
    have hD_eq : D i j = Rem i j + -((Eᵀ * P) i j + (P * E) i j) := by
      dsimp only [D]; rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg]
    rw [hD_eq]
    have h1 : |Rem i j + -((Eᵀ * P) i j + (P * E) i j)| ≤
        |Rem i j| + (|(Eᵀ * P) i j| + |(P * E) i j|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add le_rfl (abs_add_le _ _)
    push_cast
    linarith [hRem_bd i j, hEP_bd i j, hPE_bd i j]
  have hW_pos : W.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hW_herm, fun x hx ↦ ?_⟩
    have hCW : 0 ≤ x ⬝ᵥ ((CW_Rᵀ * CW_R) *ᵥ x) := by
      have hps : (CW_Rᵀ * CW_R).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self CW_R
      simpa only [star_trivial] using hps.dotProduct_mulVec_nonneg x
    have hxx : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        Matrix.PosDef.one.dotProduct_mulVec_pos hx
    have hD := abs_dotProduct_mulVec_le D hD_bd x
    have hgap_R : 5 * ((10 * e_max * p_bd + r_bd : ℚ) : ℝ) < (δW : ℝ) := by exact_mod_cast hgap
    have hW_eq : star x ⬝ᵥ (W *ᵥ x) =
        x ⬝ᵥ ((CW_Rᵀ * CW_R) *ᵥ x) + (δW : ℝ) * (x ⬝ᵥ x) + x ⬝ᵥ (D *ᵥ x) := by
      rw [star_trivial, hW_split, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
        dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hW_eq]
    nlinarith [(abs_le.mp hD).1]
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hP_pos hW_pos

/-! ### 2. Operating Point I & II Trigonometric Approximations and Lyapunov Certificates -/

private lemma op1_trig_approx :
    |Real.sin (opPoint1State 2 - benchmarkCDMParams.alpha) - 8063 / 10000| ≤ 4 / 100000 ∧
    |Real.cos (opPoint1State 2 - benchmarkCDMParams.alpha) - 59151 / 100000| ≤ 4 / 100000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ : opPoint1State 2 - benchmarkCDMParams.alpha = 1 - 3.5598 * Real.pi / 180 := by
    rw [opPoint1State_def, benchmarkCDMParams_def]; norm_num
  rw [hθ]
  exact trig_approx_of_pi_div_four_add (1524715 / 10 ^ 7) (1524718 / 10 ^ 7)
    (8063 / 10000) (59151 / 100000) (4 / 100000)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma op2_trig_approx :
    |Real.sin (opPoint2State 2 - benchmarkCDMParams.alpha) - 7343 / 10000| ≤ 4 / 1000000 ∧
    |Real.cos (opPoint2State 2 - benchmarkCDMParams.alpha) - 67883 / 100000| ≤ 4 / 1000000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ : opPoint2State 2 - benchmarkCDMParams.alpha = 0.88676 - 3.5598 * Real.pi / 180 := by
    rw [opPoint2State_def, benchmarkCDMParams_def]; rfl
  rw [hθ]
  exact trig_approx_of_pi_div_four_add (392315 / 10 ^ 7) (392318 / 10 ^ 7)
    (7343 / 10000) (67883 / 100000) (4 / 1000000)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def op1OpenAq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![-(5517/10000), 0, -(305979/1000000), 0, 0],
      ![-(277553/1000000), 0, -(76363/250000), 211/1000, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, -2, 2],
      ![0, -(1/4), 0, 0, -5]]

private def op1OpenCP : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![396/125, -(5223/1000), 301/250, -(593/1000), -(121/500)],
      ![0, 2233/500, 257/200, 9/25, 123/1000],
      ![0, 0, 99/40, -(12/125), -(51/1000)],
      ![0, 0, 0, 637/1000, 23/100],
      ![0, 0, 0, 0, 163/500]]

private def op1OpenCW : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![1, 1/1000, -(1/1000), 1/250, 1/250],
      ![0, 1003/1000, 1/1000, -(1/500), 0],
      ![0, 0, 999/1000, 0, 0],
      ![0, 0, 0, 1, -(1/1000)],
      ![0, 0, 0, 0, 999/1000]]

private def op1OpenPq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![316757/31250, -(517077/31250), 59598/15625, -(58707/31250), -(11979/15625)],
      ![-(517077/31250), 9464977/200000, -(274841/500000), 4704999/1000000, 453321/250000],
      ![59598/15625, -(274841/500000), 4663233/500000, -(122243/250000), -(129769/500000)],
      ![-(58707/31250), 4704999/1000000, -(122243/250000), 498117/500000, 42399/125000],
      ![-(11979/15625), 453321/250000, -(129769/500000), 42399/125000, 33547/100000]]

private def op2OpenAq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![-(5517/10000), 0, -(139069/500000), 0, 0],
      ![-(16307/62500), 0, -(192711/500000), 211/1000, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, -2, 2],
      ![0, -(1/4), 0, 0, -5]]

private def op2OpenCP : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![2633/1000, -(524/125), 847/500, -(1/2), -(207/1000)],
      ![0, 2413/500, 671/500, 193/500, 131/1000],
      ![0, 0, 2803/1000, -(113/1000), -(3/50)],
      ![0, 0, 0, 637/1000, 23/100],
      ![0, 0, 0, 0, 163/500]]

private def op2OpenCW : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![1, 1/500, 0, 3/1000, -(1/1000)],
      ![0, 1, 1/200, -(3/1000), 3/500],
      ![0, 0, 1, 0, 3/1000],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 999/1000]]

private def op2OpenPq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![7032689/1000000, -(344923/31250), 2230151/500000, -(2633/2000), -(545031/1000000)],
      ![-(344923/31250), 2048157/50000, -(156189/250000), 989709/250000, 29999/20000],
      ![2230151/500000, -(156189/250000), 12627409/1000000, -(645727/1000000),
        -(85759/250000)],
      ![-(2633/2000), 989709/250000, -(645727/1000000), 458767/500000, 76839/250000],
      ![-(545031/1000000), 29999/20000, -(85759/250000), 76839/250000, 161393/500000]]

private def op1CLAq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![-(15365051/1000000), 293937/8000, 4999361/500000,
        2277283/1000000, 419/40000],
      ![-(277553/1000000), 0, -(76363/250000), 211/1000, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, -2, 2],
      ![4561/500, -(19623/40), -(177303/2000), -(421399/2000),
        -(868027/2000)]]

private def op1CLCP : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![3639/10000, -(4917/10000), -(491/10000), -(83/2500), 1/10000],
      ![0, 6529/1250, 11399/10000, 1663/5000, 3/5000],
      ![0, 0, 3127/1000, -(299/5000), -(1/5000)],
      ![0, 0, 0, 114/125, 21/10000],
      ![0, 0, 0, 0, 601/10000]]

private def op1CLCW : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![707/500, -(3/1000), -(1/1000), -(1/1000), -(1/500)],
      ![0, 149/100, 6/125, 33/1000, 13/200],
      ![0, 0, 71/50, 3/200, 3/100],
      ![0, 0, 0, 707/500, 0],
      ![0, 0, 0, 0, 353/250]]

private def op1CLPq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![13342321/100000000, -(17892963/100000000), -(1786749/100000000),
        -(302037/25000000), 3639/100000000],
      ![-(17892963/100000000), 2752458713/100000000, 119561363/20000000,
        43839019/25000000, 12339/4000000],
      ![-(1786749/100000000), 119561363/20000000, 554045591/50000000,
        9688313/50000000, 5363/100000000],
      ![-(302037/25000000), 43839019/25000000, 9688313/50000000,
        11850563/12500000, 10617/5000000],
      ![3639/100000000, 12339/4000000, 5363/100000000,
        10617/5000000, 461683/100000000]]

private def op2CLAq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![-(15365051/1000000), 293937/8000, 2506641/250000,
        2277283/1000000, 419/40000],
      ![-(16307/62500), 0, -(192711/500000), 211/1000, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, -2, 2],
      ![4561/500, -(19623/40), -(177303/2000), -(421399/2000),
        -(868027/2000)]]

private def op2CLCP : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![3631/10000, -(4353/10000), 3/5000, -(299/10000), 1/10000],
      ![0, 13193/2500, 2007/2000, 3369/10000, 3/5000],
      ![0, 0, 33809/10000, -(673/10000), -(3/10000)],
      ![0, 0, 0, 114/125, 21/10000],
      ![0, 0, 0, 0, 601/10000]]

private def op2CLCW : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![707/500, -(3/1000), -(1/1000), -(1/500), -(3/1000)],
      ![0, 289/200, 7/500, 13/1000, 27/1000],
      ![0, 0, 177/125, 3/1000, 7/1000],
      ![0, 0, 0, 707/500, -(1/1000)],
      ![0, 0, 0, 0, 707/500]]

private def op2CLPq : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of
    ![![13284161/100000000, -(15805743/100000000), 10893/50000000,
        -(1085669/100000000), 3631/100000000],
      ![-(15805743/100000000), 2803932593/100000000, 264770451/50000000,
        35818083/20000000, 312279/100000000],
      ![10893/50000000, 264770451/50000000, 621924871/50000000,
        1381583/12500000, -(41211/100000000)],
      ![-(1085669/100000000), 35818083/20000000, 1381583/12500000,
        95166891/100000000, 106727/50000000],
      ![3631/100000000, 312279/100000000, -(41211/100000000),
        106727/50000000, 57711/12500000]]

private lemma b_f11 : benchmarkCDMParams.f11 = -0.5517 := by rw [benchmarkCDMParams_def]
private lemma b_f12 : benchmarkCDMParams.f12 = 0.3822 := by rw [benchmarkCDMParams_def]
private lemma b_f13 : benchmarkCDMParams.f13 = 0.0037 := by rw [benchmarkCDMParams_def]
private lemma b_g11 : benchmarkCDMParams.g11 = 0.1695 := by rw [benchmarkCDMParams_def]
private lemma b_f21 : benchmarkCDMParams.f21 = -0.0101 := by rw [benchmarkCDMParams_def]
private lemma b_f22 : benchmarkCDMParams.f22 = 0.0171 := by rw [benchmarkCDMParams_def]
private lemma b_f23 : benchmarkCDMParams.f23 = -0.3269 := by rw [benchmarkCDMParams_def]
private lemma b_Vd1 : benchmarkCDMParams.Vd1 = -0.0249 := by rw [benchmarkCDMParams_def]
private lemma b_Vd2 : benchmarkCDMParams.Vd2 = 0.0249 := by rw [benchmarkCDMParams_def]
private lemma b_Vd3 : benchmarkCDMParams.Vd3 = -0.8037 := by rw [benchmarkCDMParams_def]
private lemma b_Vq1 : benchmarkCDMParams.Vq1 = -0.3797 := by rw [benchmarkCDMParams_def]
private lemma b_Vq2 : benchmarkCDMParams.Vq2 = 0.3797 := by rw [benchmarkCDMParams_def]
private lemma b_Vq3 : benchmarkCDMParams.Vq3 = 0.0037 := by rw [benchmarkCDMParams_def]

private lemma op1_trig_bounds :
    (8063 / 10000 - 4 / 100000 : ℝ) ≤ Real.sin (opPoint1State 2 - benchmarkCDMParams.alpha) ∧
    Real.sin (opPoint1State 2 - benchmarkCDMParams.alpha) ≤ 8063 / 10000 + 4 / 100000 ∧
    (59151 / 100000 - 4 / 100000 : ℝ) ≤ Real.cos (opPoint1State 2 - benchmarkCDMParams.alpha) ∧
    Real.cos (opPoint1State 2 - benchmarkCDMParams.alpha) ≤ 59151 / 100000 + 4 / 100000 := by
  obtain ⟨hs, hc⟩ := op1_trig_approx
  exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2],
    by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩

private lemma op2_trig_bounds :
    (7343 / 10000 - 4 / 1000000 : ℝ) ≤ Real.sin (opPoint2State 2 - benchmarkCDMParams.alpha) ∧
    Real.sin (opPoint2State 2 - benchmarkCDMParams.alpha) ≤ 7343 / 10000 + 4 / 1000000 ∧
    (67883 / 100000 - 4 / 1000000 : ℝ) ≤ Real.cos (opPoint2State 2 - benchmarkCDMParams.alpha) ∧
    Real.cos (opPoint2State 2 - benchmarkCDMParams.alpha) ≤ 67883 / 100000 + 4 / 1000000 := by
  obtain ⟨hs, hc⟩ := op2_trig_approx
  exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2],
    by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩

private lemma smibLinearBK_row1 (j : Fin 5) :
    (smibLinearB benchmarkCDMParams * benchmarkLQG_K) 1 j = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, smibLinearB_apply, cdmInput_def,
    Matrix.of_apply]
  norm_num

private lemma smibDf1Dx3_op1_err :
    |smibDf1Dx3 benchmarkCDMParams opPoint1State - (op1OpenAq 0 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := op1_trig_bounds
  rw [smibDf1Dx3_apply, b_f12, b_f13, op1OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two]
  rw [abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith

private lemma smibDf2Dx1_op1_err :
    |smibDf2Dx1 benchmarkCDMParams opPoint1State - (op1OpenAq 1 0 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := op1_trig_bounds
  rw [smibDf2Dx1_apply, b_f21, b_f22, b_f23, op1OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx0 : opPoint1State 0 = 1.1925 := by rw [opPoint1State_def]; rfl
  rw [hx0, abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith

private lemma smibDf2Dx3_op1_err :
    |smibDf2Dx3 benchmarkCDMParams opPoint1State - (op1OpenAq 1 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs, hc⟩ := op1_trig_approx
  set s := Real.sin (opPoint1State 2 - benchmarkCDMParams.alpha)
  set c := Real.cos (opPoint1State 2 - benchmarkCDMParams.alpha)
  have hc2 := abs_sq_sub_sq_le hc
  have hs2 := abs_sq_sub_sq_le hs
  have hsc := abs_mul_sub_mul_le hs hc
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp hc
  have h3 := abs_le.mp hc2
  have h4 := abs_le.mp hs2
  have h5 := abs_le.mp hsc
  rw [smibDf2Dx3_apply, benchmarkCDMParams_def, op1OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two]
  have hx0 : opPoint1State 0 = 1.1925 := by rw [opPoint1State_def]; rfl
  change |-0.0171 * opPoint1State 0 * s + -0.3269 * opPoint1State 0 * c +
      0.2235 * (c ^ 2 - s ^ 2) + 2 * (0.0022 - -0.0069) * s * c - (-(76363 / 250000) : ℚ)| ≤ _
  rw [hx0, abs_le]; norm_num at h3 h4 h5 ⊢; constructor <;> linarith

private lemma smibDf1Dx3_op2_err :
    |smibDf1Dx3 benchmarkCDMParams opPoint2State - (op2OpenAq 0 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := op2_trig_bounds
  rw [smibDf1Dx3_apply, b_f12, b_f13, op2OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two]
  rw [abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith

private lemma smibDf2Dx1_op2_err :
    |smibDf2Dx1 benchmarkCDMParams opPoint2State - (op2OpenAq 1 0 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := op2_trig_bounds
  rw [smibDf2Dx1_apply, b_f21, b_f22, b_f23, op2OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx0 : opPoint2State 0 = 1.6078 := by rw [opPoint2State_def]; rfl
  rw [hx0, abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith

private lemma smibDf2Dx3_op2_err :
    |smibDf2Dx3 benchmarkCDMParams opPoint2State - (op2OpenAq 1 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
  obtain ⟨hs, hc⟩ := op2_trig_approx
  set s := Real.sin (opPoint2State 2 - benchmarkCDMParams.alpha)
  set c := Real.cos (opPoint2State 2 - benchmarkCDMParams.alpha)
  have hc2 := abs_sq_sub_sq_le hc
  have hs2 := abs_sq_sub_sq_le hs
  have hsc := abs_mul_sub_mul_le hs hc
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp hc
  have h3 := abs_le.mp hc2
  have h4 := abs_le.mp hs2
  have h5 := abs_le.mp hsc
  rw [smibDf2Dx3_apply, benchmarkCDMParams_def, op2OpenAq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two]
  have hx0 : opPoint2State 0 = 1.6078 := by rw [opPoint2State_def]; rfl
  change |-0.0171 * opPoint2State 0 * s + -0.3269 * opPoint2State 0 * c +
      0.2235 * (c ^ 2 - s ^ 2) + 2 * (0.0022 - -0.0069) * s * c - (-(192711 / 500000) : ℚ)| ≤ _
  rw [hx0, abs_le]; norm_num at h3 h4 h5 ⊢; constructor <;> linarith

private lemma smibLinearA_0_2 (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearA c x0 0 2 = smibDf1Dx3 c x0 := by
  rw [smibLinearA_apply]; rfl

private lemma smibLinearA_1_0 (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearA c x0 1 0 = smibDf2Dx1 c x0 := by
  rw [smibLinearA_apply]; rfl

private lemma smibLinearA_1_2 (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearA c x0 1 2 = smibDf2Dx3 c x0 := by
  rw [smibLinearA_apply]; rfl

private lemma op1_open_entry_err (i j : Fin 5) :
    |smibLinearA benchmarkCDMParams opPoint1State i j - (op1OpenAq i j : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
  have h02 : |smibLinearA benchmarkCDMParams opPoint1State 0 2 - (op1OpenAq 0 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_0_2]; exact smibDf1Dx3_op1_err
  have h10 : |smibLinearA benchmarkCDMParams opPoint1State 1 0 - (op1OpenAq 1 0 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_1_0]; exact smibDf2Dx1_op1_err
  have h12 : |smibLinearA benchmarkCDMParams opPoint1State 1 2 - (op1OpenAq 1 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_1_2]; exact smibDf2Dx3_op1_err
  fin_cases i <;> fin_cases j <;>
    first
    | exact h02
    | exact h10
    | exact h12
    | (simp only [smibLinearA_apply, benchmarkCDMParams_def, op1OpenAq, Matrix.of_apply]; norm_num)

private lemma op2_open_entry_err (i j : Fin 5) :
    |smibLinearA benchmarkCDMParams opPoint2State i j - (op2OpenAq i j : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
  have h02 : |smibLinearA benchmarkCDMParams opPoint2State 0 2 - (op2OpenAq 0 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_0_2]; exact smibDf1Dx3_op2_err
  have h10 : |smibLinearA benchmarkCDMParams opPoint2State 1 0 - (op2OpenAq 1 0 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_1_0]; exact smibDf2Dx1_op2_err
  have h12 : |smibLinearA benchmarkCDMParams opPoint2State 1 2 - (op2OpenAq 1 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    rw [smibLinearA_1_2]; exact smibDf2Dx3_op2_err
  fin_cases i <;> fin_cases j <;>
    first
    | exact h02
    | exact h10
    | exact h12
    | (simp only [smibLinearA_apply, benchmarkCDMParams_def, op2OpenAq, Matrix.of_apply]; norm_num)

private lemma op1_cl_entry_err (i j : Fin 5) :
    |(smibLinearA benchmarkCDMParams opPoint1State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) i j - (op1CLAq i j : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
  have h02 : |(smibLinearA benchmarkCDMParams opPoint1State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 0 2 - (op1CLAq 0 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    obtain ⟨hs1, hs2, hc1, hc2⟩ := op1_trig_bounds
    simp only [Matrix.sub_apply, smibLinearA_apply, smibDf1Dx3_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smibLinearB_apply, cdmInput_def, benchmarkLQG_K_apply,
      b_f12, b_f13, b_g11, op1CLAq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    rw [abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith
  have h10 : |(smibLinearA benchmarkCDMParams opPoint1State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 1 0 - (op1CLAq 1 0 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    have hq10 : op1CLAq 1 0 = op1OpenAq 1 0 := by norm_num [op1CLAq, op1OpenAq]
    rw [Matrix.sub_apply, smibLinearA_1_0, smibLinearBK_row1 0, sub_zero, hq10]
    exact smibDf2Dx1_op1_err
  have h12 : |(smibLinearA benchmarkCDMParams opPoint1State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 1 2 - (op1CLAq 1 2 : ℝ)| ≤
      ((6 / 100000 : ℚ) : ℝ) := by
    have hq12 : op1CLAq 1 2 = op1OpenAq 1 2 := by norm_num [op1CLAq, op1OpenAq]
    rw [Matrix.sub_apply, smibLinearA_1_2, smibLinearBK_row1 2, sub_zero, hq12]
    exact smibDf2Dx3_op1_err
  fin_cases i <;> fin_cases j <;>
    first
    | exact h02
    | exact h10
    | exact h12
    | (simp only [Matrix.sub_apply, smibLinearA_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smibLinearB_apply, cdmInput_def, benchmarkLQG_K_apply, benchmarkCDMParams_def, op1CLAq,
        Matrix.of_apply]; norm_num)

private lemma op2_cl_entry_err (i j : Fin 5) :
    |(smibLinearA benchmarkCDMParams opPoint2State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) i j - (op2CLAq i j : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
  have h02 : |(smibLinearA benchmarkCDMParams opPoint2State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 0 2 - (op2CLAq 0 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    obtain ⟨hs1, hs2, hc1, hc2⟩ := op2_trig_bounds
    simp only [Matrix.sub_apply, smibLinearA_apply, smibDf1Dx3_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smibLinearB_apply, cdmInput_def, benchmarkLQG_K_apply,
      b_f12, b_f13, b_g11, op2CLAq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    rw [abs_le]; norm_num at hs1 hs2 hc1 hc2 ⊢; constructor <;> linarith
  have h10 : |(smibLinearA benchmarkCDMParams opPoint2State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 1 0 - (op2CLAq 1 0 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    have hq10 : op2CLAq 1 0 = op2OpenAq 1 0 := by norm_num [op2CLAq, op2OpenAq]
    rw [Matrix.sub_apply, smibLinearA_1_0, smibLinearBK_row1 0, sub_zero, hq10]
    exact smibDf2Dx1_op2_err
  have h12 : |(smibLinearA benchmarkCDMParams opPoint2State -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) 1 2 - (op2CLAq 1 2 : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    have hq12 : op2CLAq 1 2 = op2OpenAq 1 2 := by norm_num [op2CLAq, op2OpenAq]
    rw [Matrix.sub_apply, smibLinearA_1_2, smibLinearBK_row1 2, sub_zero, hq12]
    exact smibDf2Dx3_op2_err
  fin_cases i <;> fin_cases j <;>
    first
    | exact h02
    | exact h10
    | exact h12
    | (simp only [Matrix.sub_apply, smibLinearA_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smibLinearB_apply, cdmInput_def, benchmarkLQG_K_apply, benchmarkCDMParams_def, op2CLAq,
        Matrix.of_apply]; norm_num)

/-! ### 3. Open-Loop and State-Feedback Benchmark Hurwitz Stability Theorems -/

/-- Open-loop Hurwitz stability of the linearized SMIB matrix $A$ at Operating Point I. -/
theorem smibLinearA_opPoint1_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPoint1State).IsHurwitzStable := by
  have hPq : op1OpenCPᵀ * op1OpenCP + (1/10 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) = op1OpenPq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1OpenCP, op1OpenPq, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five,
        smul_eq_mul]; norm_num)
  refine isHurwitzStable_of_rat_cert (smibLinearA benchmarkCDMParams opPoint1State)
    op1OpenAq op1OpenCP op1OpenCW op1OpenPq (δP := 1/10) (δW := 1) (p_bd := 49) (r_bd := 1/500)
    (e_max := 6/100000) (by norm_num) hPq ?_ ?_ op1_open_entry_err (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1OpenPq, Matrix.of_apply]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1OpenAq, op1OpenPq, op1OpenCW, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five, smul_eq_mul]; norm_num)

/-- Open-loop Hurwitz stability of the linearized SMIB matrix $A$ at Operating Point II. -/
theorem smibLinearA_opPoint2_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPoint2State).IsHurwitzStable := by
  have hPq : op2OpenCPᵀ * op2OpenCP + (1/10 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) = op2OpenPq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2OpenCP, op2OpenPq, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five,
        smul_eq_mul]; norm_num)
  refine isHurwitzStable_of_rat_cert (smibLinearA benchmarkCDMParams opPoint2State)
    op2OpenAq op2OpenCP op2OpenCW op2OpenPq (δP := 1/10) (δW := 1) (p_bd := 42) (r_bd := 1/500)
    (e_max := 1/100000) (by norm_num) hPq ?_ ?_ op2_open_entry_err (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2OpenPq, Matrix.of_apply]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2OpenAq, op2OpenPq, op2OpenCW, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five, smul_eq_mul]; norm_num)

private lemma smibLinearA_eq_of_coord0_coord2 {c : CDMParams} {x y : Fin 5 → ℝ}
    (h0 : x 0 = y 0) (h2 : x 2 = y 2) : smibLinearA c x = smibLinearA c y := by
  ext i j
  simp only [smibLinearA_apply, smibDf1Dx3_apply, smibDf2Dx1_apply, smibDf2Dx3_apply, h0, h2]

/-- Open-loop Hurwitz stability of $A$ at the exact Operating Point I equilibrium. -/
theorem smibLinearA_opPointIExact_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPointIExactState).IsHurwitzStable := by
  have heq : smibLinearA benchmarkCDMParams opPointIExactState =
      smibLinearA benchmarkCDMParams opPoint1State :=
    smibLinearA_eq_of_coord0_coord2
      (by simp [opPointIExactState_def, cdmExactEqState_def, benchmarkOpPointI_def,
        opPoint1State_def])
      (by simp [opPointIExactState_def, cdmExactEqState_def, benchmarkOpPointI_def,
        opPoint1State_def]; norm_num)
  rw [heq]; exact smibLinearA_opPoint1_isHurwitzStable

/-- Open-loop Hurwitz stability of $A$ at the exact Operating Point II equilibrium. -/
theorem smibLinearA_opPointIIExact_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPointIIExactState).IsHurwitzStable := by
  have heq : smibLinearA benchmarkCDMParams opPointIIExactState =
      smibLinearA benchmarkCDMParams opPoint2State :=
    smibLinearA_eq_of_coord0_coord2
      (by simp [opPointIIExactState_def, cdmExactEqState_def, benchmarkOpPointII_def,
        opPoint2State_def])
      (by simp [opPointIIExactState_def, cdmExactEqState_def, benchmarkOpPointII_def,
        opPoint2State_def])
  rw [heq]; exact smibLinearA_opPoint2_isHurwitzStable

/-- Hurwitz stability of $A - B K$ for `benchmarkLQG_K` at Operating Point I. -/
theorem smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPoint1State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K).IsHurwitzStable := by
  have hPq : op1CLCPᵀ * op1CLCP + (1/1000 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) = op1CLPq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1CLCP, op1CLPq, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five,
        smul_eq_mul]; norm_num)
  refine isHurwitzStable_of_rat_cert
    (smibLinearA benchmarkCDMParams opPoint1State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K)
    op1CLAq op1CLCP op1CLCW op1CLPq (δP := 1/1000) (δW := 2) (p_bd := 29) (r_bd := 3/1000)
    (e_max := 6/100000) (by norm_num) hPq ?_ ?_ op1_cl_entry_err (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1CLPq, Matrix.of_apply]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op1CLAq, op1CLPq, op1CLCW, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five, smul_eq_mul]; norm_num)

/-- Hurwitz stability of $A - B K$ for `benchmarkLQG_K` at Operating Point II. -/
theorem smib_opPoint2_benchmark_feedbackClosedLoop_isHurwitzStable :
    (smibLinearA benchmarkCDMParams opPoint2State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K).IsHurwitzStable := by
  have hPq : op2CLCPᵀ * op2CLCP + (1/1000 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) = op2CLPq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2CLCP, op2CLPq, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five,
        smul_eq_mul]; norm_num)
  refine isHurwitzStable_of_rat_cert
    (smibLinearA benchmarkCDMParams opPoint2State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K)
    op2CLAq op2CLCP op2CLCW op2CLPq (δP := 1/1000) (δW := 2) (p_bd := 30) (r_bd := 3/1000)
    (e_max := 1/100000) (by norm_num) hPq ?_ ?_ op2_cl_entry_err (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2CLPq, Matrix.of_apply]; norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [op2CLAq, op2CLPq, op2CLCW, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_five, smul_eq_mul]; norm_num)

/-! ### 4. Coupled `10 × 10` LQG/LTR Closed-Loop Stability and Recovery Instantiations -/

private lemma benchmark_lqgClosedLoop_of_obs (x0 : Fin 5 → ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ)
    (hK : (smibLinearA benchmarkCDMParams x0 -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K).IsHurwitzStable)
    (hobs : (smibLinearA benchmarkCDMParams x0 -
      H * smibLinearC benchmarkCDMParams x0).IsHurwitzStable) :
    (smibLQGClosedLoopMatrix benchmarkCDMParams x0 benchmarkLQG_K H).IsHurwitzStable ∧
    (∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ (x xHat : ℝ → Fin 5 → ℝ),
      (∀ s, HasDerivAt x (smibLinearA benchmarkCDMParams x0 *ᵥ x s -
        (smibLinearB benchmarkCDMParams * benchmarkLQG_K) *ᵥ xHat s) s) →
      (∀ s, HasDerivAt xHat ((smibLinearA benchmarkCDMParams x0 -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) *ᵥ xHat s +
        (H * smibLinearC benchmarkCDMParams x0) *ᵥ (x s - xHat s)) s) →
      ‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖) ∧
    (∀ {x xHat : ℝ → Fin 5 → ℝ},
      (∀ s, HasDerivAt x (smibLinearA benchmarkCDMParams x0 *ᵥ x s -
        (smibLinearB benchmarkCDMParams * benchmarkLQG_K) *ᵥ xHat s) s) →
      (∀ s, HasDerivAt xHat ((smibLinearA benchmarkCDMParams x0 -
        smibLinearB benchmarkCDMParams * benchmarkLQG_K) *ᵥ xHat s +
        (H * smibLinearC benchmarkCDMParams x0) *ᵥ (x s - xHat s)) s) →
      Tendsto (fun t ↦ Sum.elim (x t) (xHat t)) atTop (𝓝 0)) :=
  ⟨(isHurwitzStable_smibLQGClosedLoopMatrix_iff _ _ _ _).mpr ⟨hK, hobs⟩,
    exists_exp_decay_smibLQGClosedLoop benchmarkCDMParams x0 hK hobs,
    fun hx hxHat ↦ tendsto_zero_smibLQGClosedLoop benchmarkCDMParams x0 hK hobs hx hxHat⟩

/-- Full `10 × 10` coupled LQG closed-loop Hurwitz stability, uniform exponential decay, and
asymptotic convergence for `benchmarkLQG_K` with the unique filter CARE observer gain at OP I. -/
theorem smib_opPoint1_benchmark_lqgClosedLoop_of_posDef
    {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef) (q : ℝ) :
    let A := smibLinearA benchmarkCDMParams opPoint1State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint1State
    (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
    ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
      let H := smibFilterGain C V2 Ψ
      (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint1State benchmarkLQG_K H).IsHurwitzStable ∧
      (∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ (x xHat : ℝ → Fin 5 → ℝ),
        (∀ s, HasDerivAt x (A *ᵥ x s - (B * benchmarkLQG_K) *ᵥ xHat s) s) →
        (∀ s, HasDerivAt xHat ((A - B * benchmarkLQG_K) *ᵥ xHat s +
          (H * C) *ᵥ (x s - xHat s)) s) →
        ‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖) ∧
      (∀ {x xHat : ℝ → Fin 5 → ℝ},
        (∀ s, HasDerivAt x (A *ᵥ x s - (B * benchmarkLQG_K) *ᵥ xHat s) s) →
        (∀ s, HasDerivAt xHat ((A - B * benchmarkLQG_K) *ᵥ xHat s +
          (H * C) *ᵥ (x s - xHat s)) s) →
        Tendsto (fun t ↦ Sum.elim (x t) (xHat t)) atTop (𝓝 0)) := by
  have hcare := smib_opPoint1_filterCARE_of_posDef hV2 q
  exact ⟨hcare.1, fun Ψ h1 h2 ↦ benchmark_lqgClosedLoop_of_obs opPoint1State _
    smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable (hcare.2 Ψ h1 h2)⟩

/-- Full `10 × 10` coupled LQG closed-loop Hurwitz stability, uniform exponential decay, and
asymptotic convergence for `benchmarkLQG_K` with the unique filter CARE observer gain at OP II. -/
theorem smib_opPoint2_benchmark_lqgClosedLoop_of_posDef
    {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef) (q : ℝ) :
    let A := smibLinearA benchmarkCDMParams opPoint2State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint2State
    (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
    ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
      let H := smibFilterGain C V2 Ψ
      (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint2State benchmarkLQG_K H).IsHurwitzStable ∧
      (∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ (x xHat : ℝ → Fin 5 → ℝ),
        (∀ s, HasDerivAt x (A *ᵥ x s - (B * benchmarkLQG_K) *ᵥ xHat s) s) →
        (∀ s, HasDerivAt xHat ((A - B * benchmarkLQG_K) *ᵥ xHat s +
          (H * C) *ᵥ (x s - xHat s)) s) →
        ‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖) ∧
      (∀ {x xHat : ℝ → Fin 5 → ℝ},
        (∀ s, HasDerivAt x (A *ᵥ x s - (B * benchmarkLQG_K) *ᵥ xHat s) s) →
        (∀ s, HasDerivAt xHat ((A - B * benchmarkLQG_K) *ᵥ xHat s +
          (H * C) *ᵥ (x s - xHat s)) s) →
        Tendsto (fun t ↦ Sum.elim (x t) (xHat t)) atTop (𝓝 0)) := by
  have hcare := smib_opPoint2_filterCARE_of_posDef hV2 q
  exact ⟨hcare.1, fun Ψ h1 h2 ↦ benchmark_lqgClosedLoop_of_obs opPoint2State _
    smib_opPoint2_benchmark_feedbackClosedLoop_isHurwitzStable (hcare.2 Ψ h1 h2)⟩

/-- Coupled `10 × 10` LQG/LTR closed-loop Hurwitz stability at Operating Point I across all four
Section V/VI benchmark configurations `(V2, q) ∈ {(I₂, 0), (I₂, 9.0005), (I₂, 100),
(0.65 I₂, 5.25)}`. -/
theorem smib_opPoint1_benchmark_lqgClosedLoop :
    let ok (V2 : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Prop :=
      ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef →
        smibLinearA benchmarkCDMParams opPoint1State * Ψ +
          Ψ * (smibLinearA benchmarkCDMParams opPoint1State)ᵀ +
          smibFilterProcessCov (smibLinearB benchmarkCDMParams) benchmarkLQG_V10 benchmarkLQG_V q -
          Ψ * (smibLinearC benchmarkCDMParams opPoint1State)ᵀ * V2⁻¹ *
            smibLinearC benchmarkCDMParams opPoint1State * Ψ = 0 →
        (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint1State benchmarkLQG_K
          (smibFilterGain (smibLinearC benchmarkCDMParams opPoint1State) V2 Ψ)).IsHurwitzStable
    ok benchmarkLQG_V2_cdm 0 ∧ ok benchmarkLQG_V2_cdm 9.0005 ∧
      ok benchmarkLQG_V2_cdm 100 ∧ ok benchmarkLQG_V2_hf 5.25 :=
  ⟨fun Ψ h1 h2 ↦ ((smib_opPoint1_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 0).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint1_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 9.0005).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint1_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 100).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint1_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_hf_posDef 5.25).2 Ψ h1 h2).1⟩

/-- Coupled `10 × 10` LQG/LTR closed-loop Hurwitz stability at Operating Point II across all four
Section V/VI benchmark configurations `(V2, q) ∈ {(I₂, 0), (I₂, 9.0005), (I₂, 100),
(0.65 I₂, 5.25)}`. -/
theorem smib_opPoint2_benchmark_lqgClosedLoop :
    let ok (V2 : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Prop :=
      ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef →
        smibLinearA benchmarkCDMParams opPoint2State * Ψ +
          Ψ * (smibLinearA benchmarkCDMParams opPoint2State)ᵀ +
          smibFilterProcessCov (smibLinearB benchmarkCDMParams) benchmarkLQG_V10 benchmarkLQG_V q -
          Ψ * (smibLinearC benchmarkCDMParams opPoint2State)ᵀ * V2⁻¹ *
            smibLinearC benchmarkCDMParams opPoint2State * Ψ = 0 →
        (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint2State benchmarkLQG_K
          (smibFilterGain (smibLinearC benchmarkCDMParams opPoint2State) V2 Ψ)).IsHurwitzStable
    ok benchmarkLQG_V2_cdm 0 ∧ ok benchmarkLQG_V2_cdm 9.0005 ∧
      ok benchmarkLQG_V2_cdm 100 ∧ ok benchmarkLQG_V2_hf 5.25 :=
  ⟨fun Ψ h1 h2 ↦ ((smib_opPoint2_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 0).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint2_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 9.0005).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint2_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_cdm_posDef 100).2 Ψ h1 h2).1,
   fun Ψ h1 h2 ↦ ((smib_opPoint2_benchmark_lqgClosedLoop_of_posDef
      benchmarkLQG_V2_hf_posDef 5.25).2 Ψ h1 h2).1⟩

/-- **Coupled MIMO vs. diagonal SISO Nyquist stability at OP I (`q = 100`)**: although Section V,
Step 4 (`fig4`) infers instability from single-loop Nyquist `-1 + j0` encirclements of $H_{11}(s)$
and $H_{22}(s)$ (ignoring off-diagonal $H_{12}, H_{21}$ coupling), the open-loop matrix $A$,
state-feedback loop $A - B K$, Kalman filter observer $A - H(100) C$, and full coupled `10 × 10`
LQG closed-loop matrix `smibLQGClosedLoopMatrix` at OP I with `V2 = I₂` and `q = 100` are all
strictly Hurwitz stable and exponentially convergent. -/
theorem smib_opPoint1_q100_coupled_lqg_isHurwitzStable :
    let A := smibLinearA benchmarkCDMParams opPoint1State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint1State
    A.IsHurwitzStable ∧
      (A - B * benchmarkLQG_K).IsHurwitzStable ∧
      ∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧
        A * Ψ + Ψ * Aᵀ + smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V 100 -
          Ψ * Cᵀ * benchmarkLQG_V2_cdm⁻¹ * C * Ψ = 0 ∧
        (A - smibFilterGain C benchmarkLQG_V2_cdm Ψ * C).IsHurwitzStable ∧
        (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint1State benchmarkLQG_K
          (smibFilterGain C benchmarkLQG_V2_cdm Ψ)).IsHurwitzStable ∧
        (∀ {x xHat : ℝ → Fin 5 → ℝ},
          (∀ s, HasDerivAt x (A *ᵥ x s - (B * benchmarkLQG_K) *ᵥ xHat s) s) →
          (∀ s, HasDerivAt xHat ((A - B * benchmarkLQG_K) *ᵥ xHat s +
            (smibFilterGain C benchmarkLQG_V2_cdm Ψ * C) *ᵥ (x s - xHat s)) s) →
          Tendsto (fun t ↦ Sum.elim (x t) (xHat t)) atTop (𝓝 0)) := by
  have hcare := smib_opPoint1_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 100
  have hcl := smib_opPoint1_benchmark_lqgClosedLoop_of_posDef benchmarkLQG_V2_cdm_posDef 100
  obtain ⟨⟨Ψ₀, ⟨hΨ0_pos, hΨ0_eq⟩, huniq⟩, hall⟩ := hcare
  refine ⟨smibLinearA_opPoint1_isHurwitzStable,
    smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable, Ψ₀, ?_, ?_⟩
  · refine ⟨hΨ0_pos, hΨ0_eq, hall Ψ₀ hΨ0_pos hΨ0_eq, (hcl.2 Ψ₀ hΨ0_pos hΨ0_eq).1,
      (hcl.2 Ψ₀ hΨ0_pos hΨ0_eq).2.2⟩
  · intro Ψ' ⟨h1, h2, _⟩
    exact huniq Ψ' ⟨h1, h2⟩

private lemma benchmark_obs_det_ne_zero (x0 : Fin 5 → ℝ) (hEq : 1.19 ≤ x0 0)
    (hs_lo : 0.7 ≤ Real.sin (x0 2 - benchmarkCDMParams.alpha))
    (hs_hi : Real.sin (x0 2 - benchmarkCDMParams.alpha) ≤ 0.85)
    (hc_lo : 0.55 ≤ Real.cos (x0 2 - benchmarkCDMParams.alpha))
    (hc_hi : Real.cos (x0 2 - benchmarkCDMParams.alpha) ≤ 0.7) :
    benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
      smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0 ≠ 0 := by
  set c := Real.cos (x0 2 - benchmarkCDMParams.alpha)
  set s := Real.sin (x0 2 - benchmarkCDMParams.alpha)
  have hVd_neg : cdmVd benchmarkCDMParams x0 < 0 := by
    rw [cdmVd_def, b_Vd1, b_Vd2, b_Vd3]
    change -0.0249 * x0 0 + 0.0249 * c + -0.8037 * s < 0
    nlinarith
  have hVq_pos : 0 < cdmVq benchmarkCDMParams x0 := by
    rw [cdmVq_def, b_Vq1, b_Vq2, b_Vq3]
    change 0 < -0.3797 * x0 0 + 0.3797 * c + 0.0037 * s + x0 0
    nlinarith
  have hVt_pos : 0 < cdmVt benchmarkCDMParams x0 := by
    rw [cdmVt_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hVt_ne : cdmVt benchmarkCDMParams x0 ≠ 0 := hVt_pos.ne'
  have hobs_mul :
      0 < (benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
        smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0) *
          cdmVt benchmarkCDMParams x0 := by
    have hexpand :
        (benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
          smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0) *
            cdmVt benchmarkCDMParams x0 =
          benchmarkCDMParams.f11 *
              (smibLinearT2 benchmarkCDMParams x0 * cdmVt benchmarkCDMParams x0) -
            smibDf1Dx3 benchmarkCDMParams x0 *
              (smibLinearT1 benchmarkCDMParams x0 * cdmVt benchmarkCDMParams x0) := by ring
    rw [hexpand, smibLinearT2_mul_cdmVt _ _ hVt_ne, smibLinearT1_mul_cdmVt _ _ hVt_ne,
      cdmVd_def, cdmVq_def, smibDf1Dx3_def, b_f11, b_f12, b_f13,
      b_Vd1, b_Vd2, b_Vd3, b_Vq1, b_Vq2, b_Vq3]
    have hc_def : Real.cos (x0 2 - benchmarkCDMParams.alpha) = c := rfl
    have hs_def : Real.sin (x0 2 - benchmarkCDMParams.alpha) = s := rfl
    rw [hc_def, hs_def]
    have hcs_le : c * s ≤ 1 := by nlinarith
    have hss_le : s * s ≤ 1 := by nlinarith
    have hEq_c : -0.0138 * x0 0 * c ≥ -0.0138 * x0 0 := by nlinarith
    have hEq_s : 0.276 * x0 0 * s ≥ 0.276 * x0 0 * 0.65 := by nlinarith
    nlinarith [sq_nonneg c]
  intro h0
  rw [h0, zero_mul] at hobs_mul
  exact lt_irrefl 0 hobs_mul

private lemma op1_obs_det_ne_zero :
    benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams opPoint1State -
      smibDf1Dx3 benchmarkCDMParams opPoint1State *
        smibLinearT1 benchmarkCDMParams opPoint1State ≠ 0 := by
  obtain ⟨hs, hc⟩ := op1_trig_approx
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp hc
  exact benchmark_obs_det_ne_zero opPoint1State
    (by rw [opPoint1State_def]; norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)

private lemma op2_obs_det_ne_zero :
    benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams opPoint2State -
      smibDf1Dx3 benchmarkCDMParams opPoint2State *
        smibLinearT1 benchmarkCDMParams opPoint2State ≠ 0 := by
  obtain ⟨hs, hc⟩ := op2_trig_approx
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp hc
  exact benchmark_obs_det_ne_zero opPoint2State
    (by rw [opPoint2State_def]; norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Full benchmark instantiation of `smib_ltrFilterCARE_tendsto` and closed-loop LQG stability at
Operating Point I for arbitrary positive definite `V2`. -/
theorem smib_opPoint1_benchmark_ltrFilterCARE_tendsto
    {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef) :
    let A := smibLinearA benchmarkCDMParams opPoint1State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint1State
    ∃ Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      (∀ q : ℝ, (Ψ q).PosDef ∧
        (A * Ψ q + Ψ q * Aᵀ + smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q -
          Ψ q * Cᵀ * V2⁻¹ * C * Ψ q = 0) ∧
        (∀ Ψ' : Matrix (Fin 5) (Fin 5) ℝ, Ψ'.PosDef →
          A * Ψ' + Ψ' * Aᵀ + smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q -
            Ψ' * Cᵀ * V2⁻¹ * C * Ψ' = 0 → Ψ' = Ψ q) ∧
        (A - smibFilterGain C V2 (Ψ q) * C).IsHurwitzStable ∧
        (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint1State benchmarkLQG_K
          (smibFilterGain C V2 (Ψ q))).IsHurwitzStable) ∧
      Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ ↦
          (q ^ 2)⁻¹ • (smibFilterGain C V2 (Ψ q) * V2 * (smibFilterGain C V2 (Ψ q))ᵀ))
        atTop (𝓝 (B * benchmarkLQG_V * Bᵀ)) := by
  obtain ⟨Ψ, hall, hlim1, hlim2⟩ := smib_ltrFilterCARE_tendsto benchmarkCDMParams opPoint1State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    smibLinearT1_opPoint1_ne_zero op1_obs_det_ne_zero benchmarkLQG_V10_posDef
    benchmarkLQG_V_posDef.posSemidef hV2
  refine ⟨Ψ, fun q ↦ ?_, hlim1, hlim2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall q
  have h5 : (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint1State benchmarkLQG_K
      (smibFilterGain (smibLinearC benchmarkCDMParams opPoint1State) V2 (Ψ q))).IsHurwitzStable :=
    (isHurwitzStable_smibLQGClosedLoopMatrix_iff _ _ _ _).mpr
      ⟨smib_opPoint1_benchmark_feedbackClosedLoop_isHurwitzStable, h4⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Full benchmark instantiation of `smib_ltrFilterCARE_tendsto` and closed-loop LQG stability at
Operating Point II for arbitrary positive definite `V2`. -/
theorem smib_opPoint2_benchmark_ltrFilterCARE_tendsto
    {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef) :
    let A := smibLinearA benchmarkCDMParams opPoint2State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint2State
    ∃ Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      (∀ q : ℝ, (Ψ q).PosDef ∧
        (A * Ψ q + Ψ q * Aᵀ + smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q -
          Ψ q * Cᵀ * V2⁻¹ * C * Ψ q = 0) ∧
        (∀ Ψ' : Matrix (Fin 5) (Fin 5) ℝ, Ψ'.PosDef →
          A * Ψ' + Ψ' * Aᵀ + smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q -
            Ψ' * Cᵀ * V2⁻¹ * C * Ψ' = 0 → Ψ' = Ψ q) ∧
        (A - smibFilterGain C V2 (Ψ q) * C).IsHurwitzStable ∧
        (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint2State benchmarkLQG_K
          (smibFilterGain C V2 (Ψ q))).IsHurwitzStable) ∧
      Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ ↦
          (q ^ 2)⁻¹ • (smibFilterGain C V2 (Ψ q) * V2 * (smibFilterGain C V2 (Ψ q))ᵀ))
        atTop (𝓝 (B * benchmarkLQG_V * Bᵀ)) := by
  obtain ⟨Ψ, hall, hlim1, hlim2⟩ := smib_ltrFilterCARE_tendsto benchmarkCDMParams opPoint2State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    smibLinearT1_opPoint2_ne_zero op2_obs_det_ne_zero benchmarkLQG_V10_posDef
    benchmarkLQG_V_posDef.posSemidef hV2
  refine ⟨Ψ, fun q ↦ ?_, hlim1, hlim2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall q
  have h5 : (smibLQGClosedLoopMatrix benchmarkCDMParams opPoint2State benchmarkLQG_K
      (smibFilterGain (smibLinearC benchmarkCDMParams opPoint2State) V2 (Ψ q))).IsHurwitzStable :=
    (isHurwitzStable_smibLQGClosedLoopMatrix_iff _ _ _ _).mpr
      ⟨smib_opPoint2_benchmark_feedbackClosedLoop_isHurwitzStable, h4⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Concrete Section V/VI benchmark LTR filter CARE asymptotics and coupled LQG closed-loop
stability for both Operating Points I and II and both noise covariances `V2 = I₂` (CDM) and
`V2 = 0.65 I₂` (high-fidelity validation). -/
theorem smib_benchmark_ltrFilterCARE_cdm_hf :
    let ok := fun (x0 : Fin 5 → ℝ) (V2 : Matrix (Fin 2) (Fin 2) ℝ) ↦
      ∃ Ψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
        (∀ q : ℝ, (Ψ q).PosDef ∧
          (smibLinearA benchmarkCDMParams x0 * Ψ q + Ψ q * (smibLinearA benchmarkCDMParams x0)ᵀ +
            smibFilterProcessCov (smibLinearB benchmarkCDMParams)
              benchmarkLQG_V10 benchmarkLQG_V q -
            Ψ q * (smibLinearC benchmarkCDMParams x0)ᵀ * V2⁻¹ *
              smibLinearC benchmarkCDMParams x0 * Ψ q = 0) ∧
          (smibLQGClosedLoopMatrix benchmarkCDMParams x0 benchmarkLQG_K
            (smibFilterGain (smibLinearC benchmarkCDMParams x0) V2 (Ψ q))).IsHurwitzStable) ∧
        Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) atTop (𝓝 0) ∧
        Tendsto (fun q : ℝ ↦
            (q ^ 2)⁻¹ • (smibFilterGain (smibLinearC benchmarkCDMParams x0) V2 (Ψ q) * V2 *
              (smibFilterGain (smibLinearC benchmarkCDMParams x0) V2 (Ψ q))ᵀ))
          atTop (𝓝 (smibLinearB benchmarkCDMParams * benchmarkLQG_V *
            (smibLinearB benchmarkCDMParams)ᵀ))
    ok opPoint1State benchmarkLQG_V2_cdm ∧ ok opPoint1State benchmarkLQG_V2_hf ∧
      ok opPoint2State benchmarkLQG_V2_cdm ∧ ok opPoint2State benchmarkLQG_V2_hf := by
  obtain ⟨Ψ₁, h₁, a₁, b₁⟩ :=
    smib_opPoint1_benchmark_ltrFilterCARE_tendsto benchmarkLQG_V2_cdm_posDef
  obtain ⟨Ψ₂, h₂, a₂, b₂⟩ :=
    smib_opPoint1_benchmark_ltrFilterCARE_tendsto benchmarkLQG_V2_hf_posDef
  obtain ⟨Ψ₃, h₃, a₃, b₃⟩ :=
    smib_opPoint2_benchmark_ltrFilterCARE_tendsto benchmarkLQG_V2_cdm_posDef
  obtain ⟨Ψ₄, h₄, a₄, b₄⟩ :=
    smib_opPoint2_benchmark_ltrFilterCARE_tendsto benchmarkLQG_V2_hf_posDef
  exact ⟨⟨Ψ₁, fun q ↦ ⟨(h₁ q).1, (h₁ q).2.1, (h₁ q).2.2.2.2⟩, a₁, b₁⟩,
    ⟨Ψ₂, fun q ↦ ⟨(h₂ q).1, (h₂ q).2.1, (h₂ q).2.2.2.2⟩, a₂, b₂⟩,
    ⟨Ψ₃, fun q ↦ ⟨(h₃ q).1, (h₃ q).2.1, (h₃ q).2.2.2.2⟩, a₃, b₃⟩,
    ⟨Ψ₄, fun q ↦ ⟨(h₄ q).1, (h₄ q).2.1, (h₄ q).2.2.2.2⟩, a₄, b₄⟩⟩

end Papers.arxiv_2502_10889

end
