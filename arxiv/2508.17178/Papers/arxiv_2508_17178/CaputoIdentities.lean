module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.TemporalDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform L2 Caputo Lagrange Interpolants, Kernels, and Splitting Identities

This module establishes the explicit evaluation and derivative formulas for the linear and
quadratic Lagrange interpolants $L_{1,1}$ and $L_{2,k}$, the diagonal evaluations of the L2
Caputo kernels $c_0^{(n)}$ and $d_0^{(n)}$, the equivalences between the discrete L2 Caputo
convolution sum and the piecewise Lagrange interpolant integrals, and the novel $\theta$-weighted
step-ratio splitting identities (`arXiv:2508.17178v1`, Section 2), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.linearLagrangePoly_eval`,
  `Papers.arxiv_2508_17178.linearLagrangePoly_deriv_eval`,
  `Papers.arxiv_2508_17178.quadLagrangePoly_eval`,
  `Papers.arxiv_2508_17178.quadLagrangePoly_deriv_eval`,
  `Papers.arxiv_2508_17178.quadLagrangePoly_deriv_eval'`: evaluation and derivative formulas
  for the linear and quadratic Lagrange interpolants $L_{1,1}$ and $L_{2,k}$.
* `Papers.arxiv_2508_17178.kernelC_zero_apply`, `Papers.arxiv_2508_17178.kernelD_zero_apply`:
  diagonal evaluations of $c_0^{(n)}$ and $d_0^{(n)}$.
* `Papers.arxiv_2508_17178.discreteCaputoL2_one_apply`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_one_eq_integral`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_eq_sum_quad_decomp`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_eq_piecewise_quad_integral`: equivalences between
  the discrete L2 Caputo operator and piecewise linear/quadratic Lagrange integrals.
* `Papers.arxiv_2508_17178.discreteCaputoL2_one_eq_splitting`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_one_real_eq_splitting`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_eq_splitting`,
  `Papers.arxiv_2508_17178.discreteCaputoL2_real_eq_splitting`: novel $\theta$-weighted
  step-ratio decomposition of $\mathcal{D}_\tau^\alpha w^n$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * L219--259, `\label{eq.2.1}`--`\label{eq.2.6}`: Lagrange interpolant derivatives, piecewise
    integral representation, and unified convolution form.
  * `\label{eq.2.7}`--`\label{eq.2.8}` (L368--388): novel $\theta$-splitting reformulation.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_17178

open MeasureTheory Polynomial Set

/-! ### 1. Lagrange Interpolant Explicit Formulas and Derivatives -/

section LagrangeFormulas

variable {N : ℕ} {T : ℝ}

private lemma linearLagrangePoly_eq (M : TemporalMesh N T) (w : ℕ → ℝ) :
    linearLagrangePoly M w =
      C (w 0 / (M.t 0 - M.t 1)) * (X - C (M.t 1)) +
        C (w 1 / (M.t 1 - M.t 0)) * (X - C (M.t 0)) := by
  rw [linearLagrangePoly_def]; symm
  have ht01 : M.t 0 < M.t 1 := M.strictMono_t Nat.zero_lt_one
  refine Lagrange.eq_interpolate_of_eval_eq w M.strictMono_t.injective.injOn ?_ fun i hi ↦ ?_
  · rw [show (({0, 1} : Finset ℕ).card : WithBot ℕ) = 2 by decide]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_) <;>
      exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le
          (by rw [Polynomial.degree_X_sub_C])).trans_lt (by decide))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [div_mul_cancel₀ _ (sub_ne_zero.mpr ht01.ne)]
    · simp [div_mul_cancel₀ _ (sub_ne_zero.mpr ht01.ne')]

/-- Explicit two-node formula for the linear Lagrange interpolant $L_{1,1}(s)$. -/
theorem linearLagrangePoly_eval (M : TemporalMesh N T) (w : ℕ → ℝ) (s : ℝ) :
    (linearLagrangePoly M w).eval s =
      (s - M.t 1) / (M.t 0 - M.t 1) * w 0 + (s - M.t 0) / (M.t 1 - M.t 0) * w 1 := by
  rw [linearLagrangePoly_eq]; simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]; ring

/-- Constant derivative $L'_{1,1}(s) = \nabla_\tau w^1 / \tau_1$ of the linear interpolant. -/
theorem linearLagrangePoly_deriv_eval (M : TemporalMesh N T) (w : ℕ → ℝ) (s : ℝ) :
    (Polynomial.derivative (linearLagrangePoly M w)).eval s = backDiff w 1 / M.step 1 := by
  have hstep : M.step 1 = M.t 1 - M.t 0 := M.step_of_one_le le_rfl
  have hne : M.t 1 - M.t 0 ≠ 0 := hstep ▸ M.step_ne_zero le_rfl
  have hne' : M.t 0 - M.t 1 ≠ 0 := fun h ↦ hne (by linarith)
  rw [linearLagrangePoly_eq, backDiff_apply, hstep]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_X, sub_zero, mul_one, eval_add, eval_C]
  field_simp [hne, hne']; ring

private lemma quadLagrangePoly_eq_newton (M : TemporalMesh N T) (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    quadLagrangePoly M w k =
      C (w (k - 1)) + C (backDiff w k / M.step k) * (X - C (M.t (k - 1))) +
        C (((backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) /
            (M.step k + M.step (k + 1)))) * ((X - C (M.t (k - 1))) * (X - C (M.t k))) := by
  rw [quadLagrangePoly_def]; symm
  have hsk : M.step k = M.t k - M.t (k - 1) := M.step_of_one_le hk
  have hsk1 : M.step (k + 1) = M.t (k + 1) - M.t k := M.step_succ k
  have hsk_ne := M.step_ne_zero hk
  have hsk1_ne := M.step_ne_zero (by omega : 1 ≤ k + 1)
  have hsum_ne := (add_pos (M.step_pos hk) (M.step_pos (by omega : 1 ≤ k + 1))).ne'
  have hcard : (({k - 1, k, k + 1} : Finset ℕ).card : WithBot ℕ) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]; rfl
  refine Lagrange.eq_interpolate_of_eval_eq w M.strictMono_t.injective.injOn ?_ fun i hi ↦ ?_
  · rw [hcard]
    refine (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · exact Polynomial.degree_C_lt.trans (by decide)
    · exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le
          (by rw [Polynomial.degree_X_sub_C])).trans_lt (by decide))
    · exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le ((Polynomial.degree_mul_le _ _).trans
          (by rw [Polynomial.degree_X_sub_C, Polynomial.degree_X_sub_C]))).trans_lt (by decide))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp
    · simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero,
        backDiff_apply]
      rw [← hsk, div_mul_cancel₀ _ hsk_ne]; ring
    · rw [backDiff_apply (w := w) (k + 1), Nat.add_sub_cancel, backDiff_apply]
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
      rw [show M.t (k + 1) - M.t (k - 1) = M.step k + M.step (k + 1) by linarith, ← hsk1]
      field_simp [hsk_ne, hsk1_ne, hsum_ne]; ring

/-- Newton divided-difference evaluation of the quadratic Lagrange interpolant $L_{2,k}(s)$ on
$\{t_{k-1}, t_k, t_{k+1}\}$ for $k \ge 1$. -/
theorem quadLagrangePoly_eval (M : TemporalMesh N T) (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    (quadLagrangePoly M w k).eval s =
      w (k - 1) + (backDiff w k / M.step k) * (s - M.t (k - 1)) +
        ((backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) /
          (M.step k + M.step (k + 1))) * ((s - M.t (k - 1)) * (s - M.t k)) := by
  rw [quadLagrangePoly_eq_newton M w hk]
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]

/-- First divided-difference form of $L'_{2,k}(s)$ on $\{t_{k-1}, t_k, t_{k+1}\}$. -/
theorem quadLagrangePoly_deriv_eval (M : TemporalMesh N T) (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (s : ℝ) :
    (Polynomial.derivative (quadLagrangePoly M w k)).eval s =
      backDiff w k / M.step k +
        ((2 * s - M.t (k - 1) - M.t k) / (M.step k + M.step (k + 1))) *
          (backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) := by
  rw [quadLagrangePoly_eq_newton M w hk]
  simp only [derivative_add, derivative_C, zero_add, derivative_mul, zero_mul, derivative_sub,
    derivative_X, sub_zero, mul_one, one_mul, eval_add, eval_mul, eval_C, eval_sub, eval_X]; ring

/-- Second divided-difference form of $L'_{2,k}(s)$, centered at $\{t_k, t_{k+1}\}$. -/
theorem quadLagrangePoly_deriv_eval' (M : TemporalMesh N T) (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (s : ℝ) :
    (Polynomial.derivative (quadLagrangePoly M w k)).eval s =
      backDiff w (k + 1) / M.step (k + 1) +
        ((2 * s - M.t (k + 1) - M.t k) / (M.step k + M.step (k + 1))) *
          (backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) := by
  rw [quadLagrangePoly_deriv_eval M w hk s]
  have hsk := M.step_of_one_le hk; have hsk1 := M.step_succ k
  have hsum_ne := (add_pos (M.step_pos hk) (M.step_pos (by omega : 1 ≤ k + 1))).ne'
  rw [show 2 * s - M.t (k - 1) - M.t k =
    (M.step k + M.step (k + 1)) + (2 * s - M.t (k + 1) - M.t k) by linarith,
    add_div, div_self hsum_ne]; ring

end LagrangeFormulas

/-! ### 2. Diagonal Kernels, Integral Representations, and Novel Splitting -/

section KernelIdentities

variable {N : ℕ} {T : ℝ}

/-- Diagonal evaluation $c_0^{(n)} = 1 / (\tau_n^\alpha \Gamma(2 - \alpha))$ for $n \ge 1$. -/
theorem kernelC_zero_apply (M : TemporalMesh N T) {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα1 : α < 1) :
    kernelC M α n 0 = 1 / (M.step n ^ α * Real.Gamma (2 - α)) := by
  have hpos : 0 < M.step n := M.step_pos hn
  have hpow : M.step n ^ (1 - α) = M.step n / M.step n ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le, div_eq_mul_inv]
  conv_lhs => rw [← Nat.sub_self n]
  rw [kernelC_sub_apply M α hn le_rfl, sub_self, Real.zero_rpow (by linarith), sub_zero,
    ← M.step_of_one_le hn, hpow]
  field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos α).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)).ne']

/-- Diagonal evaluation $d_0^{(n)} = \alpha / (\tau_n^\alpha \Gamma(3 - \alpha))$ ($n \ge 1$). -/
theorem kernelD_zero_apply (M : TemporalMesh N T) {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα1 : α < 1) :
    kernelD M α n 0 = α / (M.step n ^ α * Real.Gamma (3 - α)) := by
  have hpos : 0 < M.step n := M.step_pos hn
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpow1 : M.step n ^ (1 - α) = M.step n / M.step n ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le, div_eq_mul_inv]
  have hpow2 : M.step n ^ (2 - α) = M.step n ^ 2 / M.step n ^ α := by
    rw [show (2 : ℝ) - α = (2 : ℕ) + (-α) by push_cast; ring, Real.rpow_add hpos,
      Real.rpow_natCast, Real.rpow_neg hpos.le, div_eq_mul_inv]
  have hG3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show 3 - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  conv_lhs => rw [← Nat.sub_self n]
  rw [kernelD_sub_apply M α hn le_rfl, sub_self, Real.zero_rpow (by linarith),
    Real.zero_rpow (by linarith), sub_zero, add_zero, ← M.step_of_one_le hn, hpow1, hpow2, hG3]
  field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos α).ne', hG2.ne', (show 2 - α ≠ 0 by linarith)]
  ring

private lemma integral_Ioo_sub_rpow {a b tn p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    (∫ s in Ioo a b, (tn - s) ^ p) = ((tn - a) ^ (p + 1) - (tn - b) ^ (p + 1)) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) tn, integral_rpow (Or.inl hp)]

private lemma integrableOn_Ioo_sub_rpow {a b tn p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    IntegrableOn (fun s ↦ (tn - s) ^ p) (Ioo a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (by simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' hp (a := tn - a) (b := tn - b)).comp_sub_left tn)

private lemma mul_rpow_one_sub {x α : ℝ} (hx : 0 ≤ x) (hα1 : α < 1) :
    x * x ^ (1 - α) = x ^ (2 - α) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by linarith : 2 - α ≠ 0)]
  · rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring

private lemma rpow_mul_self_eq {x p : ℝ} (hx : 0 < x) : x ^ p * x = x ^ (p + 1) :=
  (Real.rpow_add_one hx.ne' p).symm

private lemma integral_sub_rpow_eq_kernelC (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (1 / Real.Gamma (1 - α)) * (∫ s in Ioo (M.t (j - 1)) (M.t j), (M.t n - s) ^ (-α)) =
      M.step j * kernelC M α n (n - j) := by
  have hab : M.t (j - 1) ≤ M.t j := M.strictMono_t.monotone (by omega)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hs_ne := M.step_ne_zero hj1
  rw [integral_Ioo_sub_rpow hab (by linarith), show -α + 1 = 1 - α by ring,
    kernelC_sub_apply M α hj1 hjn, hG2]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).ne', hs_ne,
    (show 1 - α ≠ 0 by linarith)]

private lemma integral_sub_rpow_linear_eq_kernelD (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (1 / Real.Gamma (1 - α)) *
        (∫ s in Ioo (M.t (j - 1)) (M.t j),
          (M.t n - s) ^ (-α) * (2 * s - M.t (j - 1) - M.t j)) =
      M.step j ^ 2 * kernelD M α n (n - j) := by
  have hab : M.t (j - 1) ≤ M.t j := M.strictMono_t.monotone (by omega)
  have hcongr :
      (∫ s in Ioo (M.t (j - 1)) (M.t j),
          (M.t n - s) ^ (-α) * (2 * s - M.t (j - 1) - M.t j)) =
        ∫ s in Ioo (M.t (j - 1)) (M.t j),
          (((M.t n - M.t (j - 1)) + (M.t n - M.t j)) * (M.t n - s) ^ (-α) -
            2 * (M.t n - s) ^ (1 - α)) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hpos : 0 < M.t n - s := sub_pos.mpr (lt_of_lt_of_le hs.2 (M.strictMono_t.monotone hjn))
      have hp : (M.t n - s) ^ (-α) * (M.t n - s) = (M.t n - s) ^ (1 - α) := by
        rw [rpow_mul_self_eq hpos]; congr 1; ring
      rw [show (M.t n - s) ^ (-α) * (2 * s - M.t (j - 1) - M.t j) =
        ((M.t n - M.t (j - 1)) + (M.t n - M.t j)) * (M.t n - s) ^ (-α) -
          2 * ((M.t n - s) ^ (-α) * (M.t n - s)) by ring, hp]
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG3 : Real.Gamma (3 - α) = (2 - α) * ((1 - α) * Real.Gamma (1 - α)) := by
    rw [← hG2, show 3 - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hAA := mul_rpow_one_sub (x := M.t n - M.t (j - 1))
    (sub_nonneg.mpr (M.strictMono_t.monotone (by omega : j - 1 ≤ n))) hα1
  have hBB := mul_rpow_one_sub (x := M.t n - M.t j)
    (sub_nonneg.mpr (M.strictMono_t.monotone hjn)) hα1
  have hstep : M.step j = (M.t n - M.t (j - 1)) - (M.t n - M.t j) := by
    rw [M.step_of_one_le hj1]; ring
  rw [hcongr, integral_sub ((integrableOn_Ioo_sub_rpow hab (by linarith)).const_mul _)
      ((integrableOn_Ioo_sub_rpow hab (by linarith)).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioo_sub_rpow hab (by linarith),
    integral_Ioo_sub_rpow hab (by linarith), show -α + 1 = 1 - α by ring,
    show 1 - α + 1 = 2 - α by ring, kernelD_sub_apply M α hj1 hjn, hG2, hG3, hstep]
  have hdiff_ne : (M.t n - M.t (j - 1)) - (M.t n - M.t j) ≠ 0 := hstep ▸ M.step_ne_zero hj1
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).ne', hdiff_ne,
    (show 1 - α ≠ 0 by linarith), (show 2 - α ≠ 0 by linarith)]
  linear_combination 2 * (2 - α) * hAA - 2 * (2 - α) * hBB

private lemma continuousOn_sub_rpow (s : Set ℝ) {tn p : ℝ} (hs : ∀ x ∈ s, x < tn) :
    ContinuousOn (fun x : ℝ ↦ (tn - x) ^ p) s :=
  ContinuousOn.rpow_const (s := s) (continuous_const.sub continuous_id).continuousOn
    fun x hx ↦ Or.inl (sub_pos.mpr (hs x hx)).ne'

private lemma integrableOn_sub_rpow_mul {a b tn α : ℝ} (hab : a ≤ b) (hbtn : b ≤ tn)
    (hα1 : α < 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ (tn - s) ^ (-α) * g s) (Ioo a b) := by
  have hcomp := isCompact_Icc.image_of_continuousOn hg.norm
  set M₀ := sSup ((fun t ↦ |g t|) '' Icc a b)
  refine Integrable.mono'
    ((integrableOn_Ioo_sub_rpow (tn := tn) hab (by linarith : -1 < -α)).const_mul M₀)
    (((continuousOn_sub_rpow (Ioo a b) fun _ hx ↦ lt_of_lt_of_le hx.2 hbtn).mul
      (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have htnx : 0 < tn - x := sub_pos.mpr (lt_of_lt_of_le hx.2 hbtn)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htnx _), mul_comm M₀]
  exact mul_le_mul_of_nonneg_left
    (le_csSup hcomp.bddAbove ⟨x, Ioo_subset_Icc_self hx, rfl⟩) (Real.rpow_nonneg htnx.le _)

private lemma kernelB_sub_eq_decomp (M : TemporalMesh N T) (α : ℝ) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    kernelB M α n (n - k) =
      kernelC M α n (n - k) +
        (if 2 ≤ k then kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) else 0) -
        (if k ≤ n - 1 then kernelD M α n (n - k) / (1 + M.ratio (k + 1)) else 0) +
        (if k = n then (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0 else 0) -
        (if k = n - 1 then (M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0 else 0) := by
  rw [kernelB_def]
  simp only [show n - k < n by omega, ↓reduceIte, show n - (n - k) = k by omega,
    show n ≠ 1 by omega]
  rcases eq_or_ne n 2 with rfl | hn2
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> simp
  · rcases eq_or_ne k n with rfl | hkeqn
    · simp only [hn2, false_and, ↓reduceIte, hn, show ¬ k ≤ k - 1 by omega,
        show k ≠ k - 1 by omega, Nat.sub_self, zero_add]; ring
    · rcases eq_or_ne k 1 with rfl | hkeq1
      · simp only [hn2, false_and, show (1 : ℕ) ≠ n by omega, ↓reduceIte, Nat.not_ofNat_le_one,
          show 1 ≤ n - 1 by omega, show (1 : ℕ) ≠ n - 1 by omega]; ring
      · rcases eq_or_ne k (n - 1) with rfl | hkeqn1
        · simp only [hn2, false_and, hkeqn, hkeq1, ↓reduceIte, show 2 ≤ n - 1 by omega, le_rfl,
            show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]; ring
        · simp only [hn2, false_and, hkeqn, hkeq1, hkeqn1, ↓reduceIte, show 2 ≤ k by omega,
            show k ≤ n - 1 by omega]; ring

/-- Evaluation of the discrete L2 Caputo operator at $n = 1$ on any real module. -/
theorem discreteCaputoL2_one_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TemporalMesh N T) (α : ℝ) (w : ℕ → E) :
    discreteCaputoL2 M α w 1 = kernelC M α 1 0 • backDiff w 1 := by
  rw [discreteCaputoL2_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, kernelB_def]
  simp

/-- Integral representation of the discrete L2 Caputo approximation at $n = 1$ via $L_{1,1}$. -/
theorem discreteCaputoL2_one_eq_integral (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    (w : ℕ → ℝ) :
    discreteCaputoL2 M α w 1 =
      (1 / Real.Gamma (1 - α)) *
        ∫ s in Ioo (M.t 0) (M.t 1),
          (M.t 1 - s) ^ (-α) * (Polynomial.derivative (linearLagrangePoly M w)).eval s := by
  simp_rw [linearLagrangePoly_deriv_eval M w, mul_comm _ (backDiff w 1 / M.step 1),
    integral_const_mul]
  rw [← mul_assoc, mul_comm (1 / Real.Gamma (1 - α)) _, mul_assoc,
    integral_sub_rpow_eq_kernelC M hα1 le_rfl le_rfl, Nat.sub_self,
    discreteCaputoL2_one_apply, smul_eq_mul]
  have hs1_ne := M.step_ne_zero le_rfl
  field_simp [hs1_ne]

/-- Reorganization identity equating $\sum_{k=1}^n B_{n-k}^{(n)} \nabla_\tau w^k$ with the
$c_{n-k}^{(n)}, d_{n-k}^{(n)}$ step-ratio expansion for $n \ge 2$. -/
theorem discreteCaputoL2_eq_sum_quad_decomp (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    discreteCaputoL2 M α w n =
      (∑ k ∈ Finset.Icc 1 n, kernelC M α n (n - k) * backDiff w k) +
        (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0 *
          (backDiff w n - M.ratio n * backDiff w (n - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          kernelD M α n (n - k) *
            ((backDiff w (k + 1) - M.ratio (k + 1) * backDiff w k) /
              (M.ratio (k + 1) * (1 + M.ratio (k + 1)))) := by
  have hsplit_term : ∀ k ∈ Finset.Icc 1 (n - 1),
      kernelD M α n (n - k) * ((backDiff w (k + 1) - M.ratio (k + 1) * backDiff w k) /
          (M.ratio (k + 1) * (1 + M.ratio (k + 1)))) =
        (kernelD M α n (n - k) / (M.ratio (k + 1) * (1 + M.ratio (k + 1)))) * backDiff w (k + 1) -
          (kernelD M α n (n - k) / (1 + M.ratio (k + 1))) * backDiff w k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    field_simp [(M.ratio_pos (by omega : 2 ≤ k + 1)).ne', (M.one_add_ratio_pos (k + 1)).ne']
  rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib]
  have hshift :
      (∑ k ∈ Finset.Icc 1 (n - 1),
          (kernelD M α n (n - k) / (M.ratio (k + 1) * (1 + M.ratio (k + 1)))) *
            backDiff w (k + 1)) =
        ∑ k ∈ Finset.Icc 1 n, (if 2 ≤ k then
          (kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k))) * backDiff w k else 0) := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩,
        by have := (Finset.mem_Icc.mp hj).1; omega⟩)
      (fun k hk ↦ by
        obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
        simp [show 2 ≤ k + 1 by omega, show n - (k + 1) + 1 = n - k by omega])
  have hpad :
      (∑ k ∈ Finset.Icc 1 (n - 1),
          (kernelD M α n (n - k) / (1 + M.ratio (k + 1))) * backDiff w k) =
        ∑ k ∈ Finset.Icc 1 n, (if k ≤ n - 1 then
          (kernelD M α n (n - k) / (1 + M.ratio (k + 1))) * backDiff w k else 0) := by
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    simp only [show ¬ n ≤ n - 1 by omega, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2]
  have hd0 :
      (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0 *
          (backDiff w n - M.ratio n * backDiff w (n - 1)) =
        ∑ k ∈ Finset.Icc 1 n,
          ((if k = n then (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0 * backDiff w k else 0) -
            (if k = n - 1 then
              (M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0 * backDiff w k else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.Icc 1 n) n,
      Finset.sum_ite_eq' (Finset.Icc 1 n) (n - 1)]
    have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hn1_mem : n - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [hn_mem, hn1_mem, ↓reduceIte]; ring
  rw [discreteCaputoL2_real_apply, hshift, hpad, hd0, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  rw [kernelB_sub_eq_decomp M α hn hk1 hkn]; split_ifs <;> ring

/-- Equivalence between the discrete L2 Caputo operator and the piecewise quadratic Lagrange
interpolant integral for $n \ge 2$ and $\alpha < 1$. -/
theorem discreteCaputoL2_eq_piecewise_quad_integral (M : TemporalMesh N T) {α : ℝ}
    (hα1 : α < 1) (w : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    discreteCaputoL2 M α w n =
      (1 / Real.Gamma (1 - α)) *
        ((∑ k ∈ Finset.Icc 1 (n - 1),
            ∫ s in Ioo (M.t (k - 1)) (M.t k),
              (M.t n - s) ^ (-α) * (Polynomial.derivative (quadLagrangePoly M w k)).eval s) +
          ∫ s in Ioo (M.t (n - 1)) (M.t n),
            (M.t n - s) ^ (-α) *
              (Polynomial.derivative (quadLagrangePoly M w (n - 1))).eval s) := by
  have heval_piece : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (C₁ C₂ : ℝ) {P : Polynomial ℝ}
      (hP : ∀ s, (Polynomial.derivative P).eval s = C₁ + C₂ * (2 * s - M.t (j - 1) - M.t j)),
      (1 / Real.Gamma (1 - α)) * (∫ s in Ioo (M.t (j - 1)) (M.t j),
          (M.t n - s) ^ (-α) * (Polynomial.derivative P).eval s) =
        C₁ * (M.step j * kernelC M α n (n - j)) +
          C₂ * (M.step j ^ 2 * kernelD M α n (n - j)) := by
    intro j hj1 hjn C₁ C₂ P hP
    have hab : M.t (j - 1) ≤ M.t j := M.strictMono_t.monotone (by omega)
    have hcongr : (∫ s in Ioo (M.t (j - 1)) (M.t j),
        (M.t n - s) ^ (-α) * (Polynomial.derivative P).eval s) =
      ∫ s in Ioo (M.t (j - 1)) (M.t j), (C₁ * (M.t n - s) ^ (-α) +
        C₂ * ((M.t n - s) ^ (-α) * (2 * s - M.t (j - 1) - M.t j))) :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [hP s]; ring
    have hlin_int := integrableOn_sub_rpow_mul hab (M.strictMono_t.monotone hjn) hα1
      (g := fun s ↦ 2 * s - M.t (j - 1) - M.t j) (by fun_prop)
    have hpull1 : (1 / Real.Gamma (1 - α)) * (C₁ * ∫ s in Ioo (M.t (j - 1)) (M.t j),
        (M.t n - s) ^ (-α)) = C₁ * (M.step j * kernelC M α n (n - j)) := by
      rw [← mul_assoc, mul_comm (1 / Real.Gamma (1 - α)) C₁, mul_assoc,
        integral_sub_rpow_eq_kernelC M hα1 hj1 hjn]
    have hpull2 : (1 / Real.Gamma (1 - α)) * (C₂ * ∫ s in Ioo (M.t (j - 1)) (M.t j),
        (M.t n - s) ^ (-α) * (2 * s - M.t (j - 1) - M.t j)) =
          C₂ * (M.step j ^ 2 * kernelD M α n (n - j)) := by
      rw [← mul_assoc, mul_comm (1 / Real.Gamma (1 - α)) C₂, mul_assoc,
        integral_sub_rpow_linear_eq_kernelD M hα1 hj1 hjn]
    rw [hcongr, integral_add ((integrableOn_Ioo_sub_rpow hab (by linarith)).const_mul C₁)
        (hlin_int.const_mul C₂),
      integral_const_mul, integral_const_mul, mul_add, hpull1, hpull2]
  rw [discreteCaputoL2_eq_sum_quad_decomp M α w hn, mul_add, Finset.mul_sum]
  have hpiece : ∀ k ∈ Finset.Icc 1 (n - 1),
      (1 / Real.Gamma (1 - α)) * (∫ s in Ioo (M.t (k - 1)) (M.t k),
          (M.t n - s) ^ (-α) * (Polynomial.derivative (quadLagrangePoly M w k)).eval s) =
        kernelC M α n (n - k) * backDiff w k + kernelD M α n (n - k) *
          ((backDiff w (k + 1) - M.ratio (k + 1) * backDiff w k) /
            (M.ratio (k + 1) * (1 + M.ratio (k + 1)))) := fun k hk ↦ by
    obtain ⟨hk1, hkn1⟩ := Finset.mem_Icc.mp hk
    rw [heval_piece k hk1 (by omega) (backDiff w k / M.step k)
      ((backDiff w (k + 1) / M.step (k + 1) - backDiff w k / M.step k) /
        (M.step k + M.step (k + 1)))
      (fun s ↦ by rw [quadLagrangePoly_deriv_eval M w hk1 s]; ring)]
    have hrat : M.ratio (k + 1) = M.step (k + 1) / M.step k := M.ratio_of_two_le (by omega)
    have h1r : 1 + M.step (k + 1) / M.step k ≠ 0 := hrat ▸ (M.one_add_ratio_pos (k + 1)).ne'
    have hsk_ne := M.step_ne_zero hk1; have hsk1_ne := M.step_ne_zero (by omega : 1 ≤ k + 1)
    have hsum_ne := (add_pos (M.step_pos hk1) (M.step_pos (by omega : 1 ≤ k + 1))).ne'
    rw [hrat]; field_simp [hsk_ne, hsk1_ne, hsum_ne, h1r]
  have hlast :
      (1 / Real.Gamma (1 - α)) * (∫ s in Ioo (M.t (n - 1)) (M.t n),
          (M.t n - s) ^ (-α) * (Polynomial.derivative (quadLagrangePoly M w (n - 1))).eval s) =
        kernelC M α n 0 * backDiff w n + (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0 *
          (backDiff w n - M.ratio n * backDiff w (n - 1)) := by
    have hn1_le : 1 ≤ n - 1 := by omega
    have hn_le : 1 ≤ n := by omega
    have hsucc : n - 1 + 1 = n := by omega
    rw [heval_piece n hn_le le_rfl (backDiff w n / M.step n)
      ((backDiff w n / M.step n - backDiff w (n - 1) / M.step (n - 1)) /
        (M.step (n - 1) + M.step n))
      (fun s ↦ by rw [quadLagrangePoly_deriv_eval' M w hn1_le s, hsucc]; ring), Nat.sub_self]
    have hrat := M.ratio_of_two_le hn
    have h1r : 1 + M.step n / M.step (n - 1) ≠ 0 := hrat ▸ (M.one_add_ratio_pos n).ne'
    have hsn_ne := M.step_ne_zero hn_le; have hsn1_ne := M.step_ne_zero hn1_le
    have hsum_ne := (add_pos (M.step_pos hn1_le) (M.step_pos hn_le)).ne'
    rw [hrat]; field_simp [hsn_ne, hsn1_ne, hsum_ne, h1r]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_add_distrib, hlast,
    show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), Nat.sub_self]; ring

private lemma kernelB_sub_eq_kernelCTilde (M : TemporalMesh N T) (α : ℝ) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    kernelB M α n (n - k) =
      kernelCTilde M α n (n - k) +
        (if k = n then
          splittingTheta α * kernelC M α n 0 + (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0
        else 0) -
        (if k = n - 1 then (M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0 else 0) := by
  rw [kernelB_sub_eq_decomp M α hn hk1 hkn, kernelCTilde_def]
  simp only [show n - k < n by omega, ↓reduceIte, show n - (n - k) = k by omega,
    show n ≠ 1 by omega]
  rcases eq_or_ne k 1 with rfl | hkeq1
  · simp only [↓reduceIte, Nat.not_ofNat_le_one, show 1 ≤ n - 1 by omega,
      show (1 : ℕ) ≠ n by omega]
    split_ifs <;> ring
  · rcases eq_or_ne k n with rfl | hkeqn
    · simp only [hkeq1, ↓reduceIte, hn, show ¬ k ≤ k - 1 by omega, show k ≠ k - 1 by omega,
        Nat.sub_self, zero_add]; ring
    · simp only [hkeq1, hkeqn, ↓reduceIte, show 2 ≤ k by omega, show k ≤ n - 1 by omega]

/-- Novel $\theta$-weighted decomposition of the discrete L2 Caputo operator at $n = 1$. -/
theorem discreteCaputoL2_one_eq_splitting {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TemporalMesh N T) (α : ℝ) (w : ℕ → E) :
    discreteCaputoL2 M α w 1 =
      (splittingTheta α * kernelC M α 1 0) • backDiff w 1 +
        kernelCTilde M α 1 0 • backDiff w 1 := by
  rw [discreteCaputoL2_one_apply, kernelCTilde_def]
  simp only [Nat.zero_lt_one, ↓reduceIte, ← add_smul]; congr 1; ring

/-- Scalar specialization of `discreteCaputoL2_one_eq_splitting`. -/
theorem discreteCaputoL2_one_real_eq_splitting (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) :
    discreteCaputoL2 M α w 1 =
      (splittingTheta α * kernelC M α 1 0) * backDiff w 1 +
        kernelCTilde M α 1 0 * backDiff w 1 := by
  simpa [smul_eq_mul] using discreteCaputoL2_one_eq_splitting M α w

/-- Novel $\theta$-weighted step-ratio decomposition of the discrete L2 Caputo operator for
$n \ge 2$ on any real module. -/
theorem discreteCaputoL2_eq_splitting {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TemporalMesh N T) (α : ℝ) (w : ℕ → E) {n : ℕ} (hn : 2 ≤ n) :
    discreteCaputoL2 M α w n =
      (splittingTheta α * kernelC M α n 0 +
          (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0) • backDiff w n -
        ((M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0) • backDiff w (n - 1) +
        ∑ k ∈ Finset.Icc 1 n, kernelCTilde M α n (n - k) • backDiff w k := by
  rw [discreteCaputoL2_def]
  have hcongr : ∀ k ∈ Finset.Icc 1 n,
      kernelB M α n (n - k) • backDiff w k =
        kernelCTilde M α n (n - k) • backDiff w k +
          (if k = n then (splittingTheta α * kernelC M α n 0 +
              (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0) • backDiff w k else 0) -
          (if k = n - 1 then
            ((M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0) • backDiff w k else 0) :=
    fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      rw [kernelB_sub_eq_kernelCTilde M α hn hk1 hkn, sub_smul, add_smul]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.Icc 1 n) n, Finset.sum_ite_eq' (Finset.Icc 1 n) (n - 1)]
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hn1_mem : n - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [hn_mem, hn1_mem, ↓reduceIte]; abel

/-- Scalar specialization of `discreteCaputoL2_eq_splitting` for $n \ge 2$. -/
theorem discreteCaputoL2_real_eq_splitting (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    discreteCaputoL2 M α w n =
      (splittingTheta α * kernelC M α n 0 +
          (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0) * backDiff w n -
        ((M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0) * backDiff w (n - 1) +
        ∑ k ∈ Finset.Icc 1 n, kernelCTilde M α n (n - k) * backDiff w k := by
  simpa [smul_eq_mul] using discreteCaputoL2_eq_splitting M α w hn

end KernelIdentities

end Papers.arxiv_2508_17178
