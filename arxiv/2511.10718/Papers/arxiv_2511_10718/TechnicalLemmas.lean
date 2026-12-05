module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EllipticalPotential
public import Papers.arxiv_2511_10718.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.MeanInequalities

/-!
# Technical Summation Lemma and Simultaneous-Move Elliptical Potential Bounds

Formalization of Appendix D of Bracale, Banerjee, Shi, and Sun (`arXiv:2511.10718v1`):

1. **Discounted convolution summation bound (Lemma D.1)**:
   `discounted_conv_sq_sum_le`.
2. **Design matrix and weighted inverse-matrix norm API**:
   `designMatrix_eq_ridgeDesignPrecision`, `designMatrix_isSymm`, `designMatrix_posDef`,
   `invMatNorm_nonneg`, `invMatNorm_zero`, `invMatNorm_smul`, `invMatNorm_sq`,
   `invMatNorm_triangle`, `invMatNorm_le_of_posDef_sub`, `invMatNorm_designMatrix_le_euclNorm`,
   `invMatNorm_designMatrix_single_le`.
3. **Simultaneous-move elliptical potential bounds and counterexample (Lemma D.2)**:
   `invMatNorm_designMatrix_update_le`, `invMatNorm_designMatrix_sum_le`,
   `elliptical_potential_simultaneous_unconditional`,
   `elliptical_potential_simultaneous_of_variation`, and
   `exists_elliptical_lemma_literal_counterexample`.

## Main declarations

- `Papers.arxiv_2511_10718.discounted_conv_sq_sum_le`
- `Papers.arxiv_2511_10718.designMatrix_eq_ridgeDesignPrecision`,
  `Papers.arxiv_2511_10718.designMatrix_isSymm`, `Papers.arxiv_2511_10718.designMatrix_posDef`
- `Papers.arxiv_2511_10718.invMatNorm_nonneg`, `Papers.arxiv_2511_10718.invMatNorm_zero`,
  `Papers.arxiv_2511_10718.invMatNorm_smul`, `Papers.arxiv_2511_10718.invMatNorm_sq`,
  `Papers.arxiv_2511_10718.invMatNorm_triangle`,
  `Papers.arxiv_2511_10718.invMatNorm_le_of_posDef_sub`,
  `Papers.arxiv_2511_10718.invMatNorm_designMatrix_le_euclNorm`,
  `Papers.arxiv_2511_10718.invMatNorm_designMatrix_single_le`
- `Papers.arxiv_2511_10718.invMatNorm_designMatrix_update_le`,
  `Papers.arxiv_2511_10718.invMatNorm_designMatrix_sum_le`,
  `Papers.arxiv_2511_10718.elliptical_potential_simultaneous_unconditional`,
  `Papers.arxiv_2511_10718.elliptical_potential_simultaneous_of_variation`,
  `Papers.arxiv_2511_10718.exists_elliptical_lemma_literal_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2511.10718v1`):
  - Lemma D.1 (`\label{lemma:tecnincal_summation}`, lines 851-857, 926-966).
  - Lemma D.2 (`\label{lemma:Elliptical-Lemma}`, lines 898-902, 968-1017).

## Formalization Notes

Line 984 of `main.tex` claims
$|p_j^{(t+1)}| \sqrt{[V_j^{(t),-1}]_{jj}} \le \lVert \mathbf{p}^{(t+1)} \rVert_{V_j^{(t),-1}}$,
which fails for non-diagonal positive definite $V_j^{(t),-1}$; on alternating trajectories
$\mathbf{p}^{(2k)} = (1, 1)^\top, \mathbf{p}^{(2k+1)} = (0, 0)^\top$ the double sum grows as
$\Omega(T)$ rather than $O(N^{3/2} \sqrt{T \log(T / (N \lambda) + 1)})$.
See `README.md#formalization-notes`.
-/

public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2511_10718

/-! ### 1. Discounted convolution summation bound (Lemma D.1) -/

section SummationLemma

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [geom_sum_eq hq1.ne, div_le_iff_of_neg (sub_neg.mpr hq1)]
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hprod : 1 / (1 - q) * (q - 1) = -1 := by field_simp; ring
  linarith

private lemma discounted_conv_sq_step (a : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℕ) :
    (∑ j ∈ Finset.range t, q ^ j * a (t - j - 1)) ^ 2 ≤
      (1 / (1 - q)) * ∑ j ∈ Finset.range t, q ^ j * a (t - j - 1) ^ 2 := by
  set r := Real.sqrt q
  have hr_sq : ∀ j : ℕ, (r ^ j) ^ 2 = q ^ j := fun j ↦ by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq0]
  rw [Finset.sum_congr rfl fun j _ ↦ show q ^ j * a (t - j - 1) =
    r ^ j * (r ^ j * a (t - j - 1)) by rw [← mul_assoc, ← sq, hr_sq]]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun j ↦ r ^ j) (fun j ↦ r ^ j * a (t - j - 1))
  have h1 : ∑ j ∈ Finset.range t, (r ^ j) ^ 2 ≤ 1 / (1 - q) := by
    simp_rw [hr_sq]; exact geom_sum_le_inv_one_sub hq0 hq1 t
  have h2 : ∑ j ∈ Finset.range t, (r ^ j * a (t - j - 1)) ^ 2 =
      ∑ j ∈ Finset.range t, q ^ j * a (t - j - 1) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, hr_sq]
  rw [h2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h1
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hq0 j) (sq_nonneg _)))

private lemma sum_Icc_shifted_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k T : ℕ) :
    ∑ t ∈ Finset.Icc (k + 1) T, q ^ (t - 1 - k) ≤ 1 / (1 - q) := by
  have hcard : Order.succ T - (k + 1) = T - k := by rw [Order.succ_eq_add_one]; omega
  have hexp : ∀ m : ℕ, k + 1 + m - 1 - k = m := fun m ↦ by omega
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, hcard]
  simp_rw [hexp]
  exact geom_sum_le_inv_one_sub hq0 hq1 (T - k)

/-- **Lemma D.1**: for any real sequence $(a_k)_{k \ge 0}$,
$0 \le q < 1$, and horizon $T \ge 0$,
$\sum_{t=1}^T \bigl(\sum_{j=0}^{t-1} q^j a_{t-j-1}\bigr)^2 \le \frac{1}{(1-q)^2} \sum_{k=0}^{T-1}
a_k^2$. -/
theorem discounted_conv_sq_sum_le (a : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (∑ j ∈ Finset.range t, q ^ j * a (t - j - 1)) ^ 2 ≤
      (1 / (1 - q) ^ 2) * ∑ k ∈ Finset.range T, a k ^ 2 := by
  have h1q_nn : 0 ≤ 1 / (1 - q) := one_div_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hstep : ∑ t ∈ Finset.Icc 1 T, (∑ j ∈ Finset.range t, q ^ j * a (t - j - 1)) ^ 2 ≤
      (1 / (1 - q)) * ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range t, q ^ j * a (t - j - 1) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ discounted_conv_sq_step a hq0 hq1 t
  have hswap : ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range t, q ^ j * a (t - j - 1) ^ 2 =
      ∑ k ∈ Finset.range T, a k ^ 2 * ∑ t ∈ Finset.Icc (k + 1) T, q ^ (t - 1 - k) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 - x.2 - 1, x.1⟩) (fun y ↦ ⟨y.2, y.2 - 1 - y.1⟩)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp) (heq_of_eq (by dsimp; omega))
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      have hj : x.1 - 1 - (x.1 - x.2 - 1) = x.2 := by omega
      rw [hj, mul_comm]
  have hinner : ∑ k ∈ Finset.range T, a k ^ 2 * ∑ t ∈ Finset.Icc (k + 1) T, q ^ (t - 1 - k) ≤
      (1 / (1 - q)) * ∑ k ∈ Finset.range T, a k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (1 / (1 - q))]
    exact mul_le_mul_of_nonneg_left (sum_Icc_shifted_geom_le hq0 hq1 k T) (sq_nonneg _)
  calc ∑ t ∈ Finset.Icc 1 T, (∑ j ∈ Finset.range t, q ^ j * a (t - j - 1)) ^ 2
      ≤ (1 / (1 - q)) *
          ∑ k ∈ Finset.range T, a k ^ 2 * ∑ t ∈ Finset.Icc (k + 1) T, q ^ (t - 1 - k) := by
        rw [← hswap]; exact hstep
    _ ≤ (1 / (1 - q)) * ((1 / (1 - q)) * ∑ k ∈ Finset.range T, a k ^ 2) :=
        mul_le_mul_of_nonneg_left hinner h1q_nn
    _ = (1 / (1 - q) ^ 2) * ∑ k ∈ Finset.range T, a k ^ 2 := by
        rw [← mul_assoc]; congr 1; rw [one_div, one_div, ← sq, inv_pow]

end SummationLemma

/-! ### 2. Design matrix and weighted inverse-matrix norm properties -/

section WeightedNormAPI

variable {N : ℕ}

/-- Identification of `designMatrix p lam cMu t` with
`ProbabilityTheory.ridgeDesignPrecision (lam / cMu) 1 (fun s ↦ toEucl (p (s + 1))) t`. -/
theorem designMatrix_eq_ridgeDesignPrecision (p : ℕ → (Fin N → ℝ)) (lam cMu : ℝ) (t : ℕ) :
    designMatrix p lam cMu t =
      ProbabilityTheory.ridgeDesignPrecision (lam / cMu) 1 (fun s ↦ toEucl (p (s + 1))) t := by
  rw [designMatrix_def, ProbabilityTheory.ridgeDesignPrecision_def, add_comm]
  congr 1
  have hcard : Order.succ t - 1 = t := by simp [Order.succ_eq_add_one]
  simp only [inv_one, one_pow, one_smul]
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, hcard]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec : (toEucl (p (s + 1))).ofLp = p (s + 1) := by ext i; exact toEucl_apply (p (s + 1)) i
  rw [hvec, Nat.add_comm 1 s]

/-- Symmetry of the design matrix $V_i^{(t)}$. -/
theorem designMatrix_isSymm (p : ℕ → (Fin N → ℝ)) (lam cMu : ℝ) (t : ℕ) :
    (designMatrix p lam cMu t).IsSymm := by
  rw [designMatrix_eq_ridgeDesignPrecision]
  exact ProbabilityTheory.ridgeDesignPrecision_isSymm _ _ _ _

/-- Positive definiteness of $V_i^{(t)}$ whenever $\lambda > 0$ and $c_{\mu_i} > 0$. -/
theorem designMatrix_posDef (p : ℕ → (Fin N → ℝ)) {lam cMu : ℝ} (hlam : 0 < lam)
    (hcMu : 0 < cMu) (t : ℕ) :
    (designMatrix p lam cMu t).PosDef := by
  rw [designMatrix_eq_ridgeDesignPrecision]
  exact ProbabilityTheory.ridgeDesignPrecision_posDef (div_pos hlam hcMu) 1 _ t

/-- Nonnegativity of $\lVert v \rVert_{V^{-1}} = \sqrt{v^\top V^{-1} v}$. -/
theorem invMatNorm_nonneg (V : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : 0 ≤ invMatNorm V v := by
  rw [invMatNorm_def]; exact Real.sqrt_nonneg _

/-- Zero-vector evaluation $\lVert 0 \rVert_{V^{-1}} = 0$. -/
@[simp]
theorem invMatNorm_zero (V : Matrix (Fin N) (Fin N) ℝ) : invMatNorm V 0 = 0 := by
  simp [invMatNorm_def]

/-- Absolute homogeneity $\lVert c v \rVert_{V^{-1}} = |c| \lVert v \rVert_{V^{-1}}$. -/
theorem invMatNorm_smul (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : Fin N → ℝ) :
    invMatNorm V (c • v) = |c| * invMatNorm V v := by
  rw [invMatNorm_def, invMatNorm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Squared weighted norm identity $\lVert v \rVert_{V^{-1}}^2 = v^\top V^{-1} v$ when $V \succ 0$.
-/
theorem invMatNorm_sq {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (v : Fin N → ℝ) :
    invMatNorm V v ^ 2 = v ⬝ᵥ V⁻¹.mulVec v := by
  rw [invMatNorm_def]
  exact Real.sq_sqrt (by simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg v)

private lemma posDef_inv_dot_symm {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (u v : Fin N → ℝ) : u ⬝ᵥ V⁻¹.mulVec v = v ⬝ᵥ V⁻¹.mulVec u := by
  have hsymm : V⁻¹ᵀ = V⁻¹ := by simpa [Matrix.IsHermitian] using hV.inv.isHermitian
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm]

private lemma posDef_inv_cauchy_schwarz_sq {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (u v : Fin N → ℝ) :
    (u ⬝ᵥ V⁻¹.mulVec v) ^ 2 ≤ (u ⬝ᵥ V⁻¹.mulVec u) * (v ⬝ᵥ V⁻¹.mulVec v) := by
  set a := u ⬝ᵥ V⁻¹.mulVec u; set b := u ⬝ᵥ V⁻¹.mulVec v; set c := v ⬝ᵥ V⁻¹.mulVec v
  have ha : 0 ≤ a := by simpa [a] using hV.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hc : 0 ≤ c := by simpa [c] using hV.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn : 0 ≤ (u + t • v) ⬝ᵥ V⁻¹.mulVec (u + t • v) := by
      simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg (u + t • v)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      posDef_inv_dot_symm hV v u] at hnn
    linarith
  by_cases hc0 : c = 0
  · rw [hc0] at hquad ⊢; by_contra hb0
    have hb_ne : b ≠ 0 := fun h ↦ hb0 (by simp [h])
    have hneg := hquad (-(a + 1) / (2 * b))
    have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp; ring
    linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hmin := hquad (-b / c)
    have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- **Triangle inequality** $\lVert u + v \rVert_{V^{-1}} \le \lVert u \rVert_{V^{-1}} +
\lVert v \rVert_{V^{-1}}$ for any positive definite matrix $V$. -/
theorem invMatNorm_triangle {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (u v : Fin N → ℝ) : invMatNorm V (u + v) ≤ invMatNorm V u + invMatNorm V v := by
  have hu := invMatNorm_nonneg V u; have hv := invMatNorm_nonneg V v
  have huv := invMatNorm_nonneg V (u + v)
  have hu_nn : 0 ≤ u ⬝ᵥ V⁻¹.mulVec u := by
    simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hdot_le : u ⬝ᵥ V⁻¹.mulVec v ≤ invMatNorm V u * invMatNorm V v :=
    (Real.le_sqrt_of_sq_le le_rfl).trans
      ((Real.sqrt_le_sqrt (posDef_inv_cauchy_schwarz_sq hV u v)).trans_eq
        (by rw [Real.sqrt_mul hu_nn, invMatNorm_def, invMatNorm_def]))
  have hsq : invMatNorm V (u + v) ^ 2 ≤ (invMatNorm V u + invMatNorm V v) ^ 2 := by
    rw [invMatNorm_sq hV, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      posDef_inv_dot_symm hV v u, ← invMatNorm_sq hV u, ← invMatNorm_sq hV v]
    nlinarith
  nlinarith

/-- **Loewner antitonicity** of $\lVert \cdot \rVert_{V^{-1}}$: if $A \succ 0$ and
$B - A \succeq 0$, then $\lVert v \rVert_{B^{-1}} \le \lVert v \rVert_{A^{-1}}$. -/
theorem invMatNorm_le_of_posDef_sub {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (hBA : (B - A).PosSemidef) (v : Fin N → ℝ) : invMatNorm B v ≤ invMatNorm A v := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hBA
  have h1 : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    rw [← neg_sub B⁻¹ A⁻¹, Matrix.inv_sub_inv_eq_inv_mul_sub_mul_inv hA.isUnit hB.isUnit,
      ← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
  have h2 : A⁻¹ = B⁻¹ + B⁻¹ * (B - A) * A⁻¹ := by rw [← h1, add_sub_cancel]
  have hsymm_eq : A⁻¹ * (B - A) * B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    have hneg : -(B⁻¹ - A⁻¹) = A⁻¹ * (B - A) * B⁻¹ := by
      rw [Matrix.inv_sub_inv_eq_inv_mul_sub_mul_inv' hA.isUnit hB.isUnit,
        ← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
    rw [← hneg, neg_sub, h1]
  have hdiff : A⁻¹ - B⁻¹ =
      B⁻¹ᴴ * (B - A) * B⁻¹ + ((B - A) * B⁻¹)ᴴ * A⁻¹ * ((B - A) * B⁻¹) := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * (B⁻¹ + B⁻¹ * (B - A) * A⁻¹) := by
          rw [h1]; conv_lhs => rw [h2]
      _ = B⁻¹ * (B - A) * B⁻¹ + B⁻¹ * (B - A) * A⁻¹ * (B - A) * B⁻¹ := by
          rw [Matrix.mul_add]; congr 1
          calc B⁻¹ * (B - A) * (B⁻¹ * (B - A) * A⁻¹)
              = B⁻¹ * (B - A) * (A⁻¹ * (B - A) * B⁻¹) := by rw [hsymm_eq]
            _ = B⁻¹ * (B - A) * A⁻¹ * (B - A) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ᴴ * (B - A) * B⁻¹ + ((B - A) * B⁻¹)ᴴ * A⁻¹ * ((B - A) * B⁻¹) := by
          rw [Matrix.conjTranspose_mul, hB.inv.isHermitian, hBA.isHermitian]
          simp only [Matrix.mul_assoc]
  have hpsd : (A⁻¹ - B⁻¹).PosSemidef := by
    rw [hdiff]; exact (hBA.conjTranspose_mul_mul_same B⁻¹).add
      (hA.inv.posSemidef.conjTranspose_mul_mul_same ((B - A) * B⁻¹))
  have hquad : v ⬝ᵥ B⁻¹.mulVec v ≤ v ⬝ᵥ A⁻¹.mulVec v := by
    have hnn : 0 ≤ v ⬝ᵥ (A⁻¹ - B⁻¹).mulVec v := by
      simpa using hpsd.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn; linarith
  rw [invMatNorm_def, invMatNorm_def]; exact Real.sqrt_le_sqrt hquad

private lemma euclNorm_sq_eq_dotProduct (v : Fin N → ℝ) : euclNorm v ^ 2 = v ⬝ᵥ v := by
  rw [euclNorm_def, PiLp.norm_sq_eq_of_L2]; simp [toEucl_apply, dotProduct, sq]

private lemma invMatNorm_smul_one {c : ℝ} (hc : 0 < c) (v : Fin N → ℝ) :
    invMatNorm (c • (1 : Matrix (Fin N) (Fin N) ℝ)) v = Real.sqrt c⁻¹ * euclNorm v := by
  have hinv : (c • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul])
  rw [invMatNorm_def, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← euclNorm_sq_eq_dotProduct, Real.sqrt_mul (inv_nonneg.mpr hc.le),
    Real.sqrt_sq (by rw [euclNorm_def]; exact norm_nonneg _)]

/-- Euclidean upper bound $\lVert v \rVert_{V_i^{(t),-1}} \le \sqrt{c_{\mu_i} / \lambda}
\lVert v \rVert_2$. -/
theorem invMatNorm_designMatrix_le_euclNorm (p : ℕ → (Fin N → ℝ)) {lam cMu : ℝ}
    (hlam : 0 < lam) (hcMu : 0 < cMu) (t : ℕ) (v : Fin N → ℝ) :
    invMatNorm (designMatrix p lam cMu t) v ≤ Real.sqrt (cMu / lam) * euclNorm v := by
  have hreg_pos : 0 < lam / cMu := div_pos hlam hcMu
  have hBA :
      (designMatrix p lam cMu t - (lam / cMu) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
    rw [designMatrix_def, add_sub_cancel_right]
    refine Finset.sum_induction _ (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.PosSemidef)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun s _ ↦ ?_
    simpa using Matrix.posSemidef_vecMulVec_self_star (p s)
  exact (invMatNorm_le_of_posDef_sub (Matrix.PosDef.one.smul hreg_pos) hBA v).trans_eq
    (by rw [invMatNorm_smul_one hreg_pos, inv_div])

/-- Coordinate-basis bound $\lVert x \mathbf{e}_j \rVert_{V_i^{(t),-1}} \le |x|
\sqrt{c_{\mu_i} / \lambda}$. -/
theorem invMatNorm_designMatrix_single_le (p : ℕ → (Fin N → ℝ)) {lam cMu : ℝ}
    (hlam : 0 < lam) (hcMu : 0 < cMu) (t : ℕ) (j : Fin N) (x : ℝ) :
    invMatNorm (designMatrix p lam cMu t) (Pi.single j x) ≤ |x| * Real.sqrt (cMu / lam) := by
  have heucl : euclNorm (Pi.single j x) = |x| := by
    have hsq : euclNorm (Pi.single j x) ^ 2 = x ^ 2 := by
      rw [euclNorm_sq_eq_dotProduct, dotProduct]; simp [Pi.single_apply, sq]
    have hnn : 0 ≤ euclNorm (Pi.single j x) := by rw [euclNorm_def]; exact norm_nonneg _
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
  exact (invMatNorm_designMatrix_le_euclNorm p hlam hcMu t (Pi.single j x)).trans_eq
    (by rw [heucl, mul_comm])

end WeightedNormAPI

/-! ### 3. Simultaneous-move elliptical potential bounds and counterexample (Lemma D.2) -/

section SimultaneousElliptical

variable {N : ℕ}

/-- Single-round unilateral deviation decomposition:
$\lVert (p_j^{(t+1)}, \mathbf{p}_{-j}^{(t)}) \rVert_{V_j^{(t),-1}} \le
\lVert \mathbf{p}^{(t)} \rVert_{V_j^{(t),-1}} + |p_j^{(t+1)} - p_j^{(t)}|
\sqrt{c_{\mu_j} / \lambda}$. -/
theorem invMatNorm_designMatrix_update_le (p : ℕ → (Fin N → ℝ)) {lam : ℝ} (hlam : 0 < lam)
    {cMu : Fin N → ℝ} (hcMu : ∀ j, 0 < cMu j) (t : ℕ) (j : Fin N) :
    invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) ≤
      invMatNorm (designMatrix p lam (cMu j) t) (p t) +
        |p (t + 1) j - p t j| * Real.sqrt (cMu j / lam) := by
  have hdecomp :
      Function.update (p t) j (p (t + 1) j) = p t + Pi.single j (p (t + 1) j - p t j) := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdecomp]
  exact (invMatNorm_triangle (designMatrix_posDef p hlam (hcMu j) t) _ _).trans
    (add_le_add_right (invMatNorm_designMatrix_single_le p hlam (hcMu j) t j _) _)

private lemma one_add_mul_add_mul_sq_le_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hcube : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * (x ^ 2 * x) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have hsub : 0 ≤ (k : ℝ) - 1 := by linarith
        positivity
    simp only [Nat.cast_add, Nat.cast_one]; rw [pow_succ (1 + x) k]
    linarith [show (1 + (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2) * (1 + x) =
      1 + ((k : ℝ) + 1) * x + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * x ^ 2 +
        (k : ℝ) * ((k : ℝ) - 1) / 2 * (x ^ 2 * x) by ring]

private lemma log_zero_step_le_two_mul_log_total {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) :
    2 * Real.log (1 + u) + (N : ℝ) * Real.log (1 + ((T - 1 : ℕ) : ℝ) * u / (N : ℝ)) ≤
      2 * (N : ℝ) * Real.log (1 + (T : ℝ) * u / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1u_pos : 0 < 1 + u := by linarith
  have h1T_pos : 0 < 1 + (T : ℝ) * u / (N : ℝ) := by positivity
  have h1Tm_pos : 0 < 1 + ((T - 1 : ℕ) : ℝ) * u / (N : ℝ) := by positivity
  have hpow : (1 + u) ^ 2 * (1 + ((T - 1 : ℕ) : ℝ) * u / (N : ℝ)) ^ N ≤
      (1 + (T : ℝ) * u / (N : ℝ)) ^ (2 * N) := by
    by_cases hN1 : N = 1
    · subst hN1; simp only [Nat.cast_one, div_one, pow_one, mul_one]
      rcases eq_or_lt_of_le hT with rfl | hT2
      · simp
      · have hTm_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simpa using Nat.cast_sub hT
        have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        have hTm1_nn : 0 ≤ (T : ℝ) - 1 := by linarith
        have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
        have hnonneg : 0 ≤ ((T : ℝ) - 1) * u * (1 - u ^ 2) + ((T : ℝ) - 1) ^ 2 * u ^ 2 := by
          positivity
        rw [hTm_cast]; linarith [show (1 + (T : ℝ) * u) ^ 2 -
          (1 + u) ^ 2 * (1 + ((T : ℝ) - 1) * u) =
            ((T : ℝ) - 1) * u * (1 - u ^ 2) + ((T : ℝ) - 1) ^ 2 * u ^ 2 by ring]
    · have hN2 : 2 ≤ N := by omega
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hTm_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simpa using Nat.cast_sub hT
      set a := u / (N : ℝ)
      have ha0 : 0 ≤ a := div_nonneg hu0 hN_pos.le
      have hNa : (N : ℝ) * a = u := mul_div_cancel₀ u hN_pos.ne'
      have hT1_pos : 0 < (T : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg T) zero_lt_one
      have hquad_split :
          (1 + ((T - 1 : ℕ) : ℝ) * a) * (1 + ((T : ℝ) + 1) * a) ≤ (1 + (T : ℝ) * a) ^ 2 := by
        rw [hTm_cast]; nlinarith [sq_nonneg a]
      have hpow1 : (1 + ((T : ℝ) + 1) * a) ^ N * (1 + ((T - 1 : ℕ) : ℝ) * a) ^ N ≤
          (1 + (T : ℝ) * a) ^ (2 * N) := by
        rw [mul_comm, ← mul_pow, pow_mul]
        exact pow_le_pow_left₀
          (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) ha0))
            (add_nonneg zero_le_one (mul_nonneg hT1_pos.le ha0))) hquad_split N
      have hbern : (1 + u) ^ 2 ≤ (1 + ((T : ℝ) + 1) * a) ^ N := by
        have hbin := one_add_mul_add_mul_sq_le_pow_nat (mul_nonneg hT1_pos.le ha0) N
        have hfrac : (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hTsq : (4 : ℝ) ≤ ((T : ℝ) + 1) ^ 2 := by nlinarith
        have h1 : (1 : ℝ) ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) * ((T : ℝ) + 1) ^ 2 := by nlinarith
        have hNa_sq : (N : ℝ) ^ 2 * a ^ 2 = u ^ 2 := by
          calc (N : ℝ) ^ 2 * a ^ 2 = ((N : ℝ) * a) ^ 2 := by ring
            _ = u ^ 2 := by rw [hNa]
        have heq : ((N : ℝ) * ((N : ℝ) - 1) / 2) * (((T : ℝ) + 1) * a) ^ 2 =
            (((N : ℝ) - 1) / (2 * (N : ℝ)) * ((T : ℝ) + 1) ^ 2) * u ^ 2 := by
          rw [← hNa_sq]; field_simp
        have hquad_term : u ^ 2 ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * (((T : ℝ) + 1) * a) ^ 2 := by
          rw [heq]; nlinarith [sq_nonneg u, h1]
        have hlin_term : 2 * u ≤ (N : ℝ) * (((T : ℝ) + 1) * a) := by
          have h1' : 2 * u ≤ ((T : ℝ) + 1) * u := by nlinarith
          have h2 : ((T : ℝ) + 1) * u = (N : ℝ) * (((T : ℝ) + 1) * a) := by
            calc ((T : ℝ) + 1) * u = ((T : ℝ) + 1) * ((N : ℝ) * a) := by rw [hNa]
              _ = (N : ℝ) * (((T : ℝ) + 1) * a) := by ring
          linarith
        nlinarith
      exact (mul_le_mul_of_nonneg_right hbern (pow_nonneg h1Tm_pos.le N)).trans
        (by simpa only [a, mul_div_assoc] using hpow1)
  have hlog := Real.log_le_log (mul_pos (pow_pos h1u_pos 2) (pow_pos h1Tm_pos N)) hpow
  rw [Real.log_mul (pow_pos h1u_pos 2).ne' (pow_pos h1Tm_pos N).ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  linarith

private lemma dotProduct_vecMulVec_mulVec (u a b : Fin N → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec a b).mulVec u = (u ⬝ᵥ a) * (b ⬝ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm]
  rw [Finset.sum_comm]

private lemma invMatNorm_designMatrix_sq_sum_le (p : ℕ → (Fin N → ℝ)) {lam cMu bP : ℝ}
    (hlam : 0 < lam) (hcMu : 0 < cMu) (hN : 0 < N)
    (hp : ∀ t, euclNorm (p t) ≤ bP) (hreg : cMu * bP ^ 2 ≤ lam) (T : ℕ) :
    ∑ t ∈ Finset.range T, invMatNorm (designMatrix p lam cMu t) (p t) ^ 2 ≤
      2 * (N : ℝ) * Real.log (1 + cMu * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
    have hbP_nn : 0 ≤ bP :=
      (by rw [euclNorm_def]; exact norm_nonneg _ : 0 ≤ euclNorm (p 0)).trans (hp 0)
    have hreg_pos : 0 < lam / cMu := div_pos hlam hcMu
    set u0 := cMu * bP ^ 2 / lam
    have hu0_nn : 0 ≤ u0 := by positivity
    have hu0_le1 : u0 ≤ 1 := (div_le_one hlam).mpr hreg
    set x : ℕ → EuclideanSpace ℝ (Fin N) := fun s ↦ toEucl (p (s + 1))
    have hx_norm : ∀ s < T - 1, ‖x s‖ ≤ bP := fun s _ ↦ by
      simpa only [x, ← euclNorm_def] using hp (s + 1)
    have ht0 : invMatNorm (designMatrix p lam cMu 0) (p 0) ^ 2 ≤ 2 * Real.log (1 + u0) := by
      have h0 := (invMatNorm_designMatrix_le_euclNorm p hlam hcMu 0 (p 0)).trans
        (mul_le_mul_of_nonneg_left (hp 0) (Real.sqrt_nonneg _))
      have hsq : invMatNorm (designMatrix p lam cMu 0) (p 0) ^ 2 ≤ u0 :=
        (pow_le_pow_left₀ (invMatNorm_nonneg _ _) h0 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (div_nonneg hcMu.le hlam.le)]; simp only [u0]; ring)
      have hmin := ProbabilityTheory.min_one_le_two_mul_log_one_add hu0_nn
      rw [min_eq_right hu0_le1] at hmin; exact hsq.trans hmin
    have hsucc_sum : ∑ s ∈ Finset.range (T - 1),
        invMatNorm (designMatrix p lam cMu (s + 1)) (p (s + 1)) ^ 2 ≤
        (N : ℝ) * Real.log (1 + ((T - 1 : ℕ) : ℝ) * u0 / (N : ℝ)) := by
      have hdet_bound := ProbabilityTheory.log_det_ridgeDesignPrecision_le hreg_pos one_pos hx_norm
      rw [ProbabilityTheory.ellipticalInformationGain_def] at hdet_bound
      have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
      have harg_eq : ((T - 1 : ℕ) : ℝ) * bP ^ 2 / (lam / cMu * 1 ^ 2 * (N : ℝ)) =
          ((T - 1 : ℕ) : ℝ) * u0 / (N : ℝ) := by simp only [u0]; field_simp
      rw [hcard, harg_eq, Real.log_div
          (ProbabilityTheory.det_ridgeDesignPrecision_pos hreg_pos 1 x (T - 1)).ne'
          (ProbabilityTheory.det_ridgeDesignPrecision_pos hreg_pos 1 x 0).ne',
        ← Finset.sum_range_sub
          (fun s ↦ Real.log (ProbabilityTheory.ridgeDesignPrecision (lam / cMu) 1 x s).det)
          (T - 1)] at hdet_bound
      refine (Finset.sum_le_sum fun s _ ↦ ?_).trans hdet_bound
      set z := ProbabilityTheory.ellipticalVariance (lam / cMu) 1 x s (x s)
      have hz_nn : 0 ≤ z := ProbabilityTheory.ellipticalVariance_nonneg hreg_pos 1 x s (x s)
      have h1z : 0 < 1 + z := by linarith
      rw [ProbabilityTheory.det_ridgeDesignPrecision_succ hreg_pos 1 x s,
        Real.log_mul (ProbabilityTheory.det_ridgeDesignPrecision_pos hreg_pos 1 x s).ne'
          (by simpa [z] using h1z.ne'), one_pow, div_one]
      have hsm : invMatNorm (designMatrix p lam cMu (s + 1)) (p (s + 1)) ^ 2 ≤ z / (1 + z) := by
        set V := ProbabilityTheory.ridgeDesignPrecision (lam / cMu) 1 x s; set u := p (s + 1)
        have hV : V.PosDef := ProbabilityTheory.ridgeDesignPrecision_posDef hreg_pos 1 x s
        have hvec : (x s).ofLp = u := by ext i; exact toEucl_apply u i
        have hVsucc : designMatrix p lam cMu (s + 1) = V + Matrix.vecMulVec u u := by
          rw [designMatrix_eq_ridgeDesignPrecision, ProbabilityTheory.ridgeDesignPrecision_succ]
          simp [V, x, hvec]
        have hd : 1 + u ⬝ᵥ V⁻¹.mulVec u ≠ 0 := by
          have hnn : 0 ≤ u ⬝ᵥ V⁻¹.mulVec u := by
            simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg u
          linarith
        have hz_eq : z = u ⬝ᵥ V⁻¹.mulVec u := by
          rw [show z = ProbabilityTheory.ellipticalVariance (lam / cMu) 1 x s (x s) from rfl,
            ProbabilityTheory.ellipticalVariance_def, hvec]
        rw [invMatNorm_sq (designMatrix_posDef p hlam hcMu (s + 1)), hVsucc,
          Matrix.sherman_morrison_inv hV.isUnit hd, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec,
          (Matrix.dotProduct_mulVec u V⁻¹ u).symm, ← hz_eq]
        have heq_div : z - (1 + z)⁻¹ * (z * z) = z / (1 + z) := by field_simp [h1z.ne']; ring
        linarith
      have hdiv_log : z / (1 + z) ≤ Real.log (1 + z) := by
        have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z)
        rw [Real.log_inv] at hlog_inv
        have hfrac : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp [h1z.ne']; ring
        linarith
      linarith [hsm.trans hdiv_log]
    have hsplit_T : ∑ t ∈ Finset.range T, invMatNorm (designMatrix p lam cMu t) (p t) ^ 2 =
        invMatNorm (designMatrix p lam cMu 0) (p 0) ^ 2 +
          ∑ s ∈ Finset.range (T - 1),
            invMatNorm (designMatrix p lam cMu (s + 1)) (p (s + 1)) ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hT1, Finset.sum_range_succ']
      rw [add_comm]
    have harg_tot : (T : ℝ) * u0 / (N : ℝ) = cMu * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam) := by
      simp only [u0]; ring
    rw [hsplit_T, ← harg_tot]
    linarith [log_zero_step_le_two_mul_log_total hu0_nn hu0_le1 hN hT1]

/-- **Baseline elliptical sum bound (`Bound A`, `main.tex:1004-1009`)**: for bounded trajectories
$\lVert \mathbf{p}^{(t)} \rVert_2 \le B_p$ and $c_{\mu_j} B_p^2 \le \lambda$,
$\sum_{t=0}^{T-1} \lVert \mathbf{p}^{(t)} \rVert_{V_j^{(t),-1}} \le
\sqrt{2 T N \log(1 + c_{\mu_j} B_p^2 T / (N \lambda))}$. -/
theorem invMatNorm_designMatrix_sum_le (p : ℕ → (Fin N → ℝ)) {lam cMu bP : ℝ}
    (hlam : 0 < lam) (hcMu : 0 < cMu) (hN : 0 < N)
    (hp : ∀ t, euclNorm (p t) ≤ bP) (hreg : cMu * bP ^ 2 ≤ lam) (T : ℕ) :
    ∑ t ∈ Finset.range T, invMatNorm (designMatrix p lam cMu t) (p t) ≤
      Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMu * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun _ ↦ (1 : ℝ)) (fun t ↦ invMatNorm (designMatrix p lam cMu t) (p t))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq := invMatNorm_designMatrix_sq_sum_le p hlam hcMu hN hp hreg T
  exact Real.le_sqrt_of_sq_le (hcs.trans
    ((mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg T)).trans_eq (by ring)))

/-- **Unconditional simultaneous-move elliptical potential bound**: for any bounded price
trajectory $\lVert \mathbf{p}^{(t)} \rVert_2 \le B_p$ with $c_{\mu_j} B_p^2 \le \lambda$,
$\sum_{t=0}^{T-1} \sum_{j \in [N]} \lVert (p_j^{(t+1)}, \mathbf{p}_{-j}^{(t)})
\rVert_{V_j^{(t),-1}}$ is bounded by the baseline elliptical potential sum plus the cumulative
price-variation term $\sum_{t=0}^{T-1} \sum_{j \in [N]} |p_j^{(t+1)} - p_j^{(t)}|
\sqrt{c_{\mu_j} / \lambda}$. -/
theorem elliptical_potential_simultaneous_unconditional (p : ℕ → (Fin N → ℝ))
    {lam bP : ℝ} (hlam : 0 < lam) {cMu : Fin N → ℝ} (hcMu : ∀ j, 0 < cMu j)
    (hN : 0 < N) (hp : ∀ t, euclNorm (p t) ≤ bP)
    (hreg : ∀ j, cMu j * bP ^ 2 ≤ lam) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ j : Fin N,
      invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) ≤
    (∑ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
      Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)))) +
    ∑ t ∈ Finset.range T, ∑ j : Fin N,
      |p (t + 1) j - p t j| * Real.sqrt (cMu j / lam) := by
  have hdecomp :
      ∑ t ∈ Finset.range T, ∑ j : Fin N,
        invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) ≤
      (∑ t ∈ Finset.range T, ∑ j : Fin N, invMatNorm (designMatrix p lam (cMu j) t) (p t)) +
      ∑ t ∈ Finset.range T, ∑ j : Fin N,
        |p (t + 1) j - p t j| * Real.sqrt (cMu j / lam) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ invMatNorm_designMatrix_update_le p hlam hcMu t j
  have hbase : ∑ t ∈ Finset.range T, ∑ j : Fin N, invMatNorm (designMatrix p lam (cMu j) t) (p t) ≤
      ∑ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ ↦
      invMatNorm_designMatrix_sum_le p hlam (hcMu j) hN hp (hreg j) T
  exact hdecomp.trans (add_le_add_left hbase _)

private lemma log_one_add_mul_le_mul_log_one_add {M u : ℝ} (hM : 1 ≤ M) (hu : 0 ≤ u) :
    Real.log (1 + M * u) ≤ M * Real.log (1 + u) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hgm := Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hM_pos.le)
    (sub_nonneg.mpr ((div_le_one hM_pos).mpr hM)) (by positivity : 0 ≤ 1 + M * u) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, show (1 / M) * (1 + M * u) + (1 - 1 / M) * 1 = 1 + u by
    field_simp; ring] at hgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hgm
  rw [Real.log_rpow (by positivity), one_div, inv_mul_le_iff₀ hM_pos] at hlog
  exact hlog

/-- **Sharp repaired Lemma D.2**:
under cumulative price-variation control $\sum_{t=0}^{T-1} |p_j^{(t+1)} - p_j^{(t)}| \le
c_{\mathrm{var}} \sqrt{T \log(1 + T / (N \lambda))}$,
$\sum_{t=0}^{T-1} \sum_{j \in [N]} \lVert (p_j^{(t+1)}, \mathbf{p}_{-j}^{(t)})
\rVert_{V_j^{(t),-1}} \le (\sqrt{2 \max(1, c_{\max} B_p^2)} + c_{\mathrm{var}}
\sqrt{c_{\max} / \lambda}) N^{3/2} \sqrt{T \log(T / (N \lambda) + 1)}$. -/
theorem elliptical_potential_simultaneous_of_variation (p : ℕ → (Fin N → ℝ))
    {lam bP cMax cVar : ℝ} (hlam : 0 < lam) {cMu : Fin N → ℝ}
    (hcMu : ∀ j, 0 < cMu j) (hcMax : ∀ j, cMu j ≤ cMax) (hN : 0 < N)
    (hp : ∀ t, euclNorm (p t) ≤ bP) (hreg : ∀ j, cMu j * bP ^ 2 ≤ lam)
    (T : ℕ)
    (hvar : ∀ j, ∑ t ∈ Finset.range T, |p (t + 1) j - p t j| ≤
      cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))) :
    ∑ t ∈ Finset.range T, ∑ j : Fin N,
      invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) ≤
    (Real.sqrt (2 * max 1 (cMax * bP ^ 2)) + cVar * Real.sqrt (cMax / lam)) *
      (N : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / ((N : ℝ) * lam) + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let j0 : Fin N := ⟨0, hN⟩
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le (hcMu j0) (hcMax j0)
  set M := max 1 (cMax * bP ^ 2)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  set u := (T : ℝ) / ((N : ℝ) * lam)
  have hu_nn : 0 ≤ u := by positivity
  have hN_rpow : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; norm_num
  have hterm1 : (∑ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
      Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)))) ≤
      Real.sqrt (2 * M) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := by
    have hsingle : ∀ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) ≤
        Real.sqrt (2 * M) * Real.sqrt (N : ℝ) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := fun j ↦ by
      have harg_nn : 0 ≤ cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam) :=
        div_nonneg (mul_nonneg (mul_nonneg (hcMu j).le (sq_nonneg bP)) (Nat.cast_nonneg T))
          (mul_nonneg hN_pos.le hlam.le)
      have h1 : cMu j * bP ^ 2 ≤ M :=
        (mul_le_mul_of_nonneg_right (hcMax j) (sq_nonneg bP)).trans (le_max_right 1 _)
      have harg_le : cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam) ≤ M * u := by
        rw [show cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam) = (cMu j * bP ^ 2) * u by
          simp only [u]; ring]
        exact mul_le_mul_of_nonneg_right h1 hu_nn
      have hlog_le :
          Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) ≤ M * Real.log (u + 1) := by
        rw [add_comm u 1]; exact (Real.log_le_log (by linarith) (by linarith)).trans
          (log_one_add_mul_le_mul_log_one_add hM_ge1 hu_nn)
      have hprod_le : 2 * (T : ℝ) * (N : ℝ) *
          Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) ≤
          (2 * M) * ((N : ℝ) * ((T : ℝ) * Real.log (u + 1))) :=
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
      exact (Real.sqrt_le_sqrt hprod_le).trans_eq
        (by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hN_pos.le, mul_assoc])
    calc (∑ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
          Real.log (1 + cMu j * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam))))
        ≤ ∑ _j : Fin N, Real.sqrt (2 * M) * Real.sqrt (N : ℝ) *
            Real.sqrt ((T : ℝ) * Real.log (u + 1)) := Finset.sum_le_sum fun j _ ↦ hsingle j
      _ = Real.sqrt (2 * M) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← hN_rpow]; ring
  have hvar_nn : 0 ≤ cVar * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := by
    have h0 := hvar j0; rw [add_comm 1 u] at h0
    exact (Finset.sum_nonneg fun t _ ↦ abs_nonneg _).trans h0
  have hterm2_coeff_nn :
      0 ≤ cVar * Real.sqrt (cMax / lam) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := by
    have hprod := mul_nonneg hvar_nn (Real.sqrt_nonneg (cMax / lam))
    linarith [show (cVar * Real.sqrt ((T : ℝ) * Real.log (u + 1))) * Real.sqrt (cMax / lam) =
      cVar * Real.sqrt (cMax / lam) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) by ring]
  have hterm2 :
      (∑ t ∈ Finset.range T, ∑ j : Fin N, |p (t + 1) j - p t j| * Real.sqrt (cMu j / lam)) ≤
        cVar * Real.sqrt (cMax / lam) * (N : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt ((T : ℝ) * Real.log (u + 1)) := by
    have hsingle : ∀ j : Fin N,
        (∑ t ∈ Finset.range T, |p (t + 1) j - p t j|) * Real.sqrt (cMu j / lam) ≤
          cVar * Real.sqrt (cMax / lam) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) := fun j ↦ by
      have hvj := hvar j; rw [add_comm 1 u] at hvj
      exact (mul_le_mul hvj (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hcMax j) hlam.le))
        (Real.sqrt_nonneg _) hvar_nn).trans_eq (by ring)
    have hN_le_rpow : (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← hN_rpow]; exact le_mul_of_one_le_right hN_pos.le (Real.one_le_sqrt.mpr hN_ge1)
    calc ∑ t ∈ Finset.range T, ∑ j : Fin N, |p (t + 1) j - p t j| * Real.sqrt (cMu j / lam)
        = ∑ j : Fin N, (∑ t ∈ Finset.range T, |p (t + 1) j - p t j|) * Real.sqrt (cMu j / lam) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ _j : Fin N, cVar * Real.sqrt (cMax / lam) * Real.sqrt ((T : ℝ) * Real.log (u + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hsingle j
      _ = (N : ℝ) * (cVar * Real.sqrt (cMax / lam) * Real.sqrt ((T : ℝ) * Real.log (u + 1))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ cVar * Real.sqrt (cMax / lam) * (N : ℝ) ^ (3 / 2 : ℝ) *
            Real.sqrt ((T : ℝ) * Real.log (u + 1)) :=
          (mul_le_mul_of_nonneg_right hN_le_rpow hterm2_coeff_nn).trans_eq (by ring)
  exact (elliptical_potential_simultaneous_unconditional p hlam hcMu hN hp hreg T).trans
    ((add_le_add hterm1 hterm2).trans_eq (by ring))

private noncomputable def altPriceTraj (t : ℕ) : Fin 2 → ℝ :=
  if Even t then ![1, 1] else ![0, 0]

private lemma altPriceTraj_designMatrix_inv (t : ℕ) :
    ∃ k : ℕ, (designMatrix altPriceTraj 2 1 t)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((k : ℝ) / (4 * (1 + (k : ℝ)))) • (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  set S := (Finset.Icc 1 t).filter Even
  refine ⟨S.card, ?_⟩
  have hmat : designMatrix altPriceTraj 2 1 t =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (S.card : ℝ) • J := by
    rw [designMatrix_def, add_comm]; norm_num
    have hterm : ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (altPriceTraj s) (altPriceTraj s) =
        ∑ s ∈ Finset.Icc 1 t, if Even s then J else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : Even s <;>
          [simp only [altPriceTraj, hs, ↓reduceIte]; simp only [altPriceTraj, hs, ↓reduceIte]] <;>
          ext i j <;> fin_cases i <;> fin_cases j <;> simp [J, Matrix.vecMulVec_apply]
    rw [hterm, ← Finset.sum_filter, Finset.sum_const]; ext i j; simp [J, S]
  rw [hmat]; refine Matrix.inv_eq_right_inv ?_
  have hJJ : J * J = (2 : ℝ) • J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  have hden : 1 + (S.card : ℝ) ≠ 0 := by positivity
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_mul, smul_eq_mul]; field_simp; ring

private lemma altPriceTraj_step_ge_half (t : ℕ) (j : Fin 2) :
    (1 / 2 : ℝ) ≤ invMatNorm (designMatrix altPriceTraj 2 1 t)
      (Function.update (altPriceTraj t) j (altPriceTraj (t + 1) j)) := by
  obtain ⟨k, hinv⟩ := altPriceTraj_designMatrix_inv t
  set v := Function.update (altPriceTraj t) j (altPriceTraj (t + 1) j)
  have hv_basis : v = ![1, 0] ∨ v = ![0, 1] := by
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      fin_cases j <;> [right; left] <;> ext i <;> fin_cases i <;> simp [v, altPriceTraj, ht, ht1]
    · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
      fin_cases j <;> [left; right] <;> ext i <;> fin_cases i <;> simp [v, altPriceTraj, ht, ht1]
  have hquad : (1 / 4 : ℝ) ≤ v ⬝ᵥ (designMatrix altPriceTraj 2 1 t)⁻¹.mulVec v := by
    rw [hinv]
    have hval : v ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((k : ℝ) / (4 * (1 + (k : ℝ)))) • (Matrix.of fun _ _ ↦ (1 : ℝ))).mulVec v) =
        1 / 2 - (k : ℝ) / (4 * (1 + (k : ℝ))) := by
      rcases hv_basis with hv | hv <;> rw [hv] <;>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hval]
    have hden : 0 < 4 * (1 + (k : ℝ)) := by positivity
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]; linarith
  rw [invMatNorm_def, show (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hquad

private lemma altPriceTraj_double_sum_ge_half (T : ℕ) :
    ((T : ℝ) / 2) ≤ ∑ t ∈ Finset.range T, ∑ j : Fin 2,
      invMatNorm (designMatrix altPriceTraj 2 ((![1, 1] : Fin 2 → ℝ) j) t)
        (Function.update (altPriceTraj t) j (altPriceTraj (t + 1) j)) := by
  have hround : ∀ t : ℕ, (1 : ℝ) ≤ ∑ j : Fin 2,
      invMatNorm (designMatrix altPriceTraj 2 ((![1, 1] : Fin 2 → ℝ) j) t)
        (Function.update (altPriceTraj t) j (altPriceTraj (t + 1) j)) := fun t ↦ by
    rw [Fin.sum_univ_two]
    have h0 := altPriceTraj_step_ge_half t 0; have h1 := altPriceTraj_step_ge_half t 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢; linarith
  have hsumT : (T : ℝ) ≤ ∑ t ∈ Finset.range T, ∑ j : Fin 2,
      invMatNorm (designMatrix altPriceTraj 2 ((![1, 1] : Fin 2 → ℝ) j) t)
        (Function.update (altPriceTraj t) j (altPriceTraj (t + 1) j)) :=
    (by simp : (T : ℝ) = ∑ _t ∈ Finset.range T, (1 : ℝ)).trans_le
      (Finset.sum_le_sum fun t _ ↦ hround t)
  linarith [Nat.cast_nonneg (α := ℝ) T]

private lemma log_div_four_add_one_le (T : ℕ) :
    Real.log ((T : ℝ) / 4 + 1) ≤ 4 * ((T : ℝ) / 4 + 1) ^ (1 / 4 : ℝ) := by
  have hy_pos : 0 < (T : ℝ) / 4 + 1 := by positivity
  have h4_pos : 0 < ((T : ℝ) / 4 + 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy_pos _
  have hpow : (((T : ℝ) / 4 + 1) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = (T : ℝ) / 4 + 1 := by
    rw [← Real.rpow_mul hy_pos.le]; norm_num
  have hlog_eq : Real.log ((T : ℝ) / 4 + 1) = 4 * Real.log (((T : ℝ) / 4 + 1) ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← hpow]; rw [Real.log_rpow h4_pos]
  rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos h4_pos]

/-- **Counterexample refuting the literal $\widetilde{O}(N^{3/2} \sqrt{T})$ bound in Lemma D.2
without price-variation control**: for $N = 2$, $\mathcal{P} = [0, 1]^2$, $c_{\mu_j} = 1$,
$\lambda = 2 \ge c_{\mu_j} B_p^2$, and the alternating trajectory $\mathbf{p}^{(2k)} = (1, 1)^\top$,
$\mathbf{p}^{(2k+1)} = (0, 0)^\top$, the simultaneous-move elliptical potential sum is at least
$T / 2$ for every $T \ge 0$, asymptotically exceeding
$C \cdot 2^{3/2} \sqrt{T \log(T / (2\lambda) + 1)}$ for every constant $C > 0$. -/
theorem exists_elliptical_lemma_literal_counterexample :
    ∃ (pMin pMax cMu : Fin 2 → ℝ) (lam : ℝ) (p : ℕ → (Fin 2 → ℝ)),
      0 < lam ∧ (∀ j, 0 < cMu j) ∧ (∀ j, pMin j < pMax j) ∧
      (∀ t, p t ∈ jointPriceSet pMin pMax) ∧ (∀ j, cMu j * priceNormBound pMax ^ 2 ≤ lam) ∧
      (∀ T : ℕ, ((T : ℝ) / 2) ≤ ∑ t ∈ Finset.range T, ∑ j : Fin 2,
        invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j))) ∧
      (∀ C : ℝ, 0 < C → ∃ T : ℕ, 1 ≤ T ∧
        C * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / (2 * lam) + 1)) <
          ∑ t ∈ Finset.range T, ∑ j : Fin 2,
            invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j))) := by
  refine ⟨![0, 0], ![1, 1], ![1, 1], 2, altPriceTraj, by norm_num,
    fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
    fun t ↦ mem_jointPriceSet_iff.mpr fun j ↦ by
      by_cases ht : Even t <;> fin_cases j <;> simp [altPriceTraj, ht],
    fun j ↦ ?_, altPriceTraj_double_sum_ge_half, fun C hC ↦ ?_⟩
  · have hbP : priceNormBound (![1, 1] : Fin 2 → ℝ) ^ 2 = 2 := by
      rw [priceNormBound_def, Real.sq_sqrt (by norm_num [Fin.sum_univ_two])]
      norm_num [Fin.sum_univ_two]
    fin_cases j <;> simp [hbP]
  · set K := C * (2 : ℝ) ^ (3 / 2 : ℝ)
    have hK : 0 < K := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
    set T := Nat.ceil ((4 * K) ^ (8 / 3 : ℝ)) + 4
    refine ⟨T, by omega, ?_⟩
    have hT_ge4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 4 ≤ T)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
    have hT_gt : (4 * K) ^ (8 / 3 : ℝ) < (T : ℝ) :=
      (Nat.le_ceil _).trans_lt (by simp only [T, Nat.cast_add, Nat.cast_ofNat]; linarith)
    have hlog_bound :
        (T : ℝ) * Real.log ((T : ℝ) / (2 * 2) + 1) ≤ 4 * (T : ℝ) ^ (5 / 4 : ℝ) := by
      norm_num
      have h2 : ((T : ℝ) / 4 + 1) ^ (1 / 4 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc (T : ℝ) * Real.log ((T : ℝ) / 4 + 1)
          ≤ (T : ℝ) * (4 * (T : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left
            ((log_div_four_add_one_le T).trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
            hT_pos.le
        _ = 4 * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (T : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hsqrt_bound :
        Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / (2 * 2) + 1)) ≤ 2 * (T : ℝ) ^ (5 / 8 : ℝ) :=
      (Real.sqrt_le_sqrt hlog_bound).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num)
    have hK_bound : 4 * K < (T : ℝ) ^ (3 / 8 : ℝ) := by
      have hrpow := Real.rpow_lt_rpow (by positivity) hT_gt (show (0 : ℝ) < 3 / 8 by norm_num)
      rw [← Real.rpow_mul (by positivity)] at hrpow; norm_num at hrpow; exact hrpow
    have hlhs_lt :
        K * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / (2 * 2) + 1)) < (T : ℝ) / 2 := by
      calc K * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / (2 * 2) + 1))
          ≤ (1 / 2 : ℝ) * (4 * K) * (T : ℝ) ^ (5 / 8 : ℝ) :=
            (mul_le_mul_of_nonneg_left hsqrt_bound hK.le).trans_eq (by ring)
        _ < (1 / 2 : ℝ) * (T : ℝ) ^ (3 / 8 : ℝ) * (T : ℝ) ^ (5 / 8 : ℝ) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hK_bound (by norm_num))
              (Real.rpow_pos_of_pos hT_pos _)
        _ = (T : ℝ) / 2 := by
            rw [mul_assoc, ← Real.rpow_add hT_pos]; norm_num; ring
    exact hlhs_lt.trans_le (altPriceTraj_double_sum_ge_half T)

end SimultaneousElliptical

end Papers.arxiv_2511_10718
