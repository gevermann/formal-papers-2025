module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Anning Yang, Chenyi Huang,
   Xinrong Li, Wanquan Liu, "Enhancing Unsupervised Feature Selection via Double Sparsity
   Constrained Optimization", arXiv:2501.00726 (v1), https://arxiv.org/abs/2501.00726v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2501_00726.Defs
public import Papers.arxiv_2501_00726.Subproblems
public import Papers.arxiv_2501_00726.ExactPenalty
public import Papers.arxiv_2501_00726.Descent

/-!
# Global Convergence of DSCOFS via Nonsmooth KL Analysis

Formalization of Appendix Steps 1–2, Theorem 1(d), and Remark 2
(`PR.tex:488-496`, `1512-1575`) from *Enhancing Unsupervised Feature Selection via Double Sparsity
Constrained Optimization* (`arXiv:2501.00726v1`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2501_00726.gradTripleDual`, `hasFDerivAt_dscofsPenaltyObj_prod`,
  `mem_limitingSubdiff_dscofsCompositeObj_iff`, `zero_mem_limitingSubdiff_dscofsCompositeObj_iff`:
  exact Fréchet derivative of $f(X, Y, Z)$ and decoupled normal-cone characterization of
  $\partial(f + \delta_{\mathcal{M} \times \mathcal{S} \times \mathcal{R}})$ and `\eqref{KKTX}`–
  `\eqref{KKTZ}`.
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq.composite_H2`: Appendix Step 1 subgradient inclusions
  and $O(\|(X^{k+1}, Y^{k+1}, Z^{k+1}) - (X^k, Y^k, Z^k)\|)$ bound (with the exact $2\mu_1 \Delta Y
  + 2\mu_2 \Delta Z$ and $\mu_1, \mu_2$-scaled proximal terms).
- `Papers.arxiv_2501_00726.isSubdiffKLFun_dscofsCompositeObj`: Appendix Step 2 proof that
  `dscofsCompositeObj` is semialgebraic and satisfies the Kurdyka–Łojasiewicz property.
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq.omegaLimit_kkt`,
  `IsDscofsAmaSeq.global_convergence`,
  `isDscofsAmaSeq_of_exactPenalty_hardThreshold`: Theorem 1(d) and Remark 2 finite-length and
  global full-sequence convergence to a KKT stationary point of `\eqref{dsco-2}`, together with
  the end-to-end bridge from exact-penalty $X$-subproblem minimizers and hard-thresholded
  $(Y, Z)$ updates.
- `Papers.arxiv_2501_00726.nonempty_intended_domain_dscofs_witness`,
  `Papers.arxiv_2501_00726.nonempty_intended_domain_exactPenalty_witness`: unconditional
  non-degenerate joint-hypothesis witnesses on $(d, m, n) = (2, 1, 2)$.

## Source correspondence
- Section 3.3 (`PR.tex:488-496`, Theorem 1(d), Remark 2): accumulation-point stationarity and
  KL-based full-sequence convergence.
- Appendix (`PR.tex:1512-1575`, Steps 1–2, `\eqref{KKTX}`–`\eqref{KKTZ}`): subgradient lower bound,
  semialgebraicity of $\mathcal{M}, \mathcal{S}, \mathcal{R}, f$, and Bolte–Sabach–Teboulle KL
  convergence.

## Formalization Notes
In Appendix Step 1 (`PR.tex:1515, 1520-1521, 1539-1546`), the paper omits $2\mu_1(Y^{k+1} - Y^k) +
2\mu_2(Z^{k+1} - Z^k)$ in the $X$-block inclusion and $\mu_1, \mu_2$ in the $Y, Z$-block
inclusions. This module proves the sharp inclusions; see `Papers.arxiv_2501_00726.Errata` and
`README.md#formalization-notes` for explicit counterexamples.
-/

public section

namespace Papers.arxiv_2501_00726

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Exact Product Derivative and Decoupled Subdifferential Calculus -/

section ProductSubdiff

variable {d m n : ℕ}

private noncomputable def tripleFrobeniusDual (G₁ G₂ G₃ : Matrix (Fin d) (Fin m) ℝ) :
    FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
      Matrix (Fin d) (Fin m) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H ↦
        (G₁ᵀ * H.1).trace + (G₂ᵀ * H.2.1).trace + (G₃ᵀ * H.2.2).trace
      map_add' := fun H K ↦ by
        change (G₁ᵀ * (H.1 + K.1)).trace + (G₂ᵀ * (H.2.1 + K.2.1)).trace +
            (G₃ᵀ * (H.2.2 + K.2.2)).trace =
          ((G₁ᵀ * H.1).trace + (G₂ᵀ * H.2.1).trace + (G₃ᵀ * H.2.2).trace) +
            ((G₁ᵀ * K.1).trace + (G₂ᵀ * K.2.1).trace + (G₃ᵀ * K.2.2).trace)
        simp only [Matrix.mul_add, Matrix.trace_add]
        ring
      map_smul' := fun c H ↦ by
        change (G₁ᵀ * (c • H.1)).trace + (G₂ᵀ * (c • H.2.1)).trace +
            (G₃ᵀ * (c • H.2.2)).trace =
          c * ((G₁ᵀ * H.1).trace + (G₂ᵀ * H.2.1).trace + (G₃ᵀ * H.2.2).trace)
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring }
    (‖G₁‖ + ‖G₂‖ + ‖G₃‖)
    (fun H ↦ by
      have h1 : ‖(G₁ᵀ * H.1).trace‖ ≤ ‖G₁‖ * ‖H‖ := by
        rw [Real.norm_eq_abs]
        exact (abs_trace_transpose_mul_le G₁ H.1).trans
          (mul_le_mul_of_nonneg_left (norm_fst_le H) (norm_nonneg G₁))
      have h2 : ‖(G₂ᵀ * H.2.1).trace‖ ≤ ‖G₂‖ * ‖H‖ := by
        rw [Real.norm_eq_abs]
        exact (abs_trace_transpose_mul_le G₂ H.2.1).trans
          (mul_le_mul_of_nonneg_left
            ((norm_fst_le H.2).trans (norm_snd_le H)) (norm_nonneg G₂))
      have h3 : ‖(G₃ᵀ * H.2.2).trace‖ ≤ ‖G₃‖ * ‖H‖ := by
        rw [Real.norm_eq_abs]
        exact (abs_trace_transpose_mul_le G₃ H.2.2).trans
          (mul_le_mul_of_nonneg_left
            ((norm_snd_le H.2).trans (norm_snd_le H)) (norm_nonneg G₃))
      have htri := (norm_add_le ((G₁ᵀ * H.1).trace + (G₂ᵀ * H.2.1).trace)
          ((G₃ᵀ * H.2.2).trace)).trans
        (add_le_add (norm_add_le (G₁ᵀ * H.1).trace (G₂ᵀ * H.2.1).trace) le_rfl)
      calc
        ‖(G₁ᵀ * H.1).trace + (G₂ᵀ * H.2.1).trace + (G₃ᵀ * H.2.2).trace‖
          ≤ ‖(G₁ᵀ * H.1).trace‖ + ‖(G₂ᵀ * H.2.1).trace‖ + ‖(G₃ᵀ * H.2.2).trace‖ := htri
        _ ≤ ‖G₁‖ * ‖H‖ + ‖G₂‖ * ‖H‖ + ‖G₃‖ * ‖H‖ := add_le_add (add_le_add h1 h2) h3
        _ = (‖G₁‖ + ‖G₂‖ + ‖G₃‖) * ‖H‖ := by ring)

private lemma tripleFrobeniusDual_apply (G₁ G₂ G₃ : Matrix (Fin d) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    tripleFrobeniusDual G₁ G₂ G₃ H =
      frobeniusDual G₁ H.1 + frobeniusDual G₂ H.2.1 + frobeniusDual G₃ H.2.2 := by
  simp only [frobeniusDual_apply]
  rfl

private lemma norm_tripleFrobeniusDual_le (G₁ G₂ G₃ : Matrix (Fin d) (Fin m) ℝ) :
    ‖tripleFrobeniusDual G₁ G₂ G₃‖ ≤ ‖G₁‖ + ‖G₂‖ + ‖G₃‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Full Fréchet derivative of $(X, Y, Z) \mapsto f(X, Y, Z)$ represented via `frobeniusDual` on
the product space `Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ`.
-/
noncomputable def gradTripleDual (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    FrobeniusDualSpace
      (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :=
  tripleFrobeniusDual (gradX A μ₁ μ₂ p.1 p.2.1 p.2.2) (gradY μ₁ p.1 p.2.1) (gradZ μ₂ p.1 p.2.2)

/-- Evaluation of `gradTripleDual A μ₁ μ₂ p` on a triple tangent `H`. -/
@[simp]
theorem gradTripleDual_apply (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (p H : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    gradTripleDual A μ₁ μ₂ p H =
      frobeniusDual (gradX A μ₁ μ₂ p.1 p.2.1 p.2.2) H.1 +
        frobeniusDual (gradY μ₁ p.1 p.2.1) H.2.1 +
        frobeniusDual (gradZ μ₂ p.1 p.2.2) H.2.2 := by
  unfold gradTripleDual
  exact tripleFrobeniusDual_apply _ _ _ H

/-- Exact Fréchet derivative of `fun p ↦ dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2` on the product
space. -/
theorem hasFDerivAt_dscofsPenaltyObj_prod (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt
      (fun q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
          Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2)
      (gradTripleDual A μ₁ μ₂ p) p := by
  have hexp : ∀ q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ,
      dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2 - dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 -
          gradTripleDual A μ₁ μ₂ p (q - p) =
        pcaObj A (q.1 - p.1) + μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 +
          μ₂ * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2 := fun q ↦ by
    have hq1 : q.1 = p.1 + (q.1 - p.1) := (add_sub_cancel p.1 q.1).symm
    have hq2 : q.1 - q.2.1 = (p.1 - p.2.1) + ((q.1 - p.1) - (q.2.1 - p.2.1)) := by abel
    have hq3 : q.1 - q.2.2 = (p.1 - p.2.2) + ((q.1 - p.1) - (q.2.2 - p.2.2)) := by abel
    have hpca : pcaObj A q.1 - pcaObj A p.1 -
          frobeniusDual ((-2 : ℝ) • (A * Aᵀ * p.1)) (q.1 - p.1) = pcaObj A (q.1 - p.1) := by
      conv_lhs => rw [hq1]
      simp only [pcaObj_def, frobeniusDual_apply, Matrix.transpose_add, Matrix.add_mul,
        Matrix.mul_add, Matrix.trace_add, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
      have hsym : ((q.1 - p.1)ᵀ * (A * Aᵀ) * p.1).trace =
          ((A * Aᵀ * p.1)ᵀ * (q.1 - p.1)).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
        simp [Matrix.mul_assoc]
      have hassoc : (p.1ᵀ * (A * Aᵀ) * (q.1 - p.1)).trace =
          ((A * Aᵀ * p.1)ᵀ * (q.1 - p.1)).trace := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hsym, hassoc, add_sub_cancel_left]
      ring
    have hnorm1 : ‖q.1 - q.2.1‖ ^ 2 =
        ‖p.1 - p.2.1‖ ^ 2 + 2 * ((p.1 - p.2.1)ᵀ * ((q.1 - p.1) - (q.2.1 - p.2.1))).trace +
          ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 := by
      rw [hq2, frobenius_norm_sq_add]
    have hnorm2 : ‖q.1 - q.2.2‖ ^ 2 =
        ‖p.1 - p.2.2‖ ^ 2 + 2 * ((p.1 - p.2.2)ᵀ * ((q.1 - p.1) - (q.2.2 - p.2.2))).trace +
          ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2 := by
      rw [hq3, frobenius_norm_sq_add]
    have hgrad_sum : gradTripleDual A μ₁ μ₂ p (q - p) =
        frobeniusDual ((-2 : ℝ) • (A * Aᵀ * p.1)) (q.1 - p.1) +
          μ₁ * (2 * ((p.1 - p.2.1)ᵀ * ((q.1 - p.1) - (q.2.1 - p.2.1))).trace) +
          μ₂ * (2 * ((p.1 - p.2.2)ᵀ * ((q.1 - p.1) - (q.2.2 - p.2.2))).trace) := by
      have hy_eq : p.2.1 - p.1 = -(p.1 - p.2.1) := by abel
      have hz_eq : p.2.2 - p.1 = -(p.1 - p.2.2) := by abel
      have hsub1 : (q - p).1 = q.1 - p.1 := rfl
      have hsub2 : (q - p).2.1 = q.2.1 - p.2.1 := rfl
      have hsub3 : (q - p).2.2 = q.2.2 - p.2.2 := rfl
      rw [gradTripleDual_apply, gradX_def, gradY_def, gradZ_def, hy_eq, hz_eq,
        hsub1, hsub2, hsub3]
      simp only [frobeniusDual_apply, Matrix.transpose_sub, Matrix.transpose_neg,
        Matrix.transpose_smul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [dscofsPenaltyObj_def, dscofsPenaltyObj_def, hnorm1, hnorm2, hgrad_sum]
    linarith [hpca]
  have hbigO :
      (fun q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
          Matrix (Fin d) (Fin m) ℝ ↦
        dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2 - dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 -
          gradTripleDual A μ₁ μ₂ p (q - p)) =O[nhds p]
        fun q ↦ ‖q - p‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖A‖ ^ 2 + 4 * |μ₁| + 4 * |μ₂|)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have heq := hexp q
    change ‖dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2 - dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 -
        gradTripleDual A μ₁ μ₂ p (q - p)‖ ≤
      (‖A‖ ^ 2 + 4 * |μ₁| + 4 * |μ₂|) * ‖‖q - p‖ ^ 2‖
    rw [heq, Real.norm_of_nonneg (sq_nonneg _)]
    have hq1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
    have hq2 : ‖q.2.1 - p.2.1‖ ≤ ‖q - p‖ := (norm_fst_le (q.2 - p.2)).trans (norm_snd_le (q - p))
    have hq3 : ‖q.2.2 - p.2.2‖ ≤ ‖q - p‖ := (norm_snd_le (q.2 - p.2)).trans (norm_snd_le (q - p))
    have hpca_le : ‖pcaObj A (q.1 - p.1)‖ ≤ ‖A‖ ^ 2 * ‖q - p‖ ^ 2 := by
      rw [Real.norm_eq_abs, pcaObj_def, abs_neg]
      have htr : ((q.1 - p.1)ᵀ * (A * Aᵀ) * (q.1 - p.1)).trace = ‖Aᵀ * (q.1 - p.1)‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul]
        simp [Matrix.mul_assoc]
      rw [htr, abs_of_nonneg (sq_nonneg _)]
      calc
        ‖Aᵀ * (q.1 - p.1)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖q.1 - p.1‖ ^ 2 :=
            frobenius_norm_sq_transpose_mul_le A (q.1 - p.1)
        _ ≤ ‖A‖ ^ 2 * ‖q - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq1 2) (sq_nonneg _)
    have hsq1 : ‖μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2‖ ≤ 4 * |μ₁| * ‖q - p‖ ^ 2 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ≤ 2 * ‖q - p‖ := by
        linarith [norm_sub_le (q.1 - p.1) (q.2.1 - p.2.1)]
      have hpow : ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 ≤ 4 * ‖q - p‖ ^ 2 := by
        calc
          ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 ≤ (2 * ‖q - p‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * ‖q - p‖ ^ 2 := by ring
      calc
        |μ₁| * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 ≤ |μ₁| * (4 * ‖q - p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = 4 * |μ₁| * ‖q - p‖ ^ 2 := by ring
    have hsq2 : ‖μ₂ * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2‖ ≤ 4 * |μ₂| * ‖q - p‖ ^ 2 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ≤ 2 * ‖q - p‖ := by
        linarith [norm_sub_le (q.1 - p.1) (q.2.2 - p.2.2)]
      have hpow : ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2 ≤ 4 * ‖q - p‖ ^ 2 := by
        calc
          ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2 ≤ (2 * ‖q - p‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * ‖q - p‖ ^ 2 := by ring
      calc
        |μ₂| * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2 ≤ |μ₂| * (4 * ‖q - p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = 4 * |μ₂| * ‖q - p‖ ^ 2 := by ring
    have htri :=
      (norm_add_le (pcaObj A (q.1 - p.1) + μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2)
          (μ₂ * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2)).trans
        (add_le_add
          (norm_add_le (pcaObj A (q.1 - p.1)) (μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2)) le_rfl)
    calc
      ‖pcaObj A (q.1 - p.1) + μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2 +
          μ₂ * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2‖
        ≤ ‖pcaObj A (q.1 - p.1)‖ + ‖μ₁ * ‖(q.1 - p.1) - (q.2.1 - p.2.1)‖ ^ 2‖ +
            ‖μ₂ * ‖(q.1 - p.1) - (q.2.2 - p.2.2)‖ ^ 2‖ := htri
      _ ≤ ‖A‖ ^ 2 * ‖q - p‖ ^ 2 + 4 * |μ₁| * ‖q - p‖ ^ 2 + 4 * |μ₂| * ‖q - p‖ ^ 2 :=
            add_le_add (add_le_add hpca_le hsq1) hsq2
      _ = (‖A‖ ^ 2 + 4 * |μ₁| + 4 * |μ₂|) * ‖q - p‖ ^ 2 := by ring
  exact HasFDerivAt.of_isLittleO
    (hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub p (by norm_num)))

/-- Continuity of `gradTripleDual (m := m) A μ₁ μ₂`. -/
theorem continuous_gradTripleDual (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ) :
    Continuous (gradTripleDual (m := m) A μ₁ μ₂) := by
  let L :
      (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) →ₗ[ℝ]
        FrobeniusDualSpace
          (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :=
    { toFun := gradTripleDual A μ₁ μ₂
      map_add' := fun p q ↦ ContinuousLinearMap.ext fun H ↦ by
        change gradTripleDual A μ₁ μ₂ (p + q) H =
          gradTripleDual A μ₁ μ₂ p H + gradTripleDual A μ₁ μ₂ q H
        simp only [gradTripleDual_apply, frobeniusDual_apply, gradX_def, gradY_def, gradZ_def,
          Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
          Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        ring
      map_smul' := fun c p ↦ ContinuousLinearMap.ext fun H ↦ by
        change gradTripleDual A μ₁ μ₂ (c • p) H = c * gradTripleDual A μ₁ μ₂ p H
        have h1 : (c • p).1 = c • p.1 := rfl
        have h2 : (c • p).2.1 = c • p.2.1 := rfl
        have h3 : (c • p).2.2 = c • p.2.2 := rfl
        simp only [gradTripleDual_apply, frobeniusDual_apply, gradX_def, gradY_def, gradZ_def,
          h1, h2, h3, Matrix.mul_smul, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        ring }
  let C : ℝ := 2 * ‖A * Aᵀ‖ + 8 * |μ₁| + 8 * |μ₂|
  have hC : ∀ p, ‖L p‖ ≤ C * ‖p‖ := fun p ↦ by
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
    have hp3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    have hgx : ‖gradX A μ₁ μ₂ p.1 p.2.1 p.2.2‖ ≤ (2 * ‖A * Aᵀ‖ + 4 * |μ₁| + 4 * |μ₂|) * ‖p‖ := by
      have hgx_eq : gradX A μ₁ μ₂ p.1 p.2.1 p.2.2 =
          (-2 : ℝ) • (A * Aᵀ * p.1) + (2 * μ₁) • (p.1 - p.2.1) +
            (2 * μ₂) • (p.1 - p.2.2) := by
        rw [gradX_def]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hgx_eq]
      have hA : ‖(-2 : ℝ) • (A * Aᵀ * p.1)‖ ≤ (2 * ‖A * Aᵀ‖) * ‖p‖ := by
        rw [norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
        have hmul : ‖(A * Aᵀ) * p.1‖ ≤ ‖A * Aᵀ‖ * ‖p‖ :=
          (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans
            (mul_le_mul (Matrix.spectralNorm_le_frobenius_norm _) hp1 (norm_nonneg _)
              (norm_nonneg _))
        calc
          2 * ‖A * Aᵀ * p.1‖ ≤ 2 * (‖A * Aᵀ‖ * ‖p‖) :=
              mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (2 * ‖A * Aᵀ‖) * ‖p‖ := by ring
      have h1 : ‖(2 * μ₁) • (p.1 - p.2.1)‖ ≤ (4 * |μ₁|) * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        have htri := (norm_sub_le p.1 p.2.1).trans (add_le_add hp1 hp2)
        calc
          2 * |μ₁| * ‖p.1 - p.2.1‖ ≤ 2 * |μ₁| * (‖p‖ + ‖p‖) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = (4 * |μ₁|) * ‖p‖ := by ring
      have h2 : ‖(2 * μ₂) • (p.1 - p.2.2)‖ ≤ (4 * |μ₂|) * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        have htri := (norm_sub_le p.1 p.2.2).trans (add_le_add hp1 hp3)
        calc
          2 * |μ₂| * ‖p.1 - p.2.2‖ ≤ 2 * |μ₂| * (‖p‖ + ‖p‖) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = (4 * |μ₂|) * ‖p‖ := by ring
      have htri := (norm_add_le ((-2 : ℝ) • (A * Aᵀ * p.1) + (2 * μ₁) • (p.1 - p.2.1))
          ((2 * μ₂) • (p.1 - p.2.2))).trans
        (add_le_add (norm_add_le ((-2 : ℝ) • (A * Aᵀ * p.1)) ((2 * μ₁) • (p.1 - p.2.1))) le_rfl)
      calc
        ‖(-2 : ℝ) • (A * Aᵀ * p.1) + (2 * μ₁) • (p.1 - p.2.1) + (2 * μ₂) • (p.1 - p.2.2)‖
          ≤ ‖(-2 : ℝ) • (A * Aᵀ * p.1)‖ + ‖(2 * μ₁) • (p.1 - p.2.1)‖ +
              ‖(2 * μ₂) • (p.1 - p.2.2)‖ := htri
        _ ≤ (2 * ‖A * Aᵀ‖) * ‖p‖ + (4 * |μ₁|) * ‖p‖ + (4 * |μ₂|) * ‖p‖ :=
              add_le_add (add_le_add hA h1) h2
        _ = (2 * ‖A * Aᵀ‖ + 4 * |μ₁| + 4 * |μ₂|) * ‖p‖ := by ring
    have hgy : ‖gradY μ₁ p.1 p.2.1‖ ≤ (4 * |μ₁|) * ‖p‖ := by
      rw [gradY_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have htri := (norm_sub_le p.2.1 p.1).trans (add_le_add hp2 hp1)
      calc
        2 * |μ₁| * ‖p.2.1 - p.1‖ ≤ 2 * |μ₁| * (‖p‖ + ‖p‖) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (4 * |μ₁|) * ‖p‖ := by ring
    have hgz : ‖gradZ μ₂ p.1 p.2.2‖ ≤ (4 * |μ₂|) * ‖p‖ := by
      rw [gradZ_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have htri := (norm_sub_le p.2.2 p.1).trans (add_le_add hp3 hp1)
      calc
        2 * |μ₂| * ‖p.2.2 - p.1‖ ≤ 2 * |μ₂| * (‖p‖ + ‖p‖) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (4 * |μ₂|) * ‖p‖ := by ring
    refine (norm_tripleFrobeniusDual_le _ _ _).trans ?_
    change ‖gradX A μ₁ μ₂ p.1 p.2.1 p.2.2‖ + ‖gradY μ₁ p.1 p.2.1‖ + ‖gradZ μ₂ p.1 p.2.2‖ ≤
      C * ‖p‖
    calc
      ‖gradX A μ₁ μ₂ p.1 p.2.1 p.2.2‖ + ‖gradY μ₁ p.1 p.2.1‖ + ‖gradZ μ₂ p.1 p.2.2‖
        ≤ (2 * ‖A * Aᵀ‖ + 4 * |μ₁| + 4 * |μ₂|) * ‖p‖ + (4 * |μ₁|) * ‖p‖ + (4 * |μ₂|) * ‖p‖ :=
            add_le_add (add_le_add hgx hgy) hgz
      _ = C * ‖p‖ := by dsimp [C]; ring
  exact (LinearMap.mkContinuous L C hC).continuous

/-- Exact blockwise characterization of `VariationalAnalysis.limitingSubdiff` for
`dscofsCompositeObj A s r μ₁ μ₂`. -/
theorem mem_limitingSubdiff_dscofsCompositeObj_iff (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ)
    (μ₁ μ₂ : ℝ)
    {p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ}
    {ξ : FrobeniusDualSpace
      (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (dscofsCompositeObj A s r μ₁ μ₂) p ↔
      (ξ - gradTripleDual A μ₁ μ₂ p).comp (.inl ℝ _ _) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) p.1 ∧
        ((ξ - gradTripleDual A μ₁ μ₂ p).comp (.inr ℝ _ _)).comp (.inl ℝ _ _) ∈
          VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) p.2.1 ∧
        ((ξ - gradTripleDual A μ₁ μ₂ p).comp (.inr ℝ _ _)).comp (.inr ℝ _ _) ∈
          VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) p.2.2 := by
  let S : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
      Matrix (Fin d) (Fin m) ℝ) :=
    stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r
  have hS_closed : IsClosed S :=
    (isClosed_stiefelSet d m).prod
      ((isClosed_entrySparseSet d m s).prod (isClosed_rowSparseSet d m r))
  have hfun : dscofsCompositeObj A s r μ₁ μ₂ =
      fun q ↦ VariationalAnalysis.charIndicator S q +
        (dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2 : EReal) := by
    ext q
    rw [dscofsCompositeObj_eq_add_charIndicator_prod, add_comm]
  have hfderiv_eq : fderiv ℝ (fun q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ q.1 q.2.1 q.2.2) =
      gradTripleDual A μ₁ μ₂ :=
    funext fun q ↦ (hasFDerivAt_dscofsPenaltyObj_prod A μ₁ μ₂ q).fderiv
  have hdiff : ∀ᶠ q in 𝓝 p,
      DifferentiableAt ℝ (fun y : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ y.1 y.2.1 y.2.2) q :=
    Filter.Eventually.of_forall fun q ↦
      (hasFDerivAt_dscofsPenaltyObj_prod A μ₁ μ₂ q).differentiableAt
  have hcont : ContinuousAt
      (fderiv ℝ (fun y : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ y.1 y.2.1 y.2.2)) p := by
    rw [hfderiv_eq]
    exact (continuous_gradTripleDual A μ₁ μ₂).continuousAt
  rw [hfun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_dscofsPenaltyObj_prod A μ₁ μ₂ p) hdiff hcont,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      hS_closed,
    VariationalAnalysis.mem_limitingNormalCone_prod_iff,
    VariationalAnalysis.mem_limitingNormalCone_prod_iff]

/-- Exact KKT stationarity characterization (`\eqref{KKTX}`–`\eqref{KKTZ}`, `PR.tex:489,
1560-1574`): `0 ∈ limitingSubdiff (dscofsCompositeObj A s r μ₁ μ₂) (X, Y, Z)` holds if and only
if the three decoupled partial-gradient normal-cone inclusions hold. -/
theorem zero_mem_limitingSubdiff_dscofsCompositeObj_iff (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ)
    (μ₁ μ₂ : ℝ) (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    (0 : FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ)) ∈
        VariationalAnalysis.limitingSubdiff (dscofsCompositeObj A s r μ₁ μ₂) (X, Y, Z) ↔
      -frobeniusDual (gradX A μ₁ μ₂ X Y Z) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) X ∧
        -frobeniusDual (gradY μ₁ X Y) ∈
          VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) Y ∧
        -frobeniusDual (gradZ μ₂ X Z) ∈
          VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) Z := by
  rw [mem_limitingSubdiff_dscofsCompositeObj_iff]
  have h1 : ((0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)).comp (.inl ℝ _ _)) =
      -frobeniusDual (gradX A μ₁ μ₂ X Y Z) := by
    ext H
    change (0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)) (H, (0, 0)) =
      (-frobeniusDual (gradX A μ₁ μ₂ X Y Z)) H
    simp [gradTripleDual_apply]
  have h2 : (((0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)).comp (.inr ℝ _ _)).comp
      (.inl ℝ _ _)) = -frobeniusDual (gradY μ₁ X Y) := by
    ext H
    change (0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)) (0, (H, 0)) =
      (-frobeniusDual (gradY μ₁ X Y)) H
    simp [gradTripleDual_apply]
  have h3 : (((0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)).comp (.inr ℝ _ _)).comp
      (.inr ℝ _ _)) = -frobeniusDual (gradZ μ₂ X Z) := by
    ext H
    change (0 - gradTripleDual A μ₁ μ₂ (X, Y, Z)) (0, (0, H)) =
      (-frobeniusDual (gradZ μ₂ X Z)) H
    simp [gradTripleDual_apply]
  rw [h1, h2, h3]

end ProductSubdiff

/-! ### 2. Appendix Step 1: Subgradient Inclusions and Relative-Error Bound -/

section SubgradientBound

variable {d m n : ℕ}

/-- First block inclusion (sharp form of `PR.tex:1515, 1539`): at step $k$,
$-\mathrm{frobeniusDual}(\nabla_X f(X^{k+1}, Y^{k+1}, Z^{k+1}) + 2\tau_1(X^{k+1} - X^k) +
2\mu_1(Y^{k+1} - Y^k) + 2\mu_2(Z^{k+1} - Z^k)) \in \mathrm{N}_{\mathcal{M}}(X^{k+1})$. -/
theorem IsDscofsAmaSeq.mem_limitingNormalCone_X_step {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (k : ℕ) :
    -frobeniusDual (gradX A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) +
        (2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
        (2 * μ₂) • (Z (k + 1) - Z k)) ∈
      VariationalAnalysis.limitingNormalCone (stiefelSet d m) (X (k + 1)) := by
  have hX_mem : X (k + 1) ∈ stiefelSet d m := hseq.mem_stiefelSet (k + 1)
  have hmin : IsLocalMinOn (stiefelSubObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k))
      (stiefelSet d m) (X (k + 1)) := by
    have hm := ((isDscofsAmaSeq_iff.mp hseq).2 k).1.2
    refine eventually_nhdsWithin_of_forall fun W hW ↦ ?_
    have hle : subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) (X (k + 1)) ≤
        subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) W := hm hW
    simpa only [stiefelSubObj_def, subproblemXObj_def] using hle
  have hfrechet := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hX_mem hmin (hasFDerivAt_stiefelSubObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) (X (k + 1)))
  have hgrad_eq :
      gradStiefelSubObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) (X (k + 1)) =
        gradX A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) +
          (2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
          (2 * μ₂) • (Z (k + 1) - Z k) := by
    rw [gradStiefelSubObj_def, gradX_def, gradX_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hgrad_eq]
  exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _ hfrechet

/-- Second block inclusion (sharp scaled form of `PR.tex:1520, 1540`): for $\mu_1 \ge 0$,
$-\mathrm{frobeniusDual}(\nabla_Y f(X^{k+1}, Y^{k+1}, Z^{k+1}) + 2\mu_1\tau_2(Y^{k+1} - Y^k))
\in \mathrm{N}_{\mathcal{S}}(Y^{k+1})$. -/
theorem IsDscofsAmaSeq.mem_limitingNormalCone_Y_step {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (hμ₁ : 0 ≤ μ₁) (k : ℕ) :
    -frobeniusDual (gradY μ₁ (X (k + 1)) (Y (k + 1)) + (2 * μ₁ * τ₂) • (Y (k + 1) - Y k)) ∈
      VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) (Y (k + 1)) := by
  have hY_mem : Y (k + 1) ∈ entrySparseSet d m s := hseq.mem_entrySparseSet (k + 1)
  have hmin : IsLocalMinOn (fun Y' ↦ μ₁ * subproblemYObj τ₂ (X (k + 1)) (Y k) Y')
      (entrySparseSet d m s) (Y (k + 1)) := by
    have hm := ((isDscofsAmaSeq_iff.mp hseq).2 k).2.1.2
    refine eventually_nhdsWithin_of_forall fun W hW ↦ ?_
    exact mul_le_mul_of_nonneg_left (hm hW) hμ₁
  have hderiv :
      HasFDerivAt (fun Y' ↦ μ₁ * subproblemYObj τ₂ (X (k + 1)) (Y k) Y')
        (frobeniusDual (gradY μ₁ (X (k + 1)) (Y (k + 1)) +
          (2 * μ₁ * τ₂) • (Y (k + 1) - Y k))) (Y (k + 1)) := by
    have hfun : (fun Y' ↦ μ₁ * subproblemYObj τ₂ (X (k + 1)) (Y k) Y') =
        fun Y' ↦ μ₁ * (‖X (k + 1) - Y'‖ ^ 2 + τ₂ * ‖Y' - Y k‖ ^ 2) :=
      funext fun Y' ↦ by rw [subproblemYObj_def]
    rw [hfun]
    have hd1 := hasFDerivAt_frobenius_norm_sq_sub_left (X (k + 1)) (Y (k + 1))
    have hd2 := (hasFDerivAt_frobenius_norm_sq_sub_right (Y k) (Y (k + 1))).const_mul τ₂
    refine ((hd1.add hd2).const_mul μ₁).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (μ₁ • (frobeniusDual ((2 : ℝ) • (Y (k + 1) - X (k + 1))) +
        τ₂ • frobeniusDual ((2 : ℝ) • (Y (k + 1) - Y k)))) H = _
    simp only [smul_apply, add_apply, smul_eq_mul, gradY_def, frobeniusDual_apply,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul]
    ring
  exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _
    (VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hY_mem hmin hderiv)

/-- Third block inclusion (sharp scaled form of `PR.tex:1521, 1541`): for $\mu_2 \ge 0$,
$-\mathrm{frobeniusDual}(\nabla_Z f(X^{k+1}, Y^{k+1}, Z^{k+1}) + 2\mu_2\tau_3(Z^{k+1} - Z^k))
\in \mathrm{N}_{\mathcal{R}}(Z^{k+1})$. -/
theorem IsDscofsAmaSeq.mem_limitingNormalCone_Z_step {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (hμ₂ : 0 ≤ μ₂) (k : ℕ) :
    -frobeniusDual (gradZ μ₂ (X (k + 1)) (Z (k + 1)) + (2 * μ₂ * τ₃) • (Z (k + 1) - Z k)) ∈
      VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) (Z (k + 1)) := by
  have hZ_mem : Z (k + 1) ∈ rowSparseSet d m r := hseq.mem_rowSparseSet (k + 1)
  have hmin : IsLocalMinOn (fun Z' ↦ μ₂ * subproblemZObj τ₃ (X (k + 1)) (Z k) Z')
      (rowSparseSet d m r) (Z (k + 1)) := by
    have hm := ((isDscofsAmaSeq_iff.mp hseq).2 k).2.2.2
    refine eventually_nhdsWithin_of_forall fun W hW ↦ ?_
    exact mul_le_mul_of_nonneg_left (hm hW) hμ₂
  have hderiv :
      HasFDerivAt (fun Z' ↦ μ₂ * subproblemZObj τ₃ (X (k + 1)) (Z k) Z')
        (frobeniusDual (gradZ μ₂ (X (k + 1)) (Z (k + 1)) +
          (2 * μ₂ * τ₃) • (Z (k + 1) - Z k))) (Z (k + 1)) := by
    have hfun : (fun Z' ↦ μ₂ * subproblemZObj τ₃ (X (k + 1)) (Z k) Z') =
        fun Z' ↦ μ₂ * (‖X (k + 1) - Z'‖ ^ 2 + τ₃ * ‖Z' - Z k‖ ^ 2) :=
      funext fun Z' ↦ by rw [subproblemZObj_def]
    rw [hfun]
    have hd1 := hasFDerivAt_frobenius_norm_sq_sub_left (X (k + 1)) (Z (k + 1))
    have hd2 := (hasFDerivAt_frobenius_norm_sq_sub_right (Z k) (Z (k + 1))).const_mul τ₃
    refine ((hd1.add hd2).const_mul μ₂).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (μ₂ • (frobeniusDual ((2 : ℝ) • (Z (k + 1) - X (k + 1))) +
        τ₃ • frobeniusDual ((2 : ℝ) • (Z (k + 1) - Z k)))) H = _
    simp only [smul_apply, add_apply, smul_eq_mul, gradZ_def, frobeniusDual_apply,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul]
    ring
  exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _
    (VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hZ_mem hmin hderiv)

/-- Appendix Step 1 (`PR.tex:1524-1547`, condition (H2)): at every step $k$, there exists a
limiting subgradient $w \in \partial (f + \delta_{\mathcal{M} \times \mathcal{S} \times
\mathcal{R}})(X^{k+1}, Y^{k+1}, Z^{k+1})$ bounded linearly in the step norm
$\|(X^{k+1}, Y^{k+1}, Z^{k+1}) - (X^k, Y^k, Z^k)\|$. -/
theorem IsDscofsAmaSeq.composite_H2 {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    let b : ℝ := 2 * (|τ₁| + μ₁ + μ₂ + μ₁ * |τ₂| + μ₂ * |τ₃|) + 1
    0 < b ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (dscofsCompositeObj A s r μ₁ μ₂)
          (X (k + 1), Y (k + 1), Z (k + 1)),
        ‖w‖ ≤ b * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
  dsimp only
  let b : ℝ := 2 * (|τ₁| + μ₁ + μ₂ + μ₁ * |τ₂| + μ₂ * |τ₃|) + 1
  have hb : 0 < b := by positivity
  refine ⟨hb, fun k ↦ ?_⟩
  let errX : Matrix (Fin d) (Fin m) ℝ :=
    -((2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
      (2 * μ₂) • (Z (k + 1) - Z k))
  let errY : Matrix (Fin d) (Fin m) ℝ := -((2 * μ₁ * τ₂) • (Y (k + 1) - Y k))
  let errZ : Matrix (Fin d) (Fin m) ℝ := -((2 * μ₂ * τ₃) • (Z (k + 1) - Z k))
  let w : FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
      Matrix (Fin d) (Fin m) ℝ) :=
    tripleFrobeniusDual errX errY errZ
  refine ⟨w, ?_, ?_⟩
  · rw [mem_limitingSubdiff_dscofsCompositeObj_iff]
    have hX_comp : (w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))).comp
          (.inl ℝ _ _) =
        -frobeniusDual (gradX A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) +
          (2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
          (2 * μ₂) • (Z (k + 1) - Z k)) := by
      ext H
      change (w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))) (H, (0, 0)) =
        (-frobeniusDual (gradX A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) +
          (2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
          (2 * μ₂) • (Z (k + 1) - Z k))) H
      simp only [sub_apply, w, tripleFrobeniusDual_apply, gradTripleDual_apply, neg_apply,
        frobeniusDual_apply, errX, errY, errZ, Matrix.mul_zero, Matrix.trace_zero,
        Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
        smul_eq_mul]
      ring
    have hY_comp : (((w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))).comp
          (.inr ℝ _ _)).comp (.inl ℝ _ _)) =
        -frobeniusDual (gradY μ₁ (X (k + 1)) (Y (k + 1)) +
          (2 * μ₁ * τ₂) • (Y (k + 1) - Y k)) := by
      ext H
      change (w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))) (0, (H, 0)) =
        (-frobeniusDual (gradY μ₁ (X (k + 1)) (Y (k + 1)) +
          (2 * μ₁ * τ₂) • (Y (k + 1) - Y k))) H
      simp only [sub_apply, w, tripleFrobeniusDual_apply, gradTripleDual_apply, neg_apply,
        frobeniusDual_apply, errX, errY, errZ, Matrix.mul_zero, Matrix.trace_zero,
        Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
        smul_eq_mul]
      ring
    have hZ_comp : (((w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))).comp
          (.inr ℝ _ _)).comp (.inr ℝ _ _)) =
        -frobeniusDual (gradZ μ₂ (X (k + 1)) (Z (k + 1)) +
          (2 * μ₂ * τ₃) • (Z (k + 1) - Z k)) := by
      ext H
      change (w - gradTripleDual A μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1))) (0, (0, H)) =
        (-frobeniusDual (gradZ μ₂ (X (k + 1)) (Z (k + 1)) +
          (2 * μ₂ * τ₃) • (Z (k + 1) - Z k))) H
      simp only [sub_apply, w, tripleFrobeniusDual_apply, gradTripleDual_apply, neg_apply,
        frobeniusDual_apply, errX, errY, errZ, Matrix.mul_zero, Matrix.trace_zero,
        Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
        smul_eq_mul]
      ring
    rw [hX_comp, hY_comp, hZ_comp]
    exact ⟨hseq.mem_limitingNormalCone_X_step k, hseq.mem_limitingNormalCone_Y_step hμ₁ k,
      hseq.mem_limitingNormalCone_Z_step hμ₂ k⟩
  · refine (norm_tripleFrobeniusDual_le errX errY errZ).trans ?_
    have hstep1 : ‖X (k + 1) - X k‖ ≤
        ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
      norm_fst_le ((X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k))
    have hstep2 : ‖Y (k + 1) - Y k‖ ≤
        ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
      (norm_fst_le ((Y (k + 1), Z (k + 1)) - (Y k, Z k))).trans
        (norm_snd_le ((X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)))
    have hstep3 : ‖Z (k + 1) - Z k‖ ≤
        ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
      (norm_snd_le ((Y (k + 1), Z (k + 1)) - (Y k, Z k))).trans
        (norm_snd_le ((X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)))
    have herrX_le : ‖errX‖ ≤
        (2 * |τ₁| + 2 * μ₁ + 2 * μ₂) *
          ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
      dsimp [errX]
      rw [norm_neg]
      have htri := (norm_add_le
          ((2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k))
          ((2 * μ₂) • (Z (k + 1) - Z k))).trans
        (add_le_add
          (norm_add_le ((2 * τ₁) • (X (k + 1) - X k)) ((2 * μ₁) • (Y (k + 1) - Y k))) le_rfl)
      have ha1 : ‖(2 * τ₁) • (X (k + 1) - X k)‖ ≤
          (2 * |τ₁|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have ha2 : ‖(2 * μ₁) • (Y (k + 1) - Y k)‖ ≤
          (2 * μ₁) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_of_nonneg hμ₁]
        exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
      have ha3 : ‖(2 * μ₂) • (Z (k + 1) - Z k)‖ ≤
          (2 * μ₂) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_of_nonneg hμ₂]
        exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
      calc
        ‖(2 * τ₁) • (X (k + 1) - X k) + (2 * μ₁) • (Y (k + 1) - Y k) +
            (2 * μ₂) • (Z (k + 1) - Z k)‖
          ≤ ‖(2 * τ₁) • (X (k + 1) - X k)‖ + ‖(2 * μ₁) • (Y (k + 1) - Y k)‖ +
              ‖(2 * μ₂) • (Z (k + 1) - Z k)‖ := htri
        _ ≤ (2 * |τ₁|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ +
              (2 * μ₁) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ +
              (2 * μ₂) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
            add_le_add (add_le_add ha1 ha2) ha3
        _ = (2 * |τ₁| + 2 * μ₁ + 2 * μ₂) *
              ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by ring
    have herrY_le : ‖errY‖ ≤
        (2 * μ₁ * |τ₂|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
      dsimp [errY]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg hμ₁]
      exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have herrZ_le : ‖errZ‖ ≤
        (2 * μ₂ * |τ₃|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by
      dsimp [errZ]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg hμ₂]
      exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
    have hdn : 0 ≤ ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := norm_nonneg _
    have hsum_c : (2 * |τ₁| + 2 * μ₁ + 2 * μ₂) + 2 * μ₁ * |τ₂| + 2 * μ₂ * |τ₃| ≤ b := by
      dsimp [b]; linarith
    calc
      ‖errX‖ + ‖errY‖ + ‖errZ‖
        ≤ (2 * |τ₁| + 2 * μ₁ + 2 * μ₂) *
              ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ +
            (2 * μ₁ * |τ₂|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ +
            (2 * μ₂ * |τ₃|) * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
            add_le_add (add_le_add herrX_le herrY_le) herrZ_le
      _ = ((2 * |τ₁| + 2 * μ₁ + 2 * μ₂) + 2 * μ₁ * |τ₂| + 2 * μ₂ * |τ₃|) *
            ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ := by ring
      _ ≤ b * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ :=
            mul_le_mul_of_nonneg_right hsum_c hdn

end SubgradientBound

/-! ### 3. Appendix Step 2: Semialgebraicity and Kurdyka–Łojasiewicz Property -/

section SemialgebraicKLSection

variable {d m n : ℕ}

private def blockIdx1 (d m : ℕ) (k : Fin (d * m)) : Fin (3 * (d * m)) :=
  ⟨k.1, by omega⟩

private def blockIdx2 (d m : ℕ) (k : Fin (d * m)) : Fin (3 * (d * m)) :=
  ⟨d * m + k.1, by omega⟩

private def blockIdx3 (d m : ℕ) (k : Fin (d * m)) : Fin (3 * (d * m)) :=
  ⟨2 * (d * m) + k.1, by omega⟩

private noncomputable def matrixCoordEquiv (d m : ℕ) :
    (Fin (d * m) → ℝ) ≃ₗ[ℝ] Matrix (Fin d) (Fin m) ℝ where
  toFun x := Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))
  invFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    ext k
    exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv X := by ext i j; simp
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp

private lemma matrixCoordEquiv_apply (d m : ℕ) (x : Fin (d * m) → ℝ) (i : Fin d) (j : Fin m) :
    matrixCoordEquiv d m x i j = x (finProdFinEquiv (i, j)) :=
  rfl

private lemma matrixCoordEquiv_symm_apply (d m : ℕ) (X : Matrix (Fin d) (Fin m) ℝ)
    (k : Fin (d * m)) :
    (matrixCoordEquiv d m).symm X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

private noncomputable def tripleCoordLinearEquiv (d m : ℕ) :
    (Fin (3 * (d * m)) → ℝ) ≃ₗ[ℝ]
      (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) where
  toFun x :=
    (matrixCoordEquiv d m (fun k ↦ x (blockIdx1 d m k)),
     matrixCoordEquiv d m (fun k ↦ x (blockIdx2 d m k)),
     matrixCoordEquiv d m (fun k ↦ x (blockIdx3 d m k)))
  invFun p t :=
    if h1 : t.1 < d * m then
      (matrixCoordEquiv d m).symm p.1 ⟨t.1, h1⟩
    else if h2 : t.1 < 2 * (d * m) then
      (matrixCoordEquiv d m).symm p.2.1 ⟨t.1 - d * m, by omega⟩
    else
      (matrixCoordEquiv d m).symm p.2.2 ⟨t.1 - 2 * (d * m), by omega⟩
  left_inv x := by
    ext t
    dsimp only
    split_ifs with h1 h2
    · rw [LinearEquiv.symm_apply_apply]
      congr 1
    · rw [LinearEquiv.symm_apply_apply]
      congr 1; ext; dsimp [blockIdx2]; omega
    · rw [LinearEquiv.symm_apply_apply]
      congr 1; ext; dsimp [blockIdx3]; omega
  right_inv p := by
    rcases p with ⟨X, Y, Z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j
    · change matrixCoordEquiv d m (fun k ↦
          if h1 : (blockIdx1 d m k).1 < d * m then
            (matrixCoordEquiv d m).symm X ⟨(blockIdx1 d m k).1, h1⟩
          else if h2 : (blockIdx1 d m k).1 < 2 * (d * m) then
            (matrixCoordEquiv d m).symm Y ⟨(blockIdx1 d m k).1 - d * m, by omega⟩
          else
            (matrixCoordEquiv d m).symm Z ⟨(blockIdx1 d m k).1 - 2 * (d * m), by omega⟩) i j =
        X i j
      rw [matrixCoordEquiv_apply]
      have hlt : (blockIdx1 d m (finProdFinEquiv (i, j))).1 < d * m :=
        (finProdFinEquiv (i, j)).isLt
      rw [dite_eq_left hlt, matrixCoordEquiv_symm_apply]
      have heq : (⟨(blockIdx1 d m (finProdFinEquiv (i, j))).1, hlt⟩ : Fin (d * m)) =
          finProdFinEquiv (i, j) := by ext; rfl
      rw [heq, Equiv.symm_apply_apply]
    · change matrixCoordEquiv d m (fun k ↦
          if h1 : (blockIdx2 d m k).1 < d * m then
            (matrixCoordEquiv d m).symm X ⟨(blockIdx2 d m k).1, h1⟩
          else if h2 : (blockIdx2 d m k).1 < 2 * (d * m) then
            (matrixCoordEquiv d m).symm Y ⟨(blockIdx2 d m k).1 - d * m, by omega⟩
          else
            (matrixCoordEquiv d m).symm Z ⟨(blockIdx2 d m k).1 - 2 * (d * m), by omega⟩) i j =
        Y i j
      rw [matrixCoordEquiv_apply]
      have hlt := (finProdFinEquiv (i, j)).isLt
      have h1 : ¬ ((blockIdx2 d m (finProdFinEquiv (i, j))).1 < d * m) := by
        dsimp [blockIdx2]; omega
      have h2 : (blockIdx2 d m (finProdFinEquiv (i, j))).1 < 2 * (d * m) := by
        dsimp [blockIdx2]; omega
      rw [dite_eq_right h1, dite_eq_left h2, matrixCoordEquiv_symm_apply]
      have heq : (⟨(blockIdx2 d m (finProdFinEquiv (i, j))).1 - d * m, by omega⟩ :
          Fin (d * m)) = finProdFinEquiv (i, j) := by
        ext; dsimp [blockIdx2]; omega
      rw [heq, Equiv.symm_apply_apply]
    · change matrixCoordEquiv d m (fun k ↦
          if h1 : (blockIdx3 d m k).1 < d * m then
            (matrixCoordEquiv d m).symm X ⟨(blockIdx3 d m k).1, h1⟩
          else if h2 : (blockIdx3 d m k).1 < 2 * (d * m) then
            (matrixCoordEquiv d m).symm Y ⟨(blockIdx3 d m k).1 - d * m, by omega⟩
          else
            (matrixCoordEquiv d m).symm Z ⟨(blockIdx3 d m k).1 - 2 * (d * m), by omega⟩) i j =
        Z i j
      rw [matrixCoordEquiv_apply]
      have hlt := (finProdFinEquiv (i, j)).isLt
      have h1 : ¬ ((blockIdx3 d m (finProdFinEquiv (i, j))).1 < d * m) := by
        dsimp [blockIdx3]; omega
      have h2 : ¬ ((blockIdx3 d m (finProdFinEquiv (i, j))).1 < 2 * (d * m)) := by
        dsimp [blockIdx3]; omega
      rw [dite_eq_right h1, dite_eq_right h2, matrixCoordEquiv_symm_apply]
      have heq : (⟨(blockIdx3 d m (finProdFinEquiv (i, j))).1 - 2 * (d * m), by omega⟩ :
          Fin (d * m)) = finProdFinEquiv (i, j) := by
        ext; dsimp [blockIdx3]; omega
      rw [heq, Equiv.symm_apply_apply]
  map_add' x y :=
    Prod.ext (by ext i j; simp [matrixCoordEquiv_apply])
      (Prod.ext (by ext i j; simp [matrixCoordEquiv_apply])
        (by ext i j; simp [matrixCoordEquiv_apply]))
  map_smul' c x :=
    Prod.ext (by ext i j; simp [matrixCoordEquiv_apply])
      (Prod.ext (by ext i j; simp [matrixCoordEquiv_apply])
        (by ext i j; simp [matrixCoordEquiv_apply]))

private lemma isSemialgebraic_stiefelSet_coord (d m : ℕ) :
    TauCeti.IsSemialgebraic
      {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ stiefelSet d m} := by
  rw [show {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ stiefelSet d m} =
      ⋂ j₁ : Fin m, ⋂ j₂ : Fin m, {x : Fin (d * m) → ℝ | MvPolynomial.eval x
        ((∑ i : Fin d, MvPolynomial.X (finProdFinEquiv (i, j₁)) *
            MvPolynomial.X (finProdFinEquiv (i, j₂))) -
          MvPolynomial.C (if j₁ = j₂ then (1 : ℝ) else 0)) = 0} by
    ext x
    simp only [Set.mem_ofPred_eq, mem_stiefelSet_iff, Set.mem_iInter, map_sub, map_sum,
      map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    constructor
    · intro h j₁ j₂
      have hentry := congrFun (congrFun h j₁) j₂
      simpa [matrixCoordEquiv, Matrix.mul_apply, Matrix.one_apply] using hentry
    · intro h
      ext j₁ j₂
      simpa [matrixCoordEquiv, Matrix.mul_apply, Matrix.one_apply] using h j₁ j₂]
  exact TauCeti.IsSemialgebraic.iInter fun _ ↦
    TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _

private lemma l0Norm_le_iff_exists_finset {Y : Matrix (Fin d) (Fin m) ℝ} {s : ℕ} :
    l0Norm Y ≤ s ↔ ∃ S : Finset (Fin d × Fin m), S.card ≤ s ∧ ∀ p ∉ S, Y p.1 p.2 = 0 := by
  classical
  constructor
  · intro hs
    refine ⟨Finset.univ.filter fun p : Fin d × Fin m ↦ Y p.1 p.2 ≠ 0, ?_, fun p hp ↦ ?_⟩
    · simpa [l0Norm_def] using hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hp
      exact hp
  · rintro ⟨S, hS_card, hS_zero⟩
    rw [l0Norm_def]
    have hsub : (Finset.univ.filter fun p : Fin d × Fin m ↦ Y p.1 p.2 ≠ 0) ⊆ S := by
      intro p hp
      by_contra hpS
      exact (Finset.mem_filter.mp hp).2 (hS_zero p hpS)
    exact (Finset.card_le_card hsub).trans hS_card

private lemma isSemialgebraic_entrySparseSet_coord (d m s : ℕ) :
    TauCeti.IsSemialgebraic
      {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ entrySparseSet d m s} := by
  rw [show {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ entrySparseSet d m s} =
      ⋃ S ∈ {S : Finset (Fin d × Fin m) | S.card ≤ s},
        ⋂ p ∈ {p : Fin d × Fin m | p ∉ S},
          {x : Fin (d * m) → ℝ |
            MvPolynomial.eval x (MvPolynomial.X (finProdFinEquiv p) :
              MvPolynomial (Fin (d * m)) ℝ) = 0} by
    ext x
    simp only [Set.mem_ofPred_eq, mem_entrySparseSet_iff, l0Norm_le_iff_exists_finset,
      Set.mem_iUnion, Set.mem_iInter, exists_prop, MvPolynomial.eval_X, matrixCoordEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]]
  exact TauCeti.IsSemialgebraic.biUnion (Set.toFinite _) fun _ _ ↦
    TauCeti.IsSemialgebraic.biInter (Set.toFinite _) fun _ _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _

private lemma l20Norm_le_iff_exists_finset {Z : Matrix (Fin d) (Fin m) ℝ} {r : ℕ} :
    l20Norm Z ≤ r ↔ ∃ R : Finset (Fin d), R.card ≤ r ∧ ∀ i ∉ R, ∀ j : Fin m, Z i j = 0 := by
  classical
  constructor
  · intro hr
    refine ⟨Finset.univ.filter fun i : Fin d ↦ Z i ≠ 0, ?_, fun i hi j ↦ ?_⟩
    · simpa [l20Norm_def] using hr
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hi
      exact congrFun hi j
  · rintro ⟨R, hR_card, hR_zero⟩
    rw [l20Norm_def]
    have hsub : (Finset.univ.filter fun i : Fin d ↦ Z i ≠ 0) ⊆ R := by
      intro i hi
      by_contra hiR
      exact (Finset.mem_filter.mp hi).2 (funext fun j ↦ hR_zero i hiR j)
    exact (Finset.card_le_card hsub).trans hR_card

private lemma isSemialgebraic_rowSparseSet_coord (d m r : ℕ) :
    TauCeti.IsSemialgebraic
      {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ rowSparseSet d m r} := by
  rw [show {x : Fin (d * m) → ℝ | matrixCoordEquiv d m x ∈ rowSparseSet d m r} =
      ⋃ R ∈ {R : Finset (Fin d) | R.card ≤ r},
        ⋂ i ∈ {i : Fin d | i ∉ R}, ⋂ j : Fin m,
          {x : Fin (d * m) → ℝ |
            MvPolynomial.eval x (MvPolynomial.X (finProdFinEquiv (i, j)) :
              MvPolynomial (Fin (d * m)) ℝ) = 0} by
    ext x
    simp only [Set.mem_ofPred_eq, mem_rowSparseSet_iff, l20Norm_le_iff_exists_finset,
      Set.mem_iUnion, Set.mem_iInter, exists_prop, MvPolynomial.eval_X, matrixCoordEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]]
  exact TauCeti.IsSemialgebraic.biUnion (Set.toFinite _) fun _ _ ↦
    TauCeti.IsSemialgebraic.biInter (Set.toFinite _) fun _ _ ↦
      TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _

private noncomputable def normedLinearEquivToContinuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E ≃ₗ[ℝ] F) : E ≃L[ℝ] F :=
  { L with
    continuous_toFun := L.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Appendix Step 2 (`PR.tex:1549-1554`): `dscofsCompositeObj (m := m) A s r μ₁ μ₂` is
semialgebraic in global matrix coordinates and satisfies the nonsmooth subdifferential
Kurdyka–Łojasiewicz property `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_dscofsCompositeObj (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (dscofsCompositeObj (m := m) A s r μ₁ μ₂) := by
  let e := normedLinearEquivToContinuous (tripleCoordLinearEquiv d m)
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  have hS_ind :
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (stiefelSet d m) (e x).1) := by
    have hpre := VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator
        (isSemialgebraic_stiefelSet_coord d m))
      (blockIdx1 d m)
    have heq : (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (stiefelSet d m) (e x).1) =
        fun x ↦ VariationalAnalysis.charIndicator
          {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ stiefelSet d m}
          (x ∘ blockIdx1 d m) := by
      funext x
      by_cases hx : (e x).1 ∈ stiefelSet d m
      · have hx' : x ∘ blockIdx1 d m ∈
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ stiefelSet d m} := hx
        rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hx']
      · have hx' : x ∘ blockIdx1 d m ∉
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ stiefelSet d m} := hx
        rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem hx']
    rw [heq]
    exact hpre
  have hE_ind :
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (entrySparseSet d m s) (e x).2.1) := by
    have hpre := VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator
        (isSemialgebraic_entrySparseSet_coord d m s))
      (blockIdx2 d m)
    have heq : (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (entrySparseSet d m s) (e x).2.1) =
        fun x ↦ VariationalAnalysis.charIndicator
          {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ entrySparseSet d m s}
          (x ∘ blockIdx2 d m) := by
      funext x
      by_cases hx : (e x).2.1 ∈ entrySparseSet d m s
      · have hx' : x ∘ blockIdx2 d m ∈
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ entrySparseSet d m s} := hx
        rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hx']
      · have hx' : x ∘ blockIdx2 d m ∉
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ entrySparseSet d m s} := hx
        rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem hx']
    rw [heq]
    exact hpre
  have hR_ind :
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (rowSparseSet d m r) (e x).2.2) := by
    have hpre := VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator
        (isSemialgebraic_rowSparseSet_coord d m r))
      (blockIdx3 d m)
    have heq : (fun x : Fin (3 * (d * m)) → ℝ ↦
          VariationalAnalysis.charIndicator (rowSparseSet d m r) (e x).2.2) =
        fun x ↦ VariationalAnalysis.charIndicator
          {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ rowSparseSet d m r}
          (x ∘ blockIdx3 d m) := by
      funext x
      by_cases hx : (e x).2.2 ∈ rowSparseSet d m r
      · have hx' : x ∘ blockIdx3 d m ∈
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ rowSparseSet d m r} := hx
        rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hx']
      · have hx' : x ∘ blockIdx3 d m ∉
            {y : Fin (d * m) → ℝ | matrixCoordEquiv d m y ∈ rowSparseSet d m r} := hx
        rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem hx']
    rw [heq]
    exact hpre
  let P : MvPolynomial (Fin (3 * (d * m))) ℝ :=
    -(∑ j : Fin m, ∑ i : Fin d, ∑ l : Fin d,
        MvPolynomial.C ((A * Aᵀ) i l) *
          MvPolynomial.X (blockIdx1 d m (finProdFinEquiv (i, j))) *
          MvPolynomial.X (blockIdx1 d m (finProdFinEquiv (l, j)))) +
      MvPolynomial.C μ₁ * (∑ i : Fin d, ∑ j : Fin m,
        (MvPolynomial.X (blockIdx1 d m (finProdFinEquiv (i, j))) -
          MvPolynomial.X (blockIdx2 d m (finProdFinEquiv (i, j)))) ^ 2) +
      MvPolynomial.C μ₂ * (∑ i : Fin d, ∑ j : Fin m,
        (MvPolynomial.X (blockIdx1 d m (finProdFinEquiv (i, j))) -
          MvPolynomial.X (blockIdx3 d m (finProdFinEquiv (i, j)))) ^ 2)
  have hP_eval : ∀ x : Fin (3 * (d * m)) → ℝ,
      MvPolynomial.eval x P = dscofsPenaltyObj A μ₁ μ₂ (e x).1 (e x).2.1 (e x).2.2 := by
    intro x
    rw [dscofsPenaltyObj_def, pcaObj_def, frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_eq_sum_sq]
    have htr_gen : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin m) ℝ),
        (Xᵀ * B * X).trace =
          ∑ j : Fin m, ∑ i : Fin d, ∑ l : Fin d, B i l * X i j * X l j := by
      intro B X
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have htr : ((e x).1ᵀ * (A * Aᵀ) * (e x).1).trace =
        ∑ j : Fin m, ∑ i : Fin d, ∑ l : Fin d,
          (A * Aᵀ) i l * x (blockIdx1 d m (finProdFinEquiv (i, j))) *
            x (blockIdx1 d m (finProdFinEquiv (l, j))) :=
      htr_gen (A * Aᵀ) (e x).1
    simp only [P, map_add, map_neg, map_mul, map_sum, map_pow, map_sub,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [htr]
    rfl
  have hP_sem : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (3 * (d * m)) → ℝ ↦
        (dscofsPenaltyObj A μ₁ μ₂ (e x).1 (e x).2.1 (e x).2.2 : EReal)) := by
    have hfun : (fun x : Fin (3 * (d * m)) → ℝ ↦
          (dscofsPenaltyObj A μ₁ μ₂ (e x).1 (e x).2.1 (e x).2.2 : EReal)) =
        fun x ↦ ((MvPolynomial.eval x P : ℝ) : EReal) :=
      funext fun x ↦ congrArg Real.toEReal (hP_eval x).symm
    rw [hfun]
    exact VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P
  have hcomp_eq : dscofsCompositeObj A s r μ₁ μ₂ ∘ e =
      fun x ↦ (dscofsPenaltyObj A μ₁ μ₂ (e x).1 (e x).2.1 (e x).2.2 : EReal) +
        (VariationalAnalysis.charIndicator (stiefelSet d m) (e x).1 +
          (VariationalAnalysis.charIndicator (entrySparseSet d m s) (e x).2.1 +
            VariationalAnalysis.charIndicator (rowSparseSet d m r) (e x).2.2)) :=
    funext fun x ↦ dscofsCompositeObj_def A s r μ₁ μ₂ (e x)
  rw [hcomp_eq]
  exact VariationalAnalysis.isSemialgebraicEReal_add hP_sem
    (VariationalAnalysis.isSemialgebraicEReal_add hS_ind
      (VariationalAnalysis.isSemialgebraicEReal_add hE_ind hR_ind))

end SemialgebraicKLSection

/-! ### 4. Theorem 1(d) and Remark 2: Global Convergence to a KKT Stationary Point -/

section GlobalConvergence

variable {d m n : ℕ}

private lemma continuous_dscofsPenaltyObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ : ℝ) :
    Continuous (fun p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
      Matrix (Fin d) (Fin m) ℝ ↦ dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2) =
      fun p ↦ -(p.1ᵀ * (A * Aᵀ) * p.1).trace + μ₁ * ‖p.1 - p.2.1‖ ^ 2 +
        μ₂ * ‖p.1 - p.2.2‖ ^ 2 :=
    funext fun p ↦ by rw [dscofsPenaltyObj_def, pcaObj_def]
  rw [hfun]
  fun_prop

/-- Condition (H3) continuity on subsequences for `dscofsCompositeObj`. -/
theorem IsDscofsAmaSeq.composite_H3 {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) :
    let seq : ℕ → Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ := fun k ↦ (X k, Y k, Z k)
    ∀ (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      (σ : ℕ → ℕ), StrictMono σ → Tendsto (seq ∘ σ) atTop (𝓝 p) →
        dscofsCompositeObj A s r μ₁ μ₂ p ≠ ⊤ ∧
          Tendsto (fun j ↦ (dscofsCompositeObj A s r μ₁ μ₂ (seq (σ j))).toReal)
            atTop (𝓝 (dscofsCompositeObj A s r μ₁ μ₂ p).toReal) := by
  dsimp only
  intro p σ _ hlim
  let S := stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r
  have hS_closed : IsClosed S :=
    (isClosed_stiefelSet d m).prod
      ((isClosed_entrySparseSet d m s).prod (isClosed_rowSparseSet d m r))
  have hmem_all : ∀ j, (X (σ j), Y (σ j), Z (σ j)) ∈ S := fun j ↦
    ⟨hseq.mem_stiefelSet (σ j), hseq.mem_entrySparseSet (σ j), hseq.mem_rowSparseSet (σ j)⟩
  have hp_mem : p ∈ S := hS_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_all)
  rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂ hp_mem]
  refine ⟨EReal.coe_ne_top _, ?_⟩
  rw [EReal.toReal_coe]
  have hcont := (continuous_dscofsPenaltyObj A μ₁ μ₂).continuousAt.tendsto.comp hlim
  refine hcont.congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂ (hmem_all j), EReal.toReal_coe]

/-- Theorem 1(d) and Remark 2 (`PR.tex:488-496, 1555-1575`): when $\mu_1, \mu_2, \tau_1, \tau_2,
\tau_3 > 0$, any sequence `(X k, Y k, Z k)` generated by Algorithm 1 satisfies:
1. Every accumulation point in `TauCeti.omegaLimitSet` is feasible and a KKT stationary point of
   `\eqref{dsco-2}` (both composite `0 ∈ ∂F` and decoupled `\eqref{KKTX}`–`\eqref{KKTZ}`).
2. `dscofsPenaltyObj` converges to a finite limit constant on `omegaLimitSet`.
3. The sequence has finite length in both the product norm and Frobenius triple norm.
4. The full sequence converges to a single feasible KKT stationary point `(X_star, Y_star,
   Z_star)`. -/
theorem IsDscofsAmaSeq.global_convergence {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) :
    let seq : ℕ → Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin d) (Fin m) ℝ := fun k ↦ (X k, Y k, Z k)
    let φ := dscofsCompositeObj (m := m) A s r μ₁ μ₂
    (∀ p ∈ PaperLib.Optimization.omegaLimitSet seq,
      p.1 ∈ stiefelSet d m ∧ p.2.1 ∈ entrySparseSet d m s ∧ p.2.2 ∈ rowSparseSet d m r ∧
      (0 : FrobeniusDualSpace _) ∈ VariationalAnalysis.limitingSubdiff φ p ∧
      -frobeniusDual (gradX A μ₁ μ₂ p.1 p.2.1 p.2.2) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) p.1 ∧
      -frobeniusDual (gradY μ₁ p.1 p.2.1) ∈
          VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) p.2.1 ∧
      -frobeniusDual (gradZ μ₂ p.1 p.2.2) ∈
          VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) p.2.2) ∧
    (∃ c_star : ℝ, Tendsto (fun k ↦ dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k)) atTop (𝓝 c_star) ∧
      ∀ p ∈ PaperLib.Optimization.omegaLimitSet seq, φ p = (c_star : EReal)) ∧
    Summable (fun k ↦ ‖seq (k + 1) - seq k‖) ∧
    Summable (fun k ↦
      Real.sqrt (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2)) ∧
    ∃ X_star Y_star Z_star : Matrix (Fin d) (Fin m) ℝ,
      Tendsto X atTop (𝓝 X_star) ∧ Tendsto Y atTop (𝓝 Y_star) ∧ Tendsto Z atTop (𝓝 Z_star) ∧
      X_star ∈ stiefelSet d m ∧ Y_star ∈ entrySparseSet d m s ∧ Z_star ∈ rowSparseSet d m r ∧
      (0 : FrobeniusDualSpace _) ∈ VariationalAnalysis.limitingSubdiff φ (X_star, Y_star, Z_star) ∧
      -frobeniusDual (gradX A μ₁ μ₂ X_star Y_star Z_star) ∈
        VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star ∧
      -frobeniusDual (gradY μ₁ X_star Y_star) ∈
        VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) Y_star ∧
      -frobeniusDual (gradZ μ₂ X_star Z_star) ∈
        VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) Z_star := by
  dsimp only
  let seq : ℕ → Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ ×
      Matrix (Fin d) (Fin m) ℝ := fun k ↦ (X k, Y k, Z k)
  let φ := dscofsCompositeObj (m := m) A s r μ₁ μ₂
  have hbot : ∀ p, φ p ≠ ⊥ := dscofsCompositeObj_ne_bot A s r μ₁ μ₂
  have hkl : VariationalAnalysis.IsSubdiffKLFun φ :=
    isSubdiffKLFun_dscofsCompositeObj (m := m) A s r μ₁ μ₂
  have hbdd : Bornology.IsBounded (Set.range seq) :=
    hseq.isBounded hμ₁ hμ₂ hτ₁.le hτ₂.le hτ₃.le
  have htop : ∀ k, φ (seq k) ≠ ⊤ := fun k ↦ by
    dsimp only [φ, seq]
    rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂
      ⟨hseq.mem_stiefelSet k, hseq.mem_entrySparseSet k, hseq.mem_rowSparseSet k⟩]
    exact EReal.coe_ne_top _
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (seq (k + 1)) + ((a * ‖seq (k + 1) - seq k‖ ^ 2 : ℝ) : EReal) ≤ φ (seq k) :=
    ⟨min τ₁ (min (μ₁ * τ₂) (μ₂ * τ₃)), hseq.composite_H1 hμ₁ hμ₂ hτ₁ hτ₂ hτ₃⟩
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (seq (k + 1)), ‖w‖ ≤ b * ‖seq (k + 1) - seq k‖ :=
    ⟨2 * (|τ₁| + μ₁ + μ₂ + μ₁ * |τ₂| + μ₂ * |τ₃|) + 1, hseq.composite_H2 hμ₁.le hμ₂.le⟩
  obtain ⟨hΩ_crit, ⟨c_star, hval_lim, hΩ_const⟩, hsumm, ⟨p_star, hp_lim, hp_crit⟩⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent hbot hkl hbdd htop hH1 hH2
      hseq.composite_H3
  have hfeas : ∀ p ∈ PaperLib.Optimization.omegaLimitSet seq,
      p.1 ∈ stiefelSet d m ∧ p.2.1 ∈ entrySparseSet d m s ∧ p.2.2 ∈ rowSparseSet d m r := by
    intro p hp
    let S := stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r
    have hclosed : IsClosed S :=
      (isClosed_stiefelSet d m).prod
        ((isClosed_entrySparseSet d m s).prod (isClosed_rowSparseSet d m r))
    have hsub : seq '' Set.Ici 0 ⊆ S := by
      rintro _ ⟨k, _, rfl⟩
      exact ⟨hseq.mem_stiefelSet k, hseq.mem_entrySparseSet k, hseq.mem_rowSparseSet k⟩
    have hp_cl : p ∈ closure (seq '' Set.Ici 0) :=
      (Set.mem_iInter.mp (PaperLib.Optimization.omegaLimitSet_eq_iInter_closure seq ▸ hp)) 0
    have hpS : p ∈ S := hclosed.closure_eq ▸ closure_mono hsub hp_cl
    exact ⟨hpS.1, hpS.2.1, hpS.2.2⟩
  have hΩ_full : ∀ p ∈ PaperLib.Optimization.omegaLimitSet seq,
      p.1 ∈ stiefelSet d m ∧ p.2.1 ∈ entrySparseSet d m s ∧ p.2.2 ∈ rowSparseSet d m r ∧
      (0 : FrobeniusDualSpace _) ∈ VariationalAnalysis.limitingSubdiff φ p ∧
      -frobeniusDual (gradX A μ₁ μ₂ p.1 p.2.1 p.2.2) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) p.1 ∧
      -frobeniusDual (gradY μ₁ p.1 p.2.1) ∈
          VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) p.2.1 ∧
      -frobeniusDual (gradZ μ₂ p.1 p.2.2) ∈
          VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) p.2.2 := by
    intro p hp
    obtain ⟨hf1, hf2, hf3⟩ := hfeas p hp
    have hc := hΩ_crit p hp
    have hkkt := (zero_mem_limitingSubdiff_dscofsCompositeObj_iff A s r μ₁ μ₂ p.1 p.2.1 p.2.2).1 hc
    exact ⟨hf1, hf2, hf3, hc, hkkt.1, hkkt.2.1, hkkt.2.2⟩
  have hval_lim' :
      Tendsto (fun k ↦ dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k)) atTop (𝓝 c_star) := by
    refine hval_lim.congr fun k ↦ ?_
    dsimp only [φ, seq]
    rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂
      ⟨hseq.mem_stiefelSet k, hseq.mem_entrySparseSet k, hseq.mem_rowSparseSet k⟩, EReal.toReal_coe]
  have hsumm_frob : Summable (fun k ↦
      Real.sqrt (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
      (hsumm.mul_left 2)
    have hx : ‖X (k + 1) - X k‖ ≤ ‖seq (k + 1) - seq k‖ :=
      norm_fst_le (seq (k + 1) - seq k)
    have hy : ‖Y (k + 1) - Y k‖ ≤ ‖seq (k + 1) - seq k‖ :=
      (norm_fst_le ((Y (k + 1), Z (k + 1)) - (Y k, Z k))).trans (norm_snd_le (seq (k + 1) - seq k))
    have hz : ‖Z (k + 1) - Z k‖ ≤ ‖seq (k + 1) - seq k‖ :=
      (norm_snd_le ((Y (k + 1), Z (k + 1)) - (Y k, Z k))).trans (norm_snd_le (seq (k + 1) - seq k))
    have hsq : ‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2 ≤
        (2 * ‖seq (k + 1) - seq k‖) ^ 2 := by
      have h1 : ‖X (k + 1) - X k‖ ^ 2 ≤ ‖seq (k + 1) - seq k‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx 2
      have h2 : ‖Y (k + 1) - Y k‖ ^ 2 ≤ ‖seq (k + 1) - seq k‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy 2
      have h3 : ‖Z (k + 1) - Z k‖ ^ 2 ≤ ‖seq (k + 1) - seq k‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      nlinarith [sq_nonneg ‖seq (k + 1) - seq k‖]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  have hp_omega := PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hp_lim
  obtain ⟨hf1, hf2, hf3, hc, hkkt1, hkkt2, hkkt3⟩ := hΩ_full p_star hp_omega
  refine ⟨hΩ_full, ⟨c_star, hval_lim', hΩ_const⟩, hsumm, hsumm_frob,
    p_star.1, p_star.2.1, p_star.2.2, ?_, ?_, ?_, hf1, hf2, hf3, hc, hkkt1, hkkt2, hkkt3⟩
  · exact (continuous_fst.tendsto p_star).comp hp_lim
  · exact ((continuous_fst.comp continuous_snd).tendsto p_star).comp hp_lim
  · exact ((continuous_snd.comp continuous_snd).tendsto p_star).comp hp_lim

/-- Theorem 1(d) (`PR.tex:488-490`): any accumulation point `(X_star, Y_star, Z_star)` of an
Algorithm 1 sequence is feasible and satisfies composite and decoupled KKT stationarity. -/
theorem IsDscofsAmaSeq.omegaLimit_kkt {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    {X_star Y_star Z_star : Matrix (Fin d) (Fin m) ℝ}
    (hp : (X_star, Y_star, Z_star) ∈ PaperLib.Optimization.omegaLimitSet fun k ↦ (X k, Y k, Z k)) :
    X_star ∈ stiefelSet d m ∧ Y_star ∈ entrySparseSet d m s ∧ Z_star ∈ rowSparseSet d m r ∧
      (0 : FrobeniusDualSpace _) ∈
          VariationalAnalysis.limitingSubdiff (dscofsCompositeObj A s r μ₁ μ₂)
            (X_star, Y_star, Z_star) ∧
      -frobeniusDual (gradX A μ₁ μ₂ X_star Y_star Z_star) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star ∧
      -frobeniusDual (gradY μ₁ X_star Y_star) ∈
          VariationalAnalysis.limitingNormalCone (entrySparseSet d m s) Y_star ∧
      -frobeniusDual (gradZ μ₂ X_star Z_star) ∈
          VariationalAnalysis.limitingNormalCone (rowSparseSet d m r) Z_star :=
  (hseq.global_convergence hμ₁ hμ₂ hτ₁ hτ₂ hτ₃).1 (X_star, Y_star, Z_star) hp

/-- End-to-end bridge from exact-penalty $X$-subproblem minimizers on $\mathcal{B}_\rho$ and
closed-form hard-thresholded $(Y, Z)$ updates to `IsDscofsAmaSeq`, enabling direct application
of `IsDscofsAmaSeq.global_convergence`. -/
theorem isDscofsAmaSeq_of_exactPenalty_hardThreshold
    {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ} {μ₁ μ₂ τ₁ τ₂ τ₃ ρ β : ℝ}
    {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hinit : (X 0, Y 0, Z 0) ∈ stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r)
    (hm : m ≤ d) (hρ : Real.sqrt m ≤ ρ) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃)
    (hstep : ∀ k : ℕ,
      X (k + 1) ∈ frobBall d m ρ ∧
        2 * lambda0 A μ₁ μ₂ τ₁ ρ (X k) (Y k) (Z k) * (ρ + 2) +
          4 * (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) < β ∧
        IsMinOn
          (exactPenaltyObj (stiefelSubObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k))
            (gradStiefelSubObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k)) β)
          (frobBall d m ρ) (X (k + 1)) ∧
        Y (k + 1) = entryHardThreshold s (proxCenterY τ₂ (X (k + 1)) (Y k)) ∧
        Z (k + 1) = rowHardThreshold r (proxCenterZ τ₃ (X (k + 1)) (Z k))) :
    IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z := by
  rw [isDscofsAmaSeq_iff]
  refine ⟨⟨hinit.1, hinit.2.1, hinit.2.2⟩, fun k ↦ ?_⟩
  obtain ⟨hX_ball, hβ, hX_min, hY_eq, hZ_eq⟩ := hstep k
  refine ⟨exactPenalty_isMinOn_implies_subproblemXObj_isMinOn A μ₁ μ₂ τ₁ ρ β
      (X k) (Y k) (Z k) (X (k + 1)) hm hρ hX_ball hβ hX_min, ?_, ?_⟩
  · rw [hY_eq]
    exact ⟨entryHardThreshold_mem_entrySparseSet s _,
      entryHardThreshold_proxCenterY_isMinOn hτ₂ s (X (k + 1)) (Y k)⟩
  · rw [hZ_eq]
    exact ⟨rowHardThreshold_mem_rowSparseSet r _,
      rowHardThreshold_proxCenterZ_isMinOn hτ₃ r (X (k + 1)) (Z k)⟩

end GlobalConvergence

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

private def witnessA : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]

private def witnessXStar : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private lemma witnessA_row_sum (i : Fin 2) : ∑ j : Fin 2, witnessA i j = 0 := by
  fin_cases i <;> simp [witnessA]

private lemma witnessA_ne_zero : witnessA ≠ 0 := by
  intro h0
  have h00 : witnessA 0 0 = 0 := congrFun (congrFun h0 0) 0
  simp [witnessA] at h00

private lemma witnessXStar_mem_stiefelSet : witnessXStar ∈ stiefelSet 2 1 := by
  rw [mem_stiefelSet_iff]
  ext i j
  fin_cases i
  fin_cases j
  simp [witnessXStar, Matrix.mul_apply]

private lemma witnessXStar_mem_entrySparseSet : witnessXStar ∈ entrySparseSet 2 1 1 := by
  classical
  rw [mem_entrySparseSet_iff, l0Norm_def]
  have hsub :
      (Finset.univ.filter fun p : Fin 2 × Fin 1 ↦ witnessXStar p.1 p.2 ≠ 0) ⊆ {(0, 0)} := by
    intro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp [witnessXStar] at hp ⊢
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma witnessXStar_mem_rowSparseSet : witnessXStar ∈ rowSparseSet 2 1 1 := by
  classical
  rw [mem_rowSparseSet_iff, l20Norm_def]
  have hsub : (Finset.univ.filter fun i : Fin 2 ↦ witnessXStar i ≠ 0) ⊆ {0} := by
    intro i hi
    fin_cases i
    · simp
    · exfalso
      apply (Finset.mem_filter.mp hi).2
      ext j
      fin_cases j
      simp [witnessXStar]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma witnessXStar_subproblemXObj_formula (U : Matrix (Fin 2) (Fin 1) ℝ) :
    subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar U =
      -2 * U 0 0 ^ 2 + 3 * ((U 0 0 - 1) ^ 2 + U 1 0 ^ 2) := by
  rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def, frobenius_norm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, witnessA, witnessXStar, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  ring

private lemma witnessXStar_isMinOn_subproblemXObj :
    IsMinOn (subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar)
      (stiefelSet 2 1) witnessXStar := by
  intro W hW
  change subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar witnessXStar ≤
    subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar W
  have hW_orth : W 0 0 ^ 2 + W 1 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun (mem_stiefelSet_iff.mp hW) 0) 0
    simpa [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, sq] using h00
  have hdiff :
      subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar W -
          subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar witnessXStar =
        2 * (1 - W 0 0) * (W 0 0 + 4) := by
    rw [witnessXStar_subproblemXObj_formula W, witnessXStar_subproblemXObj_formula witnessXStar]
    simp only [witnessXStar, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 3 * hW_orth
  have hW_bd : -1 ≤ W 0 0 ∧ W 0 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (W 1 0)]
  have hnonneg : 0 ≤ 2 * (1 - W 0 0) * (W 0 0 + 4) := by
    nlinarith [hW_bd.1, hW_bd.2]
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `IsDscofsAmaSeq` on
$(d, m, n) = (2, 1, 2)$ with nonzero row-centered data $A = \begin{pmatrix} 1 & -1 \\ 0 & 0
\end{pmatrix}$, $s = r = 1$, $\mu_1 = \mu_2 = \tau_1 = \tau_2 = \tau_3 = 1 > 0$, and constant
stationary trajectory $X^k = Y^k = Z^k = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$. -/
theorem nonempty_intended_domain_dscofs_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X Y Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ),
      (∀ i, ∑ j, A i j = 0) ∧ A ≠ 0 ∧ IsDscofsAmaSeq A 1 1 1 1 1 1 1 X Y Z := by
  refine ⟨witnessA, fun _ ↦ witnessXStar, fun _ ↦ witnessXStar, fun _ ↦ witnessXStar,
    witnessA_row_sum, witnessA_ne_zero, ?_⟩
  rw [isDscofsAmaSeq_iff]
  refine ⟨⟨witnessXStar_mem_stiefelSet, witnessXStar_mem_entrySparseSet,
    witnessXStar_mem_rowSparseSet⟩, fun _ ↦ ?_⟩
  refine ⟨⟨witnessXStar_mem_stiefelSet, witnessXStar_isMinOn_subproblemXObj⟩,
    ⟨witnessXStar_mem_entrySparseSet, fun Y _ ↦ ?_⟩,
    ⟨witnessXStar_mem_rowSparseSet, fun Z _ ↦ ?_⟩⟩
  · change subproblemYObj 1 witnessXStar witnessXStar witnessXStar ≤
      subproblemYObj 1 witnessXStar witnessXStar Y
    rw [subproblemYObj_self, subproblemYObj_def, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · change subproblemZObj 1 witnessXStar witnessXStar witnessXStar ≤
      subproblemZObj 1 witnessXStar witnessXStar Z
    rw [subproblemZObj_self, subproblemZObj_def, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity

/-- Unconditional non-degenerate joint-hypothesis witness for the exact penalty subproblem
`\eqref{penc-x}` on $\mathcal{B}_2$ at $(d, m, n) = (2, 1, 2)$, showing $X^* \in \mathcal{B}_2$
globally minimizes `exactPenaltyObj` above the exact penalty threshold. -/
theorem nonempty_intended_domain_exactPenalty_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
    let X_star : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let ρ : ℝ := 2
    let β : ℝ :=
      2 * lambda0 A 1 1 1 ρ X_star X_star X_star * (ρ + 2) +
        4 * (2 * ‖A‖ ^ 2 + 2 * |(1 : ℝ) + 1 + 1|) + 1
    X_star ∈ frobBall 2 1 ρ ∧
      IsMinOn
        (exactPenaltyObj (stiefelSubObj A 1 1 1 X_star X_star X_star)
          (gradStiefelSubObj A 1 1 1 X_star X_star X_star) β)
        (frobBall 2 1 ρ) X_star := by
  dsimp only
  have hρ : Real.sqrt (1 : ℕ) ≤ 2 := by norm_num
  have hX_stiefel : witnessXStar ∈ stiefelSet 2 1 := witnessXStar_mem_stiefelSet
  have hX_ball : witnessXStar ∈ frobBall 2 1 2 := stiefelSet_subset_frobBall hρ hX_stiefel
  have hmin_stiefel :
      IsMinOn (stiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar)
        (stiefelSet 2 1) witnessXStar := by
    intro W hW
    have h := witnessXStar_isMinOn_subproblemXObj hW
    change subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar witnessXStar ≤
      subproblemXObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar W at h
    change stiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar witnessXStar ≤
      stiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar W
    simpa only [stiefelSubObj_def, subproblemXObj_def] using h
  let β : ℝ :=
    2 * lambda0 witnessA 1 1 1 2 witnessXStar witnessXStar witnessXStar * (2 + 2) +
      4 * (2 * ‖witnessA‖ ^ 2 + 2 * |(1 : ℝ) + 1 + 1|) + 1
  have hβ :
      2 * lambda0 witnessA 1 1 1 2 witnessXStar witnessXStar witnessXStar * (2 + 2) +
        4 * (2 * ‖witnessA‖ ^ 2 + 2 * |(1 : ℝ) + 1 + 1|) < β := by
    dsimp [β]
    linarith
  refine ⟨hX_ball, ?_⟩
  exact (exactPenaltyObj_isMinOn_iff
    (l := stiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar)
    (gradL := gradStiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar)
    (ρ := 2)
    (lam₀ := lambda0 witnessA 1 1 1 2 witnessXStar witnessXStar witnessXStar)
    (L_g := 2 * ‖witnessA‖ ^ 2 + 2 * |(1 : ℝ) + 1 + 1|)
    (β := β)
    (by decide) hρ (by positivity)
    (fun X _ ↦ hasFDerivAt_stiefelSubObj witnessA 1 1 1 witnessXStar witnessXStar witnessXStar X)
    (fun X hXb ↦
      norm_gradStiefelSubObj_le_lambda0 witnessA 1 1 1 2 witnessXStar witnessXStar witnessXStar hXb)
    (fun X₁ _ X₂ _ ↦
      norm_gradStiefelSubObj_sub_le witnessA 1 1 1 witnessXStar witnessXStar witnessXStar X₁ X₂)
    hβ hX_ball).mpr ⟨hX_stiefel, hmin_stiefel⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_00726
