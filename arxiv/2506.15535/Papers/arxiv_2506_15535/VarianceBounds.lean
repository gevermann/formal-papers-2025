module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani,
   Costin-Andrei Oncescu, Jingfeng Wu, Cengiz Pehlevan, Sham Kakade, "A Simplified Analysis of
   SGD for Linear Regression with Weight Averaging", arXiv:2506.15535 (v1),
   https://arxiv.org/abs/2506.15535. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15535.TailAveragingReduction
public import Papers.arxiv_2506_15535.BiasBounds
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance Excess-Risk Bounds, Counterexample & Non-Degenerate Witness

Formalizes Section 3.4 and Appendix C of Meterez et al. (`arXiv:2506.15535v1`), proving the
variance iterate bound (Theorem 4), the Sherman–Morrison steady-state identity, the repaired
variance risk contribution bound (Theorem 3 with $\lambda_j^2$ in the small-eigenvalue tail),
an end-to-end single-sample tail-averaged SGD excess-risk theorem, a concrete $d = 1$
counterexample to the printed $\lambda_j$ tail in Section 3.4, and a non-degenerate $d = 2$
witness.

## Main declarations

- `varianceIterate_surrogate_le`: Appendix C Theorem 4 variance
  iterate bound.
- `sherman_morrison_surrogate_steady_state`: Sherman–Morrison steady-state identity
  $(\mathbf{\Lambda} - \alpha\eta\boldsymbol{\lambda}\boldsymbol{\lambda}^\top)^{-1}
  \boldsymbol{\lambda} = \frac{1}{1 - \eta\alpha\mathrm{tr}(\mathbf{H})}\mathbf{1}$ for
  $\mathbf{H} \succ 0$.
- `varianceRiskContrib_le`: Section 3.4 repaired Theorem 3 variance risk contribution bound.
- `integral_mseRisk_tailAverage_excess_le`: combined single-sample tail-averaged SGD excess risk
  bound.
- `printed_theorem3_counterexample`: concrete $d = 1$ counterexample showing that the printed
  tail term $16\eta^2(s+N)\sum_{j \ge k^\dagger}\lambda_j$ underestimates the true variance risk
  contribution.
- `nonvacuous_d2_excess_risk_witness`: concrete non-degenerate $d = 2$ witness instantiating all
  hypotheses jointly.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Section 3.4 and Appendix C.

## Formalization notes

- Section 3.4, eqs. (512) & (554): the final small-eigenvalue sum is printed with $\lambda_j$
  instead of $\lambda_j^2$ (`varianceRiskContrib_le`, `printed_theorem3_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2506_15535

private lemma integrable_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Variance Iterate Bound, Sherman–Morrison Identity & Variance Risk Bound -/

section VarianceBounds

/-- **Theorem 4** (`arxiv.tex`, Appendix C, eq. (691)):
$$\bar{\mathbf{m}}_t \le \frac{\eta \sigma^2}{1 - \eta \alpha \mathrm{tr}(\mathbf{H})}
(\mathbf{1} - (\mathbf{1} - \eta \boldsymbol{\lambda})^{2t}).$$ -/
theorem varianceIterate_surrogate_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {α η σSq : ℝ} (hadm : IsAdmissibleStepsize H hH α η) (hσ : 0 ≤ σSq) (t : ℕ) (j : Fin d) :
    varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq t j ≤
      (η * σSq / (1 - η * α * H.trace)) * (1 - (1 - η * eigvalsH hH j) ^ (2 * t)) := by
  let lam := eigvalsH hH
  let B := sgdSurrogateMatrix lam α η
  let C : ℝ := η * σSq / (1 - η * α * H.trace)
  have hα : 0 ≤ α := hadm.1.le
  have hη : 0 < η := hadm.2.1
  have h1 : ∀ k, η * lam k ≤ 1 := hadm.2.2.1
  have h0 : ∀ k, 0 ≤ 1 - η * lam k := hadm.one_sub_eigval_nonneg
  have hdenom : 0 < 1 - η * α * H.trace := hadm.one_sub_trace_pos
  have hC_nonneg : 0 ≤ C := by positivity
  have hne_trace : 1 - α * η * H.trace ≠ 0 := by linarith
  have hC_id : α * η ^ 2 * H.trace * C + η ^ 2 * σSq = η * C := by
    dsimp only [C]
    field_simp
    ring
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have hbound_C : ∀ k, varianceIterate B lam η σSq t k ≤ C := by
      intro k
      have hp : 0 ≤ (1 - η * lam k) ^ (2 * t) := pow_nonneg (h0 k) _
      nlinarith [ih k]
    rw [varianceIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp only [sgdSurrogateMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hrank1 :
        (∑ k : Fin d, α * η ^ 2 * lam j * lam k * varianceIterate B lam η σSq t k) ≤
          (α * η ^ 2 * H.trace * C) * lam j := by
      calc ∑ k : Fin d, α * η ^ 2 * lam j * lam k * varianceIterate B lam η σSq t k
          ≤ ∑ k : Fin d, α * η ^ 2 * lam j * lam k * C := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have := eigvalsH_nonneg hH j
            have := eigvalsH_nonneg hH k
            exact mul_le_mul_of_nonneg_left (hbound_C k) (by positivity)
        _ = (α * η ^ 2 * (∑ k : Fin d, lam k) * C) * lam j := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            ring
        _ = (α * η ^ 2 * H.trace * C) * lam j := by rw [sum_eigvalsH_eq_trace hH]
    have hdiag_step :
        (1 - η * lam j) ^ 2 * varianceIterate B lam η σSq t j ≤
          (1 - η * lam j) ^ 2 * (C * (1 - (1 - η * lam j) ^ (2 * t))) :=
      mul_le_mul_of_nonneg_left (ih j) (sq_nonneg _)
    have hlam_sq : η ^ 2 * lam j ^ 2 ≤ η * lam j := by
      have := mul_nonneg hη.le (eigvalsH_nonneg hH j)
      have := h1 j
      nlinarith
    have hpow_step : (1 - η * lam j) ^ (2 * (t + 1)) =
        (1 - η * lam j) ^ 2 * (1 - η * lam j) ^ (2 * t) := by
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, pow_add]
    calc (1 - η * lam j) ^ 2 * varianceIterate B lam η σSq t j +
          (∑ k : Fin d, α * η ^ 2 * lam j * lam k * varianceIterate B lam η σSq t k) +
          η ^ 2 * σSq * lam j
        ≤ (1 - η * lam j) ^ 2 * (C * (1 - (1 - η * lam j) ^ (2 * t))) +
            (α * η ^ 2 * H.trace * C) * lam j + η ^ 2 * σSq * lam j := by linarith
      _ = C * ((1 - η * lam j) ^ 2 - (1 - η * lam j) ^ (2 * (t + 1))) +
            (α * η ^ 2 * H.trace * C + η ^ 2 * σSq) * lam j := by
          rw [hpow_step]; ring
      _ = C * ((1 - η * lam j) ^ 2 - (1 - η * lam j) ^ (2 * (t + 1)) + η * lam j) := by
          rw [hC_id]; ring
      _ ≤ C * (1 - (1 - η * lam j) ^ (2 * (t + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
          nlinarith

/-- **Sherman–Morrison Steady-State Identity** (`arxiv.tex`, eqs. (530) & (702)):
when $\mathbf{H} \succ 0$ ($\lambda_j > 0$ for all $j$) and
$\eta \alpha \mathrm{tr}(\mathbf{H}) \ne 1$,
$$(\mathbf{\Lambda} - \alpha \eta \boldsymbol{\lambda}\boldsymbol{\lambda}^\top)^{-1}
\boldsymbol{\lambda} = \frac{1}{1 - \eta \alpha \mathrm{tr}(\mathbf{H})} \mathbf{1}.$$ -/
theorem sherman_morrison_surrogate_steady_state {d : ℕ} {eigvals : Fin d → ℝ}
    (heig_pos : ∀ j, 0 < eigvals j) {α η : ℝ}
    (hdenom : η * α * (∑ j, eigvals j) ≠ 1) :
    ((Matrix.diagonal eigvals - (α * η) • Matrix.vecMulVec eigvals eigvals)⁻¹ *ᵥ eigvals) =
      (1 / (1 - η * α * ∑ j, eigvals j)) • (fun _ : Fin d ↦ (1 : ℝ)) := by
  let D₀ := Matrix.diagonal eigvals
  have heig_unit : IsUnit eigvals :=
    Pi.isUnit_iff.mpr fun j ↦ Ne.isUnit (heig_pos j).ne'
  have hD₀_unit : IsUnit D₀ := Matrix.isUnit_diagonal.mpr heig_unit
  have hD₀_mul : D₀⁻¹ *ᵥ eigvals = fun _ : Fin d ↦ (1 : ℝ) := by
    ext j
    rw [Matrix.inv_diagonal, Matrix.mulVec_diagonal]
    exact congrFun (Ring.inverse_mul_cancel eigvals heig_unit) j
  have hmul_D₀ : eigvals ᵥ* D₀⁻¹ = fun _ : Fin d ↦ (1 : ℝ) := by
    ext j
    rw [Matrix.inv_diagonal, Matrix.vecMul_diagonal]
    exact congrFun (Ring.mul_inverse_cancel eigvals heig_unit) j
  have hdot : (eigvals ᵥ* D₀⁻¹) ⬝ᵥ eigvals = ∑ j, eigvals j := by
    rw [hmul_D₀, dotProduct]
    simp
  have hdot_one : eigvals ⬝ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = ∑ j, eigvals j := by
    simp [dotProduct]
  have hdot_right : eigvals ⬝ᵥ (D₀⁻¹ *ᵥ eigvals) = ∑ j, eigvals j := by
    rw [hD₀_mul, hdot_one]
  have hscalar : 1 + (-(α * η)) * (eigvals ⬝ᵥ (D₀⁻¹ *ᵥ eigvals)) ≠ 0 := by
    rw [hdot_right]
    intro hzero
    apply hdenom
    linarith
  have hvmv :
      (Matrix.vecMulVec (fun _ : Fin d ↦ (1 : ℝ)) (eigvals ᵥ* D₀⁻¹)) *ᵥ eigvals =
        ((eigvals ᵥ* D₀⁻¹) ⬝ᵥ eigvals) • (fun _ : Fin d ↦ (1 : ℝ)) := by
    ext j
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      one_mul, mul_one]
  have hsub :
      Matrix.diagonal eigvals - (α * η) • Matrix.vecMulVec eigvals eigvals =
        D₀ + (-(α * η)) • Matrix.vecMulVec eigvals eigvals := by
    rw [sub_eq_add_neg, neg_smul]
  rw [hsub, Matrix.sherman_morrison_inv_add_smul_vecMulVec hD₀_unit (-(α * η)) hscalar,
    Matrix.sub_mulVec, hD₀_mul, Matrix.smul_mulVec, hvmv, hdot, hdot_one]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  set S : ℝ := ∑ k, eigvals k
  set D : ℝ := 1 - α * η * S
  have hD : D ≠ 0 := by
    intro hzero; apply hdenom; dsimp [D, S] at hzero; linarith
  have hD1 : 1 - η * α * S = D := by dsimp [D]; ring
  have hD2 : 1 + -(α * η) * S = D := by dsimp [D]; ring
  rw [hD1, hD2, one_div]
  calc 1 - -(α * η) / D * S
      = 1 + (α * η * S) * D⁻¹ := by ring
    _ = (D + α * η * S) * D⁻¹ := by rw [add_mul, mul_inv_cancel₀ hD]
    _ = D⁻¹ := by
          have hnum : D + α * η * S = 1 := by dsimp [D]; ring
          rw [hnum, one_mul]

/-- **Section 3.4 Repaired Theorem 3 (`varianceRiskContrib_le`)** (`arxiv.tex`, eqs. (512) & (554),
with the small-eigenvalue tail corrected from $\lambda_j$ to $\lambda_j^2$):
for $k^\star = |\{j : \lambda_j \ge \frac{1}{\eta N}\}|$ and
$k^\dagger = |\{j : \lambda_j \ge \frac{1}{\eta (s + N)}\}|$,
$$\frac{1}{\eta N^2}\left\langle \sum_{i=s}^{s+N-1}\bar{\mathbf{m}}_i,
\mathbf{1} - (\mathbf{1} - \eta\boldsymbol{\lambda})^N \right\rangle \le
\frac{\sigma^2}{1 - \eta\alpha\mathrm{tr}(\mathbf{H})}
\left(\frac{k^\star}{N} + 4\eta\sum_{k^\star \le j < k^\dagger}\lambda_j +
16\eta^2(s + N)\sum_{j \ge k^\dagger}\lambda_j^2\right).$$ -/
theorem varianceRiskContrib_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {α η σSq : ℝ} (hadm : IsAdmissibleStepsize H hH α η) (hσ : 0 ≤ σSq)
    (s : ℕ) {N : ℕ} (hN : 0 < N) :
    varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N ≤
      (σSq / (1 - η * α * H.trace)) *
        ((kStar (eigvalsH hH) η N : ℝ) / (N : ℝ) +
          4 * η *
            ∑ j ∈ Finset.univ.filter
              (fun j : Fin d ↦
                kStar (eigvalsH hH) η N ≤ j.val ∧ j.val < kDagger (eigvalsH hH) η s N),
              eigvalsH hH j +
          16 * η ^ 2 * ((s + N : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kDagger (eigvalsH hH) η s N ≤ j.val),
              eigvalsH hH j ^ 2) := by
  let lam := eigvalsH hH
  let B := sgdSurrogateMatrix lam α η
  have hη : 0 < η := hadm.2.1
  have h0 : ∀ j, 0 ≤ 1 - η * lam j := hadm.one_sub_eigval_nonneg
  have hle1 : ∀ j, 1 - η * lam j ≤ 1 := hadm.one_sub_eigval_le_one
  have hdenom : 0 < 1 - η * α * H.trace := hadm.one_sub_trace_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprof_nonneg : ∀ j, 0 ≤ tailRiskProfile lam η N j :=
    tailRiskProfile_nonneg h0 hle1 N
  have hcoord : ∀ j : Fin d,
      (1 / (η * (N : ℝ) ^ 2)) *
          ((∑ i ∈ Finset.Ico s (s + N), varianceIterate B lam η σSq i) j *
            tailRiskProfile lam η N j) ≤
        (σSq / (1 - η * α * H.trace)) *
          ((1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) *
            (1 - (1 - η * lam j) ^ N)) := by
    intro j
    rw [Finset.sum_apply]
    have hsum_i :
        (∑ i ∈ Finset.Ico s (s + N), varianceIterate B lam η σSq i j) ≤
          (N : ℝ) *
            ((η * σSq / (1 - η * α * H.trace)) * (1 - (1 - η * lam j) ^ (2 * (s + N)))) := by
      calc ∑ i ∈ Finset.Ico s (s + N), varianceIterate B lam η σSq i j
          ≤ ∑ _i ∈ Finset.Ico s (s + N),
              (η * σSq / (1 - η * α * H.trace)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ s + N := (Finset.mem_Ico.mp hi).2.le
            have hpow : (1 - η * lam j) ^ (2 * (s + N)) ≤ (1 - η * lam j) ^ (2 * i) :=
              pow_le_pow_of_le_one (h0 j) (hle1 j) (by omega)
            refine le_trans (varianceIterate_surrogate_le hH hadm hσ i j) ?_
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (N : ℝ) *
              ((η * σSq / (1 - η * α * H.trace)) * (1 - (1 - η * lam j) ^ (2 * (s + N)))) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    calc (1 / (η * (N : ℝ) ^ 2)) *
          ((∑ i ∈ Finset.Ico s (s + N), varianceIterate B lam η σSq i j) *
            tailRiskProfile lam η N j)
        ≤ (1 / (η * (N : ℝ) ^ 2)) *
            (((N : ℝ) *
                ((η * σSq / (1 - η * α * H.trace)) *
                  (1 - (1 - η * lam j) ^ (2 * (s + N))))) *
              tailRiskProfile lam η N j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_i (hprof_nonneg j))
            (by positivity)
      _ = (σSq / (1 - η * α * H.trace)) *
            ((1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) *
              (1 - (1 - η * lam j) ^ N)) := by
          rw [tailRiskProfile_apply]
          field_simp
  let S1 := Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N)
  let S2 := Finset.univ.filter
    (fun j : Fin d ↦ kStar lam η N ≤ j.val ∧ j.val < kDagger lam η s N)
  let S3 := Finset.univ.filter (fun j : Fin d ↦ kDagger lam η s N ≤ j.val)
  have hpart :
      (∑ j : Fin d,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) =
        (∑ j ∈ S1,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) +
        (∑ j ∈ S2,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) +
        (∑ j ∈ S3,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.val < kStar lam η N)
      (fun j ↦ (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) *
        (1 - (1 - η * lam j) ^ N))).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin d ↦ ¬j.val < kStar lam η N))
      (fun j : Fin d ↦ j.val < kDagger lam η s N)
      (fun j ↦ (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) *
        (1 - (1 - η * lam j) ^ N))).symm
    rw [hsplit1, hsplit2, ← add_assoc]
    simp only [S1, S2, S3, Finset.filter_filter, not_lt]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hkd_le := kStar_le_kDagger lam hη s hN
    omega
  have hS1_bound :
      (∑ j ∈ S1,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) ≤
        (kStar lam η N : ℝ) / (N : ℝ) := by
    have hcard : S1.card ≤ kStar lam η N := by
      calc S1.card ≤ (Finset.Iio (kStar lam η N)).card := by
            refine Finset.card_le_card_of_injOn Fin.val
              (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
        _ = kStar lam η N := Nat.card_Iio _
    have hinvN : 0 ≤ 1 / (N : ℝ) := by positivity
    calc ∑ j ∈ S1,
            (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)
        ≤ ∑ _j ∈ S1, (1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hb1 : 1 - (1 - η * lam j) ^ (2 * (s + N)) ≤ 1 := by
            have : 0 ≤ (1 - η * lam j) ^ (2 * (s + N)) := pow_nonneg (h0 j) _
            linarith
          have hb2 : 1 - (1 - η * lam j) ^ N ≤ 1 := by
            have : 0 ≤ (1 - η * lam j) ^ N := pow_nonneg (h0 j) _
            linarith
          have hb2_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ N := by
            have : (1 - η * lam j) ^ N ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
            linarith
          calc (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) *
                (1 - (1 - η * lam j) ^ N)
              ≤ (1 / (N : ℝ)) * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb1 hinvN) hb2 hb2_nonneg
                  (mul_nonneg hinvN zero_le_one)
            _ = 1 / (N : ℝ) := by ring
      _ ≤ (kStar lam η N : ℝ) / (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hN_pos.le
  have hS2_bound :
      (∑ j ∈ S2,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) ≤
        4 * η * ∑ j ∈ S2, lam j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb1 : 1 - (1 - η * lam j) ^ (2 * (s + N)) ≤ 1 := by
      have : 0 ≤ (1 - η * lam j) ^ (2 * (s + N)) := pow_nonneg (h0 j) _
      linarith
    have hb1_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ (2 * (s + N)) := by
      have : (1 - η * lam j) ^ (2 * (s + N)) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
      linarith
    have hb2 : 1 - (1 - η * lam j) ^ N ≤ (N : ℝ) * (η * lam j) := by
      have hb := one_sub_pow_le_mul (h0 j) (hle1 j) N
      linarith
    have hb2_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ N := by
      have : (1 - η * lam j) ^ N ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
      linarith
    have hprod :
        (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N) ≤
          η * lam j := by
      calc (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)
          ≤ (1 / (N : ℝ)) * 1 * ((N : ℝ) * (η * lam j)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2 hb2_nonneg
              (by positivity)
        _ = η * lam j := by field_simp
    linarith [mul_nonneg hη.le (eigvalsH_nonneg hH j)]
  have hS3_bound :
      (∑ j ∈ S3,
          (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) ≤
        16 * η ^ 2 * ((s + N : ℕ) : ℝ) * ∑ j ∈ S3, lam j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb1 : 1 - (1 - η * lam j) ^ (2 * (s + N)) ≤
        2 * ((s + N : ℕ) : ℝ) * (η * lam j) := by
      have hb := one_sub_pow_le_mul (h0 j) (hle1 j) (2 * (s + N))
      push_cast at hb ⊢
      linarith
    have hb1_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ (2 * (s + N)) := by
      have : (1 - η * lam j) ^ (2 * (s + N)) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
      linarith
    have hb2 : 1 - (1 - η * lam j) ^ N ≤ (N : ℝ) * (η * lam j) := by
      have hb := one_sub_pow_le_mul (h0 j) (hle1 j) N
      linarith
    have hb2_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ N := by
      have : (1 - η * lam j) ^ N ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
      linarith
    have hinvN : 0 ≤ 1 / (N : ℝ) := by positivity
    have hfac_nonneg : 0 ≤ 2 * ((s + N : ℕ) : ℝ) * (η * lam j) :=
      mul_nonneg (by positivity) (mul_nonneg hη.le (eigvalsH_nonneg hH j))
    have hprod :
        (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N) ≤
          2 * η ^ 2 * ((s + N : ℕ) : ℝ) * lam j ^ 2 := by
      calc (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)
          ≤ (1 / (N : ℝ)) * (2 * ((s + N : ℕ) : ℝ) * (η * lam j)) * ((N : ℝ) * (η * lam j)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 hinvN) hb2 hb2_nonneg
              (mul_nonneg hinvN hfac_nonneg)
        _ = 2 * η ^ 2 * ((s + N : ℕ) : ℝ) * lam j ^ 2 := by
            field_simp
    have hnonneg_tail : 0 ≤ η ^ 2 * ((s + N : ℕ) : ℝ) * lam j ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg η) (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith
  rw [varianceRiskContrib_def, dotProduct, Finset.mul_sum]
  calc ∑ j : Fin d,
        (1 / (η * (N : ℝ) ^ 2)) *
          ((∑ i ∈ Finset.Ico s (s + N), varianceIterate B lam η σSq i) j *
            tailRiskProfile lam η N j)
      ≤ ∑ j : Fin d,
          (σSq / (1 - η * α * H.trace)) *
            ((1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (σSq / (1 - η * α * H.trace)) *
          ∑ j : Fin d,
            (1 / (N : ℝ)) * (1 - (1 - η * lam j) ^ (2 * (s + N))) * (1 - (1 - η * lam j) ^ N) := by
        rw [← Finset.mul_sum]
    _ ≤ (σSq / (1 - η * α * H.trace)) *
          ((kStar lam η N : ℝ) / (N : ℝ) +
            4 * η * ∑ j ∈ S2, lam j +
            16 * η ^ 2 * ((s + N : ℕ) : ℝ) * ∑ j ∈ S3, lam j ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hpart]
        linarith

/-- **Combined Single-Sample Tail-Averaged SGD Excess-Risk Bound** (`arXiv:2506.15535v1`,
Sections 3.2–3.4, with the repaired $\lambda_j^2$ variance tail):
under Gaussian inputs $\mathbf{x}_t \sim \mathcal{N}(\mathbf{0}, \mathbf{H})$ and independent
noise $\varepsilon_t \sim \mathcal{N}(0, \sigma^2)$ with admissible stepsize
$0 < \eta$, $\eta \lambda_j \le 1$, and $2 \eta \mathrm{tr}(\mathbf{H}) < 1$, the expected excess
risk $\mathbb{E}[L(\bar{\mathbf{w}}_{s:s+N})] - \frac{\sigma^2}{2}$ is bounded by the sum of the
Theorem 1 bias bound (with $\alpha = 2$) and the repaired Theorem 3 variance bound. -/
theorem integral_mseRisk_tailAverage_excess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σSq η : ℝ} (hσ : 0 ≤ σSq) (hadm : IsAdmissibleStepsize H hH 2 η)
    (wStar : EuclideanSpace ℝ (Fin d)) {W0 : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Eps : ℕ → Ω → ℝ}
    (hW0 : MemLp W0 2 P)
    (hLaw : ∀ t : ℕ, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).prod
        (gaussianReal 0 σSq.toNNReal)) P)
    (hindep_pair : ∀ i t, i ≤ t →
      IndepFun (fun ω ↦ (X t ω, Eps t ω))
        (fun ω ↦ (sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) i,
          sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) t)) P)
    (s : ℕ) {N : ℕ} (hN : 0 < N) :
    (∫ ω, mseRisk H σSq wStar
        (tailAverage
          (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω) t) s N) ∂P) -
      σSq / 2 ≤
      ((1 / (η ^ 2 * (N : ℝ) ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
            (1 - η * eigvalsH hH j) ^ (2 * s) *
              diagVec (rotatedCov (eigenbasisMatrix hH)
                (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j / eigvalsH hH j +
        4 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
            (1 - η * eigvalsH hH j) ^ (2 * s) * eigvalsH hH j *
              diagVec (rotatedCov (eigenbasisMatrix hH)
                (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j +
        (2 *
            (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
                diagVec (rotatedCov (eigenbasisMatrix hH)
                  (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j *
                    diagVec (rotatedCov (eigenbasisMatrix hH)
                      (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j) /
          (η * (N : ℝ) * (1 - η * 2 * H.trace))) *
          (((kStar (eigvalsH hH) η N : ℝ) +
              4 * η ^ 2 * (N : ℝ) ^ 2 *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j ^ 2) / (N : ℝ))) +
      (σSq / (1 - η * 2 * H.trace)) *
        ((kStar (eigvalsH hH) η N : ℝ) / (N : ℝ) +
          4 * η *
            ∑ j ∈ Finset.univ.filter
              (fun j : Fin d ↦
                kStar (eigvalsH hH) η N ≤ j.val ∧ j.val < kDagger (eigvalsH hH) η s N),
              eigvalsH hH j +
          16 * η ^ 2 * ((s + N : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kDagger (eigvalsH hH) η s N ≤ j.val),
              eigvalsH hH j ^ 2) := by
  let m0 := diagVec (rotatedCov (eigenbasisMatrix hH)
    (secondMomentMatrix P fun ω ↦ W0 ω - wStar))
  have hm0 : ∀ j, 0 ≤ m0 j := fun j ↦ by
    dsimp only [m0]
    rw [diagVec_apply, rotatedCov_def, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, secondMomentMatrix_apply,
      Finset.sum_mul]
    have hE0 : MemLp (fun ω ↦ W0 ω - wStar) 2 P := hW0.sub (memLp_const wStar)
    have hint : ∀ k l : Fin d,
        Integrable (fun ω ↦ (eigenbasisMatrix hH k j *
          ((W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l)) *
          eigenbasisMatrix hH l j) P := fun k l ↦ by
      have hkl := ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hE0).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hE0)
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hkl.const_mul (eigenbasisMatrix hH k j * eigenbasisMatrix hH l j))
    have hrew :
        (∑ l : Fin d, ∑ k : Fin d,
          eigenbasisMatrix hH k j *
            (∫ ω, (W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l ∂P) *
            eigenbasisMatrix hH l j) =
        ∫ ω, (∑ k : Fin d, eigenbasisMatrix hH k j * (W0 ω - wStar).ofLp k) ^ 2 ∂P := by
      have hlin :
          (∑ l : Fin d, ∑ k : Fin d,
            eigenbasisMatrix hH k j *
              (∫ ω, (W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l ∂P) *
              eigenbasisMatrix hH l j) =
          ∑ l : Fin d, ∑ k : Fin d,
            ∫ ω, (eigenbasisMatrix hH k j *
              ((W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l)) *
              eigenbasisMatrix hH l j ∂P := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← integral_const_mul, ← integral_mul_const]
      have hinner :
          (∑ l : Fin d, ∑ k : Fin d,
            ∫ ω, (eigenbasisMatrix hH k j *
              ((W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l)) *
              eigenbasisMatrix hH l j ∂P) =
          ∑ l : Fin d, ∫ ω, ∑ k : Fin d,
            (eigenbasisMatrix hH k j *
              ((W0 ω - wStar).ofLp k * (W0 ω - wStar).ofLp l)) *
              eigenbasisMatrix hH l j ∂P :=
        Finset.sum_congr rfl fun l _ ↦
          (integral_sum_of_integrable Finset.univ fun k _ ↦ hint k l).symm
      rw [hlin, hinner, ← integral_sum_of_integrable Finset.univ fun l _ ↦
        integrable_sum_of_integrable Finset.univ fun k _ ↦ hint k l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hmain := integral_mseRisk_tailAverage_le_bias_add_variance hH hσ hadm
    wStar hLaw hindep_pair hW0 s hN
  dsimp only at hmain
  have hbias_dom := biasRiskContrib_le_surrogate
    (sgdDiagMatrix1_nonneg (eigvalsH_nonneg hH) η)
    (sgdDiagMatrix1_le_surrogate (eigvalsH_nonneg hH) η)
    hm0 hadm.2.1 hadm.one_sub_eigval_nonneg hadm.one_sub_eigval_le_one s N
  have hvar_dom := varianceRiskContrib_le_surrogate
    (sgdDiagMatrix1_nonneg (eigvalsH_nonneg hH) η)
    (sgdDiagMatrix1_le_surrogate (eigvalsH_nonneg hH) η)
    (eigvalsH_nonneg hH) hadm.2.1 hσ hadm.one_sub_eigval_nonneg
    hadm.one_sub_eigval_le_one s N
  have hbias := biasRiskContrib_le hH hadm hm0 s hN
  have hvar := varianceRiskContrib_le hH hadm hσ s hN
  linarith

end VarianceBounds

/-! ### 2. Counterexample to Printed Section 3.4 Tail Power & Non-Degenerate Witness -/

section CounterexampleAndWitness

/-- **Counterexample to Section 3.4 Printed Theorem 3 (`arxiv.tex`, eqs. (512) & (554))**:
in dimension $d = 1$ with $\mathbf{H} = 100\,\mathbf{I}_1$, $\sigma^2 = 1$, $\alpha = 2$,
$\eta = 1/300$, $s = 1$, and $N = 1$, all standing and local assumptions hold
($\mathbf{H} \succ 0$, $\eta \lambda_0 = 1/3 \le 1$,
$\eta \alpha \mathrm{tr}(\mathbf{H}) = 2/3 < 1$,
and $\lambda_0 = 100 < \frac{1}{\eta(s+N)} = 150$, so $k^\star = k^\dagger = 0$).
The exact surrogate variance risk contribution is $100/900 = 1/9$, whereas the printed bound with
$\lambda_j$ instead of $\lambda_j^2$ evaluates to $96/900 = 8/75 < 100/900$. -/
theorem printed_theorem3_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
    let hH : H.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
    let η : ℝ := 1 / 300
    let α : ℝ := 2
    let σSq : ℝ := 1
    let s : ℕ := 1
    let N : ℕ := 1
    IsAdmissibleStepsize H hH α η ∧
      kStar (eigvalsH hH) η N = 0 ∧
      kDagger (eigvalsH hH) η s N = 0 ∧
      varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N =
        100 / 900 ∧
      (σSq / (1 - η * α * H.trace)) *
          ((kStar (eigvalsH hH) η N : ℝ) / (N : ℝ) +
            4 * η *
              ∑ j ∈ Finset.univ.filter
                (fun j : Fin 1 ↦
                  kStar (eigvalsH hH) η N ≤ j.val ∧ j.val < kDagger (eigvalsH hH) η s N),
                eigvalsH hH j +
            16 * η ^ 2 * ((s + N : ℕ) : ℝ) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ kDagger (eigvalsH hH) η s N ≤ j.val),
                eigvalsH hH j) <
        varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N := by
  intro H hH η α σSq s N
  have htr : H.trace = 100 := by
    simp [H, Matrix.trace]
  have heig0 : eigvalsH hH 0 = 100 := by
    have hsum := sum_eigvalsH_eq_trace hH
    simp only [Fin.sum_univ_one] at hsum
    linarith
  have hadm : IsAdmissibleStepsize H hH α η := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, ?_⟩
    · fin_cases j
      simp only [Fin.zero_eta]
      rw [heig0]
      dsimp only [η]
      norm_num
    · rw [htr]
      dsimp only [η, α]
      norm_num
  have hkStar : kStar (eigvalsH hH) η N = 0 := by
    rw [kStar_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    simp only [Fin.zero_eta]
    rw [heig0]
    dsimp only [η, N]
    norm_num
  have hkDagger : kDagger (eigvalsH hH) η s N = 0 := by
    rw [kDagger_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    simp only [Fin.zero_eta]
    rw [heig0]
    dsimp only [η, s, N]
    norm_num
  have hvar_val :
      varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N =
        100 / 900 := by
    rw [varianceRiskContrib_def]
    have hsum1 :
        (∑ i ∈ Finset.Ico s (s + N),
          varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq i) =
          varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq 1 := by
      dsimp only [s, N]
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    rw [hsum1, dotProduct, Fin.sum_univ_one, varianceIterate_succ, varianceIterate_zero,
      Matrix.mulVec_zero, zero_add, Pi.smul_apply, smul_eq_mul, tailRiskProfile_apply, heig0]
    dsimp only [η, σSq, N]
    norm_num
  refine ⟨hadm, hkStar, hkDagger, hvar_val, ?_⟩
  rw [hkStar, hkDagger, htr, hvar_val]
  have hsum0 :
      (∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ 0 ≤ j.val), eigvalsH hH j) = eigvalsH hH 0 := by
    have huniv : Finset.univ.filter (fun j : Fin 1 ↦ 0 ≤ j.val) = {0} := by
      ext j; fin_cases j; simp
    rw [huniv, Finset.sum_singleton]
  rw [hsum0, heig0]
  simp only [Nat.cast_zero, zero_div, zero_add]
  dsimp only [η, α, σSq, s, N]
  norm_num

/-- **Non-Degenerate $d = 2$ Witness**:
instantiates the full bias and variance risk bounds in dimension $d = 2$ on
$\mathbf{H} = \mathrm{diag}(1, 1/4) \succ 0$ with $\alpha = 2$, $\eta = 1/4$, $\sigma^2 = 1$,
$s = 2$, $N = 2$, and $\tilde{\mathbf{m}}_0 = (1, 1)$, verifying joint consistency of
`IsAdmissibleStepsize` with non-trivial spectral band cutoffs $k^\star = 0 < k^\dagger = 1$
and strictly positive excess risk bounds. -/
theorem nonvacuous_d2_excess_risk_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
    let hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    let η : ℝ := 1 / 4
    let α : ℝ := 2
    let σSq : ℝ := 1
    let s : ℕ := 2
    let N : ℕ := 2
    let m0 : Fin 2 → ℝ := ![1, 1]
    IsAdmissibleStepsize H hH α η ∧
      kStar (eigvalsH hH) η N = 0 ∧
      kDagger (eigvalsH hH) η s N = 1 ∧
      0 < varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N ∧
      0 < biasRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) m0 η s N := by
  intro H hH η α σSq s N m0
  have htr : H.trace = 5 / 4 := by
    simp [H, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hsum_eig : eigvalsH hH 0 + eigvalsH hH 1 = 5 / 4 := by
    have h := sum_eigvalsH_eq_trace hH
    rw [Fin.sum_univ_two, htr] at h
    exact h
  have hanti : eigvalsH hH 1 ≤ eigvalsH hH 0 := eigvalsH_antitone hH (by decide)
  have hprod_eig : eigvalsH hH 0 * eigvalsH hH 1 = 1 / 4 := by
    have hspec := congrArg Matrix.det (spectral_decomp_H hH)
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      eigenbasisMatrix_mul_transpose hH, Matrix.det_one, one_mul, Matrix.det_diagonal,
      Fin.prod_univ_two] at hspec
    norm_num at hspec
    exact hspec.symm
  have heig0 : eigvalsH hH 0 = 1 := by
    have hsq : (eigvalsH hH 0 - 1) * (eigvalsH hH 0 - 1 / 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp hsq with h0 | h14
    · linarith
    · exfalso; linarith
  have heig1 : eigvalsH hH 1 = 1 / 4 := by linarith
  have hadm : IsAdmissibleStepsize H hH α η := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, ?_⟩
    · fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one]
         try rw [heig0]
         try rw [heig1]
         dsimp only [η]
         norm_num)
    · rw [htr]
      dsimp only [η, α]
      norm_num
  have hkStar : kStar (eigvalsH hH) η N = 0 := by
    rw [kStar_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one]
       try rw [heig0]
       try rw [heig1]
       dsimp only [η, N]
       norm_num)
  have hkDagger : kDagger (eigvalsH hH) η s N = 1 := by
    have hsub :
        (Finset.univ.filter fun j : Fin 2 ↦
          1 / (η * ((s + N : ℕ) : ℝ)) ≤ eigvalsH hH j) = {0} := by
      ext j
      fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, one_ne_zero]
      · dsimp only [η, s, N]; norm_num; linarith
      · dsimp only [η, s, N]; norm_num; linarith
    rw [kDagger_def, hsub, Finset.card_singleton]
  have hB0 : ∀ a b, 0 ≤ sgdSurrogateMatrix (eigvalsH hH) α η a b :=
    sgdSurrogateMatrix_nonneg (eigvalsH_nonneg hH) (by norm_num)
  have hvar_pos :
      0 < varianceRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq s N := by
    rw [varianceRiskContrib_def]
    refine mul_pos (by dsimp only [η, N]; positivity) ?_
    rw [dotProduct, Fin.sum_univ_two]
    have ht0 : 0 < tailRiskProfile (eigvalsH hH) η N 0 := by
      rw [tailRiskProfile_apply, heig0]; dsimp only [η, N]; norm_num
    have ht1 : 0 ≤ tailRiskProfile (eigvalsH hH) η N 1 := by
      rw [tailRiskProfile_apply, heig1]; dsimp only [η, N]; norm_num
    have hv0 : 0 < (∑ i ∈ Finset.Ico s (s + N),
        varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq i) 0 := by
      rw [Finset.sum_apply]
      have hmem : s ∈ Finset.Ico s (s + N) := by dsimp only [s, N]; decide
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i ↦
          varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq i 0)
        (fun i _ ↦ varianceIterate_nonneg hB0 (eigvalsH_nonneg hH) η (by norm_num) i 0) hmem)
      dsimp only [s]
      rw [varianceIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heig0]
      have hterm0 : 0 ≤ ((sgdSurrogateMatrix (eigvalsH hH) α η) *ᵥ
          varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq 1) 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB0 0 k)
          (varianceIterate_nonneg hB0 (eigvalsH_nonneg hH) η (by norm_num) 1 k)
      dsimp only [η, σSq]
      linarith
    have hv1 : 0 ≤ (∑ i ∈ Finset.Ico s (s + N),
        varianceIterate (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) η σSq i) 1 := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦
        varianceIterate_nonneg hB0 (eigvalsH_nonneg hH) η (by norm_num) i 1
    nlinarith
  have hbias_pos :
      0 < biasRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) m0 η s N := by
    have hm0_nonneg : ∀ j, 0 ≤ m0 j := fun j ↦ by
      dsimp only [m0]
      fin_cases j <;> norm_num
    rw [biasRiskContrib_def]
    refine mul_pos (by dsimp only [η, N]; positivity) ?_
    rw [dotProduct, Fin.sum_univ_two]
    have ht0 : 0 < tailRiskProfile (eigvalsH hH) η N 0 := by
      rw [tailRiskProfile_apply, heig0]; dsimp only [η, N]; norm_num
    have ht1 : 0 ≤ tailRiskProfile (eigvalsH hH) η N 1 := by
      rw [tailRiskProfile_apply, heig1]; dsimp only [η, N]; norm_num
    have hb0 : 0 < (∑ i ∈ Finset.Ico s (s + N),
        biasIterate (sgdSurrogateMatrix (eigvalsH hH) α η) m0 i) 0 := by
      rw [Finset.sum_apply]
      have hmem : s ∈ Finset.Ico s (s + N) := by dsimp only [s, N]; decide
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i ↦ biasIterate (sgdSurrogateMatrix (eigvalsH hH) α η) m0 i 0)
        (fun i _ ↦ biasIterate_nonneg hB0 hm0_nonneg i 0) hmem)
      have hD_le := biasIterate_le_of_entrywise_le
        (A := decayDiagMatrix (eigvalsH hH) η)
        (B := sgdSurrogateMatrix (eigvalsH hH) α η)
        (decayDiagMatrix_nonneg (eigvalsH hH) η)
        (fun a b ↦ decayDiagMatrix_le_surrogate (eigvalsH_nonneg hH) (by norm_num) a b)
        hm0_nonneg s 0
      rw [biasIterate_def, decayDiagMatrix_pow_mulVec, heig0] at hD_le
      have hpos_d : 0 < (1 - η * 1) ^ (2 * s) * m0 0 := by
        dsimp only [η, s, m0]; norm_num
      linarith
    have hb1 : 0 ≤ (∑ i ∈ Finset.Ico s (s + N),
        biasIterate (sgdSurrogateMatrix (eigvalsH hH) α η) m0 i) 1 := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ biasIterate_nonneg hB0 hm0_nonneg i 1
    nlinarith
  exact ⟨hadm, hkStar, hkDagger, hvar_pos, hbias_pos⟩

end CounterexampleAndWitness

/-! ### 3. Mini-Batch Bias and Variance Excess-Risk Bounds -/

section MiniBatchBounds

/-- **Mini-Batch Bias Risk Contribution Bound** (`arxiv.tex`, Section 3.4 Remark & Appendix B,
eq. (644)): for batch size $b \ge 1$ and admissible stepsize $\eta$ with parameter $\alpha = 2/b$,
the mini-batch bias risk contribution with transition matrix $\mathbf{A}_b$ satisfies the Theorem 1
upper bound with $\alpha = 2/b$. -/
theorem biasRiskContrib_sgdDiagMatrixBatch_le {d b : ℕ} (hb : 0 < b)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {η : ℝ} (hadm : IsAdmissibleStepsize H hH (2 / (b : ℝ)) η)
    {m0 : Fin d → ℝ} (hm0 : ∀ j, 0 ≤ m0 j) (s : ℕ) {N : ℕ} (hN : 0 < N) :
    biasRiskContrib (sgdDiagMatrixBatch (eigvalsH hH) η b) (eigvalsH hH) m0 η s N ≤
      (1 / (η ^ 2 * (N : ℝ) ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
            (1 - η * eigvalsH hH j) ^ (2 * s) * m0 j / eigvalsH hH j +
        4 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
            (1 - η * eigvalsH hH j) ^ (2 * s) * eigvalsH hH j * m0 j +
        ((2 / (b : ℝ)) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
                m0 j +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j * m0 j) /
          (η * (N : ℝ) * (1 - η * (2 / (b : ℝ)) * H.trace))) *
          (((kStar (eigvalsH hH) η N : ℝ) +
              4 * η ^ 2 * (N : ℝ) ^ 2 *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j ^ 2) / (N : ℝ)) := by
  exact le_trans
    (biasRiskContrib_le_surrogate
      (sgdDiagMatrixBatch_nonneg (eigvalsH_nonneg hH) η hb)
      (sgdDiagMatrixBatch_le_surrogate (eigvalsH_nonneg hH) η hb)
      hm0 hadm.2.1 hadm.one_sub_eigval_nonneg hadm.one_sub_eigval_le_one s N)
    (biasRiskContrib_le hH hadm hm0 s hN)

/-- **Mini-Batch Variance Risk Contribution Bound** (`arxiv.tex`, Section 3.4 Remark & Appendix B,
eq. (644)): for batch size $b \ge 1$ and admissible stepsize $\eta$ with parameter $\alpha = 2/b$,
the mini-batch variance risk contribution with transition matrix $\mathbf{A}_b$ and scaled
noise variance $\sigma^2 / b$ satisfies the repaired Theorem 3 upper bound with $\alpha = 2/b$
and $\sigma^2 / b$. -/
theorem varianceRiskContrib_sgdDiagMatrixBatch_le {d b : ℕ} (hb : 0 < b)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {η σSq : ℝ} (hadm : IsAdmissibleStepsize H hH (2 / (b : ℝ)) η) (hσ : 0 ≤ σSq)
    (s : ℕ) {N : ℕ} (hN : 0 < N) :
    varianceRiskContrib (sgdDiagMatrixBatch (eigvalsH hH) η b) (eigvalsH hH)
        η (σSq / (b : ℝ)) s N ≤
      ((σSq / (b : ℝ)) / (1 - η * (2 / (b : ℝ)) * H.trace)) *
        ((kStar (eigvalsH hH) η N : ℝ) / (N : ℝ) +
          4 * η *
            ∑ j ∈ Finset.univ.filter
              (fun j : Fin d ↦
                kStar (eigvalsH hH) η N ≤ j.val ∧ j.val < kDagger (eigvalsH hH) η s N),
              eigvalsH hH j +
          16 * η ^ 2 * ((s + N : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kDagger (eigvalsH hH) η s N ≤ j.val),
              eigvalsH hH j ^ 2) := by
  have hσ_batch : 0 ≤ σSq / (b : ℝ) := div_nonneg hσ (Nat.cast_nonneg b)
  exact le_trans
    (varianceRiskContrib_le_surrogate
      (sgdDiagMatrixBatch_nonneg (eigvalsH_nonneg hH) η hb)
      (sgdDiagMatrixBatch_le_surrogate (eigvalsH_nonneg hH) η hb)
      (eigvalsH_nonneg hH) hadm.2.1 hσ_batch
      hadm.one_sub_eigval_nonneg hadm.one_sub_eigval_le_one s N)
    (varianceRiskContrib_le hH hadm hσ_batch s hN)

end MiniBatchBounds

/-! ### 4. Full Stochastic Non-Degenerate Witness -/

section StochasticWitness

private lemma sgdErrorIterate1_factors_range {d : ℕ} (η : ℝ) (e0 : EuclideanSpace ℝ (Fin d))
    (t m : ℕ) (hm : m ≤ t) :
    ∃ g : (Finset.range t → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d),
      Measurable g ∧
      ∀ ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ,
        sgdErrorIterate1 η (fun r ↦ (ω r).1) (fun r ↦ (ω r).2) e0 m =
          g (fun r : Finset.range t ↦ ω r.1) := by
  induction m with
  | zero =>
    exact ⟨fun _ ↦ e0, measurable_const, fun _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨gm, hgm_meas, hgm_eq⟩ := ih (Nat.le_of_succ_le hm)
    have hm_mem : m ∈ Finset.range t := Finset.mem_range.mpr (by omega)
    have hmeas :
        Measurable (fun u : Finset.range t → EuclideanSpace ℝ (Fin d) × ℝ ↦
          sgdErrorStep1 η (u ⟨m, hm_mem⟩).1 (u ⟨m, hm_mem⟩).2 (gm u)) := by
      simp_rw [sgdErrorStep1_def]
      fun_prop
    exact ⟨_, hmeas, fun ω ↦ by rw [sgdErrorIterate1_succ, hgm_eq ω]⟩

/-- **Full Stochastic Non-Degenerate Witness (`nonvacuous_stochastic_excess_risk_witness`)**:
instantiates `integral_mseRisk_tailAverage_excess_le` on the genuine infinite-product probability
space $\Omega = \mathbb{N} \to \mathbb{R}^2 \times \mathbb{R}$ with i.i.d. observations
$(\mathbf{x}_t, \varepsilon_t) \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}(1, 1/4)) \otimes
\mathcal{N}(0, 1)$, verifying every probability, integrability, distributional, independence, and
stepsize admissibility hypothesis simultaneously alongside the resulting excess-risk bound. -/
theorem nonvacuous_stochastic_excess_risk_witness :
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2) × ℝ
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
    let hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    let P : Measure Ω :=
      Measure.infinitePi fun _ : ℕ ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H).prod (gaussianReal 0 1)
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ (ω t).1
    let Eps : ℕ → Ω → ℝ := fun t ω ↦ (ω t).2
    let wStar : EuclideanSpace ℝ (Fin 2) := 0
    let W0 : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let σSq : ℝ := 1
    let η : ℝ := 1 / 4
    let s : ℕ := 2
    let N : ℕ := 2
    IsProbabilityMeasure P ∧
      H.PosSemidef ∧
      0 ≤ σSq ∧
      IsAdmissibleStepsize H hH 2 η ∧
      MemLp W0 2 P ∧
      (∀ t : ℕ, HasLaw (fun ω ↦ (X t ω, Eps t ω))
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H).prod
          (gaussianReal 0 σSq.toNNReal)) P) ∧
      (∀ i t, i ≤ t →
        IndepFun (fun ω ↦ (X t ω, Eps t ω))
          (fun ω ↦ (sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) i,
            sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) t)) P) ∧
      0 < N ∧
      ((∫ ω, mseRisk H σSq wStar
          (tailAverage
            (fun t ↦ sgdIterate1 wStar η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω) t) s N) ∂P) -
        σSq / 2 ≤
        ((1 / (η ^ 2 * (N : ℝ) ^ 2)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < kStar (eigvalsH hH) η N),
              (1 - η * eigvalsH hH j) ^ (2 * s) *
                diagVec (rotatedCov (eigenbasisMatrix hH)
                  (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j / eigvalsH hH j +
          4 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ kStar (eigvalsH hH) η N ≤ j.val),
              (1 - η * eigvalsH hH j) ^ (2 * s) * eigvalsH hH j *
                diagVec (rotatedCov (eigenbasisMatrix hH)
                  (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j +
          (2 *
              (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < kStar (eigvalsH hH) η N),
                  diagVec (rotatedCov (eigenbasisMatrix hH)
                    (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j +
                2 * ((s + N : ℕ) : ℝ) * η *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ kStar (eigvalsH hH) η N ≤ j.val),
                    eigvalsH hH j *
                      diagVec (rotatedCov (eigenbasisMatrix hH)
                        (secondMomentMatrix P fun ω ↦ W0 ω - wStar)) j) /
            (η * (N : ℝ) * (1 - η * 2 * H.trace))) *
            (((kStar (eigvalsH hH) η N : ℝ) +
                4 * η ^ 2 * (N : ℝ) ^ 2 *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ kStar (eigvalsH hH) η N ≤ j.val),
                    eigvalsH hH j ^ 2) / (N : ℝ))) +
        (σSq / (1 - η * 2 * H.trace)) *
          ((kStar (eigvalsH hH) η N : ℝ) / (N : ℝ) +
            4 * η *
              ∑ j ∈ Finset.univ.filter
                (fun j : Fin 2 ↦
                  kStar (eigvalsH hH) η N ≤ j.val ∧ j.val < kDagger (eigvalsH hH) η s N),
                eigvalsH hH j +
            16 * η ^ 2 * ((s + N : ℕ) : ℝ) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ kDagger (eigvalsH hH) η s N ≤ j.val),
                eigvalsH hH j ^ 2)) := by
  intro Ω H hH P X Eps wStar W0 σSq η s N
  have hprob : IsProbabilityMeasure P := inferInstance
  have hσ : 0 ≤ σSq := by dsimp only [σSq]; norm_num
  have hadm : IsAdmissibleStepsize H hH 2 η := by
    have htr : H.trace = 5 / 4 := by
      simp [H, Matrix.trace, Fin.sum_univ_two]
      norm_num
    refine ⟨by norm_num, by dsimp only [η]; norm_num, fun j ↦ ?_, ?_⟩
    · have hle := eigvalsH_le_trace hH j
      rw [htr] at hle
      dsimp only [η]
      linarith
    · rw [htr]
      dsimp only [η]
      norm_num
  have hW0 : MemLp W0 2 P := memLp_const (WithLp.toLp 2 ![1, 1])
  have hLaw : ∀ t : ℕ, HasLaw (fun ω ↦ (X t ω, Eps t ω))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H).prod
        (gaussianReal 0 σSq.toNNReal)) P := by
    intro t
    refine ⟨(measurable_pi_apply t).aemeasurable, ?_⟩
    simpa [X, Eps, P, σSq, Real.toNNReal_one] using
      Measure.infinitePi_map_eval
        (fun _ : ℕ ↦
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H).prod (gaussianReal 0 1)) t
  have hindep_pair : ∀ i t, i ≤ t →
      IndepFun (fun ω ↦ (X t ω, Eps t ω))
        (fun ω ↦ (sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) i,
          sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) t)) P := by
    intro i t hit
    have hiIndep : iIndepFun (fun (k : ℕ) (ω : Ω) ↦ ω k) P :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hdisj : Disjoint ({t} : Finset ℕ) (Finset.range t) :=
      Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
    have hind_sets := hiIndep.indepFun_finset ({t} : Finset ℕ) (Finset.range t)
      hdisj fun k ↦ measurable_pi_apply k
    have hind_tY :
        IndepFun (fun ω : Ω ↦ ω t) (fun ω : Ω ↦ fun r : Finset.range t ↦ ω r.1) P :=
      hind_sets.comp
        (φ := fun f : ({t} : Finset ℕ) → EuclideanSpace ℝ (Fin 2) × ℝ ↦
          f ⟨t, Finset.mem_singleton_self t⟩)
        (ψ := id)
        (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
        measurable_id
    obtain ⟨gi, hgi_meas, hgi_eq⟩ :=
      sgdErrorIterate1_factors_range η (WithLp.toLp 2 ![1, 1] - 0) t i hit
    obtain ⟨gt, hgt_meas, hgt_eq⟩ :=
      sgdErrorIterate1_factors_range η (WithLp.toLp 2 ![1, 1] - 0) t t le_rfl
    have hind_comp := hind_tY.comp measurable_id (hgi_meas.prodMk hgt_meas)
    have hfst : (id ∘ fun ω : Ω ↦ ω t) = fun ω ↦ (X t ω, Eps t ω) := rfl
    have hsnd :
        ((fun u ↦ (gi u, gt u)) ∘ fun ω : Ω ↦ fun r : Finset.range t ↦ ω r.1) =
          fun ω ↦ (sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) i,
            sgdErrorIterate1 η (fun r ↦ X r ω) (fun r ↦ Eps r ω) (W0 ω - wStar) t) := by
      funext ω
      exact congrArg₂ Prod.mk (hgi_eq ω).symm (hgt_eq ω).symm
    rwa [hfst, hsnd] at hind_comp
  have hN : 0 < N := by dsimp only [N]; norm_num
  have hineq := integral_mseRisk_tailAverage_excess_le hH hσ hadm wStar hW0 hLaw hindep_pair s hN
  exact ⟨hprob, hH, hσ, hadm, hW0, hLaw, hindep_pair, hN, hineq⟩

end StochasticWitness

end Papers.arxiv_2506_15535
