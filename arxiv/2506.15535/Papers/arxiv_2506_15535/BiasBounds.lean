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

public import Papers.arxiv_2506_15535.MiniBatchRecursion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surrogate Domination and Bias Excess-Risk Bounds

Formalizes Sections 3.1, 3.3, and Appendix A of Meterez et al. (`arXiv:2506.15535v1`),
establishing entrywise domination $\mathbf{A}_1 \le \mathbf{A}(2)$ (Lemma 2), iterate and risk
monotonicity under entrywise transition matrix bounds, the cumulative feedback bound (Lemma 3),
the bias iterate bound (Theorem 2), the trace-drop bound (Lemma 4), and the bias excess-risk
bound (Theorem 1).

## Main declarations

- `sgdDiagMatrix1_le_surrogate`: Lemma 2 entrywise bound
  $\mathbf{A}_1 \le \mathbf{A}(2)$.
- `biasIterate_le_of_entrywise_le`, `varianceIterate_le_of_entrywise_le`,
  `biasRiskContrib_le_surrogate`, `varianceRiskContrib_le_surrogate`: monotonicity of iterates
  and risk functionals under entrywise matrix domination.
- `sum_biasCoeff_le`: Lemma 3 cumulative scalar feedback bound.
- `biasIterate_surrogate_le`: Theorem 2 bias iterate bound.
- `biasSum_sub_le`: Lemma 4 bias trace-drop bound.
- `biasRiskContrib_le`: Theorem 1 bias risk contribution bound.

## Source correspondence

- `arxiv.tex` (`arXiv:2506.15535v1`), Sections 3.1, 3.3, and
  Appendix A.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2506_15535

lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - x ^ m ≤ (m : ℝ) * (1 - x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : x ^ (m + 1) = x ^ m * x := pow_succ x m
    have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
    have hdiff : (1 - x ^ m) * (1 - x) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    push_cast
    nlinarith

lemma tailRiskProfile_nonneg {d : ℕ} {eigvals : Fin d → ℝ} {η : ℝ}
    (h0 : ∀ j, 0 ≤ 1 - η * eigvals j) (h1 : ∀ j, 1 - η * eigvals j ≤ 1) (N : ℕ) (j : Fin d) :
    0 ≤ tailRiskProfile eigvals η N j := by
  rw [tailRiskProfile_apply]
  have hp : (1 - η * eigvals j) ^ N ≤ 1 := pow_le_one₀ (h0 j) (h1 j)
  linarith

lemma tailRiskProfile_le_one {d : ℕ} {eigvals : Fin d → ℝ} {η : ℝ}
    (h0 : ∀ j, 0 ≤ 1 - η * eigvals j) (N : ℕ) (j : Fin d) :
    tailRiskProfile eigvals η N j ≤ 1 := by
  rw [tailRiskProfile_apply]
  have hp : 0 ≤ (1 - η * eigvals j) ^ N := pow_nonneg (h0 j) N
  linarith

lemma decayDiagMatrix_nonneg {d : ℕ} (eigvals : Fin d → ℝ) (η : ℝ) (i j : Fin d) :
    0 ≤ decayDiagMatrix eigvals η i j := by
  rw [decayDiagMatrix_apply]
  split_ifs <;> positivity

lemma decayDiagMatrix_le_surrogate {d : ℕ} {eigvals : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) {α η : ℝ} (hα : 0 ≤ α) (i j : Fin d) :
    decayDiagMatrix eigvals η i j ≤ sgdSurrogateMatrix eigvals α η i j := by
  rw [decayDiagMatrix_apply, sgdSurrogateMatrix_apply]
  have hnonneg : 0 ≤ α * η ^ 2 * eigvals i * eigvals j := by
    have := heig i; have := heig j; positivity
  linarith

/-! ### 1. Surrogate Domination & Iterate Monotonicity (Section 3.1, Lemma 2) -/

section SurrogateDomination

theorem sgdDiagMatrix1_nonneg {d : ℕ} {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    (η : ℝ) (i j : Fin d) :
    0 ≤ sgdDiagMatrix1 eigvals η i j := by
  rw [sgdDiagMatrix1_apply]
  have hoff : 0 ≤ η ^ 2 * eigvals i * eigvals j := by
    have := heig i; have := heig j; positivity
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    nlinarith [sq_nonneg (1 - η * eigvals i), sq_nonneg (η * eigvals i)]
  · simp [hij, hoff]

theorem sgdDiagMatrixBatch_nonneg {d : ℕ} {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    (η : ℝ) {b : ℕ} (hb : 0 < b) (i j : Fin d) :
    0 ≤ sgdDiagMatrixBatch eigvals η b i j := by
  rw [sgdDiagMatrixBatch_apply]
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hoff : 0 ≤ (η ^ 2 / (b : ℝ)) * eigvals i * eigvals j := by
    have := heig i; have := heig j; positivity
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : 0 ≤ η ^ 2 * (1 / (b : ℝ)) * eigvals i ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - η * eigvals i), hterm]
  · simp [hij, hoff]

/-- **Lemma 2** (`arxiv.tex`, Section 3.1 & Appendix A):
$\mathbf{A}_1 \le \mathbf{A}(2)$ entrywise for any $\boldsymbol{\lambda} \ge 0$ and
$\eta \in \mathbb{R}$. -/
theorem sgdDiagMatrix1_le_surrogate {d : ℕ} {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    (η : ℝ) (i j : Fin d) :
    sgdDiagMatrix1 eigvals η i j ≤ sgdSurrogateMatrix eigvals 2 η i j := by
  rw [sgdDiagMatrix1_apply, sgdSurrogateMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    linarith [show 1 - 2 * η * eigvals i + 2 * η ^ 2 * eigvals i ^ 2 +
        η ^ 2 * eigvals i * eigvals i =
      (1 - η * eigvals i) ^ 2 + 2 * η ^ 2 * eigvals i * eigvals i by ring]
  · simp only [hij, ↓reduceIte, zero_add]
    have hnonneg : 0 ≤ η ^ 2 * eigvals i * eigvals j := by
      have := heig i; have := heig j; positivity
    linarith

/-- **Lemma 2** (`arxiv.tex`, Section 3.1): $\mathbf{A}_1 \mathbf{v} \le
\mathbf{A}(2) \mathbf{v}$ entrywise for any vector $\mathbf{v} \ge 0$. -/
theorem sgdDiagMatrix1_mulVec_le_surrogate {d : ℕ} {eigvals : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (η : ℝ) {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin d) :
    (sgdDiagMatrix1 eigvals η *ᵥ v) i ≤ (sgdSurrogateMatrix eigvals 2 η *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (sgdDiagMatrix1_le_surrogate heig η i j) (hv j)

/-- Mini-batch matrix-vector domination (Lemma 2 / Lemma 5): $\mathbf{A}_b \mathbf{v} \le
\mathbf{A}(2/b) \mathbf{v}$ entrywise for any vector $\mathbf{v} \ge 0$ and batch size
$b \ge 1$. -/
theorem sgdDiagMatrixBatch_mulVec_le_surrogate {d : ℕ} {eigvals : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (η : ℝ) {b : ℕ} (hb : 0 < b) {v : Fin d → ℝ}
    (hv : ∀ j, 0 ≤ v j) (i : Fin d) :
    (sgdDiagMatrixBatch eigvals η b *ᵥ v) i ≤
      (sgdSurrogateMatrix eigvals (2 / (b : ℝ)) η *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (sgdDiagMatrixBatch_le_surrogate heig η hb i j) (hv j)

theorem matrix_pow_nonneg {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (t : ℕ) (i j : Fin d) :
    0 ≤ (B ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hB k j)

theorem matrix_pow_le_of_entrywise_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (t : ℕ) (i j : Fin d) :
    (A ^ t) i j ≤ (B ^ t) i j := by
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j ↦ le_trans (hA0 i j) (hAB i j)
  induction t generalizing i j with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul (ih i k) (hAB k j) (hA0 k j) (matrix_pow_nonneg hB0 t i k)

theorem biasIterate_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) {m0 : Fin d → ℝ} (hm0 : ∀ j, 0 ≤ m0 j) (t : ℕ) (j : Fin d) :
    0 ≤ biasIterate A m0 t j := by
  rw [biasIterate_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (matrix_pow_nonneg hA0 t j k) (hm0 k)

theorem biasIterate_le_of_entrywise_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    {m0 : Fin d → ℝ} (hm0 : ∀ j, 0 ≤ m0 j) (t : ℕ) (j : Fin d) :
    biasIterate A m0 t j ≤ biasIterate B m0 t j := by
  rw [biasIterate_def, biasIterate_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (matrix_pow_le_of_entrywise_le hA0 hAB t j k) (hm0 k)

theorem varianceIterate_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    (η : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) (t : ℕ) (j : Fin d) :
    0 ≤ varianceIterate A eigvals η σSq t j := by
  rw [varianceIterate_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (matrix_pow_nonneg hA0 i j k) (heig k)

theorem varianceIterate_le_of_entrywise_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    (η : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) (t : ℕ) (j : Fin d) :
    varianceIterate A eigvals η σSq t j ≤ varianceIterate B eigvals η σSq t j := by
  rw [varianceIterate_def, varianceIterate_def, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, Finset.sum_apply, Finset.sum_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (matrix_pow_le_of_entrywise_le hA0 hAB i j k) (heig k)

theorem biasRiskContrib_le_surrogate {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    {eigvals m0 : Fin d → ℝ} (hm0 : ∀ j, 0 ≤ m0 j) {η : ℝ} (hη : 0 < η)
    (h0 : ∀ j, 0 ≤ 1 - η * eigvals j) (h1 : ∀ j, 1 - η * eigvals j ≤ 1) (s N : ℕ) :
    biasRiskContrib A eigvals m0 η s N ≤ biasRiskContrib B eigvals m0 η s N := by
  rw [biasRiskContrib_def, biasRiskContrib_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [dotProduct, Finset.sum_apply]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
    (tailRiskProfile_nonneg h0 h1 N j)
  exact Finset.sum_le_sum fun i _ ↦ biasIterate_le_of_entrywise_le hA0 hAB hm0 i j

theorem varianceRiskContrib_le_surrogate {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    {eigvals : Fin d → ℝ} (heig : ∀ j, 0 ≤ eigvals j)
    {η σSq : ℝ} (hη : 0 < η) (hσ : 0 ≤ σSq)
    (h0 : ∀ j, 0 ≤ 1 - η * eigvals j) (h1 : ∀ j, 1 - η * eigvals j ≤ 1) (s N : ℕ) :
    varianceRiskContrib A eigvals η σSq s N ≤ varianceRiskContrib B eigvals η σSq s N := by
  rw [varianceRiskContrib_def, varianceRiskContrib_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [dotProduct, Finset.sum_apply]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
    (tailRiskProfile_nonneg h0 h1 N j)
  exact Finset.sum_le_sum fun i _ ↦ varianceIterate_le_of_entrywise_le hA0 hAB heig η hσ i j

end SurrogateDomination

/-! ### 2. Bias Iterate and Risk Bounds (Section 3.3, Lemmas 3–4, Theorems 1–2) -/

section BiasBounds

theorem biasIterate_surrogate_succ {d : ℕ} (eigvals m0 : Fin d → ℝ) (α η : ℝ) (t : ℕ) :
    biasIterate (sgdSurrogateMatrix eigvals α η) m0 (t + 1) =
      decayDiagMatrix eigvals η *ᵥ biasIterate (sgdSurrogateMatrix eigvals α η) m0 t +
        biasCoeff (sgdSurrogateMatrix eigvals α η) eigvals m0 α η (t + 1) • eigvals := by
  ext j
  rw [biasIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, decayDiagMatrix_mulVec,
    biasCoeff_def, biasWeightedSum_def, Matrix.mulVec, dotProduct]
  simp only [sgdSurrogateMatrix_apply, Nat.add_sub_cancel, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact unrolled recurrence for the surrogate bias iterate (`arxiv.tex`, eq. (390)):
$$\tilde{\mathbf{m}}_t = \mathbf{D}^t \tilde{\mathbf{m}}_0 +
\sum_{i=0}^{t-1} c_{t-i} \mathbf{D}^i \boldsymbol{\lambda}.$$ -/
theorem biasIterate_surrogate_eq_sum {d : ℕ} (eigvals m0 : Fin d → ℝ) (α η : ℝ) (t : ℕ) :
    biasIterate (sgdSurrogateMatrix eigvals α η) m0 t =
      (decayDiagMatrix eigvals η ^ t) *ᵥ m0 +
        ∑ i ∈ Finset.range t,
          biasCoeff (sgdSurrogateMatrix eigvals α η) eigvals m0 α η (t - i) •
            ((decayDiagMatrix eigvals η ^ i) *ᵥ eigvals) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [biasIterate_surrogate_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Matrix.mulVec_sum, add_assoc]
    refine congrArg ((decayDiagMatrix eigvals η ^ (t + 1)) *ᵥ m0 + ·) ?_
    rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, Nat.sub_zero]
    refine congrArg (· + biasCoeff _ eigvals m0 α η (t + 1) • eigvals)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', Nat.succ_sub_succ]

private lemma biasSum_succ_le {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (h1 : ∀ j, η * eigvals j ≤ 1) (u : ℕ) :
    biasSum (sgdSurrogateMatrix eigvals α η) m0 (u + 1) ≤
      biasSum (sgdSurrogateMatrix eigvals α η) m0 u -
        η * (1 - η * α * ∑ j, eigvals j) *
          biasWeightedSum (sgdSurrogateMatrix eigvals α η) eigvals m0 u := by
  let B := sgdSurrogateMatrix eigvals α η
  have hB0 : ∀ i j, 0 ≤ B i j := sgdSurrogateMatrix_nonneg heig hα
  have hm_u : ∀ j, 0 ≤ biasIterate B m0 u j := biasIterate_nonneg hB0 hm0 u
  have hstep : ∀ j, biasIterate B m0 (u + 1) j ≤
      (1 - η * eigvals j) * biasIterate B m0 u j +
        biasCoeff B eigvals m0 α η (u + 1) * eigvals j := by
    intro j
    rw [biasIterate_surrogate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      decayDiagMatrix_mulVec]
    have hsq : (1 - η * eigvals j) ^ 2 ≤ 1 - η * eigvals j := by
      have h0 : 0 ≤ 1 - η * eigvals j := by linarith [h1 j]
      have hle : 1 - η * eigvals j ≤ 1 := by
        have : 0 ≤ η * eigvals j := mul_nonneg hη.le (heig j)
        linarith
      nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_right hsq (hm_u j)) le_rfl
  calc biasSum B m0 (u + 1)
      = ∑ j, biasIterate B m0 (u + 1) j := rfl
    _ ≤ ∑ j, ((1 - η * eigvals j) * biasIterate B m0 u j +
          biasCoeff B eigvals m0 α η (u + 1) * eigvals j) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = biasSum B m0 u - η * biasWeightedSum B eigvals m0 u +
          biasCoeff B eigvals m0 α η (u + 1) * ∑ j, eigvals j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [biasSum_def, biasWeightedSum_def, sub_mul, one_mul, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1
        refine congrArg (biasSum B m0 u - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    _ = biasSum B m0 u -
          η * (1 - η * α * ∑ j, eigvals j) * biasWeightedSum B eigvals m0 u := by
        rw [biasCoeff_def, Nat.add_sub_cancel]
        ring

private lemma biasSum_antitone {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (h1 : ∀ j, η * eigvals j ≤ 1)
    (htr : η * α * ∑ j, eigvals j < 1) :
    Antitone (biasSum (sgdSurrogateMatrix eigvals α η) m0) := by
  let B := sgdSurrogateMatrix eigvals α η
  have hB0 : ∀ i j, 0 ≤ B i j := sgdSurrogateMatrix_nonneg heig hα
  refine antitone_nat_of_succ_le fun u ↦ ?_
  have hw_nonneg : 0 ≤ biasWeightedSum B eigvals m0 u :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (heig j) (biasIterate_nonneg hB0 hm0 u j)
  have hpos : 0 < η * (1 - η * α * ∑ j, eigvals j) := mul_pos hη (by linarith)
  have hdrop : 0 ≤ η * (1 - η * α * ∑ j, eigvals j) * biasWeightedSum B eigvals m0 u :=
    mul_nonneg hpos.le hw_nonneg
  linarith [biasSum_succ_le heig hm0 hα hη h1 u]

/-- **Lemma 3** (`arxiv.tex`, Section 3.3 & Appendix A):
$$\sum_{t=1}^k c_t \le \frac{\alpha \eta (s_0 - s_k)}{1 - \eta \alpha \mathrm{tr}(\mathbf{H})}.$$ -/
theorem sum_biasCoeff_le {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (h1 : ∀ j, η * eigvals j ≤ 1)
    (htr : η * α * ∑ j, eigvals j < 1) (k : ℕ) :
    ∑ u ∈ Finset.range k,
        biasCoeff (sgdSurrogateMatrix eigvals α η) eigvals m0 α η (u + 1) ≤
      α * η *
        (biasSum (sgdSurrogateMatrix eigvals α η) m0 0 -
          biasSum (sgdSurrogateMatrix eigvals α η) m0 k) /
        (1 - η * α * ∑ j, eigvals j) := by
  let B := sgdSurrogateMatrix eigvals α η
  have htel :
      η * (1 - η * α * ∑ j, eigvals j) *
          ∑ u ∈ Finset.range k, biasWeightedSum B eigvals m0 u ≤
        biasSum B m0 0 - biasSum B m0 k := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.range k) ↦
      biasSum_succ_le heig hm0 hα hη h1 u
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hdiff :
        (∑ u ∈ Finset.range k, biasSum B m0 (u + 1)) -
          ∑ u ∈ Finset.range k, biasSum B m0 u =
        biasSum B m0 k - biasSum B m0 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub (biasSum B m0) k
    linarith
  have hdenom : 0 < 1 - η * α * ∑ j, eigvals j := by linarith
  rw [le_div_iff₀ hdenom]
  have hlhs :
      (∑ u ∈ Finset.range k, biasCoeff B eigvals m0 α η (u + 1)) *
          (1 - η * α * ∑ j, eigvals j) =
        (α * η) *
          (η * (1 - η * α * ∑ j, eigvals j) *
            ∑ u ∈ Finset.range k, biasWeightedSum B eigvals m0 u) := by
    simp only [biasCoeff_def, Nat.add_sub_cancel, ← Finset.mul_sum]
    ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left htel (mul_nonneg hα hη.le)

/-- **Theorem 2** (`arxiv.tex`, Section 3.3 & Appendix A):
$$\tilde{\mathbf{m}}_t \le \mathbf{D}^t \tilde{\mathbf{m}}_0 +
\frac{\alpha \eta (s_0 - s_t)}{1 - \eta \alpha \mathrm{tr}(\mathbf{H})} \boldsymbol{\lambda}.$$ -/
theorem biasIterate_surrogate_le {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (h1 : ∀ j, η * eigvals j ≤ 1)
    (htr : η * α * ∑ j, eigvals j < 1) (t : ℕ) (j : Fin d) :
    biasIterate (sgdSurrogateMatrix eigvals α η) m0 t j ≤
      ((decayDiagMatrix eigvals η ^ t) *ᵥ m0) j +
        (α * η *
            (biasSum (sgdSurrogateMatrix eigvals α η) m0 0 -
              biasSum (sgdSurrogateMatrix eigvals α η) m0 t) /
          (1 - η * α * ∑ k, eigvals k)) * eigvals j := by
  let B := sgdSurrogateMatrix eigvals α η
  have hB0 : ∀ a b, 0 ≤ B a b := sgdSurrogateMatrix_nonneg heig hα
  rw [biasIterate_surrogate_eq_sum, Pi.add_apply, Finset.sum_apply]
  refine add_le_add le_rfl ?_
  have hcoeff_nonneg : ∀ m, 0 ≤ biasCoeff B eigvals m0 α η m := fun m ↦ by
    rw [biasCoeff_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (heig k) (biasIterate_nonneg hB0 hm0 (m - 1) k))
  have hdecay_le : ∀ i : ℕ, ((decayDiagMatrix eigvals η ^ i) *ᵥ eigvals) j ≤ eigvals j := by
    intro i
    rw [decayDiagMatrix_pow_mulVec]
    have h0 : 0 ≤ 1 - η * eigvals j := by linarith [h1 j]
    have hle1 : 1 - η * eigvals j ≤ 1 := by
      have : 0 ≤ η * eigvals j := mul_nonneg hη.le (heig j)
      linarith
    exact mul_le_of_le_one_left (heig j) (pow_le_one₀ h0 hle1)
  calc ∑ i ∈ Finset.range t,
        (biasCoeff B eigvals m0 α η (t - i) • ((decayDiagMatrix eigvals η ^ i) *ᵥ eigvals)) j
      ≤ ∑ i ∈ Finset.range t, biasCoeff B eigvals m0 α η (t - i) * eigvals j := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hdecay_le i) (hcoeff_nonneg _)
    _ = (∑ i ∈ Finset.range t, biasCoeff B eigvals m0 α η (t - i)) * eigvals j := by
        rw [Finset.sum_mul]
    _ = (∑ u ∈ Finset.range t, biasCoeff B eigvals m0 α η (u + 1)) * eigvals j := by
        congr 1
        have hrefl := Finset.sum_range_reflect
          (fun u ↦ biasCoeff B eigvals m0 α η (u + 1)) t
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hrefl
        have hi_lt : i < t := Finset.mem_range.mp hi
        congr 1
        omega
    _ ≤ (α * η * (biasSum B m0 0 - biasSum B m0 t) /
          (1 - η * α * ∑ k, eigvals k)) * eigvals j :=
        mul_le_mul_of_nonneg_right (sum_biasCoeff_le heig hm0 hα hη h1 htr t) (heig j)

/-- **Lemma 4** (`arxiv.tex`, Section 3.3 & Appendix A):
$$s_0 - s_t \le \langle \tilde{\mathbf{m}}_0,
\mathbf{1} - (\mathbf{1} - \eta \boldsymbol{\lambda})^{2t} \rangle.$$ -/
theorem biasSum_sub_le {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (t : ℕ) :
    biasSum (sgdSurrogateMatrix eigvals α η) m0 0 -
        biasSum (sgdSurrogateMatrix eigvals α η) m0 t ≤
      ∑ j, m0 j * (1 - (1 - η * eigvals j) ^ (2 * t)) := by
  let B := sgdSurrogateMatrix eigvals α η
  have hlower : ∑ j, (1 - η * eigvals j) ^ (2 * t) * m0 j ≤ biasSum B m0 t := by
    rw [biasSum_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← decayDiagMatrix_pow_mulVec]
    exact biasIterate_le_of_entrywise_le (decayDiagMatrix_nonneg eigvals η)
      (decayDiagMatrix_le_surrogate heig hα) hm0 t j
  have h0 : biasSum B m0 0 = ∑ j, m0 j := by simp [biasSum_def]
  rw [h0]
  calc (∑ j, m0 j) - biasSum B m0 t
      ≤ (∑ j, m0 j) - ∑ j, (1 - η * eigvals j) ^ (2 * t) * m0 j := by linarith
    _ = ∑ j, m0 j * (1 - (1 - η * eigvals j) ^ (2 * t)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma biasIterate_surrogate_shift {d : ℕ} (eigvals m0 : Fin d → ℝ) (α η : ℝ) (s k : ℕ) :
    biasIterate (sgdSurrogateMatrix eigvals α η) m0 (s + k) =
      biasIterate (sgdSurrogateMatrix eigvals α η)
        (biasIterate (sgdSurrogateMatrix eigvals α η) m0 s) k := by
  rw [biasIterate_def, biasIterate_def, biasIterate_def, add_comm s k, pow_add,
    Matrix.mulVec_mulVec]

private lemma biasSum_surrogate_shift {d : ℕ} (eigvals m0 : Fin d → ℝ) (α η : ℝ) (s k : ℕ) :
    biasSum (sgdSurrogateMatrix eigvals α η) m0 (s + k) =
      biasSum (sgdSurrogateMatrix eigvals α η)
        (biasIterate (sgdSurrogateMatrix eigvals α η) m0 s) k := by
  simp [biasSum_def, biasIterate_surrogate_shift]

private lemma sum_biasIterate_surrogate_le_geom {d : ℕ} {eigvals m0 : Fin d → ℝ}
    (heig : ∀ j, 0 ≤ eigvals j) (hm0 : ∀ j, 0 ≤ m0 j)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (h1 : ∀ j, η * eigvals j ≤ 1)
    (htr : η * α * ∑ j, eigvals j < 1) (s N : ℕ) (j : Fin d) :
    (∑ i ∈ Finset.Ico s (s + N), biasIterate (sgdSurrogateMatrix eigvals α η) m0 i) j ≤
      (∑ k ∈ Finset.range N, ((decayDiagMatrix eigvals η ^ (k + s)) *ᵥ m0) j) +
        (α * η * (∑ r, m0 r * (1 - (1 - η * eigvals r) ^ (2 * (s + N)))) /
            (1 - η * α * ∑ r, eigvals r)) *
          ∑ k ∈ Finset.range N, ((decayDiagMatrix eigvals η ^ k) *ᵥ eigvals) j := by
  let B := sgdSurrogateMatrix eigvals α η
  let D := decayDiagMatrix eigvals η
  have hB0 : ∀ a b, 0 ≤ B a b := sgdSurrogateMatrix_nonneg heig hα
  have hD0 : ∀ a b, 0 ≤ D a b := decayDiagMatrix_nonneg eigvals η
  have hdenom : 0 < 1 - η * α * ∑ r, eigvals r := by linarith
  have hanti := biasSum_antitone heig hm0 hα hη h1 htr
  let CsN : ℝ := α * η * (biasSum B m0 s - biasSum B m0 (s + N)) / (1 - η * α * ∑ r, eigvals r)
  have hCsN_nonneg : 0 ≤ CsN :=
    div_nonneg (mul_nonneg (mul_nonneg hα hη.le) (sub_nonneg.mpr (hanti (Nat.le_add_right s N))))
      hdenom.le
  have hpartial : ∀ m ≤ N, ∀ r,
      (∑ k ∈ Finset.range m, biasIterate B m0 (s + k) r) ≤
        ∑ k ∈ Finset.range m, ((D ^ k) *ᵥ (biasIterate B m0 s + CsN • eigvals)) r := by
    intro m
    induction m with
    | zero => intro _ r; simp
    | succ m ih =>
      intro hm_le r
      rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, Matrix.one_mulVec,
        Nat.add_zero]
      have hsplit_lhs :
          (∑ k ∈ Finset.range m, biasIterate B m0 (s + (k + 1)) r) =
            ∑ k ∈ Finset.range m,
              ((D *ᵥ biasIterate B m0 (s + k)) r +
                biasCoeff B eigvals m0 α η (s + k + 1) * eigvals r) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : s + (k + 1) = (s + k) + 1 := by omega
        rw [hidx, biasIterate_surrogate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsplit_lhs, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hc_le :
          (∑ k ∈ Finset.range m, biasCoeff B eigvals m0 α η (s + k + 1)) ≤ CsN := by
        have hshift_c :
            (∑ k ∈ Finset.range m, biasCoeff B eigvals m0 α η (s + k + 1)) =
              ∑ k ∈ Finset.range m,
                biasCoeff B eigvals (biasIterate B m0 s) α η (k + 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [biasCoeff_def, biasWeightedSum_def, Nat.add_sub_cancel]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [B]
          rw [biasIterate_surrogate_shift]
        rw [hshift_c]
        have hlem3 := sum_biasCoeff_le heig (biasIterate_nonneg hB0 hm0 s) hα hη h1 htr m
        rw [← biasSum_surrogate_shift, ← biasSum_surrogate_shift, Nat.add_zero] at hlem3
        have hanti_step := hanti (Nat.add_le_add_left (Nat.le_of_succ_le hm_le) s)
        dsimp only [B, CsN]
        refine le_trans hlem3 (div_le_div_of_nonneg_right ?_ hdenom.le)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα hη.le)
        linarith
      have hD_step :
          (∑ k ∈ Finset.range m, (D *ᵥ biasIterate B m0 (s + k)) r) ≤
            ∑ k ∈ Finset.range m, ((D ^ (k + 1)) *ᵥ (biasIterate B m0 s + CsN • eigvals)) r := by
        calc ∑ k ∈ Finset.range m, (D *ᵥ biasIterate B m0 (s + k)) r
            = (D *ᵥ ∑ k ∈ Finset.range m, biasIterate B m0 (s + k)) r := by
              rw [Matrix.mulVec_sum, Finset.sum_apply]
          _ ≤ (D *ᵥ ∑ k ∈ Finset.range m, (D ^ k) *ᵥ (biasIterate B m0 s + CsN • eigvals)) r := by
              rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [Finset.sum_apply, Finset.sum_apply]
              exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm_le) q) (hD0 r q)
          _ = ∑ k ∈ Finset.range m, ((D ^ (k + 1)) *ᵥ (biasIterate B m0 s + CsN • eigvals)) r := by
              rw [Matrix.mulVec_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.mulVec_mulVec, ← pow_succ']
      have h0_le : biasIterate B m0 s r ≤ (biasIterate B m0 s + CsN • eigvals) r := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg hCsN_nonneg (heig r)]
      have hc_mul :
          (∑ k ∈ Finset.range m, biasCoeff B eigvals m0 α η (s + k + 1)) * eigvals r ≤
            CsN * eigvals r := mul_le_mul_of_nonneg_right hc_le (heig r)
      have hrhs0 :
          (biasIterate B m0 s + CsN • eigvals) r = biasIterate B m0 s r + CsN * eigvals r := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have hIco :
      (∑ i ∈ Finset.Ico s (s + N), biasIterate B m0 i) j =
        ∑ k ∈ Finset.range N, biasIterate B m0 (s + k) j := by
    rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hIco]
  have hmN := hpartial N le_rfl j
  have hthm2_s := biasIterate_surrogate_le heig hm0 hα hη h1 htr s
  have hlem4 := biasSum_sub_le (η := η) heig hm0 hα (s + N)
  have hcombine_c :
      α * η * (biasSum B m0 0 - biasSum B m0 s) / (1 - η * α * ∑ r, eigvals r) + CsN ≤
        α * η * (∑ r, m0 r * (1 - (1 - η * eigvals r) ^ (2 * (s + N)))) /
          (1 - η * α * ∑ r, eigvals r) := by
    dsimp only [CsN]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hdenom.le
    have hsum_diff :
        α * η * (biasSum B m0 0 - biasSum B m0 s) +
          α * η * (biasSum B m0 s - biasSum B m0 (s + N)) =
        α * η * (biasSum B m0 0 - biasSum B m0 (s + N)) := by ring
    rw [hsum_diff]
    exact mul_le_mul_of_nonneg_left hlem4 (mul_nonneg hα hη.le)
  have hrhs_expand :
      (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ (biasIterate B m0 s + CsN • eigvals)) j) ≤
        (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) +
          (α * η * (∑ r, m0 r * (1 - (1 - η * eigvals r) ^ (2 * (s + N)))) /
              (1 - η * α * ∑ r, eigvals r)) *
            ∑ k ∈ Finset.range N, ((D ^ k) *ᵥ eigvals) j := by
    calc ∑ k ∈ Finset.range N, ((D ^ k) *ᵥ (biasIterate B m0 s + CsN • eigvals)) j
        ≤ ∑ k ∈ Finset.range N,
            ((D ^ k) *ᵥ ((D ^ s) *ᵥ m0 +
              (α * η * (biasSum B m0 0 - biasSum B m0 s) / (1 - η * α * ∑ r, eigvals r) + CsN) •
                eigvals)) j := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left ?_ (matrix_pow_nonneg hD0 k j r)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
          linarith [hthm2_s r]
      _ = (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) +
            (α * η * (biasSum B m0 0 - biasSum B m0 s) / (1 - η * α * ∑ r, eigvals r) + CsN) *
              ∑ k ∈ Finset.range N, ((D ^ k) *ᵥ eigvals) j := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.mulVec_mulVec,
            ← pow_add]
      _ ≤ (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) +
            (α * η * (∑ r, m0 r * (1 - (1 - η * eigvals r) ^ (2 * (s + N)))) /
                (1 - η * α * ∑ r, eigvals r)) *
              ∑ k ∈ Finset.range N, ((D ^ k) *ᵥ eigvals) j := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hcombine_c ?_)
          exact Finset.sum_nonneg fun k _ ↦ by
            rw [decayDiagMatrix_pow_mulVec]
            exact mul_nonneg (pow_nonneg (by linarith [h1 j]) _) (heig j)
  dsimp only [B, D] at hmN hrhs_expand
  exact le_trans hmN hrhs_expand

lemma geom_decay_tail_sq_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 - x) ^ (2 * k)) * (1 - (1 - x) ^ N) * x ≤
      (1 - (1 - x) ^ (2 * N)) ^ 2 := by
  have ha0 : 0 ≤ 1 - x := by linarith
  have ha1 : 1 - x ≤ 1 := by linarith
  have hgeom :
      (∑ k ∈ Finset.range N, ((1 - x) ^ 2) ^ k) * (1 - (1 - x) ^ 2) =
        1 - ((1 - x) ^ 2) ^ N := geom_sum_mul_neg ((1 - x) ^ 2) N
  have hpow2 : ∀ k, ((1 - x) ^ 2) ^ k = (1 - x) ^ (2 * k) := fun k ↦ by
    rw [← pow_mul]
  simp_rw [hpow2] at hgeom
  have hx_le_sq : x ≤ 1 - (1 - x) ^ 2 := by nlinarith
  have hN_le_2N : 1 - (1 - x) ^ N ≤ 1 - (1 - x) ^ (2 * N) := by
    have : (1 - x) ^ (2 * N) ≤ (1 - x) ^ N := pow_le_pow_of_le_one ha0 ha1 (by omega)
    linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, (1 - x) ^ (2 * k) :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg ha0 _
  have h2N_nonneg : 0 ≤ 1 - (1 - x) ^ (2 * N) := by
    have : (1 - x) ^ (2 * N) ≤ 1 := pow_le_one₀ ha0 ha1
    linarith
  calc (∑ k ∈ Finset.range N, (1 - x) ^ (2 * k)) * (1 - (1 - x) ^ N) * x
      ≤ (∑ k ∈ Finset.range N, (1 - x) ^ (2 * k)) * (1 - (1 - x) ^ (2 * N)) *
          (1 - (1 - x) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hN_le_2N hsum_nonneg) hx_le_sq hx0
          (mul_nonneg hsum_nonneg h2N_nonneg)
    _ = ((∑ k ∈ Finset.range N, (1 - x) ^ (2 * k)) * (1 - (1 - x) ^ 2)) *
          (1 - (1 - x) ^ (2 * N)) := by ring
    _ = (1 - (1 - x) ^ (2 * N)) ^ 2 := by rw [hgeom]; ring

/-- **Theorem 1** (`arxiv.tex`, Section 3.3):
with $k^\star = |\{j : \lambda_j \ge \frac{1}{\eta N}\}|$, the surrogate bias risk contribution is
bounded by
$$\frac{1}{\eta^2 N^2}\sum_{j < k^\star}\frac{(1-\eta\lambda_j)^{2s}\tilde{m}_{0,j}}{\lambda_j} +
4\sum_{j \ge k^\star}(1-\eta\lambda_j)^{2s}\lambda_j \tilde{m}_{0,j} +
\frac{\alpha\left(\sum_{j < k^\star}\tilde{m}_{0,j} +
2(s+N)\eta\sum_{j \ge k^\star}\lambda_j\tilde{m}_{0,j}\right)}
{\eta N(1 - \eta\alpha\mathrm{tr}(\mathbf{H}))}\cdot
\frac{k^\star + 4\eta^2 N^2\sum_{j \ge k^\star}\lambda_j^2}{N}.$$ -/
theorem biasRiskContrib_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {α η : ℝ} (hadm : IsAdmissibleStepsize H hH α η) {m0 : Fin d → ℝ}
    (hm0 : ∀ j, 0 ≤ m0 j) (s : ℕ) {N : ℕ} (hN : 0 < N) :
    biasRiskContrib (sgdSurrogateMatrix (eigvalsH hH) α η) (eigvalsH hH) m0 η s N ≤
      (1 / (η ^ 2 * (N : ℝ) ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
            (1 - η * eigvalsH hH j) ^ (2 * s) * m0 j / eigvalsH hH j +
        4 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
            (1 - η * eigvalsH hH j) ^ (2 * s) * eigvalsH hH j * m0 j +
        (α *
            (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar (eigvalsH hH) η N),
                m0 j +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j * m0 j) /
          (η * (N : ℝ) * (1 - η * α * H.trace))) *
          (((kStar (eigvalsH hH) η N : ℝ) +
              4 * η ^ 2 * (N : ℝ) ^ 2 *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar (eigvalsH hH) η N ≤ j.val),
                  eigvalsH hH j ^ 2) / (N : ℝ)) := by
  let lam := eigvalsH hH
  let B := sgdSurrogateMatrix lam α η
  let D := decayDiagMatrix lam η
  have hα : 0 ≤ α := hadm.1.le
  have hη : 0 < η := hadm.2.1
  have h1 : ∀ j, η * lam j ≤ 1 := hadm.2.2.1
  have htr_sum : η * α * ∑ j, lam j < 1 := by
    rw [sum_eigvalsH_eq_trace hH]; exact hadm.2.2.2
  have hdenom : 0 < 1 - η * α * H.trace := hadm.one_sub_trace_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h0 : ∀ j, 0 ≤ 1 - η * lam j := hadm.one_sub_eigval_nonneg
  have hle1 : ∀ j, 1 - η * lam j ≤ 1 := hadm.one_sub_eigval_le_one
  have hprof_nonneg : ∀ j, 0 ≤ tailRiskProfile lam η N j :=
    tailRiskProfile_nonneg h0 hle1 N
  have hsplit_I :
      biasRiskContrib B lam m0 η s N ≤
        (1 / (η * (N : ℝ) ^ 2)) *
            ∑ j, (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) *
              tailRiskProfile lam η N j +
          (α * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
              ((N : ℝ) ^ 2 * (1 - η * α * H.trace))) *
            ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) *
              tailRiskProfile lam η N j := by
    rw [biasRiskContrib_def, dotProduct]
    have hsum_j :
        (∑ j, (∑ i ∈ Finset.Ico s (s + N), biasIterate B m0 i) j * tailRiskProfile lam η N j) ≤
          (∑ j, (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j) +
            (α * η * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                (1 - η * α * H.trace)) *
              ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgeom_j := sum_biasIterate_surrogate_le_geom (eigvalsH_nonneg hH) hm0 hα hη h1
        htr_sum s N j
      rw [sum_eigvalsH_eq_trace hH] at hgeom_j
      calc (∑ i ∈ Finset.Ico s (s + N), biasIterate B m0 i) j * tailRiskProfile lam η N j
          ≤ ((∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) +
              (α * η * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                  (1 - η * α * H.trace)) *
                ∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j :=
            mul_le_mul_of_nonneg_right hgeom_j (hprof_nonneg j)
        _ = (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j +
              (α * η * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                  (1 - η * α * H.trace)) *
                ((∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j) := by
            ring
    calc (1 / (η * (N : ℝ) ^ 2)) *
          ∑ j, (∑ i ∈ Finset.Ico s (s + N), biasIterate B m0 i) j * tailRiskProfile lam η N j
        ≤ (1 / (η * (N : ℝ) ^ 2)) *
            ((∑ j, (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j) +
              (α * η * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                  (1 - η * α * H.trace)) *
                ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = (1 / (η * (N : ℝ) ^ 2)) *
            ∑ j, (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j +
          (α * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
              ((N : ℝ) ^ 2 * (1 - η * α * H.trace))) *
            ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j := by
          have hcancel :
              (1 / (η * (N : ℝ) ^ 2)) *
                  (α * η * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                    (1 - η * α * H.trace)) =
                α * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
                  ((N : ℝ) ^ 2 * (1 - η * α * H.trace)) := by
            field_simp
          rw [mul_add, ← mul_assoc, hcancel]
  have hI1_bound :
      (1 / (η * (N : ℝ) ^ 2)) *
          ∑ j, (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j ≤
        (1 / (η ^ 2 * (N : ℝ) ^ 2)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N),
              (1 - η * lam j) ^ (2 * s) * m0 j / lam j +
          4 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val),
              (1 - η * lam j) ^ (2 * s) * lam j * m0 j := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.val < kStar lam η N), Finset.mul_sum, Finset.mul_sum]
    simp only [not_lt]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) (Finset.sum_le_sum fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlam_ge : 1 / (η * (N : ℝ)) ≤ lam j := (lt_kStar_iff (eigvalsH_antitone hH) η N j).mp hj
      have hlam_pos : 0 < lam j := lt_of_lt_of_le (by positivity) hlam_ge
      have hgeom := geom_decay_tail_sq_bound (mul_nonneg hη.le (eigvalsH_nonneg hH j)) (h1 j) N
      have hsq_le : (1 - (1 - η * lam j) ^ (2 * N)) ^ 2 ≤ 1 := by
        have hb0 : 0 ≤ 1 - (1 - η * lam j) ^ (2 * N) := by
          have : (1 - η * lam j) ^ (2 * N) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
          linarith
        have hb1 : 1 - (1 - η * lam j) ^ (2 * N) ≤ 1 := by
          have : 0 ≤ (1 - η * lam j) ^ (2 * N) := pow_nonneg (h0 j) _
          linarith
        nlinarith
      have hfac :
          (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
              (η * lam j) ≤
            (1 - η * lam j) ^ (2 * s) * m0 j := by
        have hrew :
            (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
                (η * lam j) =
              ((1 - η * lam j) ^ (2 * s) * m0 j) *
                ((∑ k ∈ Finset.range N, (1 - η * lam j) ^ (2 * k)) *
                  (1 - (1 - η * lam j) ^ N) * (η * lam j)) := by
          simp only [D, decayDiagMatrix_pow_mulVec, tailRiskProfile_apply, ← Finset.sum_mul]
          have hpow : ∀ k, (1 - η * lam j) ^ (2 * (k + s)) =
              (1 - η * lam j) ^ (2 * s) * (1 - η * lam j) ^ (2 * k) := fun k ↦ by
            rw [show 2 * (k + s) = 2 * s + 2 * k by ring, pow_add]
          simp_rw [hpow, ← Finset.mul_sum]
          ring
        rw [hrew]
        exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (h0 j) _) (hm0 j))
          (le_trans hgeom hsq_le)
      rw [← mul_div_assoc, le_div_iff₀ hlam_pos]
      have hcancel :
          ((1 / (η * (N : ℝ) ^ 2)) *
              ((∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j)) *
            lam j =
          (1 / (η ^ 2 * (N : ℝ) ^ 2)) *
            ((∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
              (η * lam j)) := by
        field_simp
      rw [hcancel]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlam_nonneg : 0 ≤ lam j := eigvalsH_nonneg hH j
      have hgeom := geom_decay_tail_sq_bound (mul_nonneg hη.le hlam_nonneg) (h1 j) N
      have hbern : 1 - (1 - η * lam j) ^ (2 * N) ≤ 2 * (N : ℝ) * (η * lam j) := by
        have hb := one_sub_pow_le_mul (h0 j) (hle1 j) (2 * N)
        push_cast at hb
        linarith
      have hbern_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ (2 * N) := by
        have : (1 - η * lam j) ^ (2 * N) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
        linarith
      have hsq_le :
          (1 - (1 - η * lam j) ^ (2 * N)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 * η ^ 2 * lam j ^ 2 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
          (mul_nonneg hη.le hlam_nonneg)]
      have hfac :
          (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
              (η * lam j) ≤
            (1 - η * lam j) ^ (2 * s) * m0 j * (4 * (N : ℝ) ^ 2 * η ^ 2 * lam j ^ 2) := by
        have hrew :
            (∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
                (η * lam j) =
              ((1 - η * lam j) ^ (2 * s) * m0 j) *
                ((∑ k ∈ Finset.range N, (1 - η * lam j) ^ (2 * k)) *
                  (1 - (1 - η * lam j) ^ N) * (η * lam j)) := by
          simp only [D, decayDiagMatrix_pow_mulVec, tailRiskProfile_apply, ← Finset.sum_mul]
          have hpow : ∀ k, (1 - η * lam j) ^ (2 * (k + s)) =
              (1 - η * lam j) ^ (2 * s) * (1 - η * lam j) ^ (2 * k) := fun k ↦ by
            rw [show 2 * (k + s) = 2 * s + 2 * k by ring, pow_add]
          simp_rw [hpow, ← Finset.mul_sum]
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (le_trans hgeom hsq_le)
          (mul_nonneg (pow_nonneg (h0 j) _) (hm0 j))
      by_cases hlam0 : lam j = 0
      · simp [tailRiskProfile_apply, hlam0]
      · have hlam_pos : 0 < lam j := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
        have hpos_prod : 0 < η ^ 2 * lam j := mul_pos (sq_pos_of_pos hη) hlam_pos
        rw [← mul_le_mul_iff_of_pos_right hpos_prod]
        have hcancel_lhs :
            ((1 / (η * (N : ℝ) ^ 2)) *
                ((∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j)) *
              (η ^ 2 * lam j) =
            (1 / (N : ℝ) ^ 2) *
              ((∑ k ∈ Finset.range N, ((D ^ (k + s)) *ᵥ m0) j) * tailRiskProfile lam η N j *
                (η * lam j)) := by
          field_simp
        have hcancel_rhs :
            4 * ((1 - η * lam j) ^ (2 * s) * lam j * m0 j) * (η ^ 2 * lam j) =
              (1 / (N : ℝ) ^ 2) *
                ((1 - η * lam j) ^ (2 * s) * m0 j * (4 * (N : ℝ) ^ 2 * η ^ 2 * lam j ^ 2)) := by
          field_simp
        rw [hcancel_lhs, hcancel_rhs]
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
  have hI2_geom :
      η * ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j ≤
        (kStar lam η N : ℝ) +
          4 * η ^ 2 * (N : ℝ) ^ 2 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.val < kStar lam η N), Finset.mul_sum]
    simp only [not_lt]
    refine add_le_add ?_ ?_
    · have hcard :
          (Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N)).card ≤
            kStar lam η N := by
        calc (Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N)).card
            ≤ (Finset.Iio (kStar lam η N)).card := by
              refine Finset.card_le_card_of_injOn Fin.val
                (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ = kStar lam η N := Nat.card_Iio _
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N),
              η * ((∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hgeom := geom_decay_tail_sq_bound
              (mul_nonneg hη.le (eigvalsH_nonneg hH j)) (h1 j) N
            have hrew :
                η * ((∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j) =
                  (∑ k ∈ Finset.range N, (1 - η * lam j) ^ (2 * k)) *
                    (1 - (1 - η * lam j) ^ N) * (η * lam j) := by
              simp only [D, decayDiagMatrix_pow_mulVec, tailRiskProfile_apply, ← Finset.sum_mul]
              ring
            rw [hrew]
            have hb0 : 0 ≤ 1 - (1 - η * lam j) ^ (2 * N) := by
              have : (1 - η * lam j) ^ (2 * N) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
              linarith
            have hb1 : 1 - (1 - η * lam j) ^ (2 * N) ≤ 1 := by
              have : 0 ≤ (1 - η * lam j) ^ (2 * N) := pow_nonneg (h0 j) _
              linarith
            nlinarith
        _ ≤ (kStar lam η N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact Nat.cast_le.mpr hcard
    · refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hgeom := geom_decay_tail_sq_bound (mul_nonneg hη.le (eigvalsH_nonneg hH j)) (h1 j) N
      have hrew :
          η * ((∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j) =
            (∑ k ∈ Finset.range N, (1 - η * lam j) ^ (2 * k)) *
              (1 - (1 - η * lam j) ^ N) * (η * lam j) := by
        simp only [D, decayDiagMatrix_pow_mulVec, tailRiskProfile_apply, ← Finset.sum_mul]
        ring
      rw [hrew]
      have hbern : 1 - (1 - η * lam j) ^ (2 * N) ≤ 2 * (N : ℝ) * (η * lam j) := by
        have hb := one_sub_pow_le_mul (h0 j) (hle1 j) (2 * N)
        push_cast at hb
        linarith
      have hbern_nonneg : 0 ≤ 1 - (1 - η * lam j) ^ (2 * N) := by
        have : (1 - η * lam j) ^ (2 * N) ≤ 1 := pow_le_one₀ (h0 j) (hle1 j)
        linarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
        (mul_nonneg hη.le (eigvalsH_nonneg hH j))]
  have hI2_num :
      (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
          2 * ((s + N : ℕ) : ℝ) * η *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.val < kStar lam η N), Finset.mul_sum]
    simp only [not_lt]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
    · have hb1 : 1 - (1 - η * lam j) ^ (2 * (s + N)) ≤ 1 := by
        have : 0 ≤ (1 - η * lam j) ^ (2 * (s + N)) := pow_nonneg (h0 j) _
        linarith
      exact mul_le_of_le_one_right (hm0 j) hb1
    · have hb := one_sub_pow_le_mul (h0 j) (hle1 j) (2 * (s + N))
      push_cast at hb
      have hb' : 1 - (1 - η * lam j) ^ (2 * (s + N)) ≤
          2 * ((s + N : ℕ) : ℝ) * (η * lam j) := by
        push_cast
        linarith
      calc m0 j * (1 - (1 - η * lam j) ^ (2 * (s + N)))
          ≤ m0 j * (2 * ((s + N : ℕ) : ℝ) * (η * lam j)) :=
            mul_le_mul_of_nonneg_left hb' (hm0 j)
        _ = 2 * ((s + N : ℕ) : ℝ) * η * (lam j * m0 j) := by ring
  have hI2_bound :
      (α * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
          ((N : ℝ) ^ 2 * (1 - η * α * H.trace))) *
        ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j ≤
      (α *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
            2 * ((s + N : ℕ) : ℝ) * η *
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j) /
        (η * (N : ℝ) * (1 - η * α * H.trace))) *
        (((kStar lam η N : ℝ) +
            4 * η ^ 2 * (N : ℝ) ^ 2 *
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j ^ 2) /
          (N : ℝ)) := by
    have hsum_nonneg :
        0 ≤ ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (Finset.sum_nonneg fun k _ ↦ by
          rw [decayDiagMatrix_pow_mulVec]
          exact mul_nonneg (pow_nonneg (h0 j) _) (eigvalsH_nonneg hH j))
        (hprof_nonneg j)
    have hnum_nonneg :
        0 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
          2 * ((s + N : ℕ) : ℝ) * η *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j := by
      refine add_nonneg (Finset.sum_nonneg fun j _ ↦ hm0 j)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (eigvalsH_nonneg hH j) (hm0 j)))
    calc (α * (∑ r, m0 r * (1 - (1 - η * lam r) ^ (2 * (s + N)))) /
            ((N : ℝ) ^ 2 * (1 - η * α * H.trace))) *
          ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j
        ≤ (α *
            ((∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j) /
            ((N : ℝ) ^ 2 * (1 - η * α * H.trace))) *
          ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI2_num hα) (by positivity))
            hsum_nonneg
      _ = (α *
            ((∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j) /
            (η * (N : ℝ) * (1 - η * α * H.trace))) *
          ((η * ∑ j, (∑ k ∈ Finset.range N, ((D ^ k) *ᵥ lam) j) * tailRiskProfile lam η N j) /
            (N : ℝ)) := by
          field_simp
      _ ≤ (α *
            ((∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < kStar lam η N), m0 j) +
              2 * ((s + N : ℕ) : ℝ) * η *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j * m0 j) /
            (η * (N : ℝ) * (1 - η * α * H.trace))) *
          (((kStar lam η N : ℝ) +
              4 * η ^ 2 * (N : ℝ) ^ 2 *
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ kStar lam η N ≤ j.val), lam j ^ 2) /
            (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI2_geom hN_pos.le)
            (div_nonneg (mul_nonneg hα hnum_nonneg) (by positivity))
  linarith

end BiasBounds

end Papers.arxiv_2506_15535
