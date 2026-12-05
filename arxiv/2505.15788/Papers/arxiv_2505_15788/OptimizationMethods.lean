module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Khatti, Daniel P. Robinson, Frank E.
   Curtis, "Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure
   Surrogates", arXiv:2505.15788 (v3), https://arxiv.org/abs/2505.15788, DOI:
   https://doi.org/10.5281/zenodo.19688444. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dataset Fairness Metrics and SQP Subproblem Optimality

This module formalizes the dataset fairness diagnostics from Appendix C and the sequential
quadratic programming (SQP) subproblem, active-set KKT system, and merit-function moving average
from Appendix D of Khatti, Robinson, and Curtis (`arXiv:2505.15788v3`).

## Main declarations
* `Papers.arxiv_2505_15788.roteDemographicParityViolation`: rote-learning demographic parity
  discrepancy `|P(Y = 1 | S = 1) - P(Y = 1 | S = 0)|`.
* `Papers.arxiv_2505_15788.roteEqualOpportunityViolation`: rote-learning equal opportunity
  discrepancy `|P(S = 1 | Y = 1) - P(S = 0 | Y = 1)|`.
* `Papers.arxiv_2505_15788.roteDisparateImpact`: rote-learning disparate impact ratio
  `min (p₀ / p₁) (p₁ / p₀)`.
* `Papers.arxiv_2505_15788.sqpSubproblemObj`: quadratic objective `gᵀ d + (1/2) dᵀ H d`.
* `Papers.arxiv_2505_15788.sqpSubproblem_unique_minimizer`: uniqueness of the QP solution over
  any convex feasible set when `H` is positive definite.
* `Papers.arxiv_2505_15788.sqpSubproblem_isMinOn_of_kkt`: global optimality of a primal-dual
  solution to the active-set KKT linear system with nonnegative multipliers.
* `Papers.arxiv_2505_15788.sqpMerit`: `ℓ₁` merit function `τ f + ‖r‖₁`.
* `Papers.arxiv_2505_15788.movingAvgMerit`: exponentially weighted moving average of merit values.

## Source correspondence
* `supplementary.tex` Appendix C: `roteDemographicParityViolation`,
  `roteEqualOpportunityViolation`, `roteDisparateImpact`, `allZeroAccuracy`, `allOneAccuracy`.
* `supplementary.tex` Appendix D (Algorithms 1–2): `sqpSubproblemObj`,
  `IsSqpSubproblemFeasible`, `SatisfiesActiveSetKKT`, `sqpSubproblem_unique_minimizer`,
  `sqpSubproblem_isMinOn_of_kkt`, `sqpMerit`, `movingAvgMerit`.
-/

public section

open scoped ProbabilityTheory

namespace Papers.arxiv_2505_15788

section DatasetMetrics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rote-learning demographic parity violation `|P(Y = 1 | S = 1) - P(Y = 1 | S = 0)|`. -/
noncomputable def roteDemographicParityViolation
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) : ℝ :=
  |(ℙ[{ω | Y ω = true} | {ω | S ω = true}]).toReal -
    (ℙ[{ω | Y ω = true} | {ω | S ω = false}]).toReal|

/-- Rote-learning equal opportunity violation `|P(S = 1 | Y = 1) - P(S = 0 | Y = 1)|`. -/
noncomputable def roteEqualOpportunityViolation
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) : ℝ :=
  |(ℙ[{ω | S ω = true} | {ω | Y ω = true}]).toReal -
    (ℙ[{ω | S ω = false} | {ω | Y ω = true}]).toReal|

/-- Rote-learning disparate impact `min (p₀ / p₁) (p₁ / p₀)` from group positive label rates. -/
@[expose] noncomputable def roteDisparateImpact (p₀ p₁ : ℝ) : ℝ :=
  min (p₀ / p₁) (p₁ / p₀)

theorem roteDisparateImpact_def (p₀ p₁ : ℝ) :
    roteDisparateImpact p₀ p₁ = min (p₀ / p₁) (p₁ / p₀) := rfl

theorem le_roteDisparateImpact_iff {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    δ ≤ roteDisparateImpact p₀ p₁ ↔ δ * p₁ ≤ p₀ ∧ δ * p₀ ≤ p₁ := by
  rw [roteDisparateImpact_def, le_min_iff, le_div_iff₀ hp₁, le_div_iff₀ hp₀]

/-- Constant all-zero prediction accuracy `P(Y = 0) / (P(Y = 0) + P(Y = 1))`. -/
noncomputable def allZeroAccuracy (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) : ℝ :=
  (ℙ {ω | Y ω = false}).toReal /
    ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal)

/-- Constant all-one prediction accuracy `P(Y = 1) / (P(Y = 0) + P(Y = 1))`. -/
noncomputable def allOneAccuracy (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) : ℝ :=
  (ℙ {ω | Y ω = true}).toReal /
    ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal)

theorem allZeroAccuracy_add_allOneAccuracy {ℙ : MeasureTheory.Measure Ω} {Y : Ω → Bool}
    (hpos : 0 < (ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal) :
    allZeroAccuracy ℙ Y + allOneAccuracy ℙ Y = 1 := by
  unfold allZeroAccuracy allOneAccuracy
  rw [← add_div, div_self (ne_of_gt hpos)]

end DatasetMetrics

section SqpSubproblem

/-- Quadratic objective `gᵀ d + (1/2) dᵀ H d` of the SQP step subproblem. -/
@[expose] noncomputable def sqpSubproblemObj {n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : ℝ :=
  dotProduct g d + (1 / 2 : ℝ) * dotProduct d (H.mulVec d)

theorem sqpSubproblemObj_def {n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    sqpSubproblemObj g H d = dotProduct g d + (1 / 2 : ℝ) * dotProduct d (H.mulVec d) := rfl

/-- Linearized inequality feasibility `J d ≤ -r` for the SQP step subproblem. -/
def IsSqpSubproblemFeasible {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (d : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, J.mulVec d i ≤ -r i

theorem convex_isSqpSubproblemFeasible {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) :
    Convex ℝ {d : Fin n → ℝ | IsSqpSubproblemFeasible J r d} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab i
  have hlin : J.mulVec (a • d₁ + b • d₂) i = a * J.mulVec d₁ i + b * J.mulVec d₂ i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin]
  have h1 : a * J.mulVec d₁ i ≤ a * (-r i) := mul_le_mul_of_nonneg_left (hd₁ i) ha
  have h2 : b * J.mulVec d₂ i ≤ b * (-r i) := mul_le_mul_of_nonneg_left (hd₂ i) hb
  calc
    a * J.mulVec d₁ i + b * J.mulVec d₂ i ≤ a * (-r i) + b * (-r i) := add_le_add h1 h2
    _ = (a + b) * (-r i) := by ring
    _ = -r i := by rw [hab, one_mul]

private lemma posDef_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    H.IsSymm := by
  ext i j
  have hij := congrFun (congrFun hH.1 i) j
  simpa [Matrix.conjTranspose_apply] using hij

private lemma posDef_dotProduct_mulVec_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (H.mulVec v) := by
  let x : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm v
  have hx : x ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi := DFunLike.congr_fun h i
    simpa [x] using hi
  have hpos := hH.2 hx
  have heq :
      (x.sum fun i xi => x.sum fun j xj => star xi * H i j * xj) =
        dotProduct v (H.mulVec v) := by
    rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ => by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change v i * H i j * v j = v i * (H i j * v j)
    ring
  rwa [heq] at hpos

private lemma quadratic_expansion_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (g d₁ d₂ : Fin n → ℝ) :
    sqpSubproblemObj g H d₂ - sqpSubproblemObj g H d₁ =
      dotProduct (g + H.mulVec d₁) (d₂ - d₁) +
        (1 / 2 : ℝ) * dotProduct (d₂ - d₁) (H.mulVec (d₂ - d₁)) := by
  have hsym : dotProduct (d₂ - d₁) (H.mulVec d₁) = dotProduct d₁ (H.mulVec (d₂ - d₁)) := by
    rw [Matrix.dotProduct_mulVec]
    have htr : Matrix.vecMul (d₂ - d₁) H = H.mulVec (d₂ - d₁) := by
      rw [← Matrix.mulVec_transpose, hH.eq]
    rw [htr, dotProduct_comm]
  have hsub_dp :
      dotProduct (H.mulVec d₁) d₂ - dotProduct (H.mulVec d₁) d₁ =
        dotProduct (d₂ - d₁) (H.mulVec d₁) := by
    rw [← dotProduct_sub, dotProduct_comm]
  have hdiff :
      dotProduct d₂ (H.mulVec d₂) - dotProduct d₁ (H.mulVec d₁) =
        2 * dotProduct (d₂ - d₁) (H.mulVec d₁) +
          dotProduct (d₂ - d₁) (H.mulVec (d₂ - d₁)) := by
    have hd₂ : d₂ = d₁ + (d₂ - d₁) := by ext i; simp
    conv_lhs => rw [hd₂]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    linarith [hsym]
  simp only [sqpSubproblemObj_def, add_dotProduct, dotProduct_sub]
  linarith [hsub_dp]

/-- Uniqueness of the optimal solution to the SQP QP subproblem over any convex feasible set
when the Hessian `H` is positive definite. -/
theorem sqpSubproblem_unique_minimizer {n : ℕ} {g : Fin n → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    {d₁ d₂ : Fin n → ℝ} (hd₁ : d₁ ∈ S) (hd₂ : d₂ ∈ S)
    (hmin₁ : ∀ d ∈ S, sqpSubproblemObj g H d₁ ≤ sqpSubproblemObj g H d)
    (hmin₂ : ∀ d ∈ S, sqpSubproblemObj g H d₂ ≤ sqpSubproblemObj g H d) :
    d₁ = d₂ := by
  by_contra hne
  have hdiff_ne : d₂ - d₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsymH : H.IsSymm := posDef_isSymm hH
  have hmid_mem : (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ ∈ S :=
    hS hd₁ hd₂ (by norm_num) (by norm_num) (by norm_num)
  have hval : sqpSubproblemObj g H d₁ = sqpSubproblemObj g H d₂ :=
    le_antisymm (hmin₁ d₂ hd₂) (hmin₂ d₁ hd₁)
  have hexp₁ := quadratic_expansion_symm hsymH g d₁ d₂
  have hlin_zero :
      dotProduct (g + H.mulVec d₁) (d₂ - d₁) =
        -((1 / 2 : ℝ) * dotProduct (d₂ - d₁) (H.mulVec (d₂ - d₁))) := by
    linarith
  have hmid_diff : (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ - d₁ = (1 / 2 : ℝ) • (d₂ - d₁) := by
    ext i
    simp
    ring
  have hexp_mid := quadratic_expansion_symm hsymH g d₁ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂)
  rw [hmid_diff] at hexp_mid
  have hlin_mid :
      dotProduct (g + H.mulVec d₁) ((1 / 2 : ℝ) • (d₂ - d₁)) =
        (1 / 2 : ℝ) * dotProduct (g + H.mulVec d₁) (d₂ - d₁) := by
    simp [dotProduct_smul]
  have hquad_mid :
      dotProduct ((1 / 2 : ℝ) • (d₂ - d₁)) (H.mulVec ((1 / 2 : ℝ) • (d₂ - d₁))) =
        (1 / 4 : ℝ) * dotProduct (d₂ - d₁) (H.mulVec (d₂ - d₁)) := by
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    ring
  have hpos : 0 < dotProduct (d₂ - d₁) (H.mulVec (d₂ - d₁)) :=
    posDef_dotProduct_mulVec_pos hH hdiff_ne
  have hstrict : sqpSubproblemObj g H ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) <
      sqpSubproblemObj g H d₁ := by
    linarith
  exact not_lt_of_ge (hmin₁ _ hmid_mem) hstrict

/-- Active-set KKT linear system `H d + J_Aᵀ y = -g` and `J_A d = -r_A`. -/
def SatisfiesActiveSetKKT {k n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (J_A : Matrix (Fin k) (Fin n) ℝ) (r_A : Fin k → ℝ)
    (d : Fin n → ℝ) (y : Fin k → ℝ) : Prop :=
  H.mulVec d + J_A.transpose.mulVec y = -g ∧ J_A.mulVec d = -r_A

/-- Global QP optimality of a primal-dual pair `(d, y)` solving the active-set KKT system with
nonnegative multipliers `y ≥ 0` when `H` is positive definite and `d` is feasible. -/
theorem sqpSubproblem_isMinOn_of_kkt {m k n : ℕ} {g : Fin n → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {J : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ}
    {act : Fin k → Fin m} {d : Fin n → ℝ} {y : Fin k → ℝ}
    (hy : ∀ j : Fin k, 0 ≤ y j)
    (hkkt : SatisfiesActiveSetKKT g H (J.submatrix act id) (r ∘ act) d y)
    {d' : Fin n → ℝ} (hd' : IsSqpSubproblemFeasible J r d') :
    sqpSubproblemObj g H d ≤ sqpSubproblemObj g H d' := by
  have hsymH : H.IsSymm := posDef_isSymm hH
  have hgrad : g + H.mulVec d = -((J.submatrix act id).transpose.mulVec y) := by
    have h1 := hkkt.1
    ext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hexp := quadratic_expansion_symm hsymH g d d'
  have hquad_nonneg : 0 ≤ dotProduct (d' - d) (H.mulVec (d' - d)) := by
    by_cases hne : d' - d = 0
    · simp [hne]
    · exact le_of_lt (posDef_dotProduct_mulVec_pos hH hne)
  have hlin_nonneg : 0 ≤ dotProduct (g + H.mulVec d) (d' - d) := by
    rw [hgrad, neg_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hsum :
        dotProduct ((J.submatrix act id).mulVec (d' - d)) y =
          ∑ j : Fin k, (J.submatrix act id).mulVec (d' - d) j * y j := rfl
    rw [hsum, neg_nonneg]
    refine Finset.sum_nonpos fun j _ => ?_
    have hact_eq : J.mulVec d (act j) = -r (act j) := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hkkt.2 j
    have hsub_le : (J.submatrix act id).mulVec (d' - d) j ≤ 0 := by
      have hsub_eq :
          (J.submatrix act id).mulVec (d' - d) j = J.mulVec d' (act j) - J.mulVec d (act j) := by
        simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [hsub_eq]
      have hfeas := hd' (act j)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hsub_le (hy j)
  linarith

/-- `ℓ₁` merit function `ϕ_k = τ f(w_k) + ‖r(w_k)‖₁` from Algorithm 2. -/
@[expose] noncomputable def sqpMerit {m : ℕ} (τ f : ℝ) (r : Fin m → ℝ) : ℝ :=
  τ * f + ∑ i : Fin m, |r i|

theorem sqpMerit_def {m : ℕ} (τ f : ℝ) (r : Fin m → ℝ) :
    sqpMerit τ f r = τ * f + ∑ i : Fin m, |r i| := rfl

theorem sqpMerit_nonneg {m : ℕ} {τ f : ℝ} (hτ : 0 ≤ τ) (hf : 0 ≤ f) (r : Fin m → ℝ) :
    0 ≤ sqpMerit τ f r := by
  rw [sqpMerit_def]
  exact add_nonneg (mul_nonneg hτ hf) (Finset.sum_nonneg fun i _ => abs_nonneg (r i))

/-- Exponentially weighted moving average recurrence `ϕ̄_k = η ϕ_k + (1 - η) ϕ̄_{k-1}`. -/
@[expose] noncomputable def movingAvgMerit (η : ℝ) (ϕ : ℕ → ℝ) : ℕ → ℝ
  | 0 => ϕ 0
  | k + 1 => η * ϕ (k + 1) + (1 - η) * movingAvgMerit η ϕ k

theorem movingAvgMerit_zero (η : ℝ) (ϕ : ℕ → ℝ) :
    movingAvgMerit η ϕ 0 = ϕ 0 := rfl

theorem movingAvgMerit_succ (η : ℝ) (ϕ : ℕ → ℝ) (k : ℕ) :
    movingAvgMerit η ϕ (k + 1) = η * ϕ (k + 1) + (1 - η) * movingAvgMerit η ϕ k := rfl

theorem movingAvgMerit_mem_Icc {η a b : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ϕ : ℕ → ℝ} (hϕ : ∀ k, ϕ k ∈ Set.Icc a b) (k : ℕ) :
    movingAvgMerit η ϕ k ∈ Set.Icc a b := by
  induction k with
  | zero => exact hϕ 0
  | succ k ih =>
    rw [movingAvgMerit_succ, Set.mem_Icc]
    have hk := hϕ (k + 1)
    have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    constructor <;> nlinarith [hk.1, hk.2, ih.1, ih.2]

end SqpSubproblem

end Papers.arxiv_2505_15788
