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
import Mathlib.Analysis.Normed.Module.FiniteDimension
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
  discrepancy `|P(Y = 1 | S = 1) - P(Y = 1 | S = 0)|` (DPVRL).
* `Papers.arxiv_2505_15788.roteDemographicRepresentationImbalanceViolation`: rote-learning
  demographic representation imbalance discrepancy `|P(S = 1 | Y = 1) - P(S = 0 | Y = 1)|`
  (DRIVRL).
* `Papers.arxiv_2505_15788.roteDisparateImpact`: rote-learning disparate impact ratio
  `min (p₀ / p₁) (p₁ / p₀)` (DIRL).
* `Papers.arxiv_2505_15788.sqpSubproblemObj`: quadratic objective `gᵀ d + (1/2) dᵀ H d`.
* `Papers.arxiv_2505_15788.sqpSubproblem_unique_minimizer`,
  `Papers.arxiv_2505_15788.sqpSubproblem_exists_minimizer`,
  `Papers.arxiv_2505_15788.sqpSubproblem_existsUnique_minimizer`, and
  `Papers.arxiv_2505_15788.sqpSubproblem_feasible_existsUnique_minimizer`: existence and uniqueness
  of the QP solution over nonempty closed convex feasible sets when `H` is positive definite.
* `Papers.arxiv_2505_15788.sqpSubproblem_isMinOn_of_kkt`: global optimality of a primal-dual
  solution to the active-set KKT linear system with nonnegative multipliers.
* `Papers.arxiv_2505_15788.sqpMerit`: `ℓ₁` merit function `τ f + ‖r‖₁`.
* `Papers.arxiv_2505_15788.movingAvgMerit`: exponentially weighted moving average of merit values.

## Source correspondence
* `supplementary.tex` Appendix C: `roteDemographicParityViolation`,
  `roteDemographicRepresentationImbalanceViolation`, `roteDisparateImpact`, `allZeroAccuracy`,
  `allOneAccuracy`.
* `supplementary.tex` Appendix D (Algorithms 1–2): `sqpSubproblemObj`,
  `IsSqpSubproblemFeasible`, `SatisfiesActiveSetKKT`, `sqpSubproblem_exists_minimizer`,
  `sqpSubproblem_unique_minimizer`, `sqpSubproblem_existsUnique_minimizer`,
  `sqpSubproblem_feasible_existsUnique_minimizer`, `sqpSubproblem_isMinOn_of_kkt`, `sqpMerit`,
  `movingAvgMerit`.
-/

public section

open scoped ProbabilityTheory

namespace Papers.arxiv_2505_15788

section DatasetMetrics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rote-learning demographic parity violation `|P(Y = 1 | S = 1) - P(Y = 1 | S = 0)|`
(DPVRL, `supplementary.tex` App. C). -/
@[expose] noncomputable def roteDemographicParityViolation
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) : ℝ :=
  |(ℙ[{ω | Y ω = true} | {ω | S ω = true}]).toReal -
    (ℙ[{ω | Y ω = true} | {ω | S ω = false}]).toReal|

theorem roteDemographicParityViolation_def
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) :
    roteDemographicParityViolation ℙ S Y =
      |(ℙ[{ω | Y ω = true} | {ω | S ω = true}]).toReal -
        (ℙ[{ω | Y ω = true} | {ω | S ω = false}]).toReal| := rfl

/-- Rote-learning demographic representation imbalance violation
`|P(S = 1 | Y = 1) - P(S = 0 | Y = 1)|` (DRIVRL, `supplementary.tex` App. C). -/
@[expose] noncomputable def roteDemographicRepresentationImbalanceViolation
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) : ℝ :=
  |(ℙ[{ω | S ω = true} | {ω | Y ω = true}]).toReal -
    (ℙ[{ω | S ω = false} | {ω | Y ω = true}]).toReal|

theorem roteDemographicRepresentationImbalanceViolation_def
    (ℙ : MeasureTheory.Measure Ω) (S Y : Ω → Bool) :
    roteDemographicRepresentationImbalanceViolation ℙ S Y =
      |(ℙ[{ω | S ω = true} | {ω | Y ω = true}]).toReal -
        (ℙ[{ω | S ω = false} | {ω | Y ω = true}]).toReal| := rfl

/-- Rote-learning disparate impact `min (p₀ / p₁) (p₁ / p₀)` from group positive label rates. -/
@[expose] noncomputable def roteDisparateImpact (p₀ p₁ : ℝ) : ℝ :=
  min (p₀ / p₁) (p₁ / p₀)

theorem roteDisparateImpact_def (p₀ p₁ : ℝ) :
    roteDisparateImpact p₀ p₁ = min (p₀ / p₁) (p₁ / p₀) := rfl

theorem le_roteDisparateImpact_iff {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    δ ≤ roteDisparateImpact p₀ p₁ ↔ δ * p₁ ≤ p₀ ∧ δ * p₀ ≤ p₁ := by
  rw [roteDisparateImpact_def, le_min_iff, le_div_iff₀ hp₁, le_div_iff₀ hp₀]

/-- Constant all-zero prediction accuracy `P(Y = 0) / (P(Y = 0) + P(Y = 1))`. -/
@[expose] noncomputable def allZeroAccuracy (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) : ℝ :=
  (ℙ {ω | Y ω = false}).toReal /
    ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal)

theorem allZeroAccuracy_def (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) :
    allZeroAccuracy ℙ Y =
      (ℙ {ω | Y ω = false}).toReal /
        ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal) := rfl

/-- Constant all-one prediction accuracy `P(Y = 1) / (P(Y = 0) + P(Y = 1))`. -/
@[expose] noncomputable def allOneAccuracy (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) : ℝ :=
  (ℙ {ω | Y ω = true}).toReal /
    ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal)

theorem allOneAccuracy_def (ℙ : MeasureTheory.Measure Ω) (Y : Ω → Bool) :
    allOneAccuracy ℙ Y =
      (ℙ {ω | Y ω = true}).toReal /
        ((ℙ {ω | Y ω = false}).toReal + (ℙ {ω | Y ω = true}).toReal) := rfl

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

theorem isSqpSubproblemFeasible_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (d : Fin n → ℝ) :
    IsSqpSubproblemFeasible J r d ↔ ∀ i : Fin m, J.mulVec d i ≤ -r i :=
  Iff.rfl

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

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isClosed_isSqpSubproblemFeasible {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) :
    IsClosed {d : Fin n → ℝ | IsSqpSubproblemFeasible J r d} := by
  have hset : {d : Fin n → ℝ | IsSqpSubproblemFeasible J r d} =
      ⋂ i : Fin m, {d : Fin n → ℝ | J.mulVec d i ≤ -r i} := by
    ext d
    simp [IsSqpSubproblemFeasible]
  rw [hset]
  refine isClosed_iInter fun i => ?_
  have hcont : Continuous (fun d : Fin n → ℝ => J.mulVec d i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum _ _ fun j _ => continuous_const.mul (continuous_apply j)
  exact isClosed_le hcont continuous_const

private lemma continuous_quadForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun d : Fin n → ℝ => dotProduct d (H.mulVec d)) := by
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_sum _ _ fun i _ =>
    (continuous_apply i).mul (continuous_sum _ _ fun j _ =>
      continuous_const.mul (continuous_apply j))

private lemma continuous_sqpSubproblemObj {n : ℕ} (g : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (sqpSubproblemObj g H) := by
  have hlin : Continuous (fun d : Fin n → ℝ => dotProduct g d) := by
    simp only [dotProduct]
    exact continuous_sum _ _ fun i _ => continuous_const.mul (continuous_apply i)
  have hquad : Continuous (fun d : Fin n → ℝ => (1 / 2 : ℝ) * dotProduct d (H.mulVec d)) :=
    continuous_const.mul (continuous_quadForm H)
  have heq : sqpSubproblemObj g H =
      fun d => dotProduct g d + (1 / 2 : ℝ) * dotProduct d (H.mulVec d) := rfl
  rw [heq]
  exact hlin.add hquad

/-- Existence of an optimal solution to the SQP QP subproblem over any nonempty closed feasible
set when the Hessian `H` is positive definite. -/
theorem sqpSubproblem_exists_minimizer {n : ℕ} (g : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {S : Set (Fin n → ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ d ∈ S, ∀ d' ∈ S, sqpSubproblemObj g H d ≤ sqpSubproblemObj g H d' := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨d₀, hd₀⟩ := hS_ne
    exact ⟨d₀, hd₀, fun d' _ => by rw [Subsingleton.elim d' d₀]⟩
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let v₀ : Fin n → ℝ := fun _ => 1
    have hv₀ : ‖v₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        norm_num [v₀]
      · have hle := norm_le_pi_norm v₀ i₀
        simpa [v₀, Real.norm_eq_abs] using hle
    have hsphere_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
      ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
    obtain ⟨vₘ, hvₘ_mem, hvₘ_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsphere_ne
        (continuous_quadForm H).continuousOn
    have hvₘ_norm : ‖vₘ‖ = 1 := mem_sphere_zero_iff_norm.mp hvₘ_mem
    have hvₘ_ne : vₘ ≠ 0 := norm_ne_zero_iff.mp (by rw [hvₘ_norm]; exact one_ne_zero)
    set c : ℝ := dotProduct vₘ (H.mulVec vₘ)
    have hc : 0 < c := posDef_dotProduct_mulVec_pos hH hvₘ_ne
    have hcoercive : ∀ d : Fin n → ℝ, c * ‖d‖ ^ 2 ≤ dotProduct d (H.mulVec d) := by
      intro d
      by_cases hd : d = 0
      · subst hd
        simp
      · have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
        have hu_mem : (‖d‖⁻¹ • d) ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hmin : c ≤ dotProduct (‖d‖⁻¹ • d) (H.mulVec (‖d‖⁻¹ • d)) := hvₘ_min hu_mem
        have hquad : dotProduct (‖d‖⁻¹ • d) (H.mulVec (‖d‖⁻¹ • d)) =
            (‖d‖⁻¹) ^ 2 * dotProduct d (H.mulVec d) := by
          simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
          ring
        rw [hquad] at hmin
        have hsq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hnorm_pos
        have hmul := mul_le_mul_of_nonneg_left hmin hsq_pos.le
        have hcancel : ‖d‖ ^ 2 * ((‖d‖⁻¹) ^ 2 * dotProduct d (H.mulVec d)) =
            dotProduct d (H.mulVec d) := by
          field_simp [hnorm_pos.ne']
        linarith
    set C : ℝ := ∑ i : Fin n, |g i|
    have hlin_bound : ∀ d : Fin n → ℝ, -dotProduct g d ≤ C * ‖d‖ := by
      intro d
      have h1 : -dotProduct g d ≤ |dotProduct g d| := neg_le_abs _
      have h2 : |dotProduct g d| ≤ ∑ i : Fin n, |g i * d i| := Finset.abs_sum_le_sum_abs _ _
      have h3 : ∑ i : Fin n, |g i * d i| ≤ C * ‖d‖ := by
        calc ∑ i : Fin n, |g i * d i|
            = ∑ i : Fin n, |g i| * |d i| := by simp [abs_mul]
          _ ≤ ∑ i : Fin n, |g i| * ‖d‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hni : |d i| ≤ ‖d‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
              exact mul_le_mul_of_nonneg_left hni (abs_nonneg _)
          _ = C * ‖d‖ := by rw [← Finset.sum_mul]
      linarith
    obtain ⟨d₀, hd₀⟩ := hS_ne
    set M : ℝ := sqpSubproblemObj g H d₀
    set R : ℝ := max ‖d₀‖ (max 1 (2 * (C + |M| + 1) / c))
    let K : Set (Fin n → ℝ) := S ∩ Metric.closedBall 0 R
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin n → ℝ) R).inter_left hS_closed
    have hK_ne : K.Nonempty := ⟨d₀, hd₀, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
    obtain ⟨d, hd_mem, hd_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (continuous_sqpSubproblemObj g H).continuousOn
    refine ⟨d, hd_mem.1, fun d' hd' => ?_⟩
    by_cases hd'_ball : d' ∈ Metric.closedBall (0 : Fin n → ℝ) R
    · exact hd_min ⟨hd', hd'_ball⟩
    · have hR_lt : R < ‖d'‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hd'_ball
      have h1_lt : 1 ≤ ‖d'‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_lt.le
      have hc_lt : 2 * (C + |M| + 1) / c < ‖d'‖ :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR_lt
      have hsub : C + |M| + 1 < (c / 2) * ‖d'‖ := by
        have hmul := (div_lt_iff₀ hc).mp hc_lt
        linarith
      have hquad_big : |M| + 1 < (c / 2) * ‖d'‖ ^ 2 - C * ‖d'‖ := by
        have h1' : |M| + 1 < (c / 2) * ‖d'‖ - C := by linarith
        have h2' : |M| + 1 ≤ ‖d'‖ * (|M| + 1) := le_mul_of_one_le_left (by positivity) h1_lt
        have h3' : ‖d'‖ * (|M| + 1) < ‖d'‖ * ((c / 2) * ‖d'‖ - C) :=
          mul_lt_mul_of_pos_left h1' (by positivity)
        have h4' : ‖d'‖ * ((c / 2) * ‖d'‖ - C) = (c / 2) * ‖d'‖ ^ 2 - C * ‖d'‖ := by ring
        linarith
      have hobj_d' : M < sqpSubproblemObj g H d' := by
        have hcoer := hcoercive d'
        have hlin := hlin_bound d'
        have hM_le : M ≤ |M| := le_abs_self M
        rw [sqpSubproblemObj_def]
        linarith
      have hd_le_M : sqpSubproblemObj g H d ≤ M :=
        hd_min ⟨hd₀, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
      exact le_of_lt (lt_of_le_of_lt hd_le_M hobj_d')

/-- Existence and uniqueness of the optimal solution to the SQP QP subproblem over any nonempty
closed convex feasible set when the Hessian `H` is positive definite. -/
theorem sqpSubproblem_existsUnique_minimizer {n : ℕ} (g : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {S : Set (Fin n → ℝ)} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) :
    ∃! d : Fin n → ℝ, d ∈ S ∧ ∀ d' ∈ S, sqpSubproblemObj g H d ≤ sqpSubproblemObj g H d' := by
  obtain ⟨d, hd, hmin⟩ := sqpSubproblem_exists_minimizer g hH hS_closed hS_ne
  exact ⟨d, ⟨hd, hmin⟩, fun d' ⟨hd', hmin'⟩ =>
    sqpSubproblem_unique_minimizer hH hS_conv hd' hd hmin' hmin⟩

/-- Existence and uniqueness of the optimal solution to the linearized inequality QP subproblem
(`supplementary.tex` App. D) whenever its feasible region is nonempty and `H` is positive
definite. -/
theorem sqpSubproblem_feasible_existsUnique_minimizer {m n : ℕ} (g : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (J : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hfeas : ({d : Fin n → ℝ | IsSqpSubproblemFeasible J r d}).Nonempty) :
    ∃! d : Fin n → ℝ, IsSqpSubproblemFeasible J r d ∧
      ∀ d' : Fin n → ℝ, IsSqpSubproblemFeasible J r d' →
        sqpSubproblemObj g H d ≤ sqpSubproblemObj g H d' :=
  sqpSubproblem_existsUnique_minimizer g hH
    (isClosed_isSqpSubproblemFeasible J r) (convex_isSqpSubproblemFeasible J r) hfeas

/-- Active-set KKT linear system `H d + J_Aᵀ y = -g` and `J_A d = -r_A` (correcting the
block-transpose typo in `supplementary.tex` App. D, where `J_A` and `J_Aᵀ` are swapped). -/
def SatisfiesActiveSetKKT {k n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (J_A : Matrix (Fin k) (Fin n) ℝ) (r_A : Fin k → ℝ)
    (d : Fin n → ℝ) (y : Fin k → ℝ) : Prop :=
  H.mulVec d + J_A.transpose.mulVec y = -g ∧ J_A.mulVec d = -r_A

theorem satisfiesActiveSetKKT_iff {k n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (J_A : Matrix (Fin k) (Fin n) ℝ) (r_A : Fin k → ℝ)
    (d : Fin n → ℝ) (y : Fin k → ℝ) :
    SatisfiesActiveSetKKT g H J_A r_A d y ↔
      H.mulVec d + J_A.transpose.mulVec y = -g ∧ J_A.mulVec d = -r_A :=
  Iff.rfl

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
