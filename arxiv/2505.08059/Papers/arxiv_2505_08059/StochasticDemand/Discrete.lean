module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Moments.MeanStdRisk
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Measure-Theoretic and Discrete Variational Reliability Optimization

Formalization of the general measure-theoretic travel-time reliability cost functional, the
finite-scenario discrete reliability program, its convexity and KKT conditions, global minimizer
existence, and Proposition 3.1 (threshold structure under monotone lower bounds) from Section 3.2
of Hammerl, Seshadri, Rasmussen, and Nielsen (`arXiv:2505.08059`).

## Main declarations

- `Papers.arxiv_2505_08059.travelReliabilityCost`,
  `Papers.arxiv_2505_08059.travelReliabilityCost_eq_mul_meanStdRisk`,
  `Papers.arxiv_2505_08059.travelReliabilityCost_convex`
- `Papers.arxiv_2505_08059.discreteMean`, `Papers.arxiv_2505_08059.discreteVar`,
  `Papers.arxiv_2505_08059.discreteStd`, `Papers.arxiv_2505_08059.discreteReliabilityCost`,
  `Papers.arxiv_2505_08059.discreteReliabilityLagrangian`,
  `Papers.arxiv_2505_08059.convexOn_discreteStd`,
  `Papers.arxiv_2505_08059.convexOn_discreteReliabilityCost`,
  `Papers.arxiv_2505_08059.hasDerivAt_discreteReliabilityCost_update`,
  `Papers.arxiv_2505_08059.hasDerivAt_discreteReliabilityLagrangian_update`,
  `Papers.arxiv_2505_08059.discreteOptimal_kkt_conditions`,
  `Papers.arxiv_2505_08059.discreteOptimal_of_kkt`
- `Papers.arxiv_2505_08059.continuous_discreteReliabilityCost`,
  `Papers.arxiv_2505_08059.exists_discreteReliabilityCost_minimizer`,
  `Papers.arxiv_2505_08059.discreteOptimal_threshold_structure`,
  `Papers.arxiv_2505_08059.not_discreteBreakpointMin_eq_globalMin`,
  `Papers.arxiv_2505_08059.convexOn_discreteThreshold_Icc`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2505_08059

section GeneralReliability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic travel-time reliability cost functional
$\alpha \int X\,d\mu + (1 - \alpha)\sqrt{\mathrm{Var}_\mu(X)}$. -/
def travelReliabilityCost (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  α * (∫ ω, X ω ∂μ) + (1 - α) * Real.sqrt (variance X μ)

lemma travelReliabilityCost_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    travelReliabilityCost α X μ =
      α * (∫ ω, X ω ∂μ) + (1 - α) * Real.sqrt (variance X μ) := rfl

@[simp, grind =]
lemma travelReliabilityCost_apply (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    travelReliabilityCost α X μ =
      α * (∫ ω, X ω ∂μ) + (1 - α) * Real.sqrt (variance X μ) := rfl

/-- For nonzero `α`, `travelReliabilityCost α X μ = α * meanStdRisk ((1 - α) / α) X μ`. -/
theorem travelReliabilityCost_eq_mul_meanStdRisk {α : ℝ} (hα : α ≠ 0)
    (X : Ω → ℝ) (μ : Measure Ω) :
    travelReliabilityCost α X μ = α * meanStdRisk ((1 - α) / α) X μ := by
  rw [travelReliabilityCost_def, meanStdRisk_def]
  have hmul : α * ((1 - α) / α) = 1 - α := mul_div_cancel₀ (1 - α) hα
  calc α * (∫ ω, X ω ∂μ) + (1 - α) * Real.sqrt (variance X μ)
      = α * (∫ ω, X ω ∂μ) + (α * ((1 - α) / α)) * Real.sqrt (variance X μ) := by rw [hmul]
    _ = α * ((∫ ω, X ω ∂μ) + (1 - α) / α * Real.sqrt (variance X μ)) := by ring

/-- Convexity of `travelReliabilityCost α` on $L^2(\mu)$ whenever `α ≤ 1`. -/
theorem travelReliabilityCost_convex {μ : Measure Ω} [IsFiniteMeasure μ] {α t : ℝ}
    (hα : α ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    travelReliabilityCost α (fun ω ↦ t * X ω + (1 - t) * Y ω) μ ≤
      t * travelReliabilityCost α X μ + (1 - t) * travelReliabilityCost α Y μ := by
  rw [travelReliabilityCost_def, travelReliabilityCost_def, travelReliabilityCost_def]
  have hint : ∫ ω, (t * X ω + (1 - t) * Y ω) ∂μ =
      t * (∫ ω, X ω ∂μ) + (1 - t) * (∫ ω, Y ω ∂μ) := by
    rw [integral_add ((hX.integrable one_le_two).const_mul t)
      ((hY.integrable one_le_two).const_mul (1 - t)), integral_const_mul, integral_const_mul]
  have hstd : Real.sqrt (variance (fun ω ↦ t * X ω + (1 - t) * Y ω) μ) ≤
      t * Real.sqrt (variance X μ) + (1 - t) * Real.sqrt (variance Y μ) := by
    have hadd := sqrt_variance_add_le (hX.const_mul t) (hY.const_mul (1 - t))
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0,
      variance_const_mul, Real.sqrt_mul (sq_nonneg (1 - t)),
      Real.sqrt_sq (sub_nonneg.mpr ht1)] at hadd
    exact hadd
  rw [hint]; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα; nlinarith

end GeneralReliability

section DiscreteReliability

variable {n : ℕ}

/-- Discrete scenario mean `∑ i, p i * T i` on `Fin n`. -/
def discreteMean (p T : Fin n → ℝ) : ℝ := ∑ i, p i * T i

lemma discreteMean_def (p T : Fin n → ℝ) : discreteMean p T = ∑ i, p i * T i := rfl

@[simp, grind =]
lemma discreteMean_apply (p T : Fin n → ℝ) : discreteMean p T = ∑ i, p i * T i := rfl

/-- `discreteMean` agrees with `ProbabilityTheory.finMean`. -/
theorem discreteMean_eq_finMean (p T : Fin n → ℝ) : discreteMean p T = finMean p T := rfl

/-- Discrete scenario variance `∑ i, p i * (T i - discreteMean p T) ^ 2` on `Fin n`. -/
def discreteVar (p T : Fin n → ℝ) : ℝ := ∑ i, p i * (T i - discreteMean p T) ^ 2

lemma discreteVar_def (p T : Fin n → ℝ) :
    discreteVar p T = ∑ i, p i * (T i - discreteMean p T) ^ 2 := rfl

@[simp, grind =]
lemma discreteVar_apply (p T : Fin n → ℝ) :
    discreteVar p T = ∑ i, p i * (T i - discreteMean p T) ^ 2 := rfl

/-- `discreteVar` agrees with `ProbabilityTheory.finVariance`. -/
theorem discreteVar_eq_finVariance (p T : Fin n → ℝ) : discreteVar p T = finVariance p T := rfl

/-- Discrete scenario standard deviation `Real.sqrt (discreteVar p T)`. -/
def discreteStd (p T : Fin n → ℝ) : ℝ := Real.sqrt (discreteVar p T)

lemma discreteStd_def (p T : Fin n → ℝ) : discreteStd p T = Real.sqrt (discreteVar p T) := rfl

@[simp, grind =]
lemma discreteStd_apply (p T : Fin n → ℝ) : discreteStd p T = Real.sqrt (discreteVar p T) := rfl

/-- Discrete travel-time reliability cost `α * discreteMean p T + (1 - α) * discreteStd p T`. -/
def discreteReliabilityCost (α : ℝ) (p T : Fin n → ℝ) : ℝ :=
  α * discreteMean p T + (1 - α) * discreteStd p T

lemma discreteReliabilityCost_def (α : ℝ) (p T : Fin n → ℝ) :
    discreteReliabilityCost α p T = α * discreteMean p T + (1 - α) * discreteStd p T := rfl

@[simp, grind =]
lemma discreteReliabilityCost_apply (α : ℝ) (p T : Fin n → ℝ) :
    discreteReliabilityCost α p T = α * discreteMean p T + (1 - α) * discreteStd p T := rfl

/-- For nonzero `α`, `discreteReliabilityCost α p T = α * finMeanStdRisk ((1 - α) / α) p T`. -/
theorem discreteReliabilityCost_eq_mul_finMeanStdRisk {α : ℝ} (hα : α ≠ 0) (p T : Fin n → ℝ) :
    discreteReliabilityCost α p T = α * finMeanStdRisk ((1 - α) / α) p T := by
  rw [discreteReliabilityCost_def, discreteStd_def, discreteMean_eq_finMean,
    discreteVar_eq_finVariance, finMeanStdRisk_def]
  have hmul : α * ((1 - α) / α) = 1 - α := mul_div_cancel₀ (1 - α) hα
  calc α * finMean p T + (1 - α) * √(finVariance p T)
      = α * finMean p T + (α * ((1 - α) / α)) * √(finVariance p T) := by rw [hmul]
    _ = α * (finMean p T + (1 - α) / α * √(finVariance p T)) := by ring

/-- Discrete Lagrangian `discreteReliabilityCost α p T + ∑ i, lam i * (Tmin i - T i)`. -/
def discreteReliabilityLagrangian (α : ℝ) (p Tmin T lam : Fin n → ℝ) : ℝ :=
  discreteReliabilityCost α p T + ∑ i, lam i * (Tmin i - T i)

lemma discreteReliabilityLagrangian_def (α : ℝ) (p Tmin T lam : Fin n → ℝ) :
    discreteReliabilityLagrangian α p Tmin T lam =
      discreteReliabilityCost α p T + ∑ i, lam i * (Tmin i - T i) := rfl

@[simp, grind =]
lemma discreteReliabilityLagrangian_apply (α : ℝ) (p Tmin T lam : Fin n → ℝ) :
    discreteReliabilityLagrangian α p Tmin T lam =
      discreteReliabilityCost α p T + ∑ i, lam i * (Tmin i - T i) := rfl

private lemma discreteMean_smul (c : ℝ) (p T : Fin n → ℝ) :
    discreteMean p (c • T) = c * discreteMean p T := by
  simp only [discreteMean_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma discreteStd_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (p T : Fin n → ℝ) :
    discreteStd p (c • T) = c * discreteStd p T := by
  rw [discreteStd_def, discreteStd_def, discreteVar_def, discreteVar_def, discreteMean_smul]
  have hpull : ∑ i, p i * ((c • T) i - c * discreteMean p T) ^ 2 =
      c ^ 2 * ∑ i, p i * (T i - discreteMean p T) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hpull, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma weighted_cauchy_schwarz {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (u v : Fin n → ℝ) :
    ∑ i, p i * (u i * v i) ≤
      Real.sqrt (∑ i, p i * u i ^ 2) * Real.sqrt (∑ i, p i * v i ^ 2) := by
  have h1 : ∑ i, p i * (u i * v i) =
      ∑ i, (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * v i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      calc p i * (u i * v i) = (Real.sqrt (p i) * Real.sqrt (p i)) * (u i * v i) := by
            rw [Real.mul_self_sqrt (hp i)]
        _ = (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * v i) := by ring
  have h2 : ∑ i, (Real.sqrt (p i) * u i) ^ 2 = ∑ i, p i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp i)]
  have h3 : ∑ i, (Real.sqrt (p i) * v i) ^ 2 = ∑ i, p i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp i)]
  have hsq : (∑ i, p i * (u i * v i)) ^ 2 ≤
      (∑ i, p i * u i ^ 2) * (∑ i, p i * v i ^ 2) := by
    rw [h1, ← h2, ← h3]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc ∑ i, p i * (u i * v i) ≤ |∑ i, p i * (u i * v i)| := le_abs_self _
    _ = Real.sqrt ((∑ i, p i * (u i * v i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, p i * u i ^ 2) * (∑ i, p i * v i ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i, p i * u i ^ 2) * Real.sqrt (∑ i, p i * v i ^ 2) :=
      Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)) _

private lemma discreteStd_add_le {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (T₁ T₂ : Fin n → ℝ) :
    discreteStd p (T₁ + T₂) ≤ discreteStd p T₁ + discreteStd p T₂ := by
  rw [discreteStd_def, discreteStd_def, discreteStd_def]
  have hvar₁ : 0 ≤ discreteVar p T₁ := finVariance_nonneg hp T₁
  have hvar₂ : 0 ≤ discreteVar p T₂ := finVariance_nonneg hp T₂
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  let u : Fin n → ℝ := fun i ↦ T₁ i - discreteMean p T₁
  let v : Fin n → ℝ := fun i ↦ T₂ i - discreteMean p T₂
  have hexpand : discreteVar p (T₁ + T₂) =
      discreteVar p T₁ + 2 * (∑ i, p i * (u i * v i)) + discreteVar p T₂ := by
    rw [discreteVar_def, discreteVar_def, discreteVar_def]
    have hmean : discreteMean p (T₁ + T₂) = discreteMean p T₁ + discreteMean p T₂ := by
      simp only [discreteMean_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hterm : ∀ i, p i * ((T₁ + T₂) i - (discreteMean p T₁ + discreteMean p T₂)) ^ 2 =
        p i * u i ^ 2 + 2 * (p i * (u i * v i)) + p i * v i ^ 2 := by
      intro i; simp only [Pi.add_apply, u, v]; ring
    rw [hmean]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hcs := weighted_cauchy_schwarz hp u v
  rw [← discreteVar_def, ← discreteVar_def] at hcs
  rw [hexpand]; nlinarith [Real.sq_sqrt hvar₁, Real.sq_sqrt hvar₂]

/-- Convexity of `discreteStd p` on `Fin n → ℝ` for nonnegative weights `p`. -/
theorem convexOn_discreteStd {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (discreteStd p) := by
  refine ⟨convex_univ, fun T₁ _ T₂ _ a b ha hb _ ↦ ?_⟩
  calc discreteStd p (a • T₁ + b • T₂)
      ≤ discreteStd p (a • T₁) + discreteStd p (b • T₂) := discreteStd_add_le hp _ _
    _ = a • discreteStd p T₁ + b • discreteStd p T₂ := by
      rw [discreteStd_smul_of_nonneg ha, discreteStd_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Convexity of `discreteReliabilityCost α p` whenever `α ≤ 1` and `∀ i, 0 ≤ p i`. -/
theorem convexOn_discreteReliabilityCost {α : ℝ} (hα : α ≤ 1) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) : ConvexOn ℝ Set.univ (discreteReliabilityCost α p) := by
  refine ⟨convex_univ, fun T₁ _ T₂ _ a b ha hb _ ↦ ?_⟩
  have hmean : discreteMean p (a • T₁ + b • T₂) =
      a * discreteMean p T₁ + b * discreteMean p T₂ := by
    simp only [discreteMean_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstd : discreteStd p (a • T₁ + b • T₂) ≤ a * discreteStd p T₁ + b * discreteStd p T₂ :=
    (discreteStd_add_le hp _ _).trans_eq
      (by rw [discreteStd_smul_of_nonneg ha, discreteStd_smul_of_nonneg hb])
  rw [discreteReliabilityCost_def, discreteReliabilityCost_def, discreteReliabilityCost_def, hmean]
  simp only [smul_eq_mul]; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα; nlinarith

/-- Exact partial derivative of `discreteReliabilityCost α p` in coordinate `i` when `∑ k, p k = 1`
and `0 < discreteStd p T`. -/
theorem hasDerivAt_discreteReliabilityCost_update (α : ℝ) {p : Fin n → ℝ}
    (hp1 : ∑ k, p k = 1) (T : Fin n → ℝ) (hstd : 0 < discreteStd p T) (i : Fin n) :
    HasDerivAt (fun x ↦ discreteReliabilityCost α p (Function.update T i x))
      (p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T)) (T i) := by
  classical
  have hvar : 0 < finVariance p T := by
    rw [← discreteVar_eq_finVariance]
    exact lt_of_not_ge fun hle ↦ (Real.sqrt_eq_zero_of_nonpos hle).not_gt
      (by simpa only [discreteStd_def] using hstd)
  have hx : ∀ k : Fin n,
      HasDerivAt (fun x ↦ Function.update T i x k) (if k = i then 1 else 0) (T i) := by
    intro k
    by_cases hki : k = i
    · subst hki; simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' (T k)
    · have hconst : (fun x ↦ Function.update T i x k) = fun _ ↦ T k := by
        ext x; exact Function.update_of_ne hki x T
      rw [hconst, ite_eq_right_iff.mpr fun h ↦ absurd h hki]
      exact hasDerivAt_const (T i) (T k)
  have h0 : Function.update T i (T i) = T := Function.update_eq_self i T
  have hm : HasDerivAt (fun x ↦ discreteMean p (Function.update T i x)) (p i) (T i) := by
    have h := hasDerivAt_finMean (w := p) hx
    have hval : finMean p (fun k ↦ if k = i then (1 : ℝ) else 0) = p i := by
      rw [finMean_def]; simp [mul_ite]
    rw [hval] at h; simpa only [discreteMean_eq_finMean] using h
  have hv : HasDerivAt (fun x ↦ discreteVar p (Function.update T i x))
      (2 * p i * (T i - discreteMean p T)) (T i) := by
    have h := hasDerivAt_finVariance hp1 hx
    have hval : 2 * ∑ k, p k * (Function.update T i (T i) k -
        finMean p (Function.update T i (T i))) * (if k = i then (1 : ℝ) else 0) =
        2 * p i * (T i - discreteMean p T) := by
      rw [h0, ← discreteMean_eq_finMean]; simp [mul_ite, mul_assoc]
    rw [hval] at h; simpa only [discreteVar_eq_finVariance] using h
  have hs : HasDerivAt (fun x ↦ discreteStd p (Function.update T i x))
      (p i * (T i - discreteMean p T) / discreteStd p T) (T i) := by
    have hvar0 : discreteVar p (Function.update T i (T i)) ≠ 0 := by
      rw [h0, discreteVar_eq_finVariance]; exact hvar.ne'
    have hcomp := (Real.hasDerivAt_sqrt hvar0).comp (T i) hv
    have hval : 1 / (2 * Real.sqrt (discreteVar p (Function.update T i (T i)))) *
        (2 * p i * (T i - discreteMean p T)) =
        p i * (T i - discreteMean p T) / discreteStd p T := by
      rw [h0, ← discreteStd_def]; field_simp [hstd.ne']
    rw [hval] at hcomp; simpa only [Function.comp_def, discreteStd_def] using hcomp
  have hcost := (hm.const_mul α).fun_add (hs.const_mul (1 - α))
  rw [show α * p i + (1 - α) * (p i * (T i - discreteMean p T) / discreteStd p T) =
      p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T) by ring] at hcost
  exact hcost

/-- Exact partial derivative of `discreteReliabilityLagrangian` in coordinate `i` when
`∑ k, p k = 1` and `0 < discreteStd p T`. -/
theorem hasDerivAt_discreteReliabilityLagrangian_update (α : ℝ) {p : Fin n → ℝ}
    (hp1 : ∑ k, p k = 1) (Tmin T lam : Fin n → ℝ)
    (hstd : 0 < discreteStd p T) (i : Fin n) :
    HasDerivAt (fun x ↦ discreteReliabilityLagrangian α p Tmin (Function.update T i x) lam)
      (p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T) - lam i) (T i) := by
  classical
  have h1 := hasDerivAt_discreteReliabilityCost_update α hp1 T hstd i
  have h2 : HasDerivAt (fun x ↦ ∑ k, lam k * (Tmin k - Function.update T i x k))
      (-lam i) (T i) := by
    have hterm : ∀ k : Fin n, HasDerivAt (fun x ↦ lam k * (Tmin k - Function.update T i x k))
        (if k = i then -lam i else 0) (T i) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hsub : HasDerivAt (fun x ↦ Tmin k - Function.update T k x k) (-1) (T k) := by
          simpa only [Function.update_self, zero_sub] using
            (hasDerivAt_const (T k) (Tmin k)).fun_sub (hasDerivAt_id' (T k))
        simpa only [↓reduceIte, mul_neg, mul_one] using hsub.const_mul (lam k)
      · have hconst : (fun x ↦ lam k * (Tmin k - Function.update T i x k)) =
            fun _ ↦ lam k * (Tmin k - T k) := by ext x; rw [Function.update_of_ne hki]
        rw [hconst, ite_eq_right_iff.mpr fun h ↦ absurd h hki]
        exact hasDerivAt_const (T i) _
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  exact h1.fun_add h2

/-- KKT necessity for a lower-bounded minimizer `T` with `0 < discreteStd p T`. -/
theorem discreteOptimal_kkt_conditions {α : ℝ} {p Tmin T : Fin n → ℝ}
    (hp1 : ∑ k, p k = 1) (hfeas : ∀ i, Tmin i ≤ T i)
    (hopt : ∀ T', (∀ i, Tmin i ≤ T' i) →
      discreteReliabilityCost α p T ≤ discreteReliabilityCost α p T')
    (hstd : 0 < discreteStd p T) :
    let lam : Fin n → ℝ :=
      fun i ↦ p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T)
    (∀ i, HasDerivAt
      (fun x ↦ discreteReliabilityLagrangian α p Tmin (Function.update T i x) lam) 0 (T i)) ∧
    (∀ i, lam i * (Tmin i - T i) = 0) ∧ (∀ i, Tmin i ≤ T i) ∧ (∀ i, 0 ≤ lam i) := by
  classical
  intro lam
  have hderiv_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    have hd := hasDerivAt_discreteReliabilityCost_update α hp1 T hstd i
    have hmin_right : ∀ x ≥ T i, discreteReliabilityCost α p T ≤
        discreteReliabilityCost α p (Function.update T i x) := fun x hx ↦ by
      apply hopt; intro k
      by_cases hki : k = i
      · subst hki; simpa only [Function.update_self] using (hfeas k).trans hx
      · rw [Function.update_of_ne hki]; exact hfeas k
    have htend : Tendsto (fun x ↦ (discreteReliabilityCost α p (Function.update T i x) -
          discreteReliabilityCost α p T) / (x - T i)) (𝓝[>] (T i)) (𝓝 (lam i)) := by
      have hs := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (T i))
      refine hs.congr fun x ↦ ?_; rw [slope_def_field, Function.update_eq_self]
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_nonneg (sub_nonneg.mpr (hmin_right x (hx : T i < x).le))
      (sub_nonneg.mpr (hx : T i < x).le)
  have hslack : ∀ i, lam i * (Tmin i - T i) = 0 := by
    intro i
    by_cases hlt : Tmin i < T i
    · have hloc :
          IsLocalMin (fun x ↦ discreteReliabilityCost α p (Function.update T i x)) (T i) := by
        refine Filter.eventually_iff.mpr ?_
        filter_upwards [Ioo_mem_nhds hlt (lt_add_one (T i))] with x hx
        change discreteReliabilityCost α p (Function.update T i (T i)) ≤
          discreteReliabilityCost α p (Function.update T i x)
        rw [Function.update_eq_self]
        apply hopt; intro k
        by_cases hki : k = i
        · subst hki; simpa only [Function.update_self] using hx.1.le
        · rw [Function.update_of_ne hki]; exact hfeas k
      have hd0 := hloc.hasDerivAt_eq_zero (hasDerivAt_discreteReliabilityCost_update α hp1 T hstd i)
      change lam i = 0 at hd0; rw [hd0, zero_mul]
    · simp [le_antisymm (not_lt.mp hlt) (hfeas i)]
  refine ⟨fun i ↦ ?_, hslack, hfeas, hderiv_nonneg⟩
  simpa only [lam, sub_self] using
    hasDerivAt_discreteReliabilityLagrangian_update α hp1 Tmin T lam hstd i

/-- KKT sufficiency for the convex discrete reliability program when `α ≤ 1` and `∀ i, 0 ≤ p i`. -/
theorem discreteOptimal_of_kkt {α : ℝ} (hα : α ≤ 1) {p Tmin T lam : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ k, p k = 1)
    (hstat : ∀ i, p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T) - lam i = 0)
    (hslack : ∀ i, lam i * (Tmin i - T i) = 0)
    (hdual : ∀ i, 0 ≤ lam i) (hstd : 0 < discreteStd p T) :
    ∀ T', (∀ i, Tmin i ≤ T' i) →
      discreteReliabilityCost α p T ≤ discreteReliabilityCost α p T' := by
  intro T' hT'
  have hlam : ∀ i, lam i = p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T) :=
    fun i ↦ (sub_eq_zero.mp (hstat i)).symm
  have hmean_diff : discreteMean p T' - discreteMean p T = ∑ i, p i * (T' i - T i) := by
    rw [discreteMean_def, discreteMean_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcov : ∑ i, p i * ((T i - discreteMean p T) * (T' i - T i)) =
      ∑ i, p i * ((T i - discreteMean p T) * (T' i - discreteMean p T')) - discreteVar p T := by
    have h0 : ∑ i, p i * (T i - discreteMean p T) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
        ← discreteMean_def, sub_self]
    have hzero : ∑ i, p i * ((T i - discreteMean p T) * (discreteMean p T' - discreteMean p T)) =
        0 := by
      have hpull : ∑ i, p i * ((T i - discreteMean p T) * (discreteMean p T' - discreteMean p T)) =
          (∑ i, p i * (T i - discreteMean p T)) * (discreteMean p T' - discreteMean p T) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, h0, zero_mul]
    have hsplit : ∑ i, p i * ((T i - discreteMean p T) * (T' i - T i)) =
        ∑ i, p i * ((T i - discreteMean p T) * (T' i - discreteMean p T')) -
        ∑ i, p i * ((T i - discreteMean p T) ^ 2) +
        ∑ i, p i * ((T i - discreteMean p T) * (discreteMean p T' - discreteMean p T)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hzero, add_zero, discreteVar_def]
  have hvar_pos : 0 < discreteVar p T := by
    rw [discreteVar_eq_finVariance]
    exact lt_of_not_ge fun hle ↦ (Real.sqrt_eq_zero_of_nonpos hle).not_gt
      (by simpa only [discreteStd_def, discreteVar_eq_finVariance] using hstd)
  have hcs : ∑ i, p i * ((T i - discreteMean p T) * (T' i - discreteMean p T')) ≤
      discreteStd p T * discreteStd p T' := by
    simpa only [discreteStd_def, discreteVar_def] using
      weighted_cauchy_schwarz hp (fun i ↦ T i - discreteMean p T) (fun i ↦ T' i - discreteMean p T')
  have hsubgrad_std : ∑ i, p i * ((T i - discreteMean p T) / discreteStd p T * (T' i - T i)) ≤
      discreteStd p T' - discreteStd p T := by
    have hpull : ∑ i, p i * ((T i - discreteMean p T) / discreteStd p T * (T' i - T i)) =
        (∑ i, p i * ((T i - discreteMean p T) * (T' i - T i))) / discreteStd p T := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, hcov]
    have hsub := div_le_div_of_nonneg_right (sub_le_sub_right hcs (discreteVar p T)) hstd.le
    have hvar_sq : discreteVar p T / discreteStd p T = discreteStd p T :=
      (div_eq_iff hstd.ne').mpr (Real.mul_self_sqrt hvar_pos.le).symm
    have hmul_div : discreteStd p T * discreteStd p T' / discreteStd p T = discreteStd p T' := by
      field_simp [hstd.ne']
    linarith [show (discreteStd p T * discreteStd p T' - discreteVar p T) / discreteStd p T =
      discreteStd p T' - discreteStd p T by rw [sub_div, hmul_div, hvar_sq]]
  have hsum_lam : 0 ≤ ∑ i, lam i * (T' i - T i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hge := mul_nonneg (hdual i) (sub_nonneg.mpr (hT' i))
    have heq : lam i * (T' i - T i) = lam i * (T' i - Tmin i) + lam i * (Tmin i - T i) := by ring
    rw [heq, hslack i, add_zero]; exact hge
  have hsum_expand : ∑ i, lam i * (T' i - T i) =
      α * (discreteMean p T' - discreteMean p T) +
        (1 - α) * ∑ i, p i * ((T i - discreteMean p T) / discreteStd p T * (T' i - T i)) := by
    have hterm : ∀ i, lam i * (T' i - T i) = α * (p i * (T' i - T i)) +
        (1 - α) * (p i * ((T i - discreteMean p T) / discreteStd p T * (T' i - T i))) := by
      intro i; rw [hlam i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hmean_diff]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hle : ∑ i, lam i * (T' i - T i) ≤
      discreteReliabilityCost α p T' - discreteReliabilityCost α p T := by
    rw [hsum_expand, discreteReliabilityCost_def, discreteReliabilityCost_def]
    nlinarith [hsubgrad_std]
  linarith

/-- Continuity of `discreteReliabilityCost α p` on `Fin n → ℝ`. -/
theorem continuous_discreteReliabilityCost (α : ℝ) (p : Fin n → ℝ) :
    Continuous (discreteReliabilityCost α p) := by
  have hmean : Continuous (discreteMean p) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hvar : Continuous (discreteVar p) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (((continuous_apply i).sub hmean).pow 2)
  exact (continuous_const.mul hmean).add (continuous_const.mul hvar.sqrt)

/-- Existence of a global minimizer for the lower-bounded discrete travel-time reliability problem
whenever `[NeZero n]`, `∀ i, 0 < p i`, and `0 < α ∧ α ≤ 1`. -/
theorem exists_discreteReliabilityCost_minimizer [NeZero n] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (Tmin : Fin n → ℝ) :
    ∃ T : Fin n → ℝ, (∀ i, Tmin i ≤ T i) ∧ ∀ T', (∀ i, Tmin i ≤ T' i) →
      discreteReliabilityCost α p T ≤ discreteReliabilityCost α p T' := by
  let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hpmin : 0 < pmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
    change 0 < Finset.univ.inf' Finset.univ_nonempty p; rw [hi₀]; exact hp i₀
  have hpmin_le : ∀ i, pmin ≤ p i := fun i ↦ Finset.inf'_le p (Finset.mem_univ i)
  let M₀ : ℝ := discreteReliabilityCost α p Tmin
  let C : ℝ := (M₀ - α * discreteMean p Tmin + 1) / (α * pmin)
  have hC_pos : 0 < C := by
    have hM : M₀ = α * discreteMean p Tmin + (1 - α) * discreteStd p Tmin := rfl
    have hnn : 0 ≤ (1 - α) * discreteStd p Tmin :=
      mul_nonneg (sub_nonneg.mpr hα1) (Real.sqrt_nonneg _)
    exact div_pos (by linarith) (mul_pos hα0 hpmin)
  let U : Fin n → ℝ := fun i ↦ Tmin i + C
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (Tmin i) (U i)
  obtain ⟨T, hTK, hTmin_on⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨Tmin, fun i _ ↦ ⟨le_rfl, le_add_of_nonneg_right hC_pos.le⟩⟩
    (continuous_discreteReliabilityCost α p).continuousOn
  refine ⟨T, fun i ↦ (hTK i (Set.mem_univ i)).1, fun T' hT' ↦ ?_⟩
  by_cases hT'K : T' ∈ K
  · exact hTmin_on hT'K
  · have hex_gt : ∃ j : Fin n, U j < T' j := by
      by_contra hno; push Not at hno; exact hT'K fun i _ ↦ ⟨hT' i, hno i⟩
    obtain ⟨j, hj⟩ := hex_gt
    have hmean_lb : discreteMean p Tmin + pmin * C < discreteMean p T' := by
      have hdiff : discreteMean p T' - discreteMean p Tmin = ∑ i, p i * (T' i - Tmin i) := by
        rw [discreteMean_def, discreteMean_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm_nn : ∀ i, 0 ≤ p i * (T' i - Tmin i) :=
        fun i ↦ mul_nonneg (hp i).le (sub_nonneg.mpr (hT' i))
      have hj_lt : pmin * C < p j * (T' j - Tmin j) := by
        have hjC : C < T' j - Tmin j := by
          have hj' : Tmin j + C < T' j := hj
          linarith
        calc pmin * C ≤ p j * C := mul_le_mul_of_nonneg_right (hpmin_le j) hC_pos.le
          _ < p j * (T' j - Tmin j) := mul_lt_mul_of_pos_left hjC (hp j)
      linarith [hj_lt.trans_le (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ j))]
    have hcost_gt : M₀ < discreteReliabilityCost α p T' := by
      rw [discreteReliabilityCost_def]
      have hstd_nn : 0 ≤ (1 - α) * discreteStd p T' :=
        mul_nonneg (sub_nonneg.mpr hα1) (Real.sqrt_nonneg _)
      have hmul_C : α * (pmin * C) = M₀ - α * discreteMean p Tmin + 1 := by
        simp only [C]; rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hα0 hpmin).ne']
      have hα_lt := mul_lt_mul_of_pos_left hmean_lb hα0; linarith
    exact (hTmin_on fun i _ ↦ ⟨le_rfl, le_add_of_nonneg_right hC_pos.le⟩).trans hcost_gt.le

/-- **Proposition 3.1**:
every global minimizer `T` of `discreteReliabilityCost α p` over `{T' | ∀ i, Tmin i ≤ T' i}`
for `0 < α < 1`, `[NeZero n]`, `∀ i, 0 < p i`, `∑ k, p k = 1`, and `Monotone Tmin` satisfies the
threshold characterization with `tStar = discreteMean p T - (α / (1 - α)) * discreteStd p T`. -/
theorem discreteOptimal_threshold_structure [NeZero n] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ k, p k = 1)
    {Tmin : Fin n → ℝ} (hmono : Monotone Tmin) {T : Fin n → ℝ} (hfeas : ∀ i, Tmin i ≤ T i)
    (hopt : ∀ T', (∀ i, Tmin i ≤ T' i) →
      discreteReliabilityCost α p T ≤ discreteReliabilityCost α p T') :
    ∃ (jStar : Fin (n + 1)) (tStar : ℝ),
      (∀ i : Fin n, i.val < jStar.val → T i = tStar ∧ Tmin i < tStar) ∧
      (∀ i : Fin n, jStar.val ≤ i.val → T i = Tmin i) ∧
      (∀ i : Fin n, T i = max tStar (Tmin i)) ∧
      tStar = discreteMean p T - (α / (1 - α)) * discreteStd p T := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let tStar : ℝ := discreteMean p T - (α / (1 - α)) * discreteStd p T
  have hT_eq_max : ∀ i : Fin n, T i = max tStar (Tmin i) := by
    by_cases hstd0 : discreteStd p T = 0
    · have hvar0 : discreteVar p T = 0 := by
        have hnn : 0 ≤ discreteVar p T := finVariance_nonneg (fun k ↦ (hp k).le) T
        by_contra hne
        exact (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hne))).ne'
          (by simpa only [discreteStd_def] using hstd0)
      have hall_eq : ∀ i : Fin n, T i = discreteMean p T := by
        intro i
        have hge : p i * (T i - discreteMean p T) ^ 2 ≤ discreteVar p T :=
          Finset.single_le_sum (f := fun k ↦ p k * (T k - discreteMean p T) ^ 2)
            (fun k _ ↦ mul_nonneg (hp k).le (sq_nonneg _)) (Finset.mem_univ i)
        have hnn : 0 ≤ p i * (T i - discreteMean p T) ^ 2 := mul_nonneg (hp i).le (sq_nonneg _)
        have hterm0 : p i * (T i - discreteMean p T) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (hp i).ne'))
      have htStar_eq : tStar = discreteMean p T := by simp only [tStar, hstd0, mul_zero, sub_zero]
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hTmin_le_last : ∀ i : Fin n, Tmin i ≤ Tmin last :=
        fun i ↦ hmono (Nat.le_pred_of_lt i.isLt)
      have hmean_eq_last : discreteMean p T = Tmin last := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          let T' : Fin n → ℝ := fun _ ↦ Tmin last
          have hmean' : discreteMean p T' = Tmin last := by
            rw [discreteMean_def, ← Finset.sum_mul, hp1, one_mul]
          have hvar' : discreteVar p T' = 0 := by
            rw [discreteVar_def, hmean']
            simp only [T', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, Finset.sum_const_zero]
          have hstd' : discreteStd p T' = 0 := by rw [discreteStd_def, hvar', Real.sqrt_zero]
          have hcost_lt : discreteReliabilityCost α p T' < discreteReliabilityCost α p T := by
            rw [discreteReliabilityCost_def, discreteReliabilityCost_def, hstd0, hstd', hmean']
            nlinarith
          exact (hopt T' hTmin_le_last).not_gt hcost_lt
        · rw [← hall_eq last]; exact hfeas last
      intro i; rw [hall_eq i, htStar_eq, hmean_eq_last]; exact (max_eq_left (hTmin_le_last i)).symm
    · have hstd_pos : 0 < discreteStd p T := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hstd0)
      obtain ⟨_, hslack, _, hdual⟩ := discreteOptimal_kkt_conditions hp1 hfeas hopt hstd_pos
      intro i
      have hle_tStar : tStar ≤ T i := by
        have hbrack : 0 ≤ α + (1 - α) * (T i - discreteMean p T) / discreteStd p T := by
          by_contra hlt; push Not at hlt
          exact (mul_neg_of_pos_of_neg (hp i) hlt).not_ge (hdual i)
        have hmul : 0 ≤ α * discreteStd p T + (1 - α) * (T i - discreteMean p T) := by
          have h1 : α + (1 - α) * (T i - discreteMean p T) / discreteStd p T =
              (α * discreteStd p T + (1 - α) * (T i - discreteMean p T)) / discreteStd p T := by
            field_simp [hstd_pos.ne']
          rw [h1] at hbrack
          exact (div_nonneg_iff.mp hbrack).elim (fun h ↦ h.1)
            (fun h ↦ absurd h.2 (not_le_of_gt hstd_pos))
        have hstep : (1 - α) * tStar ≤ (1 - α) * T i := by
          have ht : (1 - α) * tStar = (1 - α) * discreteMean p T - α * discreteStd p T := by
            simp only [tStar]; field_simp [h1α.ne']
          linarith
        exact le_of_mul_le_mul_left hstep h1α
      by_cases hlt : Tmin i < T i
      · have hlam0 : p i * (α + (1 - α) * (T i - discreteMean p T) / discreteStd p T) = 0 :=
          (mul_eq_zero.mp (hslack i)).resolve_right (sub_ne_zero.mpr hlt.ne)
        have hbrack0 := (mul_eq_zero.mp hlam0).resolve_left (hp i).ne'
        have hTi_eq : T i = tStar := by
          have hdiv : (α * discreteStd p T + (1 - α) * (T i - discreteMean p T)) /
              discreteStd p T = 0 := by rw [← hbrack0]; field_simp [hstd_pos.ne']
          have h1 := (div_eq_zero_iff.mp hdiv).resolve_right hstd_pos.ne'
          have hstep : (1 - α) * T i = (1 - α) * tStar := by
            simp only [tStar]; field_simp [h1α.ne']; linarith
          exact mul_left_cancel₀ h1α.ne' hstep
        rw [hTi_eq]; exact (max_eq_left (hTi_eq ▸ hlt.le)).symm
      · have hTi_eq : T i = Tmin i := le_antisymm (not_lt.mp hlt) (hfeas i)
        rw [hTi_eq]; exact (max_eq_right (hTi_eq ▸ hle_tStar)).symm
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ Tmin i < tStar
  let jStar : Fin (n + 1) :=
    ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))⟩
  have hS_prefix : ∀ i : Fin n, i ∈ S ↔ i.val < jStar.val := by
    intro i
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hmono hab).trans_lt hb
    constructor
    · intro hi
      have hcard_le := Finset.card_le_card
        (show Finset.Iic i ⊆ S from fun k hk ↦ hdown k i (Finset.mem_Iic.mp hk) hi)
      rw [Fin.card_Iic] at hcard_le; change i.val < S.card; omega
    · intro hi
      by_contra hni
      have hcard_le := Finset.card_le_card (show S ⊆ Finset.Iio i from fun k hk ↦ by
        rw [Finset.mem_Iio]; by_contra hge; exact hni (hdown i k (not_lt.mp hge) hk))
      rw [Fin.card_Iio] at hcard_le; change i.val < S.card at hi; omega
  refine ⟨jStar, tStar, ?_, ?_, hT_eq_max, rfl⟩
  · intro i hi
    have hiS : i ∈ S := (hS_prefix i).mpr hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    exact ⟨by rw [hT_eq_max i, max_eq_left hiS.le], hiS⟩
  · intro i hi
    have hniS : i ∉ S := fun h ↦ absurd ((hS_prefix i).mp h) (not_lt_of_ge hi)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hniS
    rw [hT_eq_max i, max_eq_right hniS]

/-- Piecewise convexity of the scalar threshold reliability objective
$r \mapsto J(\max(r, T_{\min}))$ on any closed interval $[a, b]$ containing no breakpoint
$T_{\min}(i)$ in its interior $(a, b)$, whenever $\alpha \le 1$ and $p \ge 0$. -/
theorem convexOn_discreteThreshold_Icc {α : ℝ} (hα : α ≤ 1) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (Tmin : Fin n → ℝ) {a b : ℝ}
    (hno : ∀ i : Fin n, Tmin i ∉ Set.Ioo a b) :
    ConvexOn ℝ (Set.Icc a b)
      (fun r ↦ discreteReliabilityCost α p (fun i ↦ max r (Tmin i))) := by
  refine ⟨convex_Icc a b, fun r₁ hr₁ r₂ hr₂ u v hu hv huv ↦ ?_⟩
  have hlin : (fun i : Fin n ↦ max (u • r₁ + v • r₂) (Tmin i)) =
      u • (fun i ↦ max r₁ (Tmin i)) + v • (fun i ↦ max r₂ (Tmin i)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcases : Tmin i ≤ a ∨ b ≤ Tmin i := by
      by_contra hnot
      push Not at hnot
      exact hno i ⟨hnot.1, hnot.2⟩
    have haff : u * Tmin i + v * Tmin i = Tmin i := by linear_combination huv * Tmin i
    rcases hcases with hle | hge
    · have hr₁_ge : Tmin i ≤ r₁ := hle.trans hr₁.1
      have hr₂_ge : Tmin i ≤ r₂ := hle.trans hr₂.1
      have hconv_ge : Tmin i ≤ u * r₁ + v * r₂ := by
        have h1 := mul_le_mul_of_nonneg_left hr₁_ge hu
        have h2 := mul_le_mul_of_nonneg_left hr₂_ge hv
        linarith
      rw [max_eq_left hconv_ge, max_eq_left hr₁_ge, max_eq_left hr₂_ge]
    · have hr₁_le : r₁ ≤ Tmin i := hr₁.2.trans hge
      have hr₂_le : r₂ ≤ Tmin i := hr₂.2.trans hge
      have hconv_le : u * r₁ + v * r₂ ≤ Tmin i := by
        have h1 := mul_le_mul_of_nonneg_left hr₁_le hu
        have h2 := mul_le_mul_of_nonneg_left hr₂_le hv
        linarith
      rw [max_eq_right hconv_le, max_eq_right hr₁_le, max_eq_right hr₂_le, haff]
  dsimp only
  rw [hlin]
  exact (convexOn_discreteReliabilityCost hα hp).2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv

/-- Uniform 3-scenario counterexample over $T_{\min} = (0, 1, 2)$ with $\alpha = 1/2$:
the interior threshold $r = 1/2$ achieves strictly lower reliability cost than evaluating
$r \mapsto J(\max(r, T_{\min}))$ at any breakpoint $T_{\min}(i)$. -/
theorem not_discreteBreakpointMin_eq_globalMin :
    let p : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let Tmin : Fin 3 → ℝ := ![0, 1, 2]
    (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ Monotone Tmin ∧
    ∀ i : Fin 3,
      discreteReliabilityCost (1 / 2) p (fun k ↦ max (1 / 2) (Tmin k)) <
        discreteReliabilityCost (1 / 2) p (fun k ↦ max (Tmin i) (Tmin k)) := by
  intro p Tmin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [p]
  · rw [Fin.sum_univ_three]; norm_num [p]
  · intro i j hij
    have hv : i.val ≤ j.val := hij
    fin_cases i <;> fin_cases j <;> (dsimp only at hv ⊢; first | omega | norm_num [Tmin])
  · have hm_half : discreteMean p (fun k ↦ max (1 / 2) (Tmin k)) = 7 / 6 := by
      simp only [discreteMean_apply, Fin.sum_univ_three]
      norm_num [p, Tmin]
    have hv_half : discreteVar p (fun k ↦ max (1 / 2) (Tmin k)) = 7 / 18 := by
      simp only [discreteVar_apply, hm_half, Fin.sum_univ_three]
      norm_num [p, Tmin]
    have hc_half : discreteReliabilityCost (1 / 2) p (fun k ↦ max (1 / 2) (Tmin k)) =
        7 / 12 + Real.sqrt (7 / 18) / 2 := by
      rw [discreteReliabilityCost_apply, discreteStd_apply, hm_half, hv_half]
      ring
    intro i
    fin_cases i
    · have hTi : Tmin ⟨0, by decide⟩ = 0 := by norm_num [Tmin]
      have hm0 : discreteMean p (fun k ↦ max 0 (Tmin k)) = 1 := by
        simp only [discreteMean_apply, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hv0 : discreteVar p (fun k ↦ max 0 (Tmin k)) = 2 / 3 := by
        simp only [discreteVar_apply, hm0, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hc0 : discreteReliabilityCost (1 / 2) p (fun k ↦ max 0 (Tmin k)) =
          1 / 2 + Real.sqrt (2 / 3) / 2 := by
        rw [discreteReliabilityCost_apply, discreteStd_apply, hm0, hv0]
        ring
      have hsq7 : Real.sqrt (7 / 18) < 3 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h7 : Real.sqrt (7 / 18) ^ 2 = 7 / 18 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hsq_cmp : (Real.sqrt (7 / 18) + 1 / 6) ^ 2 < Real.sqrt (2 / 3) ^ 2 := by
        nlinarith
      have hadd : Real.sqrt (7 / 18) + 1 / 6 < Real.sqrt (2 / 3) := by
        nlinarith [Real.sqrt_nonneg (7 / 18), Real.sqrt_nonneg (2 / 3)]
      dsimp only
      rw [hTi, hc_half, hc0]
      linarith
    · have hTi : Tmin ⟨1, by decide⟩ = 1 := by norm_num [Tmin]
      have hm1 : discreteMean p (fun k ↦ max 1 (Tmin k)) = 4 / 3 := by
        simp only [discreteMean_apply, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hv1 : discreteVar p (fun k ↦ max 1 (Tmin k)) = 2 / 9 := by
        simp only [discreteVar_apply, hm1, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hc1 : discreteReliabilityCost (1 / 2) p (fun k ↦ max 1 (Tmin k)) =
          2 / 3 + Real.sqrt (2 / 9) / 2 := by
        rw [discreteReliabilityCost_apply, discreteStd_apply, hm1, hv1]
        ring
      have hsq2 : (5 / 12 : ℝ) < Real.sqrt (2 / 9) := Real.lt_sqrt_of_sq_lt (by norm_num)
      have h7 : Real.sqrt (7 / 18) ^ 2 = 7 / 18 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt (2 / 9) ^ 2 = 2 / 9 := Real.sq_sqrt (by norm_num)
      have hsq_cmp : Real.sqrt (7 / 18) ^ 2 < (Real.sqrt (2 / 9) + 1 / 6) ^ 2 := by
        nlinarith
      have hlt : Real.sqrt (7 / 18) < Real.sqrt (2 / 9) + 1 / 6 := by
        nlinarith [Real.sqrt_nonneg (7 / 18), Real.sqrt_nonneg (2 / 9)]
      dsimp only
      rw [hTi, hc_half, hc1]
      linarith
    · have hTi : Tmin ⟨2, by decide⟩ = 2 := by norm_num [Tmin]
      have hm2 : discreteMean p (fun k ↦ max 2 (Tmin k)) = 2 := by
        simp only [discreteMean_apply, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hv2 : discreteVar p (fun k ↦ max 2 (Tmin k)) = 0 := by
        simp only [discreteVar_apply, hm2, Fin.sum_univ_three]
        norm_num [p, Tmin]
      have hc2 : discreteReliabilityCost (1 / 2) p (fun k ↦ max 2 (Tmin k)) = 1 := by
        rw [discreteReliabilityCost_apply, discreteStd_apply, hm2, hv2, Real.sqrt_zero]
        norm_num
      have hsq7 : Real.sqrt (7 / 18) < 5 / 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp only
      rw [hTi, hc_half, hc2]
      linarith

end DiscreteReliability

end Papers.arxiv_2505_08059

end
