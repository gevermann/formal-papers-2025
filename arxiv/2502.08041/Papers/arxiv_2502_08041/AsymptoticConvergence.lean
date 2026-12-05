module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Franco, Gerardo Febres, Nelson
   Fernández, Carlos Gershenson, "The Art of Misclassification: Too Many Classes, Not Enough
   Points", arXiv:2502.08041 (v1), https://arxiv.org/abs/2502.08041v1, DOI:
   https://doi.org/10.1140/epjds/s13688-025-00565-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_08041.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.StrongLaw

/-!
# Asymptotic Convergence of Threshold-Ball Empirical Estimators

Consistency theorems for threshold-ball empirical local class probabilities $\hat{p}$, empirical
invariant reference densities $\hat{\rho}$, and expected empirical classificability
$\mathbb{E}[\widehat{\mathscr{C}_D}(\theta)]$ as the sample size $n \to \infty$ and threshold
radius $\theta \to 0^+$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_08041.prefixDataset`, `Papers.arxiv_2502_08041.ballClassProb`: finite
  $n$-sample prefix dataset and population $\theta$-ball conditional class probability.
- `Papers.arxiv_2502_08041.empRelProb_tendsto_ball_ae`,
  `Papers.arxiv_2502_08041.ballClassProb_tendsto_weightedRelClassProb`,
  `Papers.arxiv_2502_08041.ballClassProb_tendsto_relClassProb`,
  `Papers.arxiv_2502_08041.lemma_p_converges`: Lemma 1 (`lemma:p_converges`).
- `Papers.arxiv_2502_08041.empInvariantDensity_tendsto_ball_ae`,
  `Papers.arxiv_2502_08041.ballInvariantDensity_tendsto_constInvariantDensity`,
  `Papers.arxiv_2502_08041.lemma_rho_converges`: Lemma 2 (`lemma:rho_converges`).
- `Papers.arxiv_2502_08041.abs_empLocalEntropy_le_one`,
  `Papers.arxiv_2502_08041.integral_empClassificability_eq`,
  `Papers.arxiv_2502_08041.tendsto_expected_empClassificability_atTop`,
  `Papers.arxiv_2502_08041.tendsto_expected_empClassificability_limit_nhdsWithin`,
  `Papers.arxiv_2502_08041.theorem_c_converges`: Theorem 1 (`theorem:c_converges`).

## Source correspondence

- Section 4 (`sec4`): `lemma:p_converges` (`Classificability.tex:404–416`),
  `lemma:rho_converges` (`Classificability.tex:418–445`), `theorem:c_converges` (`:448–457`).
-/

namespace Papers.arxiv_2502_08041

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

public section

/-! ### Ball Conditional Probabilities -/

/-- Population $\theta$-ball conditional class probability
$p_\theta(x, \alpha) = \mathbb{P}(\mathrm{dist}(X, x) < \theta, Y = \alpha) /
\mathbb{P}(\mathrm{dist}(X, x) < \theta)$. -/
noncomputable def ballClassProb {E Ω Γ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace E]
    (X : E → Ω) (Y : E → Γ) (P : Measure E) (x : Ω) (θ : ℝ) (α : Γ) : ℝ :=
  P.real {ω | dist (X ω) x < θ ∧ Y ω = α} / P.real {ω | dist (X ω) x < θ}

lemma ballClassProb_def {E Ω Γ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace E]
    (X : E → Ω) (Y : E → Γ) (P : Measure E) (x : Ω) (θ : ℝ) (α : Γ) :
    ballClassProb X Y P x θ α =
      P.real {ω | dist (X ω) x < θ ∧ Y ω = α} / P.real {ω | dist (X ω) x < θ} := by
  simp only [ballClassProb]

/-! ### Private Algebraic, Continuity, and Measure-Theoretic Helpers -/

private lemma empRelProb_eq_fin_sum {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) :
    empRelProb D x θ α =
      (∑ j : Fin n, ({j' | dist (D.point j') x < θ ∧ D.label j' = α} : Set (Fin n)).indicator
          (1 : Fin n → ℝ) j) /
        (∑ j : Fin n,
          ({j' | dist (D.point j') x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j) := by
  classical
  have hball : thresholdBall D x θ = Finset.univ.filter fun j : Fin n ↦ dist (D.point j) x < θ := by
    ext j; simp [mem_thresholdBall_iff]
  rw [empRelProb_eq_sum]
  have hnum : ((∑ j ∈ thresholdBall D x θ, if D.label j = α then (1 : ℕ) else 0 : ℕ) : ℝ) =
      ∑ j : Fin n, ({j' | dist (D.point j') x < θ ∧ D.label j' = α} : Set (Fin n)).indicator
        (1 : Fin n → ℝ) j := by
    rw [hball, Finset.sum_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : dist (D.point j) x < θ <;> by_cases h2 : D.label j = α <;>
      simp [Set.indicator, h1, h2]
  have hden : ((thresholdBall D x θ).card : ℝ) =
      ∑ j : Fin n,
        ({j' | dist (D.point j') x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j := by
    rw [hball, Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : dist (D.point j) x < θ <;> simp [Set.indicator, h1]
  rw [hnum, hden]

private lemma empRelProb_eq_indicator_ratio {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    (X : ℕ → E → Ω) (Y : ℕ → E → Γ) (x : Ω) (θ : ℝ) (α : Γ) {n : ℕ} (hn : 1 ≤ n) (ω : E) :
    empRelProb (prefixDataset X Y n ω) x θ α =
      ((∑ m ∈ Finset.range n,
          {ω' | dist (X m ω') x < θ ∧ Y m ω' = α}.indicator (1 : E → ℝ) ω) / (n : ℝ)) /
        ((∑ m ∈ Finset.range n,
          {ω' | dist (X m ω') x < θ}.indicator (1 : E → ℝ) ω) / (n : ℝ)) := by
  rw [empRelProb_eq_fin_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [prefixDataset_point, prefixDataset_label]
  have h1 : (∑ j : Fin n, ({j' | dist (X j'.1 ω) x < θ ∧ Y j'.1 ω = α} : Set (Fin n)).indicator
        (1 : Fin n → ℝ) j) =
      ∑ j : Fin n, {ω' | dist (X j.1 ω') x < θ ∧ Y j.1 ω' = α}.indicator (1 : E → ℝ) ω :=
    Finset.sum_congr rfl fun j _ ↦ rfl
  have h2 : (∑ j : Fin n,
        ({j' | dist (X j'.1 ω) x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j) =
      ∑ j : Fin n, {ω' | dist (X j.1 ω') x < θ}.indicator (1 : E → ℝ) ω :=
    Finset.sum_congr rfl fun j _ ↦ rfl
  rw [h1, h2, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma slln_ball_indicator_ratios {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X m ω, Y m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (x : Ω) (θ : ℝ) (α : Γ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n,
          {ω' | dist (X m ω') x < θ ∧ Y m ω' = α}.indicator (1 : E → ℝ) ω) / (n : ℝ))
        atTop (nhds (P.real {ω' | dist (X 0 ω') x < θ ∧ Y 0 ω' = α})) ∧
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n,
          {ω' | dist (X m ω') x < θ}.indicator (1 : E → ℝ) ω) / (n : ℝ))
        atTop (nhds (P.real {ω' | dist (X 0 ω') x < θ})) := by
  let S₂ : Set (Ω × Γ) := {z | dist z.1 x < θ}
  let S₁ : Set (Ω × Γ) := {z | dist z.1 x < θ ∧ z.2 = α}
  have hS₂ : MeasurableSet S₂ := Metric.isOpen_ball.measurableSet.preimage measurable_fst
  have hS₁ : MeasurableSet S₁ := hS₂.inter ((measurableSet_singleton α).preimage measurable_snd)
  let Z₁ : ℕ → E → ℝ := fun m ↦ S₁.indicator 1 ∘ fun ω ↦ (X m ω, Y m ω)
  let Z₂ : ℕ → E → ℝ := fun m ↦ S₂.indicator 1 ∘ fun ω ↦ (X m ω, Y m ω)
  have hZ0 : Measurable (fun ω ↦ (X 0 ω, Y 0 ω)) := hX0.prodMk hY0
  have hE₁ : ∫ ω, Z₁ 0 ω ∂P = P.real {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = α} := by
    have hm₁ : MeasurableSet {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = α} := hZ0 hS₁
    rw [show Z₁ 0 = {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = α}.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun ω ↦ by simp [Z₁, S₁, Set.indicator],
      integral_indicator_const (1 : ℝ) hm₁, smul_eq_mul, mul_one]
  have hE₂ : ∫ ω, Z₂ 0 ω ∂P = P.real {ω | dist (X 0 ω) x < θ} := by
    have hm₂ : MeasurableSet {ω | dist (X 0 ω) x < θ} := hX0 Metric.isOpen_ball.measurableSet
    rw [show Z₂ 0 = {ω | dist (X 0 ω) x < θ}.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun ω ↦ by simp [Z₂, S₂, Set.indicator],
      integral_indicator_const (1 : ℝ) hm₂, smul_eq_mul, mul_one]
  have hslln₁ := strong_law_ae_real Z₁ ((integrable_const (1 : ℝ)).indicator (hZ0 hS₁))
    (fun _ _ hij ↦ (hindep hij).comp (measurable_const.indicator hS₁)
      (measurable_const.indicator hS₁)) (fun m ↦ (hident m).comp (measurable_const.indicator hS₁))
  have hslln₂ := strong_law_ae_real Z₂ ((integrable_const (1 : ℝ)).indicator (hZ0 hS₂))
    (fun _ _ hij ↦ (hindep hij).comp (measurable_const.indicator hS₂)
      (measurable_const.indicator hS₂)) (fun m ↦ (hident m).comp (measurable_const.indicator hS₂))
  rw [hE₁] at hslln₁; rw [hE₂] at hslln₂
  filter_upwards [hslln₁, hslln₂] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩

private lemma tendsto_ball_setIntegral_div {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) (x : Ω)
    (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤) {g : Ω → ℝ} (hg : Continuous g) :
    Tendsto (fun θ ↦ (∫ y in Metric.ball x θ, g y ∂μ) / μ.real (Metric.ball x θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun {θ} hθ_mem hθ_dist ↦ ?_⟩
  have hθ : 0 < θ := hθ_mem
  have hθ_lt : θ < δ := by simpa [Real.dist_eq, abs_of_pos hθ] using hθ_dist
  set s : Set Ω := Metric.ball x θ
  have hs_lt_top : μ s < ⊤ := lt_top_iff_ne_top.mpr (hball_ne_top θ hθ)
  have hμs_pos : 0 < μ.real s := hball_pos θ hθ
  have hbound : ∀ y ∈ s, ‖g y - g x‖ ≤ ε / 2 :=
    fun y hy ↦ (hδ (lt_trans (Metric.mem_ball.mp hy) hθ_lt)).le
  have hg_int : IntegrableOn g s μ :=
    IntegrableOn.of_bound hs_lt_top hg.aestronglyMeasurable (‖g x‖ + ε / 2)
      (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
          linarith [norm_sub_norm_le (g y) (g x), hbound y hy])
  have hdiff : (∫ y in s, g y ∂μ) - μ.real s * g x = ∫ y in s, (g y - g x) ∂μ := by
    rw [integral_sub hg_int (integrableOn_const (hball_ne_top θ hθ)),
      setIntegral_const, smul_eq_mul]
  rw [Real.dist_eq, show (∫ y in s, g y ∂μ) / μ.real s - g x =
      ((∫ y in s, g y ∂μ) - μ.real s * g x) / μ.real s by field_simp [hμs_pos.ne'],
    abs_div, abs_of_pos hμs_pos, hdiff]
  calc |∫ y in s, (g y - g x) ∂μ| / μ.real s
      ≤ ((ε / 2) * μ.real s) / μ.real s := div_le_div_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const hs_lt_top hbound)
        hμs_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hμs_pos.ne'
    _ < ε := half_lt_self hε

private lemma ball_prob_pos_of_mix_pos {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ]
    (X : E → Ω) (P : Measure E) (μ : Measure Ω) (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y) (x : Ω)
    (hf_int : ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hmix_pos : 0 < ∑ β, prior β * f β x) (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    {θ : ℝ} (hθ : 0 < θ) : 0 < P.real {ω | dist (X ω) x < θ} := by
  rw [hball_total θ hθ]
  have hnn : ∀ β ∈ (Finset.univ : Finset Γ), 0 ≤ prior β * ∫ y in Metric.ball x θ, f β y ∂μ :=
    fun β _ ↦ mul_nonneg (hprior_nonneg β)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hf_nonneg β y)
  by_contra hnot; push Not at hnot
  have hterms :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hnot (Finset.sum_nonneg hnn))
  have hmix_zero : ∑ β, prior β * f β x = 0 := Finset.sum_eq_zero fun β _ ↦ by
    rcases mul_eq_zero.mp (hterms β (Finset.mem_univ β)) with hp0 | hint0
    · simp [hp0]
    · have hfx0 : f β x = 0 := by
        by_contra hne
        have hfx_pos : 0 < f β x := lt_of_le_of_ne (hf_nonneg β x) (Ne.symm hne)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
          ((hf_cont β).continuousAt (x := x)) (f β x / 2) (half_pos hfx_pos)
        set r : ℝ := min θ δ
        have hr_pos : 0 < r := lt_min hθ hδ_pos
        have hmono_set := setIntegral_mono_set (hf_int β θ hθ) (ae_of_all _ (hf_nonneg β))
          (ae_of_all _ fun _ hy ↦ Metric.ball_subset_ball (min_le_left θ δ) hy)
        have hmono_on : ∫ y in Metric.ball x r, (f β x / 2) ∂μ ≤
            ∫ y in Metric.ball x r, f β y ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (hball_ne_top r hr_pos))
            (hf_int β r hr_pos) Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
          have hsub : |f β y - f β x| < f β x / 2 := by
            simpa [Real.dist_eq] using
              hδ (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right θ δ))
          linarith [(abs_lt.mp hsub).1]
        rw [setIntegral_const, smul_eq_mul] at hmono_on
        linarith [mul_pos (hball_pos r hr_pos) (half_pos hfx_pos)]
      simp [hfx0]
  linarith

private lemma tendsto_finset_inf' {ι Γ : Type*} {l : Filter ι}
    (s : Finset Γ) (hs : s.Nonempty) (g : Γ → ι → ℝ) (g₀ : Γ → ℝ)
    (hg : ∀ β ∈ s, Tendsto (g β) l (nhds (g₀ β))) :
    Tendsto (fun t ↦ s.inf' hs fun β ↦ g β t) l (nhds (s.inf' hs g₀)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s' ha hs' ih =>
    have h1 : (fun t ↦ (Finset.cons a s' ha).inf' (Finset.cons_nonempty ha) fun β ↦ g β t) =
        fun t ↦ min (g a t) (s'.inf' hs' fun β ↦ g β t) :=
      funext fun t ↦ Finset.inf'_cons hs' (fun β ↦ g β t)
    rw [h1, Finset.inf'_cons hs' g₀]
    exact (hg a (Finset.mem_cons_self a s')).min (ih fun β hβ ↦ hg β (Finset.mem_cons_of_mem hβ))

private lemma tendsto_constInvariantDensity_of_tendsto {ι Γ : Type*} [Fintype Γ] [Nonempty Γ]
    {l : Filter ι} (P : ι → Γ → ℝ) (p₀ : Γ → ℝ)
    (hp : ∀ β : Γ, Tendsto (fun t ↦ P t β) l (nhds (p₀ β))) (α : Γ) :
    Tendsto (fun t ↦ constInvariantDensity (P t) α) l (nhds (constInvariantDensity p₀ α)) := by
  simp_rw [constInvariantDensity_apply]
  exact (hp α).mul (tendsto_finset_inf' Finset.univ Finset.univ_nonempty
    (fun β t ↦ Real.exp (1 - P t β)) (fun β ↦ Real.exp (1 - p₀ β)) fun β _ ↦
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hp β)))

private lemma pointwiseLocalEntropy_constInvariantDensity_eq {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Γ → ℝ) :
    pointwiseLocalEntropy p (constInvariantDensity p) = (∑ α : Γ, p α) *
      Real.log (Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)) := by
  set m : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun β _ ↦ Real.exp_pos (1 - p β)
  rw [pointwiseLocalEntropy_def, InformationTheory.discreteKLDiv_def, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : p α = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte, constInvariantDensity_apply]
    have hdiv : p α / (p α * m) = m⁻¹ := by field_simp [hα, hm_pos.ne']
    rw [hdiv, Real.log_inv]; ring

private lemma abs_pointwiseLocalEntropy_constInvariantDensity_le_one {Γ : Type*}
    [Fintype Γ] [Nonempty Γ] {p : Γ → ℝ} (hp₀ : ∀ α, 0 ≤ p α) (hp_sum : ∑ α, p α ≤ 1) :
    |pointwiseLocalEntropy p (constInvariantDensity p)| ≤ 1 := by
  rw [pointwiseLocalEntropy_constInvariantDensity_eq]
  set m : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)
  have hm_ge_one : 1 ≤ m := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun β _ ↦
    Real.one_le_exp (by linarith [(le_trans
      (Finset.single_le_sum (fun γ _ ↦ hp₀ γ) (Finset.mem_univ β)) hp_sum)])
  have hm_le_exp : m ≤ Real.exp 1 := by
    obtain ⟨β₀⟩ := ‹Nonempty Γ›
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ β₀))
      (Real.exp_le_exp.mpr (by linarith [hp₀ β₀]))
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm_ge_one
  have hlog_le : Real.log m ≤ 1 := le_trans (Real.log_le_log (by linarith) hm_le_exp) (by simp)
  have hsum_nn : 0 ≤ ∑ α : Γ, p α := Finset.sum_nonneg fun α _ ↦ hp₀ α
  rw [abs_of_nonneg (mul_nonneg hsum_nn hlog_nn)]; nlinarith

private lemma empRelProb_nonneg {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) : 0 ≤ empRelProb D x θ α := by
  classical
  rw [empRelProb_eq_sum]; positivity

private lemma sum_empRelProb_le_one {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) : ∑ α : Γ, empRelProb D x θ α ≤ 1 := by
  classical
  simp_rw [empRelProb_eq_sum]; rw [← Finset.sum_div]
  by_cases hcard : (thresholdBall D x θ).card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    norm_cast; rw [Finset.sum_comm]
    calc ∑ j ∈ thresholdBall D x θ, ∑ α : Γ, (if D.label j = α then 1 else 0)
        ≤ ∑ _j ∈ thresholdBall D x θ, 1 := Finset.sum_le_sum fun j _ ↦ by
          rw [Finset.sum_boole]
          have hsub :
              (Finset.univ.filter fun α : Γ ↦ D.label j = α) ⊆ ({D.label j} : Finset Γ) := by
            intro α hα; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα]
          exact le_trans (Finset.card_le_card hsub) (by simp)
      _ = (thresholdBall D x θ).card := by simp

private lemma continuous_pointwiseLocalEntropy_constInvariantDensity {Γ : Type*}
    [Fintype Γ] [Nonempty Γ] :
    Continuous fun p : Γ → ℝ ↦ pointwiseLocalEntropy p (constInvariantDensity p) := by
  rw [continuous_iff_continuousAt]; intro p₀
  have h1 : Tendsto (fun p : Γ → ℝ ↦ ∑ α : Γ, p α) (nhds p₀) (nhds (∑ α : Γ, p₀ α)) :=
    tendsto_finsetSum Finset.univ fun α _ ↦ (continuous_apply α).continuousAt
  have hm_pos : 0 < Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p₀ β) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun β _ ↦ Real.exp_pos (1 - p₀ β)
  have h2 := (Real.continuousAt_log hm_pos.ne').tendsto.comp
    (tendsto_finset_inf' Finset.univ Finset.univ_nonempty
      (fun β (p : Γ → ℝ) ↦ Real.exp (1 - p β)) (fun β ↦ Real.exp (1 - p₀ β)) fun β _ ↦
        Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (continuous_apply β).continuousAt))
  simpa [ContinuousAt, pointwiseLocalEntropy_constInvariantDensity_eq] using h1.mul h2

private noncomputable def tupleLocalEntropy {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] (n : ℕ) (θ : ℝ) (z : Fin n → Ω × Γ) (x : Ω) : ℝ :=
  empLocalEntropy ⟨fun j ↦ (z j).1, fun j ↦ (z j).2⟩ x θ

private lemma tupleLocalEntropy_perm {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    (n : ℕ) (θ : ℝ) (z : Fin n → Ω × Γ) (x : Ω) (σ : Equiv.Perm (Fin n)) :
    tupleLocalEntropy n θ (z ∘ σ) x = tupleLocalEntropy n θ z x := by
  have hp_eq : empRelProb ⟨fun j ↦ (z (σ j)).1, fun j ↦ (z (σ j)).2⟩ x θ =
      empRelProb ⟨fun j ↦ (z j).1, fun j ↦ (z j).2⟩ x θ := funext fun α ↦ by
    rw [empRelProb_eq_fin_sum, empRelProb_eq_fin_sum]
    have hnum : (∑ j : Fin n, ({j' | dist (z (σ j')).1 x < θ ∧ (z (σ j')).2 = α} :
          Set (Fin n)).indicator (1 : Fin n → ℝ) j) =
        ∑ j : Fin n,
          ({j' | dist (z j').1 x < θ ∧ (z j').2 = α} : Set (Fin n)).indicator
            (1 : Fin n → ℝ) j :=
      Equiv.sum_comp σ fun j ↦
        ({j' | dist (z j').1 x < θ ∧ (z j').2 = α} : Set (Fin n)).indicator (1 : Fin n → ℝ) j
    have hden : (∑ j : Fin n,
          ({j' | dist (z (σ j')).1 x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j) =
        ∑ j : Fin n,
          ({j' | dist (z j').1 x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j :=
      Equiv.sum_comp σ fun j ↦
        ({j' | dist (z j').1 x < θ} : Set (Fin n)).indicator (1 : Fin n → ℝ) j
    dsimp only; rw [hnum, hden]
  have hinv_eq : empInvariantDensity ⟨fun j ↦ (z (σ j)).1, fun j ↦ (z (σ j)).2⟩ x θ =
      empInvariantDensity ⟨fun j ↦ (z j).1, fun j ↦ (z j).2⟩ x θ :=
    funext fun α ↦ by rw [empInvariantDensity_def, empInvariantDensity_def, hp_eq]
  simp only [tupleLocalEntropy, Function.comp_apply, empLocalEntropy_def, hp_eq, hinv_eq]

private lemma measurable_tupleLocalEntropy {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (n : ℕ) (θ : ℝ) :
    Measurable (fun p : (Fin n → Ω × Γ) × Ω ↦ tupleLocalEntropy n θ p.1 p.2) := by
  have hrel : ∀ α : Γ, Measurable (fun p : (Fin n → Ω × Γ) × Ω ↦
      empRelProb ⟨fun j ↦ (p.1 j).1, fun j ↦ (p.1 j).2⟩ p.2 θ α) := fun α ↦ by
    rw [show (fun p : (Fin n → Ω × Γ) × Ω ↦
          empRelProb ⟨fun j ↦ (p.1 j).1, fun j ↦ (p.1 j).2⟩ p.2 θ α) =
        fun p : (Fin n → Ω × Γ) × Ω ↦
          (∑ j : Fin n, ({q : (Fin n → Ω × Γ) × Ω |
              dist (q.1 j).1 q.2 < θ ∧ (q.1 j).2 = α}).indicator
            (1 : (Fin n → Ω × Γ) × Ω → ℝ) p) /
            (∑ j : Fin n, ({q : (Fin n → Ω × Γ) × Ω | dist (q.1 j).1 q.2 < θ}).indicator
              (1 : (Fin n → Ω × Γ) × Ω → ℝ) p) from funext fun p ↦
      empRelProb_eq_fin_sum ⟨fun j ↦ (p.1 j).1, fun j ↦ (p.1 j).2⟩ p.2 θ α]
    exact Measurable.div
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator
        ((measurableSet_lt (continuous_dist.measurable.comp
          ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
            measurable_snd)) measurable_const).inter
          ((measurableSet_singleton α).preimage
            (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))))
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator
        (measurableSet_lt (continuous_dist.measurable.comp
          ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
            measurable_snd)) measurable_const))
  rw [show (fun p : (Fin n → Ω × Γ) × Ω ↦ tupleLocalEntropy n θ p.1 p.2) =
      fun p ↦ pointwiseLocalEntropy
        (fun α ↦ empRelProb ⟨fun j ↦ (p.1 j).1, fun j ↦ (p.1 j).2⟩ p.2 θ α)
        (constInvariantDensity
          (fun α ↦ empRelProb ⟨fun j ↦ (p.1 j).1, fun j ↦ (p.1 j).2⟩ p.2 θ α)) from
    funext fun p ↦ by
      rw [tupleLocalEntropy, empLocalEntropy_def]; congr 1
      exact funext fun α ↦ empInvariantDensity_def _ p.2 θ α]
  exact continuous_pointwiseLocalEntropy_constInvariantDensity.measurable.comp
    (Measurable.of_eval hrel)

private lemma identDistrib_pi_perm {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (P : Measure E) [IsProbabilityMeasure P] (Z : ℕ → E → W) (hindep : iIndepFun Z P)
    (hident : ∀ m, IdentDistrib (Z m) (Z 0) P P) (hZ : ∀ m, Measurable (Z m))
    {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IdentDistrib (fun ω (j : Fin k) ↦ Z (σ j).1 ω) (fun ω (j : Fin k) ↦ Z j.1 ω) P P := by
  have hprob0 : IsProbabilityMeasure (P.map (Z 0)) :=
    ⟨by rw [Measure.map_apply (hZ 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi_law : ∀ {f : Fin k → ℕ}, Function.Injective f →
      Measure.pi (fun _ : Fin k ↦ P.map (Z 0)) = P.map (fun ω (j : Fin k) ↦ Z (f j) ω) :=
    fun {f} hf ↦ Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply (Measurable.of_eval fun j : Fin k ↦ hZ (f j))
          (MeasurableSet.univ_pi hs),
        show (fun ω (j : Fin k) ↦ Z (f j) ω) ⁻¹' Set.pi Set.univ s =
          ⋂ j : Fin k, Z (f j) ⁻¹' s j by ext ω; simp,
        (hindep.precomp hf).meas_iInter fun j ↦ ⟨s j, hs j, rfl⟩]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [(hident (f j)).measure_mem_eq (hs j), Measure.map_apply (hZ 0) (hs j)]
  refine ⟨(Measurable.of_eval fun j : Fin k ↦ hZ (σ j).1).aemeasurable,
    (Measurable.of_eval fun j : Fin k ↦ hZ j.1).aemeasurable, ?_⟩
  rw [← hpi_law (f := fun j : Fin k ↦ (σ j).1) (Fin.val_injective.comp σ.injective),
    ← hpi_law (f := Fin.val) Fin.val_injective]

private lemma indepFun_zero_tail {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (P : Measure E) (Z : ℕ → E → W)
    (hindep : iIndepFun Z P) (hZ : ∀ m, Measurable (Z m)) :
    (Z 0) ⟂ᵢ[P] (fun ω (m : ℕ) ↦ Z (m + 1) ω) := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le (indep_iSup_of_disjoint (fun i ↦ (hZ i).comap_le) hindep.iIndep
    (Set.disjoint_singleton_left.mpr fun (h : 0 ∈ Set.Ici 1) ↦ Nat.not_succ_le_zero 0 h))
    (le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) ↦
      MeasurableSpace.comap (Z i) inferInstance) 0 (Set.mem_singleton 0)) ?_
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂ (f := fun i (_ : i ∈ Set.Ici 1) ↦
    MeasurableSpace.comap (Z i) inferInstance) (k + 1) (by simp)

private lemma measurable_ballClassProb {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X : E → Ω) (Y : E → Γ)
    (hX : Measurable X) (hY : Measurable Y) (θ : ℝ) (α : Γ) :
    Measurable (fun x : Ω ↦ ballClassProb X Y P x θ α) := by
  have hS₂ : MeasurableSet {p : (Ω × Γ) × Ω | dist p.1.1 p.2 < θ} :=
    measurableSet_lt (continuous_dist.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hm_set : ∀ (S : Set ((Ω × Γ) × Ω)), MeasurableSet S →
      Measurable (fun x : Ω ↦ P.real {ω | ((X ω, Y ω), x) ∈ S}) := fun S hS ↦ by
    have hrew : (fun x : Ω ↦ P.real {ω | ((X ω, Y ω), x) ∈ S}) =
        fun x : Ω ↦ (∫⁻ ω, S.indicator (1 : (Ω × Γ) × Ω → ℝ≥0∞) ((X ω, Y ω), x) ∂P).toReal := by
      ext x
      have hsec : MeasurableSet {ω | ((X ω, Y ω), x) ∈ S} :=
        ((hX.prodMk hY).prodMk measurable_const) hS
      rw [measureReal_def, ← lintegral_indicator_one hsec]; rfl
    rw [hrew]
    exact Measurable.ennreal_toReal (Measurable.lintegral_prod_left' (measurable_const.indicator
      ((((hX.prodMk hY).comp measurable_fst).prodMk measurable_snd) hS)))
  simp_rw [ballClassProb_def]
  exact (hm_set _ (hS₂.inter
    ((measurableSet_singleton α).preimage (measurable_snd.comp measurable_fst)))).div (hm_set _ hS₂)

/-! ### Lemma 1: Convergence of Empirical Local Class Probabilities (`lemma:p_converges`) -/

/-- Almost-sure convergence as $n \to \infty$ of the empirical $\theta$-ball class probability
$\hat{p}_n(x, \alpha)$ to the population $\theta$-ball class probability $p_\theta(x, \alpha)$
for i.i.d. observations $(X_m, Y_m)_{m \in \mathbb{N}}$. -/
theorem empRelProb_tendsto_ball_ae {E Ω Γ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X m ω, Y m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (x : Ω) (θ : ℝ) (α : Γ)
    (hpos : 0 < P.real {ω | dist (X 0 ω) x < θ}) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empRelProb (prefixDataset X Y n ω) x θ α)
      atTop (nhds (ballClassProb (X 0) (Y 0) P x θ α)) := by
  filter_upwards [slln_ball_indicator_ratios P X Y hindep hident hX0 hY0 x θ α] with ω ⟨hω₁, hω₂⟩
  have hdiv : Tendsto (fun n : ℕ ↦ ((∑ m ∈ Finset.range n,
      {ω' | dist (X m ω') x < θ ∧ Y m ω' = α}.indicator (1 : E → ℝ) ω) / (n : ℝ)) /
      ((∑ m ∈ Finset.range n, {ω' | dist (X m ω') x < θ}.indicator (1 : E → ℝ) ω) / (n : ℝ)))
      atTop (nhds (ballClassProb (X 0) (Y 0) P x θ α)) := by
    rw [ballClassProb_def]; exact hω₁.div hω₂ hpos.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (empRelProb_eq_indicator_ratio X Y x θ α hn ω).symm

/-- Convergence as $\theta \to 0^+$ of the $\theta$-ball conditional class probability
$p_\theta(x, \alpha)$ to the prior-weighted Bayes posterior $p(x, \alpha)$ when the class
densities $f_\beta$ are continuous and the mixture density is strictly positive at $x$. -/
theorem ballClassProb_tendsto_weightedRelClassProb {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ]
    (X : E → Ω) (Y : E → Γ) (P : Measure E) (μ : Measure Ω)
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β))
    (x : Ω) (hmix_pos : 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ θ > 0, ∀ β,
      P.real {ω | dist (X ω) x < θ ∧ Y ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (α : Γ) :
    Tendsto (fun θ ↦ ballClassProb X Y P x θ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedRelClassProb prior f x α)) := by
  have havg : ∀ β : Γ,
      Tendsto (fun θ ↦ (∫ y in Metric.ball x θ, f β y ∂μ) / μ.real (Metric.ball x θ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f β x)) :=
    fun β ↦ tendsto_ball_setIntegral_div μ x hball_pos hball_ne_top (hf_cont β)
  have hquot : Tendsto
      (fun θ ↦ (prior α * ((∫ y in Metric.ball x θ, f α y ∂μ) / μ.real (Metric.ball x θ))) /
        (∑ β : Γ, prior β * ((∫ y in Metric.ball x θ, f β y ∂μ) / μ.real (Metric.ball x θ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedRelClassProb prior f x α)) := by
    rw [weightedRelClassProb_def]
    exact (tendsto_const_nhds.mul (havg α)).div
      (tendsto_finsetSum Finset.univ fun β _ ↦ tendsto_const_nhds.mul (havg β)) hmix_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ_pos : 0 < θ := hθ
  rw [ballClassProb_def, hdensity θ hθ_pos α, hball_total θ hθ_pos]
  have hsum_div :
      (∑ β : Γ, prior β * ((∫ y in Metric.ball x θ, f β y ∂μ) / μ.real (Metric.ball x θ))) =
        (∑ β : Γ, prior β * ∫ y in Metric.ball x θ, f β y ∂μ) / μ.real (Metric.ball x θ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum_div, ← mul_div_assoc, div_div_div_cancel_right₀ (hball_pos θ hθ_pos).ne']

/-- Uniform-prior specialization of `ballClassProb_tendsto_weightedRelClassProb`
to `relClassProb`. -/
theorem ballClassProb_tendsto_relClassProb {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ] [Nonempty Γ]
    (X : E → Ω) (Y : E → Γ) (P : Measure E) (μ : Measure Ω)
    (prior : Γ → ℝ) (hprior_unif : ∀ β, prior β = 1 / (Fintype.card Γ : ℝ))
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (x : Ω) (hf_pos : 0 < ∑ β, f β x)
    (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ θ > 0, ∀ β,
      P.real {ω | dist (X ω) x < θ ∧ Y ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (α : Γ) :
    Tendsto (fun θ ↦ ballClassProb X Y P x θ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (relClassProb f x α)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmix_pos : 0 < ∑ β, prior β * f β x := by
    simp_rw [hprior_unif]; rw [← Finset.mul_sum]; positivity
  have hweighted_eq : weightedRelClassProb prior f x α = relClassProb f x α := by
    rw [weightedRelClassProb_def, relClassProb_def]; simp_rw [hprior_unif]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (by positivity)]
  rw [← hweighted_eq]
  exact ballClassProb_tendsto_weightedRelClassProb X Y P μ prior f hf_cont x hmix_pos
    hball_pos hball_ne_top hdensity hball_total α

/-- **Lemma 1 (`lemma:p_converges`)**: Iterated-limit consistency of the empirical local class
probability estimator $\hat{p}_n(x, \alpha)$ as $n \to \infty$ followed by $\theta \to 0^+$. -/
theorem lemma_p_converges {E Ω Γ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω) (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X m ω, Y m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (x : Ω) (hf_int : ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hmix_pos : 0 < ∑ β, prior β * f β x) (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ θ > 0, ∀ β,
      P.real {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X 0 ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (α : Γ) :
    (∀ θ > 0, ∀ᵐ ω ∂P, Tendsto (fun n ↦ empRelProb (prefixDataset X Y n ω) x θ α)
      atTop (nhds (ballClassProb (X 0) (Y 0) P x θ α))) ∧
      Tendsto (fun θ ↦ ballClassProb (X 0) (Y 0) P x θ α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedRelClassProb prior f x α)) :=
  ⟨fun _ hθ ↦ empRelProb_tendsto_ball_ae P X Y hindep hident hX0 hY0 x _ α
      (ball_prob_pos_of_mix_pos (X 0) P μ prior hprior_nonneg f hf_cont hf_nonneg x hf_int
        hmix_pos hball_pos hball_ne_top hball_total hθ),
    ballClassProb_tendsto_weightedRelClassProb (X 0) (Y 0) P μ prior f hf_cont x hmix_pos
      hball_pos hball_ne_top hdensity hball_total α⟩

/-! ### Lemma 2: Convergence of Empirical Invariant Reference Density (`lemma:rho_converges`) -/

/-- Almost-sure convergence as $n \to \infty$ of the empirical invariant reference density
$\hat{\rho}_n(x, \alpha)$ to $\rho_\theta(x, \alpha)$ at fixed threshold $\theta > 0$. -/
theorem empInvariantDensity_tendsto_ball_ae {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X m ω, Y m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (x : Ω) (θ : ℝ)
    (hpos : 0 < P.real {ω | dist (X 0 ω) x < θ}) (α : Γ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empInvariantDensity (prefixDataset X Y n ω) x θ α)
      atTop (nhds (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ) α)) := by
  filter_upwards [ae_all_iff.mpr fun β ↦
    empRelProb_tendsto_ball_ae P X Y hindep hident hX0 hY0 x θ β hpos] with ω hω
  simp_rw [empInvariantDensity_def]
  exact tendsto_constInvariantDensity_of_tendsto
    (fun n ↦ empRelProb (prefixDataset X Y n ω) x θ) (ballClassProb (X 0) (Y 0) P x θ) hω α

/-- Convergence as $\theta \to 0^+$ of the $\theta$-ball constant-distribution invariant density
to the population constant-distribution invariant density. -/
theorem ballInvariantDensity_tendsto_constInvariantDensity {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ] [Nonempty Γ]
    (X : E → Ω) (Y : E → Γ) (P : Measure E) (μ : Measure Ω)
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β))
    (x : Ω) (hmix_pos : 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ θ > 0, ∀ β,
      P.real {ω | dist (X ω) x < θ ∧ Y ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (α : Γ) :
    Tendsto (fun θ ↦ constInvariantDensity (ballClassProb X Y P x θ) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (constInvariantDensity (weightedRelClassProb prior f x) α)) :=
  tendsto_constInvariantDensity_of_tendsto
    (fun θ ↦ ballClassProb X Y P x θ) (weightedRelClassProb prior f x)
    (fun β ↦ ballClassProb_tendsto_weightedRelClassProb X Y P μ prior f hf_cont x hmix_pos
      hball_pos hball_ne_top hdensity hball_total β) α

/-- **Lemma 2 (`lemma:rho_converges`)**: Iterated-limit consistency of the empirical invariant
reference density $\hat{\rho}_n(x, \alpha)$ as $n \to \infty$ followed by $\theta \to 0^+$. -/
theorem lemma_rho_converges {E Ω Γ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype Γ] [Nonempty Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω) (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X m ω, Y m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (x : Ω) (hf_int : ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hmix_pos : 0 < ∑ β, prior β * f β x) (hball_pos : ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ θ > 0, ∀ β,
      P.real {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ θ > 0,
      P.real {ω | dist (X 0 ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (α : Γ) :
    (∀ θ > 0, ∀ᵐ ω ∂P, Tendsto (fun n ↦ empInvariantDensity (prefixDataset X Y n ω) x θ α)
      atTop (nhds (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ) α))) ∧
      Tendsto (fun θ ↦ constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ) α)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (constInvariantDensity (weightedRelClassProb prior f x) α)) :=
  ⟨fun _ hθ ↦ empInvariantDensity_tendsto_ball_ae P X Y hindep hident hX0 hY0 x _
      (ball_prob_pos_of_mix_pos (X 0) P μ prior hprior_nonneg f hf_cont hf_nonneg x hf_int
        hmix_pos hball_pos hball_ne_top hball_total hθ) α,
    ballInvariantDensity_tendsto_constInvariantDensity (X 0) (Y 0) P μ prior f hf_cont x
      hmix_pos hball_pos hball_ne_top hdensity hball_total α⟩

/-! ### Theorem 1: Convergence of Expected Empirical Classificability (`theorem:c_converges`) -/

/-- Pointwise bound $|\mathcal{H}(\bar{x}, \theta)| \le 1$ on the empirical local entropy. -/
theorem abs_empLocalEntropy_le_one {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) : |empLocalEntropy D x θ| ≤ 1 := by
  rw [empLocalEntropy_def, show empInvariantDensity D x θ =
    constInvariantDensity (empRelProb D x θ) from funext fun α ↦ empInvariantDensity_def D x θ α]
  exact abs_pointwiseLocalEntropy_constInvariantDensity_le_one
    (empRelProb_nonneg D x θ) (sum_empRelProb_le_one D x θ)

/-- Exchangeability identity reducing expected empirical classificability on $n + 1$ i.i.d.
samples to $1 - \mathbb{E}[\mathcal{H}_{D_{n+1}}(X_0, \theta)]$. -/
theorem integral_empClassificability_eq {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m)) (n : ℕ) (θ : ℝ) :
    ∫ ω, empClassificability (prefixDataset X Y (n + 1) ω) θ ∂P =
      1 - ∫ ω, empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ ∂P := by
  let Z : ℕ → E → Ω × Γ := fun m ω ↦ (X m ω, Y m ω)
  have hZ : ∀ m, Measurable (Z m) := fun m ↦ (hX m).prodMk (hY m)
  have hmeas : ∀ i : Fin (n + 1),
      Measurable (fun ω ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) := fun i ↦ by
    rw [show (fun ω ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) =
        fun ω ↦ tupleLocalEntropy (n + 1) θ (fun j ↦ Z j.1 ω) (X i.1 ω) from
      funext fun ω ↦ by simp only [tupleLocalEntropy, prefixDataset_def, Z]]
    exact (measurable_tupleLocalEntropy (n + 1) θ).comp
      ((Measurable.of_eval fun j : Fin (n + 1) ↦ hZ j.1).prodMk (hX i.1))
  have hint : ∀ i : Fin (n + 1),
      Integrable (fun ω ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) P :=
    fun i ↦ Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using
        abs_empLocalEntropy_le_one (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ)
  have hexch : ∀ i : Fin (n + 1),
      ∫ ω, empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ ∂P =
        ∫ ω, empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ ∂P := fun i ↦ by
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let Φ : (Fin (n + 1) → Ω × Γ) → ℝ := fun z ↦ tupleLocalEntropy (n + 1) θ z (z 0).1
    have hΦ : Measurable Φ := (measurable_tupleLocalEntropy (n + 1) θ).comp
      (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply 0)))
    have hleft : (fun ω ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) =
        Φ ∘ fun ω (j : Fin (n + 1)) ↦ Z (σ j).1 ω := by
      ext ω; dsimp only [Φ, Function.comp_apply, Z, σ]; rw [Equiv.swap_apply_left]
      have hp := (tupleLocalEntropy_perm (n + 1) θ (fun j ↦ (X j.1 ω, Y j.1 ω)) (X i.1 ω)
        (Equiv.swap 0 i)).symm
      simpa only [tupleLocalEntropy, Function.comp_apply, prefixDataset_def] using hp
    have hright : (fun ω ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ) =
        Φ ∘ fun ω (j : Fin (n + 1)) ↦ Z j.1 ω := funext fun ω ↦ by
      simp only [Φ, Function.comp_apply, Z, tupleLocalEntropy, prefixDataset_def, Fin.val_zero]
    rw [hleft, hright]
    exact ((identDistrib_pi_perm P Z hindep hident hZ σ).comp hΦ).integral_eq
  have hsum_int : Integrable (fun ω ↦
      ∑ i : Fin (n + 1), empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hsum_eq : ∫ ω, (∑ i : Fin (n + 1),
      empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ) ∂P =
      ∑ i : Fin (n + 1), ∫ ω, empLocalEntropy (prefixDataset X Y (n + 1) ω) (X i.1 ω) θ ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ hint i
  simp_rw [empClassificability_def, prefixDataset_point]
  rw [integral_sub (integrable_const (1 : ℝ)) (hsum_int.div_const _), integral_const,
    probReal_univ, one_smul, integral_div, hsum_eq]
  simp_rw [hexch]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

private lemma empRelProb_cons_tendsto_ball_ae {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (X' : ℕ → E → Ω) (Y' : ℕ → E → Γ)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ (X' m ω, Y' m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X' m ω, Y' m ω)) (fun ω ↦ (X' 0 ω, Y' 0 ω)) P P)
    (hX'0 : Measurable (X' 0)) (hY'0 : Measurable (Y' 0)) (x : Ω) (y : Γ) (θ : ℝ) (hθ : 0 < θ)
    (α : Γ) (hpos : 0 < P.real {ω | dist (X' 0 ω) x < θ}) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empRelProb
        ⟨Fin.cons x (fun j : Fin n ↦ X' j.1 ω), Fin.cons y (fun j : Fin n ↦ Y' j.1 ω)⟩ x θ α)
      atTop (nhds (ballClassProb (X' 0) (Y' 0) P x θ α)) := by
  classical
  filter_upwards [slln_ball_indicator_ratios P X' Y' hindep hident hX'0 hY'0 x θ α] with ω
    ⟨hω₁, hω₂⟩
  let c₀ : ℝ := if y = α then 1 else 0
  have hnum_lim := (tendsto_const_nhds (x := c₀)).div_atTop tendsto_natCast_atTop_atTop |>.add hω₁
  have hden_lim :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.add hω₂
  rw [zero_add] at hnum_lim hden_lim
  have hdiv : Tendsto (fun n : ℕ ↦ (c₀ / (n : ℝ) + (∑ m ∈ Finset.range n,
        {ω' | dist (X' m ω') x < θ ∧ Y' m ω' = α}.indicator (1 : E → ℝ) ω) / (n : ℝ)) /
      ((1 : ℝ) / (n : ℝ) + (∑ m ∈ Finset.range n,
        {ω' | dist (X' m ω') x < θ}.indicator (1 : E → ℝ) ω) / (n : ℝ)))
      atTop (nhds (ballClassProb (X' 0) (Y' 0) P x θ α)) := by
    rw [ballClassProb_def]; exact hnum_lim.div hden_lim hpos.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set D : LabeledDataset Ω Γ (n + 1) :=
    ⟨Fin.cons (α := fun _ ↦ Ω) x (fun j : Fin n ↦ X' j.1 ω),
      Fin.cons (α := fun _ ↦ Γ) y (fun j : Fin n ↦ Y' j.1 ω)⟩
  rw [show empRelProb D x θ α = _ from empRelProb_eq_fin_sum D x θ α,
    Fin.sum_univ_succ, Fin.sum_univ_succ,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have h0_num : ({j' : Fin (n + 1) | dist (D.point j') x < θ ∧ D.label j' = α} :
      Set (Fin (n + 1))).indicator (1 : Fin (n + 1) → ℝ) 0 = c₀ := by
    by_cases hy : y = α <;> simp [Set.indicator, D, hθ, hy, c₀]
  have h0_den : ({j' : Fin (n + 1) | dist (D.point j') x < θ} :
      Set (Fin (n + 1))).indicator (1 : Fin (n + 1) → ℝ) 0 = 1 := by
    simp [Set.indicator, D, hθ]
  have hnum_tail : (∑ j : Fin n, ({j' : Fin (n + 1) | dist (D.point j') x < θ ∧
      D.label j' = α} : Set (Fin (n + 1))).indicator (1 : Fin (n + 1) → ℝ) j.succ) =
      ∑ j : Fin n, {ω' | dist (X' j.1 ω') x < θ ∧ Y' j.1 ω' = α}.indicator (1 : E → ℝ) ω :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h1 : dist (X' j.1 ω) x < θ <;> by_cases h2 : Y' j.1 ω = α <;>
        simp [Set.indicator, D, h1, h2]
  have hden_tail : (∑ j : Fin n, ({j' : Fin (n + 1) | dist (D.point j') x < θ} :
      Set (Fin (n + 1))).indicator (1 : Fin (n + 1) → ℝ) j.succ) =
      ∑ j : Fin n, {ω' | dist (X' j.1 ω') x < θ}.indicator (1 : E → ℝ) ω :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases h1 : dist (X' j.1 ω) x < θ <;> simp [Set.indicator, D, h1]
  rw [h0_num, h0_den, hnum_tail, hden_tail, ← add_div, ← add_div,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- **Theorem 1 (`theorem:c_converges`, Stage 1)**: For fixed threshold $\theta > 0$, the expected
empirical classificability $\mathbb{E}[\widehat{\mathscr{C}_{D_{n+1}}}(\theta)]$ converges as
$n \to \infty$ to $1 - \int_\Omega \mathcal{H}_\theta(x)\,f(x)\,d\mu(x)$. -/
theorem tendsto_expected_empClassificability_atTop {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω) (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hf_int : ∀ x, ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hmix_pos : ∀ x, 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ x, ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ x, ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hball_total : ∀ x, ∀ θ > 0,
      P.real {ω | dist (X 0 ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hlaw : P.map (X 0) = μ.withDensity (fun x ↦ ENNReal.ofReal (∑ β, prior β * f β x)))
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n ↦ ∫ ω, empClassificability (prefixDataset X Y (n + 1) ω) θ ∂P) atTop
      (nhds (1 - ∫ x, pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ)) *
        (∑ β, prior β * f β x) ∂μ)) := by
  let Z : ℕ → E → Ω × Γ := fun m ω ↦ (X m ω, Y m ω)
  have hZ : ∀ m, Measurable (Z m) := fun m ↦ (hX m).prodMk (hY m)
  let Ztail : E → (ℕ → Ω × Γ) := fun ω m ↦ Z (m + 1) ω
  have hZtail_meas : Measurable Ztail := Measurable.of_eval fun m ↦ hZ (m + 1)
  have hprod_law : P.map (fun ω ↦ (Z 0 ω, Ztail ω)) = (P.map (Z 0)).prod (P.map Ztail) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hZ 0).aemeasurable hZtail_meas.aemeasurable).mp
      (indepFun_zero_tail P Z hindep hZ)
  let Q : Measure (ℕ → Ω × Γ) := P.map Ztail
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hZtail_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let π : ℕ → (ℕ → Ω × Γ) → Ω × Γ := fun m w ↦ w m
  have hπ_meas : ∀ m, Measurable (π m) := fun m ↦ measurable_pi_apply m
  have hQ_ident : ∀ m, IdentDistrib (π m) (Z 0) Q P := fun m ↦
    ⟨(hπ_meas m).aemeasurable, (hZ 0).aemeasurable,
      by rw [Measure.map_map (hπ_meas m) hZtail_meas]; exact (hident (m + 1)).map_eq⟩
  have hQ_indep : Pairwise (Function.onFun (· ⟂ᵢ[Q] ·) π) := fun i j hij ↦ by
    dsimp only [Function.onFun]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hπ_meas i).aemeasurable (hπ_meas j).aemeasurable,
      show Q.map (fun w ↦ (π i w, π j w)) = P.map (fun ω ↦ (Z (i + 1) ω, Z (j + 1) ω)) by
        rw [Measure.map_map ((hπ_meas i).prodMk (hπ_meas j)) hZtail_meas]; rfl,
      Measure.map_map (hπ_meas i) hZtail_meas, Measure.map_map (hπ_meas j) hZtail_meas]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hZ (i + 1)).aemeasurable (hZ (j + 1)).aemeasurable).mp (hindep.indepFun (by omega))
  let F : ℕ → (Ω × Γ) × (ℕ → Ω × Γ) → ℝ := fun n p ↦
    tupleLocalEntropy (n + 1) θ (Fin.cons p.1 (fun j : Fin n ↦ p.2 j.1)) p.1.1
  let G : (Ω × Γ) × (ℕ → Ω × Γ) → ℝ := fun p ↦
    pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P p.1.1 θ)
      (constInvariantDensity (ballClassProb (X 0) (Y 0) P p.1.1 θ))
  let B : Set ((Ω × Γ) × (ℕ → Ω × Γ)) := {p | Tendsto (fun n ↦ F n p) atTop (nhds (G p))}
  have hB_meas : MeasurableSet B := measurableSet_tendsto_fun
    (fun n ↦ (measurable_tupleLocalEntropy (n + 1) θ).comp
      ((Measurable.of_eval fun j : Fin (n + 1) ↦ Fin.cases measurable_fst
        (fun k ↦ (measurable_pi_apply k.1).comp measurable_snd) j).prodMk
        (measurable_fst.comp measurable_fst)))
    (continuous_pointwiseLocalEntropy_constInvariantDensity.measurable.comp
      ((Measurable.of_eval fun α ↦ measurable_ballClassProb P (X 0) (Y 0) (hX 0) (hY 0) θ α).comp
        (measurable_fst.comp measurable_fst)))
  have hsec_zero : ∀ z₀ : Ω × Γ, Q {w | (z₀, w) ∈ Bᶜ} = 0 := fun z₀ ↦ by
    have hpos_x := ball_prob_pos_of_mix_pos (X 0) P μ prior hprior_nonneg f hf_cont hf_nonneg
      z₀.1 (hf_int z₀.1) (hmix_pos z₀.1) (hball_pos z₀.1) (hball_ne_top z₀.1)
      (hball_total z₀.1) hθ
    have hm_ball : Q {w | dist (w 0).1 z₀.1 < θ} = P {ω | dist (X 0 ω) z₀.1 < θ} :=
      (hQ_ident 0).measure_mem_eq
        ((Metric.isOpen_ball (x := z₀.1) (ε := θ)).measurableSet.preimage measurable_fst)
    have hpos_Q : 0 < Q.real {w | dist (w 0).1 z₀.1 < θ} := by
      rwa [measureReal_def, hm_ball, ← measureReal_def]
    have hball_eq : ∀ α : Γ,
        ballClassProb (fun w : ℕ → Ω × Γ ↦ (w 0).1) (fun w : ℕ → Ω × Γ ↦ (w 0).2) Q z₀.1 θ α =
          ballClassProb (X 0) (Y 0) P z₀.1 θ α := fun α ↦ by
      have h1 : Q {w | dist (w 0).1 z₀.1 < θ ∧ (w 0).2 = α} =
          P {ω | dist (X 0 ω) z₀.1 < θ ∧ Y 0 ω = α} := (hQ_ident 0).measure_mem_eq
        (((Metric.isOpen_ball (x := z₀.1) (ε := θ)).measurableSet.preimage measurable_fst).inter
          ((measurableSet_singleton α).preimage measurable_snd))
      rw [ballClassProb_def, ballClassProb_def, measureReal_def, measureReal_def, h1, hm_ball,
        ← measureReal_def, ← measureReal_def]
    have hall_α : ∀ᵐ w ∂Q, ∀ α : Γ, Tendsto (fun n ↦ empRelProb
          ⟨Fin.cons z₀.1 (fun j : Fin n ↦ (w j.1).1),
            Fin.cons z₀.2 (fun j : Fin n ↦ (w j.1).2)⟩ z₀.1 θ α)
        atTop (nhds (ballClassProb (X 0) (Y 0) P z₀.1 θ α)) :=
      ae_all_iff.mpr fun α ↦ (hball_eq α) ▸ empRelProb_cons_tendsto_ball_ae Q (fun m w ↦ (w m).1)
        (fun m w ↦ (w m).2) hQ_indep (fun m ↦ (hQ_ident m).trans (hQ_ident 0).symm)
        (measurable_fst.comp (hπ_meas 0)) (measurable_snd.comp (hπ_meas 0)) z₀.1 z₀.2 θ hθ α hpos_Q
    rw [ae_iff] at hall_α; refine le_antisymm ?_ bot_le
    calc Q {w | (z₀, w) ∈ Bᶜ}
        ≤ Q {w | ¬∀ α : Γ, Tendsto (fun n ↦ empRelProb
            ⟨Fin.cons z₀.1 (fun j : Fin n ↦ (w j.1).1),
              Fin.cons z₀.2 (fun j : Fin n ↦ (w j.1).2)⟩ z₀.1 θ α)
            atTop (nhds (ballClassProb (X 0) (Y 0) P z₀.1 θ α))} := by
          refine measure_mono fun w hw hlim ↦ hw ?_
          have hten :=
            continuous_pointwiseLocalEntropy_constInvariantDensity.continuousAt.tendsto.comp
              (tendsto_pi_nhds.mpr hlim)
          dsimp only [B, Set.mem_ofPred_eq, F, G, tupleLocalEntropy]
          refine Tendsto.congr (fun n ↦ ?_) hten
          have hD : (⟨Fin.cons z₀.1 (fun j : Fin n ↦ (w j.1).1),
              Fin.cons z₀.2 (fun j : Fin n ↦ (w j.1).2)⟩ : LabeledDataset Ω Γ (n + 1)) =
              ⟨fun j ↦ (Fin.cons (α := fun _ ↦ Ω × Γ) z₀ (fun j : Fin n ↦ w j.1) j).1,
                fun j ↦ (Fin.cons (α := fun _ ↦ Ω × Γ) z₀ (fun j : Fin n ↦ w j.1) j).2⟩ := by
            ext j <;> refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
          dsimp only [Function.comp_apply]
          rw [hD, empLocalEntropy_def, show empInvariantDensity _ z₀.1 θ =
            constInvariantDensity (empRelProb _ z₀.1 θ) from
              funext fun α ↦ empInvariantDensity_def _ z₀.1 θ α]
      _ = 0 := hall_α
  have hae_conv : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ) atTop
      (nhds (pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P (X 0 ω) θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P (X 0 ω) θ)))) := by
    have hB_compl : P {ω | (Z 0 ω, Ztail ω) ∈ Bᶜ} = 0 := by
      rw [show {ω | (Z 0 ω, Ztail ω) ∈ Bᶜ} = (fun ω ↦ (Z 0 ω, Ztail ω)) ⁻¹' Bᶜ from rfl,
        ← Measure.map_apply ((hZ 0).prodMk hZtail_meas) hB_meas.compl, hprod_law,
        Measure.prod_apply hB_meas.compl]
      exact (lintegral_congr fun x ↦ hsec_zero x).trans lintegral_zero
    rw [ae_iff]; refine le_antisymm ?_ bot_le
    calc P {ω | ¬Tendsto (fun n ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ)
            atTop (nhds (pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P (X 0 ω) θ)
              (constInvariantDensity (ballClassProb (X 0) (Y 0) P (X 0 ω) θ))))}
        ≤ P {ω | (Z 0 ω, Ztail ω) ∈ Bᶜ} := by
          refine measure_mono fun ω hnot hmem ↦ hnot ?_
          have heq_fn : (fun n ↦ F n (Z 0 ω, Ztail ω)) =
              fun n ↦ empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ := by
            ext n; simp only [F, Ztail, Z, tupleLocalEntropy, prefixDataset_def]
            congr 1; ext j <;> refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
          change Tendsto (fun n ↦ F n (Z 0 ω, Ztail ω)) atTop
            (nhds (G (Z 0 ω, Ztail ω))) at hmem
          rwa [heq_fn] at hmem
      _ = 0 := hB_compl
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((measurable_tupleLocalEntropy (n + 1) θ).comp
      ((Measurable.of_eval fun j : Fin (n + 1) ↦ hZ j.1).prodMk (hX 0))).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply, Z]; simp only [tupleLocalEntropy, prefixDataset_def]))
    (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using
        abs_empLocalEntropy_le_one (prefixDataset X Y (n + 1) ω) (X 0 ω) θ) hae_conv
  let Hθ : Ω → ℝ := fun x ↦ pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
    (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ))
  have hHθ_meas : Measurable Hθ :=
    continuous_pointwiseLocalEntropy_constInvariantDensity.measurable.comp
      (Measurable.of_eval fun α ↦ measurable_ballClassProb P (X 0) (Y 0) (hX 0) (hY 0) θ α)
  have hmix_cont : Continuous (fun x ↦ ∑ β, prior β * f β x) :=
    continuous_finsetSum Finset.univ fun β _ ↦ continuous_const.mul (hf_cont β)
  have hmix_nn : ∀ x, 0 ≤ ∑ β, prior β * f β x :=
    fun x ↦ Finset.sum_nonneg fun β _ ↦ mul_nonneg (hprior_nonneg β) (hf_nonneg β x)
  have hlim_eq : ∫ ω, Hθ (X 0 ω) ∂P = ∫ x, Hθ x * (∑ β, prior β * f β x) ∂μ := by
    calc ∫ ω, Hθ (X 0 ω) ∂P = ∫ x, Hθ x ∂(P.map (X 0)) :=
          (integral_map (hX 0).aemeasurable hHθ_meas.aestronglyMeasurable).symm
      _ = ∫ x, Hθ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (∑ β, prior β * f β x))) := by
          rw [hlaw]
      _ = ∫ x, (ENNReal.ofReal (∑ β, prior β * f β x)).toReal • Hθ x ∂μ :=
          integral_withDensity_eq_integral_toReal_smul
            (ENNReal.measurable_ofReal.comp hmix_cont.measurable)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) Hθ
      _ = ∫ x, Hθ x * (∑ β, prior β * f β x) ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hmix_nn x), smul_eq_mul, mul_comm])
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdom
  change Tendsto (fun n ↦ 1 - ∫ ω, empLocalEntropy (prefixDataset X Y (n + 1) ω) (X 0 ω) θ ∂P)
    atTop (nhds (1 - ∫ ω, Hθ (X 0 ω) ∂P)) at h1
  rw [hlim_eq] at h1
  exact h1.congr fun n ↦ (integral_empClassificability_eq P X Y hindep hident hX hY n θ).symm

/-- **Theorem 1 (`theorem:c_converges`, Stage 2)**: As $\theta \to 0^+$, the limiting expected
local entropy integral converges to the normalized population classificability limit
$\mathscr{C}_\Pi^{\mathrm{norm}}$. -/
theorem tendsto_expected_empClassificability_limit_nhdsWithin {E Ω Γ : Type*}
    [PseudoMetricSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω)
    (X : E → Ω) (Y : E → Γ) (hX : Measurable X) (hY : Measurable Y)
    (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hmix_pos : ∀ x, 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ x, ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ x, ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ x, ∀ θ > 0, ∀ β,
      P.real {ω | dist (X ω) x < θ ∧ Y ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ x, ∀ θ > 0,
      P.real {ω | dist (X ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hmix_int : Integrable (fun x ↦ ∑ β, prior β * f β x) μ) :
    Tendsto
      (fun θ ↦ 1 - ∫ x, pointwiseLocalEntropy (ballClassProb X Y P x θ)
        (constInvariantDensity (ballClassProb X Y P x θ)) * (∑ β, prior β * f β x) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (normClassificabilityLimit μ (fun x ↦ ∑ β, prior β * f β x)
        (weightedRelClassProb prior f))) := by
  have hmix_cont : Continuous (fun x ↦ ∑ β, prior β * f β x) :=
    continuous_finsetSum Finset.univ fun β _ ↦ continuous_const.mul (hf_cont β)
  have hmix_nn : ∀ x, 0 ≤ ∑ β, prior β * f β x :=
    fun x ↦ Finset.sum_nonneg fun β _ ↦ mul_nonneg (hprior_nonneg β) (hf_nonneg β x)
  have hint_dom := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ∑ β, prior β * f β x)
    (eventually_of_mem self_mem_nhdsWithin fun θ _ ↦
      ((continuous_pointwiseLocalEntropy_constInvariantDensity.measurable.comp
        (Measurable.of_eval fun α ↦ measurable_ballClassProb P X Y hX hY θ α)).mul
        hmix_cont.measurable).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun θ hθ ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul, abs_of_nonneg (hmix_nn x)]
      have hp_sum : ∑ α : Γ, ballClassProb X Y P x θ α ≤ 1 := by
        simp_rw [ballClassProb_def]; rw [← Finset.sum_div]; simp_rw [hdensity x θ hθ]
        rw [← hball_total x θ hθ]; exact div_self_le_one _
      nlinarith [hmix_nn x, abs_pointwiseLocalEntropy_constInvariantDensity_le_one
        (fun α ↦ by rw [ballClassProb_def]; exact div_nonneg measureReal_nonneg measureReal_nonneg)
        hp_sum])
    hmix_int (ae_of_all _ fun x ↦
      (continuous_pointwiseLocalEntropy_constInvariantDensity.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun α ↦
          ballClassProb_tendsto_weightedRelClassProb X Y P μ prior f hf_cont x (hmix_pos x)
            (hball_pos x) (hball_ne_top x) (hdensity x) (hball_total x) α)).mul_const _)
  rw [normClassificabilityLimit_def]
  exact tendsto_const_nhds.sub hint_dom

/-- **Theorem 1 (`theorem:c_converges`)**: Full two-stage convergence of the expected empirical
classificability $\mathbb{E}[\widehat{\mathscr{C}_{D_{n+1}}}(\theta)]$ as $n \to \infty$
followed by $\theta \to 0^+$ to the normalized classificability limit
$\mathscr{C}_\Pi^{\mathrm{norm}}$. -/
theorem theorem_c_converges {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω) (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    (prior : Γ → ℝ) (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hf_int : ∀ x, ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hmix_pos : ∀ x, 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ x, ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ x, ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ x, ∀ θ > 0, ∀ β,
      P.real {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ x, ∀ θ > 0,
      P.real {ω | dist (X 0 ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hlaw : P.map (X 0) = μ.withDensity (fun x ↦ ENNReal.ofReal (∑ β, prior β * f β x)))
    (hmix_int : Integrable (fun x ↦ ∑ β, prior β * f β x) μ) :
    (∀ θ > 0, Tendsto (fun n ↦ ∫ ω, empClassificability (prefixDataset X Y (n + 1) ω) θ ∂P)
      atTop (nhds (1 - ∫ x, pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ)) *
        (∑ β, prior β * f β x) ∂μ))) ∧
      Tendsto (fun θ ↦ 1 - ∫ x, pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ)) *
        (∑ β, prior β * f β x) ∂μ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (normClassificabilityLimit μ (fun x ↦ ∑ β, prior β * f β x)
          (weightedRelClassProb prior f))) :=
  ⟨fun _ hθ ↦ tendsto_expected_empClassificability_atTop P μ X Y hindep hident hX hY prior
      hprior_nonneg f hf_cont hf_nonneg hf_int hmix_pos hball_pos hball_ne_top
      hball_total hlaw hθ,
    tendsto_expected_empClassificability_limit_nhdsWithin P μ (X 0) (Y 0) (hX 0) (hY 0) prior
      hprior_nonneg f hf_cont hf_nonneg hmix_pos hball_pos hball_ne_top hdensity hball_total
      hmix_int⟩

/-- **Theorem 1 (`theorem:c_converges`, Uniform-Prior Specialization)**: Under equal class priors
$\pi_\beta = 1 / |\Gamma|$, the expected empirical classificability converges as $n \to \infty$
followed by $\theta \to 0^+$ to `normClassificabilityLimit` with `relClassProb f`. -/
theorem theorem_c_converges_uniform_prior {E Ω Γ : Type*} [PseudoMetricSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [Nonempty Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (P : Measure E) [IsProbabilityMeasure P] (μ : Measure Ω) (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hindep : iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, IdentDistrib (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    (prior : Γ → ℝ) (hprior_unif : ∀ β, prior β = 1 / (Fintype.card Γ : ℝ))
    (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hf_int : ∀ x, ∀ β, ∀ θ > 0, IntegrableOn (f β) (Metric.ball x θ) μ)
    (hf_pos : ∀ x, 0 < ∑ β, f β x)
    (hball_pos : ∀ x, ∀ θ > 0, 0 < μ.real (Metric.ball x θ))
    (hball_ne_top : ∀ x, ∀ θ > 0, μ (Metric.ball x θ) ≠ ⊤)
    (hdensity : ∀ x, ∀ θ > 0, ∀ β,
      P.real {ω | dist (X 0 ω) x < θ ∧ Y 0 ω = β} = prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hball_total : ∀ x, ∀ θ > 0,
      P.real {ω | dist (X 0 ω) x < θ} = ∑ β, prior β * ∫ y in Metric.ball x θ, f β y ∂μ)
    (hlaw : P.map (X 0) = μ.withDensity (fun x ↦ ENNReal.ofReal (∑ β, prior β * f β x)))
    (hmix_int : Integrable (fun x ↦ ∑ β, prior β * f β x) μ) :
    (∀ θ > 0, Tendsto (fun n ↦ ∫ ω, empClassificability (prefixDataset X Y (n + 1) ω) θ ∂P)
      atTop (nhds (1 - ∫ x, pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ)) *
        (∑ β, prior β * f β x) ∂μ))) ∧
      Tendsto (fun θ ↦ 1 - ∫ x, pointwiseLocalEntropy (ballClassProb (X 0) (Y 0) P x θ)
        (constInvariantDensity (ballClassProb (X 0) (Y 0) P x θ)) *
        (∑ β, prior β * f β x) ∂μ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (normClassificabilityLimit μ (fun x ↦ ∑ β, prior β * f β x)
          (relClassProb f))) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprior_nonneg : ∀ β, 0 ≤ prior β := fun β ↦ by rw [hprior_unif]; positivity
  have hmix_pos : ∀ x, 0 < ∑ β, prior β * f β x := fun x ↦ by
    simp_rw [hprior_unif]; rw [← Finset.mul_sum]; have := hf_pos x; positivity
  have hweighted_eq : weightedRelClassProb prior f = relClassProb f := by
    ext x α
    rw [weightedRelClassProb_def, relClassProb_def]
    simp_rw [hprior_unif]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (by positivity)]
  rw [← hweighted_eq]
  exact theorem_c_converges P μ X Y hindep hident hX hY prior hprior_nonneg f hf_cont hf_nonneg
    hf_int hmix_pos hball_pos hball_ne_top hdensity hball_total hlaw hmix_int

end

end Papers.arxiv_2502_08041
