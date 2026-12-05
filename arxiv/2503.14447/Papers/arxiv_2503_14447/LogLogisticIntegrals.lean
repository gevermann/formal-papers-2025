module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2503_14447.LogBetaIntegrals
public import Papers.arxiv_2503_14447.LogLogisticModel
public import Papers.arxiv_2503_14447.MinimumDPDCriterion

/-!
# Explicit Log-Logistic DPD Objective, Score Moments, and Matrix Definitions

This module formalizes the explicit closed-form log-logistic empirical minimum density power
divergence (MDPD) objective, the score-moment vector $\xi_\tau(\alpha, \beta)$, and the explicit
entries of the matrices $J_\tau(\alpha, \beta)$, $K_\tau(\alpha, \beta)$, and
$\Sigma_\tau(\alpha, \beta) = J_\tau(\alpha, \beta)^{-1} K_\tau(\alpha, \beta)
J_\tau(\alpha, \beta)^{-1}$ from Section 2 of `TestWaldLL.tex`,
together with their integral identifications.

## Main declarations

- **Beta shorthand & DPD objective**: `llBetaP`, `llBetaP_pos`, `llBetaQ`, `llBetaQ_pos_iff`,
  `integrableOn_logLogisticPDFReal_rpow_one_add`, `integral_logLogisticPDFReal_rpow_one_add`,
  `llEmpiricalDPDObjective`, `llEmpiricalDPDObjective_eq_empiricalDPDObjective`,
  `empiricalDPDObjective_zero_logLogistic`.
- **Score-moment vector $\xi_\tau$ & erratum witness**: `xiAlpha`, `xiBeta`, `xiVec`,
  `integrableOn_logPdfDerivAlpha_mul_rpow`, `integral_logPdfDerivAlpha_mul_rpow`,
  `integrableOn_logPdfDerivBeta_mul_rpow`, `integral_logPdfDerivBeta_mul_rpow`, `xiAlpha_zero`,
  `xiBeta_zero`, `xiVec_zero`, `xiBetaPaper`, `xiBetaPaper_ne_xiBeta_witness`,
  `xiBetaPaper_ne_xiBeta_at_one`.
- **Matrices $J_\tau$, $K_\tau$, $\Sigma_\tau$ & integral identifications**: `J11`, `N1`..`N6`,
  `J22`, `B1`..`B6`, `J12`, `JMat`, `K11`, `K12`, `K22`, `KMat`, `sigmaMat`, `J11_eq_integral`,
  `J22_eq_integral`, `J12_eq_integral`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 189–328; Section 3, eq. `\label{W1.6}`): explicit objective $H_{n,\tau}(\alpha, \beta)$,
  matrices $J_\tau, K_\tau, \Sigma_\tau$ (eq. `\label{W1.1421}`), and vector
  $\xi_\tau(\alpha, \beta)$ (eq. `\label{xifunc}`).

## Formalization Notes

* In `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  eq. `\label{xifunc}`, item (ii)), the displayed formula for $\xi_\tau(\beta)$ (`xiBetaPaper`)
  differs from $\int_0^\infty (\partial_\beta \log f_{\alpha,\beta}(x))
  f_{\alpha,\beta}(x)^{1+\tau}\,dx$ (`xiBeta`), printing `+` signs and uncancelled digamma
  weights (and failing to vanish at $\tau = 0$). Refuted at $(\tau, \alpha, \beta) = (1, 1, 2)$ by
  `xiBetaPaper_ne_xiBeta_witness` (and at $(1, 1, 1)$ by `xiBetaPaper_ne_xiBeta_at_one`), and
  repaired in `xiBeta` and `integral_logPdfDerivBeta_mul_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory Set
open scoped Topology Matrix

/-! ### Beta parameter shorthand and density-power integral -/

/-- Upper beta shape parameter `p(β, τ) = (β * τ + τ + β) / β = 1 + τ + τ / β`. -/
def llBetaP (β τ : ℝ) : ℝ := (β * τ + τ + β) / β
/-- Definitional unfolding of `llBetaP`. -/
theorem llBetaP_def (β τ : ℝ) : llBetaP β τ = (β * τ + τ + β) / β := by rfl

/-- Expanded form `llBetaP β τ = 1 + τ + τ / β` when `β ≠ 0`. -/
theorem llBetaP_eq {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) : llBetaP β τ = 1 + τ + τ / β := by
  rw [llBetaP_def]; field_simp; ring

/-- Evaluation of `llBetaP` at `τ = 0` for `β ≠ 0`. -/
theorem llBetaP_zero {β : ℝ} (hβ : β ≠ 0) : llBetaP β 0 = 1 := by rw [llBetaP_eq hβ]; ring

/-- For `0 < β` and `0 ≤ τ`, `llBetaP β τ` is strictly positive. -/
theorem llBetaP_pos {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) : 0 < llBetaP β τ := by
  rw [llBetaP_eq hβ.ne']; exact one_add_tau_add_tau_div_pos hβ hτ

/-- Lower beta shape parameter `q(β, τ) = (β * τ - τ + β) / β = 1 + τ - τ / β`. -/
def llBetaQ (β τ : ℝ) : ℝ := (β * τ - τ + β) / β
/-- Definitional unfolding of `llBetaQ`. -/
theorem llBetaQ_def (β τ : ℝ) : llBetaQ β τ = (β * τ - τ + β) / β := by rfl

/-- Expanded form `llBetaQ β τ = 1 + τ - τ / β` when `β ≠ 0`. -/
theorem llBetaQ_eq {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) : llBetaQ β τ = 1 + τ - τ / β := by
  rw [llBetaQ_def]; field_simp; ring

/-- Evaluation of `llBetaQ` at `τ = 0` for `β ≠ 0`. -/
theorem llBetaQ_zero {β : ℝ} (hβ : β ≠ 0) : llBetaQ β 0 = 1 := by rw [llBetaQ_eq hβ]; ring

/-- For `0 < β`, positivity `llBetaQ β τ > 0` is equivalent to `dpdMomentCondition β τ`. -/
theorem llBetaQ_pos_iff {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    0 < llBetaQ β τ ↔ dpdMomentCondition β τ := by rw [llBetaQ_eq hβ.ne', dpdMomentCondition_iff]

/-- Positivity of `llBetaQ β τ` under `0 < β` and `dpdMomentCondition β τ`. -/
theorem llBetaQ_pos {β τ : ℝ} (hβ : 0 < β) (hmom : dpdMomentCondition β τ) : 0 < llBetaQ β τ :=
  (llBetaQ_pos_iff hβ τ).mpr hmom

private lemma llBetaP_add_llBetaQ {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) :
    llBetaP β τ + llBetaQ β τ = 2 * (1 + τ) := by rw [llBetaP_eq hβ, llBetaQ_eq hβ]; ring

private lemma betaKernel_eq_tau_exponents {β τ t : ℝ} (hβ : 0 < β) :
    t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β) =
      t ^ (llBetaQ β τ - 1) * (1 - t) ^ (llBetaP β τ - 1) := by
  rw [llBetaQ_eq hβ.ne', llBetaP_eq hβ.ne']; ring_nf

private lemma rpow_add_one_sub_one {t a : ℝ} (ht : 0 < t) : t ^ (a + 1 - 1) = t * t ^ (a - 1) := by
  rw [show a + 1 - 1 = 1 + (a - 1) by ring, Real.rpow_add ht, Real.rpow_one]

private lemma rpow_add_two_sub_one {t a : ℝ} (ht : 0 < t) :
    t ^ (a + 2 - 1) = t ^ 2 * t ^ (a - 1) := by
  rw [show a + 2 - 1 = 2 + (a - 1) by ring, Real.rpow_add ht, ← Real.rpow_natCast t 2]; norm_num

private lemma mem_Ioi_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma digamma_two_eq : Real.digamma (2 : ℝ) = Real.digamma 1 + 1 := by
  have h := Real.digamma_apply_add_one (x := (1 : ℝ)) (mem_Ioi_of_pos one_pos)
  norm_num at h ⊢; linarith

private lemma digamma_three_eq : Real.digamma (3 : ℝ) = Real.digamma 1 + 3 / 2 := by
  have h := Real.digamma_apply_add_one (x := (2 : ℝ)) (mem_Ioi_of_pos two_pos)
  norm_num at h; linarith [digamma_two_eq]

private abbrev betaK (a b t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (b - 1)

private lemma integrableOn_and_integral_Ioi_of_llQuantile {α β τ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {g h : ℝ → ℝ} (hh_int : MeasureTheory.IntegrableOn h (Set.Ioo 0 1))
    (heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      g (llQuantile α β t) * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β) = c * h t) :
    MeasureTheory.IntegrableOn
        (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
          g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) =
        (β / α) ^ τ * (c * ∫ t in Set.Ioo (0 : ℝ) 1, h t) := by
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Ioi_mul_logLogisticPDFReal_rpow_iff hα hβ]
    refine MeasureTheory.IntegrableOn.congr_fun
      (by exact hh_int.const_mul ((β / α) ^ τ * c)) (fun t ht ↦ ?_) measurableSet_Ioo
    calc (β / α) ^ τ * c * h t = (β / α) ^ τ * (c * h t) := by ring
      _ = (β / α) ^ τ *
            (g (llQuantile α β t) * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β)) := by rw [heq t ht]
      _ = g (llQuantile α β t) *
            ((β / α) ^ τ * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β)) := by ring
  · rw [integral_Ioi_mul_logLogisticPDFReal_rpow hα hβ,
      setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul]

private lemma integral_comb3 {s : Set ℝ} {f1 f2 f3 : ℝ → ℝ}
    (h1 : MeasureTheory.IntegrableOn f1 s) (h2 : MeasureTheory.IntegrableOn f2 s)
    (h3 : MeasureTheory.IntegrableOn f3 s) (c1 c2 c3 : ℝ) :
    MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t + c2 * f2 t + c3 * f3 t) s ∧
      (∫ t in s, c1 * f1 t + c2 * f2 t + c3 * f3 t) =
        c1 * (∫ t in s, f1 t) + c2 * (∫ t in s, f2 t) + c3 * (∫ t in s, f3 t) := by
  have i1 : MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t) s := h1.const_mul c1
  have i2 : MeasureTheory.IntegrableOn (fun t ↦ c2 * f2 t) s := h2.const_mul c2
  have i3 : MeasureTheory.IntegrableOn (fun t ↦ c3 * f3 t) s := h3.const_mul c3
  have i12 : MeasureTheory.IntegrableOn (fun t ↦ c1 * f1 t + c2 * f2 t) s := i1.add i2
  exact ⟨i12.add i3, by rw [integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]⟩

private lemma integral_comb6 {s : Set ℝ} {f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (h1 : MeasureTheory.IntegrableOn f1 s) (h2 : MeasureTheory.IntegrableOn f2 s)
    (h3 : MeasureTheory.IntegrableOn f3 s) (h4 : MeasureTheory.IntegrableOn f4 s)
    (h5 : MeasureTheory.IntegrableOn f5 s) (h6 : MeasureTheory.IntegrableOn f6 s)
    (c1 c2 c3 c4 c5 c6 : ℝ) :
    MeasureTheory.IntegrableOn
        (fun t ↦ c1 * f1 t + c2 * f2 t + c3 * f3 t + c4 * f4 t + c5 * f5 t + c6 * f6 t) s ∧
      (∫ t in s, c1 * f1 t + c2 * f2 t + c3 * f3 t + c4 * f4 t + c5 * f5 t + c6 * f6 t) =
        c1 * (∫ t in s, f1 t) + c2 * (∫ t in s, f2 t) + c3 * (∫ t in s, f3 t) +
          c4 * (∫ t in s, f4 t) + c5 * (∫ t in s, f5 t) + c6 * (∫ t in s, f6 t) := by
  obtain ⟨h123, v123⟩ := integral_comb3 h1 h2 h3 c1 c2 c3
  obtain ⟨h456, v456⟩ := integral_comb3 h4 h5 h6 c4 c5 c6
  refine ⟨(h123.add h456).congr (ae_of_all _ fun t ↦ by rw [Pi.add_apply]; ring), ?_⟩
  rw [show (fun t ↦ c1 * f1 t + c2 * f2 t + c3 * f3 t + c4 * f4 t + c5 * f5 t + c6 * f6 t) =
    fun t ↦ (c1 * f1 t + c2 * f2 t + c3 * f3 t) + (c4 * f4 t + c5 * f5 t + c6 * f6 t) from
    funext fun _ ↦ by ring, integral_add h123 h456, v123, v456]; ring

private lemma logLogisticPDFReal_rpow_one_add_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) =
        (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ) (g := fun _ ↦ (1 : ℝ))
    (h := betaK (llBetaQ β τ) (llBetaP β τ)) (c := 1) hα hβ
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp)
    (fun t _ ↦ by rw [one_mul, one_mul, betaKernel_eq_tau_exponents hβ])
  refine ⟨by simpa using hspec.1, ?_⟩
  simpa [integral_rpow_mul_one_sub_rpow_Ioo hq hp, ProbabilityTheory.beta_comm] using hspec.2

/-- Integrability on `(0, ∞)` of `(logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integrableOn_logLogisticPDFReal_rpow_one_add {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (logLogisticPDFReal_rpow_one_add_spec hα hβ hτ hmom).1

/-- Value of `∫ x in Ioi 0, (logLogisticPDFReal α β x) ^ (1 + τ)` as a beta function. -/
theorem integral_logLogisticPDFReal_rpow_one_add {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    ∫ x in Set.Ioi (0 : ℝ), (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) =
      (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) :=
  (logLogisticPDFReal_rpow_one_add_spec hα hβ hτ hmom).2

/-- Explicit closed-form log-logistic empirical DPD objective $H_{n,\tau}(\alpha, \beta)$. -/
def llEmpiricalDPDObjective (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  if τ = 0 then
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (Real.log β + β * Real.log (X i / α) - 2 * Real.log (1 + (X i / α) ^ β) - Real.log (X i))
  else
    (1 / (n : ℝ)) * ∑ i : Fin n,
      ((1 + 1 / τ) * β ^ τ * α ^ (τ * β) * X i ^ (τ * (β - 1)) /
          (X i ^ β + α ^ β) ^ (2 * τ) -
        (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ)

/-- Definitional unfolding of `llEmpiricalDPDObjective`. -/
theorem llEmpiricalDPDObjective_def (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    llEmpiricalDPDObjective τ α β X =
      if τ = 0 then (1 / (n : ℝ)) * ∑ i : Fin n,
          (Real.log β + β * Real.log (X i / α) - 2 * Real.log (1 + (X i / α) ^ β) - Real.log (X i))
      else (1 / (n : ℝ)) * ∑ i : Fin n,
          ((1 + 1 / τ) * β ^ τ * α ^ (τ * β) * X i ^ (τ * (β - 1)) / (X i ^ β + α ^ β) ^ (2 * τ) -
            (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ) := by rfl
@[simp] theorem llEmpiricalDPDObjective_zero (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    llEmpiricalDPDObjective 0 α β X = (1 / (n : ℝ)) * ∑ i : Fin n,
      (Real.log β + β * Real.log (X i / α) - 2 * Real.log (1 + (X i / α) ^ β) - Real.log (X i)) :=
  by simp [llEmpiricalDPDObjective_def]
@[simp] theorem llEmpiricalDPDObjective_pos {τ : ℝ} (hτ : 0 < τ) (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    llEmpiricalDPDObjective τ α β X = (1 / (n : ℝ)) * ∑ i : Fin n,
      ((1 + 1 / τ) * β ^ τ * α ^ (τ * β) * X i ^ (τ * (β - 1)) / (X i ^ β + α ^ β) ^ (2 * τ) -
        (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ) := by
  simp [llEmpiricalDPDObjective_def, hτ.ne']

/-- Identification of `llEmpiricalDPDObjective` with `empiricalDPDObjective` for `0 < τ`. -/
theorem llEmpiricalDPDObjective_eq_empiricalDPDObjective {n : ℕ} (hn : 0 < n) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (hmom : dpdMomentCondition β τ)
    {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    llEmpiricalDPDObjective τ α β X =
      empiricalDPDObjective (volume.restrict (Set.Ioi 0))
        (fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2) τ X (α, β) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [llEmpiricalDPDObjective_pos hτ, empiricalDPDObjective_pos _ _ hτ,
    integral_logLogisticPDFReal_rpow_one_add hα hβ hτ.le hmom]
  have hterm : ∀ i : Fin n,
      (1 + 1 / τ) * β ^ τ * α ^ (τ * β) * X i ^ (τ * (β - 1)) / (X i ^ β + α ^ β) ^ (2 * τ) -
          (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ =
        (1 + 1 / τ) * (TauCeti.Probability.logLogisticPDFReal α β (X i)) ^ τ -
          ((β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) + 1 / τ) := by
    intro i; rw [logLogisticPDFReal_rpow_eq_paper hα hβ (hX i)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp; ring

/-- At `τ = 0`, `empiricalDPDObjective` equals the explicit log-likelihood sum. -/
theorem empiricalDPDObjective_zero_logLogistic {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    empiricalDPDObjective (volume.restrict (Set.Ioi 0))
        (fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2) 0 X (α, β) =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.log β + β * Real.log (X i / α) - 2 * Real.log (1 + (X i / α) ^ β) -
          Real.log (X i)) := by
  rw [empiricalDPDObjective_zero]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxa : 0 < X i / α := div_pos (hX i) hα
  have hpow : 0 < (X i / α) ^ (β - 1) := Real.rpow_pos_of_pos hxa (β - 1)
  have hden : 0 < (1 + (X i / α) ^ β) ^ 2 := sq_pos_of_pos (by positivity)
  rw [TauCeti.Probability.logLogisticPDFReal_of_pos hα hβ (hX i),
    Real.log_div (by positivity) hden.ne', Real.log_mul (div_pos hβ hα).ne' hpow.ne',
    Real.log_div hβ.ne' hα.ne', Real.log_rpow hxa, Real.log_pow,
    Real.log_div (hX i).ne' hα.ne']
  push_cast; ring

/-- At `τ = 0`, `llEmpiricalDPDObjective 0 α β X` agrees with `empiricalDPDObjective`. -/
theorem llEmpiricalDPDObjective_zero_eq_empiricalDPDObjective {n : ℕ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    llEmpiricalDPDObjective 0 α β X =
      empiricalDPDObjective (volume.restrict (Set.Ioi 0))
        (fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2) 0 X (α, β) := by
  rw [llEmpiricalDPDObjective_zero, empiricalDPDObjective_zero_logLogistic hα hβ hX]

/-! ### Explicit `ξ_τ(α, β)` vector, integral identifications, and erratum witness -/

/-- First coordinate $\xi_\tau(\alpha)$ of the score-moment vector $\xi_\tau(\alpha, \beta)$. -/
def xiAlpha (τ α β : ℝ) : ℝ :=
  (β / α) ^ (τ + 1) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) * (-τ / (β + τ * β))
/-- Definitional unfolding of `xiAlpha`. -/
theorem xiAlpha_def (τ α β : ℝ) : xiAlpha τ α β =
    (β / α) ^ (τ + 1) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
      (-τ / (β + τ * β)) := by rfl
@[simp] theorem xiAlpha_zero (α β : ℝ) : xiAlpha 0 α β = 0 := by simp [xiAlpha_def]

/-- Second coordinate $\xi_\tau(\beta)$ of the score-moment vector $\xi_\tau(\alpha, \beta)$. -/
def xiBeta (τ α β : ℝ) : ℝ :=
  (β ^ (τ - 1) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (τ / (1 + τ)) * (1 + (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) / β)
/-- Definitional unfolding of `xiBeta`. -/
theorem xiBeta_def (τ α β : ℝ) : xiBeta τ α β =
    (β ^ (τ - 1) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
      (τ / (1 + τ)) * (1 + (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) / β) := by rfl
@[simp] theorem xiBeta_zero (α β : ℝ) : xiBeta 0 α β = 0 := by simp [xiBeta_def]

/-- Score-moment vector $\xi_\tau(\alpha, \beta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def xiVec (τ α β : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[xiAlpha τ α β, xiBeta τ α β]
/-- Definitional unfolding of `xiVec`. -/
theorem xiVec_def (τ α β : ℝ) : xiVec τ α β = !₂[xiAlpha τ α β, xiBeta τ α β] := by rfl
@[simp] theorem xiVec_zero_apply (τ α β : ℝ) : xiVec τ α β 0 = xiAlpha τ α β := by rfl
@[simp] theorem xiVec_one_apply (τ α β : ℝ) : xiVec τ α β 1 = xiBeta τ α β := by rfl
@[simp] theorem xiVec_zero (α β : ℝ) : xiVec 0 α β = 0 := by ext i; fin_cases i <;> simp

private lemma logPdfDerivAlpha_mul_rpow_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ logPdfDerivAlpha α β x *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
          logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) =
        xiAlpha τ α β := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hint1 := integrableOn_rpow_mul_one_sub_rpow_Ioo (by linarith : 0 < llBetaQ β τ + 1) hp
  have hint2 := integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ) (g := logPdfDerivAlpha α β)
    (h := fun t ↦ 2 * betaK (llBetaQ β τ + 1) (llBetaP β τ) t -
      betaK (llBetaQ β τ) (llBetaP β τ) t)
    (c := β / α) hα hβ ((hint1.const_mul 2).sub hint2) (fun t ht ↦ by
      dsimp only [betaK]
      rw [logPdfDerivAlpha_llQuantile hα hβ ht, mul_assoc, betaKernel_eq_tau_exponents hβ,
        rpow_add_one_sub_one ht.1]
      ring)
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2, integral_sub (hint1.const_mul 2) hint2, integral_const_mul,
    integral_rpow_mul_one_sub_rpow_Ioo (by linarith : 0 < llBetaQ β τ + 1) hp,
    integral_rpow_mul_one_sub_rpow_Ioo hq hp,
    ProbabilityTheory.beta_add_one_left hq.ne' (by linarith),
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ), xiAlpha_def]
  have hba : (β / α) ^ τ * (β / α) = (β / α) ^ (τ + 1) :=
    (Real.rpow_add_one (div_pos hβ hα).ne' τ).symm
  have hadd : llBetaQ β τ + llBetaP β τ = 2 * (1 + τ) := by
    rw [add_comm]; exact llBetaP_add_llBetaQ hβ.ne' τ
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hβτ : β + τ * β ≠ 0 := by nlinarith
  have hβne : β ≠ 0 := hβ.ne'
  rw [← mul_assoc, hba, hadd, llBetaQ_def]; field_simp; ring

/-- Integrability on `(0, ∞)` of `logPdfDerivAlpha α β x * (logLogisticPDFReal α β x) ^ (1 + τ)`.
-/
theorem integrableOn_logPdfDerivAlpha_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ logPdfDerivAlpha α β x *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (logPdfDerivAlpha_mul_rpow_spec hα hβ hτ hmom).1

/-- Integral evaluation of `logPdfDerivAlpha α β x * (logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integral_logPdfDerivAlpha_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    ∫ x in Set.Ioi (0 : ℝ),
        logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) =
      xiAlpha τ α β :=
  (logPdfDerivAlpha_mul_rpow_spec hα hβ hτ hmom).2

private lemma logPdfDerivBeta_mul_rpow_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ logPdfDerivBeta α β x *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
          logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) =
        xiBeta τ α β := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  obtain ⟨hf_int, hf_val⟩ := integral_comb3
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp)
    (integrableOn_log_ratio_mul_betaKernel hq hp)
    (integrableOn_log_ratio_mul_betaKernel (by linarith : 0 < llBetaQ β τ + 1) hp) 1 1 (-2)
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ) (g := logPdfDerivBeta α β)
    (c := β⁻¹) hα hβ hf_int (fun t ht ↦ by
      rw [logPdfDerivBeta_llQuantile hα hβ ht, mul_assoc, betaKernel_eq_tau_exponents hβ,
        rpow_add_one_sub_one ht.1]
      ring)
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2, hf_val, integral_rpow_mul_one_sub_rpow_Ioo hq hp,
    integral_log_ratio_mul_betaKernel hq hp,
    integral_log_ratio_mul_betaKernel (by linarith : 0 < llBetaQ β τ + 1) hp,
    ProbabilityTheory.beta_add_one_left hq.ne' (by linarith),
    Real.digamma_apply_add_one (mem_Ioi_of_pos hq),
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ), xiBeta_def]
  have hpow : (β / α) ^ τ * β⁻¹ = β ^ (τ - 1) / α ^ τ := by
    rw [Real.div_rpow hβ.le hα.le, Real.rpow_sub_one hβ.ne']; ring
  have hadd : llBetaQ β τ + llBetaP β τ = 2 * (1 + τ) := by
    rw [add_comm]; exact llBetaP_add_llBetaQ hβ.ne' τ
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hβne : β ≠ 0 := hβ.ne'; have hqne : llBetaQ β τ ≠ 0 := hq.ne'
  rw [← mul_assoc, hpow, hadd]
  calc
    β ^ (τ - 1) / α ^ τ *
        (1 * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
          1 * (ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
            (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ))) +
          -2 * (llBetaQ β τ / (2 * (1 + τ)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
            (Real.digamma (llBetaQ β τ) + 1 / llBetaQ β τ - Real.digamma (llBetaP β τ))))
      = β ^ (τ - 1) / α ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (1 - 1 / (1 + τ) + (1 - llBetaQ β τ / (1 + τ)) *
            (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ))) := by field_simp; ring
    _ = β ^ (τ - 1) / α ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (τ / (1 + τ)) * (1 + (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) / β) := by
        rw [llBetaQ_def]; field_simp; ring

/-- Integrability on `(0, ∞)` of `logPdfDerivBeta α β x * (logLogisticPDFReal α β x) ^ (1 + τ)`.
-/
theorem integrableOn_logPdfDerivBeta_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ logPdfDerivBeta α β x *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (logPdfDerivBeta_mul_rpow_spec hα hβ hτ hmom).1

/-- Integral evaluation of `logPdfDerivBeta α β x * (logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integral_logPdfDerivBeta_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    ∫ x in Set.Ioi (0 : ℝ),
        logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) =
      xiBeta τ α β :=
  (logPdfDerivBeta_mul_rpow_spec hα hβ hτ hmom).2

/-- Literal formula for $\xi_\tau(\beta)$ printed in eq. `\ref{xifunc}` item (ii) of
`TestWaldLL.tex`. -/
def xiBetaPaper (τ α β : ℝ) : ℝ :=
  (β ^ (τ - 1) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (1 + Real.digamma (llBetaQ β τ) +
      ((τ * β + β - τ) / (β * (2 * τ + 2))) * Real.digamma ((τ * β + 2 * β - τ) / β) +
      ((3 * τ * β + 3 * β - τ) / (2 * τ * β + 2 * β)) * Real.digamma (llBetaP β τ))

/-- Definitional unfolding of `xiBetaPaper`. -/
theorem xiBetaPaper_def (τ α β : ℝ) : xiBetaPaper τ α β =
    (β ^ (τ - 1) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
      (1 + Real.digamma (llBetaQ β τ) +
        ((τ * β + β - τ) / (β * (2 * τ + 2))) * Real.digamma ((τ * β + 2 * β - τ) / β) +
        ((3 * τ * β + 3 * β - τ) / (2 * τ * β + 2 * β)) * Real.digamma (llBetaP β τ)) := by
  rfl

/-- Witness at `(τ, α, β) = (1, 1, 2)` showing `xiBetaPaper 1 1 2 ≠ xiBeta 1 1 2`. -/
theorem xiBetaPaper_ne_xiBeta_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) ≤ 1 ∧ dpdMomentCondition 2 1 ∧
      xiBetaPaper 1 1 2 ≠ xiBeta 1 1 2 := by
  refine ⟨one_pos, two_pos, zero_le_one, by rw [dpdMomentCondition_iff]; norm_num, ?_⟩
  have hp : llBetaP 2 1 = 5 / 2 := by rw [llBetaP_def]; norm_num
  have hq : llBetaQ 2 1 = 3 / 2 := by rw [llBetaQ_def]; norm_num
  have hdig52 : Real.digamma (5 / 2 : ℝ) = Real.digamma (3 / 2 : ℝ) + 2 / 3 := by
    have h := Real.digamma_apply_add_one (x := (3 / 2 : ℝ)) (mem_Ioi_of_pos (by norm_num))
    norm_num at h ⊢; linarith
  have hdig32 : Real.digamma (3 / 2 : ℝ) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have h1 := Real.digamma_apply_add_one (x := (1 / 2 : ℝ)) (mem_Ioi_of_pos (by norm_num))
    have h2 : (Real.digamma (1 / 2 : ℝ) : ℂ) = Complex.digamma ((1 / 2 : ℝ) : ℂ) :=
      Complex.digamma_ofReal.symm
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, Complex.digamma_one_half] at h2
    have h3 : Real.digamma (1 / 2 : ℝ) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
      apply Complex.ofReal_injective
      rw [h2]; push_cast; rw [Complex.ofReal_log (by norm_num)]; norm_num
    norm_num at h1 ⊢; linarith
  have hbeta : ProbabilityTheory.beta (5 / 2 : ℝ) (3 / 2 : ℝ) = Real.pi / 16 := by
    have h := ProbabilityTheory.beta_add_one_left (a := (3 / 2 : ℝ)) (b := (3 / 2 : ℝ))
      (by norm_num) (by norm_num)
    norm_num at h; rw [h]; ring
  have hxi : xiBeta 1 1 2 = Real.pi / 48 := by
    rw [xiBeta_def, hp, hq, hbeta, hdig52]; norm_num; ring
  have hpaper : xiBetaPaper 1 1 2 =
      (Real.pi / 16) * (23 / 3 - 11 / 2 * Real.log 2 - 11 / 4 * Real.eulerMascheroniConstant) := by
    rw [xiBetaPaper_def, hp, hq, show (1 * (2 : ℝ) + 2 * 2 - 1) / 2 = 5 / 2 by norm_num,
      hbeta, hdig52, hdig32]; norm_num; ring
  have hlog2 := Real.log_two_lt_d9
  have hgamma := Real.eulerMascheroniConstant_lt_two_thirds
  have hpi : 0 < Real.pi / 16 := div_pos Real.pi_pos (by norm_num)
  exact (show xiBeta 1 1 2 < xiBetaPaper 1 1 2 by rw [hxi, hpaper]; nlinarith).ne'

/-- Elementary witness at `(τ, α, β) = (1, 1, 1)` showing `xiBetaPaper 1 1 1 ≠ xiBeta 1 1 1`. -/
theorem xiBetaPaper_ne_xiBeta_at_one :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ dpdMomentCondition 1 1 ∧
      xiBetaPaper 1 1 1 ≠ xiBeta 1 1 1 := by
  refine ⟨one_pos, one_pos, zero_le_one, by rw [dpdMomentCondition_iff]; norm_num, ?_⟩
  have hp : llBetaP 1 1 = 3 := by rw [llBetaP_def]; norm_num
  have hq : llBetaQ 1 1 = 1 := by rw [llBetaQ_def]; norm_num
  have hbeta : ProbabilityTheory.beta (3 : ℝ) 1 = 1 / 3 := by simp
  have hge1 : -1 ≤ Real.digamma 1 := by
    have h := (Real.digamma_le_log_le zero_lt_one).2; norm_num at h; linarith [digamma_two_eq]
  have hxi : xiBeta 1 1 1 = -1 / 12 := by
    rw [xiBeta_def, hp, hq, hbeta, digamma_three_eq]; norm_num
  have hpaper : xiBetaPaper 1 1 1 = (25 / 8 + 5 / 2 * Real.digamma 1) / 3 := by
    rw [xiBetaPaper_def, hp, hq, show (1 * (1 : ℝ) + 2 * 1 - 1) / 1 = 2 by norm_num,
      hbeta, digamma_two_eq, digamma_three_eq]; norm_num; ring
  exact (show xiBeta 1 1 1 < xiBetaPaper 1 1 1 by rw [hxi, hpaper]; linarith).ne'

/-! ### Explicit `J_τ`, `K_τ`, and `Σ_τ` matrices -/

/-- `(1, 1)` entry $J_\tau^{11}(\alpha, \beta)$ of $J_\tau(\alpha, \beta)$. -/
def J11 (τ α β : ℝ) : ℝ :=
  (β / α) ^ (τ + 2) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (2 * ((β * τ + τ + β) * (-τ * β - β + τ)) / (β ^ 2 * (τ + 1) * (2 * τ + 3)) + 1)
/-- Definitional unfolding of `J11`. -/
theorem J11_def (τ α β : ℝ) : J11 τ α β =
    (β / α) ^ (τ + 2) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
      (2 * ((β * τ + τ + β) * (-τ * β - β + τ)) / (β ^ 2 * (τ + 1) * (2 * τ + 3)) + 1) := by rfl

/-- First summand $N_1$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N1 (τ α β : ℝ) : ℝ :=
  (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ)
/-- Definitional unfolding of `N1`. -/
theorem N1_def (τ α β : ℝ) : N1 τ α β =
    (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by rfl

/-- Second summand $N_2$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N2 (τ α β : ℝ) : ℝ :=
  2 * (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ))
/-- Definitional unfolding of `N2`. -/
theorem N2_def (τ α β : ℝ) : N2 τ α β = 2 * (β ^ (τ - 2) / α ^ τ) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) := by rfl

/-- Third summand $N_3$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N3 (τ α β : ℝ) : ℝ :=
  -4 * (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ))
/-- Definitional unfolding of `N3`. -/
theorem N3_def (τ α β : ℝ) : N3 τ α β = -4 * (β ^ (τ - 2) / α ^ τ) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ)) := by rfl

/-- Fourth summand $N_4$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N4 (τ α β : ℝ) : ℝ :=
  (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    ((Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ) + Real.polygamma 1 (llBetaP β τ))
/-- Definitional unfolding of `N4`. -/
theorem N4_def (τ α β : ℝ) : N4 τ α β = (β ^ (τ - 2) / α ^ τ) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    ((Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ) + Real.polygamma 1 (llBetaP β τ)) := by rfl

/-- Fifth summand $N_5$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N5 (τ α β : ℝ) : ℝ :=
  -4 * (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    ((Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ + 1) + Real.polygamma 1 (llBetaP β τ))
/-- Definitional unfolding of `N5`. -/
theorem N5_def (τ α β : ℝ) : N5 τ α β = -4 * (β ^ (τ - 2) / α ^ τ) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    ((Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ + 1) + Real.polygamma 1 (llBetaP β τ)) := by rfl

/-- Sixth summand $N_6$ of $J_\tau^{22}(\alpha, \beta)$. -/
def N6 (τ α β : ℝ) : ℝ :=
  4 * (β ^ (τ - 2) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 2) *
    ((Real.digamma (llBetaQ β τ + 2) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ + 2) + Real.polygamma 1 (llBetaP β τ))
/-- Definitional unfolding of `N6`. -/
theorem N6_def (τ α β : ℝ) : N6 τ α β = 4 * (β ^ (τ - 2) / α ^ τ) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 2) *
    ((Real.digamma (llBetaQ β τ + 2) - Real.digamma (llBetaP β τ)) ^ 2 +
      Real.polygamma 1 (llBetaQ β τ + 2) + Real.polygamma 1 (llBetaP β τ)) := by rfl

/-- `(2, 2)` entry $J_\tau^{22}(\alpha, \beta) = N_1 + N_2 + N_3 + N_4 + N_5 + N_6$. -/
def J22 (τ α β : ℝ) : ℝ := N1 τ α β + N2 τ α β + N3 τ α β + N4 τ α β + N5 τ α β + N6 τ α β
/-- Definitional unfolding of `J22`. -/
theorem J22_def (τ α β : ℝ) :
    J22 τ α β = N1 τ α β + N2 τ α β + N3 τ α β + N4 τ α β + N5 τ α β + N6 τ α β := by rfl

/-- First summand $B_1$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B1 (τ α β : ℝ) : ℝ :=
  (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ)
/-- Definitional unfolding of `B1`. -/
theorem B1_def (τ α β : ℝ) : B1 τ α β =
    (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by rfl

/-- Second summand $B_2$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B2 (τ α β : ℝ) : ℝ :=
  (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ))
/-- Definitional unfolding of `B2`. -/
theorem B2_def (τ α β : ℝ) : B2 τ α β = (β ^ τ / α ^ (τ + 1)) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) := by rfl

/-- Third summand $B_3$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B3 (τ α β : ℝ) : ℝ :=
  -2 * (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ))
/-- Definitional unfolding of `B3`. -/
theorem B3_def (τ α β : ℝ) : B3 τ α β = -2 * (β ^ τ / α ^ (τ + 1)) *
    ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ)) := by rfl

/-- Fourth summand $B_4$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B4 (τ α β : ℝ) : ℝ :=
  -2 * (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ)
/-- Definitional unfolding of `B4`. -/
theorem B4_def (τ α β : ℝ) : B4 τ α β = -2 * (β ^ τ / α ^ (τ + 1)) *
    ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ) := by rfl

/-- Fifth summand $B_5$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B5 (τ α β : ℝ) : ℝ :=
  -2 * (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ + 1))
/-- Definitional unfolding of `B5`. -/
theorem B5_def (τ α β : ℝ) : B5 τ α β = -2 * (β ^ τ / α ^ (τ + 1)) *
    ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ) *
    (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ + 1)) := by rfl

/-- Sixth summand $B_6$ of $J_\tau^{12}(\alpha, \beta)$. -/
def B6 (τ α β : ℝ) : ℝ :=
  4 * (β ^ τ / α ^ (τ + 1)) * ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ + 1))
/-- Definitional unfolding of `B6`. -/
theorem B6_def (τ α β : ℝ) : B6 τ α β = 4 * (β ^ τ / α ^ (τ + 1)) *
    ProbabilityTheory.beta (llBetaP β τ + 1) (llBetaQ β τ + 1) *
    (Real.digamma (llBetaQ β τ + 1) - Real.digamma (llBetaP β τ + 1)) := by rfl

/-- Off-diagonal entry $J_\tau^{12}(\alpha, \beta) = B_1 + B_2 + B_3 + B_4 + B_5 + B_6$. -/
def J12 (τ α β : ℝ) : ℝ := B1 τ α β + B2 τ α β + B3 τ α β + B4 τ α β + B5 τ α β + B6 τ α β
/-- Definitional unfolding of `J12`. -/
theorem J12_def (τ α β : ℝ) :
    J12 τ α β = B1 τ α β + B2 τ α β + B3 τ α β + B4 τ α β + B5 τ α β + B6 τ α β := by rfl

/-- Explicit $2 \times 2$ information matrix $J_\tau(\alpha, \beta)$. -/
def JMat (τ α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![J11 τ α β, J12 τ α β], ![J12 τ α β, J22 τ α β]]
/-- Definitional unfolding of `JMat`. -/
theorem JMat_def (τ α β : ℝ) :
    JMat τ α β = Matrix.of ![![J11 τ α β, J12 τ α β], ![J12 τ α β, J22 τ α β]] := by rfl
@[simp] theorem JMat_zero_zero (τ α β : ℝ) : JMat τ α β 0 0 = J11 τ α β := by rfl
@[simp] theorem JMat_zero_one (τ α β : ℝ) : JMat τ α β 0 1 = J12 τ α β := by rfl
@[simp] theorem JMat_one_zero (τ α β : ℝ) : JMat τ α β 1 0 = J12 τ α β := by rfl
@[simp] theorem JMat_one_one (τ α β : ℝ) : JMat τ α β 1 1 = J22 τ α β := by rfl

/-- `(1, 1)` entry $K_\tau^{11} = J_{2\tau}^{11} - \xi_\tau(\alpha)^2$. -/
def K11 (τ α β : ℝ) : ℝ := J11 (2 * τ) α β - xiAlpha τ α β * xiAlpha τ α β
/-- Definitional unfolding of `K11`. -/
theorem K11_def (τ α β : ℝ) :
    K11 τ α β = J11 (2 * τ) α β - xiAlpha τ α β * xiAlpha τ α β := by rfl

/-- Off-diagonal entry $K_\tau^{12} = J_{2\tau}^{12} - \xi_\tau(\alpha)\xi_\tau(\beta)$. -/
def K12 (τ α β : ℝ) : ℝ := J12 (2 * τ) α β - xiAlpha τ α β * xiBeta τ α β
/-- Definitional unfolding of `K12`. -/
theorem K12_def (τ α β : ℝ) :
    K12 τ α β = J12 (2 * τ) α β - xiAlpha τ α β * xiBeta τ α β := by rfl

/-- `(2, 2)` entry $K_\tau^{22} = J_{2\tau}^{22} - \xi_\tau(\beta)^2$. -/
def K22 (τ α β : ℝ) : ℝ := J22 (2 * τ) α β - xiBeta τ α β * xiBeta τ α β
/-- Definitional unfolding of `K22`. -/
theorem K22_def (τ α β : ℝ) :
    K22 τ α β = J22 (2 * τ) α β - xiBeta τ α β * xiBeta τ α β := by rfl

/-- Matrix $K_\tau(\alpha, \beta) = J_{2\tau}(\alpha, \beta) - \xi_\tau\xi_\tau^T$. -/
def KMat (τ α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  JMat (2 * τ) α β - Matrix.of
    ![![xiAlpha τ α β * xiAlpha τ α β, xiAlpha τ α β * xiBeta τ α β],
      ![xiBeta τ α β * xiAlpha τ α β, xiBeta τ α β * xiBeta τ α β]]
/-- Definitional unfolding of `KMat`. -/
theorem KMat_def (τ α β : ℝ) : KMat τ α β = JMat (2 * τ) α β - Matrix.of
    ![![xiAlpha τ α β * xiAlpha τ α β, xiAlpha τ α β * xiBeta τ α β],
      ![xiBeta τ α β * xiAlpha τ α β, xiBeta τ α β * xiBeta τ α β]] := by rfl

/-- Explicit entry matrix form of `KMat τ α β`. -/
theorem KMat_eq_of (τ α β : ℝ) :
    KMat τ α β = Matrix.of ![![K11 τ α β, K12 τ α β], ![K12 τ α β, K22 τ α β]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [KMat_def, K11_def, K12_def, K22_def, mul_comm]
@[simp] theorem KMat_zero_zero (τ α β : ℝ) : KMat τ α β 0 0 = K11 τ α β := by rw [KMat_eq_of]; rfl
@[simp] theorem KMat_zero_one (τ α β : ℝ) : KMat τ α β 0 1 = K12 τ α β := by rw [KMat_eq_of]; rfl
@[simp] theorem KMat_one_zero (τ α β : ℝ) : KMat τ α β 1 0 = K12 τ α β := by rw [KMat_eq_of]; rfl
@[simp] theorem KMat_one_one (τ α β : ℝ) : KMat τ α β 1 1 = K22 τ α β := by rw [KMat_eq_of]; rfl

/-- Asymptotic covariance matrix $\Sigma_\tau = J_\tau^{-1} K_\tau J_\tau^{-1}$. -/
def sigmaMat (τ α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (JMat τ α β)⁻¹ * KMat τ α β * (JMat τ α β)⁻¹
/-- Definitional unfolding of `sigmaMat`. -/
theorem sigmaMat_def (τ α β : ℝ) :
    sigmaMat τ α β = (JMat τ α β)⁻¹ * KMat τ α β * (JMat τ α β)⁻¹ := by rfl

/-! ### Integral identifications for `J_τ(α, β)` -/

private lemma sq_logPdfDerivAlpha_mul_rpow_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ (logPdfDerivAlpha α β x) ^ 2 *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      J11 τ α β = ∫ x in Set.Ioi (0 : ℝ),
        (logPdfDerivAlpha α β x) ^ 2 *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hint1 := integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp
  have hint2 := integrableOn_rpow_mul_one_sub_rpow_Ioo
    (by linarith : 0 < llBetaQ β τ + 1) (by linarith : 0 < llBetaP β τ + 1)
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ)
    (g := fun x ↦ (logPdfDerivAlpha α β x) ^ 2)
    (h := fun t ↦ betaK (llBetaQ β τ) (llBetaP β τ) t -
      4 * betaK (llBetaQ β τ + 1) (llBetaP β τ + 1) t)
    (c := (β / α) ^ 2) hα hβ (hint1.sub (hint2.const_mul 4)) (fun t ht ↦ by
      dsimp only [betaK]
      rw [logPdfDerivAlpha_llQuantile hα hβ ht, mul_assoc, betaKernel_eq_tau_exponents hβ,
        rpow_add_one_sub_one ht.1, rpow_add_one_sub_one (sub_pos.mpr ht.2)]
      ring)
  refine ⟨hspec.1, ?_⟩
  symm
  rw [hspec.2, integral_sub hint1 (hint2.const_mul 4), integral_const_mul,
    integral_rpow_mul_one_sub_rpow_Ioo hq hp,
    integral_rpow_mul_one_sub_rpow_Ioo
      (by linarith : 0 < llBetaQ β τ + 1) (by linarith : 0 < llBetaP β τ + 1),
    beta_add_one_add_one (llBetaQ β τ) (llBetaP β τ) hq hp,
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ), J11_def]
  have hba : (β / α) ^ τ * (β / α) ^ 2 = (β / α) ^ (τ + 2) := by
    rw [← Real.rpow_natCast (β / α) 2, ← Real.rpow_add (div_pos hβ hα)]; norm_num
  have hadd : llBetaQ β τ + llBetaP β τ = 2 * (1 + τ) := by
    rw [add_comm]; exact llBetaP_add_llBetaQ hβ.ne' τ
  have hβne : β ≠ 0 := hβ.ne'; have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have h2τ3 : 2 * τ + 3 ≠ 0 := by linarith
  rw [← mul_assoc, hba, hadd, llBetaP_def, llBetaQ_def]; field_simp; ring

/-- Integrability of `(logPdfDerivAlpha α β x) ^ 2 * (logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integrableOn_sq_logPdfDerivAlpha_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (logPdfDerivAlpha α β x) ^ 2 *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (sq_logPdfDerivAlpha_mul_rpow_spec hα hβ hτ hmom).1

/-- Integral identification of `J11 τ α β`. -/
theorem J11_eq_integral {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    J11 τ α β = ∫ x in Set.Ioi (0 : ℝ),
      (logPdfDerivAlpha α β x) ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) :=
  (sq_logPdfDerivAlpha_mul_rpow_spec hα hβ hτ hmom).2

private lemma sq_logPdfDerivBeta_mul_rpow_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ (logPdfDerivBeta α β x) ^ 2 *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      J22 τ α β = ∫ x in Set.Ioi (0 : ℝ),
        (logPdfDerivBeta α β x) ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hq1 : 0 < llBetaQ β τ + 1 := by linarith
  have hq2 : 0 < llBetaQ β τ + 2 := by linarith
  obtain ⟨hf_int, hf_val⟩ := integral_comb6
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp)
    (integrableOn_log_ratio_mul_betaKernel hq hp) (integrableOn_log_ratio_mul_betaKernel hq1 hp)
    (integrableOn_sq_log_ratio_mul_betaKernel hq hp)
    (integrableOn_sq_log_ratio_mul_betaKernel hq1 hp)
    (integrableOn_sq_log_ratio_mul_betaKernel hq2 hp) 1 2 (-4) 1 (-4) 4
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ)
    (g := fun x ↦ (logPdfDerivBeta α β x) ^ 2) (c := (β⁻¹) ^ 2) hα hβ hf_int (fun t ht ↦ by
      rw [logPdfDerivBeta_llQuantile hα hβ ht, mul_assoc, betaKernel_eq_tau_exponents hβ,
        rpow_add_one_sub_one ht.1, rpow_add_two_sub_one ht.1]
      ring)
  refine ⟨hspec.1, ?_⟩
  symm
  rw [hspec.2, hf_val, integral_rpow_mul_one_sub_rpow_Ioo hq hp,
    integral_log_ratio_mul_betaKernel hq hp, integral_log_ratio_mul_betaKernel hq1 hp,
    integral_sq_log_ratio_mul_betaKernel hq hp, integral_sq_log_ratio_mul_betaKernel hq1 hp,
    integral_sq_log_ratio_mul_betaKernel hq2 hp,
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ),
    ProbabilityTheory.beta_comm (llBetaQ β τ + 1) (llBetaP β τ),
    ProbabilityTheory.beta_comm (llBetaQ β τ + 2) (llBetaP β τ),
    J22_def, N1_def, N2_def, N3_def, N4_def, N5_def, N6_def]
  have hpow : (β / α) ^ τ * (β⁻¹) ^ 2 = β ^ (τ - 2) / α ^ τ := by
    rw [Real.div_rpow hβ.le hα.le, Real.rpow_sub hβ τ 2, Real.rpow_two]; ring
  rw [← mul_assoc, hpow]; ring

/-- Integrability of `(logPdfDerivBeta α β x) ^ 2 * (logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integrableOn_sq_logPdfDerivBeta_mul_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (logPdfDerivBeta α β x) ^ 2 *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (sq_logPdfDerivBeta_mul_rpow_spec hα hβ hτ hmom).1

/-- Integral identification of `J22 τ α β`. -/
theorem J22_eq_integral {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    J22 τ α β = ∫ x in Set.Ioi (0 : ℝ),
      (logPdfDerivBeta α β x) ^ 2 * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) :=
  (sq_logPdfDerivBeta_mul_rpow_spec hα hβ hτ hmom).2

private lemma logPdfDerivAlpha_mul_Beta_mul_rpow_spec {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ∧
      J12 τ α β = ∫ x in Set.Ioi (0 : ℝ),
        logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
          (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hp1 : 0 < llBetaP β τ + 1 := by linarith
  have hq1 : 0 < llBetaQ β τ + 1 := by linarith
  obtain ⟨hf_int, hf_val⟩ := integral_comb6
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp)
    (integrableOn_log_ratio_mul_betaKernel hq hp) (integrableOn_log_ratio_mul_betaKernel hq1 hp)
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hq hp1)
    (integrableOn_log_ratio_mul_betaKernel hq hp1)
    (integrableOn_log_ratio_mul_betaKernel hq1 hp1) 1 1 (-2) (-2) (-2) 4
  have hspec := integrableOn_and_integral_Ioi_of_llQuantile (τ := τ)
    (g := fun x ↦ logPdfDerivAlpha α β x * logPdfDerivBeta α β x)
    (c := (β / α) * β⁻¹) hα hβ hf_int (fun t ht ↦ by
      rw [logPdfDerivAlpha_llQuantile hα hβ ht, logPdfDerivBeta_llQuantile hα hβ ht,
        mul_assoc _ _ ((1 - t) ^ (τ + τ / β)), betaKernel_eq_tau_exponents hβ,
        rpow_add_one_sub_one ht.1, rpow_add_one_sub_one (sub_pos.mpr ht.2)]
      ring)
  refine ⟨hspec.1, ?_⟩
  symm
  rw [hspec.2, hf_val, integral_rpow_mul_one_sub_rpow_Ioo hq hp,
    integral_log_ratio_mul_betaKernel hq hp, integral_log_ratio_mul_betaKernel hq1 hp,
    integral_rpow_mul_one_sub_rpow_Ioo hq hp1, integral_log_ratio_mul_betaKernel hq hp1,
    integral_log_ratio_mul_betaKernel hq1 hp1,
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ),
    ProbabilityTheory.beta_comm (llBetaQ β τ + 1) (llBetaP β τ),
    ProbabilityTheory.beta_comm (llBetaQ β τ) (llBetaP β τ + 1),
    ProbabilityTheory.beta_comm (llBetaQ β τ + 1) (llBetaP β τ + 1),
    J12_def, B1_def, B2_def, B3_def, B4_def, B5_def, B6_def]
  have hpow : (β / α) ^ τ * (β / α * β⁻¹) = β ^ τ / α ^ (τ + 1) := by
    rw [Real.div_rpow hβ.le hα.le, Real.rpow_add_one hα.ne']
    have hαne : α ≠ 0 := hα.ne'; have hβne : β ≠ 0 := hβ.ne'; field_simp
  rw [← mul_assoc, hpow]; ring

/-- Integrability of `logPdfDerivAlpha α β x * logPdfDerivBeta α β x * f(x) ^ (1 + τ)`. -/
theorem integrableOn_logPdfDerivAlpha_mul_logPdfDerivBeta_mul_rpow {α β τ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) :=
  (logPdfDerivAlpha_mul_Beta_mul_rpow_spec hα hβ hτ hmom).1

/-- Integral identification of `J12 τ α β`. -/
theorem J12_eq_integral {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    J12 τ α β = ∫ x in Set.Ioi (0 : ℝ),
      logPdfDerivAlpha α β x * logPdfDerivBeta α β x *
        (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) :=
  (logPdfDerivAlpha_mul_Beta_mul_rpow_spec hα hβ hτ hmom).2

end Papers.arxiv_2503_14447

end
