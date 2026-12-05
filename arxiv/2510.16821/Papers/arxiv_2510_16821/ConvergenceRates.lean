module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Plato, Bernd Hofmann, "Sparse
   variational regularization with oversmoothing penalty term in the scale of sequence spaces
   *", arXiv:2510.16821, https://arxiv.org/abs/2510.16821, DOI:
   https://doi.org/10.1088/1361-6420/ae57d4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_16821.Defs

/-!
# Hard Thresholding, Tikhonov Functional Estimates, and A Priori Convergence Rates

This module establishes the hard-thresholding inequalities, auxiliary-element approximation and
stability bounds, oversmoothing Tikhonov functional estimates, and quantitative as well as
asymptotic convergence rates along the real sequence-space scale `ℓ_s(ℕ, ℝ)` (`0 ≤ s < ∞`),
proved under standard Lean axioms in `namespace Papers.arxiv_2510_16821`.

## Main declarations

* **Hard thresholding**: `norm_hardThreshold_sub_rpow_le`, `powerGauge_hardThreshold_le`,
  `hardThreshold_jackson_bernstein`.
* **Auxiliary element estimates**: `norm_auxElement_sub_rpow_le`, `powerGauge_auxElement_le`,
  `auxElement_estimates`.
* **Tikhonov functional & weak-error bounds**: `exists_tikhonovFunctional_minimizer_le`,
  `exists_minimizer_weak_error_and_powerGauge_le`.
* **A priori convergence & conditional stability rates**:
  `exists_apriori_convergence_rates_of_le`, `exists_apriori_convergence_rates`,
  `apriori_convergence_rates_isBigO_of_le`, `apriori_convergence_rates_isBigO`,
  `apriori_convergence_rates_isBigO_of_forall`.
* **Linear convergence, penalty independence, sparsity & non-oversmoothing specializations**:
  `apriori_linear_convergence_sparse_isBigO`, `apriori_linear_convergence_wellPosed_isBigO`,
  `apriori_convergence_rate_penalty_independent_isBigO`, `apriori_norm_zero_isBigO`,
  `apriori_norm_ofReal_zero_isBigO`, `aprioriAlpha_self`,
  `exists_nonOversmoothing_convergence_rates`, `nonOversmoothing_convergence_rates_isBigO`.

## Source correspondence

* `arXiv:2510.16821` (`main.tex`, Section 4
  `\label{apriori_parameter_choice}`):
  - Proposition 8: `norm_hardThreshold_sub_rpow_le`,
    `powerGauge_hardThreshold_le`, `hardThreshold_jackson_bernstein`.
  - Equation: `norm_auxElement_sub_rpow_le`,
    `powerGauge_auxElement_le`, `auxElement_estimates`.
  - Proposition 9: `exists_tikhonovFunctional_minimizer_le`.
  - Corollary 10: `exists_minimizer_weak_error_and_powerGauge_le`.
  - Theorem 7: `exists_apriori_convergence_rates_of_le`,
    `exists_apriori_convergence_rates`, `apriori_convergence_rates_isBigO_of_le`,
    `apriori_convergence_rates_isBigO`, `apriori_convergence_rates_isBigO_of_forall`.
  - Remark 2: `apriori_linear_convergence_sparse_isBigO`,
    `apriori_linear_convergence_wellPosed_isBigO`,
    `apriori_convergence_rate_penalty_independent_isBigO`, `apriori_norm_zero_isBigO`,
    `apriori_norm_ofReal_zero_isBigO`.
  - Remark 3: `aprioriAlpha_self`, `exists_nonOversmoothing_convergence_rates`,
    `nonOversmoothing_convergence_rates_isBigO`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_16821

open Asymptotics Filter Set Topology SequenceSpace
open scoped ENNReal NNReal lp

/-! ### Internal Real-Power and Asymptotic Helpers -/

private lemma rpow_add_le_two_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ (2 : ℝ) ^ s * (a ^ s + b ^ s) := by
  rcases le_total a b with hab | hba
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hs).trans <|
      (Real.mul_rpow zero_le_two hb).trans_le <|
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha s)) (by positivity)
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hs).trans <|
      (Real.mul_rpow zero_le_two ha).trans_le <|
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb s)) (by positivity)

private lemma le_rpow_one_div_of_rpow_le {x y τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ)
    (h : x ^ τ ≤ y) : x ≤ y ^ (1 / τ) := by
  calc x = (x ^ τ) ^ (1 / τ) := by rw [← Real.rpow_mul hx, mul_one_div_cancel hτ.ne', Real.rpow_one]
    _ ≤ y ^ (1 / τ) := Real.rpow_le_rpow (Real.rpow_nonneg hx τ) h (one_div_pos.mpr hτ).le

private lemma le_div_mul_of_mul_le {x y z d : ℝ} (hd : 0 < d) (h : d * x ≤ y * z) :
    x ≤ (y / d) * z := by
  calc x = d⁻¹ * (d * x) := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    _ ≤ d⁻¹ * (y * z) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
    _ = (y / d) * z := by ring

private lemma isBigO_nhdsGT_zero_of_eventually_le {f : ℝ → ℝ} {C γ : ℝ}
    (hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ f δ ∧ f δ ≤ C * δ ^ γ) :
    f =O[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ γ) := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ
  refine IsBigO.of_bound C ((hf.and hpos).mono fun δ ⟨⟨hf0, hfle⟩, hδ⟩ ↦ ?_)
  rwa [Real.norm_of_nonneg hf0, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le γ)]

private lemma inclusion_auxElement_eq_hardThresholdLp {p q τ a σ α : ℝ} (hpτ : p ≤ τ)
    (hα : 0 < α) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    lp.inclusion (ENNReal.ofReal_le_ofReal hpτ) (auxElement p a σ hα uDag) =
      lp.hardThresholdLp (ENNReal.ofReal τ) ENNReal.ofReal_ne_top
        (auxThresholdBeta_pos p q a σ hα) uDag := by
  ext i; rw [lp.inclusion_apply, auxElement_apply, lp.hardThresholdLp_apply]

/-! ### 1. Hard-Thresholding Jackson and Bernstein Estimates -/

section HardThresholding

/-- Jackson-type approximation estimate for coordinatewise hard thresholding on `ℓ_q(ℕ, ℝ)`: for
`0 ≤ q ≤ τ`, `0 < τ`, and threshold `0 < β`, `‖H_β(u) - u‖_τ^τ ≤ ℛ_q(u) * β^(τ - q)`. -/
theorem norm_hardThreshold_sub_rpow_le {q τ : ℝ} (hq0 : 0 ≤ q) (hqτ : q ≤ τ) (hτ0 : 0 < τ)
    {β : ℝ} (hβ : 0 < β) (u : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ‖lp.hardThresholdLp (ENNReal.ofReal τ) ENNReal.ofReal_ne_top hβ u -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqτ) u‖ ^ τ ≤
      lp.powerGauge u * β ^ (τ - q) :=
  lp.norm_hardThresholdLp_ofReal_sub_inclusion_rpow_le hq0 hqτ hτ0 hβ u

/-- Bernstein-type inverse estimate for coordinatewise hard thresholding on `ℓ_q(ℕ, ℝ)`: for
`0 ≤ p ≤ q` and threshold `0 < β`, `ℛ_p(H_β(u)) ≤ ℛ_q(u) * β^(-(q - p))`. -/
theorem powerGauge_hardThreshold_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) {β : ℝ} (hβ : 0 < β)
    (u : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    lp.powerGauge (lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top hβ u) ≤
      lp.powerGauge u * β ^ (-(q - p)) := by
  rw [neg_sub]; exact lp.powerGauge_hardThresholdLp_ofReal_le hp0 hpq hβ u

/-- Combined Jackson approximation and Bernstein inverse inequalities for hard thresholding on
`ℓ_q(ℕ, ℝ)` across exponents `0 ≤ p ≤ q ≤ τ` with `1 ≤ τ` and threshold `0 < β`. -/
theorem hardThreshold_jackson_bernstein {p q τ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqτ : q ≤ τ)
    (hτ1 : 1 ≤ τ) {β : ℝ} (hβ : 0 < β) (u : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ‖lp.hardThresholdLp (ENNReal.ofReal τ) ENNReal.ofReal_ne_top hβ u -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqτ) u‖ ^ τ ≤
      lp.powerGauge u * β ^ (τ - q) ∧
      lp.powerGauge (lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top hβ u) ≤
        lp.powerGauge u * β ^ (-(q - p)) :=
  ⟨norm_hardThreshold_sub_rpow_le (hp0.trans hpq) hqτ (zero_lt_one.trans_le hτ1) hβ u,
    powerGauge_hardThreshold_le hp0 hpq hβ u⟩

end HardThresholding

/-! ### 2. Auxiliary-Element Estimates and Tikhonov Bounds -/

section BasicSteps

/-- Approximation bound in `ℓ_τ(ℕ, ℝ)` for the hard-thresholded auxiliary element
`û_α = H_{β(α)}(u^†)`: `‖û_α - u^†‖_τ^τ ≤ α^((τ - q) a / N) * ℛ_q(u^†)`. -/
theorem norm_auxElement_sub_rpow_le {p q τ : ℝ} (a σ : ℝ) {α : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqτ : q ≤ τ) (hτ0 : 0 < τ) (hα : 0 < α) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqτ)) (auxElement p a σ hα uDag) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqτ) uDag‖ ^ τ ≤
      α ^ ((τ - q) * a / auxDenomN p q a σ) * lp.powerGauge uDag := by
  rw [inclusion_auxElement_eq_hardThresholdLp (hpq.trans hqτ) hα uDag]
  refine (norm_hardThreshold_sub_rpow_le (hp0.trans hpq) hqτ hτ0
    (auxThresholdBeta_pos p q a σ hα) uDag).trans_eq ?_
  rw [auxThresholdBeta_rpow p q a σ hα.le (τ - q), mul_comm a (τ - q), mul_comm]

/-- Penalty-gauge stability bound in `ℓ_p(ℕ, ℝ)` for the hard-thresholded auxiliary element
`û_α = H_{β(α)}(u^†)`: `ℛ_p(û_α) ≤ α^(κ - 1) * ℛ_q(u^†)`. -/
theorem powerGauge_auxElement_le {p q a σ α : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a)
    (hσ : 0 < σ) (hα : 0 < α) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    lp.powerGauge (auxElement p a σ hα uDag) ≤
      α ^ (auxExponentKappa p q a σ - 1) * lp.powerGauge uDag := by
  rw [auxElement_def]
  refine (powerGauge_hardThreshold_le hp0 hpq (auxThresholdBeta_pos p q a σ hα) uDag).trans_eq ?_
  rw [auxThresholdBeta_rpow p q a σ hα.le (-(q - p)), auxExponentKappa_sub_one hp0 hpq hqa hσ,
    mul_comm (lp.powerGauge uDag)]
  congr 2; ring

/-- Combined approximation and penalty-gauge bounds for `û_α = H_{β(α)}(u^†)` across
`0 ≤ p ≤ q ≤ τ`, `0 < τ`, `q < a`, `0 < σ`, and `0 < α`. -/
theorem auxElement_estimates {p q τ a σ α : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqτ : q ≤ τ)
    (hτ0 : 0 < τ) (hqa : q < a) (hσ : 0 < σ) (hα : 0 < α)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqτ)) (auxElement p a σ hα uDag) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqτ) uDag‖ ^ τ ≤
      α ^ ((τ - q) * a / auxDenomN p q a σ) * lp.powerGauge uDag ∧
      lp.powerGauge (auxElement p a σ hα uDag) ≤
        α ^ (auxExponentKappa p q a σ - 1) * lp.powerGauge uDag :=
  ⟨norm_auxElement_sub_rpow_le a σ hp0 hpq hqτ hτ0 hα uDag,
    powerGauge_auxElement_le hp0 hpq hqa hσ hα uDag⟩

section OperatorBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform upper bound on the minimum value of the oversmoothing Tikhonov functional: under
`0 ≤ p ≤ q ≤ r ≤ a`, `1 ≤ r`, `q < a`, `0 < σ`, and two-sided conditional stability of `A`,
there exists `c > 0` independent of `α` and `δ` such that every minimizer `uMin` satisfies
`T_α^δ(uMin) ≤ c * (α^κ + δ^σ)` whenever `‖v^δ - A u^†‖ ≤ δ`. -/
theorem exists_tikhonovFunctional_minimizer_le {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] (hqa : q < a)
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ∃ c > 0, ∀ {α δ : ℝ}, 0 < α → 0 < δ → ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer (hpq.trans hqr) A vδ σ α uMin →
        tikhonovFunctional (hpq.trans hqr) A vδ σ α uMin ≤
          c * (α ^ auxExponentKappa p q a σ + δ ^ σ) := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra)⟩
  have ha0 : 0 < a := (hp0.trans hpq).trans_lt hqa
  have hd₂ : 0 < d₂ := hA.d2_pos hra
  have hg_nonneg : 0 ≤ lp.powerGauge uDag := lp.powerGauge_nonneg uDag
  let c : ℝ :=
    (2 : ℝ) ^ σ * d₂ ^ σ * lp.powerGauge uDag ^ (σ / a) + lp.powerGauge uDag + (2 : ℝ) ^ σ
  refine ⟨c, by positivity, fun {α δ} hα hδ {vδ} hvδ {uMin} hMin ↦ ?_⟩
  let hpr : p ≤ r := hpq.trans hqr
  let uhat : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := auxElement p a σ hα uDag
  let wr : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) :=
    lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat -
      lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag
  have hwr_a : lp.inclusion (ENNReal.ofReal_le_ofReal hra) wr =
      lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqa.le)) uhat -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqa.le) uDag := by
    rw [map_sub, lp.inclusion_inclusion, lp.inclusion_inclusion]
  have hres : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat) - vδ‖ ≤
      d₂ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) wr‖ + δ := by
    rw [show A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat) - vδ =
      A wr + (A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag) - vδ) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (hA.upper_bound hra wr) (norm_sub_rev vδ _ ▸ hvδ))
  have herr_sigma : ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) wr‖ ^ σ ≤
      α ^ auxExponentKappa p q a σ * lp.powerGauge uDag ^ (σ / a) := by
    have ha_pow : ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) wr‖ ^ a ≤
        α ^ ((a - q) * a / auxDenomN p q a σ) * lp.powerGauge uDag := by
      rw [hwr_a]; exact norm_auxElement_sub_rpow_le a σ hp0 hpq hqa.le ha0 hα uDag
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) a) ha_pow (div_pos hσ ha0).le
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ σ ha0.ne',
      Real.mul_rpow (by positivity) hg_nonneg, ← Real.rpow_mul hα.le] at h1
    have hexp : (a - q) * a / auxDenomN p q a σ * (σ / a) = auxExponentKappa p q a σ := by
      rw [auxExponentKappa_def]; field_simp [ha0.ne']
    rwa [hexp] at h1
  have hmisfit : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat) - vδ‖ ^ σ ≤
      (2 : ℝ) ^ σ * (d₂ ^ σ * (α ^ auxExponentKappa p q a σ * lp.powerGauge uDag ^ (σ / a)) +
        δ ^ σ) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hres hσ.le).trans <|
      (rpow_add_le_two_rpow (by positivity) hδ.le hσ.le).trans ?_
    rw [Real.mul_rpow hd₂.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left herr_sigma (by positivity)) _) (by positivity)
  have hpen : α * lp.powerGauge uhat ≤ α ^ auxExponentKappa p q a σ * lp.powerGauge uDag := by
    have hα_pow : α * α ^ (auxExponentKappa p q a σ - 1) = α ^ auxExponentKappa p q a σ := by
      calc α * α ^ (auxExponentKappa p q a σ - 1)
          = α ^ (1 : ℝ) * α ^ (auxExponentKappa p q a σ - 1) := by rw [Real.rpow_one]
        _ = α ^ auxExponentKappa p q a σ := by rw [← Real.rpow_add hα, add_sub_cancel]
    calc α * lp.powerGauge uhat
        ≤ α * (α ^ (auxExponentKappa p q a σ - 1) * lp.powerGauge uDag) :=
          mul_le_mul_of_nonneg_left (powerGauge_auxElement_le hp0 hpq hqa hσ hα uDag) hα.le
      _ = α ^ auxExponentKappa p q a σ * lp.powerGauge uDag := by rw [← mul_assoc, hα_pow]
  calc tikhonovFunctional hpr A vδ σ α uMin
      ≤ tikhonovFunctional hpr A vδ σ α uhat := hMin.le hpr uhat
    _ = ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat) - vδ‖ ^ σ +
          α * lp.powerGauge uhat := tikhonovFunctional_def hpr A vδ σ α uhat
    _ ≤ (2 : ℝ) ^ σ * (d₂ ^ σ * (α ^ auxExponentKappa p q a σ * lp.powerGauge uDag ^ (σ / a)) +
          δ ^ σ) + α ^ auxExponentKappa p q a σ * lp.powerGauge uDag := add_le_add hmisfit hpen
    _ ≤ c * (α ^ auxExponentKappa p q a σ + δ ^ σ) := by
        have hακ : 0 ≤ α ^ auxExponentKappa p q a σ := Real.rpow_nonneg hα.le _
        have hδσ : 0 ≤ δ ^ σ := Real.rpow_nonneg hδ.le _
        have h2σ : 0 ≤ (2 : ℝ) ^ σ := by positivity
        have hcoef : 0 ≤ (2 : ℝ) ^ σ * d₂ ^ σ * lp.powerGauge uDag ^ (σ / a) +
            lp.powerGauge uDag := by positivity
        dsimp only [c]; nlinarith

/-- Uniform bounds on the weaker-norm approximation error `‖uMin - u^†‖_a` and the penalty gauge
`ℛ_p(uMin)` for any Tikhonov minimizer `uMin` across `0 < α` and `0 < δ`. -/
theorem exists_minimizer_weak_error_and_powerGauge_le {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] (hqa : q < a)
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {α δ : ℝ}, 0 < α → 0 < δ → ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer (hpq.trans hqr) A vδ σ α uMin →
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal ((hpq.trans hqr).trans hra)) uMin -
            lp.inclusion (ENNReal.ofReal_le_ofReal (hqr.trans hra)) uDag‖ ≤
          c₁ * (α ^ ((a - q) / auxDenomN p q a σ) + δ) ∧
          lp.powerGauge uMin ≤ c₂ * (α ^ (auxExponentKappa p q a σ - 1) + δ ^ σ / α) := by
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_tikhonovFunctional_minimizer_le hp0 hpq hqr hra hqa hσ hA uDag
  have hd₁ : 0 < d₁ := hA.d1_pos hra
  let c₁ : ℝ := (c ^ (1 / σ) * (2 : ℝ) ^ (1 / σ) + 1) / d₁
  refine ⟨c₁, by positivity, c, hc_pos, fun {α δ} hα hδ {vδ} hvδ {uMin} hMin ↦ ?_⟩
  let hpr : p ≤ r := hpq.trans hqr
  have htik : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ^ σ +
      α * lp.powerGauge uMin ≤ c * (α ^ auxExponentKappa p q a σ + δ ^ σ) := by
    rw [← tikhonovFunctional_def]; exact hc hα hδ hvδ hMin
  refine ⟨?_, ?_⟩
  · have hmis_pow : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ^ σ ≤
        c * (α ^ auxExponentKappa p q a σ + δ ^ σ) :=
      (le_add_of_nonneg_right (mul_nonneg hα.le (lp.powerGauge_nonneg uMin))).trans htik
    have hmis : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ≤
        c ^ (1 / σ) * (2 : ℝ) ^ (1 / σ) * (α ^ ((a - q) / auxDenomN p q a σ) + δ) := by
      refine (le_rpow_one_div_of_rpow_le (norm_nonneg _) hσ hmis_pow).trans ?_
      rw [Real.mul_rpow hc_pos.le (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (rpow_add_le_two_rpow (by positivity) (by positivity) (one_div_pos.mpr hσ).le).trans_eq
        ?_
      rw [← Real.rpow_mul hα.le, ← Real.rpow_mul hδ.le, mul_one_div_cancel hσ.ne', Real.rpow_one]
      have hexp : auxExponentKappa p q a σ * (1 / σ) = (a - q) / auxDenomN p q a σ := by
        rw [auxExponentKappa_def]; field_simp [hσ.ne']
      rw [hexp]
    let diff_r := lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin -
      lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag
    have hA_diff : ‖A diff_r‖ ≤
        (c ^ (1 / σ) * (2 : ℝ) ^ (1 / σ) + 1) * (α ^ ((a - q) / auxDenomN p q a σ) + δ) := by
      rw [show A diff_r = (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ) +
        (vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)) by
          simp only [diff_r, map_sub]; abel]
      have htri := (norm_add_le _ _).trans (add_le_add hmis hvδ)
      linarith [Real.rpow_nonneg hα.le ((a - q) / auxDenomN p q a σ)]
    have hlow := (hA.lower_bound hra diff_r).trans hA_diff
    rw [map_sub, lp.inclusion_inclusion, lp.inclusion_inclusion] at hlow
    exact le_div_mul_of_mul_le hd₁ hlow
  · have hpen : α * lp.powerGauge uMin ≤ c * (α ^ auxExponentKappa p q a σ + δ ^ σ) :=
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) σ)).trans htik
    have hα_div : α ^ auxExponentKappa p q a σ / α = α ^ (auxExponentKappa p q a σ - 1) := by
      calc α ^ auxExponentKappa p q a σ / α
          = α ^ auxExponentKappa p q a σ / α ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = α ^ (auxExponentKappa p q a σ - 1) := (Real.rpow_sub hα _ _).symm
    calc lp.powerGauge uMin ≤ c * (α ^ auxExponentKappa p q a σ + δ ^ σ) / α :=
          (le_div_iff₀' hα).mpr hpen
      _ = c * (α ^ (auxExponentKappa p q a σ - 1) + δ ^ σ / α) := by
          rw [mul_div_assoc, add_div, hα_div]

/-! ### 3. Main A Priori Convergence and Conditional Stability Rates -/

/-- Quantitative a priori convergence rate `‖u_{α_δ}^δ - u^†‖_r ≤ C₁ * δ^γ₁` and conditional
stability bound `ℛ_p(u_{α_δ}^δ) ≤ C₂ * δ^(-γ₂)` under `0 ≤ p ≤ q ≤ r ≤ a`, `1 ≤ r`, and `q < a`
(covering both the ill-posed regime `r < a` and the limiting well-posed case `r = a`). -/
theorem exists_apriori_convergence_rates_of_le {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] (hqa : q < a) (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer (hpq.trans hqr) A vδ σ (aprioriAlpha p q a σ δ) uMin →
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr)) uMin -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖ ≤
          C₁ * δ ^ convRateGamma1 q r a ∧
          lp.powerGauge uMin ≤ C₂ * δ ^ (-stabRateGamma2 p q a) := by
  have hr0 : 0 < r := zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)
  have ha0 : 0 < a := hr0.trans_le hra
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hcor⟩ :=
    exists_minimizer_weak_error_and_powerGauge_le hp0 hpq hqr hra hqa hσ hA uDag
  have hstab : ∀ {δ : ℝ} (hδ : 0 < δ) {vδ : V}
      (_ : ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ)
      {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
      (_ : IsTikhonovMinimizer (hpq.trans hqr) A vδ σ (aprioriAlpha p q a σ δ) uMin),
      lp.powerGauge uMin ≤ (2 * c₂) * δ ^ (-stabRateGamma2 p q a) :=
    fun {_} hδ {_} hvδ {_} hMin ↦ by
    have h2 := (hcor (aprioriAlpha_pos p q a σ hδ) hδ hvδ hMin).2
    rw [aprioriAlpha_rpow_auxExponentKappa_sub_one hp0 hpq hqa hσ hδ,
      rpow_sigma_div_aprioriAlpha p q a σ hδ] at h2
    linarith
  rcases hra.eq_or_lt with rfl | hra_lt
  · refine ⟨2 * c₁, by positivity, 2 * c₂, by positivity,
      fun {δ} hδ {vδ} hvδ {uMin} hMin ↦ ⟨?_, hstab hδ hvδ hMin⟩⟩
    have h1 := (hcor (aprioriAlpha_pos p q r σ hδ) hδ hvδ hMin).1
    rw [aprioriAlpha_rpow_sub_div_auxDenomN hp0 hpq hqa hσ hδ] at h1
    rw [convRateGamma1_self_right hr0 hqa, Real.rpow_one]
    exact h1.trans_eq (by ring)
  · have : Fact (1 ≤ ENNReal.ofReal a) :=
      ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra_lt.le)⟩
    let hpr : p ≤ r := hpq.trans hqr
    have hpa : p < a := hpr.trans_lt hra_lt
    let θ : ℝ := (a - r) / (a - p)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hra_lt) (sub_pos.mpr hpa)
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hpa)).mpr (by linarith))
    have hg0 : 0 ≤ lp.powerGauge uDag := lp.powerGauge_nonneg uDag
    let e₅ : ℝ := (2 : ℝ) ^ p * (2 * c₂ + lp.powerGauge uDag)
    let e₆ : ℝ := 2 * c₁ + lp.powerGauge uDag ^ (1 / a)
    have he₅_pos : 0 < e₅ := by positivity
    have he₆_pos : 0 < e₆ := by positivity
    let C₁ : ℝ := e₅ ^ (θ / r) * e₆ ^ (a * (1 - θ) / r) + lp.powerGauge uDag ^ (1 / r)
    refine ⟨C₁, by positivity, 2 * c₂, by positivity,
      fun {δ} hδ {vδ} hvδ {uMin} hMin ↦ ⟨?_, hstab hδ hvδ hMin⟩⟩
    have hαδ : 0 < aprioriAlpha p q a σ δ := aprioriAlpha_pos p q a σ hδ
    let uhat : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := auxElement p a σ hαδ uDag
    have huhat_r : ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖ ≤
        lp.powerGauge uDag ^ (1 / r) * δ ^ convRateGamma1 q r a := by
      have hr_pow := norm_auxElement_sub_rpow_le a σ hp0 hpq hqr hr0 hαδ uDag
      rw [aprioriAlpha_rpow_mul_div_auxDenomN hp0 hpq hqa hr0 hσ hδ] at hr_pow
      refine (le_rpow_one_div_of_rpow_le (norm_nonneg _) hr0 hr_pow).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hg0, ← Real.rpow_mul hδ.le,
        mul_assoc (convRateGamma1 q r a), mul_one_div_cancel hr0.ne', mul_one, mul_comm]
    have huhat_a : ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqa.le)) uhat -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqa.le) uDag‖ ≤
        lp.powerGauge uDag ^ (1 / a) * δ := by
      have ha_pow := norm_auxElement_sub_rpow_le a σ hp0 hpq hqa.le ha0 hαδ uDag
      rw [aprioriAlpha_rpow_mul_div_auxDenomN hp0 hpq hqa ha0 hσ hδ,
        convRateGamma1_self_right ha0 hqa, one_mul] at ha_pow
      refine (le_rpow_one_div_of_rpow_le (norm_nonneg _) ha0 ha_pow).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hg0, ← Real.rpow_mul hδ.le,
        mul_one_div_cancel ha0.ne', Real.rpow_one, mul_comm]
    have hdiff_gauge : lp.powerGauge (uMin - uhat) ≤ e₅ * δ ^ (-stabRateGamma2 p q a) := by
      have hsub := lp.powerGauge_sub_le uMin uhat
      rw [ENNReal.toReal_ofReal hp0] at hsub
      have hmin_g := hstab hδ hvδ hMin
      have huhat_g := powerGauge_auxElement_le hp0 hpq hqa hσ hαδ uDag
      rw [aprioriAlpha_rpow_auxExponentKappa_sub_one hp0 hpq hqa hσ hδ] at huhat_g
      refine hsub.trans ?_
      dsimp only [e₅]
      calc (2 : ℝ) ^ p * (lp.powerGauge uMin + lp.powerGauge uhat)
          ≤ (2 : ℝ) ^ p * ((2 * c₂) * δ ^ (-stabRateGamma2 p q a) +
              δ ^ (-stabRateGamma2 p q a) * lp.powerGauge uDag) :=
            mul_le_mul_of_nonneg_left (add_le_add hmin_g huhat_g) (by positivity)
        _ = (2 : ℝ) ^ p * (2 * c₂ + lp.powerGauge uDag) * δ ^ (-stabRateGamma2 p q a) := by ring
    have hdiff_a : ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra_lt.le))
        (uMin - uhat)‖ ≤ e₆ * δ := by
      have hmin_a := (hcor hαδ hδ hvδ hMin).1
      rw [aprioriAlpha_rpow_sub_div_auxDenomN hp0 hpq hqa hσ hδ] at hmin_a
      rw [show lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra_lt.le)) (uMin - uhat) =
        (lp.inclusion (ENNReal.ofReal_le_ofReal ((hpq.trans hqr).trans hra)) uMin -
          lp.inclusion (ENNReal.ofReal_le_ofReal (hqr.trans hra)) uDag) -
        (lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqa.le)) uhat -
          lp.inclusion (ENNReal.ofReal_le_ofReal hqa.le) uDag) by rw [map_sub]; abel]
      refine (norm_sub_le _ _).trans ?_
      dsimp only [e₆]; linarith
    have hdiff_r : ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (uMin - uhat)‖ ≤
        (e₅ ^ (θ / r) * e₆ ^ (a * (1 - θ) / r)) * δ ^ convRateGamma1 q r a := by
      refine (lp.norm_inclusion_ofReal_le_interpolation hp0 hpr hr0 hra_lt (uMin - uhat)).trans ?_
      have h1 : lp.powerGauge (uMin - uhat) ^ (θ / r) ≤
          e₅ ^ (θ / r) * δ ^ (-stabRateGamma2 p q a * (θ / r)) :=
        (Real.rpow_le_rpow (lp.powerGauge_nonneg _) hdiff_gauge (div_pos hθ_pos hr0).le).trans_eq
          (by rw [Real.mul_rpow he₅_pos.le (by positivity), ← Real.rpow_mul hδ.le])
      have h2 : ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra_lt.le)) (uMin - uhat)‖ ^
          (a * (1 - θ) / r) ≤ e₆ ^ (a * (1 - θ) / r) * δ ^ (a * (1 - θ) / r) :=
        (Real.rpow_le_rpow (norm_nonneg _) hdiff_a
          (div_nonneg (mul_nonneg ha0.le h1θ_nonneg) hr0.le)).trans_eq
          (Real.mul_rpow he₆_pos.le hδ.le)
      have h2_nonneg : 0 ≤
          ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra_lt.le)) (uMin - uhat)‖ ^
            (a * (1 - θ) / r) := Real.rpow_nonneg (norm_nonneg _) _
      refine (mul_le_mul h1 h2 h2_nonneg (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add hδ]
      congr 1; congr 1
      have hexp := interpolation_exponent_eq hpq hqa hr0
      calc -stabRateGamma2 p q a * (θ / r) + a * (1 - θ) / r
          = (-stabRateGamma2 p q a * θ + a * (1 - θ)) / r := by ring
        _ = convRateGamma1 q r a * r / r := by dsimp only [θ]; rw [hexp]
        _ = convRateGamma1 q r a := mul_div_cancel_right₀ _ hr0.ne'
    rw [show lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag =
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (uMin - uhat) +
          (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uhat -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag) by rw [map_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    dsimp only [C₁]; linarith [hdiff_r, huhat_r]

/-- Main quantitative convergence rate `‖u_{α_δ}^δ - u^†‖_r ≤ C₁ * δ^γ₁` and conditional stability
bound `ℛ_p(u_{α_δ}^δ) ≤ C₂ * δ^(-γ₂)` for oversmoothing variational regularization under
`0 ≤ p ≤ q ≤ r < a`, `1 ≤ r`, and `0 < σ` with the a priori choice
`α_δ = δ^(σ + (q - p) a / (a - q))`. -/
theorem exists_apriori_convergence_rates {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer (hpq.trans hqr) A vδ σ (aprioriAlpha p q a σ δ) uMin →
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr)) uMin -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖ ≤
          C₁ * δ ^ convRateGamma1 q r a ∧
          lp.powerGauge uMin ≤ C₂ * δ ^ (-stabRateGamma2 p q a) :=
  exists_apriori_convergence_rates_of_le hp0 hpq hqr hra.le (hqr.trans_lt hra) hσ hA uDag

/-- Asymptotic `O(δ^γ₁)` convergence rate and `O(δ^(-γ₂))` conditional stability rate as `δ → 0⁺`
under `0 ≤ p ≤ q ≤ r ≤ a`, `1 ≤ r`, and `q < a`. -/
theorem apriori_convergence_rates_isBigO_of_le {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] (hqa : q < a) (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hpq.trans hqr) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr)) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) := by
  obtain ⟨C₁, _, C₂, _, hC⟩ :=
    exists_apriori_convergence_rates_of_le hp0 hpq hqr hra hqa hσ hA uDag
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_nhdsWithin_of_forall fun _ h ↦ h
  exact ⟨isBigO_nhdsGT_zero_of_eventually_le (C := C₁)
      ((hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨norm_nonneg _, (hC h0 hv hu).1⟩),
    isBigO_nhdsGT_zero_of_eventually_le (C := C₂)
      ((hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨lp.powerGauge_nonneg _, (hC h0 hv hu).2⟩)⟩

/-- Main asymptotic `O(δ^γ₁)` convergence rate and `O(δ^(-γ₂))` conditional stability rate as
`δ → 0⁺` for oversmoothing variational regularization under `0 ≤ p ≤ q ≤ r < a`, `1 ≤ r`, and
`0 < σ` with the a priori parameter choice `α_δ = δ^(σ + (q - p) a / (a - q))`. -/
theorem apriori_convergence_rates_isBigO {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hpq.trans hqr) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr)) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) :=
  apriori_convergence_rates_isBigO_of_le hp0 hpq hqr hra.le (hqr.trans_lt hra) hσ hA uDag hδ

/-- Pointwise-in-`δ > 0` convenience specialization of the asymptotic `O(δ^γ₁)` convergence rate
and `O(δ^(-γ₂))` conditional stability rate as `δ → 0⁺`. -/
theorem apriori_convergence_rates_isBigO_of_forall {p q r a d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hv : ∀ δ > 0, ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ)
    (hu : ∀ δ > 0,
      IsTikhonovMinimizer (hpq.trans hqr) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr)) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) :=
  apriori_convergence_rates_isBigO hp0 hpq hqr hra hσ hA uDag
    (eventually_nhdsWithin_of_forall fun δ hδ ↦ ⟨hv δ hδ, hu δ hδ⟩)

/-! ### 4. Linear Convergence, Penalty Independence, Sparsity, and Non-Oversmoothing Bounds -/

private lemma norm_inclusion_eq_of_eq_zero {p₀ : ℝ≥0∞} (hp₀ : p₀ = 0) (u : ℓ⁰(ℕ, ℝ)) :
    ‖lp.inclusion (zero_le : 0 ≤ p₀) u‖ = ‖u‖ := by
  subst hp₀; simp only [lp.inclusion_refl, AddMonoidHom.id_apply]

/-- Linear `O(δ)` convergence rate in `ℓ_r(ℕ, ℝ)` when the sought-after solution `uDag ∈ ℓ_0(ℕ, ℝ)`
is sparse (`q = 0`, `p = 0`, `γ₁ = 1`). -/
theorem apriori_linear_convergence_sparse_isBigO {r a d₁ d₂ σ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ⁰(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ⁰(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (zero_le_one.trans (one_le_of_fact_one_le_ofReal r)) A (vδ δ) σ
          (aprioriAlpha 0 0 a σ δ) (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 0) (uδ δ))) :
    (fun δ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (uδ δ) -
        lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) uDag‖) =O[𝓝[>] 0] (fun δ ↦ δ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)
  let uDag0 : ℓ^(ENNReal.ofReal 0)(ℕ, ℝ) := lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 0) uDag
  have hmain := (apriori_convergence_rates_isBigO (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0)
    hr0.le hra hσ hA uDag0 (uδ := fun δ ↦ lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 0) (uδ δ))
    (hδ.mono fun δ h ↦ by simpa only [uDag0, lp.inclusion_inclusion] using h)).1
  refine hmain.congr' (Eventually.of_forall fun δ ↦ by simp only [uDag0, lp.inclusion_inclusion])
    (eventually_nhdsWithin_of_forall fun δ (_ : 0 < δ) ↦ ?_)
  dsimp only; rw [convRateGamma1_zero_left hr0 (hr0.trans hra), Real.rpow_one]

/-- Linear `O(δ)` convergence rate in `ℓ_r(ℕ, ℝ)` in the limiting well-posed case `r = a` with
`0 ≤ p ≤ q < r` (`γ₁ = 1`). -/
theorem apriori_linear_convergence_wellPosed_isBigO {p q r d₁ d₂ σ : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ q) (hqr : q < r) (hrr : r ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hrr d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr.le) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hpq.trans hqr.le) A (vδ δ) σ (aprioriAlpha p q r σ δ) (uδ δ)) :
    (fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hqr.le)) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr.le) uDag‖) =O[𝓝[>] 0] (fun δ ↦ δ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)
  refine (apriori_convergence_rates_isBigO_of_le hp0 hpq hqr.le hrr hqr hσ hA uDag hδ).1.congr'
    EventuallyEq.rfl (eventually_nhdsWithin_of_forall fun δ (_ : 0 < δ) ↦ ?_)
  dsimp only; rw [convRateGamma1_self_right hr0 hqr, Real.rpow_one]

/-- Independence of the asymptotic `ℓ_r(ℕ, ℝ)` convergence rate `O(δ^γ₁)` from the stabilizing
penalty exponent `p`: for any two exponents `0 ≤ p₁ ≤ q` and `0 ≤ p₂ ≤ q`, both corresponding
Tikhonov regularizers achieve the identical rate `δ ^ convRateGamma1 q r a`. -/
theorem apriori_convergence_rate_penalty_independent_isBigO {p₁ p₂ q r a d₁ d₂ σ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁q : p₁ ≤ q) (hp₂0 : 0 ≤ p₂) (hp₂q : p₂ ≤ q) (hqr : q ≤ r) (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ))
    {vδ₁ vδ₂ : ℝ → V} {uδ₁ : ℝ → ℓ^(ENNReal.ofReal p₁)(ℕ, ℝ)}
    {uδ₂ : ℝ → ℓ^(ENNReal.ofReal p₂)(ℕ, ℝ)}
    (h₁ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ₁ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hp₁q.trans hqr) A (vδ₁ δ) σ (aprioriAlpha p₁ q a σ δ) (uδ₁ δ))
    (h₂ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ₂ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hp₂q.trans hqr) A (vδ₂ δ) σ (aprioriAlpha p₂ q a σ δ) (uδ₂ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hp₁q.trans hqr)) (uδ₁ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hp₂q.trans hqr)) (uδ₂ δ) -
          lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ convRateGamma1 q r a)) :=
  ⟨(apriori_convergence_rates_isBigO hp₁0 hp₁q hqr hra hσ hA uDag h₁).1,
    (apriori_convergence_rates_isBigO hp₂0 hp₂q hqr hra hσ hA uDag h₂).1⟩

/-- Support-cardinality conditional stability estimate for `p = 0`: the `ℓ_0` counting norm
`‖u_δ‖_0` (equal to the cardinality of the non-vanishing support of `u_δ ∈ ℓ_0(ℕ, ℝ)`) satisfies
`O(δ^(-(q a / (a - q))))` as `δ → 0⁺`. -/
theorem apriori_norm_zero_isBigO {q r a d₁ d₂ σ : ℝ} (hq0 : 0 ≤ q) (hqr : q ≤ r) (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ))
    {vδ : ℝ → V} {uδ : ℝ → ℓ⁰(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hq0.trans hqr) A (vδ δ) σ (aprioriAlpha 0 q a σ δ)
          (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 0) (uδ δ))) :
    ((fun δ ↦ ‖uδ δ‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-(q * a / (a - q))))) ∧
      ((fun δ ↦ ((lp.memℓp (uδ δ)).finite_dsupport.toFinset.card : ℝ)) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (-(q * a / (a - q))))) := by
  have hstab := (apriori_convergence_rates_isBigO (le_rfl : (0 : ℝ) ≤ 0) hq0 hqr hra hσ hA
    uDag (uδ := fun δ ↦ lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 0) (uδ δ)) hδ).2
  have hnorm : (fun δ ↦ ‖uδ δ‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-(q * a / (a - q)))) := by
    refine hstab.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
    · dsimp only
      rw [powerGauge_ofReal_eq le_rfl, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 h).elim,
        norm_inclusion_eq_of_eq_zero ENNReal.ofReal_zero]
    · dsimp only; rw [stabRateGamma2_def, sub_zero]
  exact ⟨hnorm, hnorm.congr' (Eventually.of_forall fun δ ↦ lp.norm_eq_card_dsupport (uδ δ))
    EventuallyEq.rfl⟩

/-- Counting-norm conditional stability estimate on `ℓ^(ENNReal.ofReal 0)(ℕ, ℝ)` (`p = 0`):
`(fun δ ↦ ‖u_δ‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-(q * a / (a - q))))`. -/
theorem apriori_norm_ofReal_zero_isBigO {q r a d₁ d₂ σ : ℝ} (hq0 : 0 ≤ q) (hqr : q ≤ r)
    (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal 0)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hq0.trans hqr) A (vδ δ) σ (aprioriAlpha 0 q a σ δ) (uδ δ)) :
    (fun δ ↦ ‖uδ δ‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-(q * a / (a - q)))) := by
  refine (apriori_convergence_rates_isBigO (le_rfl : (0 : ℝ) ≤ 0) hq0 hqr hra hσ hA uDag
    hδ).2.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
  · dsimp only
    rw [powerGauge_ofReal_eq le_rfl, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 h).elim]
  · dsimp only; rw [stabRateGamma2_def, sub_zero]

/-- In the non-oversmoothing regime `q = p`, the a priori parameter choice `aprioriAlpha p p a σ δ`
simplifies to `δ ^ σ`. -/
@[simp] theorem aprioriAlpha_self (p a σ δ : ℝ) : aprioriAlpha p p a σ δ = δ ^ σ := by
  rw [aprioriAlpha_def, sub_self, zero_mul, zero_div, add_zero]

/-- Direct non-oversmoothing (`q = p`) convergence rate and uniform `O(1)` penalty bound without
auxiliary hard-thresholded elements, requiring only the lower conditional stability estimate
`∀ u, d₁ * ‖u‖_a ≤ ‖A u‖` (`0 < d₁`) with parameter `α = δ^σ`. -/
theorem exists_nonOversmoothing_convergence_rates {p r a d₁ σ : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r)
    (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) (hd₁ : 0 < d₁)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA_lower : ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra.le) u‖ ≤ ‖A u‖)
    (uDag : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    ∃ C₁ > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer hpr A vδ σ (δ ^ σ) uMin →
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin -
            lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag‖ ≤
          C₁ * δ ^ convRateGamma1 p r a ∧
          lp.powerGauge uMin ≤ 1 + lp.powerGauge uDag := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra.le)⟩
  have hr0 : 0 < r := zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)
  have ha0 : 0 < a := hr0.trans hra
  have hpa : p < a := hpr.trans_lt hra
  let θ : ℝ := (a - r) / (a - p)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hra) (sub_pos.mpr hpa)
  have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hpa)).mpr (by linarith))
  have hg_nonneg : 0 ≤ lp.powerGauge uDag := lp.powerGauge_nonneg uDag
  let ep : ℝ := (2 : ℝ) ^ p * (1 + 2 * lp.powerGauge uDag)
  let ea : ℝ := ((1 + lp.powerGauge uDag) ^ (1 / σ) + 1) / d₁
  have hep_pos : 0 < ep := by positivity
  have hea_pos : 0 < ea := by positivity
  let C₁ : ℝ := ep ^ (θ / r) * ea ^ (a * (1 - θ) / r)
  refine ⟨C₁, by positivity, fun {δ} hδ {vδ} hvδ {uMin} hMin ↦ ?_⟩
  have hδσ_pos : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  have htik : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ^ σ +
      δ ^ σ * lp.powerGauge uMin ≤ δ ^ σ * (1 + lp.powerGauge uDag) := by
    calc ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ^ σ +
          δ ^ σ * lp.powerGauge uMin
        = tikhonovFunctional hpr A vδ σ (δ ^ σ) uMin :=
          (tikhonovFunctional_def hpr A vδ σ (δ ^ σ) uMin).symm
      _ ≤ tikhonovFunctional hpr A vδ σ (δ ^ σ) uDag := hMin.le hpr uDag
      _ = ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag) - vδ‖ ^ σ +
            δ ^ σ * lp.powerGauge uDag := tikhonovFunctional_def hpr A vδ σ (δ ^ σ) uDag
      _ ≤ δ ^ σ + δ ^ σ * lp.powerGauge uDag :=
          add_le_add (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_rev vδ _ ▸ hvδ) hσ.le) le_rfl
      _ = δ ^ σ * (1 + lp.powerGauge uDag) := by ring
  have hstab : lp.powerGauge uMin ≤ 1 + lp.powerGauge uDag :=
    le_of_mul_le_mul_left
      ((le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) σ)).trans htik) hδσ_pos
  refine ⟨?_, hstab⟩
  have hmis_pow : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ^ σ ≤
      δ ^ σ * (1 + lp.powerGauge uDag) :=
    (le_add_of_nonneg_right (mul_nonneg hδσ_pos.le (lp.powerGauge_nonneg uMin))).trans htik
  have hmis : ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ‖ ≤
      (1 + lp.powerGauge uDag) ^ (1 / σ) * δ :=
    (le_rpow_one_div_of_rpow_le (norm_nonneg _) hσ hmis_pow).trans_eq <| by
      rw [Real.mul_rpow hδσ_pos.le (by positivity), ← Real.rpow_mul hδ.le,
        mul_one_div_cancel hσ.ne', Real.rpow_one, mul_comm]
  have hdiff_a : ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le))
      (uMin - uDag)‖ ≤ ea * δ := by
    let diff_r := lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (uMin - uDag)
    have hA_le : ‖A diff_r‖ ≤ ((1 + lp.powerGauge uDag) ^ (1 / σ) + 1) * δ := by
      rw [show A diff_r = (A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) - vδ) +
        (vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag)) by
          simp only [diff_r, map_sub]; abel]
      have htri := (norm_add_le _ _).trans (add_le_add hmis hvδ)
      linarith
    have hlow := (hA_lower diff_r).trans hA_le
    rw [lp.inclusion_inclusion] at hlow
    exact le_div_mul_of_mul_le hd₁ hlow
  have hdiff_g : lp.powerGauge (uMin - uDag) ≤ ep := by
    have hsub := lp.powerGauge_sub_le uMin uDag
    rw [ENNReal.toReal_ofReal hp0] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [← map_sub]
  refine (lp.norm_inclusion_ofReal_le_interpolation hp0 hpr hr0 hra (uMin - uDag)).trans ?_
  have h1 : lp.powerGauge (uMin - uDag) ^ (θ / r) ≤ ep ^ (θ / r) :=
    Real.rpow_le_rpow (lp.powerGauge_nonneg _) hdiff_g (div_pos hθ_pos hr0).le
  have h2 : ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) (uMin - uDag)‖ ^
      (a * (1 - θ) / r) ≤ ea ^ (a * (1 - θ) / r) * δ ^ (a * (1 - θ) / r) :=
    (Real.rpow_le_rpow (norm_nonneg _) hdiff_a
      (div_nonneg (mul_nonneg ha0.le h1θ_nonneg) hr0.le)).trans_eq (Real.mul_rpow hea_pos.le hδ.le)
  have h2_nonneg : 0 ≤
      ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) (uMin - uDag)‖ ^
        (a * (1 - θ) / r) := Real.rpow_nonneg (norm_nonneg _) _
  refine (mul_le_mul h1 h2 h2_nonneg (by positivity)).trans_eq ?_
  rw [← mul_assoc]; congr 1; congr 1
  dsimp only [θ]; rw [convRateGamma1_def]; field_simp [(sub_pos.mpr hpa).ne', hr0.ne']; ring

/-- Asymptotic `O(δ^γ₁)` convergence rate and `O(1)` penalty bound as `δ → 0⁺` in the
non-oversmoothing regime `q = p` under the lower conditional stability estimate alone. -/
theorem nonOversmoothing_convergence_rates_isBigO {p r a d₁ σ : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r)
    (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)] (hσ : 0 < σ) (hd₁ : 0 < d₁)
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA_lower : ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra.le) u‖ ≤ ‖A u‖)
    (uDag : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer hpr A (vδ δ) σ (aprioriAlpha p p a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 p r a)) ∧
      ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  obtain ⟨C₁, _, hC⟩ :=
    exists_nonOversmoothing_convergence_rates hp0 hpr hra hσ hd₁ hA_lower uDag
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_nhdsWithin_of_forall fun _ h ↦ h
  refine ⟨isBigO_nhdsGT_zero_of_eventually_le (C := C₁) ?_,
    IsBigO.of_bound (1 + lp.powerGauge uDag) ?_⟩
  · refine (hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨norm_nonneg _, ?_⟩
    rw [aprioriAlpha_self] at hu; exact (hC h0 hv hu).1
  · refine (hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ?_
    rw [aprioriAlpha_self] at hu
    rw [Real.norm_of_nonneg (lp.powerGauge_nonneg _), norm_one, mul_one]
    exact (hC h0 hv hu).2

end OperatorBounds
end BasicSteps

end Papers.arxiv_2510_16821
