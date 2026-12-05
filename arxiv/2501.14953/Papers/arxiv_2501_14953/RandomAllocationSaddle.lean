module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.RandomAllocation
public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Combinatorics.Analytic.DeltaTransfer
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Allocation Model: Singularity Transfer, Composition Regimes, and Saddle Points

Formalization of Section 2 (Equations (11), (13)--(14)) and Section 3 (Equations (19)--(23), (36))
of `arXiv:2501.14953v1`, covering Cauchy growth bounds from the radius of convergence,
Flajolet--Odlyzko $\Delta$-domain singularity transfer (including the Catalan excursion example),
subcritical/critical/supercritical functional composition regimes, bivariate grand-canonical
expansions, canonical saddle-point upper bounds, exact Stirling saddle-point asymptotics for unit
weights, Legendre free-energy optimality, and single-box condensation lower bounds.

## Main declarations

- `cauchy_coeff_norm_le`, `cauchy_growth_rate_of_radius`,
  `deltaDomain_coeff_exponential_growth`, `singularity_transfer_asymptotic`,
  `catalan_asymptotic_via_transfer`: Cauchy growth bounds and $\Delta$-domain singularity
  transfer (Eqs. (11), (13)).
- `compositionRegime_supercritical_exists_pole`, `compositionRegime_subcritical_analytic`,
  `compositionRegime_critical_confluence`, `bivariate_grandCanonicalPartition`,
  `compositionRegime_grandCanonical_eq`: composition regimes and bivariate grand-canonical
  generating functions (Eqs. (14), (36)).
- `integrand_exp_eq_div_pow`, `saddlePoint_hasDerivAt_zero_iff`,
  `saddlePointFreeEnergy_hasDerivAt`, `saddlePoint_log_freeEnergy_min`,
  `canonicalPartition_saddle_upper_bound`, `canonicalPartition_unit_eq_choose`,
  `canonicalPartition_unit_saddle_limit`, `canonicalPartition_condensation_single_box`:
  saddle-point method, Legendre optimality, unit-weight limit, and condensation
  (Eqs. (19)--(23)).

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Sections 2--3
  (Equations (11), (13)--(14), (19)--(23), (36)).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology PowerSeries Asymptotics
open Filter

/-! ### 1. Cauchy Growth Bound and Singularity Transfer (Eqs. (11), (13)) -/

/-- Cauchy coefficient bound `‖[z^n] g(z)‖ ≤ M * ε^(-n)` from a circle supremum bound on
`Metric.sphere 0 ε` inside the ball of analyticity (Equation (11)). -/
theorem cauchy_coeff_norm_le {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ℝ≥0∞} {ε : ℝ≥0} (hε0 : 0 < ε) (hεr : (ε : ℝ≥0∞) < r)
    (hg : HasFPowerSeriesOnBall g p 0 r) {M : ℝ}
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) ε, ‖g z‖ ≤ M) (n : ℕ) :
    ‖p n fun _ ↦ 1‖ ≤ M * (ε : ℝ) ^ (-(n : ℤ)) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  rw [← cauchy_coeff_extraction hε0 hεr hg n, ← smul_eq_mul]
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (ε : ℝ),
      ‖g z / z ^ (n + 1)‖ ≤ M / (ε : ℝ) ^ (n + 1) := fun z hz ↦ by
    rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hz]
    exact div_le_div_of_nonneg_right (hbound z hz) (by positivity)
  calc
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, (ε : ℝ)), g z / z ^ (n + 1)‖
        ≤ (ε : ℝ) * (M / (ε : ℝ) ^ (n + 1)) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hε_pos.le hsphere
    _ = M * (ε : ℝ) ^ (-(n : ℤ)) := by
          rw [zpow_neg, zpow_natCast, pow_succ']; field_simp [hε_pos.ne']

/-- For a one-variable complex formal multilinear series `p`, `‖p n‖ = ‖p n fun _ ↦ 1‖`. -/
private lemma norm_fms_eq_norm_apply_one (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    ‖p n‖ = ‖p n fun _ ↦ 1‖ := by
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    have hx : p n x = (∏ i : Fin n, x i) • p n (fun _ ↦ 1) := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using
        (p n).map_smul_univ x (fun _ ↦ (1 : ℂ))
    rw [hx, norm_smul, norm_prod, mul_comm]
  · have h := (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
    simp only [norm_one, Finset.prod_const_one, mul_one] at h
    exact h

/-- Exact exponential growth rate determined by the radius of convergence `σ`: coefficients grow at
most like `(r⁻¹)^n` for any `0 < r < σ`, and exceed `C * (R⁻¹)^n` infinitely often for any `R > σ`
and `C : ℝ` (Equation (11)). -/
theorem cauchy_growth_rate_of_radius {p : FormalMultilinearSeries ℂ ℂ ℂ} {σ : ℝ≥0}
    (hrad : p.radius = (σ : ℝ≥0∞)) :
    (∀ {r : ℝ≥0}, 0 < r → r < σ →
      ∃ C > 0, ∀ n : ℕ, ‖p n fun _ ↦ 1‖ ≤ C * (r : ℝ)⁻¹ ^ n) ∧
    (∀ {R : ℝ≥0}, σ < R → ∀ C : ℝ,
      ∃ᶠ n : ℕ in atTop, C * (R : ℝ)⁻¹ ^ n < ‖p n fun _ ↦ 1‖) := by
  refine ⟨fun {r} hr0 hrσ ↦ ?_, fun {R} hσR C ↦ ?_⟩
  · have hlt : (r : ℝ≥0∞) < p.radius := hrad ▸ ENNReal.coe_lt_coe.mpr hrσ
    obtain ⟨C, hC0, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr0 hlt
    refine ⟨C, hC0, fun n ↦ ?_⟩
    rw [← norm_fms_eq_norm_apply_one, inv_pow, ← div_eq_mul_inv]
    exact hC n
  · by_contra hnot
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
    obtain ⟨N, hN⟩ := hnot
    have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (NNReal.coe_nonneg σ) (NNReal.coe_lt_coe.mpr hσR)
    have hev : ∀ᶠ n : ℕ in atTop, ‖p n‖ * (R : ℝ) ^ n ≤ C := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle := not_lt.mp (hN n hn)
      rw [inv_pow] at hle
      rw [norm_fms_eq_norm_apply_one]
      calc ‖p n fun _ ↦ 1‖ * (R : ℝ) ^ n
          ≤ (C * ((R : ℝ) ^ n)⁻¹) * (R : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = C := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hR0.ne'), mul_one]
    have hle_rad := p.le_radius_of_eventually_le C hev
    rw [hrad, ENNReal.coe_le_coe] at hle_rad
    exact (not_lt_of_ge hle_rad) hσR

/-- Exponential-polynomial big-$O$ coefficient bound from $\Delta$-domain analyticity and a
singular bound `f(z) = O(‖1 - z / ρ‖^{-α})` near `ρ` (Equation (11)). -/
theorem deltaDomain_coeff_exponential_growth {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) {ρ : ℂ} (hρ : ρ ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Combinatorics.Analytic.rescaledDeltaDomain ρ φ R))
    (α : ℝ)
    (hf_O : f =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain ρ φ R] ρ]
      fun z ↦ ‖1 - z / ρ‖ ^ (-α)) :
    (fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (‖ρ‖ ^ n)⁻¹ :=
  Combinatorics.Analytic.isBigO_iteratedDeriv_div_factorial_of_deltaDomain
    hφ0 hφπ hR hρ hf α hf_O

/-- Flajolet--Odlyzko $\Delta$-domain singularity transfer theorem: if `f` is analytic on a
rescaled $\Delta$-domain around `ρ` and satisfies
`f(z) = a₀ + c (1 - z / ρ)^{-α} + o(‖1 - z / ρ‖^{-Re α})` as `z → ρ` in the $\Delta$-domain,
then `[z^n] f(z) ~ (c / Γ(α)) n^{α - 1} ρ^{-n}` (Equation (13)). -/
theorem singularity_transfer_asymptotic {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) {c ρ α a₀ : ℂ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Combinatorics.Analytic.rescaledDeltaDomain ρ φ R))
    (hf_exp : (fun z : ℂ ↦ f z - a₀ - c * (1 - z / ρ) ^ (-α))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain ρ φ R] ρ]
      fun z ↦ ‖1 - z / ρ‖ ^ (-α.re)) :
    (fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)) ~[atTop]
      fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹ :=
  Combinatorics.Analytic.isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    hφ0 hφπ hR hc hρ hα hf hf_exp

/-- Catalan / Dyck excursion asymptotic via $\Delta$-domain singularity transfer on
`dyckExcursionGenFun z = (1 - (1 - 4z)^{1/2}) / 2` and `Nat.isEquivalent_catalan`
(Equation (13)). -/
theorem catalan_asymptotic_via_transfer :
    ((fun n : ℕ ↦ iteratedDeriv n dyckExcursionGenFun 0 / (n.factorial : ℂ)) ~[atTop]
      fun n : ℕ ↦ ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(3 / 2 : ℂ)) *
        (4 : ℂ) ^ n) ∧
    ((fun n : ℕ ↦ (catalan n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφπ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  let ρ : ℂ := 1 / 4
  let c : ℂ := -1 / 2
  let α : ℂ := -1 / 2
  let a₀ : ℂ := 1 / 2
  have hα : ∀ k : ℕ, α ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [α, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re] at hre
    norm_num at hre
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    exact absurd (by exact_mod_cast h2 : (1 : ℕ) = 2 * k) (by omega)
  have hrew : ∀ z : ℂ, dyckExcursionGenFun z = a₀ + c * (1 - z / ρ) ^ (-α) := fun z ↦ by
    rw [dyckExcursionGenFun_apply, show 1 - z / ρ = 1 - 4 * z by simp only [ρ]; ring,
      show (-α : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp only [α]; push_cast; ring]
    simp only [a₀, c]; ring
  have hdiff : DifferentiableOn ℂ dyckExcursionGenFun
      (Combinatorics.Analytic.rescaledDeltaDomain ρ (Real.pi / 4) 2) := by
    rw [show dyckExcursionGenFun = fun z : ℂ ↦ a₀ + c * (1 - z / ρ) ^ (-α) from funext hrew]
    refine (differentiableOn_const a₀).add (((((differentiableOn_const (1 : ℂ)).sub
      (differentiableOn_id.div_const ρ)).cpow_const fun z hz ↦
        Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
          hφ0.le hz)).const_mul c)
  have hexp_o : (fun z : ℂ ↦ dyckExcursionGenFun z - a₀ - c * (1 - z / ρ) ^ (-α))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain ρ (Real.pi / 4) 2] ρ]
      fun z ↦ ‖1 - z / ρ‖ ^ (-α.re) := by
    have hzero : (fun z : ℂ ↦ dyckExcursionGenFun z - a₀ - c * (1 - z / ρ) ^ (-α)) =
        fun _ ↦ 0 := funext fun z ↦ by rw [hrew z]; ring
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have htrans := singularity_transfer_asymptotic hφ0 hφπ one_lt_two
    (by norm_num [c]) (by norm_num [ρ]) hα hdiff hexp_o
  have hG : Complex.Gamma α = ((-2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    have hhalf : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
        Real.Gamma_one_half_eq]
    rw [show (-1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num, hhalf] at h1
    change Complex.Gamma (-1 / 2 : ℂ) = ((-2 * Real.sqrt Real.pi : ℝ) : ℂ)
    push_cast; linear_combination 2 * h1
  have hconst : c / Complex.Gamma α = ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [hG]; simp only [c]; push_cast
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]; ring
  have hcongr : (fun n : ℕ ↦ c / Complex.Gamma α * (n : ℂ) ^ (α - 1) * (ρ ^ n)⁻¹) =
      fun n : ℕ ↦ ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(3 / 2 : ℂ)) *
        (4 : ℂ) ^ n := by
    ext n
    rw [hconst, show α - 1 = -(3 / 2 : ℂ) by simp only [α]; ring,
      show ρ = (4 : ℂ)⁻¹ by norm_num [ρ], inv_pow, inv_inv]
  rw [hcongr] at htrans
  exact ⟨htrans, Nat.isEquivalent_catalan⟩

/-! ### 2. Composition Regimes and Grand-Canonical Formula (Eqs. (14), (36)) -/

/-- In the supercritical composition regime `u * τ_f > z_g`, there is a unique pole `z̃ ∈ (0, z_f)`
solving `u * f(z̃) = z_g` (Equation (14)). -/
theorem compositionRegime_supercritical_exists_pole {f : ℝ → ℝ} {zf τf u zg : ℝ}
    (hfcont : ContinuousOn f (Set.Icc 0 zf)) (hfmono : StrictMonoOn f (Set.Icc 0 zf))
    (hf0 : f 0 = 0) (hfz : f zf = τf) (hzf : 0 < zf) (hu : 0 < u) (hzg : 0 < zg)
    (hreg : classifyCompositionRegime u τf zg = CompositionRegime.supercritical) :
    ∃! zTilde ∈ Set.Ioo 0 zf, u * f zTilde = zg := by
  rw [classifyCompositionRegime_def] at hreg
  have hgt : zg < u * τf := by split_ifs at hreg with h1; exact h1
  have hmem : zg / u ∈ Set.Ioo (f 0) (f zf) := by
    rw [hf0, hfz, Set.mem_Ioo]
    exact ⟨div_pos hzg hu, (div_lt_iff₀' hu).mpr hgt⟩
  obtain ⟨zTilde, hzmem, hfzT⟩ := intermediate_value_Ioo hzf.le hfcont hmem
  refine ⟨zTilde, ⟨hzmem, by rw [hfzT, mul_div_cancel₀ _ hu.ne']⟩, fun z' hz' ↦ ?_⟩
  have hfeq : f z' = f zTilde :=
    mul_left_cancel₀ hu.ne' (hz'.2.trans (mul_div_cancel₀ _ hu.ne').symm |>.trans
      (congr_arg (u * ·) hfzT.symm))
  exact hfmono.injOn (Set.Ioo_subset_Icc_self hz'.1) (Set.Ioo_subset_Icc_self hzmem) hfeq

/-- In the subcritical composition regime `u * τ_f < z_g`, if `‖f(z)‖ ≤ τ_f` on `Metric.ball 0 z_f`
and `g` is analytic on `Metric.ball 0 z_g`, then the composition `z ↦ g(u * f(z))` is analytic and
differentiable throughout `Metric.ball 0 z_f`, so the dominant singularity comes from `f`
(Equation (14)). -/
theorem compositionRegime_subcritical_analytic {f g : ℂ → ℂ} {zf τf u zg : ℝ}
    (hu : 0 ≤ u) (hbound : ∀ z ∈ Metric.ball (0 : ℂ) zf, ‖f z‖ ≤ τf)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 zf)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 zg))
    (hreg : classifyCompositionRegime u τf zg = CompositionRegime.subcritical) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ g ((u : ℂ) * f z)) (Metric.ball 0 zf) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ g ((u : ℂ) * f z)) (Metric.ball 0 zf) := by
  rw [classifyCompositionRegime_def] at hreg
  have hlt : u * τf < zg := by split_ifs at hreg with h1 h2; exact h2
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ g ((u : ℂ) * f z)) (Metric.ball 0 zf) := fun z hz ↦ by
    have hmem : (u : ℂ) * f z ∈ Metric.ball (0 : ℂ) zg := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left (hbound z hz) hu).trans_lt hlt
    have hprod : AnalyticAt ℂ (fun w : ℂ ↦ (u : ℂ) * f w) z :=
      (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (u : ℂ)) z).mul (hf z hz)
    exact (hg ((u : ℂ) * f z) hmem).comp (f := fun w : ℂ ↦ (u : ℂ) * f w) hprod
  exact ⟨han, han.differentiableOn⟩

/-- In the critical composition regime `u * τ_f = z_g` with `f` strictly increasing on `[0, z_f]`,
the pole of `g(u * f(z))` coalesces with `z_f` and never occurs on `[0, z_f)` (Equation (14)). -/
theorem compositionRegime_critical_confluence {f : ℝ → ℝ} {zf τf u zg : ℝ}
    (hfmono : StrictMonoOn f (Set.Icc 0 zf)) (hfz : f zf = τf) (hzf : 0 < zf) (hu : 0 < u)
    (hreg : classifyCompositionRegime u τf zg = CompositionRegime.critical) :
    u * f zf = zg ∧ ∀ z ∈ Set.Ico (0 : ℝ) zf, u * f z < zg := by
  rw [classifyCompositionRegime_def] at hreg
  have heq : u * τf = zg := by
    split_ifs at hreg with h1 h2
    exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
  refine ⟨hfz ▸ heq, fun z hz ↦ ?_⟩
  exact (mul_lt_mul_of_pos_left
    (hfmono (Set.Ico_subset_Icc_self hz) ⟨hzf.le, le_rfl⟩ hz.2) hu).trans_eq (hfz ▸ heq)

private lemma sum_Icc_one_eq_sum_range (K : ℕ) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 K, g s = ∑ k ∈ Finset.range K, g (k + 1) :=
  Finset.sum_bij (fun s _ ↦ s - 1)
    (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have h1 := Finset.mem_Icc.mp hs₁; have h2 := Finset.mem_Icc.mp hs₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
      by rw [Finset.mem_range] at hk; omega⟩, by simp⟩)
    (fun s hs ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hs).1])

/-- Bivariate expansion of a general functional composition `g(u * f(z))` in terms of the canonical
partition functions `Z_{S,N}`: `[z^S u^N] g(u * f(z)) = g_N * Z_{S,N}` (Equation (14)). -/
theorem bivariate_grandCanonicalPartition (gCoeff w : ℕ → ℂ) {z u : ℂ}
    (hf : Summable fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖)
    (hg : Summable fun N : ℕ ↦
      ‖gCoeff N‖ * (‖u‖ * ∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖) ^ N) :
    (∑' N : ℕ, gCoeff N * (u * boxGeneratingFun w z) ^ N) =
      gCoeff 0 + ∑' N : ℕ, ∑' S : ℕ,
        gCoeff (N + 1) * canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1) * u ^ (N + 1) := by
  let B : ℝ := ∑' s : ℕ, ‖w (s + 1) * z ^ (s + 1)‖
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hpart_le : ∀ M K : ℕ,
      ∑ S ∈ Finset.range K, ‖canonicalPartition w (S + 1) M * z ^ (S + 1)‖ ≤ B ^ M := by
    intro M; induction M with
    | zero => intro K; simp [canonicalPartition_succ_zero]
    | succ M ih =>
      intro K
      have hterm_le : ∀ S ∈ Finset.range K,
          ‖canonicalPartition w (S + 1) (M + 1) * z ^ (S + 1)‖ ≤
            ∑ s ∈ Finset.Icc 1 (S + 1 - M),
              ‖w s * z ^ s‖ * ‖canonicalPartition w (S + 1 - s) M * z ^ (S + 1 - s)‖ := by
        intro S _
        rw [canonicalPartition_succ_boxes, Finset.sum_mul]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s hs ↦ ?_)
        have hs_le : s ≤ S + 1 := le_trans (Finset.mem_Icc.mp hs).2 (Nat.sub_le (S + 1) M)
        rw [show z ^ (S + 1) = z ^ s * z ^ (S + 1 - s) by rw [← pow_add, Nat.add_sub_cancel' hs_le],
          show w s * canonicalPartition w (S + 1 - s) M * (z ^ s * z ^ (S + 1 - s)) =
            (w s * z ^ s) * (canonicalPartition w (S + 1 - s) M * z ^ (S + 1 - s)) by ring,
          norm_mul]
      refine le_trans (Finset.sum_le_sum hterm_le) ?_
      cases M with
      | zero =>
        have hsing : ∀ S ∈ Finset.range K,
            (∑ s ∈ Finset.Icc 1 (S + 1 - 0),
              ‖w s * z ^ s‖ * ‖canonicalPartition w (S + 1 - s) 0 * z ^ (S + 1 - s)‖) =
              ‖w (S + 1) * z ^ (S + 1)‖ := fun S _ ↦ by
          rw [Nat.sub_zero, Finset.sum_eq_single (S + 1)]
          · simp
          · intro s hs hne
            have := Finset.mem_Icc.mp hs
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S + 1 - s ≠ 0)
            rw [hk, canonicalPartition_succ_zero, zero_mul, norm_zero, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨Nat.succ_pos S, le_rfl⟩)).elim
        rw [Finset.sum_congr rfl hsing, pow_one]
        exact hf.sum_le_tsum (Finset.range K) fun _ _ ↦ norm_nonneg _
      | succ M =>
        let A := (Finset.range K).sigma fun S ↦ Finset.Icc 1 (S + 1 - (M + 1))
        let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
        let F : ℕ × ℕ → ℝ := fun q ↦
          ‖w q.1 * z ^ q.1‖ * ‖canonicalPartition w (q.2 + 1) (M + 1) * z ^ (q.2 + 1)‖
        have hφ_inj : Set.InjOn φ (A : Set (Σ _ : ℕ, ℕ)) := by
          rintro ⟨S₁, s₁⟩ hp₁ ⟨S₂, s₂⟩ hp₂ heq
          have hs₁ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).2
          have hs₂ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).2
          dsimp only at hs₁ hs₂
          have hfst : s₁ = s₂ := (Prod.ext_iff.mp heq).1
          have hsnd : S₁ - s₁ = S₂ - s₂ := (Prod.ext_iff.mp heq).2
          obtain rfl : S₁ = S₂ := by omega
          subst hfst; rfl
        have hsub : A.image φ ⊆ Finset.Icc 1 K ×ˢ Finset.range K := by
          intro q hq
          obtain ⟨⟨S, s⟩, hp, rfl⟩ := Finset.mem_image.mp hq
          have hSK := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
          have hs' := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2
          dsimp only [φ] at hSK hs' ⊢
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hs'.1, by omega⟩, Finset.mem_range.mpr (by omega)⟩
        have hB1 : ∑ s ∈ Finset.Icc 1 K, ‖w s * z ^ s‖ ≤ B := by
          rw [sum_Icc_one_eq_sum_range]
          exact hf.sum_le_tsum (Finset.range K) fun _ _ ↦ norm_nonneg _
        calc ∑ S ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 (S + 1 - (M + 1)),
                ‖w s * z ^ s‖ * ‖canonicalPartition w (S + 1 - s) (M + 1) * z ^ (S + 1 - s)‖
            = ∑ p ∈ A, ‖w p.2 * z ^ p.2‖ *
                ‖canonicalPartition w (p.1 + 1 - p.2) (M + 1) * z ^ (p.1 + 1 - p.2)‖ :=
              Finset.sum_sigma' (Finset.range K) (fun S ↦ Finset.Icc 1 (S + 1 - (M + 1)))
                fun S s ↦ ‖w s * z ^ s‖ *
                  ‖canonicalPartition w (S + 1 - s) (M + 1) * z ^ (S + 1 - s)‖
          _ = ∑ q ∈ A.image φ, F q := by
              rw [Finset.sum_image hφ_inj]
              refine Finset.sum_congr rfl fun ⟨S, s⟩ hp ↦ ?_
              have hs' := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2
              dsimp only at hs'
              simp only [F, φ, show S + 1 - s = S - s + 1 by omega]
          _ ≤ ∑ q ∈ Finset.Icc 1 K ×ˢ Finset.range K, F q :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = (∑ s ∈ Finset.Icc 1 K, ‖w s * z ^ s‖) *
                (∑ T ∈ Finset.range K,
                  ‖canonicalPartition w (T + 1) (M + 1) * z ^ (T + 1)‖) := by
              rw [Finset.sum_mul_sum]
              exact (Finset.sum_product' (Finset.Icc 1 K) (Finset.range K) fun a b ↦
                ‖w a * z ^ a‖ * ‖canonicalPartition w (b + 1) (M + 1) * z ^ (b + 1)‖)
          _ ≤ B * B ^ (M + 1) :=
              mul_le_mul hB1 (ih K) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hB_nn
          _ = B ^ (M + 2) := (pow_succ' B (M + 1)).symm
  have hsum_row : ∀ N : ℕ,
      (∑' S : ℕ, canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1)) =
        (boxGeneratingFun w z) ^ (N + 1) := fun N ↦ by
    have hsumm : Summable fun S : ℕ ↦ canonicalPartition w (S + 1) (N + 1) * z ^ (S + 1) :=
      (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (hpart_le (N + 1))).of_norm
    rw [← hsumm.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun i hi ↦ by
      rw [canonicalPartition_eq_zero_of_lt w (by rw [Finset.mem_range] at hi; omega), zero_mul],
      zero_add, tsum_congr fun K ↦ by rw [show K + N + 1 = K + (N + 1) by omega],
      ← fixedBoxPartition_def, fixedBoxPartition_eq_pow w hf (N + 1)]
  have hsumm_N : Summable fun N : ℕ ↦ gCoeff N * (u * boxGeneratingFun w z) ^ N := by
    have hbd : ∀ N : ℕ, ‖gCoeff N * (u * boxGeneratingFun w z) ^ N‖ ≤
        ‖gCoeff N‖ * (‖u‖ * B) ^ N := fun N ↦ by
      rw [norm_mul, norm_pow, norm_mul]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
      rw [boxGeneratingFun_def]
      exact norm_tsum_le_tsum_norm hf
    exact (hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd).of_norm
  rw [hsumm_N.tsum_eq_zero_add, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun N ↦ ?_
  rw [mul_pow, ← mul_assoc, mul_right_comm _ (u ^ (N + 1)), ← hsum_row N,
    ← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr fun S ↦ by ring

/-- Linking the grand-canonical partition function `F(z, u)` to functional composition
`g(u f(z))` with `g(ζ) = (1 - ζ)⁻¹` (Equation (36)). -/
theorem compositionRegime_grandCanonical_eq (w : ℕ → ℂ) {z u : ℂ}
    (hf : Summable (fun s : ℕ ↦ ‖w (s + 1) * z ^ (s + 1)‖))
    (hu : ‖u * boxGeneratingFun w z‖ < 1) :
    let g : ℂ → ℂ := fun ζ ↦ (1 - ζ)⁻¹
    grandCanonicalPartition w z u = g (u * boxGeneratingFun w z) :=
  grandCanonicalPartition_eq_inv w hf hu

/-! ### 3. Saddle-Point Equations, Bounds, Unit Limit, and Condensation (Eqs. (19)--(23)) -/

/-- Exponentiated saddle-point integrand identity
`exp(N (ln f(z) - ρ ln z)) / z = f(z)^N / z^{S + 1}` when `N * ρ = S` (Equation (19)). -/
theorem integrand_exp_eq_div_pow {f : ℂ → ℂ} {z ρ : ℂ} {N S : ℕ}
    (hz : z ≠ 0) (hf : f z ≠ 0) (hNS : (N : ℂ) * ρ = (S : ℂ)) :
    Complex.exp ((N : ℂ) * (Complex.log (f z) - ρ * Complex.log z)) / z =
      (f z) ^ N / z ^ (S + 1) := by
  have hexp : (N : ℂ) * (Complex.log (f z) - ρ * Complex.log z) =
      (N : ℂ) * Complex.log (f z) - (S : ℂ) * Complex.log z := by
    rw [mul_sub, ← mul_assoc, hNS]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_log hf,
    Complex.exp_log hz, div_div, pow_succ]

/-- Vanishing of the derivative of `z ↦ -ρ ln z + ln f(z)` at `z*` is equivalent to the
saddle-point equation `IsSaddlePoint f z* ρ` (Equation (22)). -/
theorem saddlePoint_hasDerivAt_zero_iff {f : ℂ → ℂ} {f' zStar ρ : ℂ}
    (hf : HasDerivAt f f' zStar) (hz_ne : zStar ≠ 0) (hf_ne : f zStar ≠ 0)
    (hz_slit : zStar ∈ Complex.slitPlane) (hf_slit : f zStar ∈ Complex.slitPlane) :
    HasDerivAt (fun z ↦ -ρ * Complex.log z + Complex.log (f z)) 0 zStar ↔
      IsSaddlePoint f zStar ρ := by
  have hsum := ((Complex.hasDerivAt_log hz_slit).const_mul (-ρ)).add (hf.clog hf_slit)
  constructor
  · intro h0
    have heq := h0.unique hsum
    rw [isSaddlePoint_iff, hf.deriv]
    field_simp [hz_ne] at heq ⊢
    linear_combination -heq
  · intro hsp
    rw [isSaddlePoint_iff, hf.deriv] at hsp
    have heq : -ρ * zStar⁻¹ + f' / f zStar = 0 := by rw [← hsp]; field_simp [hz_ne]; ring
    rwa [heq] at hsum

/-- Envelope / Legendre derivative of the saddle-point free energy:
`d/dρ φ(ρ) = -ln z*(ρ₀)` along a differentiable saddle-point branch `z*(ρ)`
(Equations (20)--(22)). -/
theorem saddlePointFreeEnergy_hasDerivAt {f : ℂ → ℂ} {zStar : ℝ → ℂ} {zStar' f' : ℂ} {ρ₀ : ℝ}
    (hzStar : HasDerivAt zStar zStar' ρ₀) (hf : HasDerivAt f f' (zStar ρ₀))
    (hz_slit : zStar ρ₀ ∈ Complex.slitPlane) (hf_slit : f (zStar ρ₀) ∈ Complex.slitPlane)
    (hz_ne : zStar ρ₀ ≠ 0) (hf_ne : f (zStar ρ₀) ≠ 0)
    (hsp : IsSaddlePoint f (zStar ρ₀) (ρ₀ : ℂ)) :
    HasDerivAt (fun ρ : ℝ ↦ saddlePointFreeEnergy f (zStar ρ) (ρ : ℂ))
      (-Complex.log (zStar ρ₀)) ρ₀ := by
  have hρ : HasDerivAt (fun ρ : ℝ ↦ -(ρ : ℂ)) (-1) ρ₀ := (hasDerivAt_id ρ₀).ofReal_comp.neg
  have hf_comp : HasDerivAt (fun ρ : ℝ ↦ f (zStar ρ)) (zStar' * f') ρ₀ := by
    have h := hf.scomp ρ₀ hzStar; rwa [smul_eq_mul] at h
  have htot := (hρ.mul (hzStar.clog_real hz_slit)).add (hf_comp.clog_real hf_slit)
  have heq : -1 * Complex.log (zStar ρ₀) + -(ρ₀ : ℂ) * (zStar' / zStar ρ₀) +
      (zStar' * f') / f (zStar ρ₀) = -Complex.log (zStar ρ₀) := by
    rw [isSaddlePoint_iff, hf.deriv] at hsp
    rw [← hsp]; field_simp [hz_ne]; ring
  rw [heq] at htot
  exact htot.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ by
    simp [saddlePointFreeEnergy_apply, neg_mul])

/-- Strict global optimality of the positive saddle point `rStar ∈ (0, R₀)` solving
`f.tiltedMean rStar = ρ` for the Legendre free-energy functional `r ↦ ln f(r) - ρ ln r`
(Equations (20)--(22)). -/
theorem saddlePoint_log_freeEnergy_min {f : ℝ⟦X⟧} [PowerSeries.HasTwoPosCoeffs f]
    {R₀ ρ rStar r : ℝ} (hf : f.OnOpenDisc R₀)
    (hrStar : rStar ∈ Set.Ioo 0 R₀) (hStar : f.tiltedMean rStar = ρ)
    (hr : r ∈ Set.Ioo 0 R₀) (hne : r ≠ rStar) :
    Real.log (f.evalAt rStar) - ρ * Real.log rStar <
      Real.log (f.evalAt r) - ρ * Real.log r := by
  let Φ : ℝ → ℝ := fun x ↦ Real.log (f.evalAt x) - ρ * Real.log x
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) R₀,
      HasDerivAt Φ ((f.tiltedMean x - ρ) / x) x := fun x hx ↦ by
    have hf_pos : 0 < f.evalAt x := PowerSeries.evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2
    have hd_f : HasDerivAt f.evalAt ((d⁄dX f).evalAt x) x :=
      hf.hasDerivAt_evalAt (by rw [abs_of_pos hx.1]; exact hx.2)
    refine ((hd_f.log hf_pos.ne').sub ((Real.hasDerivAt_log hx.1.ne').const_mul ρ)).congr_deriv ?_
    rw [PowerSeries.tiltedMean_def]; field_simp [hx.1.ne', hf_pos.ne']
  rcases hne.lt_or_gt with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Icc r rStar)
      (fun x hx ↦ (hΦ_deriv x ⟨hr.1.trans_le hx.1, hx.2.trans_lt hrStar.2⟩)
        |>.continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rw [interior_Icc] at hx
    have hx0 : x ∈ Set.Ioo 0 R₀ := ⟨hr.1.trans hx.1, hx.2.trans hrStar.2⟩
    rw [(hΦ_deriv x hx0).deriv]
    exact div_neg_of_neg_of_pos
      (sub_neg.mpr (hStar ▸ PowerSeries.strictMonoOn_tiltedMean hf hx0 hrStar hx.2)) hx0.1
  · refine strictMonoOn_of_deriv_pos (convex_Icc rStar r)
      (fun x hx ↦ (hΦ_deriv x ⟨hrStar.1.trans_le hx.1, hx.2.trans_lt hr.2⟩)
        |>.continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    rw [interior_Icc] at hx
    have hx0 : x ∈ Set.Ioo 0 R₀ := ⟨hrStar.1.trans hx.1, hx.2.trans hr.2⟩
    rw [(hΦ_deriv x hx0).deriv]
    exact div_pos
      (sub_pos.mpr (hStar ▸ PowerSeries.strictMonoOn_tiltedMean hf hrStar hx0 hx.1)) hx0.1

/-- Canonical saddle-point Chernoff upper bound: for nonnegative weights `w` with convergent
generating function `f(r) = ∑' s, w (s + 1) * r ^ (s + 1)` at `r > 0`, the canonical partition
function satisfies `0 ≤ Z_{S,N}`, `Im Z_{S,N} = 0`, and `Z_{S,N} ≤ f(r)^N / r^S`
(Equations (19)--(20)). -/
theorem canonicalPartition_saddle_upper_bound {w : ℕ → ℝ} (hw : ∀ s : ℕ, 0 ≤ w s)
    {r : ℝ} (hr : 0 < r) (hsum : Summable fun s : ℕ ↦ w (s + 1) * r ^ (s + 1)) (S N : ℕ) :
    (canonicalPartition (fun s ↦ (w s : ℂ)) S N).im = 0 ∧
      0 ≤ (canonicalPartition (fun s ↦ (w s : ℂ)) S N).re ∧
      (canonicalPartition (fun s ↦ (w s : ℂ)) S N).re ≤
        (∑' s : ℕ, w (s + 1) * r ^ (s + 1)) ^ N / r ^ S := by
  let f_r : ℝ := ∑' s : ℕ, w (s + 1) * r ^ (s + 1)
  have hf_nn : 0 ≤ f_r := tsum_nonneg fun s ↦ mul_nonneg (hw (s + 1)) (pow_nonneg hr.le _)
  suffices hmain : ∀ M T : ℕ, (canonicalPartition (fun s ↦ (w s : ℂ)) T M).im = 0 ∧
      0 ≤ (canonicalPartition (fun s ↦ (w s : ℂ)) T M).re ∧
      (canonicalPartition (fun s ↦ (w s : ℂ)) T M).re * r ^ T ≤ f_r ^ M by
    obtain ⟨him, hnn, hle⟩ := hmain N S
    exact ⟨him, hnn, (le_div_iff₀ (pow_pos hr S)).mpr hle⟩
  intro M; induction M with
  | zero => intro T; cases T <;> simp [canonicalPartition_succ_zero]
  | succ M ih =>
    intro T; rw [canonicalPartition_succ_boxes]
    have him : (∑ s ∈ Finset.Icc 1 (T - M),
        (w s : ℂ) * canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, (ih (T - s)).1, mul_zero]
    have hre : (∑ s ∈ Finset.Icc 1 (T - M),
        (w s : ℂ) * canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re =
        ∑ s ∈ Finset.Icc 1 (T - M),
          w s * (canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine ⟨him, hre ▸ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw s) (ih (T - s)).2.1, ?_⟩
    rw [hre, Finset.sum_mul]
    have hstep : ∑ s ∈ Finset.Icc 1 (T - M),
        w s * (canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re * r ^ T ≤
        ∑ s ∈ Finset.Icc 1 (T - M), (w s * r ^ s) * f_r ^ M := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_le : s ≤ T := le_trans (Finset.mem_Icc.mp hs).2 (Nat.sub_le T M)
      rw [show r ^ T = r ^ s * r ^ (T - s) by rw [← pow_add, Nat.add_sub_cancel' hs_le],
        show w s * (canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re * (r ^ s * r ^ (T - s)) =
          (w s * r ^ s) * ((canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re * r ^ (T - s)) by
            ring]
      exact mul_le_mul_of_nonneg_left (ih (T - s)).2.2 (mul_nonneg (hw s) (pow_nonneg hr.le s))
    have htail : ∑ s ∈ Finset.Icc 1 (T - M), w s * r ^ s ≤ f_r := by
      rw [sum_Icc_one_eq_sum_range]
      exact hsum.sum_le_tsum (Finset.range (T - M)) fun k _ ↦
        mul_nonneg (hw (k + 1)) (pow_nonneg hr.le _)
    calc ∑ s ∈ Finset.Icc 1 (T - M),
          w s * (canonicalPartition (fun k ↦ (w k : ℂ)) (T - s) M).re * r ^ T
        ≤ (∑ s ∈ Finset.Icc 1 (T - M), w s * r ^ s) * f_r ^ M := by
          rw [Finset.sum_mul]; exact hstep
      _ ≤ f_r * f_r ^ M := mul_le_mul_of_nonneg_right htail (pow_nonneg hf_nn M)
      _ = f_r ^ (M + 1) := (pow_succ' f_r M).symm

/-- Exact closed form for unit-weight canonical allocation `w(s) = 1` (`s ≥ 1`):
`Z_{S,N} = (S - 1).choose (N - 1)` for `1 ≤ N ≤ S`. -/
theorem canonicalPartition_unit_eq_choose {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) :
    canonicalPartition (fun s ↦ if s = 0 then 0 else 1) S N = ((S - 1).choose (N - 1) : ℂ) := by
  let w : ℕ → ℂ := fun s ↦ if s = 0 then 0 else 1
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction M generalizing S with
  | zero =>
    rw [Nat.add_zero] at hNS ⊢
    rw [canonicalPartition_one_box w hNS]; simp [w, Nat.ne_of_gt hNS]
  | succ M ih =>
    rw [show 1 + (M + 1) = (1 + M) + 1 by omega, canonicalPartition_succ_boxes]
    have hsum_ih : ∑ s ∈ Finset.Icc 1 (S - (1 + M)),
        w s * canonicalPartition w (S - s) (1 + M) =
        ∑ k ∈ Finset.range (S - (1 + M)), (((k + M).choose M : ℕ) : ℂ) := by
      refine Finset.sum_bij (fun s _ ↦ S - (1 + M) - s)
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have h1 := Finset.mem_Icc.mp hs₁; have h2 := Finset.mem_Icc.mp hs₂; omega)
        (fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          exact ⟨S - (1 + M) - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun s hs ↦ ?_
      have hs' := Finset.mem_Icc.mp hs
      have hw_s : w s = 1 := ite_eq_right_iff.mpr fun h0 ↦ (by omega : False).elim
      rw [hw_s, one_mul, ih (by omega) (by omega : 1 + M ≤ S - s),
        show S - s - 1 = (S - (1 + M) - s) + M by omega, show 1 + M - 1 = M by omega]
    rw [hsum_ih]
    have hhockey : ∀ L : ℕ,
        ∑ k ∈ Finset.range L, ((k + M).choose M : ℕ) = (L + M).choose (M + 1) := by
      intro L; induction L with
      | zero => simp
      | succ L ihL =>
        rw [Finset.sum_range_succ, ihL, add_comm ((L + M).choose (M + 1)),
          ← Nat.choose_succ_succ (L + M) M, add_right_comm]
    norm_cast; rw [hhockey (S - (1 + M))]; congr 1 <;> omega

/-- Exact thermodynamic limit of `ln Z_{S,N} / N` for unit weights `w(s) = 1` (`s ≥ 1`) when
`S / N → ρ > 1`: converges to the Legendre saddle-point free energy
`Re φ(ρ) = ρ ln ρ - (ρ - 1) ln (ρ - 1)` at `z* = (ρ - 1) / ρ` (Equations (19)--(22)). -/
theorem canonicalPartition_unit_saddle_limit {ρ : ℝ} (hρ : 1 < ρ) {S : ℕ → ℕ}
    (hlim : Tendsto (fun N : ℕ ↦ (S N : ℝ) / (N : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun N : ℕ ↦
        Real.log (canonicalPartition (fun s ↦ if s = 0 then 0 else 1) (S N) N).re / (N : ℝ))
      atTop
      (𝓝 (saddlePointFreeEnergy (fun z : ℂ ↦ z / (1 - z)) (((ρ - 1) / ρ : ℝ) : ℂ) (ρ : ℂ)).re) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  let zStar : ℝ := (ρ - 1) / ρ
  have hzStar_pos : 0 < zStar := div_pos hρ1_pos hρ_pos
  have htarget : (saddlePointFreeEnergy (fun z : ℂ ↦ z / (1 - z)) (zStar : ℂ) (ρ : ℂ)).re =
      ρ * Real.log ρ - (ρ - 1) * Real.log (ρ - 1) := by
    rw [saddlePointFreeEnergy_apply, Complex.add_re, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hdiv_eq : (zStar : ℂ) / (1 - (zStar : ℂ)) = ((ρ - 1 : ℝ) : ℂ) := by
      simp only [zStar]; push_cast; field_simp [hρ_pos.ne']; ring
    rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hzStar_pos.le,
      hdiv_eq, Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hρ1_pos.le,
      Real.log_div hρ1_pos.ne' hρ_pos.ne']; ring
  rw [htarget]
  have hev_N : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ N < S N := by
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (Ioi_mem_nhds hρ)] with N hN2 hrat
    exact ⟨hN2, by exact_mod_cast (one_lt_div (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)).mp hrat⟩
  have hlog_eq : ∀ N : ℕ, 2 ≤ N → N < S N →
      Real.log (canonicalPartition (fun s ↦ if s = 0 then 0 else 1) (S N) N).re / (N : ℝ) =
        (Real.log (Stirling.stirlingSeq (S N - 1)) - Real.log (Stirling.stirlingSeq (N - 1)) -
          Real.log (Stirling.stirlingSeq (S N - N))) / (N : ℝ) +
        (1 / 2 : ℝ) * (Real.log (2 * (S N - 1 : ℕ)) - Real.log (2 * (N - 1 : ℕ)) -
          Real.log (2 * (S N - N : ℕ))) / (N : ℝ) +
        (((S N - 1 : ℕ) : ℝ) / N * Real.log (((S N - 1 : ℕ) : ℝ) / N) -
          ((N - 1 : ℕ) : ℝ) / N * Real.log (((N - 1 : ℕ) : ℝ) / N) -
          ((S N - N : ℕ) : ℝ) / N * Real.log (((S N - N : ℕ) : ℝ) / N)) := by
    intro N hN2 hNS
    rw [canonicalPartition_unit_eq_choose (by omega) hNS.le, Complex.natCast_re]
    let m₁ := S N - 1; let m₂ := N - 1; let m₃ := S N - N
    have hch : (m₁.choose m₂ : ℝ) = (m₁.factorial : ℝ) / (m₂.factorial * m₃.factorial) := by
      have h := Nat.cast_choose (K := ℝ) (show m₂ ≤ m₁ by omega)
      rwa [show m₁ - m₂ = m₃ by omega] at h
    have hlog_ch : Real.log (m₁.choose m₂ : ℝ) =
        Real.log m₁.factorial - Real.log m₂.factorial - Real.log m₃.factorial := by
      rw [hch, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), sub_sub]
    have hst : ∀ m : ℕ, 1 ≤ m → Real.log m.factorial = Real.log (Stirling.stirlingSeq m) +
        (1 / 2 : ℝ) * Real.log (2 * m) + m * Real.log m - m := fun m hm ↦ by
      have hst0 := Stirling.log_stirlingSeq_formula m
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_pos 1).ne',
        Real.log_exp] at hst0; linarith
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_div : ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) * Real.log m = (m : ℝ) * Real.log (m / N) + m * Real.log N := fun m hm ↦ by
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hN_ne]; ring
    have hm_real : (m₁ : ℝ) = (m₂ : ℝ) + (m₃ : ℝ) := by exact_mod_cast (by omega : m₁ = m₂ + m₃)
    rw [hlog_ch, hst m₁ (by omega), hst m₂ (by omega), hst m₃ (by omega),
      hlog_div m₁ (by omega), hlog_div m₂ (by omega), hlog_div m₃ (by omega)]
    have hcancel : (m₁ : ℝ) * Real.log N - m₂ * Real.log N - m₃ * Real.log N = 0 := by
      rw [hm_real]; ring
    field_simp [hN_ne]; linarith
  have hinv_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr_m1 : Tendsto (fun N : ℕ ↦ ((S N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ρ) :=
    (by simpa using hlim.sub hinv_lim :
        Tendsto (fun N : ℕ ↦ (S N : ℝ) / N - 1 / N) atTop (𝓝 ρ)).congr'
      (hev_N.mono fun N ⟨_, hNS⟩ ↦ by
        dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div])
  have hr_m2 : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.sub hinv_lim :
        Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / N) atTop (𝓝 1)).congr'
      ((eventually_ge_atTop 1).mono fun N hN1 ↦ by
        dsimp only; rw [Nat.cast_sub hN1, Nat.cast_one, sub_div,
          div_self (Nat.cast_ne_zero.mpr (by omega))])
  have hr_m3 : Tendsto (fun N : ℕ ↦ ((S N - N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (ρ - 1)) :=
    (hlim.sub_const 1).congr' (hev_N.mono fun N ⟨hN2, hNS⟩ ↦ by
      dsimp only; rw [Nat.cast_sub hNS.le, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))])
  have hm2_atTop : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ by omega⟩
  have hm1_atTop : Tendsto (fun N : ℕ ↦ S N - 1) atTop atTop :=
    tendsto_atTop_mono' atTop (hev_N.mono fun N ⟨_, hNS⟩ ↦ show N - 1 ≤ S N - 1 by omega) hm2_atTop
  have hm3_atTop : Tendsto (fun N : ℕ ↦ S N - N) atTop atTop := tendsto_natCast_atTop_iff.mp
    ((hr_m3.pos_mul_atTop hρ1_pos tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))))
  have hst_lim : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m N)) / (N : ℝ)) atTop (𝓝 0) :=
    fun m hm ↦ by
      have hst := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm)
      simpa using hst.div_atTop tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun N : ℕ ↦
      (Real.log (Stirling.stirlingSeq (S N - 1)) - Real.log (Stirling.stirlingSeq (N - 1)) -
        Real.log (Stirling.stirlingSeq (S N - N))) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [sub_div] using ((hst_lim _ hm1_atTop).sub (hst_lim _ hm2_atTop)).sub
      (hst_lim _ hm3_atTop)
  have hlogN_div : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlog_m_lim : ∀ (m : ℕ → ℕ) {L : ℝ}, 0 < L →
      Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 L) →
      Tendsto (fun N : ℕ ↦ Real.log (2 * (m N : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
    fun m L hL hm_lim ↦ by
      have hrew : ∀ᶠ N : ℕ in atTop, Real.log (2 * (m N : ℝ)) / (N : ℝ) =
          Real.log (2 * ((m N : ℝ) / (N : ℝ))) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) := by
        filter_upwards [hm_lim.eventually (Ioi_mem_nhds hL), eventually_ge_atTop 1] with N hpos hN1
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show 2 * (m N : ℝ) = (2 * ((m N : ℝ) / N)) * N by field_simp [hN_ne],
          Real.log_mul (by positivity) hN_ne, add_div]
      have hfirst : Tendsto (fun N : ℕ ↦ Real.log (2 * ((m N : ℝ) / (N : ℝ))) / (N : ℝ))
          atTop (𝓝 0) := by
        have hnum := (Real.continuousAt_log (by positivity)).tendsto.comp (hm_lim.const_mul 2)
        simpa using hnum.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (hfirst.add hlogN_div).congr' (hrew.mono fun _ h ↦ h.symm)
  have hterm2 : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * (Real.log (2 * (S N - 1 : ℕ)) - Real.log (2 * (N - 1 : ℕ)) -
        Real.log (2 * (S N - N : ℕ))) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc, sub_div] using (((hlog_m_lim _ hρ_pos hr_m1).sub
      (hlog_m_lim _ one_pos hr_m2)).sub (hlog_m_lim _ hρ1_pos hr_m3)).const_mul (1 / 2 : ℝ)
  have hterm3 : Tendsto (fun N : ℕ ↦
      (((S N - 1 : ℕ) : ℝ) / N * Real.log (((S N - 1 : ℕ) : ℝ) / N) -
        ((N - 1 : ℕ) : ℝ) / N * Real.log (((N - 1 : ℕ) : ℝ) / N) -
        ((S N - N : ℕ) : ℝ) / N * Real.log (((S N - N : ℕ) : ℝ) / N)))
      atTop (𝓝 (ρ * Real.log ρ - (ρ - 1) * Real.log (ρ - 1))) := by
    have htot := ((hr_m1.mul ((Real.continuousAt_log hρ_pos.ne').tendsto.comp hr_m1)).sub
      (hr_m2.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hr_m2))).sub
      (hr_m3.mul ((Real.continuousAt_log hρ1_pos.ne').tendsto.comp hr_m3))
    simpa [Real.log_one, mul_zero, sub_zero] using htot
  have hsum_lim := (hterm1.add hterm2).add hterm3
  rw [zero_add, zero_add] at hsum_lim
  exact hsum_lim.congr' (hev_N.mono fun N ⟨hN2, hNS⟩ ↦ (hlog_eq N hN2 hNS).symm)

/-- Single-box condensation lower bound for nonnegative weights `w`: when `1 ≤ N < S`, the `N`
configurations placing `S - N + 1` particles in one box and `1` particle in each of the remaining
`N - 1` boxes contribute `(N : ℝ) * (w (S - N + 1) * w 1 ^ (N - 1)) ≤ (Z_{S,N}).re`
(Equation (23)). -/
theorem canonicalPartition_condensation_single_box {w : ℕ → ℝ} (hw : ∀ s : ℕ, 0 ≤ w s)
    {S N : ℕ} (hN : 1 ≤ N) (hNS : N < S) :
    (N : ℝ) * (w (S - N + 1) * w 1 ^ (N - 1)) ≤
      (canonicalPartition (fun s ↦ (w s : ℂ)) S N).re := by
  let wℂ : ℕ → ℂ := fun s ↦ (w s : ℂ)
  rw [canonicalPartition_eq_sum_tuples wℂ hN S]
  let tuples := (Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 1 S)).filter
    (fun s : Fin N → ℕ ↦ ∑ i, s i = S)
  have hre : (∑ s ∈ tuples, ∏ i : Fin N, wℂ (s i)).re = ∑ s ∈ tuples, ∏ i : Fin N, w (s i) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show ∏ i : Fin N, wℂ (s i) = ((∏ i : Fin N, w (s i) : ℝ) : ℂ) by simp [wℂ],
        Complex.ofReal_re]
  rw [hre]
  let f_tup : Fin N → (Fin N → ℕ) := fun j i ↦ if i = j then S - N + 1 else 1
  have hf_inj : Function.Injective f_tup := fun j₁ j₂ heq ↦ by
    by_contra hne
    have hval := congrFun heq j₁
    simp only [f_tup, ↓reduceIte] at hval
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hval; omega
  have hf_sub : Finset.univ.image f_tup ⊆ tuples := by
    intro s hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr (by dsimp only [f_tup]; split_ifs <;> omega), ?_⟩
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f_tup j i) (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi ↦ show f_tup j i = 1 from by
        simp [f_tup, (Finset.mem_erase.mp hi).1]]
    simp [f_tup, Finset.card_erase_of_mem (Finset.mem_univ j)]; omega
  have hsum_img : ∑ s ∈ Finset.univ.image f_tup, ∏ i : Fin N, w (s i) =
      (N : ℝ) * (w (S - N + 1) * w 1 ^ (N - 1)) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hf_inj h)]
    have hterm : ∀ j : Fin N,
        ∏ i : Fin N, w (f_tup j i) = w (S - N + 1) * w 1 ^ (N - 1) := fun j ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin N ↦ w (f_tup j i)) (Finset.mem_univ j),
        Finset.prod_congr rfl fun i hi ↦
          show w (f_tup j i) = w 1 from by simp [f_tup, (Finset.mem_erase.mp hi).1]]
      simp [f_tup, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun s _ _ ↦
    Finset.prod_nonneg fun i _ ↦ hw (s i)

end Papers.arxiv_2501_14953
