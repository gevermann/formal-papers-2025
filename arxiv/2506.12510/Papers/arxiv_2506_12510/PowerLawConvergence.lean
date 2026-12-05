module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Ramponi, Sergio Scarlatti,
   "Credit risk for large portfolios of green and brown loans: extending the ASRF model",
   arXiv:2506.12510 (v1), https://arxiv.org/abs/2506.12510. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12510.Convergence
public import Papers.arxiv_2506_12510.JointLaw
public import Papers.arxiv_2506_12510.LimitDistribution
public import Papers.arxiv_2506_12510.PowerLaw
import Mathlib.Order.Filter.AtTopBot.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Non-Uniform and Power-Law Green–Brown Portfolio Asymptotics

This module combines the conditional expectation and variance–covariance machinery of
`Convergence`, the power-law concentration asymptotics of `PowerLaw`, the joint probability-space
construction of `JointLaw`, and the limiting loss density and Value-at-Risk analysis of
`LimitDistribution`. It establishes quadratic-mean, in-probability, and cumulative-distribution
convergence of green–brown credit portfolios with general non-uniform and power-law exposure
schedules (`a_b ≤ 1`, `a_g ≤ 1`) to `mixedLimitLoss`, together with a joint non-vacuity benchmark
on `(canonicalSampleSpace, canonicalMeasure)`.

## Main declarations

* `Papers.arxiv_2506_12510.segmentExposure_smul_powerLawExposure`,
  `Papers.arxiv_2506_12510.herfindahlIndex_smul_powerLawExposure`: total segment exposure and
  Herfindahl–Hirschman index of scaled power-law exposure vectors.
* `Papers.arxiv_2506_12510.greenBrownLoss_tendsto_l2_of_hhi_zero`,
  `Papers.arxiv_2506_12510.greenBrownLoss_tendstoInMeasure_of_hhi_zero`,
  `Papers.arxiv_2506_12510.greenBrownLoss_tendsto_measureReal_Iic_of_hhi_zero`: convergence to
  `mixedLimitLoss` for general non-uniform exposure sequences with vanishing segment HHIs.
* `Papers.arxiv_2506_12510.greenBrownLoss_powerLaw_tendsto_l2`,
  `Papers.arxiv_2506_12510.greenBrownLoss_powerLaw_tendstoInMeasure`,
  `Papers.arxiv_2506_12510.greenBrownLoss_powerLaw_tendsto_measureReal_Iic`: convergence to
  `mixedLimitLoss` for scaled power-law segment exposures with decay exponents $a_b, a_g \le 1$.
* `Papers.arxiv_2506_12510.canonical_powerLaw_greenBrown_benchmark`: simultaneous realization on
  `(canonicalSampleSpace, canonicalMeasure)` of joint skew-normal return laws, calibrated default
  probabilities, power-law portfolio convergence ($a_b = a_g = 3/5$), unique root existence,
  limiting loss density, and linear Value-at-Risk.
* `Papers.arxiv_2506_12510.greenBrownLoss_const_zero_rho_cdf_counterexample`: sharp boundary
  counterexample on `(canonicalSampleSpace, canonicalMeasure)` showing that at $\rho_b = \rho_g = 0$
  (where $\omega_b \rho_b + \omega_g \rho_g = 0$ under standing assumptions `(bg3)`–`(bg4)`),
  `mixedLimitLoss` is constant $1/2$ and pointwise CDF convergence fails at $\ell = 1/2 \in (0, 1)$.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2 (lines 252–436, combining Propositions 2.1 and 2.2 with power-law granularity).

## Formalization Notes

* In `arXiv:2506.12510v1`, Proposition 2.2(i) (line 369) states pointwise CDF convergence on
  $(0, 1)$ under `(bg3)`–`(bg4)` ($\rho_a \in [0, 1)$, $\delta_a \in (-1, 1)$) without excluding
  $\omega_b \rho_b + \omega_g \rho_g = 0$; `greenBrownLoss_const_zero_rho_cdf_counterexample` shows
  that pointwise CDF convergence fails at $\ell = 1/2 \in (0, 1)$ when $\rho_b = \rho_g = 0$, while
  `greenBrownLoss_tendsto_measureReal_Iic_of_hhi_zero` and
  `greenBrownLoss_powerLaw_tendsto_measureReal_Iic` establish the sharp repaired convergence under
  $\omega_b \rho_b + \omega_g \rho_g > 0$. See also `JointLaw`, `LimitDistribution`, and `PowerLaw`.
-/

public section

namespace Papers.arxiv_2506_12510

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Scaled Power-Law Segment Exposures -/

/-- Scaling `powerLawExposure N a` by `ω_a` yields segment exposure share `ω_a` whenever
`0 < N`. -/
theorem segmentExposure_smul_powerLawExposure {N : ℕ} (hN : 0 < N) (ω_a a : ℝ) :
    segmentExposure (fun i : Fin N ↦ ω_a * powerLawExposure N a i) = ω_a := by
  rw [segmentExposure_def, ← Finset.mul_sum, ← segmentExposure_def,
    segmentExposure_powerLawExposure hN, mul_one]

/-- Scaling `powerLawExposure N a` by `ω_a` scales the Herfindahl–Hirschman index by `ω_a ^ 2`. -/
theorem herfindahlIndex_smul_powerLawExposure (N : ℕ) (ω_a a : ℝ) :
    herfindahlIndex (fun i : Fin N ↦ ω_a * powerLawExposure N a i) =
      ω_a ^ 2 * powerLawHHI N a := by
  rw [herfindahlIndex_def, ← herfindahlIndex_powerLawExposure, herfindahlIndex_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_pow ω_a (powerLawExposure N a i) 2

/-! ### Non-Uniform Granular Portfolio Convergence -/

private lemma integral_greenBrownLoss_sub_mixedLimitLoss_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N_b N_g : ℕ}
    {u_b : Fin N_b → ℝ} {u_g : Fin N_g → ℝ} {ω_b ω_g : ℝ}
    (hub : segmentExposure u_b = ω_b) (hug : segmentExposure u_g = ω_g)
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZ_g : ∀ j, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep_Z : iIndepFun (Sum.elim Z_b Z_g) P)
    (hindep_sys : (fun ω (p : Fin N_b ⊕ Fin N_g) ↦ Sum.elim Z_b Z_g p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    ∫ ω, (greenBrownLoss u_b u_g
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) ω -
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2 ∂P ≤
        (1 / 4 : ℝ) * (herfindahlIndex u_b + herfindahlIndex u_g) := by
  classical
  set X₁' := hX₁.mk X₁; set X₂' := hX₂.mk X₂
  set Z_b' : Fin N_b → Ω → ℝ := fun i ↦ (hZ_b i).aemeasurable.mk (Z_b i)
  set Z_g' : Fin N_g → Ω → ℝ := fun j ↦ (hZ_g j).aemeasurable.mk (Z_g j)
  have hX₁_m : Measurable X₁' := hX₁.measurable_mk
  have hX₂_m : Measurable X₂' := hX₂.measurable_mk
  have hZb_ae : ∀ i, Z_b i =ᵐ[P] Z_b' i := fun i ↦ (hZ_b i).aemeasurable.ae_eq_mk
  have hZg_ae : ∀ j, Z_g j =ᵐ[P] Z_g' j := fun j ↦ (hZ_g j).aemeasurable.ae_eq_mk
  have hZb'_law : ∀ i, HasLaw (Z_b' i) (gaussianReal 0 1) P :=
    fun i ↦ (hZ_b i).congr (hZb_ae i).symm
  have hZg'_law : ∀ j, HasLaw (Z_g' j) (gaussianReal 0 1) P :=
    fun j ↦ (hZ_g j).congr (hZg_ae j).symm
  have hZ_sum_ae : ∀ p : Fin N_b ⊕ Fin N_g, Sum.elim Z_b Z_g p =ᵐ[P] Sum.elim Z_b' Z_g' p :=
    Sum.rec hZb_ae hZg_ae
  have hindep_Z' : iIndepFun (Sum.elim Z_b' Z_g') P := (iIndepFun_congr hZ_sum_ae).mp hindep_Z
  have hindep_sys' : (fun ω (p : Fin N_b ⊕ Fin N_g) ↦ Sum.elim Z_b' Z_g' p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁' ω, X₂' ω)) :=
    hindep_sys.congr ((eventually_all.mpr hZ_sum_ae).mono fun ω hω ↦ funext fun p ↦ hω p)
      (hX₁.ae_eq_mk.mp (hX₂.ae_eq_mk.mono fun _ h₂ h₁ ↦ by simp [X₁', X₂', h₁, h₂]))
  set D_b' := fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁' X₂' (Z_b' i))
  set D_g' := fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁' X₂' (Z_g' j))
  have hDb_m : ∀ i, MeasurableSet (D_b' i) := fun i ↦ by
    have hZm : Measurable (Z_b' i) := (hZ_b i).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_b (by simp only [borrowerReturn_def]; fun_prop)
  have hDg_m : ∀ j, MeasurableSet (D_g' j) := fun j ↦ by
    have hZm : Measurable (Z_g' j) := (hZ_g j).aemeasurable.measurable_mk
    exact measurableSet_defaultEvent K_g (by simp only [borrowerReturn_def]; fun_prop)
  have hce := condExpGiven_greenBrownLoss u_b u_g K_b K_g hρ_b hρ_g δ_b δ_g hX₁_m hX₂_m
    hZb'_law hZg'_law
    (fun i ↦ hindep_sys'.comp (measurable_pi_apply (Sum.inl i)) measurable_id)
    (fun j ↦ hindep_sys'.comp (measurable_pi_apply (Sum.inr j)) measurable_id)
  rw [hub, hug] at hce
  have hL_ae : greenBrownLoss u_b u_g
      (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) =ᵐ[P]
      greenBrownLoss u_b u_g D_b' D_g' := by
    filter_upwards [hX₁.ae_eq_mk, hX₂.ae_eq_mk, eventually_all.mpr hZb_ae,
      eventually_all.mpr hZg_ae] with ω hx₁ hx₂ hb hg
    simp only [greenBrownLoss_apply]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : ω ∈ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)) ↔
          ω ∈ D_b' i := by simp [D_b', X₁', X₂', hx₁, hx₂, hb i]
      rw [Set.indicator_apply, Set.indicator_apply, if_congr hmem rfl rfl]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : ω ∈ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)) ↔
          ω ∈ D_g' j := by simp [D_g', X₁', X₂', hx₁, hx₂, hg j]
      rw [Set.indicator_apply, Set.indicator_apply, if_congr hmem rfl rfl]
  have hae_sq : (fun ω ↦ (greenBrownLoss u_b u_g
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) ω -
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2) =ᵐ[P]
      fun ω ↦ (greenBrownLoss u_b u_g D_b' D_g' ω -
        condExpGiven (fun ω' ↦ (X₁' ω', X₂' ω')) (greenBrownLoss u_b u_g D_b' D_g') P ω) ^ 2 := by
    filter_upwards [hL_ae, hX₁.ae_eq_mk, hX₂.ae_eq_mk, hce] with ω hL hx₁ hx₂ hceω
    have hM : mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω =
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁' X₂' ω := by simp [X₁', X₂', hx₁, hx₂]
    rw [hL, hM, ← hceω]
  rw [integral_congr_ae hae_sq]
  have hcov : ∀ p q : Fin N_b ⊕ Fin N_g, p ≠ q →
      ∫ ω, condCovGiven (fun ω' ↦ (X₁' ω', X₂' ω'))
        ((Sum.elim D_b' D_g' p).indicator 1) ((Sum.elim D_b' D_g' q).indicator 1) P ω ∂P = 0 := by
    intro p q hpq
    have hpair := hindep_sys'.comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))
      measurable_id
    have hZZ := hindep_Z'.indepFun hpq
    cases p <;> cases q <;> exact integral_condCovGiven_defaultEvent_borrowerReturn ‹_› ‹_›
      _ _ _ _ hX₁_m hX₂_m (by solve_by_elim) (by solve_by_elim) hZZ hpair
  exact integral_greenBrownLoss_sub_condExp_sq_le P u_b u_g hX₁_m hX₂_m hDb_m hDg_m hcov

private lemma memLp_diff_mixedLimitLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    (ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hZ_b : ∀ i, AEMeasurable (Z_b i) P) (hZ_g : ∀ j, AEMeasurable (Z_g j) P) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ greenBrownLoss u_b u_g
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) ω -
      mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) p P := by
  have hD : ∀ q : Fin N_b ⊕ Fin N_g, NullMeasurableSet
      (Sum.elim (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j))) q) P := by
    rintro (i | j)
    · have hm : AEMeasurable (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)) P := by
        have := hZ_b i; rw [borrowerReturn_def]; fun_prop
      rw [Sum.elim_inl, defaultEvent_def]; exact hm.nullMeasurable measurableSet_Iic
    · have hm : AEMeasurable (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)) P := by
        have := hZ_g j; rw [borrowerReturn_def]; fun_prop
      rw [Sum.elim_inr, defaultEvent_def]; exact hm.nullMeasurable measurableSet_Iic
  have hL : MemLp (greenBrownLoss u_b u_g
      (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j)))) p P := by
    rw [funext (greenBrownLoss_eq_sum_sum u_b u_g _ _)]
    exact memLp_finsetSum Finset.univ fun q _ ↦
      (memLp_indicator_const p (hD q) (1 : ℝ) (Or.inr (measure_ne_top P _))).const_mul _
  have hseg : ∀ (K ρ δ : ℝ), MemLp (fun ω ↦ condLossCurve K ρ (systematicFactor δ X₁ X₂ ω)) p P :=
    fun K ρ δ ↦ by
      have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
          x).continuousAt
      have hcont : Continuous (condLossCurve K ρ) := by
        rw [condLossCurve_def]; exact hcdf.comp (by rw [condDefaultThreshold_def]; fun_prop)
      have hsys : AEMeasurable (systematicFactor δ X₁ X₂) P := by
        rw [systematicFactor_def]; fun_prop
      refine MemLp.of_bound ((hcont.measurable.comp_aemeasurable hsys).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ ?_)
      have hIcc := condLossCurve_mem_Icc K ρ (systematicFactor δ X₁ X₂ ω)
      rw [Real.norm_of_nonneg hIcc.1]; exact hIcc.2
  have hM : MemLp (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) p P := by
    rw [mixedLimitLoss_def]
    exact ((hseg K_b ρ_b δ_b).const_mul ω_b).add ((hseg K_g ρ_g δ_g).const_mul ω_g)
  exact hL.sub hM

/-- Quadratic-mean convergence of green–brown portfolio loss to `mixedLimitLoss` for general
non-uniform exposure schedules whose segment exposures eventually equal `ω_b, ω_g` and whose
segment Herfindahl–Hirschman indices converge to zero. -/
theorem greenBrownLoss_tendsto_l2_of_hhi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u_b : (N : ℕ × ℕ) → Fin N.1 → ℝ}
    {u_g : (N : ℕ × ℕ) → Fin N.2 → ℝ} {ω_b ω_g : ℝ}
    (hub : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_b N) = ω_b)
    (hug : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_g N) = ω_g)
    (hhhi_b : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_b N)) atTop (𝓝 0))
    (hhhi_g : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_g N)) atTop (𝓝 0))
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    Tendsto (fun N : ℕ × ℕ ↦
      ∫ ω, (greenBrownLoss (u_b N) (u_g N)
          (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
          (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun N : ℕ × ℕ ↦ (1 / 4 : ℝ) * (herfindahlIndex (u_b N) + herfindahlIndex (u_g N)))
      atTop (𝓝 0) := by
    have h0 := (hhhi_b.add hhhi_g).const_mul (1 / 4 : ℝ)
    rwa [add_zero, mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hub, hug] with N hb hg
  exact integral_greenBrownLoss_sub_mixedLimitLoss_sq_le hb hg K_b K_g hρ_b hρ_g δ_b δ_g
    hX₁ hX₂ (hZ_b N) (hZ_g N) (hindep_Z N) (hindep_sys N)

/-- Convergence in probability of green–brown portfolio loss to `mixedLimitLoss` for general
non-uniform exposure schedules with vanishing segment Herfindahl–Hirschman indices. -/
theorem greenBrownLoss_tendstoInMeasure_of_hhi_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u_b : (N : ℕ × ℕ) → Fin N.1 → ℝ}
    {u_g : (N : ℕ × ℕ) → Fin N.2 → ℝ} {ω_b ω_g : ℝ}
    (hub : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_b N) = ω_b)
    (hug : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_g N) = ω_g)
    (hhhi_b : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_b N)) atTop (𝓝 0))
    (hhhi_g : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_g N)) atTop (𝓝 0))
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) (δ_b δ_g : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    TendstoInMeasure P
      (fun N : ℕ × ℕ ↦ greenBrownLoss (u_b N) (u_g N)
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))))
      atTop (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) := by
  have hl2 := greenBrownLoss_tendsto_l2_of_hhi_zero hub hug hhhi_b hhhi_g K_b K_g
    hρ_b hρ_g δ_b δ_g hX₁ hX₂ hZ_b hZ_g hindep_Z hindep_sys
  have hmem : ∀ N : ℕ × ℕ, MemLp (fun ω ↦ greenBrownLoss (u_b N) (u_g N)
      (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) 2 P := fun N ↦
    memLp_diff_mixedLimitLoss P (u_b N) (u_g N) ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g hX₁ hX₂
      (fun i ↦ (hZ_b N i).aemeasurable) (fun j ↦ (hZ_g N j).aemeasurable) 2
  have hzero : TendstoInMeasure P (fun N : ℕ × ℕ ↦ fun ω ↦ greenBrownLoss (u_b N) (u_g N)
      (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
      (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by simp) ?_
    have h1 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at hc
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hc
    refine (h1.comp hl2).congr fun N ↦ ?_
    simp only [Function.comp_apply, sub_zero, (hmem N).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by simp), ENNReal.toReal_ofNat]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  rw [tendstoInMeasure_iff_norm] at hzero ⊢
  exact fun ε hε ↦ by simpa only [Pi.zero_apply, sub_zero] using hzero ε hε

/-- Pointwise CDF convergence of non-uniform green–brown portfolio losses to `mixedLimitLoss`
under vanishing segment Herfindahl–Hirschman indices and $\omega_b \rho_b + \omega_g \rho_g > 0$. -/
theorem greenBrownLoss_tendsto_measureReal_Iic_of_hhi_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u_b : (N : ℕ × ℕ) → Fin N.1 → ℝ} {u_g : (N : ℕ × ℕ) → Fin N.2 → ℝ}
    {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g)
    (hub : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_b N) = ω_b)
    (hug : ∀ᶠ N : ℕ × ℕ in atTop, segmentExposure (u_g N) = ω_g)
    (hhhi_b : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_b N)) atTop (𝓝 0))
    (hhhi_g : Tendsto (fun N : ℕ × ℕ ↦ herfindahlIndex (u_g N)) atTop (𝓝 0))
    (K_b K_g : ℝ) {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1)
    (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1) {δ_b δ_g : ℝ}
    (hδ_b : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδ_g : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : 0 < ω_b * ρ_b + ω_g * ρ_g) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P) (hindep_X : X₁ ⟂ᵢ[P] X₂)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) (ℓ : ℝ) :
    Tendsto (fun N : ℕ × ℕ ↦ P.real {ω | greenBrownLoss (u_b N) (u_g N)
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω ≤ ℓ})
      atTop (𝓝 (P.real {ω | mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω ≤ ℓ})) := by
  have : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  set L_N : ℕ × ℕ → Ω → ℝ := fun N ↦ greenBrownLoss (u_b N) (u_g N)
    (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
    (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j)))
  set L_mix : Ω → ℝ := mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂
  have hLmix_m : AEMeasurable L_mix P := by
    have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
        x).continuousAt
    have hc (K ρ : ℝ) : Continuous (condLossCurve K ρ) := by
      rw [condLossCurve_def]; exact hcdf.comp (by rw [condDefaultThreshold_def]; fun_prop)
    have hs (δ : ℝ) : AEMeasurable (systematicFactor δ X₁ X₂) P := by
      have := hX₁.aemeasurable; have := hX₂.aemeasurable; rw [systematicFactor_def]; fun_prop
    rw [show L_mix = mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ from rfl,
      mixedLimitLoss_def]
    exact (((hc K_b ρ_b).measurable.comp_aemeasurable (hs δ_b)).const_mul ω_b).add
      (((hc K_g ρ_g).measurable.comp_aemeasurable (hs δ_g)).const_mul ω_g)
  have hLN_m : ∀ N, AEMeasurable (L_N N) P := fun N ↦ by
    have hd := (memLp_diff_mixedLimitLoss P (u_b N) (u_g N) ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g
      hX₁.aemeasurable hX₂.aemeasurable (fun i ↦ (hZ_b N i).aemeasurable)
      (fun j ↦ (hZ_g N j).aemeasurable) 1).aestronglyMeasurable.aemeasurable
    have heq : L_N N = fun ω ↦ (L_N N ω - L_mix ω) + L_mix ω := by ext ω; ring
    rw [heq]; exact hd.add hLmix_m
  have hcont := (continuous_cdf_mixedLimitLoss hω_b hω_g K_b K_g hρ_b hρ_g hδ_b hδ_g hpos
    hX₁ hX₂ hindep_X).continuousAt (x := ℓ)
  have hcdf := ((greenBrownLoss_tendstoInMeasure_of_hhi_zero hub hug hhhi_b hhhi_g K_b K_g
    hρ_b hρ_g δ_b δ_g hX₁.aemeasurable hX₂.aemeasurable hZ_b hZ_g
    hindep_Z hindep_sys).tendstoInDistribution hLN_m).tendsto_cdf_of_continuousAt hcont
  rw [Measure.cdf_map P L_mix hLmix_m ℓ] at hcdf
  exact hcdf.congr fun N ↦ Measure.cdf_map P (L_N N) (hLN_m N) ℓ

/-! ### Power-Law Portfolio Convergence ($a_b \le 1$, $a_g \le 1$) and Canonical Benchmark -/

private lemma tendsto_herfindahlIndex_powerLaw_fst (ω_b : ℝ) {a_b : ℝ} (hab : a_b ≤ 1) :
    Tendsto (fun N : ℕ × ℕ ↦
      herfindahlIndex (fun i : Fin N.1 ↦ ω_b * powerLawExposure N.1 a_b i)) atTop (𝓝 0) := by
  have hfst : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop :=
    (@prod_atTop_atTop_eq ℕ ℕ _ _) ▸ tendsto_fst
  simp_rw [herfindahlIndex_smul_powerLawExposure]
  simpa [mul_zero] using ((tendsto_powerLawHHI_zero_of_le_one hab).comp hfst).const_mul (ω_b ^ 2)

private lemma tendsto_herfindahlIndex_powerLaw_snd (ω_g : ℝ) {a_g : ℝ} (hag : a_g ≤ 1) :
    Tendsto (fun N : ℕ × ℕ ↦
      herfindahlIndex (fun j : Fin N.2 ↦ ω_g * powerLawExposure N.2 a_g j)) atTop (𝓝 0) := by
  have hsnd : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop :=
    (@prod_atTop_atTop_eq ℕ ℕ _ _) ▸ tendsto_snd
  simp_rw [herfindahlIndex_smul_powerLawExposure]
  simpa [mul_zero] using ((tendsto_powerLawHHI_zero_of_le_one hag).comp hsnd).const_mul (ω_g ^ 2)

private lemma eventually_segmentExposure_powerLaw_fst (ω_b a_b : ℝ) :
    ∀ᶠ N : ℕ × ℕ in atTop,
      segmentExposure (fun i : Fin N.1 ↦ ω_b * powerLawExposure N.1 a_b i) = ω_b := by
  filter_upwards [eventually_ge_atTop (1, 1)] with N hN
  exact segmentExposure_smul_powerLawExposure hN.1 ω_b a_b

private lemma eventually_segmentExposure_powerLaw_snd (ω_g a_g : ℝ) :
    ∀ᶠ N : ℕ × ℕ in atTop,
      segmentExposure (fun j : Fin N.2 ↦ ω_g * powerLawExposure N.2 a_g j) = ω_g := by
  filter_upwards [eventually_ge_atTop (1, 1)] with N hN
  exact segmentExposure_smul_powerLawExposure hN.2 ω_g a_g

/-- Quadratic-mean convergence of green–brown portfolio loss with scaled power-law exposures
$u_i^b = \omega_b i^{-a_b} / C_{N_b}$, $u_j^g = \omega_g j^{-a_g} / C_{N_g}$ to `mixedLimitLoss`
whenever $a_b \le 1$ and $a_g \le 1$. -/
theorem greenBrownLoss_powerLaw_tendsto_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ω_b ω_g K_b K_g : ℝ) {a_b a_g : ℝ} (hab : a_b ≤ 1) (hag : a_g ≤ 1)
    {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    Tendsto (fun N : ℕ × ℕ ↦
      ∫ ω, (greenBrownLoss (fun i : Fin N.1 ↦ ω_b * powerLawExposure N.1 a_b i)
          (fun j : Fin N.2 ↦ ω_g * powerLawExposure N.2 a_g j)
          (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
          (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω -
        mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω) ^ 2 ∂P) atTop (𝓝 0) :=
  greenBrownLoss_tendsto_l2_of_hhi_zero (eventually_segmentExposure_powerLaw_fst ω_b a_b)
    (eventually_segmentExposure_powerLaw_snd ω_g a_g)
    (tendsto_herfindahlIndex_powerLaw_fst ω_b hab)
    (tendsto_herfindahlIndex_powerLaw_snd ω_g hag)
    K_b K_g hρ_b hρ_g δ_b δ_g hX₁ hX₂ hZ_b hZ_g hindep_Z hindep_sys

/-- Convergence in probability of green–brown portfolio loss with scaled power-law exposures to
`mixedLimitLoss` whenever $a_b \le 1$ and $a_g \le 1$. -/
theorem greenBrownLoss_powerLaw_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ω_b ω_g K_b K_g : ℝ) {a_b a_g : ℝ} (hab : a_b ≤ 1) (hag : a_g ≤ 1)
    {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (δ_b δ_g : ℝ) {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) :
    TendstoInMeasure P
      (fun N : ℕ × ℕ ↦ greenBrownLoss (fun i : Fin N.1 ↦ ω_b * powerLawExposure N.1 a_b i)
        (fun j : Fin N.2 ↦ ω_g * powerLawExposure N.2 a_g j)
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))))
      atTop (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂) :=
  greenBrownLoss_tendstoInMeasure_of_hhi_zero (eventually_segmentExposure_powerLaw_fst ω_b a_b)
    (eventually_segmentExposure_powerLaw_snd ω_g a_g)
    (tendsto_herfindahlIndex_powerLaw_fst ω_b hab)
    (tendsto_herfindahlIndex_powerLaw_snd ω_g hag)
    K_b K_g hρ_b hρ_g δ_b δ_g hX₁ hX₂ hZ_b hZ_g hindep_Z hindep_sys

/-- Pointwise CDF convergence of green–brown portfolio losses with scaled power-law exposures
($a_b \le 1$, $a_g \le 1$) to `mixedLimitLoss` under $\omega_b \rho_b + \omega_g \rho_g > 0$. -/
theorem greenBrownLoss_powerLaw_tendsto_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω_b ω_g : ℝ} (hω_b : 0 ≤ ω_b) (hω_g : 0 ≤ ω_g) (K_b K_g : ℝ)
    {a_b a_g : ℝ} (hab : a_b ≤ 1) (hag : a_g ≤ 1)
    {ρ_b ρ_g : ℝ} (hρ_b : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρ_g : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    {δ_b δ_g : ℝ} (hδ_b : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδ_g : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : 0 < ω_b * ρ_b + ω_g * ρ_g) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P) (hindep_X : X₁ ⟂ᵢ[P] X₂)
    {Z_b : (N : ℕ × ℕ) → Fin N.1 → Ω → ℝ} {Z_g : (N : ℕ × ℕ) → Fin N.2 → Ω → ℝ}
    (hZ_b : ∀ N i, HasLaw (Z_b N i) (gaussianReal 0 1) P)
    (hZ_g : ∀ N j, HasLaw (Z_g N j) (gaussianReal 0 1) P)
    (hindep_Z : ∀ N, iIndepFun (Sum.elim (Z_b N) (Z_g N)) P)
    (hindep_sys : ∀ N, (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦ Sum.elim (Z_b N) (Z_g N) p ω) ⟂ᵢ[P]
      (fun ω ↦ (X₁ ω, X₂ ω))) (ℓ : ℝ) :
    Tendsto (fun N : ℕ × ℕ ↦ P.real {ω |
      greenBrownLoss (fun i : Fin N.1 ↦ ω_b * powerLawExposure N.1 a_b i)
        (fun j : Fin N.2 ↦ ω_g * powerLawExposure N.2 a_g j)
        (fun i ↦ defaultEvent K_b (borrowerReturn ρ_b δ_b X₁ X₂ (Z_b N i)))
        (fun j ↦ defaultEvent K_g (borrowerReturn ρ_g δ_g X₁ X₂ (Z_g N j))) ω ≤ ℓ})
      atTop (𝓝 (P.real {ω | mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω ≤ ℓ})) :=
  greenBrownLoss_tendsto_measureReal_Iic_of_hhi_zero hω_b hω_g
    (eventually_segmentExposure_powerLaw_fst ω_b a_b)
    (eventually_segmentExposure_powerLaw_snd ω_g a_g)
    (tendsto_herfindahlIndex_powerLaw_fst ω_b hab)
    (tendsto_herfindahlIndex_powerLaw_snd ω_g hag)
    K_b K_g hρ_b hρ_g hδ_b hδ_g hpos hX₁ hX₂ hindep_X hZ_b hZ_g hindep_Z hindep_sys ℓ

/-- Joint intended-domain benchmark on `(canonicalSampleSpace, canonicalMeasure)` at representative
European-bank parameters ($\omega_b = 3/4$, $\omega_g = 1/4$, $\rho_b = 3/20$, $\rho_g = 1/10$,
$\delta = 1/2$, $p_b = 1/50$, $p_g = 1/100$, power-law exponent $a = 3/5$, confidence
$\beta = 99/100$), simultaneously inhabiting the joint skew-normal return law, calibrated segment
default probabilities, power-law $L^2$ and CDF convergence, unique root existence, semi-analytical
density, and Value-at-Risk linearity. -/
theorem canonical_powerLaw_greenBrown_benchmark :
    let K_b := defaultThreshold (3 / 20) (1 / 2) (1 / 50)
    let K_g := defaultThreshold (1 / 10) (1 / 2) (1 / 100)
    let L_mix := mixedLimitLoss (3 / 4) (1 / 4) K_b K_g (3 / 20) (1 / 10) (1 / 2) (1 / 2)
      canonicalX₁ canonicalX₂
    (∀ N_b N_g : ℕ,
      HasLaw
        (greenBrownReturnVec (3 / 20) (1 / 10) (1 / 2) (1 / 2) canonicalX₁ canonicalX₂
          (fun i : Fin N_b ↦ canonicalZb i) (fun j : Fin N_g ↦ canonicalZg j))
        (ProbabilityTheory.multivariateSkewNormalMeasure 0
          (totalCorrMatrix N_b N_g (3 / 20) (1 / 10) (1 / 2) (1 / 2))
          (jointSkewShape N_b N_g (3 / 20) (1 / 10) (1 / 2) (1 / 2)))
        canonicalMeasure) ∧
    (∀ i : ℕ, canonicalMeasure.real (defaultEvent K_b
      (borrowerReturn (3 / 20) (1 / 2) canonicalX₁ canonicalX₂ (canonicalZb i))) = 1 / 50) ∧
    (∀ j : ℕ, canonicalMeasure.real (defaultEvent K_g
      (borrowerReturn (1 / 10) (1 / 2) canonicalX₁ canonicalX₂ (canonicalZg j))) = 1 / 100) ∧
    (∀ ℓ : ℝ, Tendsto (fun N : ℕ × ℕ ↦ canonicalMeasure.real {ω |
      greenBrownLoss (fun i : Fin N.1 ↦ (3 / 4 : ℝ) * powerLawExposure N.1 (3 / 5) i)
        (fun j : Fin N.2 ↦ (1 / 4 : ℝ) * powerLawExposure N.2 (3 / 5) j)
        (fun i ↦ defaultEvent K_b
          (borrowerReturn (3 / 20) (1 / 2) canonicalX₁ canonicalX₂ (canonicalZb i)))
        (fun j ↦ defaultEvent K_g
          (borrowerReturn (1 / 10) (1 / 2) canonicalX₁ canonicalX₂ (canonicalZg j))) ω ≤ ℓ})
      atTop (𝓝 (canonicalMeasure.real {ω | L_mix ω ≤ ℓ}))) ∧
    (∀ ℓ ∈ Set.Ioo (0 : ℝ) 1,
      ∃! x : ℝ, commonLimitCurve (3 / 4) (1 / 4) K_b K_g (3 / 20) (1 / 10) x = ℓ) ∧
    HasPDF L_mix canonicalMeasure volume ∧
    (pdf L_mix canonicalMeasure volume =ᵐ[volume]
      fun ℓ ↦ ENNReal.ofReal
        (mixedLimitDensity (3 / 4) (1 / 4) K_b K_g (3 / 20) (1 / 10) (1 / 2) ℓ)) ∧
    rvValueAtRisk canonicalMeasure (99 / 100) L_mix =
      (3 / 4 : ℝ) * condLossCurve K_b (3 / 20)
          (rvValueAtRisk canonicalMeasure (1 - 99 / 100)
            (systematicFactor (1 / 2) canonicalX₁ canonicalX₂)) +
        (1 / 4 : ℝ) * condLossCurve K_g (1 / 10)
          (rvValueAtRisk canonicalMeasure (1 - 99 / 100)
            (systematicFactor (1 / 2) canonicalX₁ canonicalX₂)) := by
  intro K_b K_g L_mix
  have hρb : (3 / 20 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρg : (1 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpb : (1 / 50 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpg : (1 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinh := canonical_greenBrown_model_inhabited hρb hρg hδ hδ hpb hpg
  have hindep_X : canonicalX₁ ⟂ᵢ[canonicalMeasure] canonicalX₂ := by
    let emb : Fin 2 → (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ) := ![Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ())]
    have hemb : Function.Injective emb := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
    have hi := iIndepFun_canonical.precomp hemb
    exact hi.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hindep_Z : ∀ N : ℕ × ℕ, iIndepFun
      (Sum.elim (fun i : Fin N.1 ↦ canonicalZb i) (fun j : Fin N.2 ↦ canonicalZg j))
      canonicalMeasure := fun N ↦ by
    let g : Fin N.1 ⊕ Fin N.2 → (Unit ⊕ Unit) ⊕ (Fin N.1 ⊕ Fin N.2) := Sum.inr
    convert (iIndepFun_canonical_fin N.1 N.2).precomp Sum.inr_injective using 1
    ext (i | j) ω <;> rfl
  have hindep_sys : ∀ N : ℕ × ℕ,
      (fun ω (p : Fin N.1 ⊕ Fin N.2) ↦
        Sum.elim (fun i : Fin N.1 ↦ canonicalZb i) (fun j : Fin N.2 ↦ canonicalZg j) p ω)
        ⟂ᵢ[canonicalMeasure] (fun ω ↦ (canonicalX₁ ω, canonicalX₂ ω)) := fun N ↦ by
    let ι := (Unit ⊕ Unit) ⊕ (Fin N.1 ⊕ Fin N.2)
    let S : Finset ι := Finset.univ.image Sum.inr
    let T : Finset ι := {Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ())}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro q hq ht
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      simp [T] at ht
    have hf_meas : ∀ q : ι, AEMeasurable
        (Sum.elim (Sum.elim (fun _ : Unit ↦ canonicalX₁) (fun _ : Unit ↦ canonicalX₂))
          (Sum.elim (fun i : Fin N.1 ↦ canonicalZb i) (fun j : Fin N.2 ↦ canonicalZg j)) q)
        canonicalMeasure := by
      rintro ((⟨⟩ | ⟨⟩) | (i | j))
      exacts [hasLaw_canonicalX₁.aemeasurable, hasLaw_canonicalX₂.aemeasurable,
        (hasLaw_canonicalZb i).aemeasurable, (hasLaw_canonicalZg j).aemeasurable]
    have hST := (iIndepFun_canonical_fin N.1 N.2).indepFun_finset₀ S T hdisj hf_meas
    let φ : (S → ℝ) → Fin N.1 ⊕ Fin N.2 → ℝ :=
      fun u p ↦ u ⟨Sum.inr p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
    let ψ : (T → ℝ) → ℝ × ℝ :=
      fun v ↦ (v ⟨Sum.inl (Sum.inl ()), by simp [T]⟩, v ⟨Sum.inl (Sum.inr ()), by simp [T]⟩)
    have hφ : Measurable φ := Measurable.of_eval fun p ↦ measurable_pi_apply _
    have hψ : Measurable ψ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    convert hST.comp hφ hψ using 1
    · ext ω (i | j) <;> rfl
    · ext ω <;> rfl
  refine ⟨hinh.1, fun i ↦ (hinh.2.1 i).2, fun j ↦ (hinh.2.2 j).2,
    fun ℓ ↦ greenBrownLoss_powerLaw_tendsto_measureReal_Iic (by norm_num) (by norm_num) K_b K_g
      (by norm_num) (by norm_num) hρb hρg hδ hδ (by norm_num) hasLaw_canonicalX₁
      hasLaw_canonicalX₂ hindep_X (fun _ i ↦ hasLaw_canonicalZb i)
      (fun _ j ↦ hasLaw_canonicalZg j) hindep_Z hindep_sys ℓ,
    fun ℓ hℓ ↦ existsUnique_root_commonLimitCurve (by norm_num) (by norm_num) (by norm_num)
      hρb hρg (Or.inr (by norm_num)) (Or.inr (by norm_num)) K_b K_g hℓ,
    hasPDF_mixedLimitLoss (by norm_num) (by norm_num) (by norm_num) hρb hρg
      (Or.inr (by norm_num)) (Or.inr (by norm_num)) hδ K_b K_g hasLaw_canonicalX₁
      hasLaw_canonicalX₂ hindep_X,
    pdf_mixedLimitLoss_ae_eq (by norm_num) (by norm_num) (by norm_num) hρb hρg
      (Or.inr (by norm_num)) (Or.inr (by norm_num)) hδ K_b K_g hasLaw_canonicalX₁
      hasLaw_canonicalX₂ hindep_X,
    rvValueAtRisk_mixedLimitLoss (by norm_num) (by norm_num) hρb.1 hρg.1 hδ K_b K_g
      hasLaw_canonicalX₁ hasLaw_canonicalX₂ hindep_X ⟨by norm_num, by norm_num⟩⟩

/-! ### Zero-Correlation Boundary Counterexample for Pointwise CDF Convergence -/

private lemma measurableSet_oddMajority (n : ℕ) :
    MeasurableSet {v : Fin (2 * n + 1) → ℝ |
      ((2 * n + 1 : ℕ) : ℝ) / 2 <
        ∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i)} := by
  refine measurableSet_lt measurable_const ?_
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

private lemma oddMajority_neg_iff {n : ℕ} {v : Fin (2 * n + 1) → ℝ} (hv : ∀ i, v i ≠ 0) :
    (((2 * n + 1 : ℕ) : ℝ) / 2 <
        ∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (-v i)) ↔
      ¬ (((2 * n + 1 : ℕ) : ℝ) / 2 <
        ∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i)) := by
  classical
  have hsum : ∀ w : Fin (2 * n + 1) → ℝ,
      (∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (w i)) =
        ((Finset.univ.filter fun i : Fin (2 * n + 1) ↦ w i ≤ 0).card : ℝ) := by
    intro w
    simp [Set.indicator_apply, Finset.sum_boole]
  rw [hsum (fun i ↦ -v i), hsum v]
  set c := (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ v i ≤ 0).card
  set c' := (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ -v i ≤ 0).card
  have hcard : c + c' = 2 * n + 1 := by
    have hc1 : c = ∑ i : Fin (2 * n + 1), if v i ≤ 0 then 1 else 0 := by
      simp [c, Finset.sum_boole]
    have hc2 : c' = ∑ i : Fin (2 * n + 1), if -v i ≤ 0 then 1 else 0 := by
      simp [c', Finset.sum_boole]
    rw [hc1, hc2, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin (2 * n + 1),
        (if v i ≤ 0 then 1 else 0) + (if -v i ≤ 0 then 1 else 0) = 1 := by
      intro i
      by_cases hle : v i ≤ 0
      · have hgt : ¬ (-v i ≤ 0) := fun hneg ↦ hv i (le_antisymm hle (by linarith))
        simp [hle, hgt]
      · have hneg : -v i ≤ 0 := by linarith [not_le.mp hle]
        simp [hle, hneg]
    simp_rw [hpt]
    simp
  have hiff : ∀ k : ℕ, ((2 * n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) ↔ 2 * n + 1 < 2 * k := by
    intro k
    constructor
    · intro hk
      have hk' : ((2 * n + 1 : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := by
        push_cast at hk ⊢
        linarith
      exact_mod_cast hk'
    · intro hk
      have hk' : ((2 * n + 1 : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at hk' ⊢
      linarith
  rw [hiff c', hiff c]
  omega

private lemma canonicalMeasure_oddMajority_eq_half (n : ℕ)
    (idx : Fin (2 * n + 1) → (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ)) :
    canonicalMeasure.real ((fun ω : canonicalSampleSpace ↦ fun i : Fin (2 * n + 1) ↦ ω (idx i)) ⁻¹'
      {v : Fin (2 * n + 1) → ℝ |
        ((2 * n + 1 : ℕ) : ℝ) / 2 <
          ∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i)}) = 1 / 2 := by
  set φ : canonicalSampleSpace → Fin (2 * n + 1) → ℝ := fun ω i ↦ ω (idx i)
  set A : Set (Fin (2 * n + 1) → ℝ) := {v | ((2 * n + 1 : ℕ) : ℝ) / 2 <
    ∑ i : Fin (2 * n + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i)}
  set E : Set canonicalSampleSpace := φ ⁻¹' A
  have hφ_meas : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply (idx i)
  have hE_meas : MeasurableSet E := (measurableSet_oddMajority n).preimage hφ_meas
  let negMap : canonicalSampleSpace → canonicalSampleSpace := fun ω q ↦ -ω q
  have hneg_mp : MeasurePreserving negMap canonicalMeasure canonicalMeasure := by
    refine ⟨Measurable.of_eval fun q ↦ (measurable_pi_apply q).neg, ?_⟩
    rw [canonicalMeasure_def,
      Measure.infinitePi_map_pi (μ := fun _ ↦ gaussianReal 0 1) (hf := fun _ ↦ measurable_neg)]
    congr 1
    funext _
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hneg_eq : canonicalMeasure.real (negMap ⁻¹' E) = canonicalMeasure.real E := by
    rw [Measure.real, hneg_mp.measure_preimage hE_meas.nullMeasurableSet, Measure.real]
  have hzero : ∀ i : Fin (2 * n + 1), ∀ᵐ ω ∂canonicalMeasure, ω (idx i) ≠ 0 := by
    intro i
    rw [ae_iff]
    have hmeas_zero : canonicalMeasure {ω : canonicalSampleSpace | ω (idx i) = 0} = 0 := by
      change canonicalMeasure ((fun ω : canonicalSampleSpace ↦ ω (idx i)) ⁻¹' {0}) = 0
      rw [← Measure.map_apply (measurable_pi_apply (idx i)) (measurableSet_singleton 0),
        canonicalMeasure_def, Measure.infinitePi_map_eval]
      exact gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
        Real.volume_singleton
    simpa only [not_not] using hmeas_zero
  have hae_compl : negMap ⁻¹' E =ᵐ[canonicalMeasure] Eᶜ := by
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    exact oddMajority_neg_iff hω
  have hcompl_eq : canonicalMeasure.real (negMap ⁻¹' E) = canonicalMeasure.real Eᶜ :=
    measureReal_congr hae_compl
  have hsum := measureReal_add_measureReal_compl (μ := canonicalMeasure) hE_meas
  rw [probReal_univ] at hsum
  linarith

private lemma indepFun_canonicalZb_canonicalZg (N_b N_g : ℕ) :
    (fun ω (i : Fin N_b) ↦ canonicalZb i ω) ⟂ᵢ[canonicalMeasure]
      (fun ω (j : Fin N_g) ↦ canonicalZg j ω) := by
  let ι := (Unit ⊕ Unit) ⊕ (Fin N_b ⊕ Fin N_g)
  let S : Finset ι := Finset.univ.image fun i : Fin N_b ↦ (Sum.inr (Sum.inl i) : ι)
  let T : Finset ι := Finset.univ.image fun j : Fin N_g ↦ (Sum.inr (Sum.inr j) : ι)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro q hq ht
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨j, _, hj⟩
    cases hj
  have hf_meas : ∀ q : ι, AEMeasurable
      (Sum.elim (Sum.elim (fun _ : Unit ↦ canonicalX₁) (fun _ : Unit ↦ canonicalX₂))
        (Sum.elim (fun i : Fin N_b ↦ canonicalZb i) (fun j : Fin N_g ↦ canonicalZg j)) q)
      canonicalMeasure := by
    rintro ((⟨⟩ | ⟨⟩) | (i | j))
    exacts [hasLaw_canonicalX₁.aemeasurable, hasLaw_canonicalX₂.aemeasurable,
      (hasLaw_canonicalZb i).aemeasurable, (hasLaw_canonicalZg j).aemeasurable]
  have hST := (iIndepFun_canonical_fin N_b N_g).indepFun_finset₀ S T hdisj hf_meas
  let φ : (S → ℝ) → Fin N_b → ℝ :=
    fun u i ↦ u ⟨Sum.inr (Sum.inl i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let ψ : (T → ℝ) → Fin N_g → ℝ :=
    fun v j ↦ v ⟨Sum.inr (Sum.inr j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  convert hST.comp hφ hψ using 1
  · ext ω i; rfl
  · ext ω j; rfl

/-- Sharp zero-correlation boundary counterexample on `(canonicalSampleSpace, canonicalMeasure)`:
for $\omega_b = 3/4$, $\omega_g = 1/4$, $\rho_b = \rho_g = 0 \in [0, 1)$, and
$\delta_b = \delta_g = 0 \in (-1, 1)$, the limiting loss `mixedLimitLoss` is identically $1/2$,
whereas for all odd segment sizes $(2k + 1, 2m + 1)$ the finite-portfolio CDF at $\ell = 1/2$ is
bounded above by $3/4$, so pointwise CDF convergence fails at $\ell = 1/2 \in (0, 1)$. -/
theorem greenBrownLoss_const_zero_rho_cdf_counterexample :
    (0 : ℝ) < 3 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (3 / 4 : ℝ) + 1 / 4 = 1 ∧
      (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ ω, mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω = 1 / 2) ∧
      canonicalMeasure.real
        {ω | mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω ≤ 1 / 2} = 1 ∧
      (∀ k m : ℕ,
        canonicalMeasure.real {ω |
          greenBrownLoss (fun _ : Fin (2 * k + 1) ↦ (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
            (fun _ : Fin (2 * m + 1) ↦ (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
            (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
            (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
            ω ≤ 1 / 2} ≤ 3 / 4) ∧
      ¬ Tendsto (fun N : ℕ × ℕ ↦ canonicalMeasure.real {ω |
          greenBrownLoss (fun _ : Fin N.1 ↦ (3 / 4 : ℝ) / (N.1 : ℝ))
            (fun _ : Fin N.2 ↦ (1 / 4 : ℝ) / (N.2 : ℝ))
            (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
            (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
            ω ≤ 1 / 2})
        atTop
        (𝓝 (canonicalMeasure.real
          {ω | mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω ≤ 1 / 2})) := by
  have hLmix :
      ∀ ω, mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω = 1 / 2 :=
    fun ω ↦ by
      simp only [mixedLimitLoss_apply, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
      norm_num
  have hLmix_prob : canonicalMeasure.real
      {ω | mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω ≤ 1 / 2} = 1 := by
    have hset :
        {ω | mixedLimitLoss (3 / 4) (1 / 4) 0 0 0 0 0 0 canonicalX₁ canonicalX₂ ω ≤ 1 / 2} =
        Set.univ := by
      ext ω
      rw [Set.mem_ofPred_eq, hLmix ω]
      simp
    rw [hset, probReal_univ]
  have hbound : ∀ k m : ℕ,
      canonicalMeasure.real {ω |
        greenBrownLoss (fun _ : Fin (2 * k + 1) ↦ (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
          (fun _ : Fin (2 * m + 1) ↦ (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
          (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
          (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
          ω ≤ 1 / 2} ≤ 3 / 4 := by
    intro k m
    set φ_b : canonicalSampleSpace → Fin (2 * k + 1) → ℝ := fun ω i ↦ canonicalZb i ω
    set φ_g : canonicalSampleSpace → Fin (2 * m + 1) → ℝ := fun ω j ↦ canonicalZg j ω
    have hφb_eq : φ_b = fun ω i ↦ ω (Sum.inr (Sum.inl (i : ℕ))) := by
      ext ω i; exact canonicalZb_apply i ω
    have hφg_eq : φ_g = fun ω j ↦ ω (Sum.inr (Sum.inr (j : ℕ))) := by
      ext ω j; exact canonicalZg_apply j ω
    set A_k : Set (Fin (2 * k + 1) → ℝ) := {v | ((2 * k + 1 : ℕ) : ℝ) / 2 <
      ∑ i : Fin (2 * k + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v i)}
    set A_m : Set (Fin (2 * m + 1) → ℝ) := {v | ((2 * m + 1 : ℕ) : ℝ) / 2 <
      ∑ j : Fin (2 * m + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (v j)}
    set E_b : Set canonicalSampleSpace := φ_b ⁻¹' A_k
    set E_g : Set canonicalSampleSpace := φ_g ⁻¹' A_m
    have hEb : canonicalMeasure.real E_b = 1 / 2 := by
      change canonicalMeasure.real (φ_b ⁻¹' A_k) = 1 / 2
      rw [hφb_eq]
      exact canonicalMeasure_oddMajority_eq_half k fun i ↦ Sum.inr (Sum.inl (i : ℕ))
    have hEg : canonicalMeasure.real E_g = 1 / 2 := by
      change canonicalMeasure.real (φ_g ⁻¹' A_m) = 1 / 2
      rw [hφg_eq]
      exact canonicalMeasure_oddMajority_eq_half m fun j ↦ Sum.inr (Sum.inr (j : ℕ))
    have hinter_meas : MeasurableSet (E_b ∩ E_g) := by
      have hφb : Measurable φ_b := by
        rw [hφb_eq]
        exact Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr (Sum.inl (i : ℕ)))
      have hφg : Measurable φ_g := by
        rw [hφg_eq]
        exact Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr (Sum.inr (j : ℕ)))
      exact ((measurableSet_oddMajority k).preimage hφb).inter
        ((measurableSet_oddMajority m).preimage hφg)
    have hinter : canonicalMeasure.real (E_b ∩ E_g) = 1 / 4 := by
      have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_canonicalZb_canonicalZg (2 * k + 1) (2 * m + 1))) A_k A_m
        (measurableSet_oddMajority k) (measurableSet_oddMajority m)
      have hreal : canonicalMeasure.real (E_b ∩ E_g) =
          canonicalMeasure.real E_b * canonicalMeasure.real E_g := by
        change (canonicalMeasure (φ_b ⁻¹' A_k ∩ φ_g ⁻¹' A_m)).toReal =
          (canonicalMeasure (φ_b ⁻¹' A_k)).toReal * (canonicalMeasure (φ_g ⁻¹' A_m)).toReal
        rw [hmul, ENNReal.toReal_mul]
      rw [hreal, hEb, hEg]
      norm_num
    have hsub : {ω |
        greenBrownLoss (fun _ : Fin (2 * k + 1) ↦ (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
          (fun _ : Fin (2 * m + 1) ↦ (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
          (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
          (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
          ω ≤ 1 / 2} ⊆ (E_b ∩ E_g)ᶜ := by
      intro ω hω ⟨hb, hg⟩
      have hkb : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have hmg : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hterm_b : ∀ i : Fin (2 * k + 1),
          (defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i))).indicator
            (1 : canonicalSampleSpace → ℝ) ω =
            (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (canonicalZb i ω) := by
        intro i
        have hset :
            defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)) =
              canonicalZb i ⁻¹' Set.Iic (0 : ℝ) := by
          ext ω'
          rw [mem_defaultEvent_iff, borrowerReturn_apply, Set.mem_preimage, Set.mem_Iic]
          norm_num
        rw [hset]
        rfl
      have hterm_g : ∀ j : Fin (2 * m + 1),
          (defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j))).indicator
            (1 : canonicalSampleSpace → ℝ) ω =
            (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (canonicalZg j ω) := by
        intro j
        have hset :
            defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)) =
              canonicalZg j ⁻¹' Set.Iic (0 : ℝ) := by
          ext ω'
          rw [mem_defaultEvent_iff, borrowerReturn_apply, Set.mem_preimage, Set.mem_Iic]
          norm_num
        rw [hset]
        rfl
      have hloss_gt : (1 / 2 : ℝ) <
          greenBrownLoss (fun _ : Fin (2 * k + 1) ↦ (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
            (fun _ : Fin (2 * m + 1) ↦ (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
            (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
            (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
            ω := by
        rw [greenBrownLoss_apply]
        simp_rw [hterm_b, hterm_g, ← Finset.mul_sum]
        have hb' : (3 / 8 : ℝ) < ((3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) *
            ∑ i : Fin (2 * k + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (canonicalZb i ω) := by
          have h1 := mul_lt_mul_of_pos_left hb (show (0 : ℝ) < (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
            by positivity)
          have h2 : ((3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) / 2) =
            3 / 8 := by
            field_simp [hkb.ne']
            ring
          linarith
        have hg' : (1 / 8 : ℝ) < ((1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) *
            ∑ j : Fin (2 * m + 1), (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (canonicalZg j ω) := by
          have h1 := mul_lt_mul_of_pos_left hg (show (0 : ℝ) < (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
            by positivity)
          have h2 : ((1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) / 2) =
            1 / 8 := by
            field_simp [hmg.ne']
            ring
          linarith
        linarith
      exact not_lt.mpr hω hloss_gt
    calc canonicalMeasure.real {ω |
          greenBrownLoss (fun _ : Fin (2 * k + 1) ↦ (3 / 4 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
            (fun _ : Fin (2 * m + 1) ↦ (1 / 4 : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
            (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
            (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
            ω ≤ 1 / 2}
        ≤ canonicalMeasure.real (E_b ∩ E_g)ᶜ := measureReal_mono hsub
      _ = 1 - canonicalMeasure.real (E_b ∩ E_g) := by
        rw [measureReal_compl hinter_meas, probReal_univ]
      _ = 3 / 4 := by rw [hinter]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hLmix, hLmix_prob, hbound, ?_⟩
  intro ht
  rw [hLmix_prob] at ht
  have hev : ∀ᶠ N : ℕ × ℕ in atTop,
      (3 / 4 : ℝ) < canonicalMeasure.real {ω |
        greenBrownLoss (fun _ : Fin N.1 ↦ (3 / 4 : ℝ) / (N.1 : ℝ))
          (fun _ : Fin N.2 ↦ (1 / 4 : ℝ) / (N.2 : ℝ))
          (fun i ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZb i)))
          (fun j ↦ defaultEvent 0 (borrowerReturn 0 0 canonicalX₁ canonicalX₂ (canonicalZg j)))
          ω ≤ 1 / 2} :=
    ht.eventually (Ioi_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  have hgt := hN₀ (2 * N₀.1 + 1, 2 * N₀.2 + 1) ⟨by omega, by omega⟩
  have hle := hbound N₀.1 N₀.2
  linarith

end Papers.arxiv_2506_12510
