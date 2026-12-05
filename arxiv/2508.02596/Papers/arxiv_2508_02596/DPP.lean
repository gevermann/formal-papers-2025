module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.StrategyConcatenation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Unconditional Proof of the Dynamic Programming Principle (`arXiv:2508.02596`, §3.3)

Proves `DynamicProgrammingPrinciple` (`\eqref{DPP}`) unconditionally from standard Lean axioms:
1. `optimalValueConstant_solvesHJB`: direct verification that the closed-form power ansatz
   `powerValueReal p.γ (optimalValueConstant p)` solves `\eqref{HJB3}` classically on `(0, ∞)`.
2. `dynamicProgrammingPrinciple`:
   * Upper bound (`⨅ ≤ valueDisutility`): stopping the discounted Itô process
     `e^{-ρ s} V_opt(X*_s)` along the proportional optimal feedback strategy `(c*, π*, X*)`
     eliminates the zero-mean `BrownianIntegrable` stochastic integral at horizon `h` and yields
     `valueDisutility(x)` via `CoxHuang.valueDisutility_eq_ofReal_optimal`.
   * Lower bound (`valueDisutility ≤ ⨅`): for any admissible `(c, π, X)` and bounded stopping
     time `σ ≤ h`, if `P(X_σ ≤ 0) > 0` then `CoxHuang.valueDisutility_eq_top_of_nonpos` drives
     the DPP integral to `⊤`; otherwise `concatStrategy_isAdmissible` produces a valid
     continuation `(chat, πhat) ∈ 𝒜(x)` whose disutility splits via `lintegral_nnvolume_split_at`,
     time-shifts via `lintegral_nnvolume_Ioi_add`, and factors via the Strong Markov identity
     `lintegral_stopped_mul_shiftedBrownian_eq` into the DPP integrand.

## Main declarations

* `Papers.«arxiv-2508.02596».optimalValueConstant_solvesHJB`
* `Papers.«arxiv-2508.02596».dynamicProgrammingPrinciple`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.3,
  `\eqref{DPP}`): `dynamicProgrammingPrinciple`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_Ioc_exp_lt_top (R : ℝ≥0) (a : ℝ) :
    (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) < ⊤ := by
  let M : ℝ := Real.exp (|a| * (R : ℝ))
  have hle : (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) ≤
      ∫⁻ _ in Ioc 0 R, ENNReal.ofReal M ∂nnvolume := by
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    calc a * (t : ℝ) ≤ |a| * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) t.coe_nonneg
      _ ≤ |a| * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (abs_nonneg a)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, nnvolume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

private lemma lintegral_nnvolume_exp_mul_of_neg {ν : ℝ} (hν : ν < 0) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (ν * (t : ℝ))) ∂nnvolume) =
      ENNReal.ofReal ((-ν)⁻¹) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t))
      (Real.exp (ν * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (ν * t)) (Real.exp (ν * x) * ν) x := by
      simpa [id_eq] using ((hasDerivAt_id x).const_mul ν).exp
    convert hd.const_mul ν⁻¹ using 1
    field_simp [hν.ne]
  have htend : Tendsto (fun t : ℝ ↦ ν⁻¹ * Real.exp (ν * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (ν * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hν tendsto_id)
    simpa using h0.const_mul ν⁻¹
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (ν * x)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend
  have hval : (∫ x in Ioi (0 : ℝ), Real.exp (ν * x)) = (-ν)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend]
    simp [inv_neg]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici (0 : ℝ)) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (ν * x))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hcongr : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ν * x)) :=
    setLIntegral_congr Ioi_ae_eq_Ici.symm
  rw [← lintegral_map' hmeas.aemeasurable NNReal.continuous_coe.aemeasurable, hmap, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioi (.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private lemma nnvolume_ae_pos : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
  rw [ae_iff]
  have heq : {s : ℝ≥0 | ¬(0 : ℝ≥0) < s} = {(0 : ℝ≥0)} := by
    ext s
    simp [nonpos_iff_eq_zero]
  rw [heq]
  exact measure_singleton (0 : ℝ≥0)

private lemma setLIntegral_Ioi_zero (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Ioi (0 : ℝ≥0), f s ∂nnvolume) = ∫⁻ s : ℝ≥0, f s ∂nnvolume := by
  rw [← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr_ae (nnvolume_ae_pos.mono fun s hs ↦ Set.indicator_of_mem hs f)

private lemma measurable_stoppedConsumptionIntegral {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (p : MertonParams) {c : ℝ≥0 → Ω → ℝ} (hc : IsLocL1Control ℱ P c)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0)) :
    Measurable (fun ω ↦ ∫⁻ s in stoppingHorizonSet (σ ω),
      ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) := by
  have hm_set : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) ≤ σ q.2} :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
      (hσ.measurable'.comp measurable_snd)
  have hm_c : Measurable (Function.uncurry c) := (hc.1.mono ℱ.predictable_le_prod).measurable
  have hm_fn : Measurable (fun q : ℝ≥0 × Ω ↦
      ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (c q.1 q.2)) := by
    refine ((Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp measurable_fst))).ennreal_ofReal).mul ?_
    simp only [crraNegDisutility_def]
    refine Measurable.ite (measurableSet_le hm_c measurable_const) measurable_const ?_
    exact ((hm_c.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
  have heq : (fun ω ↦ ∫⁻ s in stoppingHorizonSet (σ ω),
        ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) =
      fun ω ↦ ∫⁻ s in Ioc 0 h,
        {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) ≤ σ q.2}.indicator
          (fun q ↦ ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) *
            crraNegDisutility p.γ (c q.1 q.2)) (s, ω) ∂nnvolume := by
    ext ω
    have hsub : stoppingHorizonSet (σ ω) ⊆ Ioc 0 h := fun s hs ↦ by
      rw [stoppingHorizonSet_def] at hs
      exact ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hσ_le ω))⟩
    rw [← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator (measurableSet_stoppingHorizonSet (σ ω))]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs0 : 0 < s
    · by_cases hsσ : (s : WithTop ℝ≥0) ≤ σ ω
      · have hm1 : s ∈ stoppingHorizonSet (σ ω) := by
          rw [stoppingHorizonSet_def]
          exact ⟨WithTop.coe_pos.mpr hs0, hsσ⟩
        have hm2 : s ∈ Ioc 0 h := hsub hm1
        rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, Set.indicator_of_mem hsσ]
      · have hm1 : s ∉ stoppingHorizonSet (σ ω) := by
          rw [stoppingHorizonSet_def]
          exact fun hm ↦ hsσ hm.2
        rw [Set.indicator_of_notMem hm1]
        by_cases hm2 : s ∈ Ioc 0 h
        · rw [Set.indicator_of_mem hm2, Set.indicator_of_notMem hsσ]
        · rw [Set.indicator_of_notMem hm2]
    · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
      subst hs_eq0
      have h0_not : (0 : ℝ≥0) ∉ Ioc 0 h := by simp
      have h0_not_stop : (0 : ℝ≥0) ∉ stoppingHorizonSet (σ ω) := by
        rw [stoppingHorizonSet_def]
        exact fun hm ↦ lt_irrefl (0 : WithTop ℝ≥0) hm.1
      rw [Set.indicator_of_notMem h0_not_stop, Set.indicator_of_notMem h0_not]
  rw [heq]
  exact (hm_fn.indicator hm_set).lintegral_prod_left'

end PrivateHelpers

section DPPTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Direct algebraic verification that `powerValueReal p.γ (optimalValueConstant p)` is a
classical solution of `\eqref{HJB3}` on `(0, ∞)`. -/
theorem optimalValueConstant_solvesHJB (p : MertonParams) :
    SolvesHJBClassical p.r p.lam p.ρ p.γ (powerValueReal p.γ (optimalValueConstant p)) := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  let a : ℝ := optimalValueConstant p
  have ha : 0 < a := optimalValueConstant_pos p
  refine ⟨contDiffOn_powerValueReal p.hγ, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · change 0 < deriv (powerValueReal p.γ a) x
    rw [deriv_powerValueReal p.hγ hx]
    exact mul_pos ha (Real.rpow_pos_of_pos hx _)
  · change deriv (deriv (powerValueReal p.γ a)) x < 0
    rw [deriv_deriv_powerValueReal p.hγ hx]
    have hpos : 0 < a * p.γ * x ^ (-p.γ - 1) :=
      mul_pos (mul_pos ha hγ0) (Real.rpow_pos_of_pos hx _)
    linarith
  · have ha_pow : a ^ ((p.γ - 1) / p.γ) = a * optimalConsumptionProp p := by
      rw [optimalConsumptionProp_def]
      dsimp only [a]
      conv_rhs => lhs; rw [← Real.rpow_one (optimalValueConstant p)]
      rw [← Real.rpow_add ha]
      congr 2
      field_simp [hγ0.ne']
      ring
    rw [hamiltonianMax_powerValueReal p.r p.lam p.hγ ha hx, ha_pow, optimalConsumptionProp_eq,
      powerValueReal_def]
    field_simp [hγ0.ne', h1γ]
    ring

private lemma dpp_upper_bound {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) {h : ℝ≥0}
    (τ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Ω → WithTop ℝ≥0)
    (hτ_spec : ∀ c π X, IsLocL1Control ℱ P c → IsLocL2Control ℱ P π →
      IsWealthProcess ℱ W P p.r p.σ p.lam x c π X → (∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω) →
      IsStoppingTime ℱ (τ c π X) ∧ ∀ ω, τ c π X ω ≤ (h : WithTop ℝ≥0)) :
    ⨅ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ)
      (_ : IsLocL1Control ℱ P c) (_ : IsLocL2Control ℱ P π)
      (_ : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X)
      (_ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω),
      ∫⁻ ω,
        ((∫⁻ s in stoppingHorizonSet (τ c π X ω),
          ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) +
        ENNReal.ofReal (Real.exp (-p.ρ * ((τ c π X ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X (τ c π X) ω)) ∂P ≤
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  let c₀ : ℝ := optimalConsumptionProp p
  let π₀ : ℝ := optimalPortfolioProp p
  let a : ℝ := optimalValueConstant p
  have ha_pos : 0 < a := optimalValueConstant_pos p
  have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
  let Xopt : ℝ≥0 → Ω → ℝ := proportionalWealth p.r p.σ p.lam x c₀ π₀ W
  let copt : ℝ≥0 → Ω → ℝ := fun t ω ↦ c₀ * Xopt t ω
  let πopt : ℝ≥0 → Ω → ℝ := fun t ω ↦ π₀ * Xopt t ω
  have hadm := proportionalStrategy_isAdmissible hW hcW hWp p.r p.σ p.lam hx.le hc₀_pos.le π₀
  have hXopt := proportionalWealth_isWealthProcess hW hcW hWp p.r p.σ p.lam x c₀ π₀
  have hXopt_pos : ∀ s ω, 0 < Xopt s ω :=
    proportionalWealth_pos hx p.r p.σ p.lam c₀ π₀ W
  let σ : Ω → WithTop ℝ≥0 := τ copt πopt Xopt
  obtain ⟨hσ, hσ_le⟩ := hτ_spec copt πopt Xopt hadm.1 hadm.2.1 hXopt
    (.of_forall fun ω t ↦ (hXopt_pos t ω).le)
  refine iInf_le_of_le copt (iInf_le_of_le πopt (iInf_le_of_le Xopt
    (iInf_le_of_le hadm.1 (iInf_le_of_le hadm.2.1 (iInf_le_of_le hXopt
      (iInf_le_of_le (.of_forall fun ω t ↦ (hXopt_pos t ω).le) ?_))))))
  let V : ℝ → ℝ := powerValueReal p.γ a
  have hV_c2 : ContDiffOn ℝ 2 V (Ioi 0) := contDiffOn_powerValueReal p.hγ
  have hV_meas : Measurable V := by
    have heq : V = fun y : ℝ ↦ a * y ^ (1 - p.γ) / (1 - p.γ) := by
      ext y; exact powerValueReal_def p.γ a y
    rw [heq]
    exact (measurable_const.mul (measurable_id.pow_const (1 - p.γ))).div_const (1 - p.γ)
  have hV_neg : ∀ {y : ℝ}, 0 < y → V y < 0 := fun {y} hy ↦ by
    dsimp only [V]
    rw [powerValueReal_def]
    exact div_neg_of_pos_of_neg (mul_pos ha_pos (Real.rpow_pos_of_pos hy _)) (by linarith [p.hγ])
  have hcomp := hXopt.2.comp_contDiffOn isOpen_Ioi hV_c2 hV_meas
    (.of_forall fun ω s ↦ hXopt_pos s ω)
  have hdisc := itoProcess_exp_mul hcomp (-p.ρ)
  have hstop_disc := hdisc.stoppedProcess hσ
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-p.ρ * (s : ℝ)) * (deriv V (Xopt s ω) * (p.σ * πopt s ω))
  let μhat : ℝ := p.r + p.σ * p.lam * π₀ - c₀
  let σhat : ℝ := p.σ * π₀
  have hH_expr : ∀ s ω,
      H s ω = Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xopt s ω) ^ (1 - p.γ) := by
    intro s ω
    have hXs : 0 < Xopt s ω := hXopt_pos s ω
    have hd1 : deriv V (Xopt s ω) = a * (Xopt s ω) ^ (-p.γ) :=
      deriv_powerValueReal p.hγ hXs
    have hpow : (Xopt s ω) ^ (-p.γ) * Xopt s ω = (Xopt s ω) ^ (1 - p.γ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Xopt s ω)]
      rw [← Real.rpow_add hXs]
      congr 1
      ring
    have hσπ : p.σ * π₀ = p.lam / p.γ := by
      dsimp only [π₀]
      rw [optimalPortfolioProp_def]
      field_simp [p.hσ.ne', hγ0.ne']
    dsimp only [H, πopt]
    rw [hd1]
    calc Real.exp (-p.ρ * (s : ℝ)) * (a * (Xopt s ω) ^ (-p.γ) * (p.σ * (π₀ * Xopt s ω)))
        = Real.exp (-p.ρ * (s : ℝ)) * (a * (p.σ * π₀) * ((Xopt s ω) ^ (-p.γ) * Xopt s ω)) := by
          ring
      _ = Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xopt s ω) ^ (1 - p.γ) := by
          rw [hσπ, hpow]
          ring
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine ⟨hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable, fun R ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
      memLp_two_iff_integrable_sq (f := Function.uncurry H)
        ((hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable.aestronglyMeasurable)]
    have hmeas_X : Measurable (Function.uncurry Xopt) :=
      (hXopt.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    let C₀ : ℝ := (a * (p.lam / p.γ)) ^ 2
    have hC₀_nn : 0 ≤ C₀ := sq_nonneg _
    have hsq_eq : ∀ s ω,
        H s ω ^ 2 = Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xopt s ω) ^ (2 * (1 - p.γ)) := by
      intro s ω
      have hXs : 0 < Xopt s ω := hXopt_pos s ω
      rw [hH_expr s ω]
      have hpow2 : ((Xopt s ω) ^ (1 - p.γ)) ^ (2 : ℕ) = (Xopt s ω) ^ (2 * (1 - p.γ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXs.le]
        congr 1
        push_cast
        ring
      have hexp2 : (Real.exp (-p.ρ * (s : ℝ))) ^ (2 : ℕ) = Real.exp (-2 * p.ρ * (s : ℝ)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc (Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xopt s ω) ^ (1 - p.γ)) ^ 2
          = (Real.exp (-p.ρ * (s : ℝ))) ^ (2 : ℕ) * (a * (p.lam / p.γ)) ^ 2 *
              ((Xopt s ω) ^ (1 - p.γ)) ^ (2 : ℕ) := by ring
        _ = Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xopt s ω) ^ (2 * (1 - p.γ)) := by
            rw [hexp2, hpow2]
    have hmeas_sq : Measurable (fun q : ℝ≥0 × Ω ↦ (Function.uncurry H q) ^ 2) := by
      have heq_fn : (fun q : ℝ≥0 × Ω ↦ (Function.uncurry H q) ^ 2) =
          fun q ↦ Real.exp (-2 * p.ρ * (q.1 : ℝ)) * C₀ * (Xopt q.1 q.2) ^ (2 * (1 - p.γ)) := by
        ext q
        exact hsq_eq q.1 q.2
      rw [heq_fn]
      exact ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).mul_const C₀).mul
        (hmeas_X.pow_const (2 * (1 - p.γ)))
    refine ⟨hmeas_sq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas_sq.eNorm.aemeasurable]
    let μ₂ : ℝ :=
      -2 * p.ρ + (2 * (1 - p.γ) * μhat + 2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2)
    have hslice (s : ℝ≥0) :
        (∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P) =
          ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ))) := by
      have hnn : ∀ ω, 0 ≤
          Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xopt s ω) ^ (2 * (1 - p.γ)) := fun ω ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hC₀_nn)
          (Real.rpow_pos_of_pos (hXopt_pos s ω) _).le
      have hint : Integrable
          (fun ω ↦ Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xopt s ω) ^ (2 * (1 - p.γ))) P :=
        (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          x μhat σhat (2 * (1 - p.γ)) s).const_mul _
      have henorm : (∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P) =
          ∫⁻ ω, ENNReal.ofReal
            (Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xopt s ω) ^ (2 * (1 - p.γ))) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [Function.uncurry_apply_pair, hsq_eq s ω, Real.eNorm_eq_ofReal (hnn ω)]
      rw [henorm, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
        integral_const_mul]
      simp_rw [Xopt, proportionalWealth_def]
      rw [hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion
        x μhat σhat (2 * (1 - p.γ)) s]
      congr 1
      calc Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ *
            (x ^ (2 * (1 - p.γ)) *
              Real.exp ((2 * (1 - p.γ) * μhat +
                2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2) * (s : ℝ)))
          = C₀ * x ^ (2 * (1 - p.γ)) *
              (Real.exp (-2 * p.ρ * (s : ℝ)) *
                Real.exp ((2 * (1 - p.γ) * μhat +
                  2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2) * (s : ℝ))) := by ring
        _ = C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ)) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [μ₂]
            ring
    calc (∫⁻ s in Ioc 0 R, ∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P ∂nnvolume)
        = ∫⁻ s in Ioc 0 R,
            ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ))) ∂nnvolume :=
          setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hslice s
      _ = ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ))) *
            ∫⁻ s in Ioc 0 R, ENNReal.ofReal (Real.exp (μ₂ * (s : ℝ))) ∂nnvolume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀_nn (Real.rpow_pos_of_pos hx _).le)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_lt_top R μ₂)
  let Hσ : ℝ≥0 → Ω → ℝ := fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H s ω else 0
  have hHσ_bi : BrownianIntegrable ℱ P Hσ := hH_bi.ite_le hσ
  obtain ⟨hHσ_int, hHσ_zero⟩ := integrable_and_integral_localItoIntegral_eq_zero hW hcW hHσ_bi h
  have hsol := optimalValueConstant_solvesHJB p
  have hdrift_eq : ∀ (s : ℝ≥0) (ω : Ω),
      Real.exp (-p.ρ * (s : ℝ)) *
        (-p.ρ * V (Xopt s ω) +
          (deriv V (Xopt s ω) * (p.r * Xopt s ω + p.σ * p.lam * πopt s ω - copt s ω) +
            (1 / 2) * deriv (deriv V) (Xopt s ω) * (p.σ * πopt s ω) ^ 2)) =
        Real.exp (-p.ρ * (s : ℝ)) * ((copt s ω) ^ (1 - p.γ) / (p.γ - 1)) := by
    intro s ω
    have hXs : 0 < Xopt s ω := hXopt_pos s ω
    have hd1 : deriv V (Xopt s ω) = a * (Xopt s ω) ^ (-p.γ) := deriv_powerValueReal p.hγ hXs
    have hd1_pos : 0 < deriv V (Xopt s ω) := by
      rw [hd1]; exact mul_pos ha_pos (Real.rpow_pos_of_pos hXs _)
    have hd2 : deriv (deriv V) (Xopt s ω) = -(a * p.γ * (Xopt s ω) ^ (-p.γ - 1)) :=
      deriv_deriv_powerValueReal p.hγ hXs
    have hd2_neg : deriv (deriv V) (Xopt s ω) < 0 := by
      rw [hd2]
      have hpos : 0 < a * p.γ * (Xopt s ω) ^ (-p.γ - 1) :=
        mul_pos (mul_pos ha_pos hγ0) (Real.rpow_pos_of_pos hXs _)
      linarith
    have hc_max : copt s ω = optimalConsumptionFeedback p.γ (deriv V (Xopt s ω)) := by
      dsimp only [copt, c₀]
      rw [optimalConsumptionFeedback_def, optimalConsumptionProp_def, hd1,
        Real.mul_rpow ha_pos.le (Real.rpow_pos_of_pos hXs _).le, ← Real.rpow_mul hXs.le]
      congr 2
      have hexp : -p.γ * -(1 / p.γ) = 1 := by field_simp [hγ0.ne']
      rw [hexp, Real.rpow_one]
    have hπ_max : πopt s ω =
        optimalPortfolioFeedback p.σ p.lam (deriv V (Xopt s ω)) (deriv (deriv V) (Xopt s ω)) := by
      dsimp only [πopt, π₀]
      rw [optimalPortfolioProp_def, optimalPortfolioFeedback_def, hd1, hd2]
      have hpow : (Xopt s ω) ^ (-p.γ) / (Xopt s ω) ^ (-p.γ - 1) = Xopt s ω := by
        rw [← Real.rpow_sub hXs]
        have hexp : -p.γ - (-p.γ - 1) = 1 := by ring
        rw [hexp, Real.rpow_one]
      calc p.lam / (p.σ * p.γ) * Xopt s ω
          = p.lam / (p.σ * p.γ) * ((Xopt s ω) ^ (-p.γ) / (Xopt s ω) ^ (-p.γ - 1)) := by rw [hpow]
        _ = -(p.lam * (a * (Xopt s ω) ^ (-p.γ)) /
              (p.σ * -(a * p.γ * (Xopt s ω) ^ (-p.γ - 1)))) := by
            field_simp [ha_pos.ne', p.hσ.ne', hγ0.ne']
    have hcv_max :
        hamiltonianCV p.r p.σ p.lam p.γ (Xopt s ω) (deriv V (Xopt s ω))
          (deriv (deriv V) (Xopt s ω)) (copt s ω) (πopt s ω) = p.ρ * V (Xopt s ω) := by
      rw [hc_max, hπ_max, hamiltonianCV_eq_hamiltonianMax_at_feedback p.r p.σ p.lam p.γ
        (Xopt s ω) (deriv V (Xopt s ω)) (deriv (deriv V) (Xopt s ω)) p.hσ p.hγ hd1_pos hd2_neg]
      exact (hsol.2 (Xopt s ω) hXs).2.2.symm
    rw [hamiltonianCV_def] at hcv_max
    have hlin :
        -p.ρ * V (Xopt s ω) +
          (deriv V (Xopt s ω) * (p.r * Xopt s ω + p.σ * p.lam * πopt s ω - copt s ω) +
            (1 / 2) * deriv (deriv V) (Xopt s ω) * (p.σ * πopt s ω) ^ 2) =
        (copt s ω) ^ (1 - p.γ) / (p.γ - 1) := by
      have hsub : -((copt s ω) ^ (1 - p.γ) / (1 - p.γ)) =
          (copt s ω) ^ (1 - p.γ) / (p.γ - 1) := by
        field_simp [h1γ, hγ1.ne']
        ring
      linarith
    rw [hlin]
  let A : Ω → ℝ := fun ω ↦ ∫ s in stoppingHorizonSet (σ ω),
    Real.exp (-p.ρ * (s : ℝ)) * ((copt s ω) ^ (1 - p.γ) / (p.γ - 1)) ∂nnvolume
  let T₁ : Ω → ℝ := fun ω ↦ Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) * (-V (stoppedValue Xopt σ ω))
  have hae_AT : ∀ᵐ ω ∂P, A ω + T₁ ω = -V x - hW.localItoIntegral Hσ h ω := by
    filter_upwards [hstop_disc.eq_indist, hXopt.1] with ω hω hX0
    have hωh := hω h
    have hge_h : σ ω ≤ (h : WithTop ℝ≥0) := hσ_le ω
    have hstop_h : stoppedProcess
        (fun (s : ℝ≥0) ω' ↦ Real.exp (-p.ρ * (s : ℝ)) * V (Xopt s ω')) σ h ω =
        Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) * V (stoppedValue Xopt σ ω) := by
      rw [stoppedProcess_eq_of_ge hge_h]
      rfl
    have hstop_0 : stoppedProcess
        (fun (s : ℝ≥0) ω' ↦ Real.exp (-p.ρ * (s : ℝ)) * V (Xopt s ω')) σ 0 ω = V x := by
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω := bot_le
      rw [stoppedProcess_eq_of_le h0le]
      dsimp only [Xopt]
      rw [hX0]
      simp
    have hint_eq : (∫ s in Ioc 0 h,
          (if (s : WithTop ℝ≥0) ≤ σ ω then
            Real.exp (-p.ρ * (s : ℝ)) *
              (-p.ρ * V (Xopt s ω) +
                (deriv V (Xopt s ω) * (p.r * Xopt s ω + p.σ * p.lam * πopt s ω - copt s ω) +
                  (1 / 2) * deriv (deriv V) (Xopt s ω) * (p.σ * πopt s ω) ^ 2))
          else 0) ∂nnvolume) = A ω := by
      have hsub : stoppingHorizonSet (σ ω) ⊆ Ioc 0 h := fun s hs ↦ by
        rw [stoppingHorizonSet_def] at hs
        exact ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hσ_le ω))⟩
      dsimp only [A]
      rw [← integral_indicator measurableSet_Ioc,
        ← integral_indicator (measurableSet_stoppingHorizonSet (σ ω))]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs0 : 0 < s
      · by_cases hsσ : (s : WithTop ℝ≥0) ≤ σ ω
        · have hs_mem : s ∈ stoppingHorizonSet (σ ω) := by
            rw [stoppingHorizonSet_def]
            exact ⟨WithTop.coe_pos.mpr hs0, hsσ⟩
          have hs_ioc : s ∈ Ioc 0 h := hsub hs_mem
          rw [Set.indicator_of_mem hs_ioc, Set.indicator_of_mem hs_mem,
            ite_eq_left hsσ, hdrift_eq s ω]
        · have hs_nmem : s ∉ stoppingHorizonSet (σ ω) := by
            rw [stoppingHorizonSet_def]
            exact fun hmem ↦ hsσ hmem.2
          rw [Set.indicator_of_notMem hs_nmem]
          by_cases hs_ioc : s ∈ Ioc 0 h
          · rw [Set.indicator_of_mem hs_ioc, ite_eq_right hsσ]
          · rw [Set.indicator_of_notMem hs_ioc]
      · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
        subst hs_eq0
        have h0_not : (0 : ℝ≥0) ∉ Ioc 0 h := by simp
        have h0_not_stop : (0 : ℝ≥0) ∉ stoppingHorizonSet (σ ω) := by
          rw [stoppingHorizonSet_def]
          exact fun hm ↦ lt_irrefl (0 : WithTop ℝ≥0) hm.1
        rw [Set.indicator_of_notMem h0_not_stop, Set.indicator_of_notMem h0_not]
    rw [hstop_h, hstop_0, hint_eq] at hωh
    dsimp only [T₁]
    linarith
  have hAT_int : Integrable (fun ω ↦ A ω + T₁ ω) P :=
    ((integrable_const (-V x)).sub hHσ_int).congr (hae_AT.mono fun _ h ↦ h.symm)
  have hAT_nn : ∀ ω, 0 ≤ A ω + T₁ ω := fun ω ↦ by
    have hA_nn : 0 ≤ A ω := setIntegral_nonneg (measurableSet_stoppingHorizonSet (σ ω)) fun s _ ↦
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_pos_of_pos (mul_pos hc₀_pos (hXopt_pos s ω)) _).le hγ1.le)
    have hT₁_nn : 0 ≤ T₁ ω := mul_nonneg (Real.exp_pos _).le
      (neg_nonneg.mpr (hV_neg (hXopt_pos (σ ω).untopA ω)).le)
    linarith
  have hAT_eval : ∫ ω, (A ω + T₁ ω) ∂P = -V x := by
    rw [integral_congr_ae hae_AT, integral_sub (integrable_const (-V x)) hHσ_int,
      hHσ_zero, sub_zero, integral_const, probReal_univ, one_smul]
  have hae_enn : (fun ω ↦
        (∫⁻ s in stoppingHorizonSet (σ ω),
          ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (copt s ω) ∂nnvolume) +
        ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue Xopt σ ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (A ω + T₁ ω) := by
    filter_upwards [hcW] with ω hcWω
    have hc_cont : Continuous (fun s : ℝ≥0 ↦ copt s ω) := by
      simp_rw [copt, Xopt, proportionalWealth_def, geometricBrownianMotion_def]
      exact continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hcWω))))
    have hfin_m : nnvolume (stoppingHorizonSet (σ ω)) < ⊤ := by
      rw [nnvolume_stoppingHorizonSet_eq ω (hσ_le ω)]
      exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun s : ℝ≥0 ↦
        Real.exp (-p.ρ * (s : ℝ)) * ((copt s ω) ^ (1 - p.γ) / (p.γ - 1)))
        (stoppingHorizonSet (σ ω)) nnvolume := by
      have hf_cont : Continuous (fun s : ℝ≥0 ↦
          Real.exp (-p.ρ * (s : ℝ)) * ((copt s ω) ^ (1 - p.γ) / (p.γ - 1))) := by
        refine (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul ?_
        refine Continuous.div_const ?_ _
        exact hc_cont.rpow_const fun s ↦ Or.inl (mul_pos hc₀_pos (hXopt_pos s ω)).ne'
      have hsub : stoppingHorizonSet (σ ω) ⊆ Icc 0 h := fun s hs ↦ by
        rw [stoppingHorizonSet_def] at hs
        exact ⟨zero_le, WithTop.coe_le_coe.mp (hs.2.trans (hσ_le ω))⟩
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
      exact Measure.integrableOn_of_bounded hfin_m.ne hf_cont.aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_stoppingHorizonSet (σ ω))).mono fun s hs ↦
          hC s (hsub hs))
    have hA_eq : (∫⁻ s in stoppingHorizonSet (σ ω),
          ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) *
            crraNegDisutility p.γ (copt s ω) ∂nnvolume) =
        ENNReal.ofReal (A ω) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall fun s ↦
        mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Real.rpow_pos_of_pos (mul_pos hc₀_pos (hXopt_pos s ω)) _).le hγ1.le))]
      refine setLIntegral_congr_fun (measurableSet_stoppingHorizonSet (σ ω)) fun s _ ↦ ?_
      rw [crraNegDisutility_of_pos (mul_pos hc₀_pos (hXopt_pos s ω)),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hT₁_eq : ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue Xopt σ ω) =
        ENNReal.ofReal (T₁ ω) := by
      change ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (Xopt (σ ω).untopA ω) = _
      rw [valueDisutility_eq_ofReal_optimal hW hcW hWp p (hXopt_pos (σ ω).untopA ω),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp only [T₁, V, stoppedValue]
      rw [powerValueReal_def]
      field_simp [h1γ, hγ1.ne']
      ring
    have hA_nn : 0 ≤ A ω := setIntegral_nonneg (measurableSet_stoppingHorizonSet (σ ω)) fun s _ ↦
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_pos_of_pos (mul_pos hc₀_pos (hXopt_pos s ω)) _).le hγ1.le)
    have hT₁_nn : 0 ≤ T₁ ω := mul_nonneg (Real.exp_pos _).le
      (neg_nonneg.mpr (hV_neg (hXopt_pos (σ ω).untopA ω)).le)
    rw [hA_eq, hT₁_eq, ← ENNReal.ofReal_add hA_nn hT₁_nn]
  rw [lintegral_congr_ae hae_enn,
    ← ofReal_integral_eq_lintegral_ofReal hAT_int (.of_forall hAT_nn), hAT_eval,
    valueDisutility_eq_ofReal_optimal hW hcW hWp p hx]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [V]
  rw [powerValueReal_def]
  field_simp [h1γ, hγ1.ne']
  ring

private lemma dpp_lower_bound {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} {h : ℝ≥0}
    (τ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Ω → WithTop ℝ≥0)
    (hτ_spec : ∀ c π X, IsLocL1Control ℱ P c → IsLocL2Control ℱ P π →
      IsWealthProcess ℱ W P p.r p.σ p.lam x c π X → (∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω) →
      IsStoppingTime ℱ (τ c π X) ∧ ∀ ω, τ c π X ω ≤ (h : WithTop ℝ≥0)) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x ≤
      ⨅ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ)
        (_ : IsLocL1Control ℱ P c) (_ : IsLocL2Control ℱ P π)
        (_ : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X)
        (_ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω),
        ∫⁻ ω,
          ((∫⁻ s in stoppingHorizonSet (τ c π X ω),
            ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) +
          ENNReal.ofReal (Real.exp (-p.ρ * ((τ c π X ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X (τ c π X) ω)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  refine le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun X ↦
    le_iInf fun hc ↦ le_iInf fun hπ ↦ le_iInf fun hX ↦ le_iInf fun hX_nn ↦ ?_
  let σ : Ω → WithTop ℝ≥0 := τ c π X
  obtain ⟨hσ, hσ_le⟩ := hτ_spec c π X hc hπ hX hX_nn
  by_cases hpos : ∀ᵐ ω ∂P, 0 < stoppedValue X σ ω
  · let W' : ℝ≥0 → Ω → ℝ := contMod W 0
    let c₀ : ℝ := optimalConsumptionProp p
    let π₀ : ℝ := optimalPortfolioProp p
    let μhat : ℝ := p.r + p.σ * p.lam * π₀ - c₀
    let σhat : ℝ := p.σ * π₀
    let Z : ℝ≥0 → Ω → ℝ := proportionalWealth p.r p.σ p.lam 1 c₀ π₀ W'
    let chat : ℝ≥0 → Ω → ℝ := concatConsumption p c X Z σ
    let πhat : ℝ≥0 → Ω → ℝ := concatPortfolio p π X Z σ
    have hadm_hat : IsAdmissible ℱ W P p.r p.σ p.lam x chat πhat :=
      concatStrategy_isAdmissible hW hcW p hc hπ hX hX_nn hσ hσ_le
    have hval_le : valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x ≤
        objectiveDisutility P p.ρ p.γ chat := by
      rw [valueDisutility_def]
      exact iInf₂_le_of_le chat πhat (iInf_le _ hadm_hat)
    let I_before : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in stoppingHorizonSet (σ ω),
      ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume
    let V_term : Ω → ℝ≥0∞ := fun ω ↦
      ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
        valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X σ ω)
    let I_after_raw : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioi (σ ω).untopA,
      ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (chat s ω) ∂nnvolume
    have hI_before_meas : Measurable I_before :=
      measurable_stoppedConsumptionIntegral p hc hσ hσ_le
    have hchat_meas : Measurable (Function.uncurry chat) :=
      (hadm_hat.1.1.mono ℱ.predictable_le_prod).measurable
    have hF_meas : Measurable (fun q : ℝ≥0 × Ω ↦
        ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (chat q.1 q.2)) := by
      refine ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).ennreal_ofReal).mul ?_
      simp only [crraNegDisutility_def]
      refine Measurable.ite (measurableSet_le hchat_meas measurable_const) measurable_const ?_
      exact ((hchat_meas.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
    have hsplit_all : ∀ ω : Ω,
        (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) *
          crraNegDisutility p.γ (chat s ω) ∂nnvolume) = I_before ω + I_after_raw ω := by
      intro ω
      rw [← setLIntegral_Ioi_zero, lintegral_nnvolume_split_at (σ ω).untopA]
      congr 1
      have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
      have hu_coe : (((σ ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ ω := by
        rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
      have hset_eq : Ioc 0 (σ ω).untopA = stoppingHorizonSet (σ ω) := by
        conv_rhs => rw [← hu_coe, stoppingHorizonSet_coe]
      rw [hset_eq]
      refine setLIntegral_congr_fun (measurableSet_stoppingHorizonSet (σ ω)) fun s hs ↦ ?_
      rw [stoppingHorizonSet_def] at hs
      dsimp only [chat]
      rw [concatConsumption_eq_before p c X Z σ hs.2]
    have hobj_split : objectiveDisutility P p.ρ p.γ chat =
        (∫⁻ ω, I_before ω ∂P) + ∫⁻ ω, I_after_raw ω ∂P := by
      rw [objectiveDisutility_def, lintegral_prod_symm _ hF_meas.aemeasurable]
      simp_rw [hsplit_all]
      exact lintegral_add_left hI_before_meas _
    have hX_sv_meas : Measurable[hσ.measurableSpace] (stoppedValue X σ) :=
      measurable_stoppedValue hX.2.isStronglyPredictable_X.isStronglyProgressive hσ
    let Kpos : Ω → ℝ := fun ω ↦
      if 0 < stoppedValue X σ ω then (stoppedValue X σ ω) ^ (1 - p.γ) else 0
    have hKpos_meas : Measurable[hσ.measurableSpace] Kpos :=
      Measurable.ite (hX_sv_meas measurableSet_Ioi) (hX_sv_meas.pow_const _) measurable_const
    let f_ω : Ω → ℝ≥0∞ := fun ω ↦
      ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) *
        (c₀ ^ (1 - p.γ) / (p.γ - 1)) * Kpos ω)
    have hf_meas : Measurable[hσ.measurableSpace] f_ω :=
      (((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp
          (measurable_untopA_stopped hσ)))).mul_const _).mul hKpos_meas).ennreal_ofReal
    let φ : ℝ≥0 → ℝ → ℝ≥0∞ := fun r w ↦
      ENNReal.ofReal (Real.exp (-p.ρ * (r : ℝ)) *
        (Real.exp ((μhat - σhat ^ 2 / 2) * (r : ℝ) + σhat * w)) ^ (1 - p.γ))
    have hφ_meas : Measurable (Function.uncurry φ) :=
      ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        ((Real.measurable_exp.comp
          ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).add
            (measurable_const.mul measurable_snd))).pow_const (1 - p.γ))).ennreal_ofReal
    have hI_after_ae : I_after_raw =ᵐ[P] fun ω ↦
        f_ω ω * ∫⁻ r in Ioi (0 : ℝ≥0), φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
      have hsh_m := shiftedBrownian_contMod_joint_measurable hW hcW hσ hσ_le
      filter_upwards [hpos] with ω hω_pos
      let u : ℝ≥0 := (σ ω).untopA
      have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
      have hu_coe : (u : WithTop ℝ≥0) = σ ω := by
        dsimp only [u]; rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
      have hmeas_r : Measurable (fun r : ℝ≥0 ↦ φ r (shiftedBrownian W' σ r ω)) :=
        hφ_meas.comp (measurable_id.prodMk (hsh_m.comp (measurable_id.prodMk measurable_const)))
      have hcongr_r : (∫⁻ r : ℝ≥0,
            ENNReal.ofReal (Real.exp (-p.ρ * ((u + r : ℝ≥0) : ℝ))) *
              crraNegDisutility p.γ (chat (u + r) ω) ∂nnvolume) =
          ∫⁻ r in Ioi (0 : ℝ≥0), f_ω ω * φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
        rw [← setLIntegral_Ioi_zero]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        have hgt : σ ω < ((u + r : ℝ≥0) : WithTop ℝ≥0) := by
          rw [← hu_coe, WithTop.coe_lt_coe]
          exact lt_add_of_pos_right u hr
        have hchat_eq : chat (u + r) ω = c₀ * (stoppedValue X σ ω *
            geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) := by
          dsimp only [chat]
          rw [concatConsumption_eq_after p c X Z σ hgt, mul_assoc,
            concatScale_mul_gbm_after p W' X σ hσ_le hgt, add_tsub_cancel_left,
            max_eq_left hω_pos.le]
        have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
        have hg_pos : 0 < geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω :=
          geometricBrownianMotion_pos zero_lt_one μhat σhat (shiftedBrownian W' σ) r ω
        have hc_pos : 0 < chat (u + r) ω := by
          rw [hchat_eq]
          exact mul_pos hc₀_pos (mul_pos hω_pos hg_pos)
        rw [crraNegDisutility_of_pos hc_pos, hchat_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by
            refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg
              (Real.rpow_pos_of_pos hc₀_pos _).le hγ1.le)) ?_
            dsimp only [Kpos]
            rw [ite_eq_left hω_pos]
            exact (Real.rpow_pos_of_pos hω_pos _).le)]
        congr 1
        dsimp only [f_ω, φ, Kpos]
        rw [ite_eq_left hω_pos, Real.mul_rpow hc₀_pos.le (mul_pos hω_pos hg_pos).le,
          Real.mul_rpow hω_pos.le hg_pos.le, geometricBrownianMotion_def, one_mul,
          NNReal.coe_add, mul_add, Real.exp_add]
        ring
      change (∫⁻ s in Ioi u, ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) *
          crraNegDisutility p.γ (chat s ω) ∂nnvolume) = _
      rw [lintegral_nnvolume_Ioi_add u, hcongr_r,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have heq_ind : (fun r ↦ (Ioi (0 : ℝ≥0)).indicator
          (fun r ↦ f_ω ω * φ r (shiftedBrownian W' σ r ω)) r) =
          fun r ↦ f_ω ω * (Ioi (0 : ℝ≥0)).indicator
            (fun r ↦ φ r (shiftedBrownian W' σ r ω)) r := by
        ext r
        by_cases hr : r ∈ Ioi (0 : ℝ≥0) <;> simp [hr]
      rw [heq_ind, lintegral_const_mul _ (hmeas_r.indicator measurableSet_Ioi)]
    have hsh_pre : IsPreBrownianReal (shiftedBrownian W' σ) P :=
      (isFilteredPreBrownianReal_contMod hW hcW).isPreBrownianReal_shiftedBrownian
        (.of_forall (contMod_continuous W 0)) hσ
        (.of_forall fun ω ↦ ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h)))
    have hφ_int : (∫⁻ r in Ioi (0 : ℝ≥0), ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume) =
        ENNReal.ofReal c₀⁻¹ := by
      have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
      have hslice (r : ℝ≥0) : (∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P) =
          ENNReal.ofReal (Real.exp (-c₀ * (r : ℝ))) := by
        have hint : Integrable (fun ω ↦ Real.exp (-p.ρ * (r : ℝ)) *
            (geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) ^ (1 - p.γ)) P :=
          (hsh_pre.integrable_rpow_geometricBrownianMotion 1 μhat σhat (1 - p.γ) r).const_mul _
        have hnn : ∀ ω, 0 ≤ Real.exp (-p.ρ * (r : ℝ)) *
            (geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) ^ (1 - p.γ) :=
          fun ω ↦ mul_nonneg (Real.exp_pos _).le
            (Real.rpow_pos_of_pos (geometricBrownianMotion_pos zero_lt_one _ _ _ _ _) _).le
        have hcongr : (∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P) =
            ∫⁻ ω, ENNReal.ofReal (Real.exp (-p.ρ * (r : ℝ)) *
              (geometricBrownianMotion 1 μhat σhat
                (shiftedBrownian W' σ) r ω) ^ (1 - p.γ)) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          dsimp only [φ]
          rw [geometricBrownianMotion_def, one_mul]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), integral_const_mul,
          hsh_pre.integral_rpow_geometricBrownianMotion 1 μhat σhat (1 - p.γ) r,
          Real.one_rpow, one_mul, ← Real.exp_add]
        congr 2
        have hexp_alg : -p.ρ + ((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) =
            -c₀ := by
          dsimp only [μhat, σhat, c₀, π₀]
          rw [optimalPortfolioProp_def, optimalConsumptionProp_eq]
          field_simp [hγ0.ne', p.hσ.ne']
          ring
        calc -p.ρ * (r : ℝ) +
              ((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) * (r : ℝ)
            = (-p.ρ + ((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2)) *
                (r : ℝ) := by ring
          _ = -c₀ * (r : ℝ) := by rw [hexp_alg]
      rw [setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hslice r, setLIntegral_Ioi_zero,
        lintegral_nnvolume_exp_mul_of_neg (by linarith), neg_neg]
    have hV_term_ae : (fun ω ↦ f_ω ω * ENNReal.ofReal c₀⁻¹) =ᵐ[P] V_term := by
      have hc₀_pos : 0 < c₀ := optimalConsumptionProp_pos p
      have hc_pow : c₀ ^ (1 - p.γ) * c₀⁻¹ = optimalValueConstant p := by
        conv_lhs =>
          lhs
          rw [show c₀ = optimalValueConstant p ^ (-(1 / p.γ)) from rfl,
            ← Real.rpow_mul (optimalValueConstant_pos p).le]
        conv_lhs =>
          rhs
          rw [show c₀ = optimalValueConstant p ^ (-(1 / p.γ)) from rfl,
            ← Real.rpow_neg (optimalValueConstant_pos p).le]
        rw [← Real.rpow_add (optimalValueConstant_pos p)]
        have hexp : -(1 / p.γ) * (1 - p.γ) + -( -(1 / p.γ)) = 1 := by
          field_simp [hγ0.ne']
          ring
        rw [hexp, Real.rpow_one]
      filter_upwards [hpos] with ω hω_pos
      dsimp only [f_ω, V_term, Kpos]
      rw [ite_eq_left hω_pos, valueDisutility_eq_ofReal_optimal hW hcW hWp p hω_pos,
        ← ENNReal.ofReal_mul (by
          refine mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (div_nonneg (Real.rpow_pos_of_pos hc₀_pos _).le hγ1.le))
            (Real.rpow_pos_of_pos hω_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      calc Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1)) *
            (stoppedValue X σ ω) ^ (1 - p.γ) * c₀⁻¹
          = Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) *
              ((c₀ ^ (1 - p.γ) * c₀⁻¹) * (stoppedValue X σ ω) ^ (1 - p.γ) / (p.γ - 1)) := by
            ring
        _ = Real.exp (-p.ρ * ((σ ω).untopA : ℝ)) *
              (optimalValueConstant p * (stoppedValue X σ ω) ^ (1 - p.γ) / (p.γ - 1)) := by
            rw [hc_pow]
    have hI_after_eq : ∫⁻ ω, I_after_raw ω ∂P = ∫⁻ ω, V_term ω ∂P := by
      calc ∫⁻ ω, I_after_raw ω ∂P
          = ∫⁻ ω, f_ω ω * ∫⁻ r in Ioi (0 : ℝ≥0), φ r (shiftedBrownian W' σ r ω) ∂nnvolume ∂P :=
            lintegral_congr_ae hI_after_ae
        _ = (∫⁻ ω, f_ω ω ∂P) *
              ∫⁻ r in Ioi (0 : ℝ≥0), ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume :=
            lintegral_stopped_mul_shiftedBrownian_eq hW hcW hσ hσ_le hf_meas hφ_meas
              measurableSet_Ioi
        _ = (∫⁻ ω, f_ω ω ∂P) * ENNReal.ofReal c₀⁻¹ := by rw [hφ_int]
        _ = ∫⁻ ω, f_ω ω * ENNReal.ofReal c₀⁻¹ ∂P :=
            (lintegral_mul_const _ (hf_meas.mono hσ.measurableSpace_le le_rfl)).symm
        _ = ∫⁻ ω, V_term ω ∂P := lintegral_congr_ae hV_term_ae
    refine hval_le.trans_eq ?_
    rw [hobj_split, hI_after_eq, ← lintegral_add_left hI_before_meas _]
  · rw [ae_iff] at hpos
    let S₀ : Set Ω := {ω | stoppedValue X σ ω ≤ 0}
    have hS₀_eq : S₀ = {ω | ¬ (0 < stoppedValue X σ ω)} := by
      ext ω; simp only [S₀, Set.mem_ofPred_eq, not_lt]
    have hS₀_ne : P S₀ ≠ 0 := by rwa [hS₀_eq]
    have hsv_meas : Measurable (stoppedValue X σ) :=
      (measurable_stoppedValue hX.2.isStronglyPredictable_X.isStronglyProgressive hσ).mono
        hσ.measurableSpace_le le_rfl
    have hS₀_meas : MeasurableSet S₀ := hsv_meas measurableSet_Iic
    have htop_rhs : (⊤ : ℝ≥0∞) =
        ∫⁻ ω,
          ((∫⁻ s in stoppingHorizonSet (σ ω),
            ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) +
          ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X σ ω)) ∂P := by
      refine le_antisymm ?_ le_top
      calc (⊤ : ℝ≥0∞) = ⊤ * P S₀ := (ENNReal.top_mul hS₀_ne).symm
        _ = ∫⁻ _ in S₀, (⊤ : ℝ≥0∞) ∂P := (setLIntegral_const S₀ ⊤).symm
        _ = ∫⁻ ω in S₀,
              ((∫⁻ s in stoppingHorizonSet (σ ω),
                ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) *
                  crraNegDisutility p.γ (c s ω) ∂nnvolume) +
              ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) *
                valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X σ ω)) ∂P := by
            refine lintegral_congr_ae ((ae_restrict_mem hS₀_meas).mono
              fun ω (hω : stoppedValue X σ ω ≤ 0) ↦ ?_)
            have hvd := valueDisutility_eq_top_of_nonpos hW hWp p hω
            have hexp_ne : ENNReal.ofReal (Real.exp (-p.ρ * ((σ ω).untopA : ℝ))) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            dsimp only
            rw [hvd, ENNReal.mul_top hexp_ne, add_top]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    rw [← htop_rhs]
    exact le_top

/-- **Dynamic Programming Principle (`\eqref{DPP}`)**: unconditional proof under complete Brownian
filtrations via optimal feedback stopping (upper bound) and Strong Markov strategy concatenation
(lower bound). -/
theorem dynamicProgrammingPrinciple {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    DynamicProgrammingPrinciple ℱ W P p := by
  intro x hx h _ τ hτ_spec
  exact le_antisymm
    (dpp_lower_bound hW hcW hWp p τ hτ_spec)
    (dpp_upper_bound hW hcW hWp p hx τ hτ_spec)

end DPPTheorems

end Papers.arxiv_2508_02596
