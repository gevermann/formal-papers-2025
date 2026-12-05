module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.DonskerVaradhan
public import Papers.arxiv_2508_20059.Duality
public import Papers.arxiv_2508_20059.StrongDuality
public import Papers.arxiv_2508_20059.WaterHeater

import Papers.arxiv_2508_20059.MonteCarlo
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Witnessed Counterexamples for Discretization, Maximizer, and Covariance Errata

Formal counterexamples on genuine canonical domains demonstrating four source discrepancies in
`main.tex` (`arXiv:2508.20059`) — see
`Papers/arxiv_2508_20059/ErrataAlgCounterexamples.lean` for `(A2)`, Proposition 2 gradient sign,
Algorithm 1, and `\eqref{e:MinG}`:

1. `erratum1_literalEqDiff_cools_when_heating`: Eq. `(2)` (`main.tex:189`) cools an On water
   heater with zero drain, contradicting Eq. `(1)` (`main.tex:181`) and `main.tex:473`.
2. `erratum2_gibbsCoupling_not_maximizer`: Proposition 1(ii) (`main.tex:335`) labels `\pi^\lambda`
   a maximizer, whereas `\pi^0` strictly minimizes `dualObj` on `whBenchmark`.
3. `erratum3a_marginal_cov_nonunique_dual`: Assumption `(A3)` (`main.tex:303`) does not imply
   strict convexity of `\mathcal{J}` or uniqueness of `\lambda^*` (even with `MCOTRegularity`,
   `SlaterFeasible`, `\mathrm{Cov}_{\mu_2}(Y) = I_2 \succ 0`, and
   `\mathrm{Cov}_{\mu_2}(f(Y)) = I_2 \succ 0`).
4. `erratum3c_atomless_init_kl_infinite`: Section 5.1 (`main.tex:487`) draws `\theta_0 \sim
   \mathrm{Unif}([\theta_{\min}, \theta_{\max}])`, making `D_{\mathrm{KL}}(\gamma \| \mu_1 \otimes
   \mu_2) = \infty` for every `\gamma \in \mathcal{U}(\mu_1)`.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section Erratum1EulerSign

/-- Counterexample to `main.tex:189`: on a genuine cylindrical water heater in
the physical box `[0.1, 0.3] × [0.8, 2] × [0.02, 0.05] × [1500, 2900]` turned On (`m = true`) with
zero water drain (`drain = 0`) at `54°C`, literal Eq. `(2)` cools below `54°C` whereas Forward
Euler of `\eqref{e:ODE}` (`main.tex:473`) heats above `54°C`. -/
theorem erratum1_literalEqDiff_cools_when_heating :
    let geom : WaterHeaterGeometry := ⟨0.2, 1.5, 0.03, 2000⟩
    ∃ hg : geom.InPhysicalRange,
      let p := geom.toParams hg
      literalEqDiffStep p 54 true 0 < 54 ∧ 54 < tempStep p 54 true 0 := by
  let geom : WaterHeaterGeometry := ⟨0.2, 1.5, 0.03, 2000⟩
  have hg : geom.InPhysicalRange := by
    rw [WaterHeaterGeometry.inPhysicalRange_iff]; dsimp only [geom]; norm_num
  refine ⟨hg, ?_⟩
  dsimp only
  let p := geom.toParams hg
  have hsqrt : Real.sqrt (Real.pi * 0.2 * 1.5) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_four]
  have hp_rho : p.ρ < 60 * (0.04 * (0.4 / 1.5 + 4) / 0.03) / (4186000 * 0.2) := by
    dsimp only [p]
    rw [WaterHeaterGeometry.toParams_ρ]
    dsimp only [geom]
    have harea : 2 * 0.2 / 1.5 + 2 * Real.sqrt (Real.pi * 0.2 * 1.5) < 0.4 / 1.5 + 4 := by
      linarith
    have hcond : 0.04 * (2 * 0.2 / 1.5 + 2 * Real.sqrt (Real.pi * 0.2 * 1.5)) / 0.03 <
        0.04 * (0.4 / 1.5 + 4) / 0.03 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left harea (by norm_num)) (by norm_num)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcond (by norm_num)) (by norm_num)
  have hsig_val : p.σ = 60 / (4186000 * 0.2) := by
    dsimp only [p]; rw [WaterHeaterGeometry.toParams_σ]
  have hpMax_val : p.pMax = 2000 := by
    dsimp only [p]; rw [WaterHeaterGeometry.toParams_pMax]
  have hθAmb_val : p.θAmb = 20 := by
    dsimp only [p]; rw [WaterHeaterGeometry.toParams_θAmb]
  have hdt_val : p.dt = 10 := by
    dsimp only [p]; rw [WaterHeaterGeometry.toParams_dt]
  have hheat : p.ρ * (54 - p.θAmb) < p.σ * p.pMax := by
    rw [hsig_val, hpMax_val, hθAmb_val]
    have h1 : p.ρ * (54 - 20) <
        60 * (0.04 * (0.4 / 1.5 + 4) / 0.03) / (4186000 * 0.2) * (54 - 20) :=
      mul_lt_mul_of_pos_right hp_rho (by norm_num)
    norm_num at h1 ⊢
    linarith
  have hlhs : literalEqDiffStep p 54 true 0 =
      54 - (p.ρ * (54 - p.θAmb) + p.σ * p.pMax) * p.dt := by
    rw [literalEqDiffStep_def]; simp
  have hrhs : tempStep p 54 true 0 =
      54 + p.dt * (-p.ρ * (54 - p.θAmb) + p.σ * p.pMax) := by
    rw [tempStep_def, odeRhs_def]; simp
  rw [hlhs, hrhs, hdt_val]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < p.ρ * (54 - p.θAmb) + p.σ * p.pMax :=
      add_pos (mul_pos p.ρ_pos (by rw [hθAmb_val]; norm_num)) (mul_pos p.σ_pos p.pMax_pos)
    linarith
  · linarith

end Erratum1EulerSign

section Erratum2Maximizer

/-- Counterexample to `main.tex:335`: on `whBenchmark`, `\pi^0` is strictly
below an admissible coupling `\gamma` mapping `(x_{00}, x_{10}) \mapsto (x_{01}, x_{10})` in
`dualObj`, disproving the claim that `\pi^\lambda` maximizes `\eqref{e:DualMCOTC}`. -/
theorem erratum2_gibbsCoupling_not_maximizer :
    let γ : Measure (Trajectory 1 × Trajectory 1) :=
      (TauCeti.Probability.empiricalFiniteMeasure ![(whTraj00, whTraj01), (whTraj10, whTraj10)] :
        Measure (Trajectory 1 × Trajectory 1))
    γ ∈ initPreservingPlans trajInit whBenchmarkMu1 ∧
    klDiv γ (whBenchmarkMu1.prod whBenchmarkMu2) ≠ ∞ ∧
    dualObj whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 0
      (gibbsCoupling trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost
        whBenchmarkFeat 1 0) <
      dualObj whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 0 γ := by
  intro γ
  let fam : Fin 2 → Trajectory 1 × Trajectory 1 := ![(whTraj00, whTraj01), (whTraj10, whTraj10)]
  have hreg := whBenchmark_joint_nonvacuity.1
  have hproj (proj : Trajectory 1 × Trajectory 1 → Trajectory 1) (hpm : Measurable proj)
      (target : Fin 2 → Trajectory 1) (heq : proj ∘ fam = target) :
      γ.map proj =
        (TauCeti.Probability.empiricalFiniteMeasure target : Measure (Trajectory 1)) := by
    have hmap := congrArg FiniteMeasure.toMeasure
      (TauCeti.Probability.map_empiricalFiniteMeasure hpm fam)
    rw [FiniteMeasure.toMeasure_map] at hmap
    exact hmap.trans (by rw [heq])
  have hmem : γ ∈ initPreservingPlans trajInit whBenchmarkMu1 := by
    refine ⟨by dsimp only [γ]; infer_instance, ?_, ?_⟩
    · rw [Measure.fst, hproj Prod.fst measurable_fst ![whTraj00, whTraj10]
          (funext fun i ↦ by fin_cases i <;> rfl), whBenchmarkMu1_def]
    · have hmeas : MeasurableSet {p : Trajectory 1 × Trajectory 1 | trajInit p.1 ≠ trajInit p.2} :=
        hreg.meas_eq_init.compl
      dsimp only [γ]
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hmeas, Fin.sum_univ_two]
      simp [trajInit_whTraj00_eq_01]
  have hkl : klDiv γ (whBenchmarkMu1.prod whBenchmarkMu2) ≠ ∞ := by
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_) ?_
    · dsimp only [γ]
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fin.sum_univ_two]
      have hnm {z₁ z₂ : Trajectory 1} (hp1 : (2 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu1 {z₁})
          (hp2 : (4 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu2 {z₂}) (hm : (z₁, z₂) ∈ s) : False := by
        have h0 := measure_mono (μ := whBenchmarkMu1.prod whBenchmarkMu2)
          (Set.singleton_subset_iff.mpr hm)
        rw [hνs, nonpos_iff_eq_zero, ← Set.singleton_prod_singleton, Measure.prod_prod] at h0
        exact mul_ne_zero (lt_of_lt_of_le (by norm_num) hp1).ne'
          (lt_of_lt_of_le (by norm_num) hp2).ne' h0
      have h0 := hnm (whBenchmarkMu1_singleton_le (Or.inl rfl))
        (whBenchmarkMu2_singleton_le (Or.inr (Or.inl rfl)))
      have h1 := hnm (whBenchmarkMu1_singleton_le (Or.inr rfl))
        (whBenchmarkMu2_singleton_le (Or.inr (Or.inr (Or.inl rfl))))
      simp [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
    · dsimp only [γ]
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
      exact integrable_finsetSum_measure.mpr fun _ _ ↦
        (integrable_dirac (by simp)).smul_measure (by simp)
  have hlog : Integrable (fun x ↦
      Real.log (whBenchmarkMu2.real {y' | trajInit y' = trajInit x})) whBenchmarkMu1 :=
    integrable_log_fiber_of_klDiv_ne_top hreg.meas_fiber hreg.meas_eq_init hmem hkl
  have hmin := (prop1_gibbsCoupling_isDualMinimizer hreg hlog 0).2.2.2 γ hmem hkl
  have hπ0_eq := (prop1_gibbsCoupling_isDualMinimizer hreg hlog 0).2.2.1
  have hne : γ ≠ gibbsCoupling trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0 := by
    intro heq
    have hsnd : γ.snd = gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 := by
      rw [heq, gibbsCoupling_snd_eq_gibbsMarginal hreg 0]
    let ind : Trajectory 1 → ℝ := ({whTraj00} : Set (Trajectory 1)).indicator fun _ ↦ 1
    have h01 : ind whTraj01 = 0 := Set.indicator_of_notMem whTraj00_ne_whTraj01.symm _
    have h10 : ind whTraj10 = 0 := Set.indicator_of_notMem whTraj00_ne_whTraj10.symm _
    have hlhs : ∫ y, ind y ∂γ.snd = 0 := by
      rw [Measure.snd, hproj Prod.snd measurable_snd ![whTraj01, whTraj10]
          (funext fun i ↦ by fin_cases i <;> rfl),
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, h01, h10]
      norm_num
    have hrhs_pos : 0 < ∫ y, ind y ∂gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 := by
      rw [integral_gibbsMarginal_eq_integral_importanceWeight hreg 0, whBenchmark_integral_mu2]
      have h00 : ind whTraj00 = 1 := Set.indicator_of_mem rfl _
      have h11 : ind whTraj11 = 0 := Set.indicator_of_notMem whTraj00_ne_whTraj11.symm _
      have himp : importanceWeight trajInit whBenchmarkMu1 whBenchmarkMu2
          whBenchmarkCost whBenchmarkFeat 1 0 whTraj00 =
          (1 / 2 : ℝ) * Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
            whBenchmarkFeat 1 0 whTraj00 whTraj00) := by
        rw [importanceWeight_def, whBenchmark_integral_mu1]
        have hmem0 : whTraj00 ∈ {x' | trajInit x' = trajInit whTraj00} := rfl
        have hnmem1 : whTraj10 ∉ {x' | trajInit x' = trajInit whTraj00} :=
          trajInit_whTraj00_ne_whTraj10.symm
        rw [Set.indicator_of_mem hmem0, Set.indicator_of_notMem hnmem1]
        ring
      rw [h00, h01, h10, h11, himp]
      nlinarith [Real.exp_pos (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
        whBenchmarkFeat 1 0 whTraj00 whTraj00)]
    have heq_int := congrArg (fun m ↦ ∫ y, ind y ∂m) hsnd
    linarith
  have hstrict : dualValue trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0 <
      dualObj whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1 0 γ :=
    lt_of_le_of_ne hmin.1 (fun heq ↦ hne (hmin.2.mp heq.symm))
  exact ⟨hmem, hkl, hπ0_eq.symm ▸ hstrict⟩

end Erratum2Maximizer

section Erratum3CovarianceAndA2

/-- Signed Rademacher coordinate `±1` on `Bool`. -/
def rademacher (b : Bool) : ℝ := if b then 1 else -1

/-- First marginal `\delta_{(true, true)}` on `Bool × Bool`. -/
noncomputable def a3Mu1 : Measure (Bool × Bool) := Measure.dirac (true, true)

/-- Uniform product measure on `Bool × Bool` with weights `1/4`. -/
noncomputable def a3Mu2 : Measure (Bool × Bool) :=
  (ENNReal.ofReal (1 / 4) • Measure.dirac (false, false)) +
  ((ENNReal.ofReal (1 / 4) • Measure.dirac (false, true)) +
  ((ENNReal.ofReal (1 / 4) • Measure.dirac (true, false)) +
  (ENNReal.ofReal (1 / 4) • Measure.dirac (true, true))))

private instance instIsProbA3Mu2 : IsProbabilityMeasure a3Mu2 := by
  refine ⟨?_⟩
  simp only [a3Mu2, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma a3Mu2_integral (g : Bool × Bool → ℝ) :
    ∫ p, g p ∂a3Mu2 =
      (1 / 4 : ℝ) * (g (false, false) + g (false, true) + g (true, false) + g (true, true)) := by
  unfold a3Mu2
  have hid (p : Bool × Bool) : Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hid _) ((hid _).add_measure ((hid _).add_measure (hid _))),
    integral_add_measure (hid _) ((hid _).add_measure (hid _)),
    integral_add_measure (hid _) (hid _),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]
  ring

/-- Two-feature map `f(b_0, b_1) = (rademacher b_1 + 1/2, rademacher b_0 * rademacher b_1 + 1/2)`.
Uncorrelated marginally under `a3Mu2`, yet collinear on the `{b_0 = true}` fiber. -/
noncomputable def a3Feat (p : Bool × Bool) (a : Fin 2) : ℝ :=
  match a with
  | 0 => rademacher p.2 + 1 / 2
  | 1 => rademacher p.1 * rademacher p.2 + 1 / 2

private lemma a3_regularity :
    MCOTRegularity Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 where
  eps_pos := zero_lt_one
  prob_fst := by unfold a3Mu1; infer_instance
  prob_snd := inferInstance
  meas_init := measurable_fst
  meas_fiber x₀ := (Set.toFinite {y : Bool × Bool | y.1 = x₀}).measurableSet
  meas_eq_init := (Set.toFinite {p : (Bool × Bool) × (Bool × Bool) | p.1.1 = p.2.1}).measurableSet
  meas_cost := measurable_const
  cost_nonneg _ := le_rfl
  cost_bdd := ⟨0, le_rfl, fun _ ↦ le_rfl⟩
  meas_feat := measurable_of_countable _
  feat_bdd := ⟨3 / 2, by norm_num, fun p a ↦ by
    rcases p with ⟨b1, b2⟩
    fin_cases a <;> cases b1 <;> cases b2 <;> simp [a3Feat, rademacher] <;> norm_num⟩
  ae_fiber_pos := by
    have hpt : a3Mu2 {((true : Bool), false)} = ENNReal.ofReal (1 / 4) := by
      simp [a3Mu2, Set.indicator_of_mem, Set.indicator_of_notMem]
    have hpos : 0 < a3Mu2.real {((true : Bool), false)} := by
      rw [measureReal_def, hpt, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hpos_tt : 0 < a3Mu2.real {y : Bool × Bool | y.1 = (true, true).1} :=
      lt_of_lt_of_le hpos (measureReal_mono fun z hz ↦ by
        simp only [Set.mem_singleton_iff] at hz; simp [hz])
    rw [a3Mu1, ae_iff, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp [Set.mem_ofPred_eq, hpos_tt]

private lemma a3_slater :
    SlaterFeasible Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat := by
  let γ₀ : Measure ((Bool × Bool) × (Bool × Bool)) := Measure.dirac ((true, true), (true, false))
  refine ⟨1 / 4, γ₀, by norm_num, ⟨by dsimp only [γ₀]; infer_instance, ?_, ?_⟩, ?_,
    integrable_dirac (by simp), ?_⟩
  · ext s hs
    rw [Measure.fst_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_fst),
      a3Mu1, Measure.dirac_apply' _ hs]
    rfl
  · rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp
  · refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_)
      (integrable_dirac (by simp))
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem fun hm ↦ by
      have hle := measure_mono (Set.singleton_subset_iff.mpr hm) (μ := a3Mu1.prod a3Mu2)
      rw [hνs, nonpos_iff_eq_zero, ← Set.singleton_prod_singleton, Measure.prod_prod] at hle
      have h1 : a3Mu1 {(true, true)} = 1 := by simp [a3Mu1]
      have h2 : a3Mu2 {(true, false)} = ENNReal.ofReal (1 / 4) := by
        have hs' : MeasurableSet ({(true, false)} : Set (Bool × Bool)) := measurableSet_singleton _
        simp [a3Mu2, Measure.dirac_apply' _ hs']
      rw [h1, h2] at hle
      simp at hle]
  · rw [show γ₀.snd = Measure.dirac (true, false) from by
      ext s hs
      rw [Measure.snd_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_snd),
        Measure.dirac_apply' _ hs]
      rfl]
    refine ⟨inferInstance, fun a ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
    rw [integral_dirac]
    fin_cases a <;> norm_num [a3Feat, rademacher]

private lemma a3_regLogMGF_val (lam : Fin 2 → ℝ) :
    regLogMGF Prod.fst a3Mu2 (fun _ ↦ 0) a3Feat 1 lam (true, true) =
      Real.log ((1 / 4 : ℝ) * Real.exp ((lam 0 + lam 1) / 2) +
        (1 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (lam 0 + lam 1))) := by
  rw [regLogMGF_def, one_mul, condPartition_def, a3Mu2_integral]
  simp [dualTilt_def, a3Feat, rademacher]
  congr 1
  ring_nf

private lemma a3_rescaledDual_eq (zeta : Fin 2 → ℝ) :
    rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 zeta =
      Real.log ((1 / 4 : ℝ) * Real.exp ((zeta 0 + zeta 1) / 2) +
        (1 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (zeta 0 + zeta 1))) := by
  have hlog : Integrable (fun x ↦ Real.log (a3Mu2.real {y' | y'.1 = x.1})) a3Mu1 := by
    unfold a3Mu1; exact integrable_dirac (by simp)
  rw [rescaledDual_def, prop1_dualValue_eq_neg_integral_regLogMGF a3_regularity hlog]
  unfold a3Mu1
  rw [integral_dirac]
  simp only [inv_one, neg_mul, one_mul, neg_neg, a3_regLogMGF_val]

/-- Counterexample to `(A3)` (`main.tex:303, 345, 389`): on `Bool × Bool`, `MCOTRegularity`,
`SlaterFeasible`, positive-definite marginal state covariance `\mathrm{Cov}_{\mu_2}(Y) = I_2 \succ
0`, and positive-definite marginal feature covariance `\mathrm{Cov}_{\mu_2}(f(Y)) = I_2 \succ 0`
all hold, yet `CovNonDegenerate` fails, `rescaledDual` is not strictly convex on
`\mathbb{R}_{\ge 0}^2`, and two distinct dual multipliers `\lambda_1 \ne \lambda_2 \in
\mathbb{R}_{\ge 0}^2` achieve zero duality gap. -/
theorem erratum3a_marginal_cov_nonunique_dual :
    MCOTRegularity Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 ∧
    SlaterFeasible Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat ∧
    (∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < ∫ y : Bool × Bool, (v 0 * rademacher y.1 + v 1 * rademacher y.2) ^ 2 ∂a3Mu2 -
        (∫ y : Bool × Bool, v 0 * rademacher y.1 + v 1 * rademacher y.2 ∂a3Mu2) ^ 2) ∧
    (∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < ∫ y : Bool × Bool, (∑ a : Fin 2, v a * a3Feat y a) ^ 2 ∂a3Mu2 -
        (∫ y : Bool × Bool, ∑ a : Fin 2, v a * a3Feat y a ∂a3Mu2) ^ 2) ∧
    ¬ CovNonDegenerate Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 ∧
    ¬ StrictConvexOn ℝ {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a}
      (rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1) ∧
    ∃ (lam₁ lam₂ : Fin 2 → ℝ), lam₁ ≠ lam₂ ∧ (∀ a, 0 ≤ lam₁ a) ∧ (∀ a, 0 ≤ lam₂ a) ∧
      dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam₁ =
        (primalValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1).toReal ∧
      dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam₂ =
        (primalValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1).toReal := by
  refine ⟨a3_regularity, a3_slater, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [a3Mu2_integral, a3Mu2_integral]
    simp only [rademacher, Bool.false_eq_true, ↓reduceIte]
    have hvsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases ne_or_eq (v 0) 0 with h0 | h0
      · positivity
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun a ↦ by fin_cases a <;> simp [h0, h1])
        positivity
    linarith [show (1 / 4 : ℝ) * ((v 0 * -1 + v 1 * -1) ^ 2 + (v 0 * -1 + v 1 * 1) ^ 2 +
        (v 0 * 1 + v 1 * -1) ^ 2 + (v 0 * 1 + v 1 * 1) ^ 2) -
        ((1 / 4 : ℝ) * ((v 0 * -1 + v 1 * -1) + (v 0 * -1 + v 1 * 1) +
        (v 0 * 1 + v 1 * -1) + (v 0 * 1 + v 1 * 1))) ^ 2 = v 0 ^ 2 + v 1 ^ 2 by ring]
  · intro v hv
    rw [a3Mu2_integral, a3Mu2_integral]
    simp only [Fin.sum_univ_two, a3Feat, rademacher, Bool.false_eq_true, ↓reduceIte]
    have hvsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases ne_or_eq (v 0) 0 with h0 | h0
      · positivity
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun a ↦ by fin_cases a <;> simp [h0, h1])
        positivity
    linarith [show (1 / 4 : ℝ) * ((v 0 * (-1 + 1 / 2) + v 1 * (-1 * -1 + 1 / 2)) ^ 2 +
        (v 0 * (1 + 1 / 2) + v 1 * (-1 * 1 + 1 / 2)) ^ 2 +
        (v 0 * (-1 + 1 / 2) + v 1 * (1 * -1 + 1 / 2)) ^ 2 +
        (v 0 * (1 + 1 / 2) + v 1 * (1 * 1 + 1 / 2)) ^ 2) -
        ((1 / 4 : ℝ) * ((v 0 * (-1 + 1 / 2) + v 1 * (-1 * -1 + 1 / 2)) +
        (v 0 * (1 + 1 / 2) + v 1 * (-1 * 1 + 1 / 2)) +
        (v 0 * (-1 + 1 / 2) + v 1 * (1 * -1 + 1 / 2)) +
        (v 0 * (1 + 1 / 2) + v 1 * (1 * 1 + 1 / 2)))) ^ 2 = v 0 ^ 2 + v 1 ^ 2 by ring]
  · intro hcov
    have hpos := hcov 0 (fun _ ↦ le_rfl) ![1, -1] (fun h ↦ by
      have := congrFun h 0; norm_num at this)
    unfold a3Mu1 at hpos
    rw [integral_dirac] at hpos
    have hzero : ∀ y' : Bool × Bool, ({y' | y'.1 = (true, true).1}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio Prod.fst a3Mu2 (fun _ ↦ 0) a3Feat 1
          (fun a ↦ 1 * (0 : Fin 2 → ℝ) a) (true, true) y') *
          (∑ a : Fin 2, (![1, -1] : Fin 2 → ℝ) a * a3Feat y' a) ^ 2)) y' = 0 := by
      intro y'
      by_cases hy : y'.1 = true
      · simp [hy, Fin.sum_univ_two, a3Feat, rademacher]
      · simp [hy]
    have hzero1 : ∀ y' : Bool × Bool, ({y' | y'.1 = (true, true).1}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio Prod.fst a3Mu2 (fun _ ↦ 0) a3Feat 1
          (fun a ↦ 1 * (0 : Fin 2 → ℝ) a) (true, true) y') *
          (∑ a : Fin 2, (![1, -1] : Fin 2 → ℝ) a * a3Feat y' a))) y' = 0 := by
      intro y'
      by_cases hy : y'.1 = true
      · simp [hy, Fin.sum_univ_two, a3Feat, rademacher]
      · simp [hy]
    simp_rw [hzero, hzero1, integral_zero] at hpos
    linarith
  · intro hstrict
    have hz1 : (![1, 0] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a} := by
      intro a; fin_cases a <;> norm_num
    have hz2 : (![0, 1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a} := by
      intro a; fin_cases a <;> norm_num
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hlt := hstrict.2 hz1 hz2 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [a3_rescaledDual_eq, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
    linarith [hlt]
  · let sStar : ℝ := Real.log 3 / 2
    let lam₁ : Fin 2 → ℝ := ![sStar, 0]
    let lam₂ : Fin 2 → ℝ := ![0, sStar]
    have hs_pos : 0 ≤ sStar := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hlam1_nn : ∀ a, 0 ≤ lam₁ a := fun a ↦ by fin_cases a <;> simp [lam₁, hs_pos]
    have hlam2_nn : ∀ a, 0 ≤ lam₂ a := fun a ↦ by fin_cases a <;> simp [lam₂, hs_pos]
    have hne : lam₁ ≠ lam₂ := fun h ↦ by
      have h0 := congrFun h 0
      simp only [lam₁, lam₂, Matrix.cons_val_zero] at h0
      have : 0 < sStar := div_pos (Real.log_pos (by norm_num)) (by norm_num)
      linarith
    have hmin_sum : ∀ S : ℝ,
        (1 / 4 : ℝ) * Real.exp (sStar / 2) + (1 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * sStar) ≤
          (1 / 4 : ℝ) * Real.exp (S / 2) + (1 / 4 : ℝ) * Real.exp (-(3 / 2 : ℝ) * S) := by
      intro S
      let r : ℝ := Real.exp (sStar / 2)
      let u : ℝ := Real.exp ((S - sStar) / 2)
      have hr_pos : 0 < r := Real.exp_pos _
      have hu_pos : 0 < u := Real.exp_pos _
      have hr4 : r ^ 4 = 3 := by
        dsimp only [r, sStar]
        rw [← Real.exp_nat_mul]
        have harg : (4 : ℕ) * (Real.log 3 / 2 / 2) = Real.log 3 := by norm_num; ring
        rw [harg, Real.exp_log (by norm_num)]
      have hr3 : r⁻¹ ^ 3 = r / 3 := by
        have hrne : r ≠ 0 := hr_pos.ne'
        calc r⁻¹ ^ 3 = r / r ^ 4 := by field_simp
          _ = r / 3 := by rw [hr4]
      have hexp1 : Real.exp (S / 2) = r * u := by
        dsimp only [r, u]; rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-(3 / 2 : ℝ) * S) = (r / 3) * u⁻¹ ^ 3 := by
        have h1 : Real.exp (-(3 / 2 : ℝ) * S) = (Real.exp (S / 2))⁻¹ ^ 3 := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
        rw [h1, hexp1, mul_inv, mul_pow, hr3]
      have hstar2 : Real.exp (-(3 / 2 : ℝ) * sStar) = r / 3 := by
        have h1 : Real.exp (-(3 / 2 : ℝ) * sStar) = r⁻¹ ^ 3 := by
          dsimp only [r]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
        rw [h1, hr3]
      rw [hexp1, hexp2, hstar2]
      have hpoly : 0 ≤ 3 * u ^ 4 - 4 * u ^ 3 + 1 := by
        linarith [show 3 * u ^ 4 - 4 * u ^ 3 + 1 = (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) by ring,
          mul_nonneg (sq_nonneg (u - 1)) (by positivity : 0 ≤ 3 * u ^ 2 + 2 * u + 1)]
      have hdiv : 4 * u ^ 3 ≤ 3 * u ^ 4 + 1 := by linarith
      have hden : (0 : ℝ) < 12 * u ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos hr_pos hden).le
      have hl : r / (12 * u ^ 3) * (4 * u ^ 3) = r / 3 := by field_simp [hu_pos.ne']; ring
      have hr : r / (12 * u ^ 3) * (3 * u ^ 4 + 1) = r * u / 4 + (r / 3) * u⁻¹ ^ 3 / 4 := by
        field_simp [hu_pos.ne']; ring
      linarith
    have hmin1 : IsMinOn (rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1)
        {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a} lam₁ := fun z _ ↦ by
      change rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam₁ ≤
        rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 z
      rw [a3_rescaledDual_eq, a3_rescaledDual_eq]
      refine Real.log_le_log (by positivity) ?_
      simpa [lam₁, sStar] using hmin_sum (z 0 + z 1)
    have hmin2 : IsMinOn (rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1)
        {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a} lam₂ := fun z _ ↦ by
      change rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam₂ ≤
        rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 z
      rw [a3_rescaledDual_eq, a3_rescaledDual_eq]
      refine Real.log_le_log (by positivity) ?_
      simpa [lam₂, sStar] using hmin_sum (z 0 + z 1)
    have hlog : Integrable (fun x ↦ Real.log (a3Mu2.real {y' | y'.1 = x.1})) a3Mu1 := by
      unfold a3Mu1; exact integrable_dirac (by simp)
    have hgap : ∀ {lam : Fin 2 → ℝ} (hnn : ∀ a, 0 ≤ lam a)
        (hmin : IsMinOn (rescaledDual Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1)
          {z : Fin 2 → ℝ | ∀ a, 0 ≤ z a} lam),
        dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam =
          (primalValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1).toReal := by
      intro lam hnn hmin
      have hkkt := kkt_of_dualMinimizer a3_regularity hlog hnn hmin
      simp only [one_mul] at hkkt
      have hprimal_le : primalValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 ≤
          ENNReal.ofReal (dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam) := by
        rw [hkkt.2.2.2]
        exact (biInf_le _ (gibbsCoupling_mem_initPreservingPlans a3_regularity lam)).trans
          (iInf_le _ hkkt.2.1)
      have hdual_le : ENNReal.ofReal (dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam) ≤
          primalValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 :=
        le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hγ_snd ↦
          weak_duality a3_regularity hlog hnn hγ hγ_snd
      have heq_enn := le_antisymm hdual_le hprimal_le
      have hnn_val : 0 ≤ dualValue Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam := by
        let piC := gibbsCoupling Prod.fst a3Mu1 a3Mu2 (fun _ ↦ 0) a3Feat 1 lam
        have : IsProbabilityMeasure piC := gibbsCoupling_isProbabilityMeasure a3_regularity lam
        have htilt0 : ∫ z, dualTilt (fun _ ↦ 0) a3Feat lam z.1 z.2 ∂piC = 0 := by
          have hrew : (fun z : (Bool × Bool) × Bool × Bool ↦
              dualTilt (fun _ ↦ 0) a3Feat lam z.1 z.2) =
              fun z ↦ -(∑ a : Fin 2, lam a * a3Feat z.2 a) := funext fun z ↦ by
            simp [dualTilt_def]
          have hf_int : ∀ a : Fin 2, Integrable (fun z : (Bool × Bool) × Bool × Bool ↦
              lam a * a3Feat z.2 a) piC := fun a ↦
            (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (3 / 2)
              (Filter.Eventually.of_forall fun z ↦ by
                rw [Real.norm_eq_abs]
                rcases z.2 with ⟨b1, b2⟩
                fin_cases a <;> cases b1 <;> cases b2 <;>
                  simp [a3Feat, rademacher] <;> norm_num)).const_mul _
          rw [hrew, integral_neg, integral_finsetSum Finset.univ fun a _ ↦ hf_int a]
          have hs0 : ∑ a : Fin 2, ∫ z, lam a * a3Feat z.2 a ∂piC = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              rw [integral_const_mul]
              have hmap : ∫ z, a3Feat z.2 a ∂piC = ∫ y, a3Feat y a ∂piC.snd :=
                (integral_map (μ := piC) measurable_snd.aemeasurable
                  (measurable_of_countable (fun y : Bool × Bool ↦ a3Feat y a)
                    ).aestronglyMeasurable).symm
              rw [hmap, gibbsCoupling_snd_eq_gibbsMarginal a3_regularity lam]
              exact hkkt.2.2.1 a
          rw [hs0, neg_zero]
        rw [← (prop1_gibbsCoupling_isDualMinimizer a3_regularity hlog lam).2.2.1, dualObj_def]
        change 1 * (klDiv piC (a3Mu1.prod a3Mu2)).toReal -
          ∫ z, dualTilt _ _ _ z.1 z.2 ∂piC ≥ 0
        rw [htilt0, sub_zero, one_mul]
        exact ENNReal.toReal_nonneg
      rw [← heq_enn, ENNReal.toReal_ofReal hnn_val]
    exact ⟨lam₁, lam₂, hne, hlam1_nn, hlam2_nn, hgap hlam1_nn hmin1, hgap hlam2_nn hmin2⟩

end Erratum3CovarianceAndA2

section Erratum3cAtomlessInit

/-- Uniform initial-temperature measure on `[50, 65]` (`main.tex:487`, `\theta_{\min} = 50`,
`\theta_{\max} = 65`). -/
noncomputable def unifTemp50_65 : Measure ℝ :=
  ENNReal.ofReal (1 / 15) • Measure.restrict volume (Set.Icc (50 : ℝ) 65)

private instance instIsProbUnifTemp50_65 : IsProbabilityMeasure unifTemp50_65 := by
  refine ⟨?_⟩
  rw [unifTemp50_65, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Canonical atomless-initial-temperature trajectory measure on `Trajectory T` witnessing
non-vacuity of the uniform-`\theta_0` hypothesis (`main.tex:487`). -/
noncomputable def whUnifInitMeasure (T : ℕ) : Measure (Trajectory T) :=
  unifTemp50_65.map (fun θ₀ (_ : Fin (T + 1)) ↦ (θ₀, false))

/-- Counterexample to Section 5.1 (`main.tex:487`): when `\theta_0 \sim \mathrm{Unif}([50, 65])`,
every `\mu_2`-fiber `\{y : y_0 = x_0\}` has measure zero, so every initial-preserving plan
`\gamma \in \mathcal{U}(\mu_1)` has `D_{\mathrm{KL}}(\gamma \| \mu_1 \otimes \mu_2) = \infty`,
`¬ SlaterFeasible`, and `primalValue = \infty` (`whUnifInitMeasure` witnesses inhabitation). -/
theorem erratum3c_atomless_init_kl_infinite {T A : ℕ} (c : Trajectory T × Trajectory T → ℝ)
    (f : Trajectory T → Fin A → ℝ) (ε : ℝ) :
    IsProbabilityMeasure (whUnifInitMeasure T) ∧
    (whUnifInitMeasure T).map (fun y : Trajectory T ↦ (y 0).1) = unifTemp50_65 ∧
    ∀ (μ₁ μ₂ : Measure (Trajectory T)), IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      μ₂.map (fun y : Trajectory T ↦ (y 0).1) = unifTemp50_65 →
      (∀ γ ∈ initPreservingPlans trajInit μ₁, klDiv γ (μ₁.prod μ₂) = ∞) ∧
      ¬ SlaterFeasible trajInit μ₁ μ₂ c f ∧
      primalValue trajInit μ₁ μ₂ c f ε = ∞ := by
  have hm_embed :
      Measurable (fun θ₀ : ℝ ↦ (fun (_ : Fin (T + 1)) ↦ (θ₀, false) : Trajectory T)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id.prodMk measurable_const
  have hm_temp : Measurable (fun y : Trajectory T ↦ (y 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hprob_w : IsProbabilityMeasure (whUnifInitMeasure T) := by
    rw [whUnifInitMeasure]
    exact ⟨by rw [Measure.map_apply hm_embed MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_w : (whUnifInitMeasure T).map (fun y : Trajectory T ↦ (y 0).1) = unifTemp50_65 := by
    rw [whUnifInitMeasure, Measure.map_map hm_temp hm_embed]
    simp [Function.comp_def]
  refine ⟨hprob_w, hmap_w, fun μ₁ μ₂ hprob₁ hprob₂ hunif ↦ ?_⟩
  have hzero (x : Trajectory T) : μ₂ {y : Trajectory T | trajInit y = trajInit x} = 0 := by
    have hsub : {y : Trajectory T | trajInit y = trajInit x} ⊆
        (fun y : Trajectory T ↦ (y 0).1) ⁻¹' {(x 0).1} := fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact congrArg Prod.fst hy
    have hmap0 : (μ₂.map (fun y : Trajectory T ↦ (y 0).1)) {(x 0).1} = 0 := by
      rw [hunif, unifTemp50_65, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton _)]
      have hle : volume ({(x 0).1} ∩ Set.Icc (50 : ℝ) 65) ≤ volume {(x 0).1} :=
        measure_mono Set.inter_subset_left
      rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle
      rw [hle, mul_zero]
    rw [Measure.map_apply hm_temp (measurableSet_singleton _)] at hmap0
    exact measure_mono_null hsub hmap0
  have hkl_inf : ∀ γ ∈ initPreservingPlans trajInit μ₁, klDiv γ (μ₁.prod μ₂) = ∞ := by
    intro γ hγ
    by_contra hkl
    have hmeas_eq :
        MeasurableSet {p : Trajectory T × Trajectory T | trajInit p.1 = trajInit p.2} :=
      measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
        ((measurable_pi_apply 0).comp measurable_snd)
    have hae := ae_fiber_pos_of_klDiv_ne_top hmeas_eq hγ hkl
    have hae_false : ∀ᵐ x ∂μ₁, False :=
      hae.mono fun x hx ↦ by simp [measureReal_def, hzero x] at hx
    rw [ae_iff] at hae_false
    simp at hae_false
  refine ⟨hkl_inf, ?_, ?_⟩
  · rintro ⟨_, γ₀, _, hγ₀, hkl₀, _, _⟩
    exact hkl₀ (hkl_inf γ₀ hγ₀)
  · rw [primalValue_def]
    refine le_antisymm le_top (le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun _ ↦ ?_)
    rw [primalObj_eq_top fun h ↦ h.2 (hkl_inf γ hγ)]

end Erratum3cAtomlessInit

end Papers.arxiv_2508_20059
