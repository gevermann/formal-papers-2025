module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Papers.arxiv_2509_08924.StationaryDynamics

/-!
# Subadditive Asymptotic Contraction Rate of Random Dynamical Propagators

Formalizes the asymptotic contraction rate $\kappa(\omega) \in [0, 1)$ of a random quantum
dynamical propagator via Kingman's extended subadditive ergodic theorem, proving almost-sure
strictness $\kappa(\omega) < 1$, the continuous-time forward and backward logarithmic and root
limits, essential $\theta_h$-invariance, and deterministic collapse under ergodicity from
Section 3.1 of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».DynamicalPropagator.contractionLogCocycle`, `xiLimit`,
  `contractionRate`: extended subadditive log-contraction cocycle and asymptotic rate $\kappa$.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.contractionRate_lt_one_ae`,
  `ae_tendsto_erealLog_contractionCoeff_div_atTop`, `ae_tendsto_rpow_contractionCoeff_atTop`,
  `ae_tendsto_erealLog_contractionCoeff_div_atBot`, `ae_tendsto_rpow_contractionCoeff_atBot`.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.isEssentiallyInvariantFun_contractionRate`,
  `exists_const_contractionRate_of_isErgodic`.

## Source correspondence

Corresponds to `Sections/3_basic_results.tex`, Subsection 3.1:
* `\label{lemma:kappa}` (`\label{eq:kappa}`): `contractionRate_lt_one_ae`,
  `ae_tendsto_erealLog_contractionCoeff_div_atTop`, `ae_tendsto_rpow_contractionCoeff_atTop`,
  `ae_tendsto_erealLog_contractionCoeff_div_atBot`, `ae_tendsto_rpow_contractionCoeff_atBot`.
* `\label{lemma:kappa_is_invariant}`: `isEssentiallyInvariantFun_contractionRate`,
  `exists_const_contractionRate_of_isErgodic`.

-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_08924

section ContractionRate

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

private lemma contractionCoeff_comp_le_of_both {φ ψ : SuperOp D}
    (hφ : φ ∈ BothPosFaithfulCone D) (hψ : ψ ∈ BothPosFaithfulCone D) :
    contractionCoeff (φ.comp ψ) ≤ contractionCoeff φ * contractionCoeff ψ :=
  contractionCoeff_comp_le ((mem_bothPosFaithfulCone_iff φ).mp hφ).1
    ((mem_bothPosFaithfulCone_iff ψ).mp hψ).1

/-- Guarded discrete contraction-log cocycle $F_n(\omega) = \ln c(\varphi_{0,n}^\omega)$ valued in
$[-\infty, 0]$. -/
noncomputable def DynamicalPropagator.contractionLogCocycle (prop : DynamicalPropagator env D)
    (n : ℕ) (ω : Ω) : EReal := by
  classical
  exact MeasureTheory.erealLog
    (if prop.φ 0 (n : ℝ) ω ∈ BothPosFaithfulCone D then
      contractionCoeff (prop.φ 0 (n : ℝ) ω) else 1)

private lemma contractionLogCocycle_nonpos (prop : DynamicalPropagator env D) (n : ℕ) (ω : Ω) :
    prop.contractionLogCocycle n ω ≤ 0 := by
  classical
  rw [DynamicalPropagator.contractionLogCocycle, ← MeasureTheory.erealLog_one]
  refine MeasureTheory.erealLog_mono ?_
  split_ifs; exacts [contractionCoeff_le_one _, le_rfl]

/-- Under `SatisfiesAssumption1`, `contractionLogCocycle` is an extended subadditive cocycle over
the unit time shift $\theta_1$. -/
theorem DynamicalPropagator.isExtendedSubadditiveCocycle_contractionLogCocycle
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    MeasureTheory.IsExtendedSubadditiveCocycle (env.shiftEquiv 1) prop.contractionLogCocycle
      env.ℙ := by
  classical
  refine ⟨fun n _ ↦ MeasureTheory.measurable_erealLog.comp
    ((measurable_ite_bothPosFaithfulCone_contractionCoeff D 1).comp
      (prop.measurable_φ (Nat.cast_nonneg n))),
    fun n _ ω ↦ MeasureTheory.erealLog_ne_top _, ?_, fun m n _ _ ↦ ?_⟩
  · have hzero : (fun ω : Ω ↦ max (prop.contractionLogCocycle 1 ω).toReal 0) = fun _ ↦ 0 := by
      ext ω; exact max_eq_right (EReal.toReal_nonpos (contractionLogCocycle_nonpos prop 1 ω))
    rw [hzero]; exact integrable_const 0
  · filter_upwards [prop.ae_valid, h1,
      ((env.measurePreserving_shiftEquiv 1).iterate m).quasiMeasurePreserving.ae h1] with
      ω ⟨_, hcoc, hcov⟩ hcone hcone_shift
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmn0 : (0 : ℝ) ≤ ((m + n : ℕ) : ℝ) := Nat.cast_nonneg (m + n)
    rw [env.iterate_shiftEquiv_one] at hcone_shift ⊢
    simp only [DynamicalPropagator.contractionLogCocycle, hcone hmn0, hcone hm0,
      hcone_shift hn0, ↓reduceIte]
    have hcomp : prop.φ 0 ((m + n : ℕ) : ℝ) ω =
        (prop.φ 0 (n : ℝ) (env.θ (m : ℝ) ω)).comp (prop.φ 0 (m : ℝ) ω) := by
      rw [← hcov (m : ℝ) hn0, zero_add, add_comm (n : ℝ) (m : ℝ), ← Nat.cast_add]
      exact (hcoc hm0 (by push_cast; linarith)).symm
    rw [hcomp, ← MeasureTheory.erealLog_mul (contractionCoeff_nonneg _)
      (contractionCoeff_nonneg _), mul_comm (contractionCoeff (prop.φ 0 (m : ℝ) ω))]
    exact MeasureTheory.erealLog_mono (contractionCoeff_comp_le_of_both (hcone_shift hn0)
      (hcone hm0))

/-- Extended subadditive asymptotic log-contraction rate $\xi(\omega) \in [-\infty, 0]$. -/
noncomputable def DynamicalPropagator.xiLimit (prop : DynamicalPropagator env D) (ω : Ω) : EReal :=
  min (MeasureTheory.extendedSubadditiveLimit (env.shiftEquiv 1) prop.contractionLogCocycle
    env.ℙ ω) 0

/-- Asymptotic exponential contraction rate $\kappa(\omega) = e^{\xi(\omega)} \in [0, 1]$. -/
noncomputable def DynamicalPropagator.contractionRate (prop : DynamicalPropagator env D) (ω : Ω) :
    ℝ := if prop.xiLimit ω = ⊥ then 0 else Real.exp (prop.xiLimit ω).toReal

lemma DynamicalPropagator.xiLimit_nonpos (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.xiLimit ω ≤ 0 := min_le_right _ _

lemma DynamicalPropagator.xiLimit_ne_top (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.xiLimit ω ≠ ⊤ := ((prop.xiLimit_nonpos ω).trans_lt (EReal.coe_lt_top (0 : ℝ))).ne

lemma DynamicalPropagator.measurable_xiLimit (prop : DynamicalPropagator env D) :
    Measurable prop.xiLimit :=
  (MeasureTheory.measurable_extendedSubadditiveLimit _ _ _).min measurable_const

lemma DynamicalPropagator.contractionRate_nonneg (prop : DynamicalPropagator env D) (ω : Ω) :
    0 ≤ prop.contractionRate ω := by
  rw [contractionRate]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

lemma DynamicalPropagator.contractionRate_le_one (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.contractionRate ω ≤ 1 := by
  rw [contractionRate]; split_ifs
  exacts [zero_le_one, Real.exp_le_one_iff.mpr (EReal.toReal_nonpos (prop.xiLimit_nonpos ω))]

@[fun_prop]
lemma DynamicalPropagator.measurable_contractionRate (prop : DynamicalPropagator env D) :
    Measurable prop.contractionRate := by
  classical
  exact Measurable.ite (prop.measurable_xiLimit (measurableSet_singleton ⊥)) measurable_const
    (Real.continuous_exp.measurable.comp (measurable_ereal_toReal.comp prop.measurable_xiLimit))

@[simp]
lemma DynamicalPropagator.erealLog_contractionRate (prop : DynamicalPropagator env D) (ω : Ω) :
    MeasureTheory.erealLog (prop.contractionRate ω) = prop.xiLimit ω := by
  rw [contractionRate]; split_ifs with hbot
  · rw [MeasureTheory.erealLog_zero, hbot]
  · rw [MeasureTheory.erealLog_of_pos (Real.exp_pos _), Real.log_exp]
    exact EReal.coe_toReal (prop.xiLimit_ne_top ω) hbot

private lemma xiLimit_ae_eq_extendedSubadditiveLimit (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) :
    prop.xiLimit =ᵐ[env.ℙ]
      MeasureTheory.extendedSubadditiveLimit (env.shiftEquiv 1) prop.contractionLogCocycle
        env.ℙ := by
  have hT := env.measurePreserving_shiftEquiv 1
  have hF := prop.isExtendedSubadditiveCocycle_contractionLogCocycle h1
  filter_upwards [MeasureTheory.ae_tendsto_extendedSubadditiveLimit hT hF] with ω hlim
  refine min_eq_left (le_of_tendsto' hlim fun n ↦ ?_)
  rw [← EReal.coe_natCast]
  exact EReal.div_nonpos_of_nonpos_of_nonneg (contractionLogCocycle_nonpos prop n ω)
    (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))

/-- Under `SatisfiesAssumption1` and `SatisfiesAssumption2`, $\kappa(\omega) < 1$
$\mathbb{P}$-almost surely. -/
theorem DynamicalPropagator.contractionRate_lt_one_ae (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, prop.contractionRate ω < 1 := by
  let T := env.shiftEquiv 1
  have hT := env.measurePreserving_shiftEquiv 1
  have hF := prop.isExtendedSubadditiveCocycle_contractionLogCocycle h1
  let H := MeasureTheory.truncatedCocycle prop.contractionLogCocycle 1
  have hH := hT.isSubadditiveCocycle_truncatedCocycle hF 1
  have hbdd := hT.bddBelow_integral_div_truncatedCocycle hF 1
  let L₁ := MeasureTheory.subadditiveLimit T H env.ℙ
  have hH_np : ∀ n ω, H n ω ≤ 0 := fun n ω ↦ by
    dsimp only [H]
    rw [MeasureTheory.truncatedCocycle_apply]
    exact EReal.toReal_nonpos (max_le (contractionLogCocycle_nonpos prop n ω)
      (EReal.coe_nonpos.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])))
  have hL₁_np : L₁ ≤ᵐ[env.ℙ] 0 := by
    filter_upwards [MeasureTheory.ae_tendsto_subadditiveLimit hT hH hbdd] with ω hlim
    exact le_of_tendsto' hlim fun n ↦ div_nonpos_of_nonpos_of_nonneg (hH_np n ω) (Nat.cast_nonneg n)
  let A : Set Ω := {ω | 0 ≤ L₁ ω}
  have hA_inv : MeasurableSet[MeasurableSpace.invariants (T : Ω → Ω)] A :=
    measurableSet_Ici.preimage (MeasureTheory.measurable_invariants_subadditiveLimit T H env.ℙ)
  have hA_meas : MeasurableSet A := MeasurableSpace.invariants_le (T : Ω → Ω) _ hA_inv
  have hPA_zero : env.ℙ A = 0 := by
    by_contra hPA_pos
    have hint_A_zero : ∫ ω in A, L₁ ω ∂env.ℙ = 0 := by
      have hae0 : ∀ᵐ ω ∂env.ℙ.restrict A, L₁ ω = 0 := by
        filter_upwards [ae_restrict_of_ae hL₁_np, ae_restrict_mem hA_meas] with ω hle hge
        exact le_antisymm hle hge
      simp [integral_congr_ae hae0]
    have hex_neg : ∀ᵐ ω ∂env.ℙ, ∃ N : ℕ, 1 ≤ N ∧ H N ω < 0 := by
      filter_upwards [h1, h2, prop.strictPositivity_beyond_tau h1] with ω hcone ⟨htau, _⟩ ⟨_, hsp⟩
      obtain ⟨N, hN1, hlt_N⟩ := prop.exists_nat_gt_of_tauPlus_lt_top htau
      have hc_lt : contractionCoeff (prop.φ 0 (N : ℝ) ω) < 1 :=
        (hsp (N : ℝ) hlt_N).contractionCoeff_lt_one
      refine ⟨N, hN1, ?_⟩
      have hF_lt : prop.contractionLogCocycle N ω < 0 := by
        classical
        simp only [DynamicalPropagator.contractionLogCocycle, hcone (Nat.cast_nonneg N), ↓reduceIte]
        by_cases hc0 : contractionCoeff (prop.φ 0 (N : ℝ) ω) ≤ 0
        · simp [MeasureTheory.erealLog_of_nonpos hc0]
        · rw [MeasureTheory.erealLog_of_pos (lt_of_not_ge hc0), ← EReal.coe_zero,
            EReal.coe_lt_coe_iff]
          exact Real.log_neg (lt_of_not_ge hc0) hc_lt
      have hN_neg : -(1 : ℝ) * (N : ℝ) < 0 := by
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1; linarith
      have hmax_lt : max (prop.contractionLogCocycle N ω) ((-(1 : ℝ) * (N : ℝ) : ℝ) : EReal) < 0 :=
        max_lt hF_lt (EReal.coe_neg'.mpr hN_neg)
      have hne_bot : max (prop.contractionLogCocycle N ω) ((-(1 : ℝ) * (N : ℝ) : ℝ) : EReal) ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_max_right _ _)).ne'
      have hne_top : max (prop.contractionLogCocycle N ω) ((-(1 : ℝ) * (N : ℝ) : ℝ) : EReal) ≠ ⊤ :=
        (hmax_lt.trans (EReal.coe_lt_top (0 : ℝ))).ne
      dsimp only [H]
      rw [MeasureTheory.truncatedCocycle_apply, Nat.cast_one, ← EReal.coe_lt_coe_iff,
        EReal.coe_zero]
      exact (EReal.coe_toReal hne_top hne_bot).trans_lt hmax_lt
    have hex_N : ∃ N : ℕ, 1 ≤ N ∧ env.ℙ (A ∩ {ω | H N ω < 0}) ≠ 0 := by
      by_contra! hall0
      have hcover : A ≤ᵐ[env.ℙ] ⋃ N : ℕ, (if 1 ≤ N then A ∩ {ω | H N ω < 0} else ∅) := by
        filter_upwards [hex_neg] with ω ⟨N, hN1, hHN⟩ hωA
        exact mem_iUnion.mpr ⟨N, by simp [hN1, hωA, hHN]⟩
      have hunion0 : env.ℙ (⋃ N : ℕ, (if 1 ≤ N then A ∩ {ω | H N ω < 0} else ∅)) = 0 :=
        measure_iUnion_null_iff.mpr fun N ↦ by
          split_ifs with hN1; exacts [hall0 N hN1, measure_empty]
      exact hPA_pos (measure_mono_null_ae hcover hunion0)
    obtain ⟨N, hN1, hmeas_pos⟩ := hex_N
    have hN_int : Integrable (H N) env.ℙ := hH.integrable hN1
    have hint_neg : ∫ ω in A, H N ω ∂env.ℙ < 0 := by
      have hpos_neg : 0 < ∫ ω in A, -H N ω ∂env.ℙ := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun ω ↦ neg_nonneg.mpr (hH_np N ω)) hN_int.neg.integrableOn,
          Measure.restrict_apply' hA_meas]
        have heq_supp : Function.support (fun ω ↦ -H N ω) ∩ A = A ∩ {ω | H N ω < 0} := by
          ext ω; simp only [Function.mem_support, mem_inter_iff, mem_ofPred_eq, neg_ne_zero]
          exact ⟨fun ⟨hne, hAω⟩ ↦ ⟨hAω, lt_of_le_of_ne (hH_np N ω) hne⟩,
            fun ⟨hAω, hlt⟩ ↦ ⟨hlt.ne, hAω⟩⟩
        rw [heq_supp]; exact pos_iff_ne_zero.mpr hmeas_pos
      rw [integral_neg] at hpos_neg; linarith
    have hint_le : ∫ ω in A, L₁ ω ∂env.ℙ ≤
        ∫ ω in A, env.ℙ[H N | MeasurableSpace.invariants (T : Ω → Ω)] ω / (N : ℝ) ∂env.ℙ :=
      setIntegral_mono_ae (MeasureTheory.integrable_subadditiveLimit hT hH hbdd).integrableOn
        (integrable_condExp.div_const (N : ℝ)).integrableOn
        (MeasureTheory.subadditiveLimit_ae_le_condExp_div hT hH hbdd hN1)
    rw [hint_A_zero, integral_div, setIntegral_condExp (MeasurableSpace.invariants_le (T : Ω → Ω))
      hN_int hA_inv] at hint_le
    exact not_lt_of_ge hint_le (div_neg_of_neg_of_pos hint_neg (Nat.cast_pos.mpr hN1))
  have hae_neg : ∀ᵐ ω ∂env.ℙ, L₁ ω < 0 :=
    ae_iff.mpr (by simpa only [A, not_lt] using hPA_zero)
  filter_upwards [hae_neg] with ω hL₁_neg
  have hxi_lt : prop.xiLimit ω < 0 :=
    ((min_le_left _ _).trans (iInf_le (fun M : ℕ ↦ (MeasureTheory.subadditiveLimit T
      (MeasureTheory.truncatedCocycle prop.contractionLogCocycle M) env.ℙ ω : EReal)) 1)).trans_lt
        (EReal.coe_neg'.mpr hL₁_neg)
  rw [DynamicalPropagator.contractionRate]; split_ifs with hbot
  · exact zero_lt_one
  · exact Real.exp_lt_one_iff.mpr
      (EReal.coe_lt_coe_iff.mp ((EReal.coe_toReal (prop.xiLimit_ne_top ω) hbot).trans_lt hxi_lt))

private lemma tendsto_erealLog_div_and_rpow_of_antitone {g : ℝ → ℝ}
    (hg0 : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1)
    (hanti : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → g v ≤ g u) {ξ : EReal} (hξ : ξ ≤ 0)
    (hlim : Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog (g (n : ℝ)) / (n : EReal)) atTop (𝓝 ξ)) :
    Tendsto (fun t : ℝ ↦ MeasureTheory.erealLog (g t) / (t : EReal)) atTop (𝓝 ξ) ∧
      Tendsto (fun t : ℝ ↦ g t ^ t⁻¹) atTop (𝓝 (if ξ = ⊥ then 0 else Real.exp ξ.toReal)) := by
  have hfloor_div : Tendsto (fun t : ℝ ↦ (Nat.floor t : ℝ) / t) atTop (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at hsub
    have hlo : Tendsto (fun t : ℝ ↦ (t - 1) / t) atTop (𝓝 1) := hsub.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      field_simp [(zero_lt_one.trans_le ht).ne'])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [div_le_div_iff_of_pos_right (zero_lt_one.trans_le ht)]
      linarith [Nat.lt_floor_add_one t]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (div_le_one (zero_lt_one.trans_le ht)).mpr (Nat.floor_le (zero_le_one.trans ht))
  have hceil_div : Tendsto (fun t : ℝ ↦ ((Nat.floor t + 1 : ℕ) : ℝ) / t) atTop (𝓝 1) := by
    have hadd : Tendsto (fun t : ℝ ↦ (Nat.floor t : ℝ) / t + t⁻¹) atTop (𝓝 (1 + 0)) :=
      hfloor_div.add tendsto_inv_atTop_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    push_cast; field_simp [(zero_lt_one.trans_le ht).ne']
  by_cases hbot : ξ = ⊥
  · rw [hbot, ite_eq_left rfl]
    have hlog_bot : Tendsto (fun t : ℝ ↦ MeasureTheory.erealLog (g t) / (t : EReal))
        atTop (𝓝 ⊥) := by
      rw [EReal.tendsto_nhds_bot_iff_real]; intro x
      let y : ℝ := min x 0 - 1
      have hy_lt_x : y < x := by dsimp [y]; linarith [min_le_left x 0]
      rw [hbot, EReal.tendsto_nhds_bot_iff_real] at hlim
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim y)
      have hev_rat : ∀ᶠ t : ℝ in atTop, y * ((Nat.floor t : ℝ) / t) < x :=
        (tendsto_const_nhds.mul hfloor_div).eventually
          (Iio_mem_nhds (by simpa only [mul_one] using hy_lt_x))
      filter_upwards [eventually_ge_atTop (max (N₁ : ℝ) 1), hev_rat] with t ht hrat
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      let n : ℕ := Nat.floor t
      have hnN : N₁ ≤ n := Nat.le_floor ((le_max_left _ _).trans ht)
      have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; exact ht1)
      have hgt_le : g t ≤ g (n : ℝ) := hanti (Nat.cast_nonneg n) (Nat.floor_le ht0.le)
      by_cases hgt0 : g t ≤ 0
      · rw [MeasureTheory.erealLog_of_nonpos hgt0, EReal.bot_div_of_pos_ne_top
          (EReal.coe_pos.mpr ht0) (EReal.coe_ne_top t)]
        exact EReal.bot_lt_coe x
      · have hgt_pos : 0 < g t := lt_of_not_ge hgt0
        have hgn_pos : 0 < g (n : ℝ) := hgt_pos.trans_le hgt_le
        have hn_step := hN₁ n hnN
        rw [MeasureTheory.erealLog_of_pos hgn_pos, ← EReal.coe_natCast, ← EReal.coe_div,
          EReal.coe_lt_coe_iff, div_lt_iff₀ (Nat.cast_pos.mpr hn1)] at hn_step
        rw [MeasureTheory.erealLog_of_pos hgt_pos, ← EReal.coe_div, EReal.coe_lt_coe_iff]
        calc Real.log (g t) / t ≤ (y * (n : ℝ)) / t :=
              div_le_div_of_nonneg_right ((Real.log_le_log hgt_pos hgt_le).trans hn_step.le) ht0.le
          _ = y * ((n : ℝ) / t) := mul_div_assoc y (n : ℝ) t
          _ < x := hrat
    refine ⟨hlog_bot, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (EReal.tendsto_nhds_bot_iff_real.mp hlog_bot) (Real.log (ε / 2))] with t ht hlt
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.dist_eq, sub_zero]
    by_cases hgt0 : g t ≤ 0
    · rw [le_antisymm hgt0 (hg0 ht0.le).1, Real.zero_rpow (inv_ne_zero ht0.ne'), abs_zero]; exact hε
    · have hgt_pos : 0 < g t := lt_of_not_ge hgt0
      rw [MeasureTheory.erealLog_of_pos hgt_pos, ← EReal.coe_div, EReal.coe_lt_coe_iff] at hlt
      rw [abs_of_pos (Real.rpow_pos_of_pos hgt_pos _), Real.rpow_def_of_pos hgt_pos,
        ← div_eq_mul_inv]
      exact (Real.exp_lt_exp.mpr hlt).trans_le (by rw [Real.exp_log (half_pos hε)]; linarith)
  · rw [ite_eq_right hbot]
    let r : ℝ := ξ.toReal
    have hr_coe : (r : EReal) = ξ := EReal.coe_toReal ((hξ.trans_lt (EReal.coe_lt_top 0)).ne) hbot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hlim.eventually (Ioi_mem_nhds
      (by rw [← hr_coe, EReal.coe_lt_coe_iff]; linarith : ((r - 1 : ℝ) : EReal) < ξ))).and
        (eventually_ge_atTop 1))
    have hgn_pos : ∀ n : ℕ, N₀ ≤ n → 0 < g (n : ℝ) := fun n hn ↦ by
      obtain ⟨hlt, hn1⟩ := hN₀ n hn
      by_contra hle
      rw [MeasureTheory.erealLog_of_nonpos (le_of_not_gt hle), ← EReal.coe_natCast,
        EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (Nat.cast_pos.mpr hn1))
          (EReal.coe_ne_top _)] at hlt
      exact not_lt_bot hlt
    have hseq_real : Tendsto (fun n : ℕ ↦ Real.log (g (n : ℝ)) / (n : ℝ)) atTop (𝓝 r) := by
      refine EReal.tendsto_coe.mp (hr_coe ▸ hlim.congr' ?_)
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [MeasureTheory.erealLog_of_pos (hgn_pos n hn), EReal.coe_div, EReal.coe_natCast]
    have hseq_succ : Tendsto (fun n : ℕ ↦ Real.log (g ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 r) := (tendsto_add_atTop_iff_nat 1).mpr hseq_real
    have hreal_t : Tendsto (fun t : ℝ ↦ Real.log (g t) / t) atTop (𝓝 r) := by
      have hlo : Tendsto (fun t : ℝ ↦
          (Real.log (g ((Nat.floor t + 1 : ℕ) : ℝ)) / ((Nat.floor t + 1 : ℕ) : ℝ)) *
            (((Nat.floor t + 1 : ℕ) : ℝ) / t)) atTop (𝓝 (r * 1)) :=
        (hseq_succ.comp tendsto_nat_floor_atTop).mul hceil_div
      have hhi : Tendsto (fun t : ℝ ↦
          (Real.log (g (Nat.floor t : ℝ)) / (Nat.floor t : ℝ)) * ((Nat.floor t : ℝ) / t))
            atTop (𝓝 (r * 1)) :=
        (hseq_real.comp tendsto_nat_floor_atTop).mul hfloor_div
      rw [mul_one] at hlo hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 1)] with t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
        let n : ℕ := Nat.floor t
        have hnN : N₀ ≤ n := Nat.le_floor ((le_max_left _ _).trans ht)
        have hpos_s : 0 < g ((n + 1 : ℕ) : ℝ) := hgn_pos (n + 1) (by omega)
        have hle_s : g ((n + 1 : ℕ) : ℝ) ≤ g t :=
          hanti ht0.le ((Nat.lt_floor_add_one t).le.trans_eq (Nat.cast_succ n).symm)
        rw [div_mul_div_cancel₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)).ne']
        exact div_le_div_of_nonneg_right (Real.log_le_log hpos_s hle_s) ht0.le
      · filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 1)] with t ht
        have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht1
        let n : ℕ := Nat.floor t
        have hnN : N₀ ≤ n := Nat.le_floor ((le_max_left _ _).trans ht)
        have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; exact ht1)
        have hle_n : g t ≤ g (n : ℝ) := hanti (Nat.cast_nonneg n) (Nat.floor_le ht0.le)
        have hpos_t : 0 < g t := (hgn_pos (n + 1) (by omega)).trans_le
          (hanti ht0.le ((Nat.lt_floor_add_one t).le.trans_eq (Nat.cast_succ n).symm))
        rw [div_mul_div_cancel₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n).ne']
        exact div_le_div_of_nonneg_right (Real.log_le_log hpos_t hle_n) ht0.le
    have hgt_ev_pos : ∀ᶠ t : ℝ in atTop, 0 < g t := by
      filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 1)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
      have hnN : N₀ ≤ Nat.floor t + 1 :=
        (Nat.le_floor ((le_max_left _ _).trans ht)).trans (Nat.le_succ _)
      exact (hgn_pos _ hnN).trans_le
        (hanti ht0.le ((Nat.lt_floor_add_one t).le.trans_eq (Nat.cast_succ _).symm))
    refine ⟨?_, ?_⟩
    · rw [← hr_coe]
      exact (EReal.tendsto_coe.mpr hreal_t).congr' (hgt_ev_pos.mono fun t hpos ↦ by
        dsimp only; rw [MeasureTheory.erealLog_of_pos hpos, EReal.coe_div])
    · exact (Real.continuous_exp.continuousAt.tendsto.comp hreal_t).congr'
        (hgt_ev_pos.mono fun t hpos ↦ by
          simp only [Function.comp_apply, Real.rpow_def_of_pos hpos, div_eq_mul_inv])

private lemma ae_tendsto_forward_aux (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun t : ℝ ↦ MeasureTheory.erealLog (contractionCoeff (prop.φ 0 t ω)) / (t : EReal))
        atTop (𝓝 (prop.xiLimit ω)) ∧
      Tendsto (fun t : ℝ ↦ (contractionCoeff (prop.φ 0 t ω)) ^ t⁻¹)
        atTop (𝓝 (prop.contractionRate ω)) := by
  have hT := env.measurePreserving_shiftEquiv 1
  have hF := prop.isExtendedSubadditiveCocycle_contractionLogCocycle h1
  filter_upwards [prop.ae_valid, h1, MeasureTheory.ae_tendsto_extendedSubadditiveLimit hT hF,
    xiLimit_ae_eq_extendedSubadditiveLimit prop h1] with ω ⟨_, hcoc, _⟩ hcone hlim hxi_eq
  have hlim' : Tendsto (fun n : ℕ ↦
      MeasureTheory.erealLog (contractionCoeff (prop.φ 0 (n : ℝ) ω)) / (n : EReal))
        atTop (𝓝 (prop.xiLimit ω)) := by
    rw [hxi_eq]
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    classical
    simp [DynamicalPropagator.contractionLogCocycle, hcone (Nat.cast_nonneg n)]
  exact tendsto_erealLog_div_and_rpow_of_antitone
    (fun t _ ↦ ⟨contractionCoeff_nonneg _, contractionCoeff_le_one _⟩)
    (fun u v hu huv ↦ by
      rw [← hcoc hu huv]
      exact (contractionCoeff_comp_le_of_both (hcone huv) (hcone hu)).trans
        (mul_le_of_le_one_left (contractionCoeff_nonneg _) (contractionCoeff_le_one _)))
    (prop.xiLimit_nonpos ω) hlim'

/-- Under `SatisfiesAssumption1`, $t^{-1} \ln c(\varphi_{0,t}^\omega) \to \ln \kappa(\omega)$
almost surely as $t \to \infty$. -/
theorem DynamicalPropagator.ae_tendsto_erealLog_contractionCoeff_div_atTop
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun t : ℝ ↦ MeasureTheory.erealLog (contractionCoeff (prop.φ 0 t ω)) / (t : EReal))
        atTop (𝓝 (MeasureTheory.erealLog (prop.contractionRate ω))) :=
  (ae_tendsto_forward_aux prop h1).mono fun ω hω ↦ by
    rw [prop.erealLog_contractionRate ω]; exact hω.1

/-- Under `SatisfiesAssumption1`, $c(\varphi_{0,t}^\omega)^{1/t} \to \kappa(\omega)$ almost surely
as $t \to \infty$. -/
theorem DynamicalPropagator.ae_tendsto_rpow_contractionCoeff_atTop
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun t : ℝ ↦ (contractionCoeff (prop.φ 0 t ω)) ^ t⁻¹)
        atTop (𝓝 (prop.contractionRate ω)) :=
  (ae_tendsto_forward_aux prop h1).mono fun _ hω ↦ hω.2

private lemma ae_tendsto_backward_aux (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun u : ℝ ↦ MeasureTheory.erealLog (contractionCoeff (prop.φ (-u) 0 ω)) /
        (u : EReal)) atTop (𝓝 (prop.xiLimit ω)) ∧
      Tendsto (fun u : ℝ ↦ (contractionCoeff (prop.φ (-u) 0 ω)) ^ u⁻¹) atTop
        (𝓝 (prop.contractionRate ω)) := by
  have hT := env.measurePreserving_shiftEquiv 1
  have hF := prop.isExtendedSubadditiveCocycle_contractionLogCocycle h1
  filter_upwards [prop.ae_valid, h1,
    MeasureTheory.ae_tendsto_extendedSubadditiveLimit_reversed hT hF,
    xiLimit_ae_eq_extendedSubadditiveLimit prop h1] with ω ⟨_, hcoc, hcov⟩ hcone hrev hxi_eq
  have hlim' : Tendsto (fun n : ℕ ↦
      MeasureTheory.erealLog (contractionCoeff (prop.φ (-(n : ℝ)) 0 ω)) / (n : EReal))
        atTop (𝓝 (prop.xiLimit ω)) := by
    rw [hxi_eq]
    refine hrev.congr' (Eventually.of_forall fun n ↦ ?_)
    classical
    have hsh := hcov (-(n : ℝ)) (Nat.cast_nonneg n)
    simp only [zero_add, add_neg_cancel] at hsh
    have hcone_neg : prop.φ (-(n : ℝ)) 0 ω ∈ BothPosFaithfulCone D :=
      hcone (neg_nonpos.mpr (Nat.cast_nonneg n))
    dsimp only [DynamicalPropagator.contractionLogCocycle]
    rw [env.iterate_shiftEquiv_one_symm, ← hsh]
    simp only [hcone_neg, ↓reduceIte]
  exact tendsto_erealLog_div_and_rpow_of_antitone
    (fun u _ ↦ ⟨contractionCoeff_nonneg _, contractionCoeff_le_one _⟩)
    (fun u v hu huv ↦ by
      rw [← hcoc (neg_le_neg huv) (neg_nonpos.mpr hu)]
      exact (contractionCoeff_comp_le_of_both (hcone (neg_nonpos.mpr hu))
        (hcone (neg_le_neg huv))).trans
        (mul_le_of_le_one_right (contractionCoeff_nonneg _) (contractionCoeff_le_one _)))
    (prop.xiLimit_nonpos ω) hlim'

/-- Under `SatisfiesAssumption1`, $|s|^{-1} \ln c(\varphi_{s,0}^\omega) \to \ln \kappa(\omega)$
almost surely as $s \to -\infty$. -/
theorem DynamicalPropagator.ae_tendsto_erealLog_contractionCoeff_div_atBot
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun s : ℝ ↦ MeasureTheory.erealLog (contractionCoeff (prop.φ s 0 ω)) /
        ((|s| : ℝ) : EReal)) atBot (𝓝 (MeasureTheory.erealLog (prop.contractionRate ω))) := by
  filter_upwards [ae_tendsto_backward_aux prop h1] with ω ⟨hlog, _⟩
  rw [prop.erealLog_contractionRate ω]
  refine (hlog.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  dsimp only [Function.comp_apply]
  rw [neg_neg, abs_of_nonpos hs]

/-- Under `SatisfiesAssumption1`, $c(\varphi_{s,0}^\omega)^{1/|s|} \to \kappa(\omega)$ almost
surely as $s \to -\infty$. -/
theorem DynamicalPropagator.ae_tendsto_rpow_contractionCoeff_atBot
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      Tendsto (fun s : ℝ ↦ (contractionCoeff (prop.φ s 0 ω)) ^ (|s|⁻¹))
        atBot (𝓝 (prop.contractionRate ω)) := by
  filter_upwards [ae_tendsto_backward_aux prop h1] with ω ⟨_, hrpow⟩
  refine (hrpow.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  dsimp only [Function.comp_apply]
  rw [neg_neg, abs_of_nonpos hs]

/-- Under `SatisfiesAssumption1`, the contraction rate $\kappa$ is essentially invariant under
every time shift $\theta_h$. -/
theorem DynamicalPropagator.isEssentiallyInvariantFun_contractionRate
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    IsEssentiallyInvariantFun env prop.contractionRate := by
  have hpos_case : ∀ {h : ℝ}, 0 < h →
      (fun ω ↦ prop.contractionRate (env.θ h ω)) =ᵐ[env.ℙ] prop.contractionRate := by
    intro h hh
    have hlim := prop.ae_tendsto_rpow_contractionCoeff_atTop h1
    have hle_ae : prop.contractionRate ≤ᵐ[env.ℙ] fun ω ↦ prop.contractionRate (env.θ h ω) := by
      filter_upwards [prop.ae_valid, h1,
        (env.measurePreserving h).quasiMeasurePreserving.ae h1, hlim,
        (env.measurePreserving h).quasiMeasurePreserving.ae hlim] with
        ω ⟨_, hcoc, hcov⟩ hcone hcone_sh h1w h2w
      have h1_sh : Tendsto (fun t : ℝ ↦ (contractionCoeff (prop.φ 0 (t + h) ω)) ^ ((t + h)⁻¹))
          atTop (𝓝 (prop.contractionRate ω)) :=
        h1w.comp (tendsto_atTop_add_const_right atTop h tendsto_id)
      have hrat : Tendsto (fun t : ℝ ↦ t / (t + h)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun t : ℝ ↦ (1 + h * t⁻¹)⁻¹) atTop (𝓝 ((1 + h * 0)⁻¹)) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).inv₀ (by simp)
        simp only [mul_zero, add_zero, inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        have hth0 : 0 < t + h := by linarith
        field_simp [ht0.ne', hth0.ne']
      have h2_pow : Tendsto (fun t : ℝ ↦
          ((contractionCoeff (prop.φ 0 t (env.θ h ω))) ^ t⁻¹) ^ (t / (t + h)))
            atTop (𝓝 (prop.contractionRate (env.θ h ω))) := by
        have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ p.2)
            (prop.contractionRate (env.θ h ω), (1 : ℝ)) :=
          Real.continuousAt_rpow (p := (prop.contractionRate (env.θ h ω), (1 : ℝ)))
            (Or.inr one_pos)
        have hcomp := hcont.tendsto.comp (h2w.prodMk_nhds hrat)
        rw [Real.rpow_one] at hcomp
        exact hcomp
      refine le_of_tendsto_of_tendsto h1_sh h2_pow ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hth0 : 0 < t + h := by linarith
      have hc_le : contractionCoeff (prop.φ 0 (t + h) ω) ≤
          contractionCoeff (prop.φ 0 t (env.θ h ω)) := by
        have hcomp : prop.φ 0 (t + h) ω =
            (prop.φ 0 t (env.θ h ω)).comp (prop.φ 0 h ω) := by
          rw [← hcov h ht0.le, zero_add]; exact (hcoc hh.le (by linarith)).symm
        rw [hcomp]
        exact (contractionCoeff_comp_le_of_both (hcone_sh ht0.le) (hcone hh.le)).trans
          (mul_le_of_le_one_right (contractionCoeff_nonneg _) (contractionCoeff_le_one _))
      calc (contractionCoeff (prop.φ 0 (t + h) ω)) ^ ((t + h)⁻¹)
          ≤ (contractionCoeff (prop.φ 0 t (env.θ h ω))) ^ ((t + h)⁻¹) :=
            Real.rpow_le_rpow (contractionCoeff_nonneg _) hc_le (inv_nonneg.mpr hth0.le)
        _ = ((contractionCoeff (prop.φ 0 t (env.θ h ω))) ^ t⁻¹) ^ (t / (t + h)) := by
            rw [← Real.rpow_mul (contractionCoeff_nonneg _)]
            congr 1; field_simp [ht0.ne', hth0.ne']
    have hint_κ : Integrable prop.contractionRate env.ℙ := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        prop.measurable_contractionRate.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (prop.contractionRate_nonneg ω)]
      exact prop.contractionRate_le_one ω
    have hint_sh : Integrable (fun ω ↦ prop.contractionRate (env.θ h ω)) env.ℙ :=
      (env.measurePreserving h).integrable_comp_of_integrable hint_κ
    have heq_int : ∫ ω, prop.contractionRate (env.θ h ω) ∂env.ℙ =
        ∫ ω, prop.contractionRate ω ∂env.ℙ :=
      (env.measurePreserving_shiftEquiv h).integral_comp (env.shiftEquiv h).measurableEmbedding
        prop.contractionRate
    have hint_diff : ∫ ω, (prop.contractionRate (env.θ h ω) - prop.contractionRate ω) ∂env.ℙ = 0 :=
      by rw [integral_sub hint_sh hint_κ, heq_int, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun _ hle ↦ sub_nonneg.mpr hle)
      (hint_sh.sub hint_κ)).mp hint_diff).mono fun _ hω ↦ sub_eq_zero.mp hω
  intro h
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · filter_upwards [(env.measurePreserving h).quasiMeasurePreserving.ae
      (hpos_case (neg_pos.mpr hneg))] with ω hω
    simpa only [← env.θ_add, neg_add_cancel, env.θ_zero] using hω.symm
  · exact Eventually.of_forall fun ω ↦ by simp [env.θ_zero]
  · exact hpos_case hpos

/-- On an ergodic stationary environment satisfying `SatisfiesAssumption1` and
`SatisfiesAssumption2`, $\kappa$ equals a deterministic constant $\kappa_0 \in [0, 1)$ almost
surely. -/
theorem DynamicalPropagator.exists_const_contractionRate_of_isErgodic
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) (herg : env.IsErgodic) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ κ₀ < 1 ∧ prop.contractionRate =ᵐ[env.ℙ] Function.const Ω κ₀ := by
  obtain ⟨κ₀, hκ₀⟩ := env.exists_const_ae_eq_of_isErgodic herg prop.measurable_contractionRate
    (prop.isEssentiallyInvariantFun_contractionRate h1)
  obtain ⟨ω₀, rfl, hlt⟩ := (hκ₀.and (prop.contractionRate_lt_one_ae h1 h2)).exists
  exact ⟨prop.contractionRate ω₀, prop.contractionRate_nonneg ω₀, hlt, hκ₀⟩


end ContractionRate

end Papers.arxiv_2509_08924
