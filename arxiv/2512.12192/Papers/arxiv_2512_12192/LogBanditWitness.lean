module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12192.LocalAsymptoticNormality

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Logarithmic Mixed-Rate Bandit Witness and Display Disproof

Constructs a concrete deterministic logarithmic exploration policy `logBanditPolicy` and a
$2$-armed linear-Gaussian location-shift bandit experiment `mixedRateBanditModel` on
$\Theta = \mathbb{R}^2$ with unit variance, arm feature vectors $\alpha_0 = (1, 0)$ and
$\alpha_1 = (1, 1)$, and reference parameter $\theta_0 = (1, -1)$ (so arm $k^* = 0$ is uniquely
optimal with $\mu_0(\theta_0) = 1 > 0 = \mu_1(\theta_0)$, while $\boldsymbol{J}_{\theta_0, 0}[1, 1]
= 0$), establishing:

1. **Deterministic logarithmic exploration (`logArmSchedule`, `logBanditPolicy`)**:
   Under `logBanditPolicy c` ($c > 0$), almost surely $A_t = \mathrm{logArmSchedule}\,c\,t$ for all
   $t \ge 0$, and $D_{1, T} / \log T \to c$ (`isValidSamplingScheme_logBanditPolicy`).
2. **Joint non-vacuity witness for the mixed-rate `.logarithmic` regime**:
   `mixedRateBanditModel` together with `logBanditPolicy 2` satisfies Assumptions 1(a)–(c) and
   Assumption 2(b) simultaneously with $\boldsymbol{J}_{\theta_0, 0} = \mathrm{diag}(1, 0)$,
   $\boldsymbol{J}_{\theta_0, 1} = \mathbf{1}\mathbf{1}^\top$, and
   $\boldsymbol{\mathcal{J}} = \mathrm{diag}(1, 2)$, instantiating both the LAN expansion
   (`tendsto_measureReal_log_rnDeriv_sub_quad`) and the marginal central sequence CLT
   (`tendstoInDistribution_totalCentralSeq`) in `lan_mixedRateBanditModel`.
3. **Formal disproof of the printed $\boldsymbol{\mathcal{J}}$ display
   (`banditlimit_LAN.tex:575`)**:
   Using the printed formula `paperDisplay5Matrix`, every entry of the resulting matrix on
   `mixedRateBanditModel` equals $1$, failing to match $\boldsymbol{\mathcal{J}} =
   \mathrm{diag}(1, 2)$ in both entry $(1, 1)$ (missing weight $C_1 = 2$) and off-diagonal entry
   $(0, 1)$ (single indicator vs. product of diagonal indicators), and refuting the LAN quadratic
   approximation along $h = (0, 1)$ (`not_lan_expansion_paperDisplay5Matrix`).

## Main declarations

* `Papers.«arxiv-2512.12192».logArmSchedule`, `Papers.«arxiv-2512.12192».detBanditPolicy`,
  `Papers.«arxiv-2512.12192».logBanditPolicy`
* `Papers.«arxiv-2512.12192».ae_arm_eq_detBanditPolicy`,
  `Papers.«arxiv-2512.12192».isValidSamplingScheme_logBanditPolicy`
* `Papers.«arxiv-2512.12192».mixedRateFeature`, `Papers.«arxiv-2512.12192».mixedRateBanditModel`,
  `Papers.«arxiv-2512.12192».mixedRateTheta0`
* `Papers.«arxiv-2512.12192».lan_mixedRateBanditModel`
* `Papers.«arxiv-2512.12192».paperDisplay5Matrix`,
  `Papers.«arxiv-2512.12192».paperDisplay5Matrix_ne_limitFisherInfoMatrix`,
  `Papers.«arxiv-2512.12192».not_lan_expansion_paperDisplay5Matrix`
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Deterministic Logarithmic Bandit Policy -/

section DeterministicLogPolicy

/-- Deterministic logarithmic arm schedule: selects suboptimal arm $1$ at round $t \ge 1$
whenever $\lfloor c \log(t + 1) \rfloor > \lfloor c \log t \rfloor$, and optimal arm $0$
otherwise. -/
@[expose] noncomputable def logArmSchedule (c : ℝ) (t : ℕ) : Fin 2 :=
  if 0 < t ∧ Nat.floor (c * Real.log (t : ℝ)) < Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ)) then
    1
  else 0

/-- Deterministic $2$-armed bandit policy selecting arm `sched n` with probability $1$ at every
round $n \ge 0$. -/
@[expose] noncomputable def detBanditPolicy (sched : ℕ → Fin 2) : BanditPolicy 2 where
  initDist := Measure.dirac (sched 0)
  isProbabilityMeasure_initDist := inferInstance
  stepKernel n := Kernel.const _ (Measure.dirac (sched (n + 1)))
  isMarkovKernel_stepKernel _ := inferInstance

/-- Deterministic logarithmic exploration policy pulling suboptimal arm $1$ at rate
$c \log T$. -/
@[expose] noncomputable def logBanditPolicy (c : ℝ) : BanditPolicy 2 :=
  detBanditPolicy (logArmSchedule c)

/-- Under `detBanditPolicy sched`, the realized arm sequence equals `sched` almost surely at all
rounds simultaneously. -/
theorem ae_arm_eq_detBanditPolicy {p : ℕ} (M : ArmParamModel 2 p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (sched : ℕ → Fin 2) :
    ∀ᵐ ω ∂banditInfiniteMeasure M (detBanditPolicy sched) hθ, ∀ n : ℕ, (ω n).1 = sched n := by
  let P := banditInfiniteMeasure M (detBanditPolicy sched) hθ
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_banditInfiniteMeasure M (detBanditPolicy sched) hθ
  have : ∀ n, IsMarkovKernel (banditStepKernel M (detBanditPolicy sched) θ n) :=
    fun n ↦ isMarkovKernel_banditStepKernel M (detBanditPolicy sched) hθ n
  have : IsProbabilityMeasure (banditInitMeasure M (detBanditPolicy sched) θ) :=
    isProbabilityMeasure_banditInitMeasure M (detBanditPolicy sched) hθ
  have harm_mk : IsMarkovKernel (armStepKernel M θ) := isMarkovKernel_armStepKernel M θ hθ
  have hinit_eq : banditInitMeasure M (detBanditPolicy sched) θ =
      armStepKernel M θ (sched 0) := by
    rw [banditInitMeasure_def]
    dsimp [detBanditPolicy]
    exact Measure.dirac_bind (armStepKernel M θ).measurable (sched 0)
  have hκ_eq (n : ℕ) : banditStepKernel M (detBanditPolicy sched) θ n =
      Kernel.const _ (armStepKernel M θ (sched (n + 1))) := by
    ext x s hs
    simp [banditStepKernel_def, detBanditPolicy,
      Measure.dirac_bind (armStepKernel M θ).measurable (sched (n + 1))]
  have hlaw_coord (n : ℕ) : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ ω n) =
      armStepKernel M θ (sched n) := by
    induction n with
    | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin 2 × ℝ)
      have h0 : (fun ω : ℕ → Fin 2 × ℝ ↦ ω 0) = e ∘ frestrictLe 0 := funext fun _ ↦ rfl
      rw [h0, ← Measure.map_map e.measurable (measurable_frestrictLe 0)]
      dsimp only [P]
      rw [banditInfiniteMeasure_def]
      dsimp only [Kernel.trajMeasure]
      rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply e.measurable hs,
        Measure.bind_apply (e.measurable hs) Kernel.id.aemeasurable]
      simp only [Kernel.id_apply, Measure.dirac_apply' _ (e.measurable hs)]
      rw [lintegral_indicator_one (e.measurable hs),
        Measure.map_apply (MeasurableEquiv.measurable _) (e.measurable hs), hinit_eq]
      have hpre : (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin 2 × ℝ).symm ⁻¹'
          (e ⁻¹' s) = s := by ext x; simp [e]
      rw [hpre]
    | succ m _ =>
      have : IsProbabilityMeasure (armStepKernel M θ (sched (m + 1))) :=
        harm_mk.isProbabilityMeasure (sched (m + 1))
      have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ ↦ Fin 2 × ℝ)
        (μ₀ := banditInitMeasure M (detBanditPolicy sched) θ)
        (κ := banditStepKernel M (detBanditPolicy sched) θ)
        (a := m)
      have h_pair : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (frestrictLe m ω, ω (m + 1))) =
          (P.map (frestrictLe m)).prod (armStepKernel M θ (sched (m + 1))) := by
        dsimp only [P]
        rw [banditInfiniteMeasure_def]
        simpa [hκ_eq m, Measure.compProd_const] using hcomp.symm
      calc P.map (fun ω : ℕ → Fin 2 × ℝ ↦ ω (m + 1))
          = (P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (frestrictLe m ω, ω (m + 1)))).map Prod.snd :=
            (Measure.map_map measurable_snd ((measurable_frestrictLe m).prodMk
              (measurable_pi_apply (m + 1)))).symm
        _ = ((P.map (frestrictLe m)).prod (armStepKernel M θ (sched (m + 1)))).map Prod.snd := by
            rw [h_pair]
        _ = armStepKernel M θ (sched (m + 1)) := Measure.snd_prod
  rw [ae_all_iff]
  intro n
  have hfst : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) = Measure.dirac (sched n) := by
    have hcomp : (fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) =
        Prod.fst ∘ (fun ω : ℕ → Fin 2 × ℝ ↦ ω n) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply n), hlaw_coord n,
      armStepKernel_def, Measure.map_map measurable_fst measurable_prodMk_left]
    have : IsProbabilityMeasure (armMeasure M (sched n) θ) :=
      isProbabilityMeasure_armMeasure M (sched n) hθ
    simp [Function.comp_def]
  change ∀ᵐ ω ∂P, (ω n).1 = sched n
  rw [ae_iff]
  calc P {ω : ℕ → Fin 2 × ℝ | ¬(ω n).1 = sched n}
      = P ((fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1) ⁻¹' ({sched n}ᶜ)) := rfl
    _ = (P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (ω n).1)) ({sched n}ᶜ) :=
        (Measure.map_apply (measurable_fst.comp (measurable_pi_apply n))
          (MeasurableSet.singleton (sched n)).compl).symm
    _ = (Measure.dirac (sched n)) ({sched n}ᶜ) := by rw [hfst]
    _ = 0 := by simp [Measure.dirac_apply' _ (MeasurableSet.singleton (sched n)).compl]

private lemma logArmSchedule_step_eq_sub {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : Nat.ceil c + 2 ≤ t) :
    (if logArmSchedule c t = 1 then (1 : ℕ) else 0) =
      Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ)) - Nat.floor (c * Real.log (t : ℝ)) := by
  have ht_pos : 0 < t := by omega
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hc_lt_t : c < (t : ℝ) := by
    have hceil : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have hnat : (Nat.ceil c : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ha_mono : Nat.floor (c * Real.log (t : ℝ)) ≤
      Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ)) := by
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Real.log_le_log ht_real (by exact_mod_cast Nat.le_succ t)
  have ha_step : Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ)) ≤
      Nat.floor (c * Real.log (t : ℝ)) + 1 := by
    have hlog_diff : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) ≤ 1 / (t : ℝ) := by
      rw [← Real.log_div (by positivity) ht_real.ne']
      have hdiv : ((t + 1 : ℕ) : ℝ) / (t : ℝ) = 1 + 1 / (t : ℝ) := by
        push_cast; field_simp [ht_real.ne']
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (t : ℝ))]
    have hmul_diff : c * Real.log ((t + 1 : ℕ) : ℝ) - c * Real.log (t : ℝ) < 1 := by
      calc c * Real.log ((t + 1 : ℕ) : ℝ) - c * Real.log (t : ℝ)
          = c * (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) := by ring
        _ ≤ c * (1 / (t : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff hc.le
        _ = c / (t : ℝ) := by ring
        _ < 1 := (div_lt_one ht_real).mpr hc_lt_t
    have hy_nonneg : 0 ≤ c * Real.log ((t + 1 : ℕ) : ℝ) :=
      mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t + 1)))
    have hlt_succ : Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ)) <
        Nat.floor (c * Real.log (t : ℝ)) + 2 := by
      rw [Nat.floor_lt hy_nonneg]
      have hfl := Nat.lt_floor_add_one (c * Real.log (t : ℝ))
      have hcast : ((Nat.floor (c * Real.log (t : ℝ)) + 2 : ℕ) : ℝ) =
          (Nat.floor (c * Real.log (t : ℝ)) : ℝ) + 2 := by push_cast; ring
      linarith
    omega
  by_cases hlt :
      Nat.floor (c * Real.log (t : ℝ)) < Nat.floor (c * Real.log ((t + 1 : ℕ) : ℝ))
  · simp only [logArmSchedule, ht_pos, hlt, and_self, ↓reduceIte]
    omega
  · simp only [logArmSchedule, ht_pos, hlt, and_false, ↓reduceIte, zero_ne_one]
    omega

private lemma sum_Ico_logArmSchedule {c : ℝ} (hc : 0 < c) {N₀ T : ℕ}
    (hN₀ : Nat.ceil c + 2 ≤ N₀) (hT : N₀ ≤ T) :
    ∑ t ∈ Finset.Ico N₀ T, (if logArmSchedule c t = 1 then (1 : ℕ) else 0) =
      Nat.floor (c * Real.log (T : ℝ)) - Nat.floor (c * Real.log (N₀ : ℝ)) := by
  have ha_mono {m n : ℕ} (hmn : m ≤ n) :
      Nat.floor (c * Real.log (m : ℝ)) ≤ Nat.floor (c * Real.log (n : ℝ)) := by
    by_cases hm : m = 0
    · subst hm; simp
    · apply Nat.floor_mono
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (by exact_mod_cast hmn)
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih, logArmSchedule_step_eq_sub hc (hN₀.trans hm)]
    have h1 := ha_mono hm
    have h2 := ha_mono (Nat.le_succ m)
    simp only [Nat.succ_eq_add_one] at h2 ⊢
    omega

/-- `logBanditPolicy c` ($c > 0$) satisfies Assumption 2(b) (`.logarithmic`) with optimal arm $0$
and rate constants $C_0 = 1$, $C_1 = c$. -/
theorem isValidSamplingScheme_logBanditPolicy {p : ℕ} (M : ArmParamModel 2 p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) {c : ℝ} (hc : 0 < c) :
    IsValidSamplingScheme M (logBanditPolicy c) hθ 0 .logarithmic
      (fun k ↦ if k = 0 then 1 else c) := by
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k
  · exact absurd rfl hk
  refine ⟨hc, ?_⟩
  filter_upwards [ae_arm_eq_detBanditPolicy M hθ (logArmSchedule c)] with ω hω
  let N₀ : ℕ := Nat.ceil c + 2
  let C₀ : ℕ := ∑ t ∈ Finset.range N₀, (if logArmSchedule c t = 1 then 1 else 0)
  let a₀ : ℕ := Nat.floor (c * Real.log (N₀ : ℝ))
  have hcount (T : ℕ) (hT : N₀ ≤ T) :
      (infPullCount 1 T ω : ℝ) = (C₀ : ℝ) + (Nat.floor (c * Real.log (T : ℝ)) : ℝ) - (a₀ : ℝ) := by
    have hnat : infPullCount 1 T ω = C₀ + (Nat.floor (c * Real.log (T : ℝ)) - a₀) := by
      rw [infPullCount_def, Finset.card_filter]
      have hcongr : ∑ s ∈ Finset.range T, (if (ω s).1 = 1 then 1 else 0) =
          ∑ s ∈ Finset.range T, (if logArmSchedule c s = 1 then 1 else 0) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hω s]
      rw [hcongr, ← Finset.sum_range_add_sum_Ico _ hT, sum_Ico_logArmSchedule hc le_rfl hT]
    have ha_le : a₀ ≤ Nat.floor (c * Real.log (T : ℝ)) := by
      apply Nat.floor_mono
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact Real.log_le_log (by positivity) (by exact_mod_cast hT)
    rw [hnat, Nat.cast_add, Nat.cast_sub ha_le]
    ring
  have hlog_tendsto : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun T : ℕ ↦ ((C₀ : ℝ) - (a₀ : ℝ) - 1) / Real.log (T : ℝ) + c)
      atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_tendsto).add_const c
  have hhigh : Tendsto (fun T : ℕ ↦ ((C₀ : ℝ) - (a₀ : ℝ)) / Real.log (T : ℝ) + c)
      atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_tendsto).add_const c
  have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  simp only [hk1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with T hT
    have hlog_pos : 0 < Real.log (T : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [hcount T hT]
    have hfl : c * Real.log (T : ℝ) - 1 < (Nat.floor (c * Real.log (T : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * Real.log (T : ℝ))]
    have hnum : ((C₀ : ℝ) - (a₀ : ℝ) - 1) + c * Real.log (T : ℝ) ≤
        (C₀ : ℝ) + (Nat.floor (c * Real.log (T : ℝ)) : ℝ) - (a₀ : ℝ) := by linarith
    calc ((C₀ : ℝ) - (a₀ : ℝ) - 1) / Real.log (T : ℝ) + c
        = (((C₀ : ℝ) - (a₀ : ℝ) - 1) + c * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
          field_simp [hlog_pos.ne']
      _ ≤ ((C₀ : ℝ) + (Nat.floor (c * Real.log (T : ℝ)) : ℝ) - (a₀ : ℝ)) / Real.log (T : ℝ) :=
          div_le_div_of_nonneg_right hnum hlog_pos.le
  · filter_upwards [eventually_ge_atTop N₀] with T hT
    have hlog_pos : 0 < Real.log (T : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [hcount T hT]
    have hfl : (Nat.floor (c * Real.log (T : ℝ)) : ℝ) ≤ c * Real.log (T : ℝ) :=
      Nat.floor_le (mul_nonneg hc.le hlog_pos.le)
    have hnum : (C₀ : ℝ) + (Nat.floor (c * Real.log (T : ℝ)) : ℝ) - (a₀ : ℝ) ≤
        ((C₀ : ℝ) - (a₀ : ℝ)) + c * Real.log (T : ℝ) := by linarith
    calc ((C₀ : ℝ) + (Nat.floor (c * Real.log (T : ℝ)) : ℝ) - (a₀ : ℝ)) / Real.log (T : ℝ)
        ≤ (((C₀ : ℝ) - (a₀ : ℝ)) + c * Real.log (T : ℝ)) / Real.log (T : ℝ) :=
          div_le_div_of_nonneg_right hnum hlog_pos.le
      _ = ((C₀ : ℝ) - (a₀ : ℝ)) / Real.log (T : ℝ) + c := by
          field_simp [hlog_pos.ne']

end DeterministicLogPolicy

/-! ### 2. Concrete Mixed-Rate 2-Armed Gaussian Model -/

section MixedRateWitness

/-- Feature vector $\alpha_k \in \mathbb{R}^2$ for the mixed-rate $2$-armed linear-Gaussian
model: $\alpha_0 = (1, 0)$ (zero second coordinate on optimal arm $0$) and $\alpha_1 = (1, 1)$. -/
@[expose] noncomputable def mixedRateFeature (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, 1]

/-- Two-armed linear-Gaussian location-shift parametric arm model on $\Theta = \mathbb{R}^2$
with $f_k(z \mid \vartheta) = \varphi(z - \langle \alpha_k, \vartheta \rangle)$. -/
@[expose] noncomputable def mixedRateBanditModel : ArmParamModel 2 2 where
  Θ := Set.univ
  isOpen_Θ := isOpen_univ
  ν := volume
  sigmaFinite_ν := inferInstance
  f k ϑ z := gaussianPDFReal ⟪mixedRateFeature k, ϑ⟫ 1 z
  measurable_f k ϑ _ := measurable_gaussianPDFReal ⟪mixedRateFeature k, ϑ⟫ 1
  pos_f k ϑ _ z := gaussianPDFReal_pos ⟪mixedRateFeature k, ϑ⟫ 1 z one_ne_zero
  integrable_f k ϑ _ := integrable_gaussianPDFReal ⟪mixedRateFeature k, ϑ⟫ 1
  integral_f_eq_one k ϑ _ :=
    integral_gaussianPDFReal_eq_one ⟪mixedRateFeature k, ϑ⟫ one_ne_zero

/-- Reference parameter $\theta_0 = (1, -1) \in \mathbb{R}^2$, giving
$\mu_0(\theta_0) = 1 > 0 = \mu_1(\theta_0)$. -/
@[expose] noncomputable def mixedRateTheta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

theorem mixedRateTheta0_mem : mixedRateTheta0 ∈ mixedRateBanditModel.Θ :=
  Set.mem_univ _

/-- Decidability of membership in `mixedRateBanditModel.Θ = Set.univ`. -/
scoped instance instDecidablePredMemMixedRateTheta :
    DecidablePred (· ∈ mixedRateBanditModel.Θ) :=
  fun _ ↦ isTrue (Set.mem_univ _)

/-- Score function $\dot{\ell}_{\theta_0, k}(z) = (z - \langle \alpha_k, \theta_0 \rangle)
\alpha_k$ for `mixedRateBanditModel`. -/
@[expose] noncomputable def mixedRateScore (k : Fin 2) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (z - ⟪mixedRateFeature k, mixedRateTheta0⟫) • mixedRateFeature k

/-- Quadratic-mean remainder $r_k(\omega, z)$ for `mixedRateBanditModel`. -/
@[expose] noncomputable def mixedRateRem (k : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  2 * (Real.exp ((z - ⟪mixedRateFeature k, mixedRateTheta0⟫) *
      ⟪mixedRateFeature k, ω⟫ / 2 - ⟪mixedRateFeature k, ω⟫ ^ 2 / 4) - 1 -
    (z - ⟪mixedRateFeature k, mixedRateTheta0⟫) *
      ⟪mixedRateFeature k, ω⟫ / 2)

private lemma armMeasure_mixedRateBanditModel (k : Fin 2)
    (ϑ : EuclideanSpace ℝ (Fin 2)) :
    armMeasure mixedRateBanditModel k ϑ = gaussianReal ⟪mixedRateFeature k, ϑ⟫ 1 := by
  rw [armMeasure_def, gaussianReal_of_var_ne_zero ⟪mixedRateFeature k, ϑ⟫ one_ne_zero]
  rfl

private lemma inner_mixedRateFeature_theta0 (k : Fin 2) :
    ⟪mixedRateFeature k, mixedRateTheta0⟫ = if k = 0 then 1 else 0 := by
  fin_cases k <;>
    simp [mixedRateFeature, mixedRateTheta0, PiLp.inner_apply, Fin.sum_univ_two]

private lemma norm_sq_mixedRateFeature_le_two (k : Fin 2) :
    ‖mixedRateFeature k‖ ^ 2 ≤ 2 := by
  fin_cases k <;>
    simp [mixedRateFeature, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- **Assumption 1(c)** for `mixedRateBanditModel`: arm $0$ has mean $1 > 0 = \mu_1(\theta_0)$. -/
theorem hasUniqueOptimalArm_mixedRateBanditModel :
    HasUniqueOptimalArm mixedRateBanditModel mixedRateTheta0 0 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [armMeasure_mixedRateBanditModel]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  · fin_cases k
    · exact absurd rfl hk
    · simp [armMeasure_mixedRateBanditModel, integral_id_gaussianReal,
        inner_mixedRateFeature_theta0]

private lemma gaussianPDFReal_unit_mul_exp (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) = gaussianPDFReal t 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integral_exp_shift_gaussianReal (a b : ℝ) :
    ∫ x, Real.exp (a * x - b) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2 - b) := by
  have hfac : (fun x ↦ Real.exp (a * x - b)) =
      fun x ↦ Real.exp (a ^ 2 / 2 - b) * Real.exp (a * x - a ^ 2 / 2) := by
    ext x; rw [← Real.exp_add]; ring_nf
  rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (a * x - a ^ 2 / 2)) =
      gaussianPDFReal a 1 := by
    ext x; simp only [smul_eq_mul]; exact gaussianPDFReal_unit_mul_exp a x
  rw [heq, integral_gaussianPDFReal_eq_one a one_ne_zero, mul_one]

private lemma integral_mul_exp_shift_gaussianReal (t : ℝ) :
    ∫ x, x * Real.exp (t * x - t ^ 2) ∂gaussianReal 0 1 = t * Real.exp (-t ^ 2 / 2) := by
  have hfac : (fun x ↦ x * Real.exp (t * x - t ^ 2)) =
      fun x ↦ Real.exp (-t ^ 2 / 2) * (x * Real.exp (t * x - t ^ 2 / 2)) := by
    ext x; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x ↦ gaussianPDFReal 0 1 x • (x * Real.exp (t * x - t ^ 2 / 2))) =
      fun x ↦ gaussianPDFReal t 1 x • x := by
    ext x; simp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm _ x, mul_assoc, gaussianPDFReal_unit_mul_exp t x, mul_comm]
  rw [heq, ← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_id_gaussianReal]
  ring

private lemma integral_mixedRateRem_sq_eq (μ δ : ℝ) :
    ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 =
      4 * (2 + (δ / 2) ^ 2 - 2 * (1 + (δ / 2) ^ 2) * Real.exp (-((δ / 2) ^ 2) / 2)) := by
  have hmap : (gaussianReal μ 1).map (fun z : ℝ ↦ z - μ) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_sub_const, sub_self]
  let t : ℝ := δ / 2
  have hsub : ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 =
      4 * ∫ x, (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1; ext z
    have harg : (z - μ) * δ / 2 - δ ^ 2 / 4 = t * (z - μ) - t ^ 2 := by dsimp only [t]; ring
    rw [harg]; ring
  rw [hsub]
  congr 1
  have h_e2 : Integrable (fun x ↦ Real.exp (2 * t * x - 2 * t ^ 2)) (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)).const_mul
      (Real.exp (-2 * t ^ 2))).congr
      (.of_forall fun x ↦ by dsimp only; rw [← Real.exp_add]; ring_nf)
  have h_e1 : Integrable (fun x ↦ Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).const_mul
      (Real.exp (-t ^ 2))).congr (.of_forall fun x ↦ by dsimp only; rw [← Real.exp_add]; ring_nf)
  have h_x : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_x2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp (memLp_id_gaussianReal 2)
  have h_xe1 : Integrable (fun x ↦ x * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) := by
    have h_lp1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h_lp2 : MemLp (fun x ↦ Real.exp (t * x - t ^ 2)) 2 (gaussianReal 0 1) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact h_e2.congr (.of_forall fun x ↦ by dsimp only; rw [← Real.exp_nat_mul]; ring_nf)
    exact h_lp1.integrable_mul h_lp2
  have hexp_sq (x : ℝ) : (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 =
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x + t ^ 2 * x ^ 2 := by
    have hsq : (Real.exp (t * x - t ^ 2)) ^ 2 = Real.exp (2 * t * x - 2 * t ^ 2) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linear_combination hsq
  simp_rw [hexp_sq]
  have hi1 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) :=
    h_e2.sub (h_e1.const_mul 2)
  have hi2 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2))) (gaussianReal 0 1) :=
    hi1.sub (h_xe1.const_mul (2 * t))
  have hi3 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1) (gaussianReal 0 1) :=
    hi2.add (integrable_const (1 : ℝ))
  have hi4 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x) (gaussianReal 0 1) :=
    hi3.add (h_x.const_mul (2 * t))
  have hi_x2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv; simpa using hv
  rw [integral_add hi4 (h_x2.const_mul (t ^ 2)), integral_add hi3 (h_x.const_mul (2 * t)),
    integral_add hi2 (integrable_const (1 : ℝ)), integral_sub hi1 (h_xe1.const_mul (2 * t)),
    integral_sub h_e2 (h_e1.const_mul 2), integral_const_mul, integral_const_mul, integral_const,
    integral_const_mul, integral_const_mul, integral_exp_shift_gaussianReal,
    integral_exp_shift_gaussianReal, integral_mul_exp_shift_gaussianReal,
    integral_id_gaussianReal, hi_x2]
  simp only [probReal_univ, one_smul]
  dsimp only [t]
  ring_nf
  norm_num
  ring

/-- **Assumption 1(a)** (`IsDifferentiableInQuadraticMean`) for `mixedRateBanditModel`. -/
theorem isDifferentiableInQuadraticMean_mixedRateBanditModel :
    IsDifferentiableInQuadraticMean mixedRateBanditModel mixedRateTheta0
      mixedRateScore mixedRateRem := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurable_id.sub measurable_const).smul_const (mixedRateFeature k)
  · intro ω; unfold mixedRateRem; fun_prop
  · rw [armMeasure_mixedRateBanditModel]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (mixedRateFeature k)).comp_memLp'
      ((memLp_id_gaussianReal 2).sub (memLp_const _))
  · rw [armMeasure_mixedRateBanditModel]
    have hnorm_eq (z : ℝ) : ‖mixedRateScore k z‖ ^ 2 =
        (z - ⟪mixedRateFeature k, mixedRateTheta0⟫) ^ 2 * ‖mixedRateFeature k‖ ^ 2 := by
      rw [mixedRateScore, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hnorm_eq, integral_mul_const]
    have hv := variance_fun_id_gaussianReal (μ := ⟪mixedRateFeature k, mixedRateTheta0⟫) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simp only [NNReal.coe_one] at hv
    rw [hv, one_mul]
    fin_cases k <;>
      simp [mixedRateFeature, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · intro ω _ z
    dsimp only [mixedRateBanditModel, mixedRateScore, mixedRateRem, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, inner_add_right, inner_smul_left, conj_trivial]
    have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
    rw [Real.sqrt_mul h_pos_c.le, Real.sqrt_mul h_pos_c.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr h_pos_c).ne',
      ← Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_sub, Real.sqrt_eq_rpow,
      ← Real.exp_mul]
    have hring :
        1 + (1 / 2 : ℝ) *
          ((z - ⟪mixedRateFeature k, mixedRateTheta0⟫) * ⟪mixedRateFeature k, ω⟫ +
            2 * (Real.exp ((z - ⟪mixedRateFeature k, mixedRateTheta0⟫) *
                ⟪mixedRateFeature k, ω⟫ / 2 - ⟪mixedRateFeature k, ω⟫ ^ 2 / 4) - 1 -
              (z - ⟪mixedRateFeature k, mixedRateTheta0⟫) * ⟪mixedRateFeature k, ω⟫ / 2)) =
        Real.exp ((z - ⟪mixedRateFeature k, mixedRateTheta0⟫) * ⟪mixedRateFeature k, ω⟫ / 2 -
          ⟪mixedRateFeature k, ω⟫ ^ 2 / 4) := by ring
    rw [hring]
    congr 1
    ring
  · rw [armMeasure_mixedRateBanditModel]
    have hbnd (ω : EuclideanSpace ℝ (Fin 2)) (hω : ω ≠ 0) :
        (∫ z, (mixedRateRem k ω z) ^ 2
            ∂gaussianReal ⟪mixedRateFeature k, mixedRateTheta0⟫ 1) / ‖ω‖ ^ 2 ≤
          ‖ω‖ ^ 2 := by
      dsimp only [mixedRateRem]
      rw [integral_mixedRateRem_sq_eq]
      let δ : ℝ := ⟪mixedRateFeature k, ω⟫
      let t : ℝ := δ / 2
      have hexp_ge : 1 - t ^ 2 / 2 ≤ Real.exp (-t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-t ^ 2 / 2)]
      have hnum_le : 4 * (2 + t ^ 2 - 2 * (1 + t ^ 2) * Real.exp (-t ^ 2 / 2)) ≤ 4 * t ^ 4 := by
        nlinarith [sq_nonneg t]
      have hcs : δ ^ 2 ≤ 2 * ‖ω‖ ^ 2 := by
        have h1 : |δ| ≤ ‖mixedRateFeature k‖ * ‖ω‖ := abs_real_inner_le_norm _ _
        have h2 : δ ^ 2 ≤ (‖mixedRateFeature k‖ * ‖ω‖) ^ 2 := by
          rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc δ ^ 2 ≤ ‖mixedRateFeature k‖ ^ 2 * ‖ω‖ ^ 2 := by simpa [mul_pow] using h2
          _ ≤ 2 * ‖ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (norm_sq_mixedRateFeature_le_two k) (sq_nonneg _)
      have ht4_le : 4 * t ^ 4 ≤ ‖ω‖ ^ 4 := by
        have h4 : δ ^ 4 ≤ 4 * ‖ω‖ ^ 4 := by nlinarith [sq_nonneg (δ ^ 2), sq_nonneg (‖ω‖ ^ 2)]
        dsimp only [t]; linarith
      rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hω))]
      have hcomb : 4 * (2 + t ^ 2 - 2 * (1 + t ^ 2) * Real.exp (-t ^ 2 / 2)) ≤ ‖ω‖ ^ 4 :=
        hnum_le.trans ht4_le
      dsimp only [t, δ] at hcomb
      linarith
    refine squeeze_zero_norm' (a := fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖ ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
      exact hbnd ω hω
    · have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖ ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Explicit Fisher information matrices
$\boldsymbol{J}_{\theta_0, k} = \alpha_k \alpha_k^\top$ for `mixedRateBanditModel`:
$\boldsymbol{J}_{\theta_0, 0} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and
$\boldsymbol{J}_{\theta_0, 1} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem fisherInfoMatrix_mixedRateBanditModel (k l m : Fin 2) :
    fisherInfoMatrix mixedRateBanditModel mixedRateTheta0 mixedRateScore k l m =
      mixedRateFeature k l * mixedRateFeature k m := by
  rw [fisherInfoMatrix_apply, armMeasure_mixedRateBanditModel]
  have hintegrand (z : ℝ) :
      mixedRateScore k z l * mixedRateScore k z m =
        (mixedRateFeature k l * mixedRateFeature k m) *
          (z - ⟪mixedRateFeature k, mixedRateTheta0⟫) ^ 2 := by
    dsimp only [mixedRateScore]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [hintegrand, integral_const_mul]
  have hv := variance_fun_id_gaussianReal (μ := ⟪mixedRateFeature k, mixedRateTheta0⟫) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [NNReal.coe_one] at hv
  rw [hv, mul_one]

/-- **Assumption 1(b)** (`HasZeroScoreInvariance`) for `mixedRateBanditModel`. -/
theorem hasZeroScoreInvariance_mixedRateBanditModel :
    HasZeroScoreInvariance mixedRateBanditModel mixedRateTheta0 mixedRateScore := by
  intro k
  refine ⟨1, zero_lt_one, fun ϑ₁ _ ϑ₂ _ _ _ hagree ↦ ?_⟩
  have hk_not_zero (j : Fin 2) (hj : mixedRateFeature k j ≠ 0) :
      ¬ ∀ᵐ z ∂armMeasure mixedRateBanditModel k mixedRateTheta0,
        mixedRateScore k z j = 0 := by
    intro hae
    have hJ0 : fisherInfoMatrix mixedRateBanditModel mixedRateTheta0
        mixedRateScore k j j = 0 := by
      rw [fisherInfoMatrix_apply]
      exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    rw [fisherInfoMatrix_mixedRateBanditModel] at hJ0
    exact mul_self_ne_zero.mpr hj hJ0
  have hinner : ⟪mixedRateFeature k, ϑ₁⟫ = ⟪mixedRateFeature k, ϑ₂⟫ := by
    fin_cases k
    · have h0 : ϑ₁ 0 = ϑ₂ 0 :=
        (hagree 0).resolve_left (hk_not_zero 0 (by simp [mixedRateFeature]))
      simp [mixedRateFeature, PiLp.inner_apply, Fin.sum_univ_two, h0]
    · have h0 : ϑ₁ 0 = ϑ₂ 0 :=
        (hagree 0).resolve_left (hk_not_zero 0 (by simp [mixedRateFeature]))
      have h1 : ϑ₁ 1 = ϑ₂ 1 :=
        (hagree 1).resolve_left (hk_not_zero 1 (by simp [mixedRateFeature]))
      simp [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  ext z
  dsimp [mixedRateBanditModel]
  rw [hinner]

/-- **Assumption 2(b)** (`IsValidSamplingScheme`) for `mixedRateBanditModel` under
`logBanditPolicy 2`, with $C_0 = 1$ and $C_1 = 2$. -/
theorem isValidSamplingScheme_mixedRateBanditModel :
    IsValidSamplingScheme mixedRateBanditModel (logBanditPolicy 2)
      mixedRateTheta0_mem 0 .logarithmic (fun k ↦ if k = 0 then 1 else 2) :=
  isValidSamplingScheme_logBanditPolicy mixedRateBanditModel mixedRateTheta0_mem (by norm_num)

/-- Limiting Fisher information matrix $\boldsymbol{\mathcal{J}} = \mathrm{diag}(1, 2)$ for
`mixedRateBanditModel` under `logBanditPolicy 2`. -/
theorem limitFisherInfoMatrix_mixedRateBanditModel :
    limitFisherInfoMatrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 .logarithmic
      (fun k ↦ if k = 0 then 1 else 2) = Matrix.diagonal ![1, 2] := by
  ext l m
  simp only [limitFisherInfoMatrix_def, Matrix.of_apply, fisherInfoMatrix_mixedRateBanditModel,
    mixedRateFeature, Matrix.diagonal_apply]
  fin_cases l <;> fin_cases m <;> norm_num

/-- **Joint non-vacuity witness for the mixed-rate `.logarithmic` regime**:
`mixedRateBanditModel` under `logBanditPolicy 2` satisfies both the LAN quadratic expansion
(`tendsto_measureReal_log_rnDeriv_sub_quad`) and the marginal central sequence CLT
(`tendstoInDistribution_totalCentralSeq`) with $\boldsymbol{\mathcal{J}} = \mathrm{diag}(1, 2)$. -/
theorem lan_mixedRateBanditModel :
    (∀ (h : EuclideanSpace ℝ (Fin 2)) {η : ℝ}, 0 < η →
      Tendsto (fun T : ℕ ↦ (banditPathMeasure mixedRateBanditModel (logBanditPolicy 2)
        mixedRateTheta0_mem T).real {ω | η ≤
          |(if hϑ : mixedRateTheta0 + invRateVec mixedRateBanditModel mixedRateTheta0
              mixedRateScore 0 .logarithmic T h ∈ mixedRateBanditModel.Θ then
              Real.log (((banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) hϑ T).rnDeriv
                (banditPathMeasure mixedRateBanditModel (logBanditPolicy 2)
                  mixedRateTheta0_mem T) ω).toReal)
            else 0) -
            (⟪h, totalCentralSeq mixedRateBanditModel mixedRateTheta0
              mixedRateScore 0 .logarithmic T ω⟫ -
              (1 / 2 : ℝ) * ⟪h, (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).toEuclideanLin h⟫)|})
        atTop (𝓝 0)) ∧
    TendstoInDistribution
      (totalCentralSeq mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 .logarithmic)
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun T ↦ banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) mixedRateTheta0_mem T)
      (multivariateGaussian 0 (Matrix.diagonal ![1, 2])) := by
  refine ⟨fun h {η} hη ↦ ?_, ?_⟩
  · have hlan := tendsto_measureReal_log_rnDeriv_sub_quad mixedRateBanditModel (logBanditPolicy 2)
      mixedRateTheta0_mem isDifferentiableInQuadraticMean_mixedRateBanditModel
      hasZeroScoreInvariance_mixedRateBanditModel 0 isValidSamplingScheme_mixedRateBanditModel
      h hη
    refine hlan.congr fun T ↦ congrArg (banditPathMeasure _ _ _ T).real ?_
    ext ω
    simp only [Set.mem_ofPred_eq, limitFisherInfoMatrix_mixedRateBanditModel]
  · have hclt := tendstoInDistribution_totalCentralSeq mixedRateBanditModel (logBanditPolicy 2)
      mixedRateTheta0_mem isDifferentiableInQuadraticMean_mixedRateBanditModel 0
      isValidSamplingScheme_mixedRateBanditModel
    rwa [limitFisherInfoMatrix_mixedRateBanditModel] at hclt

end MixedRateWitness

/-! ### 3. Formal Disproof of Printed Limit Fisher Display (`banditlimit_LAN.tex:575`) -/

section LimitFisherDisplayDisproof

/-- Matrix formula printed in the unnumbered $\boldsymbol{\mathcal{J}}$ display at
`banditlimit_LAN.tex:575`:
$$\boldsymbol{\mathcal{J}}_{\mathrm{printed}}[\ell, m] :=
\boldsymbol{J}_{\theta, k^*}[\ell, m] +
\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[\ell, m] = 0\}}
\sum_{k \neq k^*} \boldsymbol{J}_{\theta, k}[\ell, m],$$
which omits the exploration rate weights $C_k(\theta)$ and tests entrywise vanishing
$\boldsymbol{J}_{\theta, k^*}[\ell, m] = 0$ instead of the product of diagonal indicators. -/
@[expose] noncomputable def paperDisplay5Matrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun l m : Fin p ↦
    fisherInfoMatrix M θ score kStar l m +
      (if fisherInfoMatrix M θ score kStar l m = 0 then (1 : ℝ) else 0) *
        ∑ k ∈ Finset.univ.erase kStar, fisherInfoMatrix M θ score k l m

/-- Entrywise evaluation of `paperDisplay5Matrix`. -/
@[simp, grind =]
theorem paperDisplay5Matrix_apply {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (l m : Fin p) :
    paperDisplay5Matrix M θ score kStar l m =
      fisherInfoMatrix M θ score kStar l m +
        (if fisherInfoMatrix M θ score kStar l m = 0 then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.univ.erase kStar, fisherInfoMatrix M θ score k l m := rfl

/-- On `mixedRateBanditModel`, `paperDisplay5Matrix` evaluates to the all-ones matrix. -/
theorem paperDisplay5Matrix_mixedRateBanditModel :
    paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 =
      Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
  ext l m
  simp only [paperDisplay5Matrix_apply, Matrix.of_apply, fisherInfoMatrix_mixedRateBanditModel,
    mixedRateFeature]
  fin_cases l <;> fin_cases m <;> norm_num

/-- Entry $(1, 1)$ of `paperDisplay5Matrix` equals $1$ whereas $\boldsymbol{\mathcal{J}}[1, 1] = 2$
(missing the asymptotic exploration weight $C_1(\theta_0) = 2$). -/
theorem paperDisplay5Matrix_entry_one_one_ne :
    paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 1 1 ≠
      limitFisherInfoMatrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 .logarithmic
        (fun k ↦ if k = 0 then 1 else 2) 1 1 := by
  rw [paperDisplay5Matrix_mixedRateBanditModel, limitFisherInfoMatrix_mixedRateBanditModel]
  norm_num

/-- Off-diagonal entry $(0, 1)$ of `paperDisplay5Matrix` equals $1$ whereas
$\boldsymbol{\mathcal{J}}[0, 1] = 0$ (erroneously activated by
$\boldsymbol{J}_{\theta_0, 0}[0, 1] = 0$ even though
$\boldsymbol{J}_{\theta_0, 0}[0, 0] = 1 \neq 0$). -/
theorem paperDisplay5Matrix_entry_zero_one_ne :
    paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 0 1 ≠
      limitFisherInfoMatrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 .logarithmic
        (fun k ↦ if k = 0 then 1 else 2) 0 1 := by
  rw [paperDisplay5Matrix_mixedRateBanditModel, limitFisherInfoMatrix_mixedRateBanditModel]
  norm_num

/-- `paperDisplay5Matrix` differs from the true limiting Fisher information matrix
`limitFisherInfoMatrix` on `mixedRateBanditModel`. -/
theorem paperDisplay5Matrix_ne_limitFisherInfoMatrix :
    paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 ≠
      limitFisherInfoMatrix mixedRateBanditModel mixedRateTheta0 mixedRateScore 0
        .logarithmic (fun k ↦ if k = 0 then 1 else 2) := by
  intro heq
  exact paperDisplay5Matrix_entry_one_one_ne (congrFun (congrFun heq 1) 1)

/-- **Disproof of printed $\boldsymbol{\mathcal{J}}$ display (`banditlimit_LAN.tex:575`)**:
replacing `limitFisherInfoMatrix` by `paperDisplay5Matrix` violates the LAN expansion
(`\label{eqn:LAN}`, Equation (6)) on `mixedRateBanditModel` under `logBanditPolicy 2` in direction
$h = (0, 1)$. -/
theorem not_lan_expansion_paperDisplay5Matrix :
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ¬ ∀ η > 0, Tendsto (fun T : ℕ ↦
      (banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) mixedRateTheta0_mem T).real
        {ω | η ≤ |(if hϑ : mixedRateTheta0 + invRateVec mixedRateBanditModel mixedRateTheta0
            mixedRateScore 0 .logarithmic T h ∈ mixedRateBanditModel.Θ then
              Real.log (((banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) hϑ T).rnDeriv
                (banditPathMeasure mixedRateBanditModel (logBanditPolicy 2)
                  mixedRateTheta0_mem T) ω).toReal)
            else 0) -
          (⟪h, totalCentralSeq mixedRateBanditModel mixedRateTheta0
            mixedRateScore 0 .logarithmic T ω⟫ -
            (1 / 2 : ℝ) * ⟪h, (paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0
              mixedRateScore 0).toEuclideanLin h⟫)|}) atTop (𝓝 0) := by
  intro h hfalse
  let P (T : ℕ) :=
    banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) mixedRateTheta0_mem T
  let L (T : ℕ) (ω : Fin T → Fin 2 × ℝ) : ℝ :=
    if hϑ : mixedRateTheta0 + invRateVec mixedRateBanditModel mixedRateTheta0
        mixedRateScore 0 .logarithmic T h ∈ mixedRateBanditModel.Θ then
      Real.log (((banditPathMeasure mixedRateBanditModel (logBanditPolicy 2) hϑ T).rnDeriv
        (P T) ω).toReal)
    else 0
  let D (T : ℕ) (ω : Fin T → Fin 2 × ℝ) : ℝ :=
    ⟪h, totalCentralSeq mixedRateBanditModel mixedRateTheta0 mixedRateScore 0 .logarithmic T ω⟫
  let A (T : ℕ) : Set (Fin T → Fin 2 × ℝ) :=
    {ω | (1 / 4 : ℝ) ≤ |L T ω - (D T ω - (1 / 2 : ℝ) *
      ⟪h, (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).toEuclideanLin h⟫)|}
  let B (T : ℕ) : Set (Fin T → Fin 2 × ℝ) :=
    {ω | (1 / 4 : ℝ) ≤ |L T ω - (D T ω - (1 / 2 : ℝ) *
      ⟪h, (paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0
        mixedRateScore 0).toEuclideanLin h⟫)|}
  have htrue : Tendsto (fun T : ℕ ↦ (P T).real (A T)) atTop (𝓝 0) :=
    lan_mixedRateBanditModel.1 h (by norm_num : (0 : ℝ) < 1 / 4)
  have hbad : Tendsto (fun T : ℕ ↦ (P T).real (B T)) atTop (𝓝 0) :=
    hfalse (1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
  have hquad_true : (1 / 2 : ℝ) *
      ⟪h, (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).toEuclideanLin h⟫ = 1 := by
    simp only [h, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two]
    norm_num
  have hquad_paper : (1 / 2 : ℝ) *
      ⟪h, (paperDisplay5Matrix mixedRateBanditModel mixedRateTheta0
        mixedRateScore 0).toEuclideanLin h⟫ = 1 / 2 := by
    rw [paperDisplay5Matrix_mixedRateBanditModel]
    simp only [h, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hsum_zero : Tendsto (fun T : ℕ ↦ (P T).real (A T) + (P T).real (B T)) atTop (𝓝 0) := by
    simpa only [add_zero] using htrue.add hbad
  have hge_one : ∀ T : ℕ, (1 : ℝ) ≤ (P T).real (A T) + (P T).real (B T) := by
    intro T
    have : IsProbabilityMeasure (P T) :=
      isProbabilityMeasure_banditPathMeasure mixedRateBanditModel (logBanditPolicy 2)
        mixedRateTheta0_mem T
    have huniv : (P T).real Set.univ = 1 := by simp [Measure.real]
    calc (1 : ℝ) = (P T).real Set.univ := huniv.symm
      _ ≤ (P T).real (A T) + (P T).real (B T) := by
        refine (measureReal_mono (fun ω _ ↦ ?_) (measure_ne_top _ _)).trans
          (measureReal_union_le _ _)
        simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, hquad_true, hquad_paper]
        by_contra hnot
        push Not at hnot
        have htri := abs_sub (L T ω - (D T ω - 1)) (L T ω - (D T ω - 1 / 2))
        have hdiff : |(L T ω - (D T ω - 1)) - (L T ω - (D T ω - 1 / 2))| = 1 / 2 := by
          have : (L T ω - (D T ω - 1)) - (L T ω - (D T ω - 1 / 2)) = 1 / 2 := by ring
          rw [this, abs_of_pos (by norm_num)]
        linarith [hnot.1, hnot.2]
  have hlim_ge : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum_zero
    (.of_forall hge_one)
  norm_num at hlim_ge

end LimitFisherDisplayDisproof

end Papers.arxiv_2512_12192
