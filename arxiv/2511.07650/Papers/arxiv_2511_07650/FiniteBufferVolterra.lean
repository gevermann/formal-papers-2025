module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferQueue
public import Papers.arxiv_2511_07650.FiniteBufferVolterraDet
public import Papers.arxiv_2511_07650.Volterra
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.FiniteBufferAdaptedness
import Papers.arxiv_2511_07650.FiniteBufferArrivalMartingale
import Papers.arxiv_2511_07650.FiniteBufferMeasurability
import Papers.arxiv_2511_07650.FiniteBufferModel
import Papers.arxiv_2511_07650.FiniteBufferPrefix
import Papers.arxiv_2511_07650.PointProcessQueue
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Finite-Buffer Loss Queue Volterra Existence and Full-Sequence Fluid Limits

Formalizes Section 4.4–4.5 and Section 5.2.2 of `arXiv:2511.07650v2` (`queue_loss_v2.tex`) for
the finite-buffer $M_t/G/c_n/(c_n + b_n)$ queue:

- Constructive existence for the coupled discontinuous Volterra system
  (`finiteBuffer_volterra_exists_of_cap`, `finiteBuffer_volterra_exists`, `\label{thm:solVoln}`).
- Full-sequence almost-sure uniform convergence of `(S̄^n, Q̄^n, D̄^n)` and weak `L^1[0, T]`
  convergence of `1_{Q̄_{t-}^n < b_n / n} * λ` (`finiteBuffer_fluidLimit_of_cap`,
  `finiteBuffer_fluidLimit`, `\label{thm:fluidlimitbuf}`, plus empty-start Section 5.2.2
  `finiteBuffer_fluidLimit_of_cap_empty`).
- Weak `L^1[0, T]` and locally uniform acceptance probability convergence
  (`finiteBuffer_tendsto_acceptProb_weak`, `finiteBuffer_tendsto_acceptProb_locallyUniform`,
  `\label{cor:acceptprobn}`) and almost-sure uniform convergence of scaled blocked arrivals
  (`finiteBuffer_tendsto_blocked_ae`, `\label{cor:accum-block-n}`).

-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section Helpers

private lemma strictMono_extraction {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k, p (m k) := by
  choose f hf using frequently_atTop.mp hp
  refine ⟨Nat.rec (f 0) (fun _ prev ↦ f (prev + 1)),
    strictMono_nat_of_lt_succ fun k ↦ (hf _).1, fun k ↦ by cases k <;> exact (hf _).2⟩

private lemma div_self_tendsto_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
    (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm⟩)

private lemma ae_01_of_env₃ {T c β : ℝ} {ρ η w₁ w₂ w₃ : ℝ → ℝ}
    (hw : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      ((if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
        ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
        ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) :
    (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w₁ u ∧ w₁ u ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w₂ u ∧ w₂ u ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w₃ u ∧ w₃ u ≤ 1) :=
  ⟨hw.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.1.1, h.1.2⟩,
   hw.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.2.1.1, h.2.1.2⟩,
   hw.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.2.2.1, h.2.2.2⟩⟩

private lemma measurable_clamp_ae_eq {μ : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f μ) (hbd : ∀ᵐ u ∂μ, a ≤ f u ∧ f u ≤ b) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ u, a ≤ g u ∧ g u ≤ b) ∧ f =ᵐ[μ] g := by
  refine ⟨fun u ↦ max a (min b (hf.mk f u)), measurable_const.max (measurable_const.min
    hf.stronglyMeasurable_mk.measurable), fun u ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    ?_⟩
  filter_upwards [hf.ae_eq_mk, hbd] with u hu h; rw [← hu, min_eq_right h.2, max_eq_right h.1]

private lemma setIntegral_Ioc_sub {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ u in Ioc 0 b, f u) - ∫ u in Ioc 0 a, f u = ∫ u in Ioc a b, f u := by
  have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
    (hf.mono_set ((Ioc_subset_Ioc_left ha).trans (Ioc_subset_Ioc_right hb)))
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at hun; linarith

private lemma integrableOn_mul_lam {T : ℝ} {lam z : ℝ → ℝ} (hm : Measurable lam)
    (hnn : ∀ u, 0 ≤ lam u) (hint : IntegrableOn lam (Ioc 0 T) volume)
    (hzm : AEStronglyMeasurable z (volume.restrict (Icc 0 T)))
    (hzb : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1) :
    IntegrableOn (fun u ↦ z u * lam u) (Ioc 0 T) volume := by
  rw [IntegrableOn, restrict_Ioc_eq_restrict_Icc] at hint ⊢
  refine hint.mono' (hzm.mul hm.aestronglyMeasurable) (hzb.mono fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (hnn u)]
  exact mul_le_of_le_one_left (hnn u) hu.2

private lemma isOrderly_of_prm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ → ℝ}
    (hnn : ∀ u, 0 ≤ lam u) (hint : ∀ S ≥ 0, IntegrableOn lam (Ioc 0 S) volume)
    {A : ℕ → Ω → Measure ℝ} (hA : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)))) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
  ae_all_iff.mpr fun n ↦ @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n)
    (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))) (hA n) ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
    fun S hS ↦ by
      rw [withDensity_apply _ measurableSet_Ioc, show (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) =
        fun u ↦ ‖(n : ℝ) * lam u‖ₑ by ext u; rw [← ofReal_norm, Real.norm_of_nonneg
          (mul_nonneg (Nat.cast_nonneg n) (hnn u))]]
      exact ((hint S hS).const_mul (n : ℝ)).2

private lemma floor_mul_div_tendsto (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * r⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := r)).sub tendsto_one_div_atTop_nhds_zero_nat)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith [Nat.lt_floor_add_one ((n : ℝ) * r)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
      (by rw [mul_comm]; exact Nat.floor_le (by positivity))

private lemma indepFun_comp_of_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {π : Ω → Ω'} (hπ : Measurable π)
    (hmap : P.map π = Q) {f : Ω' → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g)
    (hInd : IndepFun f g Q) : IndepFun (f ∘ π) (g ∘ π) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hπ).aemeasurable (hg.comp hπ).aemeasurable]
  change P.map ((fun x ↦ (f x, g x)) ∘ π) = (P.map (f ∘ π)).prod (P.map (g ∘ π))
  rw [← Measure.map_map (hf.prodMk hg) hπ, ← Measure.map_map hf hπ, ← Measure.map_map hg hπ, hmap]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hInd

private lemma infinitePi_coord_indep_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_m : ∀ i, Measurable (X i)) (hX_map : P.map (fun ω i ↦ X i ω) = Measure.infinitePi
      fun _ : ℕ ↦ μ) : iIndepFun X P ∧ ∀ i, HasLaw (X i) μ P := by
  have hlaw (i : ℕ) : HasLaw (X i) μ P := ⟨(hX_m i).aemeasurable, by
    rw [show X i = Function.eval i ∘ fun ω j ↦ X j ω from rfl, ← Measure.map_map
      (measurable_pi_apply i) (measurable_pi_iff.mpr hX_m), hX_map, Measure.infinitePi_map_eval]⟩
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hX_m).mpr
    ((funext fun i ↦ (hlaw i).map_eq.symm) ▸ hX_map), hlaw⟩

private lemma ae_pos_of_measure_Iic_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF0 : F (Iic 0) = 0) {X : Ω → ℝ} (hX_m : Measurable X)
    (hX : HasLaw X F P) : ∀ᵐ ω ∂P, 0 < X ω := by
  have h0 : P {ω | X ω ≤ 0} = 0 := by
    change P (X ⁻¹' Iic 0) = 0
    rw [← Measure.map_apply hX_m measurableSet_Iic, hX.map_eq]; exact hF0
  rw [ae_iff]; simpa [not_lt] using h0

private lemma countP_range_cast_eq_sum (N : ℕ) (p : ℕ → Bool) :
    (((List.range N).countP p : ℕ) : ℝ) = ∑ r ∈ Finset.range N, if p r then (1 : ℝ) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Finset.sum_range_succ, Nat.cast_add, ih]
    cases p N <;> simp

private lemma countP_compl_add (N : ℕ) (p q : ℕ → Bool) (h : ∀ r, p r = !q r) :
    (List.range N).countP p + (List.range N).countP q = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    have hN := h N; cases hqN : q N <;> simp [hN, hqN] <;> omega

private lemma fbBufLeftCount_zero_eq_sub {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    (hV0srv_pos : ∀ r < min N0 cap, 0 < V0srv r) {μ : Measure ℝ}
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) :
    fbBufLeftCount cap buf N0 V0srv V0buf μ V 0 = N0 - cap := by
  have hdone : fbStepIsDone μ true 0 (fbInitState cap N0 V0srv) = true := by
    rw [fbStepIsDone_iff]
    refine ⟨fun p hp ↦ ?_, fun hfin0 ↦ ?_⟩
    · rw [fbInitState_def, List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩
      rw [List.mem_range] at hr
      simpa [fbCmp_true, decide_eq_false_iff_not] using (hV0srv_pos r hr).le
    · have hpos := ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' hfin0
      rw [fbInitState_def, fbCmp_true, decide_eq_false_iff_not]
      simp [hpos.le]
  have hstep : fbStepUntil cap buf V0buf μ V true 0 (fbInitState cap N0 V0srv) =
      fbInitState cap N0 V0srv := by
    rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
      (strict := true) (bound := 0) (st := fbInitState cap N0 V0srv) with
      ⟨_, heq⟩ | ⟨m, rest, hmin, hc, _, _⟩ | ⟨ta, hfi, hta, hc, _, _⟩
    · exact heq
    · have hm : m ∈ (fbInitState cap N0 V0srv).active :=
        (extractMinEntry_perm hmin).symm.subset (by simp)
      exact False.elim (Bool.false_ne_true (((fbStepIsDone_iff.mp hdone).1 m hm).symm.trans hc))
    · exact False.elim
        (Bool.false_ne_true ((hta ▸ (fbStepIsDone_iff.mp hdone).2 hfi).symm.trans hc))
  have hrun (k : ℕ) : fbRunSteps cap buf N0 V0srv V0buf μ V true 0 k =
      fbInitState cap N0 V0srv := by
    induction k with
    | zero => exact fbRunSteps_zero cap buf N0 V0srv V0buf μ V true 0
    | succ k ih => rw [fbRunSteps_succ, ih, hstep]
  rw [fbBufLeftCount_def, fbStateLt_def, hrun, fbInitState_def, List.length_map, List.length_range]

private lemma asm43_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c r₀ : ℝ} (hc : 0 < c) {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    {N0 : ℕ → Ω → ℕ} (hN0_m : ∀ n, Measurable (N0 n))
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀))
    {V0srv : ℕ → ℕ → Ω → ℝ} (hV0srv_m : ∀ n r, Measurable (V0srv n r))
    (hV0srv_ind : ∀ n, iIndepFun (V0srv n) P)
    (hNV0 : ∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P)
    {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
    (hF_pos : ∀ n, F_meas n (Iic 0) = 0) (hV0srv_law : ∀ n r, HasLaw (V0srv n r) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim]
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    (hr₀ : 0 ≤ r₀) (T : ℝ) :
    (∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
          (fun r ↦ decide (t < V0srv n r ω)) : ℝ) / n)
        (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ))) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
          (fun r ↦ decide (V0srv n r ω ≤ t)) : ℝ) / n)
        (fun t ↦ min r₀ c * (cdf F_lim t : ℝ)) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ ((N0 n ω - cap n : ℕ) : ℝ) / n) atTop (𝓝 (max (r₀ - c) 0))) := by
  have hV0srv_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω :=
    (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦
      ae_pos_of_measure_Iic_zero (hF_pos n) (hV0srv_m n r) (hV0srv_law n r)).mono
      fun _ h n r _ ↦ h n r
  let K (n : ℕ) (ω : Ω) : ℕ := min (N0 n ω) (cap n)
  have hK_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (K n ω : ℝ) / n) atTop (𝓝 (min r₀ c)) :=
    hN0_lim.mono fun ω hω ↦ (hω.min hcap_lim).congr fun n ↦ by
      dsimp only [K]; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hsurv := tendsto_sup_empiricalSurvival_ae (fun n ↦ (hN0_m n).min measurable_const)
    hV0srv_m hV0srv_ind (fun n ↦ (hNV0 n).comp
      (Measurable.of_discrete : Measurable fun k : ℕ ↦ min k (cap n)) measurable_id)
    hV0srv_law hF_unif (le_min hr₀ hc.le) hK_lim
  have hinitSrv_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (t < V0srv n r ω)) : ℝ) / n)
      (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ))) atTop (Icc 0 T) := by
    filter_upwards [hsurv] with ω hω
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hω (ε / 2) (half_pos hε)] with n hn t _
    have hn_t := hn t
    rw [Real.dist_eq, abs_sub_comm, countP_range_cast_eq_sum]
    have hsum : (∑ r ∈ Finset.range (min (N0 n ω) (cap n)),
        if decide (t < V0srv n r ω) then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (min (N0 n ω) (cap n)), if t < V0srv n r ω then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp_all
    rw [hsum, div_eq_mul_inv, mul_comm _ ((n : ℝ)⁻¹), ← one_div]
    exact hn_t.trans_lt (half_lt_self hε)
  have hinitDep_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (V0srv n r ω ≤ t)) : ℝ) / n)
      (fun t ↦ min r₀ c * (cdf F_lim t : ℝ)) atTop (Icc 0 T) := by
    have hK_unif : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n (_ : ℝ) ↦ (K n ω : ℝ) / n)
        (fun _ ↦ min r₀ c) atTop (Icc 0 T) := hK_lim.mono fun ω hω ↦ by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hω) ε hε)] with n hn _ _
      rw [dist_comm]; exact hn
    filter_upwards [hK_unif, hinitSrv_conv] with ω hK_u hS_u
    refine ((hK_u.sub hS_u).congr_right fun t _ ↦ by
      dsimp only [Pi.sub_apply]; ring).congr (Eventually.of_forall fun n t _ ↦ ?_)
    dsimp only [Pi.sub_apply, K]
    have htot := congrArg (Nat.cast : ℕ → ℝ) (countP_compl_add (min (N0 n ω) (cap n))
      (fun r ↦ decide (V0srv n r ω ≤ t)) (fun r ↦ decide (t < V0srv n r ω)) fun r ↦ by
        by_cases h : V0srv n r ω ≤ t
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h])
    rw [Nat.cast_add] at htot
    rw [← sub_div]; congr 1; linarith
  have hinitBuf_conv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((N0 n ω - cap n : ℕ) : ℝ) / n) atTop (𝓝 (max (r₀ - c) 0)) :=
    hN0_lim.mono fun ω hω ↦ ((hω.sub hcap_lim).max tendsto_const_nhds).congr'
      (eventually_atTop.mpr ⟨1, fun n _ ↦ by
        dsimp only
        by_cases hle : cap n ≤ N0 n ω
        · rw [Nat.cast_sub hle, sub_div, max_eq_left (sub_nonneg.mpr
            (div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)))]
        · have hlt := Nat.lt_of_not_ge hle; rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero,
            zero_div, max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right
              (by exact_mod_cast hlt.le) (Nat.cast_nonneg n)))]⟩)
  exact ⟨hV0srv_pos, hinitSrv_conv, hinitDep_conv, hinitBuf_conv⟩

end Helpers

section Existence

variable {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
  (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
  {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
include hT hlam_meas hlam_nn hlam_int hG

/-- Constructive existence of a solution `(ρ, η, D, d, z₁, z₂, z₃)` to the `(c, β)`-scaled
finite-buffer Volterra system. -/
theorem finiteBuffer_volterra_exists_of_cap {c β r₀ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hr₀ : r₀ ∈ Icc 0 (c + β)) {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ}
    (hF_lim : HasDensityOnPos F_lim f) :
    ∃ ρ η D d z₁ z₂ z₃ : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧ Measurable z₁ ∧
      Measurable z₂ ∧ Measurable z₃ ∧ (∀ t, z₁ t ∈ Icc 0 1) ∧ (∀ t, z₂ t ∈ Icc 0 1) ∧
      (∀ t, z₃ t ∈ Icc 0 1) ∧ IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃ := by
  let lam_cut := (Ioc 0 T).indicator lam
  have hcut_nn (u : ℝ) : 0 ≤ lam_cut u := indicator_nonneg (fun _ _ ↦ hlam_nn u) _
  have hcut_int : Integrable lam_cut volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hlam_int
  let Λ (n : ℕ) := volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam_cut u))
  have hΛ_fin (n : ℕ) : IsFiniteMeasure (Λ n) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam_cut u)) = fun u ↦ ‖(n : ℝ) * lam_cut u‖ₑ by
        ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hcut_nn u))]]
    exact (hcut_int.const_mul (n : ℝ)).2⟩
  let P_init : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Measure.infinitePi fun _ : ℕ ↦ F_lim).prod (Measure.infinitePi fun _ : ℕ ↦ G)
  let P_row (n : ℕ) : Measure ((((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ)) :=
    (P_init.prod (Λ n).poissonLaw).prod (Measure.infinitePi fun _ : ℕ ↦ G)
  let Ω := ℕ → ((((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ))
  let P : Measure Ω := Measure.infinitePi P_row
  let cap (n : ℕ) : ℕ := max 1 ⌊(n : ℝ) * c⌋₊
  let buf (n : ℕ) : ℕ := max 1 ⌊(n : ℝ) * β⌋₊
  let N0 (n : ℕ) (_ : Ω) : ℕ := min ⌊(n : ℝ) * r₀⌋₊ (cap n + buf n)
  let V0srv n r (ω : Ω) := (ω n).1.1.1 r; let V0buf n r (ω : Ω) := (ω n).1.1.2 r
  let A n (ω : Ω) := (ω n).1.2; let V n i (ω : Ω) := (ω n).2 i
  have hlim_max {a : ℝ} (ha : 0 < a) :
      Tendsto (fun n : ℕ ↦ ((max (1 : ℕ) ⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
    refine (floor_mul_div_tendsto a ha.le).congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
    have hle : (1 : ℕ) ≤ ⌊(n : ℝ) * a⌋₊ := Nat.le_floor (by
      rw [Nat.cast_one]
      exact ((div_lt_iff₀ ha).mp (hN.trans (by exact_mod_cast (by omega : N < n)))).le)
    dsimp only; rw [max_eq_right hle]
  have hcap_lim := hlim_max hc; have hbuf_lim := hlim_max hβ
  have hN0_lim : ∀ᵐ _ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n _ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀) := by
    refine ae_of_all P fun _ ↦ ?_
    have hmin := (floor_mul_div_tendsto r₀ hr₀.1).min (hcap_lim.add hbuf_lim)
    rw [min_eq_left hr₀.2] at hmin
    exact hmin.congr fun n ↦ by
      dsimp only [N0, cap, buf]
      rw [Nat.cast_min, Nat.cast_add, ← add_div, min_div_div_right (Nat.cast_nonneg n)]
  have hmap {γ : Type} [MeasurableSpace γ]
      {φ : (((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ) → γ} (hφ : Measurable φ) (n : ℕ) :
      P.map (fun ω ↦ φ (ω n)) = (P_row n).map φ := by
    rw [show (fun ω : Ω ↦ φ (ω n)) = φ ∘ fun ω ↦ ω n from rfl,
      ← Measure.map_map hφ (measurable_pi_apply n), Measure.infinitePi_map_eval]
  have hV0srv_m n r : Measurable (V0srv n r) :=
    (measurable_pi_apply r).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n))))
  have hV0buf_m n r : Measurable (V0buf n r) :=
    (measurable_pi_apply r).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n))))
  have hA_m n : Measurable (A n) :=
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n))
  have hV_m n i : Measurable (V n i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply n))
  have hA_prm (n : ℕ) : TauCeti.Probability.IsPoissonRandomMeasure P (A n) (Λ n) :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λ n)).of_identDistrib (hA_m n)
      ⟨measurable_id.aemeasurable, (hA_m n).aemeasurable, by
        rw [Measure.map_id]; symm
        have h1 : P.map (fun ω ↦ (ω n).1.2) = (P_row n).map (Prod.snd ∘ Prod.fst) :=
          hmap (φ := Prod.snd ∘ Prod.fst) (by fun_prop) n
        change P.map (fun ω ↦ (ω n).1.2) = _
        rw [h1, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hV_p (n : ℕ) := infinitePi_coord_indep_law (P := P) G (hV_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).2) = (P_row n).map Prod.snd :=
      hmap (φ := Prod.snd) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).2) = _
    rw [h1, Measure.map_snd_prod, measure_univ, one_smul])
  have hV0srv_p (n : ℕ) := infinitePi_coord_indep_law (P := P) F_lim (hV0srv_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).1.1.1) = (P_row n).map (Prod.fst ∘ Prod.fst ∘ Prod.fst) :=
      hmap (φ := Prod.fst ∘ Prod.fst ∘ Prod.fst) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).1.1.1) = _
    rw [h1, ← Measure.map_map measurable_fst (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod,
      measure_univ, one_smul])
  have hV0buf_p (n : ℕ) := infinitePi_coord_indep_law (P := P) G (hV0buf_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).1.1.2) = (P_row n).map (Prod.snd ∘ Prod.fst ∘ Prod.fst) :=
      hmap (φ := Prod.snd ∘ Prod.fst ∘ Prod.fst) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).1.1.2) = _
    rw [h1, ← Measure.map_map measurable_snd (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_snd_prod,
      measure_univ, one_smul])
  have hInit_V0buf (n : ℕ) :
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P :=
    indepFun_comp_of_map ((measurable_fst.comp measurable_fst).comp (measurable_pi_apply n))
      (by
        change P.map ((Prod.fst ∘ Prod.fst) ∘ fun ω ↦ ω n) = _
        rw [← Measure.map_map (measurable_fst.comp measurable_fst) (measurable_pi_apply n),
          Measure.infinitePi_map_eval, ← Measure.map_map measurable_fst measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ,
          one_smul])
      (measurable_const.prodMk measurable_fst) measurable_snd
      ((indepFun_prod measurable_id measurable_id).comp (measurable_const.prodMk measurable_id)
        measurable_id)
  have hInitA (n : ℕ) : IndepFun
      (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P :=
    indepFun_comp_of_map (measurable_fst.comp (measurable_pi_apply n))
      (by
        rw [← Measure.map_map measurable_fst (measurable_pi_apply n),
          Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul])
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd) |>.comp measurable_fst)
      measurable_snd ((indepFun_prod measurable_id measurable_id).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id)
  have hInitA_V (n : ℕ) : IndepFun
      (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
      (fun ω i ↦ V n i ω) P :=
    indepFun_comp_of_map (measurable_pi_apply n) (Measure.infinitePi_map_eval P_row n)
      (((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)).comp
        measurable_fst).prodMk measurable_snd |>.comp measurable_fst)
      measurable_snd (indepFun_prod
        (((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)).comp
          measurable_fst).prodMk measurable_snd) measurable_id)
  have hF0 : F_lim (Iic 0) = 0 := by
    have hr : F_lim.real (Iic 0) = 0 := by rw [hF_lim.measureReal_Iic_eq 0]; simp
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top F_lim (Iic 0)] using hr
  have hsub := finiteBuffer_subseq_fluidLimit_of_cap (hlam_meas.indicator measurableSet_Ioc)
    hcut_nn (fun _ _ ↦ hcut_int.integrableOn) hG hc
    (fun _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hcap_lim hbuf_lim hr₀
    (fun _ ↦ measurable_const) (fun _ _ ↦ min_le_right _ _) hN0_lim hV0srv_m
    (fun n ↦ (hV0srv_p n).1) (fun _ ↦ indepFun_const_left _ _) (fun _ ↦ hF0)
    (fun n r ↦ (hV0srv_p n).2 r) hF_lim
    (fun _ _ ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by rw [sub_self, abs_zero]; positivity⟩)
    hV0buf_m (fun n ↦ (hV0buf_p n).1) (fun n r ↦ (hV0buf_p n).2 r) hA_prm hV_m
    (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i) hInit_V0buf hInitA hInitA_V hT
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hsub.exists
  obtain ⟨_, ρ, η, D, d, w₁, w₂, w₃, _, hρ_c, hη_c, hD_c, hd_m, hd_nn, hd_int, hw₁_m, hw₂_m,
    hw₃_m, hw₁_mem, hw₂_mem, hw₃_mem, _, _, _, _, _, _, hD_int, _, hρ_eq, hη_eq, hD_eq, hw_env,
    hst⟩ := hω id strictMono_id
  have hcut_eq {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : ℝ → ℝ) :
      (∫ u in Ioc 0 t, ψ u * lam_cut u) = ∫ u in Ioc 0 t, ψ u * lam u :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      dsimp only [lam_cut]; rw [indicator_of_mem (Ioc_subset_Ioc_right ht.2 hu)]
  have hρ_eq' (t : ℝ) (ht : t ∈ Icc 0 T) :
      ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) +
        (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
        ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u := by
    rw [hρ_eq t ht]; congr 2; exact hcut_eq ht _
  have hη_eq' (t : ℝ) (ht : t ∈ Icc 0 T) :
      η t = max (r₀ - c) 0 + (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) -
        ∫ u in Ioc 0 t, w₂ u * d u := by
    rw [hη_eq t ht]; congr 2; exact hcut_eq ht _
  have hD_eq' (t : ℝ) (ht : t ∈ Icc 0 T) :
      D t = min r₀ c * (cdf F_lim t : ℝ) +
        (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
        ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u := by
    rw [hD_eq t ht]; congr 2; exact hcut_eq ht _
  refine ⟨ρ, η, D, d, w₁, w₂, w₃, hρ_c, hη_c, hD_c, hd_m, hd_nn, hw₁_m, hw₂_m, hw₃_m, hw₁_mem,
    hw₂_mem, hw₃_mem, (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hd_int, ae_of_all _ (fun t ↦ hd_nn t), hD_int, hw₁_m.aestronglyMeasurable,
        hw₂_m.aestronglyMeasurable, hw₃_m.aestronglyMeasurable, hw_env, hst, hρ_eq', hη_eq',
        hD_eq'⟩⟩

/-- Constructive existence for the unit-capacity (`c = 1`) finite-buffer Volterra system
(`\label{thm:solVoln}`). -/
theorem finiteBuffer_volterra_exists {β r₀ : ℝ} (hβ : 0 < β) (hr₀ : r₀ ∈ Icc 0 (1 + β))
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ}
    (hF_lim : HasDensityOnPos F_lim f) :
    ∃ ρ η D d z₁ z₂ z₃ : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧ Measurable z₁ ∧
      Measurable z₂ ∧ Measurable z₃ ∧ (∀ t, z₁ t ∈ Icc 0 1) ∧ (∀ t, z₂ t ∈ Icc 0 1) ∧
      (∀ t, z₃ t ∈ Icc 0 1) ∧ IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d z₁ z₂ z₃ :=
  finiteBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn hlam_int hG zero_lt_one hβ hr₀ hF_lim

/-- Constructive existence for empty-start (`r₀ = 0`) `(c, β)`-scaled finite-buffer Volterra
equations. -/
theorem finiteBuffer_volterra_exists_of_cap_empty {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ ρ η D d z₁ z₂ z₃ : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧ Measurable z₁ ∧
      Measurable z₂ ∧ Measurable z₃ ∧ (∀ t, z₁ t ∈ Icc 0 1) ∧ (∀ t, z₂ t ∈ Icc 0 1) ∧
      (∀ t, z₃ t ∈ Icc 0 1) ∧ IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ :=
  finiteBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn hlam_int hG hc hβ
    ⟨le_rfl, (add_pos hc hβ).le⟩ hG

end Existence

section StochasticLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
  (hlam_int : ∀ S ≥ 0, IntegrableOn lam (Ioc 0 S) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
  {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {A : ℕ → Ω → Measure ℝ}
  (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
    (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
  {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
  (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
include hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep hV_law

section GenInitLim

variable {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {cap buf : ℕ → ℕ}
  (hbuf_pos : ∀ n, 0 < buf n)
  (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
  (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
  {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
  (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
  {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
  (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
  (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
  (hV0srv_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω)
  (hInit_V0buf : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
  (hInitA : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
  (hInitA_V : ∀ n,
    IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
      (fun ω i ↦ V n i ω) P)
  {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 (c + β)) {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim]
  {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f) {T : ℝ} (hT : 0 ≤ T)
  (hinitSrv_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
    (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
      (fun r ↦ decide (t < V0srv n r ω)) : ℝ) / n)
    (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ))) atTop (Icc 0 T))
  (hinitDep_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
    (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
      (fun r ↦ decide (V0srv n r ω ≤ t)) : ℝ) / n)
    (fun t ↦ min r₀ c * (cdf F_lim t : ℝ)) atTop (Icc 0 T))
  (hinitBuf_conv : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ ((N0 n ω - cap n : ℕ) : ℝ) / n) atTop (𝓝 (max (r₀ - c) 0)))
include hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
  hV0buf_indep hV0buf_law hV0srv_pos hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT
  hinitSrv_conv hinitDep_conv hinitBuf_conv

/-- Full-sequence almost-sure uniform convergence of `(S̄^n, Q̄^n, D̄^n)` and weak `L^1[0, T]`
convergence of `1_{Q̄_{u-}^n < b_n / n} * λ` to a given finite-buffer Volterra solution
(`thm:fluidlimitbuf`). -/
theorem finiteBuffer_fluidLimit_of_cap_sol {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d w₁ w₂ w₃) :
    ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun n t ↦ (fbSrvCount (cap n) (buf n) (N0 n ω)
        (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
        ρ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbBufCount (cap n) (buf n) (N0 n ω)
        (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
        η atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbDepCount (cap n) (buf n) (N0 n ω)
        (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
        D atTop (Icc 0 T) ∧
      ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
        (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
        Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
          ((if fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n
            then (1 : ℝ) else 0) * lam u))
          atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) := by
  have hsub := finiteBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hc
    hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas hV0buf_indep hV0buf_law
    hV0srv_pos hA_prm hV_meas hV_indep hV_law hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT
    hinitSrv_conv hinitDep_conv hinitBuf_conv
  have hlam_Icc : IntegrableOn lam (Icc 0 T) volume := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hlam_int T hT
  have hunif_of_sub {F : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
      (hsubF : ∀ (m : ℕ → ℕ), StrictMono m →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyOn (fun k ↦ F (m (φ k))) L atTop (Icc 0 T)) :
      TendstoUniformlyOn F L atTop (Icc 0 T) := by
    by_contra hnot; rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot; obtain ⟨m, hm_s, hm_b⟩ := strictMono_extraction hfreq
    obtain ⟨φ, _, hb_s⟩ := hsubF m hm_s
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hb_s) ε hε)
    obtain ⟨t, ht, hd⟩ := hm_b (φ K); exact (hK K le_rfl t ht).not_ge hd
  filter_upwards [hsub] with ω hω
  have huniq (m : ℕ → ℕ) (hm : StrictMono m) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun k t ↦ (fbSrvCount (cap (m (φ k))) (buf (m (φ k)))
        (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
        (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k))) ρ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ (fbBufCount (cap (m (φ k))) (buf (m (φ k)))
        (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
        (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k))) η atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ (fbDepCount (cap (m (φ k))) (buf (m (φ k)))
        (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
        (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k))) D atTop (Icc 0 T) := by
    obtain ⟨φ, ρω, ηω, Dω, dω, w₁ω, w₂ω, w₃ω, hφ, _, _, _, _, hdω_nn, hdω_int,
      hw₁ω_m, hw₂ω_m, hw₃ω_m, _, _, _, hS, hQ, hDc, _, _, _, hD_int, _, hρ_eq, hη_eq, hD_eq,
      hw_env, hst⟩ := hω m hm
    have hsolω : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρω ηω Dω dω w₁ω w₂ω w₃ω :=
      (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hdω_int, ae_of_all _ hdω_nn, hD_int, hw₁ω_m.aestronglyMeasurable,
          hw₂ω_m.aestronglyMeasurable, hw₃ω_m.aestronglyMeasurable, hw_env, hst, hρ_eq, hη_eq,
          hD_eq⟩
    have hu := finiteBuffer_volterra_unique_of_cap hT hlam_nn (hlam_int T hT) hG hβ hsolω hsol
    exact ⟨φ, hφ, hS.congr_right fun t ht ↦ (hu.1 t ht).1,
      hQ.congr_right fun t ht ↦ (hu.1 t ht).2.1, hDc.congr_right fun t ht ↦ (hu.1 t ht).2.2⟩
  refine ⟨hunif_of_sub fun m hm ↦ ?_, hunif_of_sub fun m hm ↦ ?_, hunif_of_sub fun m hm ↦ ?_,
    fun φ_t hφ_m ⟨M, hM⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ, hS, _, _⟩ := huniq m hm; exact ⟨φ, hφ, hS⟩
  · obtain ⟨φ, hφ, _, hQ, _⟩ := huniq m hm; exact ⟨φ, hφ, hQ⟩
  · obtain ⟨φ, hφ, _, _, hDc⟩ := huniq m hm; exact ⟨φ, hφ, hDc⟩
  · by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨m, hm_s, hm_b⟩ := strictMono_extraction (frequently_atTop.mpr hfreq)
    obtain ⟨φ, ρω, ηω, Dω, dω, w₁ω, w₂ω, w₃ω, _, _, _, _, _, hdω_nn, hdω_int,
      hw₁ω_m, hw₂ω_m, hw₃ω_m, _, _, _, _, _, _, _, hw₃l, _, hD_int, _, hρ_eq, hη_eq, hD_eq,
      hw_env, hst⟩ := hω m hm_s
    have hsolω : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρω ηω Dω dω w₁ω w₂ω w₃ω :=
      (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hdω_int, ae_of_all _ hdω_nn, hD_int, hw₁ω_m.aestronglyMeasurable,
          hw₂ω_m.aestronglyMeasurable, hw₃ω_m.aestronglyMeasurable, hw_env, hst, hρ_eq, hη_eq,
          hD_eq⟩
    have hw_u := (finiteBuffer_volterra_unique_of_cap hT hlam_nn (hlam_int T hT) hG hβ
      hsolω hsol).2.2.1
    let ψ u := φ_t u * lam u
    have hlim_sub := hw₃l ψ ((hlam_Icc.const_mul (max M 0)).mono'
      (hφ_m.mul hlam_meas.aestronglyMeasurable) (hM.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam_nn u)]
        exact mul_le_mul_of_nonneg_right (hu.trans (le_max_left _ _)) (hlam_nn u)))
    have heq_l (k : ℕ) : (∫ u in Icc 0 T, ψ u *
        (if fbBufLeftCount (cap (m (φ k))) (buf (m (φ k))) (N0 (m (φ k)) ω)
            (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω) (A (m (φ k)) ω)
            (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k)) then (1 : ℝ) else 0)) =
        ∫ u in Icc 0 T, φ_t u * ((if fbBufLeftCount (cap (m (φ k))) (buf (m (φ k)))
            (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
            (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
          then (1 : ℝ) else 0) * lam u) :=
      setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [ψ]; ring
    have heq_r : (∫ u in Icc 0 T, ψ u * w₃ω u) = ∫ u in Icc 0 T, φ_t u * (w₃ u * lam u) :=
      integral_congr_ae (hw_u.mono fun u hu ↦ by
        dsimp only [ψ] at *; rw [mul_assoc, mul_comm (lam u) (w₃ω u), hu])
    simp_rw [heq_l] at hlim_sub; rw [heq_r] at hlim_sub
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_sub) ε hε
    exact LT.lt.not_ge (hK K le_rfl) (hm_b (φ K))

section WithSolGen

variable {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
  (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d w₁ w₂ w₃)
include hsol

/-- Weak `L^1[0, T]` convergence of acceptance probabilities
`P(Q̄_{t-}^n < b_n / n) * λ(t) ⇀ w^3(t) * λ(t)` (`\label{cor:acceptprobn}`). -/
theorem finiteBuffer_tendsto_acceptProb_weak_of_cap_gen :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) := by
  have hlim := finiteBuffer_fluidLimit_of_cap_sol hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
    hV0buf_indep hV0buf_law hV0srv_pos hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hinitSrv_conv
    hinitDep_conv hinitBuf_conv hsol
  have hord := isOrderly_of_prm hlam_nn hlam_int hA_prm
  intro φ hφ_m ⟨M, hM⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 T); let M' := max M 0
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  obtain ⟨φ₁, hφ₁_m, hφ₁_bd, hφ_ae⟩ := measurable_clamp_ae_eq (a := -M') (b := M')
    (by linarith [le_max_right M 0]) hφ_m
    (hM.mono fun u hu ↦ abs_le.mp (hu.trans (le_max_left _ _)))
  have hlam_Icc : Integrable lam μ := by
    dsimp only [μ]; rw [← IntegrableOn, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hlam_int T hT
  let L n u ω := fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u
  let H_tr n u ω : ℝ := if fbBufLeftCountIic (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T u < buf n then 1 else 0
  let F n u ω := φ₁ u * (H_tr n u ω * lam u)
  have hH_tr_m (n : ℕ) : Measurable fun q : ℝ × Ω ↦ H_tr n q.1 q.2 := Measurable.ite
    (measurableSet_lt (measurable_fbLeftCountIic_prod (cap n) (buf n) (hN0_meas n) (hV0srv_meas n)
      (hV0buf_meas n) (hA_prm n).measurable (hV_meas n) T).2 measurable_const)
    measurable_const measurable_const
  have hF_bd (n : ℕ) (u : ℝ) (ω : Ω) : |F n u ω| ≤ M' * lam u := by
    have h01 : 0 ≤ H_tr n u ω ∧ H_tr n u ω ≤ 1 := by dsimp only [H_tr]; split_ifs <;> norm_num
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (hlam_nn u), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) h01.2).trans (abs_le.mpr (hφ₁_bd u))) (hlam_nn u)
  have hF_int (n : ℕ) : Integrable (Function.uncurry (F n)) (μ.prod P) :=
    ((hlam_Icc.const_mul M').smul_prod (integrable_const (1 : ℝ))).mono' ((hφ₁_m.comp
      measurable_fst).mul ((hH_tr_m n).mul (hlam_meas.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs, smul_eq_mul, mul_one] using hF_bd n q.1 q.2)
  have hswap (n : ℕ) : (∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < buf n} * lam u)) =
      ∫ ω, (∫ u in Icc 0 T, F n u ω) ∂P := by
    rw [← integral_integral_swap (hF_int n)]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    have hH_ae : H_tr n u =ᵐ[P] fun ω ↦ if L n u ω < buf n then (1 : ℝ) else 0 :=
      hord.mono fun ω hω ↦ by
        dsimp only [H_tr, L]
        rw [fbBufLeftCountIic_eq (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (hω n).1 (hω n).2.2 (fun i ↦ V n i ω) hT hu.2]
    have hS_m : MeasurableSet {ω | L n u ω < buf n} :=
      measurableSet_lt ((measurable_fbLeftCount_data (cap n) (buf n) u).2.comp
        ((hN0_meas n).prodMk ((measurable_pi_iff.mpr (hV0srv_meas n)).prodMk
          ((measurable_pi_iff.mpr (hV0buf_meas n)).prodMk ((hA_prm n).measurable.prodMk
            (measurable_pi_iff.mpr (hV_meas n))))))) measurable_const
    have hprob :
        (∫ ω, (if L n u ω < buf n then (1 : ℝ) else 0) ∂P) = P.real {ω | L n u ω < buf n} := by
      rw [show (fun ω ↦ if L n u ω < buf n then (1 : ℝ) else 0) =
          {ω | L n u ω < buf n}.indicator (fun _ ↦ (1 : ℝ)) by ext; simp [Set.indicator_apply],
        integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
    have hmul : (∫ ω, F n u ω ∂P) = (φ₁ u * lam u) * ∫ ω, H_tr n u ω ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only [F]; ring)
    rw [hmul, integral_congr_ae hH_ae, hprob, hφu]; ring
  change Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < buf n} * lam u)) atTop _
  simp_rw [hswap]
  refine (tendsto_integral_of_dominated_convergence (F := fun n ω ↦ ∫ u in Icc 0 T, F n u ω)
    (f := fun _ ↦ ∫ u in Icc 0 T, φ u * (w₃ u * lam u))
    (bound := fun _ ↦ M' * ∫ u in Icc 0 T, lam u)
    (fun n ↦ (hF_int n).integral_prod_right.aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all P fun ω ↦ ?_) ?_).trans (by simp)
  · have hFu : Integrable (fun u ↦ F n u ω) μ :=
      (hlam_Icc.const_mul M').mono' ((hφ₁_m.mul (((hH_tr_m n).comp
        (measurable_id.prodMk measurable_const)).mul hlam_meas)).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ hF_bd n u ω)
    rw [Real.norm_eq_abs, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono hFu.abs (hlam_Icc.const_mul M') fun u ↦ hF_bd n u ω)
  · filter_upwards [hlim, hord] with ω hω_lim hω_ord
    refine (hω_lim.2.2.2 φ hφ_m ⟨M, hM⟩).congr fun n ↦ integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    dsimp only [F, H_tr]; simp only [← hφu, fbBufLeftCountIic_eq (cap n) (buf n) (N0 n ω)
      (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
      (fun i ↦ V n i ω) hT hu.2]

/-- Locally uniform convergence of acceptance probabilities `P(Q̄_{t-}^n < b_n / n) → 1` on
compact subsets of `{t ∈ [0, T] | η t < β}` (`\label{cor:acceptprobn}`). -/
theorem finiteBuffer_tendsto_acceptProb_locallyUniform_of_cap_gen {K : Set ℝ}
    (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | η t < β}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | fbBufLeftCount (cap n) (buf n) (N0 n ω)
      (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t < buf n})
      (fun _ ↦ 1) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne; · exact tendstoUniformlyOn_empty
  have hcont := (hsol.continuousOn hT hlam_nn (hlam_int T hT)).2.1
  obtain ⟨t₀, ht₀, ht₀_min⟩ := hK_cpct.exists_isMinOn hK_ne
    ((continuousOn_const.sub hcont).mono (fun _ h ↦ (hK_sub h).1))
  let ε_K := β - η t₀; have hε_K : 0 < ε_K := sub_pos.mpr (hK_sub ht₀).2
  have hη0 : η 0 = max (r₀ - c) 0 := by
    simpa using (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
      |>.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hT⟩
  have hlim := finiteBuffer_fluidLimit_of_cap_sol hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
    hV0buf_indep hV0buf_law hV0srv_pos hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hinitSrv_conv
    hinitDep_conv hinitBuf_conv hsol
  let L n u ω := fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u
  let G_ev (n : ℕ) : Set Ω := {ω |
      (∀ k, ((A k ω).restrict (Ioi 0)).IsIntegerValued ∧ (∀ S ≥ 0, A k ω (Ioc 0 S) < ∞)) ∧
      (∀ k, ∀ r < min (N0 k ω) (cap k), 0 < V0srv k r ω) ∧
      ∀ m ≥ n,
        (∀ s ∈ Icc 0 T, |(fbBufCount (cap m) (buf m) (N0 m ω) (fun r ↦ V0srv m r ω)
          (fun r ↦ V0buf m r ω) (A m ω) (fun i ↦ V m i ω) s : ℝ) / (m : ℝ) - η s| < ε_K / 3) ∧
        |((N0 m ω - cap m : ℕ) : ℝ) / (m : ℝ) - max (r₀ - c) 0| < ε_K / 3}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ n, G_ev n := by
    filter_upwards [isOrderly_of_prm hlam_nn hlam_int hA_prm, hV0srv_pos, hlim,
      hinitBuf_conv] with ω hord hV0pos hlim hinitB
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hlim.2.1)
      (ε_K / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hinitB) (ε_K / 3) (by positivity)
    refine mem_iUnion.mpr ⟨max N₁ N₂, fun k ↦ ⟨(hord k).1, (hord k).2.2⟩, hV0pos,
      fun m hm ↦ ⟨fun s hs ↦ ?_,
        by simpa only [Real.dist_eq] using hN₂ m ((le_max_right N₁ N₂).trans hm)⟩⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hN₁ m ((le_max_left N₁ N₂).trans hm) s hs
  have hG_tend : Tendsto (fun n ↦ P.real (G_ev n)) atTop (𝓝 1) := by
    have h1 : P (⋃ n, G_ev n) = 1 := le_antisymm prob_le_one (by
      have hu : (1 : ℝ≥0∞) ≤ P (⋃ n, G_ev n) + P (⋃ n, G_ev n)ᶜ :=
        measure_univ (μ := P) ▸ (measure_mono (fun _ _ ↦ em _)).trans (measure_union_le _ _)
      have hcompl : P (⋃ n, G_ev n)ᶜ = 0 := ae_iff.mp hG_ae
      rwa [hcompl, add_zero] at hu)
    simpa [measureReal_def, Function.comp_def] using (ENNReal.continuousAt_toReal
      ENNReal.one_ne_top).tendsto.comp (h1 ▸ tendsto_measure_iUnion_atTop fun _ b hab _ hω ↦
        ⟨hω.1, hω.2.1, fun m hm ↦ hω.2.2 m (hab.trans hm)⟩)
  have hsub_ev : ∀ᶠ n in atTop, ∀ t ∈ K, G_ev n ⊆ {ω | L n t ω < buf n} := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hbuf_lim) (ε_K / 3) (by positivity))] with
        n hn1 hn_buf t ht ω hω
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht_mem := (hK_sub ht).1
    have hbuf_gt : β - ε_K / 3 < (buf n : ℝ) / (n : ℝ) := by have := (abs_lt.mp hn_buf).1; linarith
    have hgap : ε_K ≤ β - η t := ht₀_min ht
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · have h0_eq : L n 0 ω = N0 n ω - cap n := fbBufLeftCount_zero_eq_sub (fun r ↦ V0srv n r ω)
        (fun r ↦ V0buf n r ω) (hω.2.1 n) (hω.1 n).2 (fun i ↦ V n i ω)
      have hN0_lt : (L n 0 ω : ℝ) / (n : ℝ) < (buf n : ℝ) / (n : ℝ) := by
        rw [h0_eq]; have := (abs_lt.mp (hω.2.2 n le_rfl).2).2; linarith [hη0]
      exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hN0_lt
    · have hs1 : ∀ᶠ s in 𝓝[<] t, s ∈ Icc 0 T := Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos)
        fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_mem.2⟩
      have hs2 : ∀ᶠ s in 𝓝[<] t, η s < η t + ε_K / 3 :=
        ((hcont.continuousWithinAt ht_mem).mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.mpr hs1))) (Iio_mem_nhds (by linarith))
      have hs3 : ∀ᶠ s in 𝓝[<] t, fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) s = fbStateLt (cap n) (buf n)
          (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t :=
        fbStateAt_eventuallyEq_lt (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω.1 n).1
          (hω.1 n).2 (fun i ↦ V n i ω) ht_pos
      obtain ⟨s, ⟨hs_mem, hηs⟩, hst_eq⟩ := ((hs1.and hs2).and hs3).exists
      have hbar := (abs_lt.mp ((hω.2.2 n le_rfl).1 s hs_mem)).2
      have hcnt_eq : fbBufCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) s = L n t ω := by
        dsimp only [L]; rw [fbBufCount_def, fbBufLeftCount_def, hst_eq]
      have hlt_real : (L n t ω : ℝ) / (n : ℝ) < (buf n : ℝ) / (n : ℝ) := by rw [← hcnt_eq]; linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hlt_real
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hsub_ev, eventually_atTop.mpr ((Metric.tendsto_atTop.mp hG_tend) ε hε)] with
      n hn_sub hn_prob t ht
  have hle := measureReal_mono (hn_sub t ht) (measure_ne_top P _)
  have hle1 : P.real {ω | L n t ω < buf n} ≤ 1 := measureReal_le_one; have hd := abs_lt.mp hn_prob
  change dist (1 : ℝ) (P.real {ω | L n t ω < buf n}) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith

/-- Almost-sure uniform convergence of scaled cumulative blocked arrivals `L_t^{n,b} / n` on
`[0, T]` (`\label{cor:accum-block-n}`). -/
theorem finiteBuffer_tendsto_blocked_ae_of_cap_gen :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, (1 - w₃ u) * lam u) atTop (Icc 0 T) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hmart := finiteBuffer_arrival_compensated_tendsto_zero_ae hlam_meas hlam_nn hlam_int hG
    hbuf_pos hN0_meas hN0_le hV0srv_meas hV0buf_meas hV0buf_law hA_prm hV_meas hV_indep hV_law
    hInitA hInitA_V hT
  have hlim := finiteBuffer_fluidLimit_of_cap_sol hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
    hV0buf_indep hV0buf_law hV0srv_pos hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hinitSrv_conv
    hinitDep_conv hinitBuf_conv hsol
  have hw_env := (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
    |>.2.2.2.2.2.2.1
  have hw₃_m := (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
    |>.2.2.2.2.2.1
  have hw₃_01 := (ae_01_of_env₃ hw_env).2.2
  have h1w_01 : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ 1 - w₃ u ∧ 1 - w₃ u ≤ 1 :=
    hw₃_01.mono fun _ hu ↦ ⟨by linarith, by linarith⟩
  have h1w_int : IntegrableOn (fun u ↦ (1 - w₃ u) * lam u) (Ioc 0 T) volume := integrableOn_mul_lam
    hlam_meas hlam_nn (hlam_int T hT) (aestronglyMeasurable_const.sub hw₃_m) h1w_01
  have hΛ_uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_integral_Ioc hT (hlam_int T hT))
  filter_upwards [hmart.2.2.1, hlim, isOrderly_of_prm hlam_nn hlam_int hA_prm] with
      ω hω_m hω_lim hω_ord
  let H n u : ℝ := if fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n then 1 else 0
  let F n t := ∫ u in Ioc 0 t, (1 - H n u) * lam u
  let G_lim t := ∫ u in Ioc 0 t, (1 - w₃ u) * lam u
  have hH_m (n : ℕ) : Measurable (H n) := Measurable.ite (measurableSet_lt
    (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
      (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)).2.1 measurable_const)
    measurable_const measurable_const
  have h1H_int (n : ℕ) : IntegrableOn (fun u ↦ (1 - H n u) * lam u) (Ioc 0 T) volume :=
    integrableOn_mul_lam hlam_meas hlam_nn (hlam_int T hT)
      (measurable_const.sub (hH_m n)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by dsimp only [H]; split_ifs <;> norm_num)
  have hcomp : TendstoUniformlyOn (fun n t ↦ F n t - G_lim t) (fun _ ↦ 0) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_of_monotoneOn_grid hT
      (fun n _ _ _ ht hst ↦ setIntegral_mono_set ((h1H_int n).mono_set (Ioc_subset_Ioc_right ht.2))
        (ae_of_all _ fun u ↦ mul_nonneg (by dsimp only [H]; split_ifs <;> norm_num) (hlam_nn u))
        (Ioc_subset_Ioc_right hst).eventuallySubset)
      (fun _ _ _ _ ht hst ↦ setIntegral_mono_set (h1w_int.mono_set (Ioc_subset_Ioc_right ht.2)) (by
        rw [restrict_Ioc_eq_restrict_Icc]; exact ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right ht.2) (h1w_01.mono fun u hu ↦ mul_nonneg hu.1 (hlam_nn u)))
        (Ioc_subset_Ioc_right hst).eventuallySubset) (fun _ ↦ by simp [F, G_lim]) fun ε hε ↦ ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hΛ_uc ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (T / δ)
    let m₁ := max 1 m; have hm₁_pos : (0 : ℝ) < m₁ := by positivity
    let s (j : ℕ) := (j : ℝ) * T / (m₁ : ℝ)
    have hs_mem (j : ℕ) (hj : j ≤ m₁) : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
      dsimp only [s]; rw [div_le_iff₀ hm₁_pos]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT).trans_eq (mul_comm _ _)⟩
    refine ⟨m₁, s, le_max_left 1 m, fun _ _ h ↦ by dsimp only [s]; gcongr, by simp [s],
      by dsimp only [s]; rw [mul_div_cancel_left₀ _ hm₁_pos.ne'], fun j hj _ ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hsj1 := hs_mem (j - 1) ((Nat.sub_le j 1).trans hj_mem.2); have hsj := hs_mem j hj_mem.2
      have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; omega
      have hsub1 := setIntegral_Ioc_sub h1w_int hsj1.1 hle hsj.2
      have hsub2 := setIntegral_Ioc_sub (hlam_int T hT) hsj1.1 hle hsj.2
      have hle_lam : ∫ u in Ioc (s (j - 1)) (s j), (1 - w₃ u) * lam u ≤
          ∫ u in Ioc (s (j - 1)) (s j), lam u := setIntegral_mono_ae_restrict
        (h1w_int.mono_set (Ioc_subset_Ioc hsj1.1 hsj.2))
        ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsj1.1 hsj.2))
        ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc hsj1.1 hsj.2)) h1w_01).mono fun u hu ↦
            mul_le_of_le_one_left (hlam_nn u) hu.2)
      have hdist : dist (s j) (s (j - 1)) < δ := by
        rw [Real.dist_eq, (show s j - s (j - 1) = T / m₁ by
          dsimp only [s]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring),
          abs_of_nonneg (by positivity)]
        rcases eq_or_lt_of_le hT with rfl | _; · simp [hδ]
        · exact (div_lt_iff₀ hm₁_pos).mpr (((div_lt_iff₀ hδ).mp
            (hm.trans_le (by exact_mod_cast le_max_right 1 m))).trans_eq (mul_comm _ _))
      have hd := (abs_lt.mp (by simpa [Real.dist_eq] using huc _ hsj _ hsj1 hdist)).2
      dsimp only [G_lim]; linarith
    · let φ := (Ioc 0 (s j)).indicator (fun _ ↦ (1 : ℝ)); have hsj := hs_mem j hj
      have hweak : Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u * (H n u * lam u)) atTop
          (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) :=
        hω_lim.2.2.2 φ (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
          ⟨1, ae_of_all _ fun u ↦ by dsimp only [φ]; by_cases hu : u ∈ Ioc 0 (s j) <;> simp [hu]⟩
      have hint_ind (v : ℝ → ℝ)
          (hv_int : IntegrableOn (fun u ↦ (1 - v u) * lam u) (Ioc 0 T) volume) :
          (∫ u in Icc 0 T, φ u * (v u * lam u)) =
            (∫ u in Ioc 0 (s j), lam u) - ∫ u in Ioc 0 (s j), (1 - v u) * lam u := by
        rw [show (fun u ↦ φ u * (v u * lam u)) = (Ioc 0 (s j)).indicator (fun u ↦ v u * lam u) by
            ext u; dsimp only [φ]; by_cases hu : u ∈ Ioc 0 (s j) <;> simp [hu],
          setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsj.2)),
          ← integral_sub ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right hsj.2))
            (hv_int.mono_set (Ioc_subset_Ioc_right hsj.2))]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      rw [hint_ind w₃ h1w_int] at hweak; simp_rw [hint_ind (H _) (h1H_int _)] at hweak
      have hF_lim : Tendsto (fun n ↦ F n (s j)) atTop (𝓝 (G_lim (s j))) := by
        simpa only [sub_sub_cancel] using (tendsto_const_nhds.sub hweak :
          Tendsto (fun n ↦ (∫ u in Ioc 0 (s j), lam u) -
            ((∫ u in Ioc 0 (s j), lam u) - F n (s j))) atTop (𝓝 _))
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (hF_lim.sub_const (G_lim (s j))).abs
  have hsum := hω_m.add hcomp; rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
  intro ε hε; filter_upwards [hsum ε hε] with n hn t ht
  have ht' := hn t ht; rw [Real.dist_eq] at ht' ⊢; dsimp only [Pi.add_apply, F, G_lim, H] at ht'
  rwa [zero_add, zero_sub, abs_neg, sub_add_sub_cancel, abs_sub_comm] at ht'

end WithSolGen

end GenInitLim

section Asm43

variable {c β r₀ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hr₀ : r₀ ∈ Icc 0 (c + β))
  {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
  (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
  (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
  {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
  (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
  (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀))
  {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
  (hV0srv_indep : ∀ n, iIndepFun (V0srv n) P)
  (hN0_V0srv_indep : ∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P)
  {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
  (hF_pos : ∀ n, F_meas n (Iic 0) = 0) (hV0srv_law : ∀ n r, HasLaw (V0srv n r) (F_meas n) P)
  {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
  (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
  (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
  (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
  (hInit_V0buf : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
  (hInitA : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
  (hInitA_V : ∀ n,
    IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
      (fun ω i ↦ V n i ω) P)
  {T : ℝ} (hT : 0 ≤ T)
include hc hβ hr₀ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hN0_lim hV0srv_meas
  hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif hV0buf_meas hV0buf_indep
  hV0buf_law hInit_V0buf hInitA hInitA_V hT

/-- Full-sequence fluid limit for the `(c, β)`-scaled finite-buffer queue with general initial
occupancy and empirical server survival convergence. -/
theorem finiteBuffer_fluidLimit_of_cap :
    ∃ (ρ η D d w₁ w₂ w₃ : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
      Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
      (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
      IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d w₁ w₂ w₃ ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        d t = min r₀ c * f t + ∫ u in Ioc 0 t, (w₁ u * lam u + w₂ u * d u) * g (t - u)) ∧
      (∀ᵐ ω ∂P,
        TendstoUniformlyOn (fun n t ↦ (fbSrvCount (cap n) (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbBufCount (cap n) (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbDepCount (cap n) (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          D atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n
              then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u)))) := by
  have hi := asm43_init hc hcap_lim hN0_meas hN0_lim hV0srv_meas hV0srv_indep
    hN0_V0srv_indep hF_pos hV0srv_law hF_unif hr₀.1 T
  obtain ⟨ρ, η, D, d, w₁, w₂, w₃, hρ_c, hη_c, hD_c, hd_m, hd_nn, hw₁_m, hw₂_m, hw₃_m, hw₁_mem,
    hw₂_mem, hw₃_mem, hsol⟩ :=
    finiteBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn (hlam_int T hT) hG hc hβ hr₀ hF_lim
  have hchar := (finiteBuffer_volterra_char_of_cap hT hlam_nn (hlam_int T hT) hG hlam_meas hβ
    hF_lim hsol).1
  exact ⟨ρ, η, D, d, w₁, w₂, w₃, hρ_c, hη_c, hD_c, hd_m, hd_nn, hw₁_m, hw₂_m, hw₃_m, hw₁_mem,
    hw₂_mem, hw₃_mem, hsol, hchar,
    finiteBuffer_fluidLimit_of_cap_sol hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep
      hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
      hV0buf_indep hV0buf_law hi.1 hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hi.2.1 hi.2.2.1
      hi.2.2.2 hsol⟩

section Asm43Cor

variable {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
  (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d w₁ w₂ w₃)
include hsol

/-- Weak `L^1[0, T]` convergence of acceptance probabilities in the `(c, β)`-scaled
finite-buffer queue with general initial occupancy. -/
theorem finiteBuffer_tendsto_acceptProb_weak_of_cap :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) :=
  have hi := asm43_init hc hcap_lim hN0_meas hN0_lim hV0srv_meas hV0srv_indep
    hN0_V0srv_indep hF_pos hV0srv_law hF_unif hr₀.1 T
  finiteBuffer_tendsto_acceptProb_weak_of_cap_gen hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
    hV0buf_indep hV0buf_law hi.1 hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hi.2.1 hi.2.2.1
    hi.2.2.2 hsol

/-- Locally uniform convergence of `P(Q̄_{t-}^n < b_n / n) → 1` on compact subsets of
`{t ∈ [0, T] | η t < β}` in the `(c, β)`-scaled finite-buffer queue. -/
theorem finiteBuffer_tendsto_acceptProb_locallyUniform_of_cap {K : Set ℝ}
    (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | η t < β}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | fbBufLeftCount (cap n) (buf n) (N0 n ω)
      (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t < buf n})
      (fun _ ↦ 1) atTop K :=
  have hi := asm43_init hc hcap_lim hN0_meas hN0_lim hV0srv_meas hV0srv_indep
    hN0_V0srv_indep hF_pos hV0srv_law hF_unif hr₀.1 T
  finiteBuffer_tendsto_acceptProb_locallyUniform_of_cap_gen hlam_meas hlam_nn hlam_int hG hA_prm
    hV_meas hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas
    hV0buf_meas hV0buf_indep hV0buf_law hi.1 hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hi.2.1
    hi.2.2.1 hi.2.2.2 hsol hK_cpct hK_sub

/-- Almost-sure uniform convergence of scaled cumulative blocked arrivals `L_t^{n,b} / n` on
`[0, T]` in the `(c, β)`-scaled finite-buffer queue. -/
theorem finiteBuffer_tendsto_blocked_ae_of_cap :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, (1 - w₃ u) * lam u) atTop (Icc 0 T) :=
  have hi := asm43_init hc hcap_lim hN0_meas hN0_lim hV0srv_meas hV0srv_indep
    hN0_V0srv_indep hF_pos hV0srv_law hF_unif hr₀.1 T
  finiteBuffer_tendsto_blocked_ae_of_cap_gen hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas
    hV0buf_indep hV0buf_law hi.1 hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hi.2.1 hi.2.2.1
    hi.2.2.2 hsol

end Asm43Cor

end Asm43

section Asm43Unit

variable {β r₀ : ℝ} (hβ : 0 < β) (hr₀ : r₀ ∈ Icc 0 (1 + β))
  {buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
  (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
  {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
  (hN0_le : ∀ n ω, N0 n ω ≤ n + buf n)
  (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀))
  {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
  (hV0srv_indep : ∀ n, iIndepFun (V0srv n) P)
  (hN0_V0srv_indep : ∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P)
  {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
  (hF_pos : ∀ n, F_meas n (Iic 0) = 0) (hV0srv_law : ∀ n r, HasLaw (V0srv n r) (F_meas n) P)
  {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
  (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
  (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
  (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
  (hInit_V0buf : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
  (hInitA : ∀ n,
    IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
  (hInitA_V : ∀ n,
    IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
      (fun ω i ↦ V n i ω) P)
  {T : ℝ} (hT : 0 ≤ T)
include hβ hr₀ hbuf_pos hbuf_lim hN0_meas hN0_le hN0_lim hV0srv_meas
  hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif hV0buf_meas hV0buf_indep
  hV0buf_law hInit_V0buf hInitA hInitA_V hT

/-- Full-sequence almost-sure uniform convergence of `(S̄^n, Q̄^n, D̄^n)` and weak `L^1[0, T]`
convergence of acceptance indicators weighted by `λ` to the unique unit-capacity finite-buffer
Volterra solution. -/
theorem finiteBuffer_fluidLimit :
    ∃ (ρ η D d w₁ w₂ w₃ : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
      Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
      (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
      IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d w₁ w₂ w₃ ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        d t = min r₀ 1 * f t + ∫ u in Ioc 0 t, (w₁ u * lam u + w₂ u * d u) * g (t - u)) ∧
      (∀ᵐ ω ∂P,
        TendstoUniformlyOn (fun n t ↦ (fbSrvCount n (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbBufCount n (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbDepCount n (buf n) (N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
          D atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if fbBufLeftCount n (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n
              then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u)))) :=
  finiteBuffer_fluidLimit_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep hV_law
    zero_lt_one hβ hr₀ hbuf_pos div_self_tendsto_one hbuf_lim hN0_meas hN0_le hN0_lim
    hV0srv_meas hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif hV0buf_meas
    hV0buf_indep hV0buf_law hInit_V0buf hInitA hInitA_V hT

/-- Weak `L^1[0, T]` convergence `P(Q̄_{t-}^n < b_n / n) * λ(t) ⇀ w^3(t) * λ(t)` in the
unit-capacity finite-buffer queue. -/
theorem finiteBuffer_tendsto_acceptProb_weak {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d w₁ w₂ w₃) :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | fbBufLeftCount n (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) :=
  finiteBuffer_tendsto_acceptProb_weak_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law zero_lt_one hβ hr₀ hbuf_pos div_self_tendsto_one hbuf_lim hN0_meas hN0_le
    hN0_lim hV0srv_meas hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif hV0buf_meas
    hV0buf_indep hV0buf_law hInit_V0buf hInitA hInitA_V hT hsol

/-- Locally uniform convergence `P(Q̄_{t-}^n < b_n / n) → 1` on compact subsets of
`{t ∈ [0, T] | η t < β}` in the unit-capacity finite-buffer queue. -/
theorem finiteBuffer_tendsto_acceptProb_locallyUniform {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d w₁ w₂ w₃) {K : Set ℝ}
    (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | η t < β}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | fbBufLeftCount n (buf n) (N0 n ω)
      (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t < buf n})
      (fun _ ↦ 1) atTop K :=
  finiteBuffer_tendsto_acceptProb_locallyUniform_of_cap hlam_meas hlam_nn hlam_int hG hA_prm
    hV_meas hV_indep hV_law zero_lt_one hβ hr₀ hbuf_pos div_self_tendsto_one hbuf_lim hN0_meas
    hN0_le hN0_lim hV0srv_meas hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif
    hV0buf_meas hV0buf_indep hV0buf_law hInit_V0buf hInitA hInitA_V hT hsol hK_cpct hK_sub

/-- Almost-sure uniform convergence on `[0, T]` of scaled cumulative blocked arrivals
`L̄_t^{n,b} → ∫_0^t (1 - w^3(u)) λ(u) du` in the unit-capacity finite-buffer queue. -/
theorem finiteBuffer_tendsto_blocked_ae {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d w₁ w₂ w₃) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbBlockedCount n (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, (1 - w₃ u) * lam u) atTop (Icc 0 T) :=
  finiteBuffer_tendsto_blocked_ae_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep
    hV_law zero_lt_one hβ hr₀ hbuf_pos div_self_tendsto_one hbuf_lim hN0_meas hN0_le hN0_lim
    hV0srv_meas hV0srv_indep hN0_V0srv_indep hF_pos hV0srv_law hF_lim hF_unif hV0buf_meas
    hV0buf_indep hV0buf_law hInit_V0buf hInitA hInitA_V hT hsol

end Asm43Unit

section EmptyStart

/-- Empty-start full-sequence fluid limit for the `(c, β)`-scaled finite-buffer queue. -/
theorem finiteBuffer_fluidLimit_of_cap_empty {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (ρ η D d w₁ w₂ w₃ : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
      ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
      Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
      (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
      IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d w₁ w₂ w₃ ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        d t = ∫ u in Ioc 0 t, (w₁ u * lam u + w₂ u * d u) * g (t - u)) ∧
      (∀ᵐ ω ∂P,
        TendstoUniformlyOn (fun n t ↦ (fbSrvCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n) ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbBufCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n) η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (fbDepCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n) D atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
                (fun i ↦ V n i ω) u < buf n then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u)))) := by
  let P_row : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ G)
  let P_mat : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P_row)
  let P' : Measure (Ω × (ℕ → ℕ → ℝ)) := P.prod P_mat
  let V0buf' (n r : ℕ) (p : Ω × (ℕ → ℕ → ℝ)) : ℝ := p.2 n r
  have hV0buf'_m (n r : ℕ) : Measurable (V0buf' n r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply n).comp measurable_snd)
  have hV0buf'_ind (n : ℕ) : iIndepFun (V0buf' n) P' := by
    have hmp : MeasurePreserving (fun p : Ω × (ℕ → ℕ → ℝ) ↦ p.2 n) P' P_row :=
      (measurePreserving_eval_infinitePi n (μ := fun _ : ℕ ↦ P_row)).comp measurePreserving_snd
    have hmap : P'.map (fun p r ↦ V0buf' n r p) = Measure.infinitePi fun _ : ℕ ↦ G := by
      change P'.map (fun p ↦ (fun p : Ω × (ℕ → ℕ → ℝ) ↦ p.2 n) p) = P_row; exact hmp.map_eq
    exact (infinitePi_coord_indep_law (P := P') G (hV0buf'_m n) hmap).1
  have hV0buf'_law (n r : ℕ) : HasLaw (V0buf' n r) G P' :=
    ((measurePreserving_eval_infinitePi r (μ := fun _ : ℕ ↦ G)).comp
      ((measurePreserving_eval_infinitePi n (μ := fun _ : ℕ ↦ P_row)).comp
        measurePreserving_snd)).hasLaw
  have hA'_prm (n : ℕ) : TauCeti.Probability.IsPoissonRandomMeasure P' (fun p ↦ A n p.1)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))) :=
    (hA_prm n).of_identDistrib ((hA_prm n).measurable.comp measurable_fst)
      ((HasLaw.id.identDistrib measurePreserving_fst.hasLaw).comp (hA_prm n).measurable)
  have hV'_m (n i : ℕ) : Measurable (fun p : Ω × (ℕ → ℕ → ℝ) ↦ V n i p.1) :=
    (hV_meas n i).comp measurable_fst
  have hV'_ind (n : ℕ) : iIndepFun (fun i (p : Ω × (ℕ → ℕ → ℝ)) ↦ V n i p.1) P' := by
    have hmap : P'.map (fun p i ↦ V n i p.1) = Measure.infinitePi fun _ : ℕ ↦ G := by
      have hV_map : P.map (fun ω i ↦ V n i ω) = Measure.infinitePi fun _ : ℕ ↦ G :=
        ((iIndepFun_iff_map_fun_eq_infinitePi_map (hV_meas n)).mp (hV_indep n)).trans
          (congrArg Measure.infinitePi (funext fun i ↦ (hV_law n i).map_eq))
      change P'.map ((fun ω i ↦ V n i ω) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_iff.mpr (hV_meas n)) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, hV_map]
    exact (infinitePi_coord_indep_law (P := P') G (hV'_m n) hmap).1
  have hV'_law (n i : ℕ) : HasLaw (fun p : Ω × (ℕ → ℕ → ℝ) ↦ V n i p.1) G P' :=
    (hV_law n i).comp measurePreserving_fst.hasLaw
  have hInitA' (n : ℕ) : IndepFun (fun p : Ω × (ℕ → ℕ → ℝ) ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ),
      fun r ↦ V0buf' n r p)) (fun p ↦ A n p.1) P' := by
    have hg : Measurable (fun q : ℕ → ℕ → ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ), fun r ↦ q n r)) :=
      measurable_const.prodMk (measurable_const.prodMk
        (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).comp (measurable_pi_apply n)))
    exact (indepFun_prod (hA_prm n).measurable hg).symm
  have hInitA_V' (n : ℕ) : IndepFun (fun p : Ω × (ℕ → ℕ → ℝ) ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ),
      fun r ↦ V0buf' n r p), A n p.1)) (fun p i ↦ V n i p.1) P' := by
    let g_mat : (ℕ → ℕ → ℝ) → ℕ × (ℕ → ℝ) × (ℕ → ℝ) :=
      fun q ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ), fun r ↦ q n r)
    have hg : Measurable g_mat := measurable_const.prodMk (measurable_const.prodMk
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).comp (measurable_pi_apply n)))
    exact indepFun_comp_of_map measurable_id Measure.map_id
      ((hg.comp measurable_snd).prodMk ((hA_prm n).measurable.comp measurable_fst))
      ((measurable_pi_iff.mpr (hV_meas n)).comp measurable_fst) (by
        have hind : IndepFun (fun p : Ω × (ℕ → ℕ → ℝ) ↦ (g_mat p.2, A n p.1))
            (fun p ↦ fun i ↦ V n i p.1) P' := by
          rw [IndepFun_iff]; rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
          let B₁ : Set (Ω × (ℕ → ℕ → ℝ)) := (fun p ↦ (g_mat p.2, A n p.1)) ⁻¹' s
          let B₂ : Set (Ω × (ℕ → ℕ → ℝ)) := (fun p i ↦ V n i p.1) ⁻¹' t
          have hB₁_m : MeasurableSet B₁ :=
            ((hg.comp measurable_snd).prodMk ((hA_prm n).measurable.comp measurable_fst)) hs
          have hB₂_m : MeasurableSet B₂ :=
            ((measurable_pi_iff.mpr (hV_meas n)).comp measurable_fst) ht
          change P' (B₁ ∩ B₂) = P' B₁ * P' B₂
          rw [Measure.prod_apply_symm (hB₁_m.inter hB₂_m), Measure.prod_apply_symm hB₁_m]
          have hsec (q : ℕ → ℕ → ℝ) : P ((fun ω ↦ (ω, q)) ⁻¹' (B₁ ∩ B₂)) =
              P ((fun ω ↦ (ω, q)) ⁻¹' B₁) * P ((fun ω i ↦ V n i ω) ⁻¹' t) := by
            have h1 : MeasurableSet[MeasurableSpace.comap (A n) inferInstance]
                ((fun ω ↦ (ω, q)) ⁻¹' B₁) :=
              ⟨Prod.mk (g_mat q) ⁻¹' s, hs.preimage (measurable_const.prodMk measurable_id), rfl⟩
            have h2 : MeasurableSet[MeasurableSpace.comap (fun ω i ↦ V n i ω) inferInstance]
                ((fun ω i ↦ V n i ω) ⁻¹' t) := ⟨t, ht, rfl⟩
            exact (hAV_indep n).meas_inter h1 h2
          have hB₂_eq : B₂ = ((fun ω i ↦ V n i ω) ⁻¹' t) ×ˢ univ := by ext ⟨_, _⟩; simp [B₂]
          have hB₂_meas : P' B₂ = P ((fun ω i ↦ V n i ω) ⁻¹' t) := by
            rw [hB₂_eq, Measure.prod_prod, measure_univ, mul_one]
          simp_rw [hsec, lintegral_mul_const' (P ((fun ω i ↦ V n i ω) ⁻¹' t)) _
            (measure_ne_top P _), hB₂_meas]
        exact hind)
  obtain ⟨ρ, η, D, d, w₁, w₂, w₃, hρ_c, hη_c, hD_c, hd_m, hd_nn, hw₁_m, hw₂_m, hw₃_m, hw₁_mem,
    hw₂_mem, hw₃_mem, hsol⟩ :=
    finiteBuffer_volterra_exists_of_cap_empty hT hlam_meas hlam_nn (hlam_int T hT) hG hc hβ
  have hchar := (finiteBuffer_volterra_char_of_cap hT hlam_nn (hlam_int T hT) hG hlam_meas hβ
    hG hsol).1
  simp only [min_eq_left hc.le, zero_mul, zero_add] at hchar
  have hsol_p := finiteBuffer_fluidLimit_of_cap_sol hlam_meas hlam_nn hlam_int hG hA'_prm hV'_m
    hV'_ind hV'_law hc hβ hbuf_pos hcap_lim hbuf_lim (fun _ ↦ measurable_const)
    (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ measurable_const) hV0buf'_m hV0buf'_ind hV0buf'_law
    (ae_of_all _ fun _ _ _ h ↦ by simp at h) (fun _ ↦ indepFun_const_left _ _) hInitA' hInitA_V'
    ⟨le_rfl, (add_pos hc hβ).le⟩ hG hT
    (ae_of_all _ fun _ ↦ by
      simp only [Nat.min_eq_left (Nat.zero_le _), List.range_zero, List.countP_nil, Nat.cast_zero,
        zero_div, min_eq_left hc.le, zero_mul]
      exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Icc 0 T))
    (ae_of_all _ fun _ ↦ by
      simp only [Nat.min_eq_left (Nat.zero_le _), List.range_zero, List.countP_nil, Nat.cast_zero,
        zero_div, min_eq_left hc.le, zero_mul]
      exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Icc 0 T))
    (ae_of_all _ fun _ ↦ by simp [hc.le]) hsol
  have hae := Measure.ae_ae_of_ae_prod hsol_p
  refine ⟨ρ, η, D, d, w₁, w₂, w₃, hρ_c, hη_c, hD_c, hd_m, hd_nn, hw₁_m, hw₂_m, hw₃_m, hw₁_mem,
    hw₂_mem, hw₃_mem, hsol, hchar, hae.mono fun ω hω ↦ ?_⟩
  obtain ⟨y, hS, hQ, hDc, hwk⟩ := hω.exists
  have hzero (n : ℕ) (t : ℝ) :
      fbSrvCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
          (fun i ↦ V n i ω) t =
        fbSrvCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t ∧
      fbBufCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
          (fun i ↦ V n i ω) t =
        fbBufCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t ∧
      fbDepCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
          (fun i ↦ V n i ω) t =
        fbDepCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t ∧
      fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
          (fun i ↦ V n i ω) t =
        fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t := by
    have hinv (strict : Bool) (bound : ℝ) (k : ℕ) :
        fbRunSteps (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
            (fun i ↦ V n i ω) strict bound k =
          fbRunSteps (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω)
            strict bound k ∧
        ∀ q ∈ (fbRunSteps (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω)
            strict bound k).waiting, ∃ i, q = .arr i := by
      induction k with
      | zero => refine ⟨rfl, fun q hq ↦ by simp [fbRunSteps_zero, fbInitState_def] at hq⟩
      | succ k ih =>
        rw [fbRunSteps_succ, fbRunSteps_succ, ih.1]
        set st := fbRunSteps (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
          (fun i ↦ V n i ω) strict bound k
        have hdep (d : ℝ) (kind : ActiveKind) (rest : List (ℝ × ActiveKind)) :
            fbDoDeparture (fun r ↦ V0buf' n r (ω, y)) (fun i ↦ V n i ω) st d kind rest =
              fbDoDeparture (fun _ ↦ 0) (fun i ↦ V n i ω) st d kind rest ∧
            ∀ q ∈ (fbDoDeparture (fun _ ↦ 0) (fun i ↦ V n i ω) st d kind rest).waiting,
              ∃ i, q = .arr i := by
          cases hw : st.waiting with
          | nil =>
            rw [fbDoDeparture_nil _ _ _ _ _ _ hw, fbDoDeparture_nil _ _ _ _ _ _ hw]
            exact ⟨rfl, fun q hq ↦ by simp [hw] at hq⟩
          | cons q qs =>
            obtain ⟨i, rfl⟩ := ih.2 q (by simp [hw])
            rw [fbDoDeparture_cons _ _ _ _ _ _ _ _ hw, fbDoDeparture_cons _ _ _ _ _ _ _ _ hw]
            simp only [custSvc_arr, true_and]; exact fun q' hq' ↦ ih.2 q' (by simp [hw, hq'])
        have harr (ta : ℝ) :
            ∀ q ∈ (fbDoArrival (cap n) (buf n) (fun i ↦ V n i ω) st ta).waiting,
              ∃ i, q = .arr i := by
          intro q hq; simp only [fbDoArrival_def] at hq
          split_ifs at hq
          · exact ih.2 q hq
          · simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl; exacts [ih.2 q hq, ⟨st.nextArr, rfl⟩]
          · exact ih.2 q hq
        simp only [fbStepUntil_def]
        cases extractMinEntry st.active with
        | none =>
          cases countingJumpTime (A n ω) st.nextArr with
          | top => simp only [↓reduceIte]; exact ⟨trivial, ih.2⟩
          | coe x =>
            simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
            split_ifs
            · exact ⟨trivial, harr _⟩
            · exact ⟨trivial, ih.2⟩
        | some p =>
          rcases p with ⟨m, rest⟩
          cases countingJumpTime (A n ω) st.nextArr with
          | top =>
            simp only [↓reduceIte]; split_ifs
            · exact hdep m.1 m.2 rest
            · exact ⟨rfl, ih.2⟩
          | coe x =>
            simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]; split_ifs
            · exact hdep m.1 m.2 rest
            · exact ⟨rfl, ih.2⟩
            · exact ⟨rfl, harr _⟩
            · exact ⟨rfl, ih.2⟩
    have hAt : fbStateAt (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
        (fun i ↦ V n i ω) t = fbStateAt (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
        (fun i ↦ V n i ω) t := (hinv false t (fbFuel 0 (A n ω) t)).1
    have hLt : fbStateLt (cap n) (buf n) 0 (fun _ ↦ 0) (fun r ↦ V0buf' n r (ω, y)) (A n ω)
        (fun i ↦ V n i ω) t = fbStateLt (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
        (fun i ↦ V n i ω) t := (hinv true t (fbFuel 0 (A n ω) t)).1
    simp only [fbSrvCount_def, fbBufCount_def, fbDepCount_def, fbBufLeftCount_def, hAt, hLt,
      and_self]
  refine ⟨hS.congr (Eventually.of_forall fun n t _ ↦ by dsimp only; rw [(hzero n t).1]),
    hQ.congr (Eventually.of_forall fun n t _ ↦ by dsimp only; rw [(hzero n t).2.1]),
    hDc.congr (Eventually.of_forall fun n t _ ↦ by dsimp only; rw [(hzero n t).2.2.1]),
    fun φ hφ hM ↦ (hwk φ hφ hM).congr fun n ↦ setIntegral_congr_fun measurableSet_Icc fun u _ ↦
      by dsimp only; rw [(hzero n u).2.2.2]⟩

end EmptyStart

end StochasticLimits

end Papers.arxiv_2511_07650
