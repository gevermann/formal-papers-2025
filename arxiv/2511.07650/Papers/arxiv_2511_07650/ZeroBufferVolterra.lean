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
public import Papers.arxiv_2511_07650.Volterra
public import Papers.arxiv_2511_07650.ZeroBufferQueue
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.PointProcessQueue
import Papers.arxiv_2511_07650.ZeroBufferMartingale
import Papers.arxiv_2511_07650.ZeroBufferMeasurability
import Papers.arxiv_2511_07650.ZeroBufferModel
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Zero-Buffer Loss Queue Volterra Well-Posedness and Full-Sequence Fluid Limits

Formalizes Section 3.2 and `c`-scaled Section 5.2.1 (`arXiv:2511.07650v2`): uniqueness, existence,
and characterization (`\label{thm:solVol}`, `\label{thm:solVolw}`), full-sequence fluid limits
(`\label{thm:fluidlimitini0uni}`), acceptance probabilities (`\label{cor:acceptprob}`),
cumulative blocked arrivals (`\label{cor:accum-block}`), and cumulative departures.

-/

@[expose] public section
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

private lemma ae_zero_one_of_env {T c : ℝ} {ρ z : ℝ → ℝ}
    (hz : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1 :=
  hz.mono fun _ hu ↦ ⟨le_trans (by split_ifs <;> norm_num) hu.1, hu.2⟩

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

private lemma integrableOn_survival_mul {T : ℝ} {lam z : ℝ → ℝ} (hm : Measurable lam)
    (hnn : ∀ u, 0 ≤ lam u) (hint : IntegrableOn lam (Ioc 0 T) volume) (G : Measure ℝ)
    [IsProbabilityMeasure G] [NullSingletonClass G] (hzm : AEStronglyMeasurable z
      (volume.restrict (Icc 0 T))) (hzb : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun u ↦ z u * (1 - (cdf G (t - u) : ℝ)) * lam u) (Ioc 0 t) volume := by
  have hcdf_m : Measurable (fun u ↦ (cdf G (t - u) : ℝ)) :=
    ((Measure.continuous_cdf_of_noAtoms G).comp (continuous_const.sub continuous_id)).measurable
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine (hint.mono_set (Ioc_subset_Ioc_right ht.2)).mono'
    (((hzm.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
      (measurable_const.sub hcdf_m).aestronglyMeasurable).mul hm.aestronglyMeasurable)
    ((ae_restrict_of_ae_restrict_of_subset hsub hzb).mono fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu.1,
    abs_of_nonneg (sub_nonneg.mpr (cdf_le_one G _)), abs_of_nonneg (hnn u)]
  exact mul_le_of_le_one_left (hnn u)
    ((mul_le_of_le_one_right hu.1 (sub_le_self 1 (cdf_nonneg G _))).trans hu.2)

private lemma integral_survival_eq_sub_kernel {T : ℝ} {G : Measure ℝ} [IsProbabilityMeasure G]
    [NullSingletonClass G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ))) =
      (∫ u in Ioc 0 t, f u) - ∫ u in Ioc 0 t, f u * ∫ x in Ioc 0 (t - u), g x := by
  have hcdf_m : Measurable (fun u ↦ (cdf G (t - u) : ℝ)) :=
    ((Measure.continuous_cdf_of_noAtoms G).comp (continuous_const.sub continuous_id)).measurable
  have hf_sub := hf.mono_set (Ioc_subset_Ioc_right ht.2)
  have hi_cdf : IntegrableOn (fun u ↦ f u * (cdf G (t - u) : ℝ)) (Ioc 0 t) volume :=
    hf_sub.norm.mono' (hf_sub.aestronglyMeasurable.mul hcdf_m.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (cdf_nonneg G _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one G _))
  rw [show (∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ))) = (∫ u in Ioc 0 t, f u) -
      ∫ u in Ioc 0 t, f u * (cdf G (t - u) : ℝ) by
      rw [← integral_sub hf_sub hi_cdf]; exact setIntegral_congr_fun measurableSet_Ioc
        fun _ _ ↦ by ring]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]

private lemma continuousOn_sol_of_volterra {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hm : Measurable lam)
    (hnn : ∀ u, 0 ≤ lam u) (hint : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ}
    [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {initLim ρ z : ℝ → ℝ}
    (hinit : Continuous initLim) (hzm : AEStronglyMeasurable z (volume.restrict (Icc 0 T)))
    (hzb : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1) (hρ_eq : ∀ t ∈ Icc 0 T,
      ρ t = initLim t + ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    ContinuousOn ρ (Icc 0 T) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  obtain ⟨z₀, hz₀_m, hz₀_bd, hz_ae⟩ := measurable_clamp_ae_eq zero_le_one hzm hzb
  have hY : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, z₀ u * (1 - (cdf G (t - u) : ℝ)) * lam u)
      (Icc 0 T) := by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    obtain ⟨δ, hδ, hbd⟩ := survival_conv_uniformModulus hT hm hnn hint G (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun t ht hd ↦ (hbd z₀ hz₀_m hz₀_bd s hs t ht (Real.dist_eq t s ▸ hd)).trans_lt
      (half_lt_self hε)⟩
  refine (hinit.continuousOn.add hY).congr fun t ht ↦ ?_; rw [hρ_eq t ht]; congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hz_ae).mono fun _ h ↦ by simp [h])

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

private lemma asm33_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ₀ : ℝ} {N0 : ℕ → Ω → ℕ} (hN0_m : ∀ n, Measurable (N0 n))
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ₀))
    {V0 : ℕ → ℕ → Ω → ℝ} (hV0_m : ∀ n k, Measurable (V0 n k)) (hV0_ind : ∀ n, iIndepFun (V0 n) P)
    (hNV0 : ∀ n, IndepFun (N0 n) (fun ω k ↦ V0 n k ω) P) {F_meas : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (F_meas n)] (hV0_law : ∀ n k, HasLaw (V0 n k) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    (hρ₀ : 0 ≤ ρ₀) : Continuous (fun t ↦ ρ₀ * (1 - (cdf F_lim t : ℝ))) ∧
      (∀ t, 0 ≤ ρ₀ * (1 - (cdf F_lim t : ℝ))) ∧ ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
        |(1 / (n : ℝ)) * ∑ k ∈ Finset.range (N0 n ω), (if t < V0 n k ω then (1 : ℝ) else 0) -
          ρ₀ * (1 - (cdf F_lim t : ℝ))| ≤ ε :=
  have := hF_lim.nullSingletonClass
  ⟨continuous_const.mul (continuous_const.sub (Measure.continuous_cdf_of_noAtoms F_lim)),
    fun t ↦ mul_nonneg hρ₀ (sub_nonneg.mpr (cdf_le_one F_lim t)),
    tendsto_sup_empiricalSurvival_ae hN0_m hV0_m hV0_ind hNV0 hV0_law hF_unif hρ₀ hN0_lim⟩

end Helpers

/-- Equivalence with `IsDiscontinuousVolterraSol` when `lam ≡ 1` and `0 ≤ ρ ≤ c`. -/
theorem zeroBuffer_volterra_isDiscontinuousVolterraSol_of_const {T c : ℝ} {G : Measure ℝ}
    (initLim : ℝ → ℝ) {ρ z : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T)))
    (hz_bd : ∃ M, ∀ t ∈ Icc 0 T, |z t| ≤ M) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = initLim t + ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ))) :
    IsDiscontinuousVolterraSol (fun s ↦ if s < c then (1 : ℝ) else 0)
      (fun r ↦ -(1 - (cdf G r : ℝ))) initLim ρ z T := by
  obtain ⟨M, hM⟩ := hz_bd
  refine ⟨⟨max |c| M, fun t ht ↦ ⟨?_, (hM t ht).trans (le_max_right _ _)⟩⟩, hz_m, ?_, ?_⟩
  · rw [abs_of_nonneg (hρ_bd t ht).1]
    exact (hρ_bd t ht).2.trans ((le_abs_self c).trans (le_max_left _ _))
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hz_env] with u hu hzu
    rw [essInfLim_lt, essSupLim_lt]; simpa [(hρ_bd u hu).2] using hzu
  · intro t ht; rw [show ∫ s in Ioc 0 t, -(1 - (cdf G (t - s) : ℝ)) * z s =
        -∫ s in Ioc 0 t, z s * (1 - (cdf G (t - s) : ℝ)) by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring,
      hρ_eq t ht]; ring

section Deterministic

variable {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
  (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
  {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
include hT hlam_meas hlam_nn hlam_int hG

/-- Uniqueness for the zero-buffer Volterra equation (`\label{thm:solVol}`, general `initLim`). -/
theorem zeroBuffer_volterra_unique_of_initLim (c : ℝ) (initLim : ℝ → ℝ) {ρ₁ z₁ ρ₂ z₂ : ℝ → ℝ}
    (hρ₁_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₁ t ∧ ρ₁ t ≤ c)
    (hz₁_m : AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T))) (hz₁_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₁ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1)
    (hρ₁_eq : ∀ t ∈ Icc 0 T,
      ρ₁ t = initLim t + ∫ u in Ioc 0 t, z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u)
    (hρ₂_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₂ t ∧ ρ₂ t ≤ c)
    (hz₂_m : AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T))) (hz₂_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₂ u < c then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1)
    (hρ₂_eq : ∀ t ∈ Icc 0 T,
      ρ₂ t = initLim t + ∫ u in Ioc 0 t, z₂ u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    (∀ t ∈ Icc 0 T, ρ₁ t = ρ₂ t) ∧
      (fun u ↦ z₁ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₂ u * lam u := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hz₁_01 := ae_zero_one_of_env hz₁_env; have hz₂_01 := ae_zero_one_of_env hz₂_env
  let k u := (z₁ u - z₂ u) * lam u; let K t := ∫ u in Ioc 0 t, k u
  have hk_int : IntegrableOn k (Ioc 0 T) volume :=
    (show k = fun u ↦ z₁ u * lam u - z₂ u * lam u by ext; dsimp only [k]; ring) ▸
      (integrableOn_mul_lam hlam_meas hlam_nn hlam_int hz₁_m hz₁_01).sub
        (integrableOn_mul_lam hlam_meas hlam_nn hlam_int hz₂_m hz₂_01)
  have hK_cont : ContinuousOn K (Icc 0 T) := continuousOn_integral_Ioc hT hk_int
  have hΔ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : ρ₁ t - ρ₂ t = K t - ∫ v in Ioc 0 t, K v * g (t - v) := by
    have hsub : ρ₁ t - ρ₂ t = ∫ u in Ioc 0 t, k u * (1 - (cdf G (t - u) : ℝ)) := by
      rw [hρ₁_eq t ht, hρ₂_eq t ht, add_sub_add_left_eq_sub, ← integral_sub
        (integrableOn_survival_mul hlam_meas hlam_nn hlam_int G hz₁_m hz₁_01 ht)
        (integrableOn_survival_mul hlam_meas hlam_nn hlam_int G hz₂_m hz₂_01 ht)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp only [k]; ring
    rw [hsub, integral_survival_eq_sub_kernel hG hk_int ht,
      integral_Ioc_mul_kernelIntegral_ibp hk_int (hG.integrableOn_Ioc T) ht]
  have hsign : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (ρ₁ u - ρ₂ u) * k u ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz₁_env, hz₂_env] with u hu hz1 hz2
    rcases lt_trichotomy (ρ₁ u) (ρ₂ u) with hlt | heq | hgt
    · simp only [hlt.trans_le (hρ₂_bd u hu).2, ↓reduceIte] at hz1
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
        (mul_nonneg (by linarith) (hlam_nn u))
    · simp [heq]
    · simp only [hgt.trans_le (hρ₁_bd u hu).2, ↓reduceIte] at hz2
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hlam_nn u))
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, (cdf G δ : ℝ) < 1 := by
    have h0 : (cdf G 0 : ℝ) = 0 := by rw [hG.cdf_eq_integral le_rfl]; simp
    obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp
      (Measure.continuous_cdf_of_noAtoms G).continuousAt (1 / 2) (by norm_num)
    have hd := hr_lt (x := r / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (cdf_nonneg G _)] at hd
    exact ⟨r / 2, half_pos hr, by linarith⟩
  have hstep (a : ℝ) (ha : a ∈ Icc 0 T) (ha0 : ∀ t ∈ Icc 0 a, K t = 0) :
      ∀ t ∈ Icc 0 (min T (a + δ)), K t = 0 := by
    let b := min T (a + δ)
    have hab : a ≤ b := le_min ha.2 (by linarith); have hbT : b ≤ T := min_le_left _ _
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
      (hK_cont.abs.mono (Icc_subset_Icc ha.1 hbT))
    let M := |K t₀|
    have hconv_bd (t : ℝ) (ht : t ∈ Icc a b) :
        |∫ v in Ioc 0 t, K v * g (t - v)| ≤ (cdf G δ : ℝ) * M := by
      have htT : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2.trans hbT⟩
      have hg_sub : IntegrableOn (fun v ↦ g (t - v)) (Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htT.1).mp (by
          simpa using (((intervalIntegrable_iff_integrableOn_Ioc_of_le htT.1).mpr
            ((hG.integrableOn_Ioc T).mono_set (Ioc_subset_Ioc_right htT.2))).comp_sub_left
            t).symm)
      have hKg_int : IntegrableOn (fun v ↦ K v * g (t - v)) (Ioc 0 t) volume :=
        (hg_sub.const_mul M).mono' ((hK_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT.2))
            le_rfl)).mul hg_sub.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioc).mono
          fun v hv ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.1 _)]
            refine mul_le_mul_of_nonneg_right ?_ (hG.1 _)
            by_cases hva : v ≤ a; · rw [ha0 v ⟨hv.1.le, hva⟩, abs_zero]; exact abs_nonneg _
            · exact ht₀_max ⟨(not_le.mp hva).le, hv.2.trans ht.2⟩)
      have hzero : ∫ v in Ioc 0 a, K v * g (t - v) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by simp [ha0 v ⟨hv.1.le, hv.2⟩]
      have hun := setIntegral_Ioc_sub hKg_int ha.1 ht.1 le_rfl; rw [hzero, sub_zero] at hun
      have hle_M : |∫ v in Ioc a t, K v * g (t - v)| ≤ ∫ v in Ioc a t, M * g (t - v) :=
        abs_integral_le_integral_abs.trans (setIntegral_mono_ae_restrict
          (hKg_int.mono_set (Ioc_subset_Ioc_left ha.1)).abs ((hg_sub.mono_set
            (Ioc_subset_Ioc_left ha.1)).const_mul M) ((ae_restrict_mem measurableSet_Ioc).mono
            fun v hv ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (hG.1 _)]
              exact mul_le_mul_of_nonneg_right (ht₀_max ⟨hv.1.le, hv.2.trans ht.2⟩) (hG.1 _)))
      have hsub_eq : ∫ v in Ioc a t, g (t - v) = ∫ x in Ioc 0 (t - a), g x := by
        rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le
          (sub_nonneg.mpr ht.1), intervalIntegral.integral_comp_sub_left g t]; simp
      rw [hun]
      rw [integral_const_mul, hsub_eq, ← hG.cdf_eq_integral (sub_nonneg.mpr ht.1)] at hle_M
      exact hle_M.trans ((mul_le_mul_of_nonneg_left (monotone_cdf G
        (by linarith [ht.2, min_le_right T (a + δ)])) (abs_nonneg _)).trans_eq (mul_comm _ _))
    have hKa : K a = 0 := ha0 a ⟨ha.1, le_rfl⟩
    have hsign_ab := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hbT)) hsign
    have hK_ab (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :=
      setIntegral_Ioc_sub hk_int (ha.1.trans hu) huv (hv.trans hbT)
    have hK_bd (t : ℝ) (ht : t ∈ Icc a b) : |K t| ≤ (cdf G δ : ℝ) * M := abs_le.mpr
      ⟨const_le_integral_Ioc_of_ae_deriv_ge_zero (hK_cont.mono (Icc_subset_Icc ha.1 hbT)) hK_ab
        (by rw [hKa]; linarith [mul_nonneg (cdf_nonneg G δ) (abs_nonneg (K t₀))])
        (by filter_upwards [hsign_ab, ae_restrict_mem measurableSet_Ioc] with s hs_s hsI hlt
            have hconv := (abs_le.mp (hconv_bd s ⟨hsI.1.le, hsI.2⟩)).1
            have hΔ : ρ₁ s - ρ₂ s < 0 := by
              rw [hΔ_eq s ⟨ha.1.trans hsI.1.le, hsI.2.trans hbT⟩]; linarith
            nlinarith) t ht,
       integral_Ioc_le_const_of_ae_deriv_le_zero (hK_cont.mono (Icc_subset_Icc ha.1 hbT)) hK_ab
        (by rw [hKa]; exact mul_nonneg (cdf_nonneg G δ) (abs_nonneg _))
        (by filter_upwards [hsign_ab, ae_restrict_mem measurableSet_Ioc] with s hs_s hsI hgt
            have hconv := (abs_le.mp (hconv_bd s ⟨hsI.1.le, hsI.2⟩)).2
            have hΔ : 0 < ρ₁ s - ρ₂ s := by
              rw [hΔ_eq s ⟨ha.1.trans hsI.1.le, hsI.2.trans hbT⟩]; linarith
            nlinarith) t ht⟩
    have hM_eq : M = 0 := by have h1 := hK_bd t₀ ht₀; nlinarith [abs_nonneg (K t₀)]
    intro t ht; by_cases hta : t ≤ a; · exact ha0 t ⟨ht.1, hta⟩
    · simpa [hM_eq] using hK_bd t ⟨(not_le.mp hta).le, ht.2⟩
  have hN_zero (N : ℕ) : ∀ t ∈ Icc 0 (min T ((N : ℝ) * δ)), K t = 0 := by
    induction N with
    | zero =>
      intro t ht
      simp [K, le_antisymm (ht.2.trans ((min_le_right _ _).trans (by simp))) ht.1]
    | succ N ih =>
      have hst := hstep (min T ((N : ℝ) * δ)) ⟨le_min hT (by positivity), min_le_left _ _⟩ ih
      intro t ht; refine hst t ⟨ht.1, ht.2.trans (le_min (min_le_left _ _) ?_)⟩
      rw [show ((N + 1 : ℕ) : ℝ) * δ = (N : ℝ) * δ + δ by push_cast; ring]
      rcases le_total T ((N : ℝ) * δ) with h | h
      · exact (min_le_left _ _).trans (by linarith [min_eq_left h, hδ])
      · exact (min_le_right _ _).trans (by linarith [min_eq_right h])
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hK_zero : ∀ t ∈ Icc 0 T, K t = 0 := by
    simpa [min_eq_left ((div_lt_iff₀ hδ).mp hN).le] using hN_zero N
  refine ⟨fun t ht ↦ sub_eq_zero.mp ?_, ?_⟩
  · rw [hΔ_eq t ht, hK_zero t ht, setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
      simp [hK_zero v ⟨hv.1.le, hv.2.trans ht.2⟩], sub_zero]
  · have hk_ae : k =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
      filter_upwards [ae_hasDerivAt_integral_Ioc hT hk_int, ae_restrict_mem measurableSet_Ioo]
        with t ht_d htI
      exact ht_d.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds htI.1 htI.2) fun s hs ↦ hK_zero s ⟨hs.1.le, hs.2.le⟩))
    rw [restrict_Ioo_eq_restrict_Icc] at hk_ae
    exact hk_ae.mono fun u hu ↦ sub_eq_zero.mp (by rw [← sub_mul]; exact hu)

/-- Uniqueness for the `c`-scaled zero-buffer Volterra equation (`\label{thm:solVol}`). -/
theorem zeroBuffer_volterra_unique_of_cap (c ρ₀ : ℝ) (F_lim : Measure ℝ) {ρ₁ z₁ ρ₂ z₂ : ℝ → ℝ}
    (hρ₁_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₁ t ∧ ρ₁ t ≤ c)
    (hz₁_m : AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T))) (hz₁_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₁ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1)
    (hρ₁_eq : ∀ t ∈ Icc 0 T, ρ₁ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u)
    (hρ₂_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₂ t ∧ ρ₂ t ≤ c)
    (hz₂_m : AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T))) (hz₂_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₂ u < c then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1)
    (hρ₂_eq : ∀ t ∈ Icc 0 T, ρ₂ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z₂ u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    (∀ t ∈ Icc 0 T, ρ₁ t = ρ₂ t) ∧
      (fun u ↦ z₁ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₂ u * lam u :=
  zeroBuffer_volterra_unique_of_initLim hT hlam_meas hlam_nn hlam_int hG c
    (fun t ↦ ρ₀ * (1 - (cdf F_lim t : ℝ))) hρ₁_bd hz₁_m hz₁_env hρ₁_eq hρ₂_bd hz₂_m hz₂_env hρ₂_eq

/-- Uniqueness for the unit-capacity zero-buffer Volterra equation (`\label{thm:solVol}`). -/
theorem zeroBuffer_volterra_unique (ρ₀ : ℝ) (F_lim : Measure ℝ) {ρ₁ z₁ ρ₂ z₂ : ℝ → ℝ}
    (hρ₁_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₁ t ∧ ρ₁ t ≤ 1)
    (hz₁_m : AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T))) (hz₁_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₁ u < 1 then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1)
    (hρ₁_eq : ∀ t ∈ Icc 0 T, ρ₁ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u)
    (hρ₂_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ₂ t ∧ ρ₂ t ≤ 1)
    (hz₂_m : AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T))) (hz₂_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ₂ u < 1 then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1)
    (hρ₂_eq : ∀ t ∈ Icc 0 T, ρ₂ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z₂ u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    (∀ t ∈ Icc 0 T, ρ₁ t = ρ₂ t) ∧
      (fun u ↦ z₁ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₂ u * lam u :=
  zeroBuffer_volterra_unique_of_cap hT hlam_meas hlam_nn hlam_int hG 1 ρ₀ F_lim
    hρ₁_bd hz₁_m hz₁_env hρ₁_eq hρ₂_bd hz₂_m hz₂_env hρ₂_eq

/-- Existence of a solution `(ρ, w)` to the `c`-scaled Volterra equation (`\label{thm:solVol}`). -/
theorem zeroBuffer_volterra_exists_of_cap {c : ℝ} (hc : 0 < c) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Icc 0 c)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ}
    (hF_lim : HasDensityOnPos F_lim f) :
    ∃ ρ w : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
        ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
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
  let Ω := ℕ → (((ℕ → ℝ) × Measure ℝ) × (ℕ → ℝ))
  let P_row (n : ℕ) : Measure (((ℕ → ℝ) × Measure ℝ) × (ℕ → ℝ)) :=
    ((Measure.infinitePi (fun _ : ℕ ↦ F_lim)).prod (Λ n).poissonLaw).prod
      (Measure.infinitePi (fun _ : ℕ ↦ G))
  let P : Measure Ω := Measure.infinitePi P_row
  let cap (n : ℕ) : ℕ := max 1 ⌊(n : ℝ) * c⌋₊
  let N0 (n : ℕ) (_ : Ω) : ℕ := min ⌊(n : ℝ) * ρ₀⌋₊ (cap n)
  let V0 n k (ω : Ω) := (ω n).1.1 k; let A n (ω : Ω) := (ω n).1.2; let V n i (ω : Ω) := (ω n).2 i
  have hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    refine (floor_mul_div_tendsto c hc.le).congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
    have hle : (1 : ℕ) ≤ ⌊(n : ℝ) * c⌋₊ := Nat.le_floor (by
      rw [Nat.cast_one]
      exact ((div_lt_iff₀ hc).mp (hN.trans (by exact_mod_cast (by omega : N < n)))).le)
    simp only [cap, max_eq_right hle]
  have hN0_lim : ∀ᵐ _ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n _ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ₀) := by
    refine ae_of_all P fun _ ↦ ?_
    have hmin := (floor_mul_div_tendsto ρ₀ hρ₀.1).min hcap_lim; rw [min_eq_left hρ₀.2] at hmin
    exact hmin.congr fun n ↦ by
      rcases le_total (⌊(n : ℝ) * ρ₀⌋₊ : ℝ) (cap n : ℝ) with h | h <;>
        simp [N0, Nat.cast_min, h, div_le_div_of_nonneg_right, Nat.cast_nonneg]
  have hmap {β : Type} [MeasurableSpace β] {φ : ((ℕ → ℝ) × Measure ℝ) × (ℕ → ℝ) → β}
      (hφ : Measurable φ) (n : ℕ) : P.map (fun ω ↦ φ (ω n)) = (P_row n).map φ := by
    rw [show (fun ω : Ω ↦ φ (ω n)) = φ ∘ fun ω ↦ ω n from rfl,
      ← Measure.map_map hφ (measurable_pi_apply n), Measure.infinitePi_map_eval]
  have hV0_m n k : Measurable (V0 n k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)))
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
  have hV0_p (n : ℕ) := infinitePi_coord_indep_law (P := P) F_lim (hV0_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).1.1) = (P_row n).map (Prod.fst ∘ Prod.fst) :=
      hmap (φ := Prod.fst ∘ Prod.fst) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).1.1) = _
    rw [h1, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul])
  have hInitA (n : ℕ) : IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P :=
    indepFun_comp_of_map (measurable_fst.comp (measurable_pi_apply n))
      (by rw [← Measure.map_map measurable_fst (measurable_pi_apply n),
        Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul])
      (measurable_const.prodMk measurable_fst) measurable_snd ((indepFun_prod measurable_id
        measurable_id).comp (measurable_const.prodMk measurable_id) measurable_id)
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω)) (fun ω i ↦ V n i ω) P :=
    indepFun_comp_of_map (measurable_pi_apply n)
      (Measure.infinitePi_map_eval P_row n)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd |>.comp measurable_fst)
      measurable_snd (indepFun_prod
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) measurable_id)
  have hinit_conv := tendsto_sup_empiricalSurvival_ae (fun _ ↦ measurable_const) hV0_m
    (fun n ↦ (hV0_p n).1) (fun _ ↦ indepFun_const_left _ _) (fun n k ↦ (hV0_p n).2 k)
    (fun _ hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by rw [sub_self, abs_zero]; exact hε.le⟩)
    hρ₀.1 hN0_lim
  have hsub := zeroBuffer_subseq_fluidLimit_of_cap_gen (hlam_meas.indicator measurableSet_Ioc)
    hcut_nn (fun _ _ ↦ hcut_int.integrableOn) hG hcap_lim (fun _ ↦ measurable_const)
    (fun _ _ ↦ min_le_right _ _) hV0_m hA_prm hV_m (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i)
    hInitA hInitA_V
    (continuous_const.mul (continuous_const.sub (Measure.continuous_cdf_of_noAtoms F_lim)))
    hinit_conv hT
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hsub.exists
  obtain ⟨_, ρ, w, _, hρ_cont, hw_m, hw_mem, _, _, hρ_eq, hρ_bd, hw_env⟩ := hω id strictMono_id
  refine ⟨ρ, w, hρ_cont, hw_m, hw_mem, fun t ht ↦ ?_, hρ_bd, hw_env⟩; rw [hρ_eq t ht]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [indicator_of_mem (Ioc_subset_Ioc_right ht.2 hu)]

/-- Existence of a solution `(ρ, w)` to the unit-capacity Volterra equation
(`\label{thm:solVol}`). -/
theorem zeroBuffer_volterra_exists {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Icc 0 1) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f) :
    ∃ ρ w : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
        ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) :=
  zeroBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn hlam_int hG zero_lt_one hρ₀ hF_lim

/-- Empty-start existence for the `c`-scaled Volterra equation (`\label{thm:solVol}`). -/
theorem zeroBuffer_volterra_exists_of_cap_empty {c : ℝ} (hc : 0 < c) :
    ∃ ρ w : ℝ → ℝ, ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) := by
  simpa using
    zeroBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn hlam_int hG hc ⟨le_rfl, hc.le⟩ hG

/-- Characterization of `w` and canonical selector `w_c` (`\label{thm:solVolw}`, `c`-scaled). -/
theorem zeroBuffer_volterra_char_of_cap {c ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ z : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), z t * lam t =
      if ρ t < c then lam t else ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)) ∧
      let d : ℝ → ℝ := fun t ↦ ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)
      let w_c : ℝ → ℝ := fun t ↦
        if ρ t < c then 1 else if lam t = 0 then 1 else min (d t / lam t) 1
      AEStronglyMeasurable w_c (volume.restrict (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, (if ρ t < c then (1 : ℝ) else 0) ≤ w_c t ∧ w_c t ≤ 1) ∧
        (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
          ∫ u in Ioc 0 t, w_c u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (fun u ↦ w_c u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z u * lam u := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
  have hz_01 := ae_zero_one_of_env hz_env
  have hzl_int := integrableOn_mul_lam hlam_meas hlam_nn hlam_int hz_m hz_01
  have hconv_int := integrableOn_conv_Ioc hT hzl_int (hG.integrableOn_Ioc T)
  let d : ℝ → ℝ := fun t ↦ ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)
  let derivFn : ℝ → ℝ := fun s ↦ z s * lam s - d s
  let K : ℝ → ℝ := fun t ↦ ρ₀ + ∫ s in Ioc 0 t, derivFn s
  have hρ_K (t : ℝ) (ht : t ∈ Icc 0 T) : ρ t = K t := by
    have hzl_sub := hzl_int.mono_set (Ioc_subset_Ioc_right ht.2)
    have hf_sub := ((hF_lim.integrableOn_Ioc T).mono_set (Ioc_subset_Ioc_right ht.2)).const_mul ρ₀
    have hconv_sub := hconv_int.mono_set (Ioc_subset_Ioc_right ht.2)
    have hsum : IntegrableOn (fun s ↦ ρ₀ * f s + ∫ u in Ioc 0 s, z u * lam u * g (s - u))
        (Ioc 0 t) volume := hf_sub.add hconv_sub
    have hF_eq : ρ₀ * (1 - (cdf F_lim t : ℝ)) = ρ₀ - ∫ s in Ioc 0 t, ρ₀ * f s := by
      rw [hF_lim.survival_eq_one_sub_integral ht.1, mul_sub, mul_one, integral_const_mul]
    have hG_eq : (∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) =
        ∫ u in Ioc 0 t, (z u * lam u) * (1 - (cdf G (t - u) : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hderiv_eq : ∫ s in Ioc 0 t, derivFn s = (∫ s in Ioc 0 t, z s * lam s) -
        ((∫ s in Ioc 0 t, ρ₀ * f s) + ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, z u * lam u * g (s - u)) := by
      change ∫ s in Ioc 0 t, z s * lam s - (ρ₀ * f s + ∫ u in Ioc 0 s, z u * lam u * g (s - u)) = _
      rw [integral_sub hzl_sub hsum, integral_add hf_sub hconv_sub]
    rw [hρ_eq t ht, hF_eq, hG_eq, integral_survival_eq_sub_kernel hG hzl_int ht,
      integral_Ioc_mul_kernelIntegral_eq hzl_int (hG.integrableOn_Ioc T) ht]
    dsimp only [K]; rw [hderiv_eq]; ring
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt K (derivFn t) t :=
    (ae_hasDerivAt_integral_Ioc hT
      (hzl_int.sub (((hF_lim.integrableOn_Ioc T).const_mul ρ₀).add hconv_int))).mono
        fun _ ht ↦ ht.const_add ρ₀
  have hle_max := ae_deriv_eq_zero_of_leOn (fun t ht ↦ hρ_K t ht ▸ (hρ_bd t ht).2) hderiv
  have hle_max_Icc : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c → z t * lam t = d t := by
    rw [← restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hle_max, ae_restrict_mem measurableSet_Ioo] with t ht htI hρc
    exact sub_eq_zero.mp (ht (by rw [← hρ_K t ⟨htI.1.le, htI.2.le⟩, hρc]))
  have hchar : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), z t * lam t = if ρ t < c then lam t else d t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz_env, hle_max_Icc] with t ht hzt htc
    by_cases hlt : ρ t < c
    · simp only [hlt, ↓reduceIte] at hzt ⊢; rw [le_antisymm hzt.2 hzt.1, one_mul]
    · simp [hlt, htc (le_antisymm (hρ_bd t ht).2 (not_lt.mp hlt))]
  let w_c t := if ρ t < c then 1 else if lam t = 0 then 1 else min (d t / lam t) 1
  have hwc_lam : (fun u ↦ w_c u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z u * lam u := by
    filter_upwards [hchar, hz_01] with t ht h01; dsimp only [w_c]
    by_cases hlt : ρ t < c
    · simp [hlt, ht]
    · simp only [hlt, ↓reduceIte] at ht ⊢
      by_cases hlam0 : lam t = 0; · simp [hlam0]
      · have hle1 : d t / lam t ≤ 1 := by
          rw [← ht]; exact (div_le_one (lt_of_le_of_ne (hlam_nn t) (Ne.symm hlam0))).mpr
            (mul_le_of_le_one_left (hlam_nn t) h01.2)
        simp only [hlam0, ↓reduceIte]; rw [min_eq_left hle1, div_mul_cancel₀ _ hlam0, ht]
  have hd_nn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ d t :=
    add_nonneg (mul_nonneg hρ₀ (hF_lim.1 t)) (setIntegral_nonneg_of_ae_restrict
      ((ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hz_01).mono fun u hu ↦
          mul_nonneg (mul_nonneg hu.1 (hlam_nn u)) (hG.1 _)))
  refine ⟨hchar, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, hwc_lam⟩
  · have hρ_aesm : AEStronglyMeasurable ρ (volume.restrict (Icc 0 T)) :=
      (continuousOn_sol_of_volterra hT hlam_meas hlam_nn hlam_int hG
        (continuous_const.mul (continuous_const.sub (Measure.continuous_cdf_of_noAtoms F_lim)))
        hz_m hz_01 hρ_eq).aestronglyMeasurable measurableSet_Icc
    have hd_aesm : AEStronglyMeasurable d (volume.restrict (Icc 0 T)) :=
      (hF_lim.2.1.const_mul ρ₀).aestronglyMeasurable.add
        (by rw [← restrict_Ioc_eq_restrict_Icc]; exact hconv_int.aestronglyMeasurable)
    have hw_m : Measurable (fun t ↦ if hρ_aesm.mk ρ t < c then (1 : ℝ) else
        if lam t = 0 then 1 else min (hd_aesm.mk d t / lam t) 1) :=
      Measurable.ite (measurableSet_lt hρ_aesm.stronglyMeasurable_mk.measurable measurable_const)
        measurable_const (Measurable.ite (measurableSet_eq_fun hlam_meas measurable_const)
          measurable_const ((hd_aesm.stronglyMeasurable_mk.measurable.div hlam_meas).min
            measurable_const))
    refine hw_m.aestronglyMeasurable.congr ?_
    filter_upwards [hρ_aesm.ae_eq_mk, hd_aesm.ae_eq_mk] with t htρ htd
    change (if hρ_aesm.mk ρ t < c then (1 : ℝ) else
      if lam t = 0 then 1 else min (hd_aesm.mk d t / lam t) 1) = w_c t; rw [← htρ, ← htd]
  · dsimp only [w_c]; split_ifs with hlt hlam0
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_min (div_nonneg (hd_nn t ht) (hlam_nn t)) zero_le_one, min_le_right _ _⟩
  · rw [hρ_eq t ht]; congr 1
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hwc_lam).mono fun u hu ↦ ?_)
    dsimp only at hu ⊢; rw [mul_right_comm (w_c u), hu]; ring

/-- Characterization of `w` and canonical selector for unit capacity `c = 1`
(`\label{thm:solVolw}`). -/
theorem zeroBuffer_volterra_char {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ z : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), z t * lam t =
      if ρ t < 1 then lam t else ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)) ∧
      let d : ℝ → ℝ := fun t ↦ ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)
      let w_c : ℝ → ℝ := fun t ↦
        if ρ t < 1 then 1 else if lam t = 0 then 1 else min (d t / lam t) 1
      AEStronglyMeasurable w_c (volume.restrict (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, (if ρ t < 1 then (1 : ℝ) else 0) ≤ w_c t ∧ w_c t ≤ 1) ∧
        (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
          ∫ u in Ioc 0 t, w_c u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
        (fun u ↦ w_c u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z u * lam u :=
  zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn hlam_int hG hρ₀ hF_lim hρ_bd hz_m hz_env
    hρ_eq

end Deterministic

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

variable {c : ℝ} {cap : ℕ → ℕ}
  (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
  {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n)) (hN0_le : ∀ n ω, N0 n ω ≤ cap n)
  {V0 : ℕ → ℕ → Ω → ℝ} (hV0_meas : ∀ n k, Measurable (V0 n k))
  (hInitA : ∀ n, IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P)
  (hInitA_V : ∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω)) (fun ω i ↦ V n i ω) P)
  {initLim : ℝ → ℝ} (hinit_cont : Continuous initLim)
  (hinit_conv : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
    |(1 / (n : ℝ)) * ∑ k ∈ Finset.range (N0 n ω), (if t < V0 n k ω then (1 : ℝ) else 0) -
      initLim t| ≤ ε) {T : ℝ} (hT : 0 ≤ T)
include hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT

/-- Full-sequence almost-sure uniform convergence of `barN^n` and weak `L^1[0, T]` convergence of
`H^n * lam` to a given Volterra solution `(ρ, w)`. -/
theorem zeroBuffer_fluidLimit_of_cap_initLim {ρ w : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = initLim t +
      ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (zeroBufferCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
          (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
      ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
        (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
        Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
          ((if zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
              (fun i ↦ V n i ω) u < cap n then (1 : ℝ) else 0) * lam u))
          atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u))) := by
  have hsub := zeroBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hcap_lim
    hN0_meas hN0_le hV0_meas hA_prm hV_meas hV_indep hV_law hInitA hInitA_V hinit_cont
    hinit_conv hT
  have hlam_Icc : IntegrableOn lam (Icc 0 T) volume := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hlam_int T hT
  filter_upwards [hsub] with ω hω
  let L n u := zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω) (fun i ↦ V n i ω) u
  refine ⟨?_, ?_⟩
  · by_contra hnot; rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot; obtain ⟨m, hm_s, hm_b⟩ := strictMono_extraction hfreq
    obtain ⟨φ, ρ_ω, w_ω, _, _, hwω_m, _, hb_s, _, hρω_eq, hρω_bd, hwω_env⟩ := hω m hm_s
    have hρ_u := (zeroBuffer_volterra_unique_of_initLim hT hlam_meas hlam_nn (hlam_int T hT) hG c
      initLim hρω_bd hwω_m.aestronglyMeasurable hwω_env hρω_eq hρ_bd hw_m hw_env hρ_eq).1
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
      (hb_s.congr_right fun t ht ↦ hρ_u t ht)) ε hε)
    obtain ⟨t, ht, hd⟩ := hm_b (φ K); exact (hK K le_rfl t ht).not_ge hd
  · intro φ_t hφ_m ⟨M, hM⟩; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨m, hm_s, hm_b⟩ := strictMono_extraction (frequently_atTop.mpr hfreq)
    obtain ⟨φ, ρ_ω, w_ω, _, _, hwω_m, _, _, hw_s, hρω_eq, hρω_bd, hwω_env⟩ := hω m hm_s
    have hw_u := (zeroBuffer_volterra_unique_of_initLim hT hlam_meas hlam_nn (hlam_int T hT) hG c
      initLim hρω_bd hwω_m.aestronglyMeasurable hwω_env hρω_eq hρ_bd hw_m hw_env hρ_eq).2
    let ψ u := φ_t u * lam u
    have hlim_sub := hw_s ψ ((hlam_Icc.const_mul (max M 0)).mono'
      (hφ_m.mul hlam_meas.aestronglyMeasurable) (hM.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam_nn u)]
        exact mul_le_mul_of_nonneg_right (hu.trans (le_max_left _ _)) (hlam_nn u)))
    have heq_l (k : ℕ) : (∫ u in Icc 0 T, ψ u *
        (if L (m (φ k)) u < cap (m (φ k)) then (1 : ℝ) else 0)) = ∫ u in Icc 0 T, φ_t u *
          ((if L (m (φ k)) u < cap (m (φ k)) then (1 : ℝ) else 0) * lam u) :=
      setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [ψ]; ring
    have heq_r : (∫ u in Icc 0 T, ψ u * w_ω u) = ∫ u in Icc 0 T, φ_t u * (w u * lam u) :=
      integral_congr_ae (hw_u.mono fun u hu ↦ by
        dsimp only [ψ] at *; rw [mul_assoc, mul_comm (lam u) (w_ω u), hu])
    change Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
      (if L (m (φ k)) u < cap (m (φ k)) then (1 : ℝ) else 0)) atTop _ at hlim_sub
    simp_rw [heq_l] at hlim_sub; rw [heq_r] at hlim_sub
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_sub) ε hε
    exact LT.lt.not_ge (hK K le_rfl) (hm_b (φ K))

/-- Existence and full-sequence convergence for general `initLim` and `c`-scaled capacity. -/
theorem zeroBuffer_fluidLimit_of_cap_gen :
    ∃ (ρ w : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = initLim t +
        ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
                (fun i ↦ V n i ω) u < cap n then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u)))) := by
  have hsub := zeroBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hcap_lim
    hN0_meas hN0_le hV0_meas hA_prm hV_meas hV_indep hV_law hInitA hInitA_V hinit_cont
    hinit_conv hT
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω₀, hω₀⟩ := hsub.exists
  obtain ⟨_, ρ, w, _, hρ_cont, hw_m, hw_mem, _, _, hρ_eq, hρ_bd, hw_env⟩ := hω₀ id strictMono_id
  exact ⟨ρ, w, hρ_cont, hw_m, hw_mem, hρ_eq, hρ_bd, hw_env,
    zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep
      hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT
      hρ_bd hw_m.aestronglyMeasurable hw_env hρ_eq⟩

section WithSol

variable {ρ w : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
  (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
  (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = initLim t + ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u)
include hρ_bd hw_m hw_env hρ_eq

/-- Weak `L^1[0, T]` convergence of acceptance probabilities `P(N_{u-}^n < cap n) * lam u` to
`w u * lam u`. -/
theorem zeroBuffer_tendsto_acceptProb_weak_of_cap :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
          (fun i ↦ V n i ω) u < cap n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u))) := by
  have hlim := zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont
    hinit_conv hT hρ_bd hw_m hw_env hρ_eq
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
  let L n u ω :=
    zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω) (fun i ↦ V n i ω) u
  let H_tr n u ω : ℝ := if zeroBufferLeftCountIic (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
    (fun i ↦ V n i ω) T u < cap n then 1 else 0
  let F n u ω := φ₁ u * (H_tr n u ω * lam u)
  have hH_tr_m (n : ℕ) : Measurable fun q : ℝ × Ω ↦ H_tr n q.1 q.2 := Measurable.ite
    (measurableSet_lt (measurable_zeroBufferLeftCountIic_prod (cap n) (hN0_meas n) (hV0_meas n)
      (hA_prm n).measurable (hV_meas n) T) measurable_const) measurable_const measurable_const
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
  have hswap (n : ℕ) : (∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < cap n} * lam u)) =
      ∫ ω, (∫ u in Icc 0 T, F n u ω) ∂P := by
    rw [← integral_integral_swap (hF_int n)]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    have hH_ae : H_tr n u =ᵐ[P] fun ω ↦ if L n u ω < cap n then (1 : ℝ) else 0 :=
      hord.mono fun ω hω ↦ by dsimp only [H_tr, L]; simp only [zeroBufferLeftCount_eq_Iic (cap n)
        (N0 n ω) (fun j ↦ V0 n j ω) (hω n).1 (hω n).2.2 (fun i ↦ V n i ω) hT hu.2]
    have hS_m : MeasurableSet {ω | L n u ω < cap n} :=
      measurableSet_lt ((measurable_zeroBufferLeftCount_at (cap n) u).comp ((hN0_meas n).prodMk
        ((measurable_pi_iff.mpr (hV0_meas n)).prodMk
          ((hA_prm n).measurable.prodMk (measurable_pi_iff.mpr (hV_meas n)))))) measurable_const
    have hprob :
        (∫ ω, (if L n u ω < cap n then (1 : ℝ) else 0) ∂P) = P.real {ω | L n u ω < cap n} := by
      rw [show (fun ω ↦ if L n u ω < cap n then (1 : ℝ) else 0) =
          {ω | L n u ω < cap n}.indicator (fun _ ↦ (1 : ℝ)) by ext; simp [Set.indicator_apply],
        integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
    have hmul : (∫ ω, F n u ω ∂P) = (φ₁ u * lam u) * ∫ ω, H_tr n u ω ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only [F]; ring)
    rw [hmul, integral_congr_ae hH_ae, hprob, hφu]; ring
  change Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < cap n} * lam u)) atTop _
  simp_rw [hswap]
  refine (tendsto_integral_of_dominated_convergence (F := fun n ω ↦ ∫ u in Icc 0 T, F n u ω)
    (f := fun _ ↦ ∫ u in Icc 0 T, φ u * (w u * lam u)) (bound := fun _ ↦ M' * ∫ u in Icc 0 T, lam u)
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
    refine (hω_lim.2 φ hφ_m ⟨M, hM⟩).congr fun n ↦ integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    dsimp only [F, H_tr]; simp only [← hφu, zeroBufferLeftCount_eq_Iic (cap n) (N0 n ω)
      (fun j ↦ V0 n j ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω) hT hu.2]

/-- Locally uniform convergence of `P(N_{t-}^n < cap n) → 1` on compact subsets of
`{t ∈ [0, T] | ρ t < c}` for `c`-scaled capacity. -/
theorem zeroBuffer_tendsto_acceptProb_locallyUniform_of_cap {ρ₀ : ℝ}
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ₀))
    (hinit0 : initLim 0 = ρ₀) {K : Set ℝ} (hK_cpct : IsCompact K)
    (hK_sub : K ⊆ {t ∈ Icc 0 T | ρ t < c}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | zeroBufferLeftCount (cap n) (N0 n ω)
      (fun j ↦ V0 n j ω) (A n ω) (fun i ↦ V n i ω) t < cap n}) (fun _ ↦ 1) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne; · exact tendstoUniformlyOn_empty
  have hρ_cont := continuousOn_sol_of_volterra hT hlam_meas hlam_nn (hlam_int T hT) hG hinit_cont
    hw_m (ae_zero_one_of_env hw_env) hρ_eq
  obtain ⟨t₀, ht₀, ht₀_min⟩ := hK_cpct.exists_isMinOn hK_ne
    ((continuousOn_const.sub hρ_cont).mono (fun _ h ↦ (hK_sub h).1))
  let ε_K := c - ρ t₀; have hε_K : 0 < ε_K := sub_pos.mpr (hK_sub ht₀).2
  have hρ0 : ρ 0 = ρ₀ := by simpa [hinit0] using hρ_eq 0 ⟨le_rfl, hT⟩
  have hlim := zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT
    hρ_bd hw_m hw_env hρ_eq
  let L n u ω :=
    zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω) (fun i ↦ V n i ω) u
  let G_ev (n : ℕ) : Set Ω := {ω | (∀ k, ((A k ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ S ≥ 0, A k ω (Ioc 0 S) < ∞)) ∧ ∀ m ≥ n,
        (∀ s ∈ Icc 0 T, |(zeroBufferCount (cap m) (N0 m ω) (fun j ↦ V0 m j ω) (A m ω)
          (fun i ↦ V m i ω) s : ℝ) / (m : ℝ) - ρ s| < ε_K / 3) ∧
        |(N0 m ω : ℝ) / (m : ℝ) - ρ₀| < ε_K / 3}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ n, G_ev n := by
    filter_upwards [isOrderly_of_prm hlam_nn hlam_int hA_prm, hlim, hN0_lim] with ω hord hlim hN0
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hlim.1)
      (ε_K / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hN0) (ε_K / 3) (by positivity)
    refine mem_iUnion.mpr ⟨max N₁ N₂, fun k ↦ ⟨(hord k).1, (hord k).2.2⟩, fun m hm ↦ ⟨fun s hs ↦ ?_,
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
        ⟨hω.1, fun m hm ↦ hω.2 m (hab.trans hm)⟩)
  have hsub_ev : ∀ᶠ n in atTop, ∀ t ∈ K, G_ev n ⊆ {ω | L n t ω < cap n} := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hcap_lim) (ε_K / 3) (by positivity))] with
        n hn1 hn_cap t ht ω hω
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht_mem := (hK_sub ht).1
    have hcap_gt : c - ε_K / 3 < (cap n : ℝ) / (n : ℝ) := by have := (abs_lt.mp hn_cap).1; linarith
    have hgap : ε_K ≤ c - ρ t := ht₀_min ht
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · have h0_le : L n 0 ω ≤ N0 n ω := by
        dsimp only [L]; rw [zeroBufferLeftCount_def, max_self, Ioc_self, measureReal_empty,
          Nat.floor_zero, Finset.range_zero, Finset.sum_empty, add_zero]
        exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> norm_num).trans (by simp)
      have hN0_lt : (N0 n ω : ℝ) / (n : ℝ) < (cap n : ℝ) / (n : ℝ) := by
        have := (abs_lt.mp (hω.2 n le_rfl).2).2; linarith
      exact h0_le.trans_lt (by exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hN0_lt)
    · have hs1 : ∀ᶠ s in 𝓝[<] t, s ∈ Icc 0 T := Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos)
        fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_mem.2⟩
      have hs2 : ∀ᶠ s in 𝓝[<] t, ρ s < ρ t + ε_K / 3 :=
        ((hρ_cont.continuousWithinAt ht_mem).mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.mpr hs1))) (Iio_mem_nhds (by linarith))
      obtain ⟨s, ⟨hs_mem, hρs⟩, hcnt_eq⟩ := ((hs1.and hs2).and (zeroBufferLeftCount_eventuallyEq
        (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (hω.1 n).1 (hω.1 n).2 (fun i ↦ V n i ω)
        ht_pos).1).exists
      have hbar := (abs_lt.mp ((hω.2 n le_rfl).1 s hs_mem)).2
      have hlt_real : (L n t ω : ℝ) / (n : ℝ) < (cap n : ℝ) / (n : ℝ) := by
        dsimp only [L]; rw [← hcnt_eq]; linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hlt_real
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hsub_ev, eventually_atTop.mpr ((Metric.tendsto_atTop.mp hG_tend) ε hε)] with
      n hn_sub hn_prob t ht
  have hle := measureReal_mono (hn_sub t ht) (measure_ne_top P _)
  have hle1 : P.real {ω | L n t ω < cap n} ≤ 1 := measureReal_le_one; have hd := abs_lt.mp hn_prob
  change dist (1 : ℝ) (P.real {ω | L n t ω < cap n}) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith

private lemma zeroBuffer_tendsto_admitted_blocked_ae_of_cap :
    ∀ᵐ ω ∂P,
      TendstoUniformlyOn
        (fun n t ↦ (zeroBufferAdmitted (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
          (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
        (fun t ↦ ∫ u in Ioc 0 t, w u * lam u) atTop (Icc 0 T) ∧
      TendstoUniformlyOn
        (fun n t ↦ (zeroBufferBlocked (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
          (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
        (fun t ↦ ∫ u in Ioc 0 t, (1 - w u) * lam u) atTop (Icc 0 T) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hmart := zeroBuffer_compensated_tendsto_zero_ae hlam_meas hlam_nn hlam_int (G := G)
    (cap := cap) hN0_meas hV0_meas hA_prm hV_meas hV_indep hV_law hInitA hInitA_V hT
  have hlim := zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT
    hρ_bd hw_m hw_env hρ_eq
  have h1w_01 : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ 1 - w u ∧ 1 - w u ≤ 1 :=
    (ae_zero_one_of_env hw_env).mono fun _ hu ↦ ⟨by linarith, by linarith⟩
  have h1w_int : IntegrableOn (fun u ↦ (1 - w u) * lam u) (Ioc 0 T) volume := integrableOn_mul_lam
    hlam_meas hlam_nn (hlam_int T hT) (aestronglyMeasurable_const.sub hw_m) h1w_01
  have hΛ_uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_integral_Ioc hT (hlam_int T hT))
  filter_upwards [hmart.1, hmart.2.2, hlim, isOrderly_of_prm hlam_nn hlam_int hA_prm] with
      ω hω_adm hω_m hω_lim hω_ord
  let H n u : ℝ := if zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
    (fun i ↦ V n i ω) u < cap n then 1 else 0
  let F n t := ∫ u in Ioc 0 t, (1 - H n u) * lam u; let G_lim t := ∫ u in Ioc 0 t, (1 - w u) * lam u
  have hH_m (n : ℕ) : Measurable (H n) := Measurable.ite (measurableSet_lt
    (measurable_zeroBufferLeftCount_time (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (hω_ord n).1
      (hω_ord n).2.2 (fun i ↦ V n i ω)) measurable_const) measurable_const measurable_const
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
      have hle_lam : ∫ u in Ioc (s (j - 1)) (s j), (1 - w u) * lam u ≤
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
          (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u))) :=
        hω_lim.2 φ (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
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
      rw [hint_ind w h1w_int] at hweak; simp_rw [hint_ind (H _) (h1H_int _)] at hweak
      have hF_lim : Tendsto (fun n ↦ F n (s j)) atTop (𝓝 (G_lim (s j))) := by
        simpa only [sub_sub_cancel] using (tendsto_const_nhds.sub hweak :
          Tendsto (fun n ↦ (∫ u in Ioc 0 (s j), lam u) -
            ((∫ u in Ioc 0 (s j), lam u) - F n (s j))) atTop (𝓝 _))
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (hF_lim.sub_const (G_lim (s j))).abs
  have hcomp_adm : TendstoUniformlyOn
      (fun n t ↦ (∫ u in Ioc 0 t, H n u * lam u) - ∫ u in Ioc 0 t, w u * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hcomp ⊢
    intro ε hε; filter_upwards [hcomp ε hε] with n hn t ht
    have hF_eq : (∫ u in Ioc 0 t, H n u * lam u) = (∫ u in Ioc 0 t, lam u) - F n t := by
      rw [← integral_sub ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2))
        ((h1H_int n).mono_set (Ioc_subset_Ioc_right ht.2))]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hG_eq : (∫ u in Ioc 0 t, w u * lam u) = (∫ u in Ioc 0 t, lam u) - G_lim t := by
      rw [← integral_sub ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2))
        (h1w_int.mono_set (Ioc_subset_Ioc_right ht.2))]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have ht' := hn t ht; rw [Real.dist_eq, zero_sub, abs_neg] at ht' ⊢
    rw [hF_eq, hG_eq, show (∫ u in Ioc 0 t, lam u) - F n t -
        ((∫ u in Ioc 0 t, lam u) - G_lim t) = -(F n t - G_lim t) by ring, abs_neg]
    exact ht'
  have hsum_adm := hω_adm.add hcomp_adm; have hsum_blk := hω_m.add hcomp
  rw [Metric.tendstoUniformlyOn_iff] at hsum_adm hsum_blk
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [hsum_adm ε hε] with n hn t ht
    have ht' := hn t ht; rw [Real.dist_eq] at ht' ⊢; dsimp only [Pi.add_apply, H] at ht'
    rwa [zero_add, zero_sub, abs_neg, sub_add_sub_cancel, abs_sub_comm] at ht'
  · filter_upwards [hsum_blk ε hε] with n hn t ht
    have ht' := hn t ht; rw [Real.dist_eq] at ht' ⊢; dsimp only [Pi.add_apply, F, G_lim, H] at ht'
    rwa [zero_add, zero_sub, abs_neg, sub_add_sub_cancel, abs_sub_comm] at ht'

/-- Almost-sure uniform convergence of scaled cumulative admitted arrivals `B_t^n / n` on `[0, T]`
for `c`-scaled capacity. -/
theorem zeroBuffer_tendsto_admitted_ae_of_cap :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (zeroBufferAdmitted (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
        (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, w u * lam u) atTop (Icc 0 T) :=
  (zeroBuffer_tendsto_admitted_blocked_ae_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT
    hρ_bd hw_m hw_env hρ_eq).mono fun _ h ↦ h.1

/-- Almost-sure uniform convergence of scaled cumulative blocked arrivals `L_t^n / n` on `[0, T]`
for `c`-scaled capacity. -/
theorem zeroBuffer_tendsto_blocked_ae_of_cap :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (zeroBufferBlocked (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
        (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, (1 - w u) * lam u) atTop (Icc 0 T) :=
  (zeroBuffer_tendsto_admitted_blocked_ae_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hinit_cont hinit_conv hT
    hρ_bd hw_m hw_env hρ_eq).mono fun _ h ↦ h.2

end WithSol

end GenInitLim

section Asm33

variable {ρ₀ : ℝ} {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
  (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ₀))
  {V0 : ℕ → ℕ → Ω → ℝ} (hV0_meas : ∀ n k, Measurable (V0 n k))
  (hV0_indep : ∀ n, iIndepFun (V0 n) P) (hNV0_indep : ∀ n, IndepFun (N0 n) (fun ω k ↦ V0 n k ω) P)
  {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
  (hV0_law : ∀ n k, HasLaw (V0 n k) (F_meas n) P)
  {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
  (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
  (hInitA : ∀ n, IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0 n k ω)) (A n) P)
  (hInitA_V : ∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0 n k ω), A n ω)) (fun ω i ↦ V n i ω) P)
  {T : ℝ} (hT : 0 ≤ T)
include hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hInitA hInitA_V hT

/-- Full-sequence fluid limit for the `c`-scaled zero-buffer system. -/
theorem zeroBuffer_fluidLimit_of_cap {c : ℝ} (hc : 0 < c) {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hρ₀ : ρ₀ ∈ Icc 0 c) (hN0_le : ∀ n ω, N0 n ω ≤ cap n) :
    ∃ (ρ w : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
        ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), w t * lam t =
        if ρ t < c then lam t else ρ₀ * f t + ∫ u in Ioc 0 t, w u * lam u * g (t - u)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if zeroBufferLeftCount (cap n) (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
                (fun i ↦ V n i ω) u < cap n then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u)))) := by
  have hi := asm33_init hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hρ₀.1
  obtain ⟨ρ, w, hρ_cont, hw_m, hw_mem, hρ_eq, hρ_bd, hw_env⟩ :=
    zeroBuffer_volterra_exists_of_cap hT hlam_meas hlam_nn (hlam_int T hT) hG hc hρ₀ hF_lim
  exact ⟨ρ, w, hρ_cont, hw_m, hw_mem, hρ_eq, hρ_bd, hw_env,
    (zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn (hlam_int T hT) hG hρ₀.1 hF_lim hρ_bd
      hw_m.aestronglyMeasurable hw_env hρ_eq).1,
    zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep
      hV_law hcap_lim hN0_meas hN0_le hV0_meas hInitA hInitA_V hi.1 hi.2.2 hT hρ_bd
      hw_m.aestronglyMeasurable hw_env hρ_eq⟩

/-- Full-sequence fluid limit for the unit-capacity zero-buffer system. -/
theorem zeroBuffer_fluidLimit (hρ₀ : ρ₀ ∈ Icc 0 1) (hN0_le : ∀ n ω, N0 n ω ≤ n) :
    ∃ (ρ w : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
        ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), w t * lam t =
        if ρ t < 1 then lam t else ρ₀ * f t + ∫ u in Ioc 0 t, w u * lam u * g (t - u)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferCount n (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
        ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
          (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
          Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
            ((if zeroBufferLeftCount n (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
                (fun i ↦ V n i ω) u < n then (1 : ℝ) else 0) * lam u))
            atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u)))) :=
  zeroBuffer_fluidLimit_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep hV_law
    hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hInitA hInitA_V hT
    zero_lt_one div_self_tendsto_one hρ₀ hN0_le

section Asm33Cor

variable (hρ₀ : ρ₀ ∈ Icc 0 1) (hN0_le : ∀ n ω, N0 n ω ≤ n) {ρ w : ℝ → ℝ}
  (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1)
  (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
  (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
    ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u)
include hρ₀ hN0_le hρ_bd hw_m hw_env hρ_eq

/-- Weak `L^1[0, T]` convergence of acceptance probabilities in the unit-capacity zero-buffer
system. -/
theorem zeroBuffer_tendsto_acceptProb_weak :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | zeroBufferLeftCount n (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
          (fun i ↦ V n i ω) u < n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u))) :=
  have hi := asm33_init hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hρ₀.1
  zeroBuffer_tendsto_acceptProb_weak_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law div_self_tendsto_one hN0_meas hN0_le hV0_meas hInitA hInitA_V
    hi.1 hi.2.2 hT hρ_bd hw_m hw_env hρ_eq

/-- Locally uniform convergence of acceptance probabilities `P(N_{t-}^n < n) → 1` on compact
subsets of `{t ∈ [0, T] | ρ t < 1}`. -/
theorem zeroBuffer_tendsto_acceptProb_locallyUniform
    {K : Set ℝ} (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | ρ t < 1}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | zeroBufferLeftCount n (N0 n ω) (fun j ↦ V0 n j ω)
      (A n ω) (fun i ↦ V n i ω) t < n}) (fun _ ↦ 1) atTop K :=
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
  have hi := asm33_init hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hρ₀.1
  zeroBuffer_tendsto_acceptProb_locallyUniform_of_cap hlam_meas hlam_nn hlam_int hG hA_prm
    hV_meas hV_indep hV_law div_self_tendsto_one hN0_meas hN0_le hV0_meas hInitA
    hInitA_V hi.1 hi.2.2 hT hρ_bd hw_m hw_env hρ_eq hN0_lim (by simp [hF_lim.survival_zero])
    hK_cpct hK_sub

/-- Almost-sure uniform convergence of scaled cumulative blocked arrivals `L_t^n / n` on `[0, T]`
in the unit-capacity zero-buffer system. -/
theorem zeroBuffer_tendsto_blocked_ae :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (zeroBufferBlocked n (N0 n ω) (fun j ↦ V0 n j ω) (A n ω)
        (fun i ↦ V n i ω) t : ℝ) / (n : ℝ))
      (fun t ↦ ∫ u in Ioc 0 t, (1 - w u) * lam u) atTop (Icc 0 T) :=
  have hi := asm33_init hN0_meas hN0_lim hV0_meas hV0_indep hNV0_indep hV0_law hF_lim hF_unif hρ₀.1
  zeroBuffer_tendsto_blocked_ae_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep
    hV_law div_self_tendsto_one hN0_meas hN0_le hV0_meas hInitA hInitA_V
    hi.1 hi.2.2 hT hρ_bd hw_m hw_env hρ_eq

end Asm33Cor

end Asm33

/-- Almost-sure uniform convergence of scaled cumulative departures `D_t^n / n` on `[0, T]` for
the empty-start `c`-scaled zero-buffer system, together with the survival-kernel identity
`D t = ∫ u in Ioc 0 t, w u * cdf G (t - u) * lam u` and continuity of `D`. -/
theorem zeroBuffer_tendsto_departed_ae_of_cap_empty {c : ℝ} {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P) {T : ℝ} (hT : 0 ≤ T)
    {ρ w : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    let d : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, w u * g (t - u) * lam u
    let D : ℝ → ℝ := fun t ↦ ∫ v in Ioc 0 t, d v
    (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, w u * (cdf G (t - u) : ℝ) * lam u) ∧
      ContinuousOn D (Icc 0 T) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (zeroBufferDeparted (cap n) 0 (fun _ ↦ 0) (A n ω)
          (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) D atTop (Icc 0 T) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hw_01 := ae_zero_one_of_env hw_env
  have hwl_int : IntegrableOn (fun u ↦ w u * lam u) (Ioc 0 T) volume :=
    integrableOn_mul_lam hlam_meas hlam_nn (hlam_int T hT) hw_m hw_01
  let d : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, w u * g (t - u) * lam u
  let D : ℝ → ℝ := fun t ↦ ∫ v in Ioc 0 t, d v
  have hd_eq : d = fun t ↦ ∫ u in Ioc 0 t, (w u * lam u) * g (t - u) := by
    ext t; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hD_cdf (t : ℝ) (ht : t ∈ Icc 0 T) :
      D t = ∫ u in Ioc 0 t, w u * (cdf G (t - u) : ℝ) * lam u := by
    dsimp only [D]
    rw [hd_eq, ← integral_Ioc_mul_kernelIntegral_eq hwl_int (hG.integrableOn_Ioc T) ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]; ring
  have hD_cont : ContinuousOn D (Icc 0 T) := by
    have hd_int : IntegrableOn d (Ioc 0 T) volume := by
      rw [hd_eq]; exact integrableOn_conv_Ioc hT hwl_int (hG.integrableOn_Ioc T)
    exact continuousOn_integral_Ioc hT hd_int
  have hD_sub (t : ℝ) (ht : t ∈ Icc 0 T) : D t = (∫ u in Ioc 0 t, w u * lam u) - ρ t := by
    have h1 : ρ t = ∫ u in Ioc 0 t, (w u * lam u) * (1 - (cdf G (t - u) : ℝ)) := by
      rw [hρ_eq t ht]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [h1, integral_survival_eq_sub_kernel hG hwl_int ht]
    have h2 : ∫ u in Ioc 0 t, (w u * lam u) * ∫ x in Ioc 0 (t - u), g x = D t := by
      rw [hD_cdf t ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]; ring
    linarith
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)), A n ω)) (fun ω i ↦ V n i ω) P := by
    simpa [Function.comp_def] using (hAV_indep n).comp (Measurable.prodMk
      (measurable_const : Measurable fun _ : Measure ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
      measurable_id) measurable_id
  have hinit_conv : ∀ᵐ _ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range 0, (if _t < (0 : ℝ) then (1 : ℝ) else 0) - 0| ≤ ε :=
    ae_of_all _ fun _ ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  have hρ_eq' : ∀ t ∈ Icc 0 T,
      ρ t = (0 : ℝ) + ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u := fun t ht ↦ by
    simpa using hρ_eq t ht
  have hlim := zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) (fun _ ↦ indepFun_const_left _ _) hInitA_V continuous_const
    hinit_conv hT hρ_bd hw_m hw_env hρ_eq'
  have hadm := zeroBuffer_tendsto_admitted_ae_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) (fun _ ↦ indepFun_const_left _ _) hInitA_V continuous_const
    hinit_conv hT hρ_bd hw_m hw_env hρ_eq'
  refine ⟨hD_cdf, hD_cont, ?_⟩
  filter_upwards [hlim, hadm, isOrderly_of_prm hlam_nn hlam_int hA_prm] with ω hω_lim hω_adm hω_ord
  have hsub := hω_adm.sub hω_lim.1
  refine (hsub.congr (Eventually.of_forall fun n t ht ↦ ?_)).congr_right fun t ht ↦
    (hD_sub t ht).symm
  have hbal := (zeroBufferCount_eq_init_add_admitted_sub (cap n) 0 (fun _ ↦ 0) (A n ω)
    (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω) ht.1).1
  have hdep_eq : zeroBufferDeparted (cap n) 0 (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t =
      zeroBufferDepartedNew (cap n) 0 (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t := by
    simp [zeroBufferDeparted_def]
  rw [hdep_eq]; simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hbal
  simp only [Pi.sub_apply]; rw [← sub_div, hbal]; ring

/-- Empty-start full-sequence fluid limit for the `c`-scaled zero-buffer system, including
scaled cumulative departure convergence to `D t = ∫_0^t d u`. -/
theorem zeroBuffer_fluidLimit_of_cap_empty {c : ℝ} (hc : 0 < c) {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (ρ w : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), w t * lam t =
        if ρ t < c then lam t else ∫ u in Ioc 0 t, w u * lam u * g (t - u)) ∧
      let d : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, w u * g (t - u) * lam u
      let D : ℝ → ℝ := fun t ↦ ∫ v in Ioc 0 t, d v
      (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, w u * (cdf G (t - u) : ℝ) * lam u) ∧
        ContinuousOn D (Icc 0 T) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
            (fun n t ↦ (zeroBufferCount (cap n) 0 (fun _ ↦ 0) (A n ω)
              (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
          TendstoUniformlyOn
            (fun n t ↦ (zeroBufferDeparted (cap n) 0 (fun _ ↦ 0) (A n ω)
              (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) D atTop (Icc 0 T) ∧
          ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
            (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
            Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
              ((if zeroBufferLeftCount (cap n) 0 (fun _ ↦ 0) (A n ω)
                  (fun i ↦ V n i ω) u < cap n then (1 : ℝ) else 0) * lam u))
              atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u)))) := by
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)), A n ω)) (fun ω i ↦ V n i ω) P := by
    simpa [Function.comp_def] using (hAV_indep n).comp (Measurable.prodMk
      (measurable_const : Measurable fun _ : Measure ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
      measurable_id) measurable_id
  have hinit_conv : ∀ᵐ _ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range 0, (if _t < (0 : ℝ) then (1 : ℝ) else 0) - 0| ≤ ε :=
    ae_of_all _ fun _ ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  obtain ⟨ρ, w, hρ_cont, hw_m, hw_mem, hρ_eq, hρ_bd, hw_env⟩ :=
    zeroBuffer_volterra_exists_of_cap_empty hT hlam_meas hlam_nn (hlam_int T hT) hG hc
  have hρ_eq' : ∀ t ∈ Icc 0 T, ρ t = (0 : ℝ) * (1 - (cdf G t : ℝ)) +
      ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u := by simpa using hρ_eq
  have hchar := (zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn (hlam_int T hT) hG le_rfl
    hG hρ_bd hw_m.aestronglyMeasurable hw_env hρ_eq').1
  simp only [zero_mul, zero_add] at hchar
  have hlim := zeroBuffer_fluidLimit_of_cap_initLim hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) (fun _ ↦ indepFun_const_left _ _) hInitA_V continuous_const
    hinit_conv hT hρ_bd hw_m.aestronglyMeasurable hw_env (by simpa using hρ_eq)
  have hdep := zeroBuffer_tendsto_departed_ae_of_cap_empty hlam_meas hlam_nn hlam_int hG hA_prm
    hV_meas hV_indep hV_law hcap_lim hAV_indep hT hρ_bd hw_m.aestronglyMeasurable hw_env hρ_eq
  refine ⟨ρ, w, hρ_cont, hw_m, hw_mem, hρ_eq, hρ_bd, hw_env, hchar, hdep.1, hdep.2.1, ?_⟩
  exact (hlim.and hdep.2.2).mono fun ω ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩

/-- Empty-start full-sequence fluid limit for the unit-capacity zero-buffer system, including
scaled cumulative departure convergence to `D t = ∫_0^t d u`. -/
theorem zeroBuffer_fluidLimit_empty
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (ρ w : ℝ → ℝ), ContinuousOn ρ (Icc 0 T) ∧ Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), w t * lam t =
        if ρ t < 1 then lam t else ∫ u in Ioc 0 t, w u * lam u * g (t - u)) ∧
      let d : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, w u * g (t - u) * lam u
      let D : ℝ → ℝ := fun t ↦ ∫ v in Ioc 0 t, d v
      (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, w u * (cdf G (t - u) : ℝ) * lam u) ∧
        ContinuousOn D (Icc 0 T) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
            (fun n t ↦ (zeroBufferCount n 0 (fun _ ↦ 0) (A n ω)
              (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 T) ∧
          TendstoUniformlyOn
            (fun n t ↦ (zeroBufferDeparted n 0 (fun _ ↦ 0) (A n ω)
              (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) D atTop (Icc 0 T) ∧
          ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
            (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
            Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
              ((if zeroBufferLeftCount n 0 (fun _ ↦ 0) (A n ω)
                  (fun i ↦ V n i ω) u < n then (1 : ℝ) else 0) * lam u))
              atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u)))) :=
  zeroBuffer_fluidLimit_of_cap_empty hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep hV_law
    zero_lt_one div_self_tendsto_one hAV_indep hT

end StochasticLimits

end Papers.arxiv_2511_07650
