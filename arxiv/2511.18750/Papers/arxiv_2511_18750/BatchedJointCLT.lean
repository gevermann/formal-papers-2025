module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BatchedBanditDefs
public import Papers.arxiv_2511_18750.StabilityCLT
public import TauCeti.Probability.Distributions.Uniform.Basic

import Papers.arxiv_2511_18750.BatchedConcentration
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Joint Five-Tuple Batched CLT and Threshold Continuity Helpers (Appendix B)

This module proves the joint five-tuple central limit theorem
`tendstoInDistribution_batchedFiveTuple` for two-epoch batched bandits without dividing by
`√p₂(T)`, together with `indep_sup_of_indep_right`, `tendstoInDistribution_ite_gt`, and
`tendsto_prob_ite_perturb_ne` (`append-instab-non-norm`, `main.tex:1700-1827`) of
`arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».indep_sup_of_indep_right`: σ-algebra supremum independence.
* `Papers.«arxiv-2511.18750».tendstoInDistribution_ite_gt`: weak convergence across a
  null-boundary threshold indicator.
* `Papers.«arxiv-2511.18750».tendsto_prob_ite_perturb_ne`: vanishing perturbation disagreement
  for a threshold indicator.
* `Papers.«arxiv-2511.18750».tendstoInDistribution_batchedFiveTuple`: joint five-tuple CLT for
  `(Z_{1,0}(T), Z_{1,1}(T), p₂(T), S_{2,0}(T), S_{2,1}(T))`.

## Source correspondence

* Conditional characteristic-function factorization and Zhang et al. (2020) batched CLT
  (`main.tex:1700-1714`): `tendstoInDistribution_batchedFiveTuple`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section JointBatchedCLT

open BoundedContinuousFunction

private theorem measurable_finset_sum_wrt {Ω ι β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    (s : Finset ι) {f : ι → Ω → β} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] fun ω ↦ ∑ i ∈ s, f i ω :=
  let _ : MeasurableSpace Ω := m
  Finset.measurable_fun_sum s hf

private theorem measurable_ite_wrt {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω})
    {f g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω ↦ if p ω then f ω else g ω :=
  let _ : MeasurableSpace Ω := m
  Measurable.ite hp hf hg

private theorem measurable_const_wrt {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    (b : β) : Measurable[m] fun _ : Ω ↦ b :=
  let _ : MeasurableSpace Ω := m
  measurable_const

private theorem measurableSet_le_wrt {Ω : Type*} (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | f ω ≤ g ω} :=
  let _ : MeasurableSpace Ω := m
  measurableSet_le hf hg

private theorem measurableSet_eq_const_wrt {Ω β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : Ω → β} (hf : Measurable[m] f)
    (b : β) : MeasurableSet[m] {ω | f ω = b} :=
  let _ : MeasurableSpace Ω := m
  (measurableSet_singleton b).preimage hf

private theorem measurable_exp_I_ofReal_wrt {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] fun ω ↦ Complex.exp (Complex.I * ↑(f ω)) :=
  let _ : MeasurableSpace Ω := m
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

private theorem measurable_indicator_wrt {Ω β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [Zero β] {s : Set Ω} {f : Ω → β} (hf : Measurable[m] f)
    (hs : MeasurableSet[m] s) : Measurable[m] (s.indicator f) :=
  let _ : MeasurableSpace Ω := m
  hf.indicator hs

private theorem measurable_lincomb3_wrt {Ω : Type*} (m : MeasurableSpace Ω)
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Measurable[m] f₁) (h₂ : Measurable[m] f₂) (h₃ : Measurable[m] f₃)
    (c₁ c₂ c₃ : ℝ) : Measurable[m] fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω :=
  let _ : MeasurableSpace Ω := m
  ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)

private theorem measurable_div_sub_const_wrt {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) (c₁ c₂ c₃ c₄ : ℝ) :
    Measurable[m] fun ω ↦ c₁ * (c₂ * f ω - c₃) / c₄ :=
  let _ : MeasurableSpace Ω := m
  (((hf.const_mul c₂).sub_const c₃).const_mul c₁).div_const c₄

private theorem measurable_double_const_mul_wrt {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) (c₁ c₂ : ℝ) : Measurable[m] fun ω ↦ c₁ * (c₂ * f ω) :=
  let _ : MeasurableSpace Ω := m
  (hf.const_mul c₂).const_mul c₁

/-- If `m1` is independent of `m2 ⊔ m3` and `m2` is independent of `m3`, then `m1 ⊔ m2` is
independent of `m3`. -/
theorem indep_sup_of_indep_right {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m1 m2 m3 : MeasurableSpace Ω}
    (hm1 : m1 ≤ mΩ) (hm2 : m2 ≤ mΩ) (hm3 : m3 ≤ mΩ)
    (h123 : @Indep Ω m1 (m2 ⊔ m3) mΩ P) (h23 : @Indep Ω m2 m3 mΩ P) :
    @Indep Ω (m1 ⊔ m2) m3 mΩ P := by
  let p12 : Set (Set Ω) :=
    {s | ∃ a b, MeasurableSet[m1] a ∧ MeasurableSet[m2] b ∧ s = a ∩ b}
  let p3 : Set (Set Ω) := {s | MeasurableSet[m3] s}
  have hp12_pi : IsPiSystem p12 := by
    rintro _ ⟨a1, b1, ha1, hb1, rfl⟩ _ ⟨a2, b2, ha2, hb2, rfl⟩ _
    refine ⟨a1 ∩ a2, b1 ∩ b2, ha1.inter ha2, hb1.inter hb2, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hp3_pi : IsPiSystem p3 := fun _ hs _ ht _ ↦ hs.inter ht
  have hgen12 : m1 ⊔ m2 = MeasurableSpace.generateFrom p12 := by
    refine le_antisymm (@sup_le _ _ m1 m2 (MeasurableSpace.generateFrom p12)
      (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, @MeasurableSet.univ _ m2, by simp⟩)
      (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, @MeasurableSet.univ _ m1, hs, by simp⟩))
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ((@le_sup_left _ _ m1 m2) _ ha).inter ((@le_sup_right _ _ m1 m2) _ hb)
  refine @IndepSets.indep Ω (m1 ⊔ m2) m3 mΩ P _ p12 p3 (@sup_le _ _ m1 m2 mΩ hm1 hm2) hm3
    hp12_pi hp3_pi hgen12 (@MeasurableSpace.generateFrom_measurableSet Ω m3).symm ?_
  rw [@IndepSets_iff Ω mΩ]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have h1 := (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a (b ∩ c) ha
    (((@le_sup_left _ _ m2 m3) _ hb).inter ((@le_sup_right _ _ m2 m3) _ hc))
  have h2 := (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a b ha ((@le_sup_left _ _ m2 m3) _ hb)
  have h3 := (@Indep_iff Ω m2 m3 mΩ P).mp h23 b c hb hc
  rw [Set.inter_assoc, h1, h3, h2, mul_assoc]

/-- Adjoining a threshold indicator `if 0 < h x then c₁ else c₂` preserves convergence in
distribution whenever the limit law assigns probability zero to `{x | h x = 0}`. -/
theorem tendstoInDistribution_ite_gt {Ω Ω' E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') {h : E → ℝ} (hh : Continuous h)
    (hzero : (P'.map Z) {x | h x = 0} = 0) (c₁ c₂ : ℝ) :
    TendstoInDistribution (fun T ω ↦ (X T ω, if 0 < h (X T ω) then c₁ else c₂)) atTop
      (fun ω' ↦ (Z ω', if 0 < h (Z ω') then c₁ else c₂)) (fun _ ↦ P) P' := by
  let ψ : E → E × ℝ := fun x ↦ (x, if 0 < h x then c₁ else c₂)
  have hmap_meas : Measurable ψ := measurable_id.prodMk (Measurable.ite
    (measurableSet_lt measurable_const hh.measurable) measurable_const measurable_const)
  change TendstoInDistribution (fun T ↦ ψ ∘ X T) atTop (ψ ∘ Z) (fun _ ↦ P) P'
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun T ↦ hmap_meas.comp_aemeasurable (hX.forall_aemeasurable T))
    (hmap_meas.comp_aemeasurable hX.aemeasurable_limit)]
  intro f; rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  let F : ℕ → Set E := fun n ↦ {x | 0 ≤ h x ∧ h x ≤ ((n + 1 : ℕ) : ℝ)⁻¹}
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_le continuous_const hh).inter (isClosed_le hh continuous_const)
  have hF_inter : (⋂ n : ℕ, F n) = {x | h x = 0} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, F]
    refine ⟨fun hx ↦ le_antisymm ?_ (hx 0).1, fun h0 n ↦ ⟨h0.ge, h0.le.trans (by positivity)⟩⟩
    by_contra! hpos; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [(hx n).2, show ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) by push_cast; ring]
  have hF_lim : Tendsto (fun n ↦ (P'.map Z) (F n)) atTop (𝓝 0) := by
    rw [← hzero, ← hF_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hF_closed n).measurableSet.nullMeasurableSet)
      (fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans (inv_anti₀ (by positivity : (0 : ℝ) <
        ((m + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_le_succ hmn))⟩) ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN⟩ := (hF_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < ε / (8 * M))))).exists
  let δ : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  let φ : E → ℝ := fun x ↦ c₂ + (c₁ - c₂) * min 1 (max 0 (h x / δ))
  let g : E →ᵇ ℝ := f.compContinuous ⟨fun x ↦ (x, φ x), continuous_id.prodMk
    (continuous_const.add (continuous_const.mul
      (continuous_const.min (continuous_const.max (hh.div_const δ)))))⟩
  have h_diff_le (x : E) : |f (ψ x) - g x| ≤ (F N).indicator (fun _ ↦ 2 * M) x := by
    by_cases hx : x ∈ F N
    · rw [Set.indicator_of_mem hx]
      change |f (ψ x) - f (x, φ x)| ≤ 2 * M
      refine (abs_sub _ _).trans ?_
      rw [← Real.norm_eq_abs (f (ψ x)), ← Real.norm_eq_abs (f (x, φ x))]
      dsimp only [M]
      linarith [f.norm_coe_le_norm (ψ x), f.norm_coe_le_norm (x, φ x)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_ofPred_eq, not_and, not_le, F] at hx
      rcases lt_or_ge (h x) 0 with hx0 | hx0
      · simp [ψ, g, φ, not_lt.mpr hx0.le,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg hx0.le hδ.le)]
      · have hdiv : 1 ≤ h x / δ := (one_le_div hδ).mpr (hx hx0).le
        simp [ψ, g, φ, lt_of_lt_of_le hδ (hx hx0).le,
          max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
  have h_bound {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
      (hμN : μ₀.real (F N) < ε / (8 * M)) :
      |∫ x, f (ψ x) ∂μ₀ - ∫ x, g x ∂μ₀| < ε / 4 := by
    have hF_meas : Measurable ((F N).indicator (fun _ : E ↦ 2 * M)) :=
      measurable_const.indicator (hF_closed N).measurableSet
    have hF_int : Integrable ((F N).indicator (fun _ : E ↦ 2 * M)) μ₀ :=
      Integrable.of_bound hF_meas.aestronglyMeasurable (2 * M)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; by_cases hmem : x ∈ F N
          · rw [Set.indicator_of_mem hmem, abs_of_pos (by positivity)]
          · rw [Set.indicator_of_notMem hmem, abs_zero]; positivity)
    have hf_int : Integrable (fun x ↦ f (ψ x)) μ₀ := Integrable.of_bound
      (f.continuous.measurable.comp hmap_meas).aestronglyMeasurable
      M (ae_of_all _ fun _ ↦ (f.norm_coe_le_norm _).trans (by linarith))
    have hg_int : Integrable g μ₀ := Integrable.of_bound
      g.continuous.measurable.aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ (g.norm_coe_le_norm _).trans (by
        have hgn : ‖g‖ ≤ ‖f‖ :=
          (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ ↦ f.norm_coe_le_norm _
        linarith))
    have hF_eq : ∫ x, (F N).indicator (fun _ ↦ 2 * M) x ∂μ₀ = 2 * M * μ₀.real (F N) := by
      rw [integral_indicator_const _ (hF_closed N).measurableSet, smul_eq_mul, mul_comm]
    rw [← integral_sub hf_int hg_int]
    calc |∫ x, (f (ψ x) - g x) ∂μ₀|
        ≤ ∫ x, |f (ψ x) - g x| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (F N).indicator (fun _ ↦ 2 * M) x ∂μ₀ :=
          integral_mono (hf_int.sub hg_int).abs hF_int h_diff_le
      _ = 2 * M * μ₀.real (F N) := hF_eq
      _ < ε / 4 := by
          have := mul_lt_mul_of_pos_left hμN (by positivity : 0 < 2 * M)
          nlinarith [show 2 * M * (ε / (8 * M)) = ε / 4 by field_simp [hM.ne']; ring]
  have hZ_prob : (P'.map Z).real (F N) < ε / (8 * M) := by
    rw [Measure.real_def]; exact ENNReal.toReal_lt_of_lt_ofReal hN
  have h_int_Z : |∫ ω', f (ψ (Z ω')) ∂P' - ∫ ω', g (Z ω') ∂P'| < ε / 4 := by
    have : IsProbabilityMeasure (P'.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable_limit).mpr inferInstance
    have h_m := h_bound (μ₀ := P'.map Z) hZ_prob
    have hm1 : ∫ x, f (ψ x) ∂(P'.map Z) = ∫ ω', f (ψ (Z ω')) ∂P' := by
      simpa only [Function.comp_apply] using integral_map hX.aemeasurable_limit
        (f.continuous.measurable.comp hmap_meas).aestronglyMeasurable
    have hm2 : ∫ x, g x ∂(P'.map Z) = ∫ ω', g (Z ω') ∂P' :=
      integral_map hX.aemeasurable_limit g.continuous.measurable.aestronglyMeasurable
    rwa [hm1, hm2] at h_m
  have hev_X : ∀ᶠ T in atTop, (P.map (X T)).real (F N) < ε / (8 * M) := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ (P.map (X T)) (F N)) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun T ↦ by
        rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable T)
          (hF_closed N).measurableSet]; exact prob_le_one)
    filter_upwards [Filter.eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hF_closed N)).trans_lt
        hN) hbdd] with T hT
    rw [Measure.real_def]; exact ENNReal.toReal_lt_of_lt_ofReal hT
  have h_g_lim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hX.forall_aemeasurable hX.aemeasurable_limit).mp hX g).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  filter_upwards [hev_X, h_g_lim] with T hXT hgT
  have h_int_X : |∫ ω, f (ψ (X T ω)) ∂P - ∫ ω, g (X T ω) ∂P| < ε / 4 := by
    have : IsProbabilityMeasure (P.map (X T)) :=
      (Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable T)).mpr inferInstance
    have h_m := h_bound (μ₀ := P.map (X T)) hXT
    have hm1 : ∫ x, f (ψ x) ∂(P.map (X T)) = ∫ ω, f (ψ (X T ω)) ∂P := by
      simpa only [Function.comp_apply] using integral_map (hX.forall_aemeasurable T)
        (f.continuous.measurable.comp hmap_meas).aestronglyMeasurable
    have hm2 : ∫ x, g x ∂(P.map (X T)) = ∫ ω, g (X T ω) ∂P :=
      integral_map (hX.forall_aemeasurable T) g.continuous.measurable.aestronglyMeasurable
    rwa [hm1, hm2] at h_m
  rw [Real.dist_eq] at hgT ⊢
  rw [abs_sub_comm (∫ ω', f (ψ (Z ω')) ∂P')] at h_int_Z
  dsimp only [Function.comp_apply]
  linarith [abs_sub_le (∫ ω, f (ψ (X T ω)) ∂P) (∫ ω, g (X T ω) ∂P) (∫ ω', f (ψ (Z ω')) ∂P'),
    abs_sub_le (∫ ω, g (X T ω) ∂P) (∫ ω', g (Z ω') ∂P') (∫ ω', f (ψ (Z ω')) ∂P')]

/-- Perturbing the argument of a threshold indicator `if 0 < h(X_T)` by a term converging in
probability to `0` produces an asymptotically negligible disagreement probability when `h(Z) ≠ 0`
almost surely. -/
theorem tendsto_prob_ite_perturb_ne {Ω Ω' E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') {h : E → ℝ} (hh : Continuous h)
    (hzero : (P'.map Z) {x | h x = 0} = 0) {err : ℕ → Ω → ℝ}
    (herr : ∀ δ > 0, Tendsto (fun T ↦ P.real {ω | δ ≤ |err T ω|}) atTop (𝓝 0)) (c₁ c₂ : ℝ) :
    Tendsto (fun T ↦ P.real {ω | (if 0 < h (X T ω) + err T ω then c₁ else c₂) ≠
        (if 0 < h (X T ω) then c₁ else c₂)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let G : ℕ → Set E := fun n ↦ {x | |h x| ≤ ((n + 1 : ℕ) : ℝ)⁻¹}
  have hG_closed : ∀ n, IsClosed (G n) := fun n ↦ isClosed_le hh.abs continuous_const
  have hG_inter : (⋂ n : ℕ, G n) = {x | h x = 0} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, G]
    refine ⟨fun hx ↦ abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)),
      fun h0 n ↦ by simp only [h0, abs_zero]; positivity⟩
    by_contra! hpos; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [hx n, show ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) by push_cast; ring]
  have hG_lim : Tendsto (fun n ↦ (P'.map Z) (G n)) atTop (𝓝 0) := by
    rw [← hzero, ← hG_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hG_closed n).measurableSet.nullMeasurableSet)
      (fun m n hmn x hx ↦ hx.trans (inv_anti₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
        (by exact_mod_cast Nat.succ_le_succ hmn))) ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN⟩ :=
    (hG_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  let δ : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ (P.map (X T)) (G N)) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun T ↦ by
      rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable T) (hG_closed N).measurableSet]
      exact prob_le_one)
  filter_upwards [Filter.eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hG_closed N)).trans_lt
        hN) hbdd,
    (herr δ (by positivity)).eventually (gt_mem_nhds (half_pos hη))] with T hXT herrT
  have hsub : {ω | (if 0 < h (X T ω) + err T ω then c₁ else c₂) ≠
      (if 0 < h (X T ω) then c₁ else c₂)} ⊆ (X T ⁻¹' G N) ∪ {ω | δ ≤ |err T ω|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, G, not_or, not_le] at hnot
    rcases lt_or_gt_of_ne (show h (X T ω) ≠ 0 from fun h0 ↦ by
      rw [h0, abs_zero] at hnot
      linarith [hnot.1, show (0 : ℝ) < ((N + 1 : ℕ) : ℝ)⁻¹ by positivity]) with hlt | hgt
    · rw [abs_of_neg hlt] at hnot
      have h1 : ¬ (0 < h (X T ω) + err T ω) := by linarith [(abs_lt.mp hnot.2).2]
      have h2 : ¬ (0 < h (X T ω)) := by linarith
      simp [h1, h2] at hω
    · rw [abs_of_pos hgt] at hnot
      have h1 : 0 < h (X T ω) + err T ω := by linarith [(abs_lt.mp hnot.2).1]
      simp [h1, hgt] at hω
  have hP1 : P.real (X T ⁻¹' G N) < η / 2 := by
    rw [Measure.real_def, ← Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable T)
      (hG_closed N).measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal hXT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private theorem stdGaussian_fin4_eq_map_prod :
    Measure.map (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      WithLp.toLp 2 ![p.1.ofLp 0, p.1.ofLp 1, p.2.1, p.2.2])
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      stdGaussian (EuclideanSpace ℝ (Fin 4)) := by
  let Φ : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4) := fun p ↦
    WithLp.toLp 2 ![p.1.ofLp 0, p.1.ofLp 1, p.2.1, p.2.2]
  have hΦ : Continuous Φ := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hΦ.measurable.aemeasurable (by fun_prop)]
  have h_inner (p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :
      inner ℝ (Φ p) t = inner ℝ p.1 (WithLp.toLp 2 ![t.ofLp 0, t.ofLp 1]) +
        (t.ofLp 2 * p.2.1 + t.ofLp 3 * p.2.2) := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Φ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, inner, RCLike.re_to_real, star_trivial]; ring
  simp_rw [h_inner]
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦
    Complex.exp (↑(inner ℝ z (WithLp.toLp 2 ![t.ofLp 0, t.ofLp 1])) * Complex.I)
  let g₁ : ℝ → ℂ := fun x ↦ Complex.exp (↑(t.ofLp 2) * ↑x * Complex.I)
  let g₂ : ℝ → ℂ := fun y ↦ Complex.exp (↑(t.ofLp 3) * ↑y * Complex.I)
  let f₂ : ℝ × ℝ → ℂ := fun q ↦ g₁ q.1 * g₂ q.2
  have hsplit : (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      Complex.exp (↑(inner ℝ p.1 (WithLp.toLp 2 ![t.ofLp 0, t.ofLp 1]) +
        (t.ofLp 2 * p.2.1 + t.ofLp 3 * p.2.2)) * Complex.I)) = fun p ↦ f₁ p.1 * f₂ p.2 := by
    ext p; dsimp [f₁, f₂, g₁, g₂]; push_cast; simp only [add_mul, mul_assoc, ← Complex.exp_add]
  rw [hsplit, integral_prod_mul (L := ℂ) f₁ f₂, ← charFun_apply, charFun_stdGaussian]
  have hprod2 : (∫ q : ℝ × ℝ, f₂ q ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      Complex.exp (-(↑(t.ofLp 2) ^ 2 / 2)) * Complex.exp (-(↑(t.ofLp 3) ^ 2 / 2)) := by
    change (∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = _
    rw [integral_prod_mul (L := ℂ) g₁ g₂]
    simp only [g₁, g₂, ← charFun_apply_real, charFun_gaussianReal]
    simp
  rw [hprod2, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp_rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

private theorem norm_integral_exp_I_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * ↑(f ω)) ∂P‖ ≤ 1 :=
  (norm_integral_le_integral_norm _).trans (by
    calc ∫ ω, ‖Complex.exp (Complex.I * ↑(f ω))‖ ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω ↦ by
              dsimp only
              rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I (f ω)])
      _ = 1 := by simp)

private theorem integral_exp_scaled_shift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {tape : Fin 2 → ℕ → Ω → ℝ} {ν : Fin 2 → Measure ℝ}
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (μ σ : Fin 2 → ℝ) (a : Fin 2) (k r m₂ : ℕ) (c : ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(c * ((√(m₂ : ℝ))⁻¹ *
        ∑ i ∈ Finset.range r, (tape a (k + i) ω - μ a) / σ a))) ∂P =
      ∫ ω, Complex.exp (Complex.I * ↑(√((r : ℝ) / (m₂ : ℝ)) * c) *
        ↑((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, (tape a i ω - μ a) / σ a)) ∂P := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hrp : 0 < √(r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0))
    have hcoeff : √((r : ℝ) / (m₂ : ℝ)) * c * (√(r : ℝ))⁻¹ = c * (√(m₂ : ℝ))⁻¹ := by
      rw [Real.sqrt_div (Nat.cast_nonneg r)]; field_simp [hrp.ne']
    let d : ℝ := c * (√(m₂ : ℝ))⁻¹
    let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ↑d * ↑((x - μ a) / σ a))
    have hg_meas : Measurable g := by fun_prop
    have hshift (m : ℕ) :
        ∫ ω, Complex.exp (Complex.I * ↑(d *
            ∑ i ∈ Finset.range r, (tape a (m + i) ω - μ a) / σ a)) ∂P =
          ∏ _i : Fin r, ∫ x, g x ∂(ν a) := by
      have heq : (fun ω ↦ Complex.exp (Complex.I * ↑(d *
          ∑ i ∈ Finset.range r, (tape a (m + i) ω - μ a) / σ a))) =
          fun ω ↦ ∏ i : Fin r, g (tape a (m + i.1) ω) := by
        ext ω
        dsimp only [g]
        rw [← Complex.exp_sum,
          ← Fin.sum_univ_eq_sum_range (fun i ↦ (tape a (m + i) ω - μ a) / σ a) r]
        congr 1; push_cast; simp only [Finset.mul_sum, mul_assoc]
      have hinj : Function.Injective (fun i : Fin r ↦ (a, m + i.1)) := by
        intro i j h; simp only [Prod.mk.injEq, true_and] at h; exact Fin.ext (by omega)
      have hind : iIndepFun (fun (i : Fin r) (ω : Ω) ↦ g (tape a (m + i.1) ω)) P :=
        (htape_indep.precomp hinj).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
      rw [heq, hind.integral_fun_prod_eq_prod_integral (fun i ↦
        (hg_meas.comp (htape_meas a (m + i.1))).aestronglyMeasurable)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← (htape_law a (m + i.1)).map_eq,
        integral_map (htape_law a (m + i.1)).aemeasurable hg_meas.aestronglyMeasurable]
    have hL : (fun ω ↦ Complex.exp (Complex.I * ↑(c * ((√(m₂ : ℝ))⁻¹ *
        ∑ i ∈ Finset.range r, (tape a (k + i) ω - μ a) / σ a)))) =
        fun ω ↦ Complex.exp (Complex.I * ↑(d *
          ∑ i ∈ Finset.range r, (tape a (k + i) ω - μ a) / σ a)) := by
      ext ω; exact congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * ↑x)) (mul_assoc _ _ _).symm
    have hR : (fun ω ↦ Complex.exp (Complex.I * ↑(√((r : ℝ) / (m₂ : ℝ)) * c) *
        ↑((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, (tape a i ω - μ a) / σ a))) =
        fun ω ↦ Complex.exp (Complex.I * ↑(d *
          ∑ i ∈ Finset.range r, (tape a (0 + i) ω - μ a) / σ a)) := by
      ext ω
      simp only [zero_add, mul_assoc, ← Complex.ofReal_mul]
      refine congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * ↑x)) ?_
      dsimp [d]
      calc √((r : ℝ) / (m₂ : ℝ)) * (c * ((√(r : ℝ))⁻¹ *
              ∑ i ∈ Finset.range r, (tape a i ω - μ a) / σ a))
          = (√((r : ℝ) / (m₂ : ℝ)) * c * (√(r : ℝ))⁻¹) *
              ∑ i ∈ Finset.range r, (tape a i ω - μ a) / σ a := by ring
        _ = c * (√(m₂ : ℝ))⁻¹ * ∑ i ∈ Finset.range r, (tape a i ω - μ a) / σ a := by
            rw [hcoeff]
    rw [hL, hR, hshift k, hshift 0]

private theorem batchedFiveTuple_kr_factor {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {μ σ : Fin 2 → ℝ} {ν : Fin 2 → Measure ℝ}
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hU_meas : ∀ j, Measurable (U j))
    (hind_ep1U_tape : @Indep Ω ((⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
      (⨆ j, MeasurableSpace.comap (U j) inferInstance))
      (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) mΩ P)
    {p2 : ℕ → Ω → ℝ}
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    (t : EuclideanSpace ℝ (Fin 5)) (T k₀ r : ℕ) (hk₀ : k₀ ≤ T / 2) :
    let m₁ := T / 2
    let m₂ := T - T / 2
    let rFun : Ω → ℕ := fun ω ↦ ∑ j ∈ Finset.range m₂, if U j ω ≤ p2 T ω then 1 else 0
    let Z1 : Fin 2 → Ω → ℝ := fun a ω ↦
      √((T : ℝ) / 4) * (empMean tape ep1Act a m₁ ω - μ a) / σ a
    let S2 : Fin 2 → Ω → ℝ := fun a ω ↦ (√(m₂ : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) a T ω - pullCount ep1Act a m₁ ω),
        (tape a (pullCount ep1Act a m₁ ω + i) ω - μ a) / σ a
    let E_past : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
      ↑(t.ofLp 0 * Z1 0 ω + t.ofLp 1 * Z1 1 ω + t.ofLp 2 * p2 T ω))
    let V : Ω → EuclideanSpace ℝ (Fin 5) := fun ω ↦
      WithLp.toLp 2 ![Z1 0 ω, Z1 1 ω, p2 T ω, S2 0 ω, S2 1 ω]
    let c0 : ℂ := ∫ ω, Complex.exp (Complex.I * ↑(√((r : ℝ) / (m₂ : ℝ)) * t.ofLp 3) *
      ↑((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, (tape 0 i ω - μ 0) / σ 0)) ∂P
    let c1 : ℂ := ∫ ω, Complex.exp (Complex.I *
      ↑(√(((m₂ - r : ℕ) : ℝ) / (m₂ : ℝ)) * t.ofLp 4) *
      ↑((√((m₂ - r : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (m₂ - r), (tape 1 i ω - μ 1) / σ 1)) ∂P
    ∫ ω, ({ω | pullCount ep1Act 0 m₁ ω = k₀ ∧ rFun ω = r} : Set Ω).indicator
        (fun ω ↦ Complex.exp (↑(inner ℝ (V ω) t) * Complex.I)) ω ∂P =
      (∫ ω, ({ω | pullCount ep1Act 0 m₁ ω = k₀ ∧ rFun ω = r} : Set Ω).indicator
        E_past ω ∂P) * (c0 * c1) := by
  intro m₁ m₂ rFun Z1 S2 E_past V c0 c1
  obtain ⟨f₀, hf₀_meas, hf₀_eq⟩ := hp2_local T k₀ hk₀
  let mEp1 := ⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance
  let mTape := ⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mU := ⨆ j, MeasurableSpace.comap (U j) inferInstance
  let S_past : Set (Fin 2 × ℕ) := {p | (p.1 = 0 ∧ p.2 < k₀) ∨ (p.1 = 1 ∧ p.2 < m₁ - k₀)}
  let S_fut0 : Set (Fin 2 × ℕ) := {p | p.1 = 0 ∧ k₀ ≤ p.2}
  let S_fut1 : Set (Fin 2 × ℕ) := {p | p.1 = 1 ∧ m₁ - k₀ ≤ p.2}
  let mPastT := ⨆ p ∈ S_past, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mFut0 := ⨆ p ∈ S_fut0, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mFut1 := ⨆ p ∈ S_fut1, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mG := (mEp1 ⊔ mU) ⊔ mPastT
  let _ : MeasurableSpace Ω := mΩ
  have hmEp1 : mEp1 ≤ mΩ := iSup_le fun s ↦ measurable_iff_comap_le.mp (hep1_meas s)
  have hmTape : mTape ≤ mΩ := iSup_le fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)
  have hmU : mU ≤ mΩ := iSup_le fun j ↦ measurable_iff_comap_le.mp (hU_meas j)
  have hmPastT : mPastT ≤ mTape := iSup₂_le fun p _ ↦ le_iSup
    (f := fun q : Fin 2 × ℕ ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance) p
  have hmFut0 : mFut0 ≤ mTape := iSup₂_le fun p _ ↦ le_iSup
    (f := fun q : Fin 2 × ℕ ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance) p
  have hmFut1 : mFut1 ≤ mTape := iSup₂_le fun p _ ↦ le_iSup
    (f := fun q : Fin 2 × ℕ ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance) p
  have hdisj_p01 : Disjoint S_past (S_fut0 ∪ S_fut1) := by
    rw [Set.disjoint_left]; rintro ⟨a, j⟩ (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [omega; simp at h1]
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [simp at h1; omega]
  have hdisj_01 : Disjoint S_fut0 S_fut1 := by
    rw [Set.disjoint_left]; rintro ⟨a, j⟩ ⟨rfl, _⟩ ⟨h1, _⟩; simp at h1
  have hind_p_01 : @Indep Ω mPastT (mFut0 ⊔ mFut1) mΩ P := indep_of_indep_of_le_right
    (indep_iSup_of_disjoint
      (m := fun p : Fin 2 × ℕ ↦ MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)) htape_indep hdisj_p01)
    (sup_le (iSup₂_le fun p hp ↦ le_iSup₂ (f := fun q (_ : q ∈ S_fut0 ∪ S_fut1) ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) p (Or.inl hp))
      (iSup₂_le fun p hp ↦ le_iSup₂ (f := fun q (_ : q ∈ S_fut0 ∪ S_fut1) ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) p (Or.inr hp)))
  have hind_01 : @Indep Ω mFut0 mFut1 mΩ P :=
    indep_iSup_of_disjoint
      (m := fun p : Fin 2 × ℕ ↦ MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)) htape_indep hdisj_01
  have hind_G_01 : @Indep Ω mG (mFut0 ⊔ mFut1) mΩ P := indep_sup_of_indep_right
    (sup_le hmEp1 hmU) (hmPastT.trans hmTape) (sup_le (hmFut0.trans hmTape) (hmFut1.trans hmTape))
    (indep_of_indep_of_le_right hind_ep1U_tape (sup_le hmPastT (sup_le hmFut0 hmFut1))) hind_p_01
  have hind_G0_1 : @Indep Ω (mG ⊔ mFut0) mFut1 mΩ P := indep_sup_of_indep_right
    (sup_le (sup_le hmEp1 hmU) (hmPastT.trans hmTape)) (hmFut0.trans hmTape)
    (hmFut1.trans hmTape) hind_G_01 hind_01
  have hind_G_0 : @Indep Ω mG mFut0 mΩ P := indep_of_indep_of_le_right hind_G_01 le_sup_left
  have hf₀_G : Measurable[mG] f₀ := hf₀_meas.mono (sup_le ((iSup₂_le fun s _ ↦ le_iSup (fun x ↦
    MeasurableSpace.comap (ep1Act x) inferInstance) s).trans (le_trans le_sup_left le_sup_left))
    ((sup_le (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun q (_ : q ∈ S_past) ↦
      MeasurableSpace.comap (tape q.1 q.2) inferInstance) (0, j) (Or.inl ⟨rfl, hj⟩))
      (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun q (_ : q ∈ S_past) ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) (1, j) (Or.inr ⟨rfl, hj⟩))).trans
      le_sup_right)) le_rfl
  have hpc0_G : Measurable[mG] (pullCount ep1Act 0 m₁) :=
    (@measurable_pullCount 2 Ω mEp1 ep1Act m₁ (fun s _ ↦ (comap_measurable (ep1Act s)).mono
      (le_iSup (fun x ↦ MeasurableSpace.comap (ep1Act x) inferInstance) s) le_rfl) 0).mono
      (le_trans le_sup_left le_sup_left) le_rfl
  have hU_G : ∀ j, Measurable[mG] (U j) := fun j ↦ (comap_measurable (U j)).mono
    ((le_iSup (fun x ↦ MeasurableSpace.comap (U x) inferInstance) j).trans
      (le_trans le_sup_right le_sup_left)) le_rfl
  let B : Set Ω := {ω | pullCount ep1Act 0 m₁ ω = k₀ ∧ rFun ω = r}
  have hB_G : MeasurableSet[mG] B := by
    have hrFun_loc_G : Measurable[mG] (fun ω ↦
        ∑ j ∈ Finset.range m₂, if U j ω ≤ f₀ ω then (1 : ℕ) else 0) :=
      measurable_finset_sum_wrt mG (Finset.range m₂) fun j _ ↦
        measurable_ite_wrt mG (measurableSet_le_wrt mG (hU_G j) hf₀_G)
          (measurable_const_wrt mG 1) (measurable_const_wrt mG 0)
    rw [show B = {ω | pullCount ep1Act 0 m₁ ω = k₀ ∧
        (∑ j ∈ Finset.range m₂, if U j ω ≤ f₀ ω then (1 : ℕ) else 0) = r} by
      ext ω; simp only [B, rFun, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [hf₀_eq ω h1] using h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [hf₀_eq ω h1] using h2⟩⟩]
    exact (measurableSet_eq_const_wrt mG hpc0_G k₀).inter
      (measurableSet_eq_const_wrt mG hrFun_loc_G r)
  let Z1_loc : Fin 2 → ℕ → Ω → ℝ := fun a k ω ↦ √((T : ℝ) / 4) *
    ((if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, tape a j ω) - μ a) / σ a
  have hZ_loc_G : ∀ a k (ht : ∀ j < k, Measurable[mG] (tape a j)),
      Measurable[mG] (Z1_loc a k) := fun a k ht ↦ by
    dsimp [Z1_loc]; split_ifs
    · exact measurable_const_wrt mG (√((T : ℝ) / 4) * (0 - μ a) / σ a)
    · exact measurable_div_sub_const_wrt mG
        (measurable_finset_sum_wrt mG (Finset.range k) fun j hj ↦ ht j (Finset.mem_range.mp hj))
        (√((T : ℝ) / 4)) (k : ℝ)⁻¹ (μ a) (σ a)
  let E_past_loc : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
    ↑(t.ofLp 0 * Z1_loc 0 k₀ ω + t.ofLp 1 * Z1_loc 1 (m₁ - k₀) ω + t.ofLp 2 * f₀ ω))
  let A_loc : Ω → ℂ := B.indicator E_past_loc
  let B_loc : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
    ↑(t.ofLp 3 * ((√(m₂ : ℝ))⁻¹ * ∑ i ∈ Finset.range r, (tape 0 (k₀ + i) ω - μ 0) / σ 0)))
  let C_loc : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(t.ofLp 4 * ((√(m₂ : ℝ))⁻¹ *
    ∑ i ∈ Finset.range (m₂ - r), (tape 1 ((m₁ - k₀) + i) ω - μ 1) / σ 1)))
  have hA_G : Measurable[mG] A_loc := by
    refine measurable_indicator_wrt mG ?_ hB_G
    have hz0 := hZ_loc_G 0 k₀ fun j hj ↦ (comap_measurable (tape 0 j)).mono ((le_iSup₂
      (f := fun q (_ : q ∈ S_past) ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance)
      (0, j) (Or.inl ⟨rfl, hj⟩)).trans le_sup_right) le_rfl
    have hz1 := hZ_loc_G 1 (m₁ - k₀) fun j hj ↦ (comap_measurable (tape 1 j)).mono ((le_iSup₂
      (f := fun q (_ : q ∈ S_past) ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance)
      (1, j) (Or.inr ⟨rfl, hj⟩)).trans le_sup_right) le_rfl
    exact measurable_exp_I_ofReal_wrt mG
      (measurable_lincomb3_wrt mG hz0 hz1 hf₀_G (t.ofLp 0) (t.ofLp 1) (t.ofLp 2))
  have hExpSum : ∀ {m : MeasurableSpace Ω} {g : ℕ → Ω → ℝ} {l : ℕ} {c : ℝ},
      (∀ i < l, Measurable[m] (g i)) → Measurable[m] fun ω ↦
        Complex.exp (Complex.I * ↑(c * ((√(m₂ : ℝ))⁻¹ * ∑ i ∈ Finset.range l, g i ω))) :=
    fun {m g l c} hg ↦ measurable_exp_I_ofReal_wrt m
      (measurable_double_const_mul_wrt m
        (measurable_finset_sum_wrt m (Finset.range l) fun i hi ↦ hg i (Finset.mem_range.mp hi))
        c (√(m₂ : ℝ))⁻¹)
  have hB_0 : Measurable[mFut0] B_loc := hExpSum fun i _ ↦
    (((comap_measurable (tape 0 (k₀ + i))).mono (le_iSup₂ (f := fun q (_ : q ∈ S_fut0) ↦
      MeasurableSpace.comap (tape q.1 q.2) inferInstance) (0, k₀ + i)
      ⟨rfl, Nat.le_add_right _ _⟩) le_rfl).sub_const _).div_const _
  have hC_1 : Measurable[mFut1] C_loc := hExpSum fun i _ ↦
    (((comap_measurable (tape 1 ((m₁ - k₀) + i))).mono (le_iSup₂ (f := fun q (_ : q ∈ S_fut1) ↦
      MeasurableSpace.comap (tape q.1 q.2) inferInstance) (1, (m₁ - k₀) + i)
      ⟨rfl, Nat.le_add_right _ _⟩) le_rfl).sub_const _).div_const _
  have h_on_B : ∀ ω ∈ B, E_past_loc ω = E_past ω ∧
      Complex.exp (Complex.I * ↑(t.ofLp 3 * S2 0 ω)) = B_loc ω ∧
      Complex.exp (Complex.I * ↑(t.ofLp 4 * S2 1 ω)) = C_loc ω := fun ω ⟨hk_eq, hr_eq⟩ ↦ by
    have hsum1 := sum_pullCount ep1Act m₁ ω; rw [Fin.sum_univ_two, hk_eq] at hsum1
    have hk1 : pullCount ep1Act 1 m₁ ω = m₁ - k₀ := by omega
    have hr0 : pullCount (batchedAct p2 ep1Act U T) 0 T ω - pullCount ep1Act 0 m₁ ω = r := by
      rw [pullCount_batchedAct_total, Nat.add_sub_cancel_left]; exact hr_eq
    have hr1 : pullCount (batchedAct p2 ep1Act U T) 1 T ω - pullCount ep1Act 1 m₁ ω = m₂ - r := by
      have h1 := pullCount_batchedAct_one_eq p2 ep1Act U T ω
      have htot := pullCount_batchedAct_total p2 ep1Act U T ω
      have h0_eq : pullCount (batchedAct p2 ep1Act U T) 0 T ω = k₀ + r := by
        rw [htot, ← hk_eq]; exact congrArg (_ + ·) hr_eq
      have hdiv : m₁ ≤ T := Nat.div_le_self T 2
      have hr_le : r ≤ m₂ := hr_eq ▸ (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by
        split_ifs <;> omega).trans_eq (by simp)
      rw [h1, h0_eq, hk1]; dsimp [m₁, m₂] at hk₀ hdiv hr_le ⊢; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp [E_past_loc, E_past, Z1_loc, Z1]
      simp [empMean_def, tapeMean_def, tapeSum_def, hk_eq, hk1, hf₀_eq ω hk_eq]
    · dsimp [B_loc, S2]; rw [hr0, hk_eq]
    · dsimp [C_loc, S2]; rw [hr1, hk1]
  have hV_exp_eq : (fun ω ↦ Complex.exp (↑(inner ℝ (V ω) t) * Complex.I)) = fun ω ↦ E_past ω *
      (Complex.exp (Complex.I * ↑(t.ofLp 3 * S2 0 ω)) *
       Complex.exp (Complex.I * ↑(t.ofLp 4 * S2 1 ω))) := by
    ext ω
    have hin : inner ℝ (V ω) t = (t.ofLp 0 * Z1 0 ω + t.ofLp 1 * Z1 1 ω + t.ofLp 2 * p2 T ω) +
        (t.ofLp 3 * S2 0 ω + t.ofLp 4 * S2 1 ω) := by
      simp only [V, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, inner, RCLike.re_to_real, star_trivial]; ring
    rw [hin]; dsimp [E_past]; push_cast
    simp only [add_mul, mul_assoc, ← Complex.exp_add]; congr 1; ring
  have h_ind_eq : B.indicator (fun ω ↦ Complex.exp (↑(inner ℝ (V ω) t) * Complex.I)) =
      fun ω ↦ (A_loc ω * B_loc ω) * C_loc ω := by
    ext ω; by_cases hω : ω ∈ B
    · rcases h_on_B ω hω with ⟨he, hb, hc⟩
      rw [Set.indicator_of_mem hω, congrFun hV_exp_eq ω, ← he, hb, hc]
      simp [A_loc, hω, mul_assoc]
    · simp [A_loc, hω]
  have hA_eq : A_loc = B.indicator E_past := by
    ext ω; by_cases hω : ω ∈ B
    · simp [A_loc, hω, (h_on_B ω hω).1]
    · simp [A_loc, hω]
  have hAB_G0 : Measurable[mG ⊔ mFut0] (fun ω ↦ A_loc ω * B_loc ω) :=
    (hA_G.mono le_sup_left le_rfl).mul (hB_0.mono le_sup_right le_rfl)
  have hmG_le : mG ≤ mΩ := sup_le (sup_le hmEp1 hmU) (hmPastT.trans hmTape)
  have hInd_AB_C : (fun ω ↦ A_loc ω * B_loc ω) ⟂ᵢ[P] C_loc :=
    (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le hind_G0_1
      (measurable_iff_comap_le.mp hAB_G0) (measurable_iff_comap_le.mp hC_1))
  have hInd_A_B : A_loc ⟂ᵢ[P] B_loc :=
    (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le hind_G_0
      (measurable_iff_comap_le.mp hA_G) (measurable_iff_comap_le.mp hB_0))
  rw [h_ind_eq,
    hInd_AB_C.integral_fun_mul_eq_mul_integral
      (hAB_G0.mono (sup_le hmG_le (hmFut0.trans hmTape)) le_rfl).aestronglyMeasurable
      (hC_1.mono (hmFut1.trans hmTape) le_rfl).aestronglyMeasurable,
    hInd_A_B.integral_fun_mul_eq_mul_integral
      (hA_G.mono hmG_le le_rfl).aestronglyMeasurable
      (hB_0.mono (hmFut0.trans hmTape) le_rfl).aestronglyMeasurable,
    hA_eq,
    integral_exp_scaled_shift_eq htape_meas htape_law htape_indep μ σ 0 k₀ r m₂ (t.ofLp 3),
    integral_exp_scaled_shift_eq htape_meas htape_law htape_indep μ σ 1 (m₁ - k₀) (m₂ - r) m₂
      (t.ofLp 4),
    mul_assoc]

/-- **Unified 5-tuple Joint Batched CLT**: joint weak convergence of
`(Z_{1,0}(T), Z_{1,1}(T), p2 T)` lifts to `(Z_{1,0}(T), Z_{1,1}(T), p2 T, S_{2,0}(T), S_{2,1}(T))`
via characteristic functions without dividing by `√p2`. -/
theorem tendstoInDistribution_batchedFiveTuple {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hσ : ∀ a, 0 < σ a) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {p2 : ℕ → Ω → ℝ} (hp2_meas : ∀ T, Measurable (p2 T))
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    {pLim : ℝ × ℝ → ℝ} (hpLim_meas : Measurable pLim)
    (hpLim_bounds : ∀ q, pLim q ∈ Set.Icc (0 : ℝ) 1)
    (hW : TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
        p2 T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1)])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2)))) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
        p2 T ω,
        (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
          ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 0 T ω -
            pullCount ep1Act 0 (T / 2) ω),
            (tape 0 (pullCount ep1Act 0 (T / 2) ω + i) ω - μ 0) / σ 0,
        (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
          ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 1 T ω -
            pullCount ep1Act 1 (T / 2) ω),
            (tape 1 (pullCount ep1Act 1 (T / 2) ω + i) ω - μ 1) / σ 1])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 4) ↦
        WithLp.toLp 2 ![
          z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
          √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2,
          √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let Z1 : Fin 2 → ℕ → Ω → ℝ := fun a T ω ↦
    √((T : ℝ) / 4) * (empMean tape ep1Act a (T / 2) ω - μ a) / σ a
  let S2 : Fin 2 → ℕ → Ω → ℝ := fun a T ω ↦ (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
    ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) a T ω - pullCount ep1Act a (T / 2) ω),
      (tape a (pullCount ep1Act a (T / 2) ω + i) ω - μ a) / σ a
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 5) := fun T ω ↦
    WithLp.toLp 2 ![Z1 0 T ω, Z1 1 T ω, p2 T ω, S2 0 T ω, S2 1 T ω]
  let Vlim : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 5) := fun z ↦
    WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
      √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2, √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3]
  have hZ1_meas : ∀ a T, Measurable (Z1 a T) := fun a T ↦
    (((measurable_empMean htape_meas hep1_meas a (T / 2)).sub_const _).const_mul _).div_const _
  have hS2_meas : ∀ a T, Measurable (S2 a T) := fun a T ↦ by
    have hpcT := measurable_pullCount (batchedAct p2 ep1Act U T) T
      (fun s _ ↦ measurable_batchedAct hp2_meas hep1_meas hU_meas T s) a
    have hpcH := measurable_pullCount ep1Act (T / 2) (fun s _ ↦ hep1_meas s) a
    have heq : S2 a T = fun ω ↦ ∑ k ∈ Finset.range (T / 2 + 1), ∑ r ∈ Finset.range (T + 1),
        if pullCount ep1Act a (T / 2) ω = k ∧
          pullCount (batchedAct p2 ep1Act U T) a T ω - pullCount ep1Act a (T / 2) ω = r
        then (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
          ∑ i ∈ Finset.range r, (tape a (k + i) ω - μ a) / σ a else 0 := by
      ext ω
      rw [Finset.sum_eq_single (pullCount ep1Act a (T / 2) ω), Finset.sum_eq_single
        (pullCount (batchedAct p2 ep1Act U T) a T ω - pullCount ep1Act a (T / 2) ω)]
      · simp [S2]
      · intro r _ hr; simp [hr.symm]
      · exact fun hr ↦ absurd (Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (pullCount_le _ _ _ _)))) hr
      · intro k _ hk; exact Finset.sum_eq_zero fun r _ ↦ by simp [hk.symm]
      · exact fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le _ _ _ _))) hk
    rw [heq]; refine Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun r _ ↦
      Measurable.ite (((measurableSet_singleton k).preimage hpcH).inter
        ((measurableSet_singleton r).preimage (hpcT.sub hpcH)))
        ((Finset.measurable_fun_sum _ fun i _ ↦
          ((htape_meas a (k + i)).sub_const _).div_const _).const_mul _) measurable_const
  have hV_aem : ∀ T, AEMeasurable (V T) P := fun T ↦
    (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ by
      fin_cases i <;> first
        | exact (hZ1_meas 0 T).aemeasurable
        | exact (hZ1_meas 1 T).aemeasurable
        | exact (hp2_meas T).aemeasurable
        | exact (hS2_meas 0 T).aemeasurable
        | exact (hS2_meas 1 T).aemeasurable)
  have hVlim_meas : Measurable Vlim := by
    refine (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    have hpL : Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ pLim (z.ofLp 0, z.ofLp 1) :=
      hpLim_meas.comp ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).measurable)
    fin_cases i <;> first
      | exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) _).measurable
      | exact hpL
      | exact (Real.continuous_sqrt.measurable.comp hpL).mul
          (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).measurable
      | exact (Real.continuous_sqrt.measurable.comp (measurable_const.sub hpL)).mul
          (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).measurable
  refine TendstoInDistribution.of_tendsto_charFun hV_aem hVlim_meas.aemeasurable fun t ↦ ?_
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun T ω ↦
    WithLp.toLp 2 ![Z1 0 T ω, Z1 1 T ω, p2 T ω]
  let Wlim : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z ↦
    WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1)]
  let clamp01 : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  let gFun : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦
    Complex.exp (Complex.I *
        ↑(t.ofLp 0 * w.ofLp 0 + t.ofLp 1 * w.ofLp 1 + t.ofLp 2 * w.ofLp 2)) *
      Complex.exp (-((clamp01 (w.ofLp 2) * (t.ofLp 3) ^ 2 / 2 +
        (1 - clamp01 (w.ofLp 2)) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ))
  have hg_cont : Continuous gFun := by
    have hcl : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
    have hc0 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0 :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1 :=
      PiLp.continuous_apply 2 _ 1
    have hc2 : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2 :=
      PiLp.continuous_apply 2 _ 2
    fun_prop
  have hg_bdd : ∀ w, ‖gFun w‖ ≤ 1 := fun w ↦ by
    dsimp [gFun]; rw [norm_mul,
      show Complex.I * ↑(t.ofLp 0 * w.ofLp 0 + t.ofLp 1 * w.ofLp 1 + t.ofLp 2 * w.ofLp 2) =
        ↑(t.ofLp 0 * w.ofLp 0 + t.ofLp 1 * w.ofLp 1 + t.ofLp 2 * w.ofLp 2) * Complex.I by
          push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have hcl0 : 0 ≤ clamp01 (w.ofLp 2) := le_max_left _ _
    have hcl1 : clamp01 (w.ofLp 2) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (div_nonneg (mul_nonneg hcl0 (sq_nonneg _)) (by positivity))
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hcl1) (sq_nonneg _)) (by positivity))))
  let gBC : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup gFun hg_cont 1 hg_bdd
  have hexp5 : Measurable fun x : EuclideanSpace ℝ (Fin 5) ↦
      Complex.exp (↑(inner ℝ x t) * Complex.I) := by fun_prop
  have h_lim_eq : charFun ((stdGaussian (EuclideanSpace ℝ (Fin 4))).map Vlim) t =
      ∫ z : EuclideanSpace ℝ (Fin 2), gBC (Wlim z) ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    let Φ : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4) := fun p ↦
      WithLp.toLp 2 ![p.1.ofLp 0, p.1.ofLp 1, p.2.1, p.2.2]
    have hΦ_cont : Continuous Φ := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    have hexpV : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (↑(inner ℝ (Vlim x) t) * Complex.I) := hexp5.comp hVlim_meas
    rw [charFun_apply, integral_map hVlim_meas.aemeasurable hexp5.aestronglyMeasurable,
      ← stdGaussian_fin4_eq_map_prod,
      integral_map hΦ_cont.measurable.aemeasurable hexpV.aestronglyMeasurable]
    have h_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
        Complex.exp (↑(inner ℝ (Vlim (Φ p)) t) * Complex.I))
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
      Integrable.of_bound
        ((hexp5.comp hVlim_meas).comp hΦ_cont.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [integral_prod _ h_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    let pL : ℝ := pLim (z.ofLp 0, z.ofLp 1)
    have hpL0 : 0 ≤ pL := (hpLim_bounds _).1
    have hpL1 : pL ≤ 1 := (hpLim_bounds _).2
    let c0 : ℂ := Complex.exp (Complex.I *
      ↑(t.ofLp 0 * z.ofLp 0 + t.ofLp 1 * z.ofLp 1 + t.ofLp 2 * pL))
    let g₁ : ℝ → ℂ := fun u ↦ Complex.exp (↑(t.ofLp 3 * √pL) * ↑u * Complex.I)
    let g₂ : ℝ → ℂ := fun v ↦ Complex.exp (↑(t.ofLp 4 * √(1 - pL)) * ↑v * Complex.I)
    have hpt : (fun q : ℝ × ℝ ↦ Complex.exp (↑(inner ℝ (Vlim (Φ (z, q))) t) * Complex.I)) =
        fun q ↦ c0 * (g₁ q.1 * g₂ q.2) := by
      ext q
      have h_in : inner ℝ (Vlim (Φ (z, q))) t =
          (t.ofLp 0 * z.ofLp 0 + t.ofLp 1 * z.ofLp 1 + t.ofLp 2 * pL) +
          (t.ofLp 3 * √pL * q.1 + t.ofLp 4 * √(1 - pL) * q.2) := by
        simp only [Vlim, Φ, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, inner, RCLike.re_to_real, star_trivial]; dsimp [pL]; ring
      rw [h_in]; dsimp [c0, g₁, g₂]; push_cast
      simp only [add_mul, mul_assoc, ← Complex.exp_add]; congr 1; ring
    rw [hpt, integral_const_mul, integral_prod_mul (L := ℂ) g₁ g₂]
    simp only [g₁, g₂, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, ← Complex.exp_add]
    have hcl_eq : clamp01 pL = pL := by
      dsimp [clamp01]; rw [min_eq_right hpL1, max_eq_right hpL0]
    have h_gW : gBC (Wlim z) = c0 *
        Complex.exp (-((pL * (t.ofLp 3) ^ 2 / 2 + (1 - pL) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ)) := by
      dsimp [gBC, gFun, Wlim]; simp [hcl_eq, c0, pL]
    rw [h_gW]; congr 2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    norm_cast
    rw [mul_pow, Real.sq_sqrt hpL0, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hpL1)]; ring
  have h_gW_lim : Tendsto (fun T ↦ ∫ ω, gBC (W T ω) ∂P) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ (Fin 2), gBC (Wlim z) ∂(stdGaussian (EuclideanSpace ℝ (Fin 2)))))
      :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hW.forall_aemeasurable
      hW.aemeasurable_limit).mp hW gBC
  rw [h_lim_eq, Metric.tendsto_nhds]; intro ε hε
  let mEp1 := ⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance
  let mTape := ⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mU := ⨆ j, MeasurableSpace.comap (U j) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hmEp1 : mEp1 ≤ mΩ := iSup_le fun s ↦ measurable_iff_comap_le.mp (hep1_meas s)
  have hmTape : mTape ≤ mΩ := iSup_le fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)
  have hmU : mU ≤ mΩ := iSup_le fun j ↦ measurable_iff_comap_le.mp (hU_meas j)
  have hind_ep1U_tape : @Indep Ω (mEp1 ⊔ mU) mTape mΩ P :=
    indep_sup_of_indep_right hmEp1 hmU hmTape (sup_comm mTape mU ▸ hind_ep1_tape_U)
      hind_tape_U.symm
  have hind_ep1Tape_U : @Indep Ω (mEp1 ⊔ mTape) mU mΩ P :=
    indep_sup_of_indep_right hmEp1 hmTape hmU hind_ep1_tape_U hind_tape_U
  have hp2_past : ∀ T, Measurable[mEp1 ⊔ mTape] (p2 T) := fun T ↦ by
    have hpc0 : Measurable[mEp1 ⊔ mTape] (pullCount ep1Act 0 (T / 2)) :=
      (@measurable_pullCount 2 Ω mEp1 ep1Act (T / 2)
        (fun s _ ↦ (comap_measurable (ep1Act s)).mono
          (le_iSup (fun r ↦ MeasurableSpace.comap (ep1Act r) inferInstance) s) le_rfl) 0).mono
        le_sup_left le_rfl
    have heq : p2 T = fun ω ↦ ∑ k ∈ Finset.range (T / 2 + 1),
        if hk : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk).choose ω else 0
        else 0 := by
      ext ω; rw [Finset.sum_eq_single (pullCount ep1Act 0 (T / 2) ω)]
      · rw [dite_eq_left (pullCount_le ep1Act 0 (T / 2) ω), ite_eq_left rfl]
        exact (hp2_local T _ (pullCount_le _ _ _ _)).choose_spec.2 ω rfl
      · intro k _ hk; split_ifs with h1 h2 <;> [exact absurd h2.symm hk; rfl; rfl]
      · exact fun hnot ↦ absurd
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le _ _ _ _))) hnot
    rw [heq]
    refine measurable_finset_sum_wrt (mEp1 ⊔ mTape) (Finset.range (T / 2 + 1)) fun k _ ↦ ?_
    by_cases hk : k ≤ T / 2
    · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
        else 0) = fun ω ↦ if pullCount ep1Act 0 (T / 2) ω = k then
          (hp2_local T k hk).choose ω else 0 from funext fun ω ↦ dite_eq_left hk]
      have hm_le : (⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
          ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
           (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance)) ≤ mEp1 ⊔ mTape :=
        sup_le ((iSup₂_le fun s _ ↦ le_iSup (fun r ↦
          MeasurableSpace.comap (ep1Act r) inferInstance) s).trans le_sup_left)
          ((sup_le (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
              MeasurableSpace.comap (tape p.1 p.2) inferInstance) (0, j))
            (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
              MeasurableSpace.comap (tape p.1 p.2) inferInstance) (1, j))).trans le_sup_right)
      exact measurable_ite_wrt (mEp1 ⊔ mTape)
        (measurableSet_eq_const_wrt (mEp1 ⊔ mTape) hpc0 k)
        ((hp2_local T k hk).choose_spec.1.mono hm_le le_rfl)
        (measurable_const_wrt (mEp1 ⊔ mTape) 0)
    · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
        else 0) = fun _ ↦ (0 : ℝ) from funext fun ω ↦ dite_eq_right hk]
      exact measurable_const_wrt (mEp1 ⊔ mTape) 0
  let X_norm : Fin 2 → ℕ → Ω → ℝ := fun a j ω ↦ (tape a j ω - μ a) / σ a
  have hX_norm_prep : ∀ a : Fin 2, (∀ j, HasLaw (X_norm a j)
        ((ν a).map fun x ↦ (x - μ a) / σ a) P) ∧ iIndepFun (X_norm a) P ∧
      MemLp (X_norm a 0) 2 P ∧ (∫ ω, X_norm a 0 ω ∂P = 0) ∧ Var[X_norm a 0; P] = 1 := fun a ↦ by
    have hlaw : ∀ j, HasLaw (X_norm a j) ((ν a).map fun x ↦ (x - μ a) / σ a) P := fun j ↦
      ⟨((htape_law a j).aemeasurable.sub_const _).div_const _, by
        rw [← (htape_law a j).map_eq, AEMeasurable.map_map_of_aemeasurable
          (by fun_prop) (htape_law a j).aemeasurable]; rfl⟩
    have hdiv : X_norm a 0 = fun ω ↦ (σ a)⁻¹ * (tape a 0 ω - μ a) := by
      ext ω; simp [X_norm, div_eq_inv_mul]
    have hLp : MemLp (X_norm a 0) 2 P :=
      hdiv ▸ (((htape_law a 0).memLp (hmemLp a)).sub (memLp_const _)).const_mul _
    have hmn : ∫ ω, X_norm a 0 ω ∂P = 0 := by
      dsimp [X_norm]; rw [integral_div, integral_sub ((htape_law a 0).integrable
        ((hmemLp a).integrable one_le_two)) (integrable_const _), integral_const,
        probReal_univ, one_smul, (htape_law a 0).integral_eq, hmean a, sub_self, zero_div]
    have hvr : Var[X_norm a 0; P] = 1 := by
      rw [hdiv, variance_const_mul,
        variance_sub_const (htape_law a 0).aemeasurable.aestronglyMeasurable,
        (htape_law a 0).variance_eq, hvar a, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos (hσ a)).ne']
    have hind : iIndepFun (X_norm a) P :=
      (htape_indep.precomp (g := fun j ↦ (a, j)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun _ x ↦ (x - μ a) / σ a) fun _ ↦ (measurable_id.sub_const _).div_const _
    exact ⟨hlaw, hind, hLp, hmn, hvr⟩
  obtain ⟨M₀, hM₀⟩ := charFun_normSum_uniform_tendsto (hX_norm_prep 0).1 (hX_norm_prep 0).2.1
    (hX_norm_prep 0).2.2.1 (hX_norm_prep 0).2.2.2.1 (hX_norm_prep 0).2.2.2.2 (t.ofLp 3)
    (ε / 16) (by positivity)
  obtain ⟨M₁, hM₁⟩ := charFun_normSum_uniform_tendsto (hX_norm_prep 1).1 (hX_norm_prep 1).2.1
    (hX_norm_prep 1).2.2.1 (hX_norm_prep 1).2.2.2.1 (hX_norm_prep 1).2.2.2.2 (t.ofLp 4)
    (ε / 16) (by positivity)
  let M_t : ℝ := (t.ofLp 3) ^ 2 / 2 + (t.ofLp 4) ^ 2 / 2
  let δ : ℝ := ε / (8 * (M_t + 1))
  have hep2_lim := ep2_pullCount_sub_prob_tendsto (ep1Act := ep1Act) hp2_bounds hU_meas hU_law
    hU_indep (sup_le hmEp1 hmTape) hp2_past hind_ep1Tape_U (by positivity : 0 < δ)
  filter_upwards [h_gW_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2)),
    hep2_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / (8 * (M_t + 1)))),
    eventually_ge_atTop (max 2 (2 * max M₀ M₁))] with T hgT hep2T hT_ge
  let m₁ : ℕ := T / 2
  let m₂ : ℕ := T - T / 2
  have hm₂_posR : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let rFun : Ω → ℕ := fun ω ↦ ∑ j ∈ Finset.range m₂, if U j ω ≤ p2 T ω then 1 else 0
  have hrFun_meas : Measurable rFun := Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le (hU_meas j) (hp2_meas T)) measurable_const measurable_const
  have hrFun_le : ∀ ω, rFun ω ≤ m₂ := fun ω ↦
    (Finset.sum_le_sum fun j _ ↦ show (if U j ω ≤ p2 T ω then 1 else 0) ≤ 1 by
      split_ifs <;> norm_num).trans_eq (by simp)
  have hrFun_eq0 : ∀ ω, pullCount (batchedAct p2 ep1Act U T) 0 T ω -
      pullCount ep1Act 0 m₁ ω = rFun ω := fun ω ↦ by
    rw [pullCount_batchedAct_total, Nat.add_sub_cancel_left]
  let E_past : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
    ↑(t.ofLp 0 * Z1 0 T ω + t.ofLp 1 * Z1 1 T ω + t.ofLp 2 * p2 T ω))
  have hE_past_meas : Measurable E_past :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        ((((hZ1_meas 0 T).const_mul _).add ((hZ1_meas 1 T).const_mul _)).add
          ((hp2_meas T).const_mul _))))
  let c0 : ℕ → ℂ := fun r ↦ ∫ ω, Complex.exp (Complex.I *
    ↑(√((r : ℝ) / (m₂ : ℝ)) * t.ofLp 3) * ↑((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, X_norm 0 i ω))
    ∂P
  let c1 : ℕ → ℂ := fun r ↦ ∫ ω, Complex.exp (Complex.I *
    ↑(√(((m₂ - r : ℕ) : ℝ) / (m₂ : ℝ)) * t.ofLp 4) *
      ↑((√((m₂ - r : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (m₂ - r), X_norm 1 i ω)) ∂P
  have hc0_le : ∀ r, ‖c0 r‖ ≤ 1 := fun r ↦ by
    simpa [c0, mul_assoc, ← Complex.ofReal_mul] using norm_integral_exp_I_le_one
      (fun ω ↦ √((r : ℝ) / (m₂ : ℝ)) * t.ofLp 3 *
        ((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, X_norm 0 i ω))
  have hc1_le : ∀ r, ‖c1 r‖ ≤ 1 := fun r ↦ by
    simpa [c1, mul_assoc, ← Complex.ofReal_mul] using norm_integral_exp_I_le_one
      (fun ω ↦ √(((m₂ - r : ℕ) : ℝ) / (m₂ : ℝ)) * t.ofLp 4 *
        ((√((m₂ - r : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (m₂ - r), X_norm 1 i ω))
  let G_prod : Ω → ℂ := fun ω ↦ E_past ω * (c0 (rFun ω) * c1 (rFun ω))
  have hG_int : Integrable G_prod P := Integrable.of_bound
    (hE_past_meas.mul (Measurable.comp (g := fun r ↦ c0 r * c1 r) measurable_from_top
      hrFun_meas)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [norm_mul, show ‖E_past ω‖ = 1 by
        dsimp [E_past]
        rw [show Complex.I * ↑(t.ofLp 0 * Z1 0 T ω + t.ofLp 1 * Z1 1 T ω + t.ofLp 2 * p2 T ω) =
            ↑(t.ofLp 0 * Z1 0 T ω + t.ofLp 1 * Z1 1 T ω + t.ofLp 2 * p2 T ω) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_mul, norm_mul]
      exact (mul_le_mul (hc0_le _) (hc1_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hchar_factor : charFun (P.map (V T)) t = ∫ ω, G_prod ω ∂P := by
    let B : ℕ → ℕ → Set Ω := fun k₀ r ↦ {ω | pullCount ep1Act 0 m₁ ω = k₀ ∧ rFun ω = r}
    have hB_meas : ∀ k₀ r, MeasurableSet (B k₀ r) := fun k₀ r ↦
      ((measurableSet_singleton k₀).preimage
        (measurable_pullCount ep1Act m₁ (fun s _ ↦ hep1_meas s) 0)).inter
        ((measurableSet_singleton r).preimage hrFun_meas)
    have h_part (F : Ω → ℂ) : F = fun ω ↦ ∑ r ∈ Finset.range (m₂ + 1),
        ∑ k₀ ∈ Finset.range (m₁ + 1), (B k₀ r).indicator F ω := by
      ext ω; symm
      rw [Finset.sum_eq_single (rFun ω), Finset.sum_eq_single (pullCount ep1Act 0 m₁ ω)]
      · simp [B]
      · intro k _ hk; simp [B, hk.symm]
      · exact fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le _ _ _ _))) hk
      · intro r _ hr; exact Finset.sum_eq_zero fun k _ ↦ by simp [B, hr.symm]
      · exact fun hr ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hrFun_le ω))) hr
    have hV_int : Integrable (fun ω ↦ Complex.exp (↑(inner ℝ (V T ω) t) * Complex.I)) P :=
      Integrable.of_bound (hexp5.comp_aemeasurable (hV_aem T)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply, integral_map (hV_aem T) hexp5.aestronglyMeasurable]
    conv_lhs =>
      arg 2; ext ω
      rw [congrFun (h_part fun ω ↦ Complex.exp (↑(inner ℝ (V T ω) t) * Complex.I)) ω]
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun k₀ _ ↦
      hV_int.indicator (hB_meas k₀ r)]
    calc ∑ r ∈ Finset.range (m₂ + 1), ∫ ω, ∑ k₀ ∈ Finset.range (m₁ + 1),
          (B k₀ r).indicator (fun ω ↦ Complex.exp (↑(inner ℝ (V T ω) t) * Complex.I)) ω ∂P
        = ∑ r ∈ Finset.range (m₂ + 1), ∑ k₀ ∈ Finset.range (m₁ + 1),
            (∫ ω, (B k₀ r).indicator E_past ω ∂P) * (c0 r * c1 r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [integral_finsetSum _ fun k₀ _ ↦ hV_int.indicator (hB_meas k₀ r)]
          exact Finset.sum_congr rfl fun k₀ hk₀ ↦ batchedFiveTuple_kr_factor hep1_meas htape_meas
            htape_law htape_indep hU_meas hind_ep1U_tape hp2_local t T k₀ r
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀))
      _ = ∑ r ∈ Finset.range (m₂ + 1), ∑ k₀ ∈ Finset.range (m₁ + 1),
            ∫ ω, (B k₀ r).indicator G_prod ω ∂P := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k₀ _ ↦ ?_
          rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : ω ∈ B k₀ r
          · simp [hω, G_prod, hω.2]
          · simp [hω]
      _ = ∫ ω, G_prod ω ∂P := by
          have h_in (r : ℕ) : ∑ k₀ ∈ Finset.range (m₁ + 1), ∫ ω, (B k₀ r).indicator G_prod ω ∂P =
              ∫ ω, ∑ k₀ ∈ Finset.range (m₁ + 1), (B k₀ r).indicator G_prod ω ∂P :=
            (integral_finsetSum _ fun k₀ _ ↦ hG_int.indicator (hB_meas k₀ r)).symm
          simp_rw [h_in]
          rw [← integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun k₀ _ ↦
            hG_int.indicator (hB_meas k₀ r)]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ (congrFun (h_part G_prod) ω).symm)
  let E_bad : Set Ω := {ω | δ ≤ |(rFun ω : ℝ) / (m₂ : ℝ) - p2 T ω|}
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (((measurable_from_top.comp hrFun_meas).div_const _).sub (hp2_meas T)))
  have h_diff_bound : ∀ ω, ‖G_prod ω - gBC (W T ω)‖ ≤
      ε / 8 + (E_bad.indicator (fun _ ↦ M_t) ω + M_t * δ) := fun ω ↦ by
    have hgW : gBC (W T ω) = E_past ω * Complex.exp
        (-((p2 T ω * (t.ofLp 3) ^ 2 / 2 + (1 - p2 T ω) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ)) := by
      have hcl : clamp01 (p2 T ω) = p2 T ω := by
        dsimp [clamp01]; rw [min_eq_right (hp2_bounds T ω).2, max_eq_right (hp2_bounds T ω).1]
      simp [gBC, gFun, W, E_past, hcl]
    rw [hgW, show G_prod ω = E_past ω * (c0 (rFun ω) * c1 (rFun ω)) from rfl, ← mul_sub, norm_mul]
    have hEp_norm : ‖E_past ω‖ = 1 := by
      dsimp [E_past]
      rw [show Complex.I * ↑(t.ofLp 0 * Z1 0 T ω + t.ofLp 1 * Z1 1 T ω + t.ofLp 2 * p2 T ω) =
          ↑(t.ofLp 0 * Z1 0 T ω + t.ofLp 1 * Z1 1 T ω + t.ofLp 2 * p2 T ω) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hEp_norm, one_mul]
    let r := rFun ω; have hr_le : r ≤ m₂ := hrFun_le ω
    let q : ℝ := (r : ℝ) / (m₂ : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one hm₂_posR).mpr (Nat.cast_le.mpr hr_le)
    have h1q : ((m₂ - r : ℕ) : ℝ) / (m₂ : ℝ) = 1 - q := by
      rw [Nat.cast_sub hr_le, sub_div, div_self hm₂_posR.ne']
    let e0 : ℂ := Complex.exp (-((q * (t.ofLp 3) ^ 2 / 2 : ℝ) : ℂ))
    let e1 : ℂ := Complex.exp (-(((1 - q) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ))
    let ep : ℂ := Complex.exp
      (-((p2 T ω * (t.ofLp 3) ^ 2 / 2 + (1 - p2 T ω) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ))
    have h0_lt : ‖c0 r - e0‖ < ε / 16 := hM₀ m₂ (by omega) r hr_le
    have h1_lt : ‖c1 r - e1‖ < ε / 16 := by
      simpa only [c1, e1, h1q] using hM₁ m₂ (by omega) (m₂ - r) (Nat.sub_le _ _)
    have he1_norm : ‖e1‖ ≤ 1 := by
      dsimp [e1]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg _)) (by positivity)))
    have h_clt : ‖c0 r * c1 r - e0 * e1‖ < ε / 8 := calc
      ‖c0 r * c1 r - e0 * e1‖ = ‖c0 r * (c1 r - e1) + (c0 r - e0) * e1‖ := by congr 1; ring
      _ ≤ ‖c0 r‖ * ‖c1 r - e1‖ + ‖c0 r - e0‖ * ‖e1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * ‖c1 r - e1‖ + ‖c0 r - e0‖ * 1 := add_le_add
          (mul_le_mul_of_nonneg_right (hc0_le r) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left he1_norm (norm_nonneg _))
      _ < ε / 8 := by linarith
    have h_conc : ‖e0 * e1 - ep‖ ≤ M_t * |q - p2 T ω| := by
      have hmul : e0 * e1 = Complex.exp
          (-((q * (t.ofLp 3) ^ 2 / 2 + (1 - q) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ)) := by
        dsimp [e0, e1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hmul, show ep = Complex.exp (-((p2 T ω * (t.ofLp 3) ^ 2 / 2 +
          (1 - p2 T ω) * (t.ofLp 4) ^ 2 / 2 : ℝ) : ℂ)) from rfl, ← Complex.ofReal_neg,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      refine (abs_exp_neg_sub_exp_neg_le
        (add_nonneg (div_nonneg (mul_nonneg hq0 (sq_nonneg _)) (by positivity))
          (div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg _)) (by positivity)))
        (add_nonneg (div_nonneg (mul_nonneg (hp2_bounds T ω).1 (sq_nonneg _)) (by positivity))
          (div_nonneg (mul_nonneg (sub_nonneg.mpr (hp2_bounds T ω).2) (sq_nonneg _))
            (by positivity)))).trans ?_
      rw [show (q * (t.ofLp 3) ^ 2 / 2 + (1 - q) * (t.ofLp 4) ^ 2 / 2) -
          (p2 T ω * (t.ofLp 3) ^ 2 / 2 + (1 - p2 T ω) * (t.ofLp 4) ^ 2 / 2) =
          ((t.ofLp 3) ^ 2 / 2 - (t.ofLp 4) ^ 2 / 2) * (q - p2 T ω) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)),
          abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))])) (abs_nonneg _)
    have h_conc2 : M_t * |q - p2 T ω| ≤ E_bad.indicator (fun _ ↦ M_t) ω + M_t * δ := by
      have hM_nn : 0 ≤ M_t := by positivity
      by_cases hmem : ω ∈ E_bad
      · rw [Set.indicator_of_mem hmem]
        have hq_sub1 : |q - p2 T ω| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hp2_bounds T ω).1, (hp2_bounds T ω).2]
        have := mul_le_mul_of_nonneg_left hq_sub1 hM_nn
        linarith [mul_nonneg hM_nn (by positivity : 0 ≤ δ)]
      · rw [Set.indicator_of_notMem hmem, zero_add]
        simp only [E_bad, Set.mem_ofPred_eq, not_le] at hmem
        exact mul_le_mul_of_nonneg_left hmem.le hM_nn
    exact (norm_sub_le_norm_sub_add_norm_sub (c0 r * c1 r) (e0 * e1) ep).trans
      (add_le_add h_clt.le (h_conc.trans h_conc2))
  have h_int2 : Integrable (fun ω ↦ gBC (W T ω)) P := Integrable.of_bound
    (gBC.continuous.measurable.comp ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
      (Measurable.of_eval fun i ↦ by fin_cases i <;> first
        | exact hZ1_meas 0 T | exact hZ1_meas 1 T | exact hp2_meas T))).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ hg_bdd _)
  have h_err_lt : ‖charFun (P.map (V T)) t - ∫ ω, gBC (W T ω) ∂P‖ < ε / 2 := by
    rw [hchar_factor, ← integral_sub hG_int h_int2]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hi1 : Integrable (fun _ : Ω ↦ ε / 8) P := integrable_const _
    have hi2 : Integrable (E_bad.indicator (fun _ : Ω ↦ M_t)) P :=
      (integrable_const _).indicator hE_bad_meas
    have hi3 : Integrable (fun _ : Ω ↦ M_t * δ) P := integrable_const _
    have h_int_bound :
        ∫ x, (ε / 8 + (E_bad.indicator (fun _ ↦ M_t) x + M_t * δ)) ∂P =
          ε / 8 + (P.real E_bad * M_t + M_t * δ) := by
      rw [integral_add (f := fun _ : Ω ↦ ε / 8)
          (g := fun x ↦ E_bad.indicator (fun _ ↦ M_t) x + M_t * δ) hi1 (hi2.add hi3),
        integral_add (f := E_bad.indicator (fun _ ↦ M_t)) (g := fun _ ↦ M_t * δ) hi2 hi3,
        integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_bad_meas,
        smul_eq_mul, integral_const, probReal_univ, one_smul]
    refine (integral_mono (hG_int.sub h_int2).norm (hi1.add (hi2.add hi3)) h_diff_bound).trans_lt
      ?_
    dsimp only [Pi.add_apply]
    rw [h_int_bound]
    have hP_bad : P.real E_bad < ε / (8 * (M_t + 1)) := by
      have hE_eq : E_bad = {ω | δ ≤ |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
          pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / ((T - T / 2 : ℕ) : ℝ) - p2 T ω|} := by
        ext ω; simp only [E_bad, Set.mem_ofPred_eq, ← hrFun_eq0]; rfl
      rw [hE_eq]; exact hep2T
    have hM_nn : 0 ≤ M_t := by positivity
    have hM1_pos : (0 : ℝ) < M_t + 1 := by positivity
    have hdiv_lt : M_t / (M_t + 1) < 1 := (div_lt_one hM1_pos).mpr (by linarith)
    have h1 : P.real E_bad * M_t < ε / 8 := calc
      P.real E_bad * M_t ≤ (ε / (8 * (M_t + 1))) * M_t := mul_le_mul_of_nonneg_right hP_bad.le hM_nn
      _ = ε / 8 * (M_t / (M_t + 1)) := by field_simp [hM1_pos.ne']
      _ < ε / 8 * 1 := mul_lt_mul_of_pos_left hdiv_lt (by positivity)
      _ = ε / 8 := mul_one _
    have h2 : M_t * δ < ε / 8 := calc
      M_t * δ = ε / 8 * (M_t / (M_t + 1)) := by dsimp [δ]; field_simp [hM1_pos.ne']
      _ < ε / 8 * 1 := mul_lt_mul_of_pos_left hdiv_lt (by positivity)
      _ = ε / 8 := mul_one _
    linarith
  rw [Complex.dist_eq] at hgT ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω, gBC (W T ω) ∂P) _).trans_lt
    (by linarith)

end JointBatchedCLT

end Papers.arxiv_2511_18750
