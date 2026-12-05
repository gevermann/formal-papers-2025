module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate
public import Papers.arxiv_2501_14660.McKeanWellPosedness
public import Papers.arxiv_2501_14660.ObjectiveDrift
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.Probability.Moments.Chebyshev

/-!
# Propagation of Chaos, Empirical Wasserstein Convergence, and Exchangeable Cauchy Estimates

Empirical LLN/SLLN on `Torus d`, pathwise propagation of chaos (`Theorem 2.2`), empirical `W₂²`
convergence (`Lemma 2.1`) for `d > 4`, and dimension-free `O(1 / N)` pathwise, exchangeable Cauchy
`(N₂⁻¹ - N₁⁻¹)`, and `L²(Ω, C([0, T], Torus d))` limits for `moeDrift` (`Section 3`). Proved
under standard Lean axioms.

## Source correspondence

* Section 2.3 (`thmpropchaos`, `convergencelem`): `tendsto_integral_empiricalTorusMeasure_L2`,
  `tendsto_integral_empiricalTorusMeasure_prob`, `tendsto_empiricalTorusMeasure_init_L2`,
  `ae_tendsto_integral_empiricalTorusMeasure_of_sequence`,
  `ae_tendsto_empiricalTorusMeasure_of_sequence`,
  `exists_pathwisePropagationOfChaos_of_isGloballyLipschitzDrift`,
  `integral_wassersteinDist_sq_empirical_le_of_pointwise`,
  `integral_wassersteinDist_sq_empirical_le`,
  `tendsto_empiricalTorusMeasure_in_prob_of_integral_sq`.
* Section 3 (`stimaL2`, `seq`): `integral_sup_moe_particle_sub_mcKean_sq_le_inv`,
  `integral_sup_moe_particle_sub_particle_sq_le`, `tendsto_moe_particle_L2_sup_mcKean`.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal Interval BoundedContinuousFunction

/-! ### Shared Grönwall, Cauchy–Schwarz, Fubini, and variance helpers -/

private noncomputable def clampT (T t : ℝ) : ℝ := max 0 (min T t)
private theorem cont_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_const.min continuous_id)
private theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
private theorem clampT_id {T t : ℝ} (ht : t ∈ Icc 0 T) : clampT T t = t := by
  simp [clampT, min_eq_right ht.2, max_eq_right ht.1]
private theorem meas_at_clamp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {T : ℝ}
    {f : ℝ → Ω → α} (hf : Measurable fun p : ℝ × Ω ↦ f (clampT T p.1) p.2) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Measurable (f t) :=
  (funext fun _ ↦ by rw [clampT_id ht] : (fun ω ↦ f (clampT T t) ω) = f t) ▸
    hf.comp (measurable_const.prodMk measurable_id)
private theorem abs_sub_le_of_abs {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M :=
  abs_le.mpr ⟨by linarith [abs_le.mp ha, abs_le.mp hb], by linarith [abs_le.mp ha, abs_le.mp hb]⟩
private theorem abs_int_prob_le {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    {g : α → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) : |∫ x, g x ∂(ν : Measure α)| ≤ M := by
  have h : ‖∫ x, g x ∂(ν : Measure α)‖ ≤ M * (ν : Measure α).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ by simpa using hM x)
  simpa [Real.norm_eq_abs, probReal_univ] using h
private theorem norm_torus_sub_sq_le {d : ℕ} (x y : Torus d) :
    ‖x - y‖ ^ 2 ≤ (2 * d * Real.pi) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using dist_torus_le x y) 2
private theorem int_nn_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ) {f : Ω → ℝ} (hm : AEMeasurable f P)
    (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) : Integrable f P :=
  Integrable.of_bound hm.aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (hb ω).1).symm ▸ (hb ω).2)
private theorem int_sq_of_bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ) {g : Ω → ℝ} (hg : AEMeasurable g P)
    (hbd : ∀ ω, |g ω| ≤ B) : Integrable (fun ω ↦ g ω ^ 2) P :=
  int_nn_of_le P (B ^ 2) (hg.pow_const 2) fun ω ↦
    ⟨sq_nonneg _, (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 2)⟩
private theorem int_torus_sq_diff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F G : Ω → Torus d} (hF : AEMeasurable F P)
    (hG : AEMeasurable G P) : Integrable (fun ω ↦ ‖F ω - G ω‖ ^ 2) P :=
  int_sq_of_bd P (2 * d * Real.pi) (hF.sub hG).norm fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]; simpa [dist_eq_norm] using dist_torus_le (F ω) (G ω)
private theorem int_w2_sq {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → Fin N → Torus d} (hX : AEMeasurable X P)
    (ν : Ω → ProbabilityMeasure (Torus d)) (hν : AEMeasurable ν P) :
    Integrable (fun ω ↦ wassersteinDist 2 (empiricalTorusMeasure (X ω)) (ν ω) ^ 2) P :=
  int_sq_of_bd P (2 * d * Real.pi) ((by simpa only [wassersteinDist_def] using
    (TauCeti.measurable_wassersteinEDist (X := Torus d) 2).ennreal_toReal : Measurable fun q :
      ProbabilityMeasure (Torus d) × ProbabilityMeasure (Torus d) ↦ wassersteinDist 2 q.1 q.2
    ).comp_aemeasurable (((measurable_empiricalTorusMeasure d N).comp_aemeasurable hX).prodMk hν))
    fun _ ↦ (abs_of_nonneg (wassersteinDist_nonneg 2 _ _)).symm ▸
      wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _
private theorem sq_le_2sum {a b x : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b) :
    x ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
  (pow_le_pow_left₀ hx h 2).trans (by nlinarith [sq_nonneg (a - b)])
private theorem sq_le_3sum {a b c x : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b + c) :
    x ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := (pow_le_pow_left₀ hx h 2).trans
  (by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)])
private theorem sq_le_4sum (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
private theorem int_add4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P)
    {a₁ a₂ a₃ a₄ : ℝ} (h₁' : ∫ ω, f₁ ω ∂P ≤ a₁) (h₂' : ∫ ω, f₂ ω ∂P ≤ a₂)
    (h₃' : ∫ ω, f₃ ω ∂P ≤ a₃) (h₄' : ∫ ω, f₄ ω ∂P ≤ a₄) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂P ≤ a₁ + a₂ + a₃ + a₄ := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]; linarith
private theorem tendsto_mul_nat_add_inv (C : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ C * ((n + k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Pi.inv_apply, add_assoc, mul_zero] using
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat (k + 1))).inv_tendsto_atTop.const_mul C
private theorem ii_Icc {E : Type*} [NormedAddCommGroup E] {T t : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t :=
  (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
private theorem ii_add3 {T t : ℝ} (ht : t ∈ Icc 0 T) {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContinuousOn f₁ (Icc 0 T)) (h₂ : ContinuousOn f₂ (Icc 0 T))
    (h₃ : ContinuousOn f₃ (Icc 0 T)) (c₁ c₂ c₃ : ℝ) :
    ∫ s in (0 : ℝ)..t, (c₁ * f₁ s + c₂ * f₂ s + c₃ * f₃ s) = c₁ * (∫ s in (0 : ℝ)..t, f₁ s) +
      c₂ * (∫ s in (0 : ℝ)..t, f₂ s) + c₃ * (∫ s in (0 : ℝ)..t, f₃ s) := by
  rw [intervalIntegral.integral_add (((ii_Icc h₁ ht).const_mul _).add
      ((ii_Icc h₂ ht).const_mul _)) ((ii_Icc h₃ ht).const_mul _),
    intervalIntegral.integral_add ((ii_Icc h₁ ht).const_mul _) ((ii_Icc h₂ ht).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
private theorem contOn_drift_emp {d N : ℕ} [NeZero N]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hb : IsGloballyLipschitzDrift b C) {x : ℝ → Fin N → Torus d}
    (hx : ∀ j, ContinuousOn (fun s ↦ x s j) (Icc 0 T)) (k : Fin N) :
    ContinuousOn (fun s ↦ b (x s k, empiricalTorusMeasure (x s))) (Icc 0 T) :=
  hb.continuous.comp_continuousOn ((hx k).prodMk
    ((continuous_empiricalTorusMeasure d N).comp_continuousOn (continuousOn_pi.mpr hx)))
private theorem norm_toTorus_sub_int_sq_le {d : ℕ} {t T : ℝ} (ht : t ∈ Icc 0 T)
    {γ₁ γ₂ : ℝ → Torus d} {x₀ : Torus d} {w₁ w₂ : ℝ → TangentL1 d}
    (hw₁ : ContinuousOn w₁ (Icc 0 T)) (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (h₁ : γ₁ t = x₀ + toTorus d (∫ s in (0 : ℝ)..t, w₁ s))
    (h₂ : γ₂ t = x₀ + toTorus d (∫ s in (0 : ℝ)..t, w₂ s)) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (hbd : ∀ s ∈ Icc 0 t, ‖w₁ s - w₂ s‖ ^ 2 ≤ g s) :
    ‖γ₁ t - γ₂ t‖ ^ 2 ≤ T * ∫ s in (0 : ℝ)..t, g s := by
  have hw := (hw₁.sub hw₂).mono (Icc_subset_Icc_right ht.2)
  have h2 : IntegrableOn (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) (Ioc 0 t) volume :=
    (hw.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun s ↦ ‖w₁ s - w₂ s‖) (Ioc 0 t) measure_Ioc_lt_top.ne h2
  rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1,
    Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.1] at hcs
  have hsub : γ₁ t - γ₂ t = toTorus d (∫ s in (0 : ℝ)..t, (w₁ s - w₂ s)) := by
    rw [h₁, h₂, add_sub_add_left_eq_sub, ← map_sub,
      intervalIntegral.integral_sub (ii_Icc hw₁ ht) (ii_Icc hw₂ ht)]
  exact (((pow_le_pow_left₀ (norm_nonneg _) (hsub ▸ (norm_toTorus_le _).trans
    (intervalIntegral.norm_integral_le_integral_norm ht.1)) 2).trans hcs).trans
    (mul_le_mul_of_nonneg_right ht.2 (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      sq_nonneg _))).trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1
    ((hw.norm.pow 2).intervalIntegrable_of_Icc ht.1) hg hbd) (ht.1.trans ht.2))
private theorem ii_prod_helpers {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {t T B : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → Ω → ℝ}
    (hg_m : Measurable fun p : ℝ × Ω ↦ g (clampT T p.1) p.2)
    (hg_b : ∀ s ∈ Icc 0 T, ∀ ω, |g s ω| ≤ B) :
    (∫ ω, (∫ s in (0 : ℝ)..t, g s ω) ∂P = ∫ s in (0 : ℝ)..t, (∫ ω, g s ω ∂P)) ∧
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, g s ω) P ∧
      IntervalIntegrable (fun s ↦ ∫ ω, g s ω ∂P) volume 0 t := by
  let gc : ℝ → Ω → ℝ := fun s ω ↦ g (clampT T s) ω
  have : IsFiniteMeasure (volume.restrict (Ι 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (Function.uncurry gc) ((volume.restrict (Ι 0 t)).prod P) :=
    Integrable.of_bound hg_m.aestronglyMeasurable B (Eventually.of_forall fun p ↦
      (Real.norm_eq_abs _).symm ▸ hg_b _ (clampT_mem (ht.1.trans ht.2) p.1) p.2)
  have hcg : ∀ s ∈ uIcc 0 t, ∀ ω, gc s ω = g s ω := fun s hs ω ↦ by
    rw [uIcc_of_le ht.1] at hs; simp [gc, clampT_id ⟨hs.1, hs.2.trans ht.2⟩]
  have hcongr : ∀ ω, (∫ s in (0 : ℝ)..t, gc s ω) = ∫ s in (0 : ℝ)..t, g s ω := fun ω ↦
    intervalIntegral.integral_congr fun s hs ↦ hcg s hs ω
  have hp := hint.integral_prod_left; rw [uIoc_of_le ht.1] at hp
  refine ⟨(integral_congr_ae (Eventually.of_forall hcongr)).symm.trans
      ((intervalIntegral_integral_swap hint).symm.trans
        (intervalIntegral.integral_congr fun s hs ↦ by simp_rw [hcg s hs])),
    hint.integral_prod_right.congr (Eventually.of_forall fun ω ↦ by
      change (∫ s in Ι 0 t, gc s ω) = _; rw [uIoc_of_le ht.1,
        ← intervalIntegral.integral_of_le ht.1, hcongr ω]),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hp.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        simp [gc, clampT_id ⟨hs.1.le, hs.2.trans ht.2⟩]))⟩

private theorem gronwall_sup_of_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T B_u B_r c A B : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {u r : ℝ → Ω → ℝ} (hu_c : ∀ ω, ContinuousOn (fun t ↦ u t ω) (Icc 0 T))
    (hr_c : ∀ ω, ContinuousOn (fun t ↦ r t ω) (Icc 0 T))
    (hu_m : Measurable fun p : ℝ × Ω ↦ u (clampT T p.1) p.2)
    (hr_m : Measurable fun p : ℝ × Ω ↦ r (clampT T p.1) p.2)
    (hu_b : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ u t ω ∧ u t ω ≤ B_u)
    (hr_b : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ r t ω ∧ r t ω ≤ B_r)
    (hpt : ∀ ω, ∀ t ∈ Icc 0 T, u t ω ≤ ∫ s in (0 : ℝ)..t, (c * u s ω + r s ω))
    (hr_int : ∀ s ∈ Icc 0 T, ∫ ω, r s ω ∂P ≤ A * (∫ ω, u s ω ∂P) + B) :
    (∀ t ∈ Icc 0 T, ∫ ω, u t ω ∂P ≤ T * B * Real.exp ((c + A) * T)) ∧
    ∫ ω, (⨆ t : Icc 0 T, u t.1 ω) ∂P ≤ T * ((c + A) * T * Real.exp ((c + A) * T) + 1) * B := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
  let u_int : ℝ → ℝ := fun t ↦ ∫ ω, u t ω ∂P; let f : ℝ → Ω → ℝ := fun s ω ↦ c * u s ω + r s ω
  have hu_mt : ∀ {t}, t ∈ Icc 0 T → Measurable (u t) := fun ht ↦ meas_at_clamp hu_m ht
  have hu_ic : ContinuousOn u_int (Icc 0 T) := fun t₀ ht₀ ↦
    tendsto_integral_filter_of_dominated_convergence (F := fun t ω ↦ u t ω) (f := u t₀)
      (fun _ ↦ B_u) (eventually_nhdsWithin_of_forall fun _ ht ↦ (hu_mt ht).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun t ht ↦ Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg (hu_b t ht ω).1).symm ▸ (hu_b t ht ω).2)
      (integrable_const B_u) (Eventually.of_forall fun ω ↦ (hu_c ω t₀ ht₀).tendsto)
  have hf_bd : ∀ s ∈ Icc 0 T, ∀ ω, 0 ≤ f s ω ∧ f s ω ≤ c * B_u + B_r := fun s hs ω ↦
    ⟨add_nonneg (mul_nonneg hc (hu_b s hs ω).1) (hr_b s hs ω).1,
      add_le_add (mul_le_mul_of_nonneg_left (hu_b s hs ω).2 hc) (hr_b s hs ω).2⟩
  have hf_il : ∀ s ∈ Icc 0 T, ∫ ω, f s ω ∂P ≤ (c + A) * u_int s + B := fun s hs ↦ by
    rw [integral_add ((int_nn_of_le P B_u (hu_mt hs).aemeasurable (hu_b s hs)).const_mul c)
      (int_nn_of_le P B_r (meas_at_clamp hr_m hs).aemeasurable (hr_b s hs)), integral_const_mul]
    linarith [hr_int s hs]
  have hu_gron : ∀ t ∈ Icc 0 T, u_int t ≤ T * B + (c + A) * ∫ s in (0 : ℝ)..t, u_int s :=
    fun t ht ↦ by
      obtain ⟨hswap, hfo, hfs⟩ := ii_prod_helpers P ht ((hu_m.const_mul c).add hr_m)
        fun s hs ω ↦ (abs_of_nonneg (hf_bd s hs ω).1).symm ▸ (hf_bd s hs ω).2
      have h1 := (integral_mono (int_nn_of_le P B_u (hu_mt ht).aemeasurable (hu_b t ht)) hfo
        (hpt · t ht)).trans_eq hswap
      have h2 := (intervalIntegral.integral_mono_on ht.1 hfs (((ii_Icc hu_ic ht).const_mul
        (c + A)).add intervalIntegrable_const) fun s hs ↦ hf_il s ⟨hs.1, hs.2.trans ht.2⟩
        ).trans_eq (by rw [intervalIntegral.integral_add ((ii_Icc hu_ic ht).const_mul _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul])
      linarith [h1.trans h2, mul_le_mul_of_nonneg_left ht.2 hB]
  have hu_bd' : ∀ s ∈ Icc 0 T, u_int s ≤ T * B * Real.exp ((c + A) * T) := fun s hs ↦
    (TauCeti.le_mul_exp_of_le_add_mul_integral hu_ic (add_nonneg hc hA) hu_gron s hs).trans <| by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs.2 (add_nonneg hc hA))) (mul_nonneg hT.le hB)
  refine ⟨hu_bd', ?_⟩; obtain ⟨hswap_T, hfo_T, hfs_T⟩ := ii_prod_helpers P ⟨hT.le, le_rfl⟩
    ((hu_m.const_mul c).add hr_m) fun s hs ω ↦
      (abs_of_nonneg (hf_bd s hs ω).1).symm ▸ (hf_bd s hs ω).2
  have hsup_le : ∀ ω, (⨆ t : Icc 0 T, u t.1 ω) ≤ ∫ s in (0 : ℝ)..T, f s ω := fun ω ↦
    ciSup_le fun t ↦ (hpt ω t.1 t.2).trans <| by
      have hfc : ContinuousOn (fun s ↦ f s ω) (Icc 0 T) :=
        (continuousOn_const.mul (hu_c ω)).add (hr_c ω)
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_Icc hfc t.2)
        ((hfc.mono (Icc_subset_Icc t.2.1 le_rfl)).intervalIntegrable_of_Icc t.2.2)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg t.2.2 fun s hs ↦
        (hf_bd s ⟨t.2.1.trans hs.1, hs.2⟩ ω).1)
  have hsup_int : Integrable (fun ω ↦ ⨆ t : Icc 0 T, u t.1 ω) P := by
    obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
    have : Countable S := hS_cnt.to_subtype
    have hsup_eq : ∀ ω, (⨆ t : Icc 0 T, u t.1 ω) = ⨆ s : S, u s.1.1 ω := fun ω ↦
      (hS_dense.ciSup' (continuousOn_iff_continuous_domRestrict.mp (hu_c ω))).symm
    exact int_nn_of_le P B_u (by simp_rw [hsup_eq]; exact AEMeasurable.iSup fun (s : S) ↦
      (hu_mt s.1.2).aemeasurable) fun ω ↦ ⟨Real.iSup_nonneg fun (t : Icc 0 T) ↦
        (hu_b t.1 t.2 ω).1, ciSup_le fun t ↦ (hu_b t.1 t.2 ω).2⟩
  exact (((integral_mono hsup_int hfo_T hsup_le).trans_eq hswap_T).trans
    (intervalIntegral.integral_mono_on hT.le hfs_T (intervalIntegrable_const (c := (c + A) *
      (T * B * Real.exp ((c + A) * T)) + B)) fun s hs ↦ (hf_il s hs).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hu_bd' s hs) (add_nonneg hc hA)) le_rfl))).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)

private theorem int_sum_mul_sub_sq_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Fin N → Ω → ℝ} (hY_i : iIndepFun Y P)
    (hY_m : ∀ i, AEMeasurable (Y i) P) {M m : ℝ} (hY_b : ∀ i ω, |Y i ω| ≤ M)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = m) (c : Fin N → ℝ) :
    ∫ ω, (∑ i : Fin N, c i * (Y i ω - m)) ^ 2 ∂P ≤ M ^ 2 * ∑ i : Fin N, c i ^ 2 := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ c i * (Y i ω - m)
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦ Integrable.of_bound
    (hY_m i).aestronglyMeasurable M (Eventually.of_forall fun ω ↦ by simpa using hY_b i ω)
  have hZ_lp : ∀ i, MemLp (Z i) 2 P := fun i ↦ MemLp.of_bound
    (((hY_m i).sub_const m).const_mul (c i)).aestronglyMeasurable (|c i| * (M + |m|))
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [Z]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (Y i ω) m, hY_b i ω]) (abs_nonneg _))
  have hsum_mean : ∫ ω, (∑ i : Fin N, Z i ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hZ_lp i).integrable one_le_two]
    simp [Z, integral_const_mul, integral_sub (hY_int _) (integrable_const m), hY_mean,
      probReal_univ]
  rw [show (fun ω ↦ (∑ i : Fin N, c i * (Y i ω - m)) ^ 2) = fun ω ↦ (∑ i : Fin N, Z i ω) ^ 2
      from rfl, ← variance_of_integral_eq_zero (Finset.aemeasurable_fun_sum Finset.univ
        fun i _ ↦ ((hY_m i).sub_const m).const_mul (c i)) hsum_mean, variance_fun_sum hZ_lp]
  have hcov : ∀ i j : Fin N, i ≠ j → cov[Z i, Z j; P] = 0 := fun i j hij ↦
    ((hY_i.indepFun hij).comp (measurable_const.mul (measurable_id.sub measurable_const))
      (measurable_const.mul (measurable_id.sub measurable_const))).covariance_eq_zero
      (hZ_lp i) (hZ_lp j)
  calc ∑ i : Fin N, ∑ j : Fin N, cov[Z i, Z j; P] = ∑ i : Fin N, Var[Z i; P] :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single i (fun j _ hji ↦ hcov i j hji.symm)
        (by simp)).trans (covariance_self (hZ_lp i).aemeasurable)
    _ ≤ ∑ i : Fin N, c i ^ 2 * M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      dsimp [Z]; rw [variance_const_mul, variance_sub_const (hY_m i).aestronglyMeasurable m]
      exact mul_le_mul_of_nonneg_left ((variance_le_sq_of_bounded (Eventually.of_forall fun ω ↦
        abs_le.mp (hY_b i ω)) (hY_m i)).trans_eq (by ring)) (sq_nonneg _)
    _ = M ^ 2 * ∑ i : Fin N, c i ^ 2 := by rw [← Finset.sum_mul, mul_comm]
private theorem int_emp_sub_sq_le {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ProbabilityMeasure (Torus d))
    {X : Fin N → Ω → Torus d} (hX_i : iIndepFun X P)
    (hX_l : ∀ i : Fin N, HasLaw (X i) (ν : Measure (Torus d)) P) {g : Torus d → ℝ}
    (hg_m : Measurable g) {M : ℝ} (hg_b : ∀ θ, |g θ| ≤ M) :
    ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (fun i ↦ X i ω) : Measure (Torus d)) -
      ∫ θ, g θ ∂(ν : Measure (Torus d))) ^ 2 ∂P ≤ M ^ 2 / N := by
  set m : ℝ := ∫ θ, g θ ∂(ν : Measure (Torus d))
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrew : ∀ ω, ∫ θ, g θ ∂(empiricalTorusMeasure (fun i ↦ X i ω) : Measure (Torus d)) - m =
      ∑ i : Fin N, (N : ℝ)⁻¹ * (g (X i ω) - m) := fun ω ↦ by
    rw [integral_empiricalTorusMeasure, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc ((N : ℝ)⁻¹), inv_mul_cancel₀ hN_ne, one_mul]
  simp_rw [hrew]; refine (int_sum_mul_sub_sq_le P (hX_i.comp (fun _ ↦ g) fun _ ↦ hg_m)
    (fun i ↦ hg_m.comp_aemeasurable (hX_l i).aemeasurable) (fun i ω ↦ hg_b (X i ω))
    (fun i ↦ (hX_l i).integral_comp hg_m.aestronglyMeasurable) (fun _ ↦ (N : ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_ne]
private theorem tendsto_prob_gt_of_int_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hY_i : ∀ n, Integrable (fun ω ↦ Y n ω ^ 2) P) (hY_b : ∀ n, ∫ ω, Y n ω ^ 2 ∂P ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε < Y n ω}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero, zero_div] using ENNReal.tendsto_ofReal (hr.div_const _))
    (fun _ ↦ bot_le) fun n ↦ TauCeti.meas_gt_le_div_sq_of_integral_sq_le (hY_i n) (hY_b n) hε

/-! ### Initial empirical measure weak convergence -/

/-- Quantitative `L²` LLN for bounded measurable test integrals against empirical measures. -/
theorem tendsto_integral_empiricalTorusMeasure_L2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P)
    {g : Torus d → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ θ, |g θ| ≤ M) :
    (∀ (N : ℕ) [NeZero N], ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ₀ N ω) : Measure (Torus d))
        - ∫ θ, g θ ∂(μ₀ : Measure (Torus d))) ^ 2 ∂P ≤ (2 * M) ^ 2 / N) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ₀ (n + 1) ω) :
        Measure (Torus d)) - ∫ θ, g θ ∂(μ₀ : Measure (Torus d))) ^ 2 ∂P) atTop (𝓝 0) := by
  have hbd : ∀ (N : ℕ) [NeZero N], ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ₀ N ω) :
      Measure (Torus d)) - ∫ θ, g θ ∂(μ₀ : Measure (Torus d))) ^ 2 ∂P ≤ (2 * M) ^ 2 / N :=
    fun N _ ↦ (int_emp_sub_sq_le P μ₀ (hΘ₀_indep N) (hΘ₀_law N) hg_meas hg_bd).trans
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M]) (Nat.cast_nonneg N))
  exact ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using tendsto_mul_nat_add_inv ((2 * M) ^ 2) 0)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ hbd (n + 1)⟩

/-- Convergence in probability of bounded measurable test integrals against empirical measures. -/
theorem tendsto_integral_empiricalTorusMeasure_prob {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P)
    {g : Torus d → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ θ, |g θ| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε <
      |∫ θ, g θ ∂(empiricalTorusMeasure (Θ₀ (n + 1) ω) : Measure (Torus d)) -
        ∫ θ, g θ ∂(μ₀ : Measure (Torus d))|}) atTop (𝓝 0) := by
  have hL2 := tendsto_integral_empiricalTorusMeasure_L2 P μ₀ Θ₀ hΘ₀_indep hΘ₀_law hg_meas hg_bd
  refine tendsto_prob_gt_of_int_sq P (Y := fun n ω ↦ |∫ θ, g θ ∂(empiricalTorusMeasure
    (Θ₀ (n + 1) ω) : Measure (Torus d)) - ∫ θ, g θ ∂(μ₀ : Measure (Torus d))|) (fun n ↦ ?_)
    (fun n ↦ by simpa only [sq_abs] using hL2.1 (n + 1))
    (by simpa [div_eq_mul_inv] using tendsto_mul_nat_add_inv ((2 * M) ^ 2) 0) hε
  simp_rw [sq_abs]; refine int_sq_of_bd P (2 * M) ?_ fun ω ↦ abs_sub_le_of_abs
    (abs_int_prob_le (empiricalTorusMeasure (Θ₀ (n + 1) ω)) hg_bd) (abs_int_prob_le μ₀ hg_bd)
  simp_rw [integral_empiricalTorusMeasure, smul_eq_mul]
  exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hg_meas.comp_aemeasurable
    (hΘ₀_law (n + 1) i).aemeasurable).const_mul _).sub_const _

/-- Quantitative `L²` Wasserstein and in-probability convergence of initial empirical measures
(`d > 4`). -/
theorem tendsto_empiricalTorusMeasure_init_L2 {d : ℕ} (hd : 4 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : ProbabilityMeasure (Torus d)) (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    (∃ C₀ > 0, ∀ (N : ℕ) [NeZero N],
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ₀ N ω)) μ₀ ^ 2 ∂P ≤ C₀ * chaosRate d N) ∧
    Tendsto (fun n : ℕ ↦
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ₀ (n + 1) ω)) μ₀ ^ 2 ∂P) atTop (𝓝 0) ∧
    ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n : ℕ ↦
      P {ω | ε < wassersteinDist 2 (empiricalTorusMeasure (Θ₀ (n + 1) ω)) μ₀}) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hFG⟩ :=
    exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt hd (L := 2 * Real.pi)
  have hbd : ∀ (N : ℕ) [NeZero N],
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ₀ N ω)) μ₀ ^ 2 ∂P ≤ C₀ * chaosRate d N :=
    fun N _ ↦ by
      simpa [wassersteinDist_apply, empiricalTorusMeasure_def, chaosRate_apply] using
        hFG P μ₀ N (fun i ω ↦ Θ₀ N ω i) (hΘ₀_indep N) (hΘ₀_law N)
  have hrate : Tendsto (fun n : ℕ ↦ C₀ * chaosRate d (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_chaosRate_atTop_zero
      (by omega : 0 < d)).comp (tendsto_add_atTop_nat 1)).const_mul C₀
  exact ⟨⟨C₀, hC₀_pos, hbd⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ hbd (n + 1)),
    fun hε ↦ tendsto_prob_gt_of_int_sq P (fun n ↦ int_w2_sq P (aemeasurable_pi_iff.mpr fun i ↦
      (hΘ₀_law (n + 1) i).aemeasurable) (fun _ ↦ μ₀) measurable_const.aemeasurable)
      (fun n ↦ hbd (n + 1)) hrate hε⟩

/-- SLLN for bounded measurable test integrals against empirical measures of an i.i.d. sequence. -/
theorem ae_tendsto_integral_empiricalTorusMeasure_of_sequence {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : ProbabilityMeasure (Torus d)) (θ₀ : ℕ → Ω → Torus d)
    (hθ₀_indep : ProbabilityTheory.iIndepFun θ₀ P)
    (hθ₀_law : ∀ k, ProbabilityTheory.HasLaw (θ₀ k) (μ₀ : Measure (Torus d)) P)
    {g : Torus d → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ θ, |g θ| ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ∫ θ, g θ ∂(empiricalTorusMeasure (fun i : Fin (n + 1) ↦ θ₀ i.1 ω) : Measure (Torus d)))
      atTop (𝓝 (∫ θ, g θ ∂(μ₀ : Measure (Torus d)))) := by
  let X : ℕ → Ω → ℝ := fun k ω ↦ g (θ₀ k ω)
  have hint0 := Integrable.of_bound
    (hg_meas.comp_aemeasurable (hθ₀_law 0).aemeasurable).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).symm ▸ hg_bd _)
  filter_upwards [strong_law_ae_real X hint0
    (fun _ _ hij ↦ (hθ₀_indep.indepFun hij).comp hg_meas hg_meas)
    (fun k ↦ ((hθ₀_law k).identDistrib (hθ₀_law 0)).comp hg_meas)] with ω hω
  rw [show ∫ ω, X 0 ω ∂P = ∫ θ, g θ ∂(μ₀ : Measure (Torus d)) from
    (hθ₀_law 0).integral_comp hg_meas.aestronglyMeasurable] at hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_def, X]; rw [integral_empiricalTorusMeasure, smul_eq_mul,
    div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range (fun i ↦ g (θ₀ i ω))]

/-- Almost-sure narrow convergence of empirical torus measures of an infinite i.i.d. sequence. -/
theorem ae_tendsto_empiricalTorusMeasure_of_sequence {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : ProbabilityMeasure (Torus d)) (θ₀ : ℕ → Ω → Torus d)
    (hθ₀_indep : ProbabilityTheory.iIndepFun θ₀ P)
    (hθ₀_law : ∀ k, ProbabilityTheory.HasLaw (θ₀ k) (μ₀ : Measure (Torus d)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      empiricalTorusMeasure (fun i : Fin (n + 1) ↦ θ₀ i.1 ω)) atTop (𝓝 μ₀) := by
  classical
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹ / 2
  have hδ : ∀ m, 0 < δ m := fun m ↦ by positivity
  choose A hA using fun m : ℕ ↦ SeparableSpace.exists_measurable_partition_diam_le
    (Ω := Torus d) (ε := δ m) (hδ m)
  let s_m : ℕ → ℕ → Set (Torus d) := fun m K ↦ ⋃ k ∈ Finset.range K, A m k
  have hs_meas : ∀ m K, MeasurableSet (s_m m K) := fun m K ↦
    MeasurableSet.biUnion (Finset.range K).countable_toSet fun k _ ↦ (hA m).1 k
  have htail : ∀ m : ℕ, ∃ K, ((μ₀ : Measure (Torus d)) (s_m m K)ᶜ).toReal ≤ δ m / 2 := fun m ↦ by
    have hs_univ : (⋃ K : ℕ, s_m m K) = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
      rcases mem_iUnion.mp ((hA m).2.2.2.1 ▸ mem_univ x : x ∈ ⋃ k, A m k) with ⟨k, hk⟩
      exact ⟨k + 1, mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk⟩
    have ht0 := tendsto_measure_iInter_atTop (μ := (μ₀ : Measure (Torus d)))
      (fun K ↦ (hs_meas m K).compl.nullMeasurableSet) (fun _ _ h ↦ compl_subset_compl.mpr
        (biUnion_subset_biUnion_left fun k hk ↦ Finset.mem_range.mpr
          ((Finset.mem_range.mp hk).trans_le h))) ⟨0, measure_ne_top _ _⟩
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (by simpa [← compl_iUnion, hs_univ] using ht0)
    rw [ENNReal.toReal_zero] at ht; exact (ht.eventually (ge_mem_nhds (half_pos (hδ m)))).exists
  choose K hK using htail
  let U : ∀ m : ℕ, Finset (Fin (K m)) → Set (Torus d) := fun m S ↦ ⋃ j ∈ S, A m j.1
  have hae : ∀ {S : Set (Torus d)}, MeasurableSet S → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((empiricalTorusMeasure (fun i : Fin (n + 1) ↦ θ₀ i.1 ω) :
        Measure (Torus d)) S).toReal) atTop (𝓝 ((μ₀ : Measure (Torus d)) S).toReal) :=
    fun {S} hS ↦ (ae_tendsto_integral_empiricalTorusMeasure_of_sequence P μ₀ θ₀ hθ₀_indep
      hθ₀_law (g := S.indicator (1 : Torus d → ℝ)) (measurable_const.indicator hS) (M := 1)
      fun θ ↦ by by_cases hθ : θ ∈ S <;> simp [hθ]).mono fun ω hω ↦ by
        simpa [integral_indicator_one hS, Measure.real_def] using hω
  filter_upwards [ae_all_iff.mpr fun p : Σ m : ℕ, Finset (Fin (K m)) ↦
      hae (MeasurableSet.biUnion p.2.countable_toSet fun j _ ↦ (hA p.1).1 j.1),
    ae_all_iff.mpr fun m : ℕ ↦ hae (hs_meas m (K m)).compl] with ω hωU hωT
  refine (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
    (LevyProkhorov.ofMeasure μ₀)).comp (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; have hm_lt : 2 * δ m < ε := by
    dsimp [δ]; linarith [show ((m : ℝ) + 1)⁻¹ < ε by simpa only [one_div] using hm]
  have hev_U : ∀ᶠ n in atTop, ∀ S : Finset (Fin (K m)),
      |((empiricalTorusMeasure (fun i : Fin (n + 1) ↦ θ₀ i.1 ω) : Measure (Torus d))
        (U m S)).toReal - ((μ₀ : Measure (Torus d)) (U m S)).toReal| < δ m / 2 :=
    eventually_all.mpr fun S ↦ Metric.tendsto_nhds.mp (hωU ⟨m, S⟩) (δ m / 2) (half_pos (hδ m))
  filter_upwards [hev_U, Metric.tendsto_nhds.mp (hωT m) (δ m / 2) (half_pos (hδ m))]
    with n hnU hnT; rw [LevyProkhorov.dist_probabilityMeasure_def]
  refine (levyProkhorovDist_le_of_forall_le _ _ (by positivity) fun r B hr _ ↦ ?_).trans_lt hm_lt
  let emp := empiricalTorusMeasure (fun i : Fin (n + 1) ↦ θ₀ i.1 ω)
  let SB : Finset (Fin (K m)) := Finset.univ.filter fun j ↦ (A m j.1 ∩ B).Nonempty
  have hB_sub : B ⊆ U m SB ∪ (s_m m (K m))ᶜ := fun x hx ↦ if hxt : x ∈ (s_m m (K m))ᶜ then
    Or.inr hxt else (mem_iUnion₂.mp (by simpa [s_m] using hxt :
      x ∈ ⋃ k ∈ Finset.range (K m), A m k)).elim fun k ⟨hk, hxk⟩ ↦ Or.inl
      (mem_iUnion₂.mpr ⟨⟨k, Finset.mem_range.mp hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxk, hx⟩, hxk⟩)
  have hU_sub : U m SB ⊆ Metric.thickening r B := fun y hy ↦ by
    rcases mem_iUnion₂.mp hy with ⟨j, hj, hyA⟩
    obtain ⟨b, hbA, hbB⟩ := (Finset.mem_filter.mp hj).2
    exact Metric.mem_thickening_iff.mpr ⟨b, hbB, (Metric.dist_le_diam_of_mem ((hA m).2.1 j.1)
      hyA hbA).trans_lt (((hA m).2.2.1 j.1).trans_lt (by linarith [hδ m]))⟩
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (emp : Measure (Torus d)) _,
      measure_ne_top (emp : Measure (Torus d)) _⟩)
    ((measure_mono (μ := (emp : Measure (Torus d))) hB_sub).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
  have h4 := ENNReal.toReal_mono (measure_ne_top (μ₀ : Measure (Torus d)) _) (measure_mono hU_sub)
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ((by positivity : 0 ≤ 2 * δ m).trans hr.le)]
  dsimp only [emp] at h1 ⊢; linarith [(abs_lt.mp (hnU SB)).2,
    (abs_lt.mp (by simpa only [Real.dist_eq] using hnT)).2, hK m, hr, hδ m]

/-! ### Pathwise propagation of chaos (`Theorem 2.2`) and empirical `W₂²` rate (`Lemma 2.1`) -/

private theorem particle_mcKean_flow_gronwall {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T) {μ₀ : ProbabilityMeasure (Torus d)}
    {Ψ : ℝ → Torus d → Torus d} {μ : ℝ → ProbabilityMeasure (Torus d)}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hΨ_sol : ∀ {θ₀ : Ω → Torus d}, Measurable θ₀ → HasLaw θ₀ (μ₀ : Measure (Torus d)) P →
      IsMcKeanStrongSolution P b T θ₀ (fun t ω ↦ Ψ t (θ₀ ω)) μ)
    {Φ : ℝ → (Fin N → Torus d) → Fin N → Torus d} (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_sol : ∀ {Θ₀ : Ω → Fin N → Torus d}, Measurable Θ₀ →
      IsParticleSystemStrongSolution b T Θ₀ (fun t ω ↦ Φ t (Θ₀ ω)))
    {Θ₀ : Ω → Fin N → Torus d} (hΘ₀_m : Measurable Θ₀)
    (hΘ₀_l : ∀ i : Fin N, HasLaw (fun ω ↦ Θ₀ ω i) (μ₀ : Measure (Torus d)) P)
    {F : (Fin N → Torus d) → ProbabilityMeasure (Torus d) → ℝ} {B_F A₁ A₂ A₃ R : ℝ}
    (hF_c : Continuous (Function.uncurry F)) (hF_b : ∀ x ν, 0 ≤ F x ν ∧ F x ν ≤ B_F)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hR : 0 ≤ R)
    (hb_sq : ∀ x₁ x₂ : Fin N → Torus d, ∀ (ν : ProbabilityMeasure (Torus d)) (m : Fin N),
      ‖b (x₁ m, empiricalTorusMeasure x₁) - b (x₂ m, ν)‖ ^ 2 ≤ A₁ * ‖x₁ m - x₂ m‖ ^ 2 +
        A₂ * ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖x₁ k - x₂ k‖ ^ 2) + A₃ * F x₂ ν)
    (hF_int : ∀ s ∈ Icc 0 T, ∫ ω, F (fun m ↦ Ψ s (Θ₀ ω m)) (μ s) ∂P ≤ R) :
    (∀ t ∈ Icc 0 T, ∫ ω, ((N : ℝ)⁻¹ * ∑ m : Fin N, ‖Φ t (Θ₀ ω) m - Ψ t (Θ₀ ω m)‖ ^ 2) ∂P ≤
      (A₃ * T) * T * Real.exp ((A₁ * T + A₂ * T) * T) * R) ∧
    (∀ i : Fin N, ∫ ω, (⨆ t : Icc 0 T, ‖Φ t.1 (Θ₀ ω) i - Ψ t.1 (Θ₀ ω i)‖ ^ 2) ∂P ≤
      T * ((A₁ * T) * T * Real.exp ((A₁ * T) * T) + 1) *
        ((A₂ * T) * (A₃ * T) * T * Real.exp ((A₁ * T + A₂ * T) * T) + A₃ * T) * R) := by
  let Θ' : ℝ → Ω → Fin N → Torus d := fun t ω ↦ Φ t (Θ₀ ω)
  let Θbar' : ℝ → Ω → Fin N → Torus d := fun t ω m ↦ Ψ t (Θ₀ ω m); have hΘ'_s := hΦ_sol hΘ₀_m
  have hΘbar'_s : ∀ m : Fin N, IsMcKeanStrongSolution P b T (fun ω ↦ Θ₀ ω m)
      (fun t ω ↦ Θbar' t ω m) μ := fun m ↦ hΨ_sol ((measurable_pi_apply m).comp hΘ₀_m) (hΘ₀_l m)
  have hμ_c := (hΘbar'_s ⟨0, NeZero.pos N⟩).continuousOn_measure
  let u : ℝ → Ω → Fin N → ℝ := fun t ω m ↦ ‖Θ' t ω m - Θbar' t ω m‖ ^ 2
  let D : ℝ → Ω → ℝ := fun t ω ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, u t ω m
  let z : ℝ → Ω → ℝ := fun t ω ↦ F (Θbar' t ω) (μ t)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hu_c : ∀ ω m, ContinuousOn (fun t ↦ u t ω m) (Icc 0 T) := fun ω m ↦
    ((hΘ'_s.continuousOn_traj ω m).sub ((hΘbar'_s m).continuousOn_traj ω)).norm.pow 2
  have hD_c : ∀ ω, ContinuousOn (fun t ↦ D t ω) (Icc 0 T) := fun ω ↦
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦ hu_c ω k)
  have hz_c : ∀ ω, ContinuousOn (fun t ↦ z t ω) (Icc 0 T) := fun ω ↦ hF_c.comp_continuousOn
    ((continuousOn_pi.mpr fun m ↦ (hΘbar'_s m).continuousOn_traj ω).prodMk hμ_c)
  have hΘbar_m := measurable_pi_iff.mpr fun m ↦ hΨ_cont.measurable.comp
    ((cont_clampT T).measurable.prodMap ((measurable_pi_apply m).comp hΘ₀_m))
  have hu_m : ∀ m, Measurable fun p : ℝ × Ω ↦ u (clampT T p.1) p.2 m := fun m ↦
    (((((continuous_apply m).comp hΦ_cont).measurable.comp ((cont_clampT T).measurable.prodMap
      hΘ₀_m)).sub ((measurable_pi_apply m).comp hΘbar_m)).norm).pow_const 2
  have hD_m := (Finset.measurable_sum Finset.univ fun i _ ↦ hu_m i).const_mul (N : ℝ)⁻¹
  have hz_m : Measurable fun p : ℝ × Ω ↦ z (clampT T p.1) p.2 := hF_c.measurable.comp
    (hΘbar_m.prodMk ((hμ_c.comp_continuous (cont_clampT T) (clampT_mem hT.le)).measurable.comp
      measurable_fst))
  have hD_b : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ D t ω ∧ D t ω ≤ (2 * d * Real.pi) ^ 2 := fun t _ ω ↦
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ norm_torus_sub_sq_le _ _)
        (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne'])⟩
  have hgron : ∀ ω m, ∀ t ∈ Icc 0 T, u t ω m ≤ (A₁ * T) * (∫ s in (0 : ℝ)..t, u s ω m) +
      (A₂ * T) * (∫ s in (0 : ℝ)..t, D s ω) + (A₃ * T) * (∫ s in (0 : ℝ)..t, z s ω) :=
    fun ω m t ht ↦ (norm_toTorus_sub_int_sq_le (γ₁ := fun s ↦ Θ' s ω m)
      (γ₂ := fun s ↦ Θbar' s ω m) ht (contOn_drift_emp hb (hΘ'_s.continuousOn_traj ω) m)
      (hb.continuous.comp_continuousOn (((hΘbar'_s m).continuousOn_traj ω).prodMk hμ_c))
      (hΘ'_s.integral_eq hT.le hb ω m ht) ((hΘbar'_s m).integral_eq hT.le hb ω ht)
      (((ii_Icc (hu_c ω m) ht).const_mul A₁).add ((ii_Icc (hD_c ω) ht).const_mul A₂) |>.add
        ((ii_Icc (hz_c ω) ht).const_mul A₃)) (fun s _ ↦ hb_sq (Θ' s ω) (Θbar' s ω) (μ s) m)
      ).trans_eq (by rw [ii_add3 ht (hu_c ω m) (hD_c ω) (hz_c ω) A₁ A₂ A₃]; ring)
  have hD_exp : ∀ t ∈ Icc 0 T,
      ∫ ω, D t ω ∂P ≤ (A₃ * T) * T * Real.exp ((A₁ * T + A₂ * T) * T) * R := fun t ht ↦
    ((gronwall_sup_of_int P hT (add_nonneg (mul_nonneg hA₁ hT.le) (mul_nonneg hA₂ hT.le)) le_rfl
      (mul_nonneg (mul_nonneg hA₃ hT.le) hR) (r := fun t ω ↦ (A₃ * T) * z t ω) hD_c
      (fun ω ↦ continuousOn_const.mul (hz_c ω)) hD_m (hz_m.const_mul (A₃ * T)) hD_b
      (fun s _ _ ↦ ⟨mul_nonneg (by positivity) (hF_b _ _).1,
        mul_le_mul_of_nonneg_left (hF_b _ _).2 (by positivity)⟩) (fun ω t ht ↦ by
        have havg : (∫ s in (0 : ℝ)..t, D s ω) =
            (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ s in (0 : ℝ)..t, u s ω i := by
          simp_rw [D, intervalIntegral.integral_const_mul]
          exact congrArg _ (intervalIntegral.integral_finsetSum fun i _ ↦ ii_Icc (hu_c ω i) ht)
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
          fun i _ ↦ hgron ω i t ht) (by positivity)).trans_eq ?_
        rw [havg, intervalIntegral.integral_add ((ii_Icc (hD_c ω) ht).const_mul _)
            ((ii_Icc (hz_c ω) ht).const_mul _),
          intervalIntegral.integral_const_mul (A₁ * T + A₂ * T), havg,
          intervalIntegral.integral_const_mul (A₃ * T), Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        field_simp [hN_pos.ne']) fun s hs ↦ by
        rw [zero_mul, zero_add, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hF_int s hs) (by positivity)).1 t ht).trans_eq
      (by rw [add_zero]; ring)
  refine ⟨hD_exp, fun i ↦ ?_⟩; let r : ℝ → Ω → ℝ := fun t ω ↦ (A₂ * T) * D t ω + (A₃ * T) * z t ω
  let R' : ℝ := ((A₂ * T) * (A₃ * T) * T * Real.exp ((A₁ * T + A₂ * T) * T) + A₃ * T) * R
  refine ((gronwall_sup_of_int P hT (mul_nonneg hA₁ hT.le) le_rfl (by positivity : 0 ≤ R')
    (u := fun t ω ↦ u t ω i) (r := r) (fun ω ↦ hu_c ω i) (fun ω ↦ (continuousOn_const.mul
      (hD_c ω)).add (continuousOn_const.mul (hz_c ω))) (hu_m i) ((hD_m.const_mul (A₂ * T)).add
      (hz_m.const_mul (A₃ * T))) (fun _ _ _ ↦ ⟨sq_nonneg _, norm_torus_sub_sq_le _ _⟩)
    (fun t ht ω ↦ ⟨add_nonneg (mul_nonneg (by positivity) (hD_b t ht ω).1) (mul_nonneg
      (by positivity) (hF_b _ _).1), add_le_add (mul_le_mul_of_nonneg_left (hD_b t ht ω).2
      (by positivity)) (mul_le_mul_of_nonneg_left (hF_b _ _).2 (by positivity))⟩)
    (fun ω t ht ↦ (hgron ω i t ht).trans_eq (by
      rw [show (fun s ↦ (A₁ * T) * u s ω i + r s ω) = fun s ↦ (A₁ * T) * u s ω i +
          (A₂ * T) * D s ω + (A₃ * T) * z s ω from funext fun s ↦ (add_assoc _ _ _).symm,
        ii_add3 ht (hu_c ω i) (hD_c ω) (hz_c ω) (A₁ * T) (A₂ * T) (A₃ * T)])) fun s hs ↦ by
      have hiD := int_nn_of_le P _ (meas_at_clamp hD_m hs).aemeasurable (hD_b s hs)
      have hiz := int_nn_of_le P _ (meas_at_clamp hz_m hs).aemeasurable fun _ ↦ hF_b _ _
      change ∫ ω, ((A₂ * T) * D s ω + (A₃ * T) * z s ω) ∂P ≤ 0 * ∫ ω, u s ω i ∂P + R'
      rw [zero_mul, zero_add, integral_add (hiD.const_mul _) (hiz.const_mul _),
        integral_const_mul (A₂ * T) (D s), integral_const_mul (A₃ * T) (z s)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hD_exp s hs) (mul_nonneg hA₂ hT.le))
        (mul_le_mul_of_nonneg_left (hF_int s hs) (mul_nonneg hA₃ hT.le))).trans_eq
        (by dsimp only [R']; ring)).2).trans_eq (by dsimp only [R']; rw [add_zero]; ring)

/-- **Theorem 2.2 (`thmpropchaos`)**: pathwise propagation of chaos (`d > 4`). -/
theorem exists_pathwisePropagationOfChaos_of_isGloballyLipschitzDrift
    {d : ℕ} (hd : 4 < d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    (μ₀ : ProbabilityMeasure (Torus d)) (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    ∃ (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
      (μ : ℝ → ProbabilityMeasure (Torus d)) (C₁ : ℝ), 0 < C₁ ∧
      IsNonlinearContinuitySolution b T μ₀ μ ∧
      (∀ (N : ℕ) [NeZero N], IsParticleSystemStrongSolution b T (Θ₀ N) (Θ N)) ∧
      (∀ (N : ℕ) [NeZero N] (i : Fin N),
        IsMcKeanStrongSolution P b T (fun ω ↦ Θ₀ N ω i) (fun t ω ↦ Θbar N t ω i) μ) ∧
      PathwisePropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C₁ * chaosRate d N) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω))
          (empiricalTorusMeasure (Θbar N t ω)) ^ 2 ∂P ≤ C₁ * chaosRate d N) := by
  obtain ⟨Ψ, μ, hΨ_cont, _, hμ_sol, hΨ_sol⟩ := exists_mcKeanFlow hC hb hT μ₀
  choose Φ hΦ using fun (N : ℕ) [NeZero N] ↦ exists_particleSystemFlow hC hb hT (N := N)
  let Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d := fun N _ t ω ↦ Φ N t (Θ₀ N ω)
  let Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d := fun N _ t ω i ↦ Ψ t (Θ₀ N ω i)
  have hΘ_sol := fun (N : ℕ) [NeZero N] ↦ (hΦ N).2.2.2 (hΘ₀_meas N)
  have hΘbar_sol := fun (N : ℕ) [NeZero N] (i : Fin N) ↦
    hΨ_sol P ((measurable_pi_apply i).comp (hΘ₀_meas N)) (hΘ₀_law N i)
  have hΘbar_indep := fun (N : ℕ) [NeZero N] ↦
    (hΘ₀_indep N).comp (fun _ x (t : Icc 0 T) ↦ Ψ t.1 x) fun _ ↦
      measurable_pi_iff.mpr fun t ↦ (hΨ_cont.comp (Continuous.prodMk_right t.1)).measurable
  obtain ⟨C_FG, hCFG_pos, hFG⟩ :=
    exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt hd (L := 2 * Real.pi)
  let A : ℝ := 3 * C ^ 2; let K_emp : ℝ := (A * T) * T * Real.exp ((A * T + A * T) * T) * C_FG
  let K_sup : ℝ := T * ((A * T) * T * Real.exp ((A * T) * T) + 1) *
    ((A * T) * (A * T) * T * Real.exp ((A * T + A * T) * T) + A * T) * C_FG
  let C₁ : ℝ := max K_emp K_sup; have hMain : ∀ (N : ℕ) [NeZero N],
      (∀ t ∈ Icc 0 T, ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω))
        (empiricalTorusMeasure (Θbar N t ω)) ^ 2 ∂P ≤ C₁ * chaosRate d N) ∧
      (∀ i : Fin N, ∫ ω, (⨆ t : Icc 0 T, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ 2) ∂P ≤
        C₁ * chaosRate d N) := fun N _ ↦ by
    let F : (Fin N → Torus d) → ProbabilityMeasure (Torus d) → ℝ :=
      fun x ν ↦ wassersteinDist 2 (empiricalTorusMeasure x) ν ^ 2
    obtain ⟨hD, hS⟩ := particle_mcKean_flow_gronwall P hb hT hΨ_cont (hΨ_sol P) (hΦ N).1
      (hΦ N).2.2.2 (hΘ₀_meas N) (hΘ₀_law N) (F := F) (B_F := (2 * d * Real.pi) ^ 2)
      (A₁ := A) (A₂ := A) (A₃ := A) (R := C_FG * chaosRate d N)
      (((continuous_wassersteinDist one_le_two ENNReal.ofNat_ne_top).comp
        (((continuous_empiricalTorusMeasure d N).comp continuous_fst).prodMk
          continuous_snd)).pow 2)
      (fun x ν ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (wassersteinDist_nonneg 2 _ _)
        (wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _) 2⟩)
      (by positivity) (by positivity) (by positivity)
      (mul_nonneg hCFG_pos.le (chaosRate_nonneg d N)) (fun x₁ x₂ ν m ↦ by
        have htri := wassersteinDist_triangle one_le_two (empiricalTorusMeasure x₁)
          (empiricalTorusMeasure x₂) ν
        have hb' := isGloballyLipschitzDrift_iff.mp hb (x₁ m) (x₂ m) (empiricalTorusMeasure x₁) ν
        have h1 : ‖b (x₁ m, empiricalTorusMeasure x₁) - b (x₂ m, ν)‖ ≤ C * ‖x₁ m - x₂ m‖ +
            C * wassersteinDist 2 (empiricalTorusMeasure x₁) (empiricalTorusMeasure x₂) +
            C * wassersteinDist 2 (empiricalTorusMeasure x₂) ν := by nlinarith [hC.le]
        have hsq := sq_le_3sum (norm_nonneg _) h1; simp only [mul_pow] at hsq
        have h2 := mul_le_mul_of_nonneg_left (wassersteinDist_sq_empiricalTorusMeasure_le x₁ x₂)
          (sq_nonneg C)
        dsimp only [A, F]; linarith) fun s hs ↦ by
        simpa [F, wassersteinDist_apply, empiricalTorusMeasure_def, chaosRate_apply] using
          hFG P (μ s) N (fun i ω ↦ Θbar N s ω i) ((hΘbar_indep N).comp
            (fun _ (f : Icc 0 T → Torus d) ↦ f ⟨s, hs⟩)
            fun _ ↦ measurable_pi_apply (⟨s, hs⟩ : Icc 0 T))
            fun i ↦ ⟨((hΘbar_sol N i).measurable_state s hs).aemeasurable,
              ((hΘbar_sol N i).law_eq s hs).symm⟩
    refine ⟨fun t ht ↦ ?_, fun i ↦ (hS i).trans ((mul_le_mul_of_nonneg_right
      (le_max_right K_emp K_sup) (chaosRate_nonneg d N)).trans_eq' (by dsimp only [K_sup]; ring))⟩
    have hw_int := int_w2_sq P ((hΘ_sol N).measurable_state t ht).aemeasurable
      (fun ω ↦ empiricalTorusMeasure (Θbar N t ω)) ((measurable_empiricalTorusMeasure d N).comp
        (measurable_pi_iff.mpr fun i ↦ (hΘbar_sol N i).measurable_state t ht)).aemeasurable
    have hD_int := (integrable_finsetSum Finset.univ fun i _ ↦ int_torus_sq_diff P
      ((measurable_pi_apply i).comp ((hΘ_sol N).measurable_state t ht)).aemeasurable
      ((hΘbar_sol N i).measurable_state t ht).aemeasurable).const_mul (N : ℝ)⁻¹
    exact ((integral_mono hw_int hD_int fun ω ↦
      wassersteinDist_sq_empiricalTorusMeasure_le (Θ N t ω) (Θbar N t ω)).trans (hD t ht)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left K_emp K_sup) (chaosRate_nonneg d N)).trans_eq'
        (by dsimp only [K_emp]; ring))
  refine ⟨Θ, Θbar, μ, C₁, lt_max_of_lt_left (by positivity), hμ_sol, hΘ_sol, hΘbar_sol,
    ⟨hT, one_le_two, fun N _ t ht ↦ (hΘ_sol N).measurable_state t ht,
      fun N _ ω i ↦ (hΘ_sol N).continuousOn_traj ω i,
      fun N _ ω i ↦ (hΘbar_sol N i).continuousOn_traj ω, hΘbar_indep,
      fun N _ t ht i ↦ ⟨((hΘbar_sol N i).measurable_state t ht).aemeasurable,
        ((hΘbar_sol N i).law_eq t ht).symm⟩, fun N _ i ↦ Eventually.of_forall fun ω ↦
        (congr_fun (congr_fun (hΘ_sol N).init ω) i).trans (congr_fun (hΘbar_sol N i).init ω).symm,
      by simpa only [mul_zero] using
        (tendsto_chaosRate_atTop_zero (by omega : 0 < d)).const_mul C₁, fun N _ ↦ ?_⟩,
    fun N _ ↦ (hMain N).1⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N); simp only [Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hMain N).2 i)
    (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne'])

/-- Standalone **Lemma 2.1 (`convergencelem`)** from `PointwisePropagationOfChaos`. -/
theorem integral_wassersteinDist_sq_empirical_le_of_pointwise {d : ℕ} (hd : 4 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T K : ℝ} {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)}
    (h_poc : PointwisePropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ K * chaosRate d N)) :
    ∃ C₁ > 0, ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
        C₁ * chaosRate d N := by
  obtain ⟨C_FG, _, hFG⟩ :=
    exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt hd (L := 2 * Real.pi)
  refine ⟨2 * max K 0 + 2 * C_FG, by positivity, fun N _ t ht ↦ ?_⟩
  have hΘ_meas := h_poc.measurable_particles N t ht
  have hterm1 : ∀ i : Fin N, Integrable (fun ω ↦ ‖Θ N t ω i - Θbar N t ω i‖ ^ 2) P := fun i ↦
    int_torus_sq_diff P ((measurable_pi_apply i).comp hΘ_meas).aemeasurable
      (h_poc.hasLaw_ref N t ht i).aemeasurable
  have havg_int := (integrable_finsetSum Finset.univ fun i _ ↦ hterm1 i).const_mul (N : ℝ)⁻¹
  have hint2 := int_w2_sq P (aemeasurable_pi_iff.mpr fun i ↦
    (h_poc.hasLaw_ref N t ht i).aemeasurable) (fun _ ↦ μ t) measurable_const.aemeasurable
  have h_rhs : Integrable (fun ω ↦ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Θ N t ω i - Θbar N t ω i‖ ^ 2) +
      2 * wassersteinDist 2 (empiricalTorusMeasure (Θbar N t ω)) (μ t) ^ 2) P :=
    (havg_int.const_mul 2).add (hint2.const_mul 2)
  have h1 : ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ‖Θ N t ω i - Θbar N t ω i‖ ^ 2 ∂P) +
        2 * ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θbar N t ω)) (μ t) ^ 2 ∂P :=
    (integral_mono (int_w2_sq P hΘ_meas.aemeasurable (fun _ ↦ μ t) measurable_const.aemeasurable)
      h_rhs fun ω ↦ by
        have hsq := sq_le_2sum (wassersteinDist_nonneg 2 _ _) (wassersteinDist_triangle one_le_two
          (empiricalTorusMeasure (Θ N t ω)) (empiricalTorusMeasure (Θbar N t ω)) (μ t))
        have hw := wassersteinDist_sq_empiricalTorusMeasure_le (Θ N t ω) (Θbar N t ω); linarith
    ).trans_eq (by rw [integral_add (havg_int.const_mul 2) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hterm1 i])
  have hpart1 : (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ‖Θ N t ω i - Θbar N t ω i‖ ^ 2 ∂P ≤
      max K 0 * chaosRate d N := ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      simp_rw [Real.rpow_two]; exact le_ciSup (f := fun s : Icc 0 T ↦
        ∫ ω, ‖Θ N s.1 ω i - Θbar N s.1 ω i‖ ^ 2 ∂P) ⟨(2 * d * Real.pi) ^ 2, by
          rintro _ ⟨s, rfl⟩
          exact (integral_mono (int_torus_sq_diff P ((measurable_pi_apply i).comp
            (h_poc.measurable_particles N s.1 s.2)).aemeasurable
            (h_poc.hasLaw_ref N s.1 s.2 i).aemeasurable) (integrable_const _)
            fun ω ↦ norm_torus_sub_sq_le _ _).trans_eq (by simp)⟩ ⟨t, ht⟩) (by positivity)).trans
      (h_poc.pointwise_bound N)).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
      (chaosRate_nonneg d N))
  have hpart2 : ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θbar N t ω)) (μ t) ^ 2 ∂P ≤
      C_FG * chaosRate d N := by
    simpa [wassersteinDist_apply, empiricalTorusMeasure_def, chaosRate_apply] using
      hFG P (μ t) N (fun i ω ↦ Θbar N t ω i) (h_poc.indep_ref N ht) (h_poc.hasLaw_ref N t ht)
  nlinarith

/-- **Lemma 2.1 (`convergencelem`)**: empirical `W₂²` rate `C₁ α_d(N)` for `d > 4`. -/
theorem integral_wassersteinDist_sq_empirical_le
    {d : ℕ} (hd : 4 < d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    (μ₀ : ProbabilityMeasure (Torus d)) (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    ∃ (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
      (μ : ℝ → ProbabilityMeasure (Torus d)) (C₁ : ℝ), 0 < C₁ ∧
      IsNonlinearContinuitySolution b T μ₀ μ ∧
      (∀ (N : ℕ) [NeZero N], IsParticleSystemStrongSolution b T (Θ₀ N) (Θ N)) ∧
      ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
          C₁ * chaosRate d N := by
  obtain ⟨Θ, _, μ, _, _, hμ_sol, hΘ_sol, _, h_poc, _⟩ :=
    exists_pathwisePropagationOfChaos_of_isGloballyLipschitzDrift hd P hC hb hT μ₀ Θ₀ hΘ₀_meas
      hΘ₀_indep hΘ₀_law
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    integral_wassersteinDist_sq_empirical_le_of_pointwise hd P h_poc.toPointwise
  exact ⟨Θ, μ, C₁, hC₁_pos, hμ_sol, hΘ_sol, hC₁⟩

/-- Narrow convergence in probability and `L²` test-function convergence from `W₂²` rate. -/
theorem tendsto_empiricalTorusMeasure_in_prob_of_integral_sq {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d} {μ : ℝ → ProbabilityMeasure (Torus d)}
    {t C₁ : ℝ} (hΘ_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ N t)) (hbd : ∀ (N : ℕ) [NeZero N],
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤ C₁ * chaosRate d N) :
    (∀ {ε : ℝ}, 0 < ε → Tendsto (fun n : ℕ ↦
      P {ω | ε < wassersteinDist 2 (empiricalTorusMeasure (Θ (n + 1) t ω)) (μ t)}) atTop (𝓝 0)) ∧
    (∀ g : Torus d →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ (n + 1) t ω) : Measure (Torus d)) -
        ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ∂P) atTop (𝓝 0)) := by
  have hint := fun (N : ℕ) [NeZero N] ↦ int_w2_sq P (hΘ_meas N).aemeasurable
    (fun _ ↦ μ t) measurable_const.aemeasurable
  have hrate : Tendsto (fun n : ℕ ↦ C₁ * chaosRate d (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_chaosRate_atTop_zero hd).comp (tendsto_add_atTop_nat 1)).const_mul C₁
  refine ⟨fun hε ↦ tendsto_prob_gt_of_int_sq P (fun n ↦ hint (n + 1)) (fun n ↦ hbd (n + 1))
    hrate hε, fun g ↦ ?_⟩; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ : ∃ δ > (0 : ℝ), ∀ ν : ProbabilityMeasure (Torus d),
      wassersteinDist 2 ν (μ t) < δ →
      (∫ θ, g θ ∂(ν : Measure (Torus d)) - ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ≤ ε / 2 := by
    by_contra! hno; choose ν hνW hνg using fun k : ℕ ↦ hno ((k : ℝ) + 1)⁻¹ (by positivity)
    have hν_tend := (tendsto_probabilityMeasure_iff_tendsto_wassersteinDist one_le_two
      ENNReal.ofNat_ne_top).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [Nat.cast_add, Nat.cast_one] using tendsto_mul_nat_add_inv 1 0)
        (fun _ ↦ wassersteinDist_nonneg 2 _ _) fun k ↦ (hνW k).le)
    have hlim : Tendsto (fun k : ℕ ↦ (∫ θ, g θ ∂(ν k : Measure (Torus d)) -
        ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, sq, zero_mul] using
        (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto
          (μ t)).comp hν_tend |>.sub_const (∫ θ, g θ ∂(μ t : Measure (Torus d)))).pow 2
    obtain ⟨k, _⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists; linarith [hνg k]
  let K : ℝ := (2 * ‖g‖) ^ 2 / δ ^ 2
  have hg_bd : ∀ ρ : ProbabilityMeasure (Torus d), |∫ θ, g θ ∂(ρ : Measure (Torus d))| ≤ ‖g‖ :=
    fun ρ ↦ abs_int_prob_le ρ fun θ ↦ by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm θ
  have hpt : ∀ ν : ProbabilityMeasure (Torus d),
      (∫ θ, g θ ∂(ν : Measure (Torus d)) - ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ≤
        ε / 2 + K * wassersteinDist 2 ν (μ t) ^ 2 := fun ν ↦ by
    by_cases hlt : wassersteinDist 2 ν (μ t) < δ
    · exact (hδ_bd ν hlt).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
    · have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_le_of_abs (hg_bd ν) (hg_bd (μ t))) 2)
      have hKδ : K * δ ^ 2 ≤ K * wassersteinDist 2 ν (μ t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (le_of_not_gt hlt) 2) (by positivity)
      have hK_eq : K * δ ^ 2 = (2 * ‖g‖) ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne'
      linarith [half_pos hε]
  filter_upwards [(by simpa only [mul_zero] using hrate.const_mul K : Tendsto (fun n ↦
    K * (C₁ * chaosRate d (n + 1))) atTop (𝓝 0)).eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hmeas_g : Integrable (fun ω ↦ (∫ θ, g θ ∂(empiricalTorusMeasure (Θ (n + 1) t ω) :
      Measure (Torus d)) - ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2) P :=
    int_sq_of_bd P (2 * ‖g‖) (((((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      g).comp (continuous_empiricalTorusMeasure d (n + 1))).sub continuous_const).measurable.comp
      (hΘ_meas (n + 1))).aemeasurable) fun ω ↦
      abs_sub_le_of_abs (hg_bd (empiricalTorusMeasure (Θ (n + 1) t ω))) (hg_bd (μ t))
  have h_rhs : Integrable (fun ω ↦
      ε / 2 + K * wassersteinDist 2 (empiricalTorusMeasure (Θ (n + 1) t ω)) (μ t) ^ 2) P :=
    (integrable_const (ε / 2)).add ((hint (n + 1)).const_mul K)
  have hle_int := (integral_mono hmeas_g h_rhs fun ω ↦
      hpt (empiricalTorusMeasure (Θ (n + 1) t ω))).trans_eq
    (by rw [integral_add (integrable_const _) ((hint (n + 1)).const_mul K), integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left (hbd (n + 1)) (by positivity : 0 ≤ K)]

/-! ### Section 3: Dimension-free `O(1 / N)` pathwise rate, Cauchy rate, and `L²` limit -/

private theorem isLip_moeDrift_pos {d n : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ}
    (hf : ExpertRegularity f α β) (data : Fin n → X × ℝ) : IsGloballyLipschitzDrift
      (moeDrift f data) (max (moeDriftLipschitzConst d n α β (labelBound data)) 1) :=
  isGloballyLipschitzDrift_iff.mpr fun x y μ ν ↦
    (isGloballyLipschitzDrift_iff.mp (hf.isGloballyLipschitzDrift_moeDrift data) x y μ ν).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (norm_nonneg _) (wassersteinDist_nonneg 2 μ ν)))

private theorem norm_moeDrift_sub_meas_sq_le {d n : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ}
    {α β : ℝ} (hf : ExpertRegularity f α β) (data : Fin n → X × ℝ) (θ : Torus d)
    (ν₁ ν₂ : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (θ, ν₁) - moeDrift f data (θ, ν₂)‖ ^ 2 ≤ ((d : ℝ) * α) ^ 2 * (n : ℝ) *
      ∑ j : Fin n, (∫ z, torusExpert f z (data j).1 ∂(ν₁ : Measure (Torus d)) -
        ∫ z, torusExpert f z (data j).1 ∂(ν₂ : Measure (Torus d))) ^ 2 := by
  have hsum : ‖moeDrift f data (θ, ν₁) - moeDrift f data (θ, ν₂)‖ ≤ (d : ℝ) * α * ∑ j : Fin n,
      |∫ z, torusExpert f z (data j).1 ∂(ν₁ : Measure (Torus d)) -
        ∫ z, torusExpert f z (data j).1 ∂(ν₂ : Measure (Torus d))| := by
    rw [moeDrift_apply, moeDrift_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [← sub_smul, sub_sub_sub_cancel_left]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm ((d : ℝ) * α)]
    exact mul_le_mul_of_nonneg_left (hf.norm_torusExpertGrad_le θ (data j).1) (abs_nonneg _)
  exact (((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (mul_pow _ _ _)).trans
    (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := Finset.univ)) (sq_nonneg _))
    ).trans_eq (by simp [Finset.card_univ, Fintype.card_fin, sq_abs]; ring)

private theorem norm_moeDrift_sub_emp_sq_le {d n : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ}
    {α β : ℝ} (hf : ExpertRegularity f α β) (data : Fin n → X × ℝ)
    (θ₁ θ₂ : Torus d) (ν₁ ν₂ : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (θ₁, ν₁) - moeDrift f data (θ₂, ν₂)‖ ^ 2 ≤
      2 * ((d : ℝ) * β * (n : ℝ) * (labelBound data + 1)) ^ 2 * ‖θ₁ - θ₂‖ ^ 2 +
      2 * ((d : ℝ) * α) ^ 2 * (n : ℝ) * ∑ j : Fin n,
        (∫ z₀, torusExpert f z₀ (data j).1 ∂(ν₁ : Measure (Torus d)) -
          ∫ z₀, torusExpert f z₀ (data j).1 ∂(ν₂ : Measure (Torus d))) ^ 2 := by
  have hsq := sq_le_2sum (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (moeDrift f data (θ₁, ν₁)) (moeDrift f data (θ₂, ν₁)) (moeDrift f data (θ₂, ν₂)))
  have h1 := (pow_le_pow_left₀ (norm_nonneg _)
    (hf.norm_moeDrift_sub_left_le data θ₁ θ₂ ν₁) 2).trans_eq (mul_pow _ _ _)
  have h2 := norm_moeDrift_sub_meas_sq_le hf data θ₂ ν₁ ν₂; nlinarith

private theorem norm_moeDrift_sub_mcKean_sq_le {d n N : ℕ} [NeZero N] {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β) (data : Fin n → X × ℝ)
    (θ₁ θ₂ : Torus d) (x₁ x₂ : Fin N → Torus d) (μ : ProbabilityMeasure (Torus d)) :
    ‖moeDrift f data (θ₁, empiricalTorusMeasure x₁) - moeDrift f data (θ₂, μ)‖ ^ 2 ≤
      3 * ((d : ℝ) * β * (n : ℝ) * (labelBound data + 1)) ^ 2 * ‖θ₁ - θ₂‖ ^ 2 +
      3 * (α ^ 2 * (d : ℝ) * (n : ℝ)) ^ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖x₁ k - x₂ k‖ ^ 2) +
      3 * ((d : ℝ) * α) ^ 2 * (n : ℝ) * ∑ j : Fin n,
        (∫ z₀, torusExpert f z₀ (data j).1 ∂(empiricalTorusMeasure x₂ : Measure (Torus d)) -
          ∫ z₀, torusExpert f z₀ (data j).1 ∂(μ : Measure (Torus d))) ^ 2 := by
  have htri : ‖moeDrift f data (θ₁, empiricalTorusMeasure x₁) - moeDrift f data (θ₂, μ)‖ ≤
      ‖moeDrift f data (θ₁, empiricalTorusMeasure x₁) -
        moeDrift f data (θ₂, empiricalTorusMeasure x₁)‖ +
      ‖moeDrift f data (θ₂, empiricalTorusMeasure x₁) -
        moeDrift f data (θ₂, empiricalTorusMeasure x₂)‖ +
      ‖moeDrift f data (θ₂, empiricalTorusMeasure x₂) - moeDrift f data (θ₂, μ)‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (moeDrift f data (θ₁, empiricalTorusMeasure x₁))
      (moeDrift f data (θ₂, empiricalTorusMeasure x₁)) (moeDrift f data (θ₂, μ)),
      norm_sub_le_norm_sub_add_norm_sub (moeDrift f data (θ₂, empiricalTorusMeasure x₁))
      (moeDrift f data (θ₂, empiricalTorusMeasure x₂)) (moeDrift f data (θ₂, μ))]
  have hsq := sq_le_3sum (norm_nonneg _) htri
  have h12 := (pow_le_pow_left₀ (norm_nonneg _) (hf.norm_moeDrift_sub_left_le data θ₁ θ₂
    (empiricalTorusMeasure x₁)) 2).trans_eq (mul_pow _ _ _)
  have h23 := ((pow_le_pow_left₀ (norm_nonneg _) (hf.norm_moeDrift_sub_right_le data θ₂
    (empiricalTorusMeasure x₁) (empiricalTorusMeasure x₂)) 2).trans_eq (mul_pow _ _ _)).trans
    (mul_le_mul_of_nonneg_left (wassersteinDist_sq_empiricalTorusMeasure_le x₁ x₂) (sq_nonneg _))
  have h34 := norm_moeDrift_sub_meas_sq_le hf data θ₂ (empiricalTorusMeasure x₂) μ; nlinarith
private theorem cont_int_torusExpert {d : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ}
    (hf : ExpertRegularity f α β) (x : X) : Continuous fun ν : ProbabilityMeasure (Torus d) ↦
      ∫ z₀, torusExpert f z₀ x ∂(ν : Measure (Torus d)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    ⟨⟨fun z₀ ↦ torusExpert f z₀ x, hf.continuous_torusExpert x⟩, 2, fun θ₁ θ₂ ↦ by
      rw [Real.dist_eq]; exact (abs_sub_le_of_abs
        (hf.abs_torusExpert_le_one θ₁ x) (hf.abs_torusExpert_le_one θ₂ x)).trans_eq (mul_one 2)⟩
private theorem abs_int_torusExpert_le_one {d : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ}
    {α β : ℝ} (hf : ExpertRegularity f α β) (x : X) (ν : ProbabilityMeasure (Torus d)) :
    |∫ z₀, torusExpert f z₀ x ∂(ν : Measure (Torus d))| ≤ 1 :=
  abs_int_prob_le ν fun θ ↦ hf.abs_torusExpert_le_one θ x

/-- Dimension-free `O(1 / N)` pathwise propagation-of-chaos rate for `moeDrift`. -/
theorem integral_sup_moe_particle_sub_mcKean_sq_le_inv
    {d n : ℕ} {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P)
    (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (μ : ℝ → ProbabilityMeasure (Torus d))
    (hΘ : ∀ (N : ℕ) [NeZero N], IsParticleSystemStrongSolution (moeDrift f data) T (Θ₀ N) (Θ N))
    (hΘbar : ∀ (N : ℕ) [NeZero N] (i : Fin N), IsMcKeanStrongSolution P (moeDrift f data) T
      (fun ω ↦ Θ₀ N ω i) (fun t ω ↦ Θbar N t ω i) μ) :
    ∃ C_moe > 0, ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ∫ ω, (⨆ t : Icc 0 T, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ 2) ∂P ≤ C_moe * (N : ℝ)⁻¹ := by
  have hb₀ := isLip_moeDrift_pos hf data; obtain ⟨Ψ, μ_fl, hΨ_cont, _, _, hΨ_sol⟩ :=
    exists_mcKeanFlow (lt_max_of_lt_right one_pos) hb₀ hT μ₀
  choose Φ hΦ using fun (N : ℕ) [NeZero N] ↦
    exists_particleSystemFlow (lt_max_of_lt_right one_pos) hb₀ hT (N := N)
  let A₁ : ℝ := 3 * ((d : ℝ) * β * (n : ℝ) * (labelBound data + 1)) ^ 2
  let A₂ : ℝ := 3 * (α ^ 2 * (d : ℝ) * (n : ℝ)) ^ 2; let A₃ : ℝ := 3 * ((d : ℝ) * α) ^ 2 * (n : ℝ)
  let C_moe : ℝ := max (T * ((A₁ * T) * T * Real.exp ((A₁ * T) * T) + 1) *
    ((A₂ * T) * (A₃ * T) * T * Real.exp ((A₁ * T + A₂ * T) * T) + A₃ * T) * (n : ℝ)) 1
  refine ⟨C_moe, lt_max_of_lt_right one_pos, fun N _ i ↦ ?_⟩
  have hΘ_eq := (hΘ N).unique hT.le hb₀ ((hΦ N).2.2.2 (hΘ₀_meas N))
  have hΘbar_eq := fun m : Fin N ↦ (hΘbar N m).unique hT.le hb₀
    (hΨ_sol P ((measurable_pi_apply m).comp (hΘ₀_meas N)) (hΘ₀_law N m))
  let F : (Fin N → Torus d) → ProbabilityMeasure (Torus d) → ℝ := fun x ν ↦ ∑ j : Fin n,
    (∫ z₀, torusExpert f z₀ (data j).1 ∂(empiricalTorusMeasure x : Measure (Torus d)) -
      ∫ z₀, torusExpert f z₀ (data j).1 ∂(ν : Measure (Torus d))) ^ 2
  have hF_c : Continuous (Function.uncurry F) := continuous_finsetSum Finset.univ fun j _ ↦
    (((cont_int_torusExpert hf (data j).1).comp ((continuous_empiricalTorusMeasure d N).comp
      continuous_fst)).sub ((cont_int_torusExpert hf (data j).1).comp continuous_snd)).pow 2
  have hF_b : ∀ x ν, 0 ≤ F x ν ∧ F x ν ≤ 4 * n := fun x ν ↦
    ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, (Finset.sum_le_sum (g := fun _ : Fin n ↦ (4 : ℝ))
      fun j _ ↦ ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le_of_abs
        (abs_int_torusExpert_le_one hf (data j).1 (empiricalTorusMeasure x))
        (abs_int_torusExpert_le_one hf (data j).1 ν)).trans_eq (mul_one 2)) 2)).trans_eq
        (by norm_num)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)⟩
  have hF_i : ∀ s ∈ Icc 0 T, ∫ ω, F (fun m ↦ Ψ s (Θ₀ N ω m)) (μ_fl s) ∂P ≤ (n : ℝ) * (N : ℝ)⁻¹ :=
    fun s hs ↦ by
      have hΘb_s := fun m : Fin N ↦
        hΨ_sol P ((measurable_pi_apply m).comp (hΘ₀_meas N)) (hΘ₀_law N m)
      have hind : iIndepFun (fun (m : Fin N) ω ↦ Ψ s (Θ₀ N ω m)) P :=
        (hΘ₀_indep N).comp (fun _ x ↦ Ψ s x) fun _ ↦
          (hΨ_cont.comp (Continuous.prodMk_right s)).measurable
      have hj_int : ∀ j : Fin n, Integrable (fun ω ↦ (∫ z₀, torusExpert f z₀ (data j).1
          ∂(empiricalTorusMeasure (fun m ↦ Ψ s (Θ₀ N ω m)) : Measure (Torus d)) -
          ∫ z₀, torusExpert f z₀ (data j).1 ∂(μ_fl s : Measure (Torus d))) ^ 2) P := fun j ↦
        int_sq_of_bd P 2 (((((cont_int_torusExpert hf (data j).1).comp
          (continuous_empiricalTorusMeasure d N)).sub continuous_const).measurable.comp
          (measurable_pi_iff.mpr fun m ↦ (hΘb_s m).measurable_state s hs)).aemeasurable)
          fun ω ↦ (abs_sub_le_of_abs (abs_int_torusExpert_le_one hf (data j).1 _)
            (abs_int_torusExpert_le_one hf (data j).1 _)).trans_eq (mul_one 2)
      rw [show (fun ω ↦ F (fun m ↦ Ψ s (Θ₀ N ω m)) (μ_fl s)) = fun ω ↦ ∑ j : Fin n, _ from rfl,
        integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (N : ℝ)⁻¹) fun j _ ↦ ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
      simpa only [one_pow, one_div] using int_emp_sub_sq_le P (μ_fl s) hind
        (fun m ↦ ⟨((hΘb_s m).measurable_state s hs).aemeasurable, ((hΘb_s m).law_eq s hs).symm⟩)
        (hf.continuous_torusExpert (data j).1).measurable
        (fun θ ↦ hf.abs_torusExpert_le_one θ (data j).1)
  have hS := (particle_mcKean_flow_gronwall P hb₀ hT hΨ_cont (hΨ_sol P) (hΦ N).1 (hΦ N).2.2.2
    (hΘ₀_meas N) (hΘ₀_law N) hF_c hF_b (by positivity) (by positivity) (by positivity)
    (by positivity) (fun x₁ x₂ ν m ↦ norm_moeDrift_sub_mcKean_sq_le hf data (x₁ m) (x₂ m) x₁ x₂ ν)
    hF_i).2 i
  rw [show (fun ω ↦ ⨆ t : Icc 0 T, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ 2) = fun ω ↦
    ⨆ t : Icc 0 T, ‖Φ N t.1 (Θ₀ N ω) i - Ψ t.1 (Θ₀ N ω i)‖ ^ 2 from funext fun ω ↦
      congr_arg iSup (funext fun t ↦ by rw [congr_fun (hΘ_eq t.1 t.2) ω,
        congr_fun (hΘbar_eq i t.1 t.2).1 ω])]
  exact hS.trans ((mul_le_mul_of_nonneg_right (le_max_left _ 1) (by positivity)).trans_eq'
    (by ring))

private theorem inv_sub_inv_bounds {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁) :
    ((N₂ : ℝ) * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) ^ 2 ≤ (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) ∧
      (((N₁ : ℝ) - (N₂ : ℝ)) / (N₁ : ℝ) ^ 2 ≤ (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) := by
  have h1 : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  have h2 : 0 < (N₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₂)
  have h12 : (N₂ : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr hN
  have hm : (N₂ : ℝ) * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) ≤ 1 := by
    rw [mul_sub, mul_inv_cancel₀ h2.ne']; exact sub_le_self 1 (by positivity)
  refine ⟨by rw [sq, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right hm
      (sub_nonneg.mpr (inv_anti₀ h2 h12))).trans_eq (one_mul _),
    (by field_simp [h1.ne', h2.ne'] : (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹ =
      ((N₁ : ℝ) - (N₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ))) ▸ div_le_div_of_nonneg_left
      (sub_nonneg.mpr h12) (mul_pos h1 h2) (sq (N₁ : ℝ) ▸ mul_le_mul_of_nonneg_left h12 h1.le)⟩
private theorem abs_inv_le_one (N : ℕ) [NeZero N] : |(N : ℝ)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos N)
private noncomputable def splitCoeff (N₁ N₂ : ℕ) (i : Fin N₁) : ℝ :=
  if i.1 < N₂ then (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹ else (N₁ : ℝ)⁻¹
private theorem splitCoeff_castLE {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁) (i : Fin N₂) :
    splitCoeff N₁ N₂ (Fin.castLE hN i) = (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ absurd i.2 h
private theorem splitCoeff_ge {N₁ N₂ : ℕ} {i : Fin N₁} (hi : N₂ ≤ i.1) :
    splitCoeff N₁ N₂ i = (N₁ : ℝ)⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd hi (not_le.mpr h)
private theorem abs_splitCoeff_le_one {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (i : Fin N₁) :
    |splitCoeff N₁ N₂ i| ≤ 1 := by
  dsimp [splitCoeff]; split_ifs
  · have h1 := abs_inv_le_one N₁; have h2 := abs_inv_le_one N₂
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h1, abs_le.mp h2,
      show (0 : ℝ) ≤ (N₁ : ℝ)⁻¹ by positivity, show (0 : ℝ) ≤ (N₂ : ℝ)⁻¹ by positivity])
  · exact abs_inv_le_one N₁
private theorem sum_filter_ge_split {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁) (F : Fin N₁ → ℝ) :
    ∑ i : Fin N₁, F i = (∑ i : Fin N₂, F (Fin.castLE hN i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin N₁ ↦ N₂ ≤ i.1), F i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N₁ ↦ i.1 < N₂) F]
  simp_rw [not_lt]; congr 1
  exact (Finset.sum_bij (fun i _ ↦ Fin.castLE hN i) (fun i _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, i.2⟩) (fun _ _ _ _ h ↦ Fin.castLE_injective hN h) (fun j hj ↦
      ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl).symm
private theorem card_filter_ge {N₁ N₂ : ℕ} (hN : N₂ ≤ N₁) :
    ((Finset.univ.filter (fun i : Fin N₁ ↦ N₂ ≤ i.1)).card : ℝ) = (N₁ : ℝ) - (N₂ : ℝ) := by
  have h1 := sum_filter_ge_split hN (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  linarith
private theorem sum_splitCoeff_sq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁) :
    ∑ i : Fin N₁, splitCoeff N₁ N₂ i ^ 2 = (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹ := by
  rw [sum_filter_ge_split hN (fun i ↦ splitCoeff N₁ N₂ i ^ 2),
    Finset.sum_congr rfl fun i hi ↦ congrArg (· ^ 2) (splitCoeff_ge (Finset.mem_filter.mp hi).2),
    Finset.sum_const, nsmul_eq_mul, card_filter_ge hN]
  simp only [splitCoeff_castLE hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N₁), Nat.cast_ne_zero.mpr (NeZero.ne N₂)]; ring
private theorem int_emp_sub_decomp {d N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁)
    (g : Torus d → ℝ) (x₁ : Fin N₁ → Torus d) (x₂ : Fin N₂ → Torus d) (y : Fin N₁ → Torus d)
    (m : ℝ) :
    ∫ z, g z ∂(empiricalTorusMeasure x₁ : Measure (Torus d)) -
      ∫ z, g z ∂(empiricalTorusMeasure x₂ : Measure (Torus d)) =
      (N₁ : ℝ)⁻¹ * ∑ i : Fin N₂, (g (x₁ (Fin.castLE hN i)) - g (x₂ i)) +
      ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ i : Fin N₂, (g (x₂ i) - g (y (Fin.castLE hN i))) +
      (N₁ : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N₁ ↦ N₂ ≤ i.1), (g (x₁ i) - g (y i)) +
      ∑ i : Fin N₁, splitCoeff N₁ N₂ i * (g (y i) - m) := by
  rw [integral_empiricalTorusMeasure, integral_empiricalTorusMeasure, smul_eq_mul, smul_eq_mul,
    sum_filter_ge_split hN (fun i ↦ g (x₁ i)),
    sum_filter_ge_split hN (fun i ↦ splitCoeff N₁ N₂ i * (g (y i) - m))]
  have h4a : ∑ i : Fin N₂, splitCoeff N₁ N₂ (Fin.castLE hN i) * (g (y (Fin.castLE hN i)) - m) =
      ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ i : Fin N₂, (g (y (Fin.castLE hN i)) - m) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [splitCoeff_castLE hN i]
  have h4b : ∑ i ∈ Finset.univ.filter (fun i : Fin N₁ ↦ N₂ ≤ i.1),
      splitCoeff N₁ N₂ i * (g (y i) - m) =
      (N₁ : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N₁ ↦ N₂ ≤ i.1), (g (y i) - m) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [splitCoeff_ge (Finset.mem_filter.mp hi).2]
  rw [h4a, h4b]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, card_filter_ge hN]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N₁), Nat.cast_ne_zero.mpr (NeZero.ne N₂)]; ring
private theorem int_moe_particle_sub_particle_exch {d N₁ N₂ : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ₀ : ProbabilityMeasure (Torus d)) {X₀ : ℕ → Ω → Torus d} (hX₀_i : iIndepFun X₀ P)
    (hX₀_l : ∀ m, HasLaw (X₀ m) (μ₀ : Measure (Torus d)) P)
    {Φ₁ : ℝ → (Fin N₁ → Torus d) → Fin N₁ → Torus d}
    {Φ₂ : ℝ → (Fin N₂ → Torus d) → Fin N₂ → Torus d}
    (hΦ₁_c : Continuous (Function.uncurry Φ₁)) (hΦ₂_c : Continuous (Function.uncurry Φ₂))
    (hΦ₁_p : ∀ (σ : Equiv.Perm (Fin N₁)) t x, Φ₁ t (x ∘ σ) = Φ₁ t x ∘ σ)
    (hΦ₂_p : ∀ (σ : Equiv.Perm (Fin N₂)) t x, Φ₂ t (x ∘ σ) = Φ₂ t x ∘ σ)
    (hN : N₂ ≤ N₁) {k i : ℕ} (hk₂ : k < N₂) (hi₂ : i < N₂) (s : ℝ) :
    ∫ ω, ‖Φ₁ s (fun m : Fin N₁ ↦ X₀ m.1 ω) ⟨k, lt_of_lt_of_le hk₂ hN⟩ -
        Φ₂ s (fun m : Fin N₂ ↦ X₀ m.1 ω) ⟨k, hk₂⟩‖ ^ 2 ∂P =
      ∫ ω, ‖Φ₁ s (fun m : Fin N₁ ↦ X₀ m.1 ω) ⟨i, lt_of_lt_of_le hi₂ hN⟩ -
        Φ₂ s (fun m : Fin N₂ ↦ X₀ m.1 ω) ⟨i, hi₂⟩‖ ^ 2 ∂P := by
  let k₁ : Fin N₁ := ⟨k, lt_of_lt_of_le hk₂ hN⟩; let i₁ : Fin N₁ := ⟨i, lt_of_lt_of_le hi₂ hN⟩
  let k₂ : Fin N₂ := ⟨k, hk₂⟩; let i₂ : Fin N₂ := ⟨i, hi₂⟩; let σ := Equiv.swap k₁ i₁
  let σ₂ := Equiv.swap k₂ i₂; let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N₁ ↦ Torus d) σ
  have he_apply : ∀ (x : Fin N₁ → Torus d) (m : Fin N₁), e x m = x (σ m) := fun x m ↦ by
    calc e x m = e x (σ (σ m)) := by rw [Equiv.swap_apply_self]
      _ = x (σ m) := by simpa [e] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N₁ ↦ Torus d) σ x (σ m)
  have hres : ∀ x : Fin N₁ → Torus d, (fun m : Fin N₂ ↦ e x ⟨m.1, lt_of_lt_of_le m.2 hN⟩) =
      (fun m : Fin N₂ ↦ x ⟨m.1, lt_of_lt_of_le m.2 hN⟩) ∘ σ₂ := fun x ↦ funext fun m ↦ by
    rw [he_apply]; dsimp only [Function.comp_def]; congr 1
    rw [Fin.ext_iff]; simp only [σ, σ₂, Equiv.swap_apply_def, Fin.ext_iff, k₁, k₂, i₁, i₂]
    split_ifs <;> rfl
  have hlaw : HasLaw (fun ω (m : Fin N₁) ↦ X₀ m.1 ω)
      (Measure.pi fun _ : Fin N₁ ↦ (μ₀ : Measure (Torus d))) P :=
    (hX₀_i.precomp Fin.val_injective).hasLaw_pi fun m ↦ hX₀_l m.1
  let G : (Fin N₁ → Torus d) → ℝ := fun x ↦
    ‖Φ₁ s x k₁ - Φ₂ s (fun m : Fin N₂ ↦ x ⟨m.1, lt_of_lt_of_le m.2 hN⟩) k₂‖ ^ 2
  have hGc : ∀ (a₁ : Fin N₁) (a₂ : Fin N₂), Continuous fun x : Fin N₁ → Torus d ↦
      ‖Φ₁ s x a₁ - Φ₂ s (fun m : Fin N₂ ↦ x ⟨m.1, lt_of_lt_of_le m.2 hN⟩) a₂‖ ^ 2 := fun a₁ a₂ ↦
    (((continuous_apply a₁).comp (hΦ₁_c.comp (Continuous.prodMk_right s))).sub
      ((continuous_apply a₂).comp ((hΦ₂_c.comp (Continuous.prodMk_right s)).comp (continuous_pi
        fun m ↦ continuous_apply (⟨m.1, lt_of_lt_of_le m.2 hN⟩ : Fin N₁))))).norm.pow 2
  have hGe : ∀ x, G (e x) =
      ‖Φ₁ s x i₁ - Φ₂ s (fun m : Fin N₂ ↦ x ⟨m.1, lt_of_lt_of_le m.2 hN⟩) i₂‖ ^ 2 := fun x ↦ by
    dsimp only [G]; rw [hres x, show e x = x ∘ σ from funext (he_apply x), hΦ₁_p σ s x,
      hΦ₂_p σ₂ s _]; simp [σ, σ₂, Equiv.swap_apply_left]
  change ∫ ω, (G ∘ fun ω (m : Fin N₁) ↦ X₀ m.1 ω) ω ∂P = _
  rw [hlaw.integral_comp (hGc k₁ k₂).aestronglyMeasurable,
    ← (measurePreserving_piCongrLeft (fun _ : Fin N₁ ↦ (μ₀ : Measure (Torus d))) σ).integral_comp'
      G, show (fun x ↦ G (e x)) = _ from funext hGe]
  exact (hlaw.integral_comp (hGc i₁ i₂).aestronglyMeasurable).symm
private noncomputable def wsumSq {ι : Type*} (F : Finset ι) (c a b : ι → ℝ) : ℝ :=
  (∑ i ∈ F, c i * (a i - b i)) ^ 2
private theorem wsumSq_bd {ι : Type*} (F : Finset ι) {c a b : ι → ℝ} {B : ℝ}
    (hc : ∀ i ∈ F, |c i| ≤ B) (ha : ∀ i ∈ F, |a i| ≤ 1) (hb : ∀ i ∈ F, |b i| ≤ 1) :
    0 ≤ wsumSq F c a b ∧ wsumSq F c a b ≤ (B * (F.card : ℝ) * 2) ^ 2 := by
  refine ⟨sq_nonneg _, (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B * 2) fun i hi ↦
    by rw [abs_mul]; exact mul_le_mul (hc i hi) ((abs_sub_le_of_abs (ha i hi) (hb i hi)).trans_eq
      (mul_one 2)) (abs_nonneg _) ((abs_nonneg _).trans (hc i hi))).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
private theorem meas_wsumSq {ι γ : Type*} [MeasurableSpace γ] (F : Finset ι) (c : ι → ℝ)
    (a b : γ → ι → ℝ) (ha : ∀ i ∈ F, Measurable fun q ↦ a q i)
    (hb : ∀ i ∈ F, Measurable fun q ↦ b q i) : Measurable fun q ↦ wsumSq F c (a q) (b q) :=
  (Finset.measurable_sum F fun i hi ↦ ((ha i hi).sub (hb i hi)).const_mul (c i)).pow_const 2
private theorem int_wsumSq {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Finset ι) (c : ι → ℝ) {a b : Ω → ι → ℝ} {B : ℝ}
    (hc : ∀ i ∈ F, |c i| ≤ B) (ha_m : ∀ i ∈ F, Measurable fun ω ↦ a ω i)
    (hb_m : ∀ i ∈ F, Measurable fun ω ↦ b ω i) (ha_b : ∀ ω, ∀ i ∈ F, |a ω i| ≤ 1)
    (hb_b : ∀ ω, ∀ i ∈ F, |b ω i| ≤ 1) : Integrable (fun ω ↦ wsumSq F c (a ω) (b ω)) P :=
  int_nn_of_le P ((B * (F.card : ℝ) * 2) ^ 2) (meas_wsumSq F c a b ha_m hb_m).aemeasurable
    fun ω ↦ wsumSq_bd F hc (ha_b ω) (hb_b ω)
private theorem contOn_wsumSq {ι : Type*} (F : Finset ι) (c : ι → ℝ) {T : ℝ} (a b : ℝ → ι → ℝ)
    (ha : ∀ i ∈ F, ContinuousOn (fun t ↦ a t i) (Icc 0 T))
    (hb : ∀ i ∈ F, ContinuousOn (fun t ↦ b t i) (Icc 0 T)) :
    ContinuousOn (fun t ↦ wsumSq F c (a t) (b t)) (Icc 0 T) :=
  (continuousOn_finsetSum F fun i hi ↦ continuousOn_const.mul ((ha i hi).sub (hb i hi))).pow 2
private theorem int_norm_sq_le_int_sup_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Ω → Torus d}
    (hu_m : ∀ t ∈ Icc 0 T, Measurable (u t)) (hv_m : ∀ t ∈ Icc 0 T, Measurable (v t))
    (hu_c : ∀ ω, ContinuousOn (fun t ↦ u t ω) (Icc 0 T))
    (hv_c : ∀ ω, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ ω, ‖u s ω - v s ω‖ ^ 2 ∂P ≤ ∫ ω, (⨆ t : Icc 0 T, ‖u t.1 ω - v t.1 ω‖ ^ 2) ∂P := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  have hsup : Integrable (fun ω ↦ ⨆ t : Icc 0 T, ‖u t.1 ω - v t.1 ω‖ ^ 2) P := by
    simpa only [Real.rpow_two] using integrable_ciSup_norm_sub_rpow P hT zero_le_two (u := u)
      (v := v) (fun t ht ↦ (hu_m t ht).aemeasurable)
      (fun t ht ↦ (hv_m t ht).aemeasurable) hu_c hv_c
  exact integral_mono (int_torus_sq_diff P (hu_m s hs).aemeasurable (hv_m s hs).aemeasurable)
    hsup fun ω ↦ le_ciSup (f := fun t : Icc 0 T ↦ ‖u t.1 ω - v t.1 ω‖ ^ 2)
      ⟨(2 * d * Real.pi) ^ 2, by rintro _ ⟨t, rfl⟩; exact norm_torus_sub_sq_le _ _⟩ ⟨s, hs⟩
private theorem int_wsumSq_lip_le {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Torus d → ℝ} {α : ℝ} (hg_m : Measurable g)
    (hg_b : ∀ θ, |g θ| ≤ 1) (hg_l : ∀ θ₁ θ₂, |g θ₁ - g θ₂| ≤ α * ‖θ₁ - θ₂‖)
    (F : Finset ι) (c : ℝ) (a b : Ω → ι → Torus d)
    (ha_m : ∀ i ∈ F, Measurable fun ω ↦ a ω i) (hb_m : ∀ i ∈ F, Measurable fun ω ↦ b ω i)
    {R : ℝ} (hbd : ∑ i ∈ F, ∫ ω, ‖a ω i - b ω i‖ ^ 2 ∂P ≤ R) :
    Integrable (fun ω ↦ wsumSq F (fun _ ↦ c) (fun i ↦ g (a ω i)) (fun i ↦ g (b ω i))) P ∧
    ∫ ω, wsumSq F (fun _ ↦ c) (fun i ↦ g (a ω i)) (fun i ↦ g (b ω i)) ∂P ≤
      c ^ 2 * (F.card : ℝ) * α ^ 2 * R := by
  have hI := int_wsumSq P F (fun _ ↦ c) (a := fun ω i ↦ g (a ω i)) (b := fun ω i ↦ g (b ω i))
    (B := |c|) (fun _ _ ↦ le_rfl) (fun i hi ↦ hg_m.comp (ha_m i hi))
    (fun i hi ↦ hg_m.comp (hb_m i hi)) (fun _ _ _ ↦ hg_b _) (fun _ _ _ ↦ hg_b _)
  have hI_sum : Integrable (fun ω ↦ c ^ 2 * (F.card : ℝ) * α ^ 2 *
      ∑ i ∈ F, ‖a ω i - b ω i‖ ^ 2) P := (integrable_finsetSum F fun i hi ↦
    int_torus_sq_diff P (ha_m i hi).aemeasurable (hb_m i hi).aemeasurable).const_mul _
  refine ⟨hI, (integral_mono hI hI_sum fun ω ↦ ?_).trans ?_⟩
  · have hsum : ∑ i ∈ F, (g (a ω i) - g (b ω i)) ^ 2 ≤
        α ^ 2 * ∑ i ∈ F, ‖a ω i - b ω i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ((sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hg_l _ _) 2)).trans_eq (mul_pow _ _ _)
    dsimp only [wsumSq]; rw [← Finset.mul_sum, mul_pow]
    exact (mul_le_mul_of_nonneg_left ((sq_sum_le_card_mul_sum_sq (s := F)
      (f := fun i ↦ g (a ω i) - g (b ω i))).trans (mul_le_mul_of_nonneg_left hsum
        (Nat.cast_nonneg _))) (sq_nonneg c)).trans_eq (by ring)
  · rw [integral_const_mul, integral_finsetSum F fun i hi ↦
      int_torus_sq_diff P (ha_m i hi).aemeasurable (hb_m i hi).aemeasurable]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
private noncomputable def empTermRes {d N₁ N₂ : ℕ} (hN : N₂ ≤ N₁)
    (g : Torus d → ℝ) (x₁ : Fin N₁ → Torus d) (x₂ : Fin N₂ → Torus d) (y : Fin N₁ → Torus d)
    (m : ℝ) : ℝ :=
  wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹) (fun i ↦ g (x₁ (Fin.castLE hN i))) (fun i ↦ g (x₂ i)) +
  wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹)
    (fun i ↦ g (x₂ i)) (fun i ↦ g (y (Fin.castLE hN i))) +
  wsumSq (Finset.univ.filter fun i : Fin N₁ ↦ N₂ ≤ i.1) (fun _ ↦ (N₁ : ℝ)⁻¹)
    (fun i ↦ g (x₁ i)) (fun i ↦ g (y i)) +
  wsumSq Finset.univ (splitCoeff N₁ N₂) (fun i ↦ g (y i)) (fun _ ↦ m)
private theorem empTermRes_bounds {d N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁)
    {g : Torus d → ℝ} (hg : ∀ θ, |g θ| ≤ 1) (x₁ : Fin N₁ → Torus d) (x₂ : Fin N₂ → Torus d)
    (y : Fin N₁ → Torus d) {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ empTermRes hN g x₁ x₂ y m ∧ empTermRes hN g x₁ x₂ y m ≤ 4 * (2 * (N₁ : ℝ)) ^ 2 := by
  have h12 : (N₂ : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr hN
  have hle : ∀ {ι : Type} (F : Finset ι) (c a b : ι → ℝ), (F.card : ℝ) ≤ N₁ →
      (∀ i ∈ F, |c i| ≤ 1) → (∀ i ∈ F, |a i| ≤ 1) → (∀ i ∈ F, |b i| ≤ 1) →
      wsumSq F c a b ≤ (2 * (N₁ : ℝ)) ^ 2 := fun {ι} F c a b hF hc ha hb ↦
    (wsumSq_bd F hc ha hb).2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hsc : ((Finset.univ.filter fun i : Fin N₁ ↦ N₂ ≤ i.1).card : ℝ) ≤ N₁ := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin N₁)
  have h_inv_sub : |(N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹| ≤ 1 := splitCoeff_castLE hN ⟨0, NeZero.pos N₂⟩ ▸
    abs_splitCoeff_le_one (N₁ := N₁) (N₂ := N₂) (Fin.castLE hN ⟨0, NeZero.pos N₂⟩)
  refine ⟨by dsimp only [empTermRes, wsumSq]; positivity, (add_le_add (add_le_add (add_le_add
    (hle _ _ _ _ (by simp [h12]) (fun _ _ ↦ abs_inv_le_one N₁) (fun _ _ ↦ hg _) fun _ _ ↦ hg _)
    (hle _ _ _ _ (by simp [h12]) (fun _ _ ↦ h_inv_sub) (fun _ _ ↦ hg _) fun _ _ ↦ hg _))
    (hle _ _ _ _ hsc (fun _ _ ↦ abs_inv_le_one N₁) (fun _ _ ↦ hg _) fun _ _ ↦ hg _))
    (hle _ _ _ _ (by simp) (fun i _ ↦ abs_splitCoeff_le_one i) (fun _ _ ↦ hg _)
      fun _ _ ↦ hm)).trans_eq (by ring)⟩
private theorem contOn_empTermRes {d N₁ N₂ : ℕ} {T : ℝ} (hN : N₂ ≤ N₁)
    {g : Torus d → ℝ} (hg : Continuous g) {x₁ : ℝ → Fin N₁ → Torus d} {x₂ : ℝ → Fin N₂ → Torus d}
    {y : ℝ → Fin N₁ → Torus d} {m : ℝ → ℝ} (hx₁ : ∀ i, ContinuousOn (fun t ↦ x₁ t i) (Icc 0 T))
    (hx₂ : ∀ i, ContinuousOn (fun t ↦ x₂ t i) (Icc 0 T))
    (hy : ∀ i, ContinuousOn (fun t ↦ y t i) (Icc 0 T)) (hm : ContinuousOn m (Icc 0 T)) :
    ContinuousOn (fun t ↦ empTermRes hN g (x₁ t) (x₂ t) (y t) (m t)) (Icc 0 T) := by
  have h1 := contOn_wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹) (fun t (i : Fin N₂) ↦
    g (x₁ t (Fin.castLE hN i))) (fun t i ↦ g (x₂ t i)) (fun i _ ↦ hg.comp_continuousOn (hx₁ _))
    (fun i _ ↦ hg.comp_continuousOn (hx₂ i))
  have h2 := contOn_wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) (fun t (i : Fin N₂) ↦
    g (x₂ t i)) (fun t i ↦ g (y t (Fin.castLE hN i))) (fun i _ ↦ hg.comp_continuousOn (hx₂ i))
    (fun i _ ↦ hg.comp_continuousOn (hy _))
  have h3 := contOn_wsumSq (Finset.univ.filter fun i : Fin N₁ ↦ N₂ ≤ i.1) (fun _ ↦ (N₁ : ℝ)⁻¹)
    (fun t i ↦ g (x₁ t i)) (fun t i ↦ g (y t i)) (fun i _ ↦ hg.comp_continuousOn (hx₁ i))
    (fun i _ ↦ hg.comp_continuousOn (hy i))
  have h4 := contOn_wsumSq Finset.univ (splitCoeff N₁ N₂) (fun t (i : Fin N₁) ↦ g (y t i))
    (fun t _ ↦ m t) (fun i _ ↦ hg.comp_continuousOn (hy i)) (fun _ _ ↦ hm)
  exact ((h1.add h2).add h3).add h4
private theorem meas_empTermRes {d N₁ N₂ : ℕ} {γ : Type*}
    [MeasurableSpace γ] (hN : N₂ ≤ N₁) {g : Torus d → ℝ} (hg : Measurable g)
    {x₁ : γ → Fin N₁ → Torus d} {x₂ : γ → Fin N₂ → Torus d} {y : γ → Fin N₁ → Torus d} {m : γ → ℝ}
    (hx₁ : ∀ i, Measurable fun q ↦ x₁ q i) (hx₂ : ∀ i, Measurable fun q ↦ x₂ q i)
    (hy : ∀ i, Measurable fun q ↦ y q i) (hm : Measurable m) :
    Measurable fun q ↦ empTermRes hN g (x₁ q) (x₂ q) (y q) (m q) := by
  have h1 := meas_wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹) (fun q (i : Fin N₂) ↦
    g (x₁ q (Fin.castLE hN i))) (fun q i ↦ g (x₂ q i)) (fun i _ ↦ hg.comp (hx₁ _))
    (fun i _ ↦ hg.comp (hx₂ i))
  have h2 := meas_wsumSq Finset.univ (fun _ ↦ (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) (fun q (i : Fin N₂) ↦
    g (x₂ q i)) (fun q i ↦ g (y q (Fin.castLE hN i))) (fun i _ ↦ hg.comp (hx₂ i))
    (fun i _ ↦ hg.comp (hy _))
  have h3 := meas_wsumSq (Finset.univ.filter fun i : Fin N₁ ↦ N₂ ≤ i.1) (fun _ ↦ (N₁ : ℝ)⁻¹)
    (fun q i ↦ g (x₁ q i)) (fun q i ↦ g (y q i)) (fun i _ ↦ hg.comp (hx₁ i))
    (fun i _ ↦ hg.comp (hy i))
  have h4 := meas_wsumSq Finset.univ (splitCoeff N₁ N₂) (fun q (i : Fin N₁) ↦ g (y q i))
    (fun q _ ↦ m q) (fun i _ ↦ hg.comp (hy i)) (fun _ _ ↦ hm); exact ((h1.add h2).add h3).add h4
private theorem int_empTermRes_le {d N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hN : N₂ ≤ N₁)
    {g : Torus d → ℝ} {α : ℝ} (hg_m : Measurable g) (hg_b : ∀ θ, |g θ| ≤ 1)
    (hg_l : ∀ θ₁ θ₂, |g θ₁ - g θ₂| ≤ α * ‖θ₁ - θ₂‖) (x₁ : Ω → Fin N₁ → Torus d)
    (x₂ : Ω → Fin N₂ → Torus d) (y : Fin N₁ → Ω → Torus d) (ν : ProbabilityMeasure (Torus d))
    (hx₁ : ∀ i, Measurable fun ω ↦ x₁ ω i) (hx₂ : ∀ i, Measurable fun ω ↦ x₂ ω i)
    (hy : ∀ i, Measurable (y i)) (hy_ind : iIndepFun y P)
    (hy_law : ∀ i, HasLaw (y i) (ν : Measure (Torus d)) P) {U C_moe : ℝ} (hC : 0 ≤ C_moe)
    (hU : 0 ≤ U) (h12 : ∑ i : Fin N₂, ∫ ω, ‖x₁ ω (Fin.castLE hN i) - x₂ ω i‖ ^ 2 ∂P ≤
      (N₂ : ℝ) * U)
    (h2y : ∀ i : Fin N₂, ∫ ω, ‖x₂ ω i - y (Fin.castLE hN i) ω‖ ^ 2 ∂P ≤ C_moe * (N₂ : ℝ)⁻¹)
    (h1y : ∀ i : Fin N₁, ∫ ω, ‖x₁ ω i - y i ω‖ ^ 2 ∂P ≤ C_moe * (N₁ : ℝ)⁻¹) :
    Integrable (fun ω ↦ empTermRes hN g (x₁ ω) (x₂ ω) (fun i ↦ y i ω)
      (∫ z, g z ∂(ν : Measure (Torus d)))) P ∧
    ∫ ω, empTermRes hN g (x₁ ω) (x₂ ω) (fun i ↦ y i ω) (∫ z, g z ∂(ν : Measure (Torus d))) ∂P ≤
      α ^ 2 * U + (2 * α ^ 2 * C_moe + 1) * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) := by
  have hN₁ : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hN₂ : 0 < (N₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₂); have hinv := inv_sub_inv_bounds hN
  let S : Finset (Fin N₁) := Finset.univ.filter fun i ↦ N₂ ≤ i.1
  obtain ⟨hI1, hE1_raw⟩ := int_wsumSq_lip_le P hg_m hg_b hg_l Finset.univ (N₁ : ℝ)⁻¹
    (fun ω i ↦ x₁ ω (Fin.castLE hN i)) x₂ (fun i _ ↦ hx₁ _) (fun i _ ↦ hx₂ i) h12
  obtain ⟨hI2, hE2_raw⟩ := int_wsumSq_lip_le P hg_m hg_b hg_l Finset.univ
    ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) x₂ (fun ω i ↦ y (Fin.castLE hN i) ω) (fun i _ ↦ hx₂ i)
    (fun i _ ↦ hy _) (R := C_moe) <| (Finset.sum_le_sum fun i _ ↦ h2y i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN₂.ne'])
  obtain ⟨hI3, hE3_raw⟩ := int_wsumSq_lip_le P hg_m hg_b hg_l S (N₁ : ℝ)⁻¹ x₁
    (fun ω i ↦ y i ω) (fun i _ ↦ hx₁ i) (fun i _ ↦ hy i)
    (R := (S.card : ℝ) * (C_moe * (N₁ : ℝ)⁻¹)) <|
      (Finset.sum_le_sum fun i _ ↦ h1y i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hI4 := int_wsumSq P Finset.univ (splitCoeff N₁ N₂)
    (a := fun ω (i : Fin N₁) ↦ g (y i ω)) (b := fun _ _ ↦ ∫ z, g z ∂(ν : Measure (Torus d)))
    (B := 1) (fun i _ ↦ abs_splitCoeff_le_one i) (fun i _ ↦ hg_m.comp (hy i))
    (fun _ _ ↦ measurable_const) (fun _ _ _ ↦ hg_b _) (fun _ _ _ ↦ abs_int_prob_le ν hg_b)
  simp only [Finset.card_univ, Fintype.card_fin] at hE1_raw hE2_raw
  rw [show (S.card : ℝ) = (N₁ : ℝ) - (N₂ : ℝ) from card_filter_ge hN] at hE3_raw
  have hE1 : (N₁ : ℝ)⁻¹ ^ 2 * (N₂ : ℝ) * α ^ 2 * ((N₂ : ℝ) * U) ≤ α ^ 2 * U :=
    ((mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) ((div_le_one hN₁).mpr
      (Nat.cast_le.mpr hN)) 2).trans_eq (one_pow 2)) (mul_nonneg (sq_nonneg α) hU)).trans_eq
      (one_mul _)).trans_eq' (by ring)
  have hE2 : ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) ^ 2 * (N₂ : ℝ) * α ^ 2 * C_moe ≤
      α ^ 2 * C_moe * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) :=
    ((mul_le_mul_of_nonneg_right hinv.1 (mul_nonneg (sq_nonneg α) hC)).trans_eq'
      (by ring)).trans_eq (by ring)
  have hsub1 : ((N₁ : ℝ) - (N₂ : ℝ)) / (N₁ : ℝ) ≤ 1 :=
    (div_le_one hN₁).mpr (sub_le_self _ (Nat.cast_nonneg _))
  have hE3 : (N₁ : ℝ)⁻¹ ^ 2 * ((N₁ : ℝ) - (N₂ : ℝ)) * α ^ 2 * (((N₁ : ℝ) - (N₂ : ℝ)) *
      (C_moe * (N₁ : ℝ)⁻¹)) ≤ α ^ 2 * C_moe * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul hsub1 hinv.2 (div_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr hN)) (sq_nonneg _)) zero_le_one) (mul_nonneg (sq_nonneg α) hC)).trans_eq'
      (by field_simp [hN₁.ne'])).trans_eq (by ring)
  have hE4 : ∫ ω, wsumSq Finset.univ (splitCoeff N₁ N₂) (fun i ↦ g (y i ω))
      (fun _ ↦ ∫ z, g z ∂(ν : Measure (Torus d))) ∂P ≤ (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹ :=
    (int_sum_mul_sub_sq_le P (hy_ind.comp (fun _ θ ↦ g θ) fun _ ↦ hg_m)
      (fun i ↦ (hg_m.comp (hy i)).aemeasurable) (fun i ω ↦ hg_b (y i ω))
      (fun i ↦ (hy_law i).integral_comp hg_m.aestronglyMeasurable) (splitCoeff N₁ N₂)).trans_eq
      (by rw [one_pow, one_mul, sum_splitCoeff_sq hN])
  exact ⟨((hI1.add hI2).add hI3).add hI4, (int_add4_le hI1 hI2 hI3 hI4 (hE1_raw.trans hE1)
    (hE2_raw.trans hE2) (hE3_raw.trans hE3) hE4).trans_eq (by ring)⟩

/-- **Section 3 inter-`N` exchangeable Cauchy estimate (`stimaL2`, eq. `730`)**. -/
theorem integral_sup_moe_particle_sub_particle_sq_le
    {d n : ℕ} {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (θ₀ : ℕ → Ω → Torus d) (hθ₀_meas : ∀ k, Measurable (θ₀ k))
    (hθ₀_indep : ProbabilityTheory.iIndepFun θ₀ P)
    (hθ₀_law : ∀ k, ProbabilityTheory.HasLaw (θ₀ k) (μ₀ : Measure (Torus d)) P)
    (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (hΘ : ∀ (N : ℕ) [NeZero N],
      IsParticleSystemStrongSolution (moeDrift f data) T (fun ω (i : Fin N) ↦ θ₀ i.1 ω) (Θ N)) :
    ∃ C_cauchy > 0, ∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁) (k : ℕ) (hk₂ : k < N₂),
      ∫ ω, (⨆ t : Icc 0 T,
        ‖Θ N₁ t.1 ω ⟨k, lt_of_lt_of_le hk₂ hN⟩ - Θ N₂ t.1 ω ⟨k, hk₂⟩‖ ^ 2) ∂P ≤
        C_cauchy * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹) := by
  have hb₀ := isLip_moeDrift_pos hf data
  obtain ⟨Ψ, μ, hΨ_cont, _, _, hΨ_sol⟩ := exists_mcKeanFlow (lt_max_of_lt_right one_pos) hb₀ hT μ₀
  choose Φ hΦ using fun (N : ℕ) [NeZero N] ↦
    exists_particleSystemFlow (lt_max_of_lt_right one_pos) hb₀ hT (N := N)
  let θbar : ℕ → ℝ → Ω → Torus d := fun m t ω ↦ Ψ t (θ₀ m ω)
  let Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d := fun N _ ω i ↦ θ₀ i.1 ω
  have hΘ₀_m : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N) := fun _ _ ↦
    measurable_pi_iff.mpr fun i ↦ hθ₀_meas i.1
  have hΘbar_s : ∀ m, IsMcKeanStrongSolution P (moeDrift f data) T (θ₀ m) (θbar m) μ :=
    fun m ↦ hΨ_sol P (hθ₀_meas m) (hθ₀_law m)
  obtain ⟨C_moe, hC_moe_pos, hmoe⟩ :=
    integral_sup_moe_particle_sub_mcKean_sq_le_inv P hf data hT μ₀ Θ₀ hΘ₀_m
      (fun _ _ ↦ hθ₀_indep.precomp Fin.val_injective) (fun _ _ i ↦ hθ₀_law i.1) Θ
      (fun _ _ t ω i ↦ θbar i.1 t ω) μ hΘ (fun _ _ i ↦ hΘbar_s i.1)
  let c : ℝ := 2 * T * ((d : ℝ) * β * (n : ℝ) * (labelBound data + 1)) ^ 2
  let A : ℝ := 8 * T * ((d : ℝ) * α) ^ 2 * (n : ℝ) ^ 2 * α ^ 2
  let K_r : ℝ := 8 * T * ((d : ℝ) * α) ^ 2 * (n : ℝ) ^ 2 * (2 * α ^ 2 * C_moe + 1)
  let C_cauchy : ℝ := max (T * ((c + A) * T * Real.exp ((c + A) * T) + 1) * K_r) 1
  refine ⟨C_cauchy, lt_max_of_lt_right one_pos, fun {N₁ N₂} _ _ hN k hk₂ ↦ ?_⟩
  let k₁ : Fin N₁ := ⟨k, lt_of_lt_of_le hk₂ hN⟩; let k₂ : Fin N₂ := ⟨k, hk₂⟩
  let ΔN : ℝ := (N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹; have hΔN : 0 ≤ ΔN := sub_nonneg.mpr
    (inv_anti₀ (Nat.cast_pos.mpr (NeZero.pos N₂)) (Nat.cast_le.mpr hN))
  let Θ₁' : ℝ → Ω → Fin N₁ → Torus d := fun t ω ↦ Φ N₁ t (Θ₀ N₁ ω)
  let Θ₂' : ℝ → Ω → Fin N₂ → Torus d := fun t ω ↦ Φ N₂ t (Θ₀ N₂ ω)
  have hΘ₁_eq := (hΘ N₁).unique hT.le hb₀ ((hΦ N₁).2.2.2 (hΘ₀_m N₁))
  have hΘ₂_eq := (hΘ N₂).unique hT.le hb₀ ((hΦ N₂).2.2.2 (hΘ₀_m N₂))
  have hΘ₁'_s := (hΦ N₁).2.2.2 (hΘ₀_m N₁); have hΘ₂'_s := (hΦ N₂).2.2.2 (hΘ₀_m N₂)
  have hμ_c := (hΘbar_s 0).continuousOn_measure
  let u : ℝ → Ω → ℝ := fun t ω ↦ ‖Θ₁' t ω k₁ - Θ₂' t ω k₂‖ ^ 2
  let r : ℝ → Ω → ℝ := fun s ω ↦ 8 * T * ((d : ℝ) * α) ^ 2 * (n : ℝ) * ∑ j : Fin n,
    empTermRes hN (fun θ ↦ torusExpert f θ (data j).1) (Θ₁' s ω) (Θ₂' s ω) (fun m ↦ θbar m.1 s ω)
      (∫ z₀, torusExpert f z₀ (data j).1 ∂(μ s : Measure (Torus d)))
  have hu_c : ∀ ω, ContinuousOn (fun t ↦ u t ω) (Icc 0 T) := fun ω ↦
    ((hΘ₁'_s.continuousOn_traj ω k₁).sub (hΘ₂'_s.continuousOn_traj ω k₂)).norm.pow 2
  have hΘ₁_m : ∀ i, Measurable fun p : ℝ × Ω ↦ Θ₁' (clampT T p.1) p.2 i := fun i ↦
    ((continuous_apply i).comp (hΦ N₁).1).measurable.comp ((cont_clampT T).measurable.prodMap
      (hΘ₀_m N₁))
  have hΘ₂_m : ∀ i, Measurable fun p : ℝ × Ω ↦ Θ₂' (clampT T p.1) p.2 i := fun i ↦
    ((continuous_apply i).comp (hΦ N₂).1).measurable.comp ((cont_clampT T).measurable.prodMap
      (hΘ₀_m N₂))
  have hr_c : ∀ ω, ContinuousOn (fun s ↦ r s ω) (Icc 0 T) := fun ω ↦
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      contOn_empTermRes hN (hf.continuous_torusExpert (data j).1) (hΘ₁'_s.continuousOn_traj ω)
        (hΘ₂'_s.continuousOn_traj ω) (fun m ↦ (hΘbar_s m.1).continuousOn_traj ω)
        ((cont_int_torusExpert hf (data j).1).comp_continuousOn hμ_c))
  have hpt : ∀ ω, ∀ t ∈ Icc 0 T, u t ω ≤ ∫ s in (0 : ℝ)..t, (c * u s ω + r s ω) := fun ω t ht ↦
    (norm_toTorus_sub_int_sq_le (γ₁ := fun s ↦ Θ₁' s ω k₁) (γ₂ := fun s ↦ Θ₂' s ω k₂) ht
      (contOn_drift_emp hb₀ (hΘ₁'_s.continuousOn_traj ω) k₁)
      (contOn_drift_emp hb₀ (hΘ₂'_s.continuousOn_traj ω) k₂)
      (hΘ₁'_s.integral_eq hT.le hb₀ ω k₁ ht)
      (by dsimp only [Θ₂']; rw [show Θ₀ N₂ ω k₂ = Θ₀ N₁ ω k₁ from rfl]
          exact hΘ₂'_s.integral_eq hT.le hb₀ ω k₂ ht)
      (((ii_Icc (hu_c ω) ht).const_mul (2 * ((d : ℝ) * β * (n : ℝ) * (labelBound data + 1)) ^ 2)
        ).add ((ii_Icc (hr_c ω) ht).const_mul T⁻¹)) fun s _ ↦ by
        have hsum4 : ∑ j : Fin n, (∫ z₀, torusExpert f z₀ (data j).1 ∂(empiricalTorusMeasure
            (Θ₁' s ω) : Measure (Torus d)) - ∫ z₀, torusExpert f z₀ (data j).1 ∂
            (empiricalTorusMeasure (Θ₂' s ω) : Measure (Torus d))) ^ 2 ≤ 4 * ∑ j : Fin n,
            empTermRes hN (fun θ ↦ torusExpert f θ (data j).1) (Θ₁' s ω) (Θ₂' s ω)
              (fun m ↦ θbar m.1 s ω)
              (∫ z₀, torusExpert f z₀ (data j).1 ∂(μ s : Measure (Torus d))) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [int_emp_sub_decomp hN (fun θ ↦ torusExpert f θ (data j).1) (Θ₁' s ω) (Θ₂' s ω)
            (fun m ↦ θbar m.1 s ω) _]
          simpa only [empTermRes, wsumSq, Finset.mul_sum] using sq_le_4sum _ _ _ _
        exact (norm_moeDrift_sub_emp_sq_le hf data (Θ₁' s ω k₁) (Θ₂' s ω k₂)
          (empiricalTorusMeasure (Θ₁' s ω)) (empiricalTorusMeasure (Θ₂' s ω))).trans <|
          add_le_add (by dsimp only [u]; exact le_rfl) <| (mul_le_mul_of_nonneg_left hsum4
            (by positivity)).trans_eq (by dsimp only [r]; field_simp [hT.ne']; ring)).trans_eq <|
      by rw [← intervalIntegral.integral_const_mul]
         exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [c]; field_simp [hT.ne']
  have hr_int : ∀ s ∈ Icc 0 T, ∫ ω, r s ω ∂P ≤ A * (∫ ω, u s ω ∂P) + K_r * ΔN := fun s hs ↦ by
    have hmoe_at : ∀ (M : ℕ) [NeZero M] (ΘM' : ℝ → Ω → Fin M → Torus d)
        (hM_eq : ∀ t ∈ Icc 0 T, Θ M t = ΘM' t) (i : Fin M),
        ∫ ω, ‖ΘM' s ω i - θbar i.1 s ω‖ ^ 2 ∂P ≤ C_moe * (M : ℝ)⁻¹ := fun M _ ΘM' hM_eq i ↦
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        rw [congr_fun (hM_eq s hs) ω])).symm.trans_le <| (int_norm_sq_le_int_sup_sq P hT.le
          (u := fun t ω ↦ Θ M t ω i) (fun t ht ↦ (measurable_pi_apply i).comp
            ((hΘ M).measurable_state t ht)) (fun t ht ↦ (hΘbar_s i.1).measurable_state t ht)
          (fun ω ↦ (hΘ M).continuousOn_traj ω i) (fun ω ↦ (hΘbar_s i.1).continuousOn_traj ω)
          hs).trans (hmoe M i)
    have h12 : ∑ i : Fin N₂, ∫ ω, ‖Θ₁' s ω (Fin.castLE hN i) - Θ₂' s ω i‖ ^ 2 ∂P ≤
        (N₂ : ℝ) * ∫ ω, u s ω ∂P := by
      rw [Finset.sum_congr rfl fun i _ ↦ int_moe_particle_sub_particle_exch P μ₀ hθ₀_indep
        hθ₀_law (hΦ N₁).1 (hΦ N₂).1 (hΦ N₁).2.2.1 (hΦ N₂).2.2.1 hN i.2 hk₂ s,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTerm := fun j : Fin n ↦ int_empTermRes_le P hN
      (g := fun θ ↦ torusExpert f θ (data j).1) (α := α)
      (hf.continuous_torusExpert (data j).1).measurable
      (fun θ ↦ hf.abs_torusExpert_le_one θ (data j).1)
      (fun θ₁ θ₂ ↦ hf.abs_torusExpert_sub_le θ₁ θ₂ (data j).1) (Θ₁' s) (Θ₂' s)
      (fun m ω ↦ θbar m.1 s ω) (μ s) (fun i ↦ (measurable_pi_apply i).comp
        (hΘ₁'_s.measurable_state s hs)) (fun i ↦ (measurable_pi_apply i).comp
        (hΘ₂'_s.measurable_state s hs)) (fun m ↦ (hΘbar_s m.1).measurable_state s hs)
      ((hθ₀_indep.precomp Fin.val_injective).comp (fun _ z ↦ Ψ s z) fun _ ↦
        (hΨ_cont.comp (Continuous.prodMk_right s)).measurable)
      (fun m ↦ ⟨((hΘbar_s m.1).measurable_state s hs).aemeasurable,
        ((hΘbar_s m.1).law_eq s hs).symm⟩) hC_moe_pos.le
      (integral_nonneg fun _ ↦ sq_nonneg _) h12 (hmoe_at N₂ Θ₂' hΘ₂_eq) (hmoe_at N₁ Θ₁' hΘ₁_eq)
    dsimp only [r]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hTerm j).1]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ (hTerm j).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      (by positivity)).trans_eq (by dsimp only [A, K_r]; ring)
  have hr_bd_all : ∀ s ∈ Icc 0 T, ∀ ω, 0 ≤ r s ω ∧ r s ω ≤
      8 * T * ((d : ℝ) * α) ^ 2 * (n : ℝ) ^ 2 * (4 * (2 * (N₁ : ℝ)) ^ 2) := fun s _ ω ↦ by
    have hb := fun j : Fin n ↦ empTermRes_bounds hN (fun θ ↦ hf.abs_torusExpert_le_one θ
      (data j).1) (Θ₁' s ω) (Θ₂' s ω) (fun m ↦ θbar m.1 s ω) (abs_int_torusExpert_le_one hf
      (data j).1 (μ s))
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hb j).1),
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ (hb j).2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        (by positivity)).trans_eq (by ring)⟩
  have hgron := (gronwall_sup_of_int P hT (by positivity) (by positivity)
    (mul_nonneg (by positivity) hΔN) hu_c hr_c ((hΘ₁_m k₁).sub (hΘ₂_m k₂) |>.norm.pow_const 2)
    ((Finset.measurable_sum Finset.univ fun j _ ↦ meas_empTermRes hN
      (hf.continuous_torusExpert (data j).1).measurable hΘ₁_m hΘ₂_m
      (fun m ↦ hΨ_cont.measurable.comp ((cont_clampT T).measurable.prodMap (hθ₀_meas m.1)))
      ((cont_int_torusExpert hf (data j).1).measurable.comp ((hμ_c.comp_continuous (cont_clampT T)
        (clampT_mem hT.le)).measurable.comp measurable_fst))).const_mul _)
    (fun _ _ _ ↦ ⟨sq_nonneg _, norm_torus_sub_sq_le _ _⟩) hr_bd_all hpt hr_int).2
  rw [show (fun ω ↦ ⨆ t : Icc 0 T, ‖Θ N₁ t.1 ω k₁ - Θ N₂ t.1 ω k₂‖ ^ 2) = fun ω ↦
    ⨆ t : Icc 0 T, u t.1 ω from funext fun ω ↦ congr_arg iSup (funext fun t ↦ by
      dsimp only [u, Θ₁', Θ₂']; rw [congr_fun (hΘ₁_eq t.1 t.2) ω, congr_fun (hΘ₂_eq t.1 t.2) ω])]
  exact hgron.trans ((mul_le_mul_of_nonneg_right (le_max_left _ 1) hΔN).trans_eq' (by ring))

/-- **Section 3 `L²(Ω, C([0, T], Torus d))` limit (`seq`, eq. `735`)**. -/
theorem tendsto_moe_particle_L2_sup_mcKean
    {d n : ℕ} {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (θ₀ : ℕ → Ω → Torus d) (hθ₀_meas : ∀ k, Measurable (θ₀ k))
    (hθ₀_indep : ProbabilityTheory.iIndepFun θ₀ P)
    (hθ₀_law : ∀ k, ProbabilityTheory.HasLaw (θ₀ k) (μ₀ : Measure (Torus d)) P)
    (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (hΘ : ∀ (N : ℕ) [NeZero N],
      IsParticleSystemStrongSolution (moeDrift f data) T (fun ω (i : Fin N) ↦ θ₀ i.1 ω) (Θ N)) :
    ∃ (θbar : ℕ → ℝ → Ω → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)),
      IsNonlinearContinuitySolution (moeDrift f data) T μ₀ μ ∧
      ProbabilityTheory.iIndepFun (fun k ω (t : Icc 0 T) ↦ θbar k t.1 ω) P ∧
      (∀ k, IsMcKeanStrongSolution P (moeDrift f data) T (θ₀ k) (θbar k) μ) ∧
      (∃ C_moe > 0, ∀ (N : ℕ) [NeZero N] (i : Fin N),
        ∫ ω, (⨆ t : Icc 0 T, ‖Θ N t.1 ω i - θbar i.1 t.1 ω‖ ^ 2) ∂P ≤ C_moe * (N : ℝ)⁻¹) ∧
      (∀ k : ℕ, Tendsto (fun N : ℕ ↦
        ∫ ω, (⨆ t : Icc 0 T, ‖Θ (N + k + 1) t.1 ω ⟨k, by omega⟩ - θbar k t.1 ω‖ ^ 2) ∂P)
        atTop (𝓝 0)) := by
  have hb₀ := isLip_moeDrift_pos hf data; obtain ⟨Ψ, μ, hΨ_cont, _, hμ_sol, hΨ_sol⟩ :=
    exists_mcKeanFlow (lt_max_of_lt_right one_pos) hb₀ hT μ₀
  let θbar : ℕ → ℝ → Ω → Torus d := fun k t ω ↦ Ψ t (θ₀ k ω)
  have hθbar_s : ∀ k, IsMcKeanStrongSolution P (moeDrift f data) T (θ₀ k) (θbar k) μ :=
    fun k ↦ hΨ_sol P (hθ₀_meas k) (hθ₀_law k); obtain ⟨C_moe, hC_moe_pos, hmoe⟩ :=
    integral_sup_moe_particle_sub_mcKean_sq_le_inv P hf data hT μ₀ (fun N _ ω (i : Fin N) ↦
      θ₀ i.1 ω) (fun _ _ ↦ measurable_pi_iff.mpr fun i ↦ hθ₀_meas i.1)
      (fun _ _ ↦ hθ₀_indep.precomp Fin.val_injective) (fun _ _ i ↦ hθ₀_law i.1)
      Θ (fun _ _ t ω i ↦ θbar i.1 t ω) μ hΘ (fun _ _ i ↦ hθbar_s i.1)
  exact ⟨θbar, μ, hμ_sol, hθ₀_indep.comp (fun _ x (t : Icc 0 T) ↦ Ψ t.1 x) (fun _ ↦
      measurable_pi_iff.mpr fun t ↦ (hΨ_cont.comp (Continuous.prodMk_right t.1)).measurable),
    hθbar_s, ⟨C_moe, hC_moe_pos, hmoe⟩, fun k ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_mul_nat_add_inv C_moe k) (fun _ ↦ integral_nonneg fun _ ↦
        Real.iSup_nonneg fun _ ↦ sq_nonneg _) fun N ↦ hmoe (N + k + 1) ⟨k, by omega⟩⟩

end Papers.arxiv_2501_14660
