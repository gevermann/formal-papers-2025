module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Latent Twins: Two-Sided Carathéodory ODE Well-Posedness

This module formalizes the two-sided ordinary differential equation well-posedness theory from
Section 3.1.1(i) of Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`),
under standard Lean axioms:

1. **Global two-sided Carathéodory well-posedness (`odeFlow`)**: for any Banach space `E`, horizon
   `T ≥ 0`, and vector field `G : E → ℝ → E` such that `t ↦ G x t` is a.e. strongly measurable on
   `[0, T]` for every `x : E`, `x ↦ G x t` is locally Lipschitz on closed balls uniformly in
   `t ∈ [0, T]`, and `‖G x t‖ ≤ a t + b ‖x‖` holds on `E × [0, T]` with `b ≥ 0` and
   `a ∈ L¹([0, T])`, we glue backward and forward Carathéodory solutions on `[0, t₁]` and `[t₁, T]`
   for a radially retracted field and prove that the retraction is inactive via a two-sided
   `L¹`-Grönwall a priori bound.
2. **Regularity, uniqueness, cocycle, and stability (`absolutelyContinuousOnInterval_odeFlow`,
   `ae_hasDerivAt_odeFlow`, `eq_odeFlow_of_ae_hasDerivAt`, `odeFlow_trans`,
   `norm_odeFlow_sub_le_of_compact`, `continuousOn_odeFlow`)**: trajectories of `odeFlow` are
   absolutely continuous on `[0, T]` and solve `γ'(t) = G(γ(t), t)` almost everywhere on `[0, T]`
   (and classically within `[0, T]` whenever `G(x, ·)` is continuous on `[0, T]`), are uniquely
   determined among both Carathéodory and classical solutions, satisfy the two-time cocycle law,
   obey exponential Grönwall Lipschitz bounds on closed balls and compact sets, and depend jointly
   continuously on `(t₁, t₂, x₁) ∈ [0, T]² × E`.
3. **Sharpness of `L¹([0, T])` growth integrability
   (`ass_twosided_nonintegrable_blowup_counterexample`)** and a genuinely time-discontinuous
   Carathéodory witness (`odeFlow_discontinuous_time_witness`).

## Main declarations

- `Papers.arxiv_2509_20615.odeFlow`, `continuousOn_odeFlow_time`, `odeFlow_self`,
  `odeFlow_eq_integral`, `absolutelyContinuousOnInterval_odeFlow`, `ae_hasDerivAt_odeFlow`,
  `hasDerivWithinAt_odeFlow_of_continuousOn`.
- `Papers.arxiv_2509_20615.eq_odeFlow_of_eq_integral`, `eq_odeFlow_of_ae_hasDerivAt`,
  `eq_odeFlow_of_hasDerivWithinAt`, `odeFlow_trans`.
- `Papers.arxiv_2509_20615.norm_odeFlow_le`, `norm_odeFlow_sub_le`,
  `norm_odeFlow_sub_le_of_compact`, `continuousOn_odeFlow`, `continuousOn_odeFlow_compact`,
  `euclideanODEFlow`.
- `Papers.arxiv_2509_20615.odeFlow_discontinuous_time_witness`,
  `Papers.arxiv_2509_20615.ass_twosided_nonintegrable_blowup_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 3.1.1(i), Assumption 1 (`\label{ass:twosided}`, lines 394–411): `odeFlow`,
    `continuousOn_odeFlow_time`, `odeFlow_self`, `odeFlow_eq_integral`,
    `absolutelyContinuousOnInterval_odeFlow`, `ae_hasDerivAt_odeFlow`,
    `hasDerivWithinAt_odeFlow_of_continuousOn`, `eq_odeFlow_of_eq_integral`,
    `eq_odeFlow_of_ae_hasDerivAt`, `eq_odeFlow_of_hasDerivWithinAt`, `odeFlow_trans`,
    `norm_odeFlow_le`, `norm_odeFlow_sub_le`, `norm_odeFlow_sub_le_of_compact`,
    `continuousOn_odeFlow`, `continuousOn_odeFlow_compact`, `euclideanODEFlow`,
    `ass_twosided_nonintegrable_blowup_counterexample`.

## Formalization Notes

- In Section 3.1.1, Assumption 1 (`\label{ass:twosided}`, line 404) of `arXiv:2509.20615v1`, the
  linear growth hypothesis `‖G(x, t)‖ ≤ a(t) + b ‖x‖` asks only that `a : [0, T] → ℝ₊` be Lebesgue
  measurable rather than `L¹([0, T])`-integrable (`IntegrableOn a (Set.Icc 0 T)`).
  `Papers.arxiv_2509_20615.ass_twosided_nonintegrable_blowup_counterexample` constructs
  `G(x, t) = t⁻¹` on `(0, 1]` (`0` at `t = 0`), which is a.e. strongly measurable in `t` and
  uniformly `0`-Lipschitz in `x` with measurable nonnegative growth envelope `a(t) = G(0, t)`, yet
  `a ∉ L¹([0, 1])` and neither a Carathéodory absolutely continuous solution nor a continuous
  classical solution exists on `[0, 1]`. `Papers.arxiv_2509_20615.odeFlow` establishes the sharp
  Carathéodory well-posedness result under `IntegrableOn a (Set.Icc 0 T)` without assuming time
  continuity of `G(x, ·)`.
-/

public section

namespace Papers.arxiv_2509_20615

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. Radially Retracted Carathéodory Vector Fields and Two-Sided Grönwall Estimates -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def retractedField (G : E → ℝ → E) (R : ℝ) (t : ℝ) (x : E) : E :=
  G (TauCeti.radialRetraction R x) t

omit [NormedSpace ℝ E] in
private lemma integrableOn_field_zero {G : E → ℝ → E} {T : ℝ}
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Icc 0 T)))
    {a : ℝ → ℝ} {b : ℝ} (ha_int : IntegrableOn a (Icc 0 T))
    (hgb : ∀ x : E, ∀ t ∈ Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖) :
    IntegrableOn (fun t ↦ G 0 t) (Icc 0 T) := by
  refine ha_int.mono' (hmeas 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [norm_zero, mul_zero, add_zero] using hgb 0 t ht

private lemma isCaratheodoryLipschitzOn_retracted {G : E → ℝ → E} {T R t_lo t_hi : ℝ} {K : ℝ≥0}
    (hR : 0 ≤ R) (hle : t_lo ≤ t_hi) (hsub : Icc t_lo t_hi ⊆ Icc 0 T)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Icc 0 T)))
    (hzero : IntegrableOn (fun t ↦ G 0 t) (Icc 0 T))
    (hK : ∀ t ∈ Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R)) :
    ODE.IsCaratheodoryLipschitzOn (retractedField G R) t_lo t_hi (fun _ ↦ 2 * (K : ℝ)) := by
  refine ⟨hle, continuousOn_const.integrableOn_Icc, Eventually.of_forall fun _ ↦ by positivity,
    fun x ↦ (hmeas (TauCeti.radialRetraction R x)).mono_set hsub, ?_, ?_⟩
  · have h0 : (fun t ↦ retractedField G R t 0) = fun t ↦ G 0 t := by
      ext t
      rw [retractedField, TauCeti.radialRetraction_of_norm_eq_zero norm_zero]
    exact h0 ▸ hzero.mono_set hsub
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hd := ((hK t (hsub ht)).comp_radialRetraction hR).dist_le_mul x y
    simp only [Function.comp_apply, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] at hd
    simpa only [retractedField, mul_comm (K : ℝ) 2] using hd

private lemma integrableOn_comp_field {G : E → ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc 0 T)) :
    IntegrableOn (fun t ↦ G (γ t) t) (Icc 0 T) := by
  obtain ⟨a, b, _, ha_int, hgb⟩ := hgrowth
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  obtain ⟨K, hK⟩ := hlocLip (max M 0) (le_max_right M 0)
  have hf := isCaratheodoryLipschitzOn_retracted (le_max_right M 0) hT Subset.rfl hmeas
    (integrableOn_field_zero hmeas ha_int hgb) hK
  refine (hf.integrableOn_comp hγ).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  dsimp only [retractedField]
  rw [TauCeti.radialRetraction_of_norm_le ((hM t ht).trans (le_max_left M 0))]

private lemma intervalIntegrable_of_integrableOn_sub {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {T c d : ℝ} (hg : IntegrableOn g (Icc 0 T)) (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) :
    IntervalIntegrable g volume c d :=
  intervalIntegrable_iff.mpr (hg.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd)))

private lemma norm_curve_le_of_integral_growth {T : ℝ} (hT : 0 ≤ T)
    {a : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha_int : IntegrableOn a (Icc 0 T))
    {F γ : ℝ → E} (hγ_cont : ContinuousOn γ (Icc 0 T))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (x₁ : E)
    (hγ_eq : ∀ t ∈ Icc 0 T, γ t = x₁ + ∫ s in t₁..t, F s)
    (hF_bound : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ a s + b * ‖γ s‖) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ (‖x₁‖ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T) := by
  have ha_abs : IntegrableOn (fun s ↦ |a s|) (Icc 0 T) := ha_int.norm
  have h0T_i := intervalIntegrable_of_integrableOn_sub ha_abs
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  let C : ℝ := ‖x₁‖ + ∫ s in (0 : ℝ)..T, |a s|
  have hC_nn : 0 ≤ C := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)
  have hbu_int : IntegrableOn (fun s ↦ b * ‖γ s‖) (Icc 0 T) :=
    (hγ_cont.norm.const_smul b).integrableOn_Icc
  have hstep : ∀ {c d : ℝ}, c ∈ Icc 0 T → d ∈ Icc 0 T → c ≤ d →
      ‖∫ s in c..d, F s‖ ≤ (∫ s in (0 : ℝ)..T, |a s|) + ∫ s in c..d, b * ‖γ s‖ := by
    intro c d hc hd hcd
    have ha_i := intervalIntegrable_of_integrableOn_sub ha_abs hc hd
    have hbu_i := intervalIntegrable_of_integrableOn_sub hbu_int hc hd
    have hpt : ∀ᵐ s, s ∈ Ioc c d → ‖F s‖ ≤ |a s| + b * ‖γ s‖ := Eventually.of_forall fun s hs ↦
      (hF_bound s ⟨hc.1.trans hs.1.le, hs.2.trans hd.2⟩).trans (by gcongr; exact le_abs_self _)
    have ha_mono := intervalIntegral.integral_mono_interval hc.1 hcd hd.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h0T_i
    have hi := intervalIntegral.norm_integral_le_of_norm_le hcd hpt (ha_i.add hbu_i)
    rw [intervalIntegral.integral_add ha_i hbu_i] at hi
    linarith
  intro t ht
  rcases le_total t₁ t with hle | hle
  · have hsub : Icc t₁ t ⊆ Icc 0 T := Icc_subset_Icc ht₁.1 ht.2
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := C)
      (hγ_cont.norm.mono hsub) continuousOn_const.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ hb) (fun r hr ↦ by
        have h1 : ‖γ r‖ ≤ ‖x₁‖ + ‖∫ s in t₁..r, F s‖ := by
          rw [hγ_eq r (hsub hr)]; exact norm_add_le _ _
        dsimp only [C]; linarith [hstep ht₁ (hsub hr) hr.1]) t ⟨hle, le_rfl⟩
    have hexp : Real.exp (∫ _s in t₁..t, b) ≤ Real.exp (b * T) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
      nlinarith [ht₁.1, ht.2, hle, hb]
    exact hres.trans (mul_le_mul_of_nonneg_left hexp hC_nn)
  · have hsub : Icc t t₁ ⊆ Icc 0 T := Icc_subset_Icc ht.1 ht₁.2
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := C)
      (hγ_cont.norm.mono hsub) continuousOn_const.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ hb) (fun r hr ↦ by
        have h1 : ‖γ r‖ ≤ ‖x₁‖ + ‖∫ s in r..t₁, F s‖ := by
          rw [hγ_eq r (hsub hr), intervalIntegral.integral_symm, ← sub_eq_add_neg]
          exact norm_sub_le _ _
        dsimp only [C]; linarith [hstep (hsub hr) ht₁ hr.2]) t ⟨le_rfl, hle⟩
    have hexp : Real.exp (∫ _s in t..t₁, b) ≤ Real.exp (b * T) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
      nlinarith [ht.1, ht₁.2, hle, hb]
    exact hres.trans (mul_le_mul_of_nonneg_left hexp hC_nn)

private lemma norm_sub_le_of_eq_integral_closedBall {G : E → ℝ → E} {T R : ℝ} {K : ℝ≥0}
    (hR : 0 ≤ R)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Icc 0 T)))
    (hzero : IntegrableOn (fun t ↦ G 0 t) (Icc 0 T))
    (hK : ∀ t ∈ Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    {γ₁ γ₂ : ℝ → E} (hγ₁_cont : ContinuousOn γ₁ (Icc 0 T)) (hγ₂_cont : ContinuousOn γ₂ (Icc 0 T))
    (hγ₁_ball : ∀ s ∈ Icc 0 T, γ₁ s ∈ Metric.closedBall 0 R)
    (hγ₂_ball : ∀ s ∈ Icc 0 T, γ₂ s ∈ Metric.closedBall 0 R)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T)
    (hγ₁_eq : ∀ t ∈ Icc 0 T, γ₁ t = γ₁ t₁ + ∫ s in t₁..t, G (γ₁ s) s)
    (hγ₂_eq : ∀ t ∈ Icc 0 T, γ₂ t = γ₂ t₁ + ∫ s in t₁..t, G (γ₂ s) s) :
    ‖γ₁ t₂ - γ₂ t₂‖ ≤ Real.exp (2 * (K : ℝ) * |t₂ - t₁|) * ‖γ₁ t₁ - γ₂ t₁‖ := by
  have hret : ∀ {γ : ℝ → E}, (∀ s ∈ Icc 0 T, γ s ∈ Metric.closedBall 0 R) →
      ∀ s ∈ Icc 0 T, retractedField G R s (γ s) = G (γ s) s := fun {γ} hball s hs ↦ by
    have hn : ‖γ s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hball s hs
    dsimp only [retractedField]; rw [TauCeti.radialRetraction_of_norm_le hn]
  rcases le_total t₁ t₂ with hle | hle
  · have hsub : Icc t₁ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₁.1
    have hf := isCaratheodoryLipschitzOn_retracted hR ht₁.2 hsub hmeas hzero hK
    have hsol : ∀ {γ : ℝ → E}, (∀ s ∈ Icc 0 T, γ s ∈ Metric.closedBall 0 R) →
        (∀ t ∈ Icc 0 T, γ t = γ t₁ + ∫ s in t₁..t, G (γ s) s) →
        ∀ t ∈ Icc t₁ T, γ t = γ t₁ + ∫ s in t₁..t, retractedField G R s (γ s) :=
      fun hball heq t ht ↦ (heq t (hsub ht)).trans (congrArg (_ + ·)
        (intervalIntegral.integral_congr fun s hs ↦
          (hret hball s (uIcc_subset_Icc ht₁ (hsub ht) hs)).symm))
    have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hf
      (hγ₁_cont.mono hsub) (hγ₂_cont.mono hsub) (hf.integrableOn_comp (hγ₂_cont.mono hsub))
      (hsol hγ₁_ball hγ₁_eq) (hsol hγ₂_ball hγ₂_eq) t₂ ⟨hle, ht₂.2⟩
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul] at hbnd
    exact hbnd.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring_nf)
  · have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
    have hf := isCaratheodoryLipschitzOn_retracted hR ht₁.1 hsub hmeas hzero hK
    have hsol : ∀ {γ : ℝ → E}, (∀ s ∈ Icc 0 T, γ s ∈ Metric.closedBall 0 R) →
        (∀ t ∈ Icc 0 T, γ t = γ t₁ + ∫ s in t₁..t, G (γ s) s) →
        ∀ t ∈ Icc 0 t₁, γ t = γ t₁ - ∫ s in t..t₁, retractedField G R s (γ s) :=
      fun hball heq t ht ↦ by
        rw [heq t (hsub ht), intervalIntegral.integral_symm, ← sub_eq_add_neg]
        exact congrArg (_ - ·) (intervalIntegral.integral_congr fun s hs ↦
          (hret hball s (uIcc_subset_Icc (hsub ht) ht₁ hs)).symm)
    have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf
      (hγ₁_cont.mono hsub) (hγ₂_cont.mono hsub) (hf.integrableOn_comp (hγ₂_cont.mono hsub))
      (hsol hγ₁_ball hγ₁_eq) (hsol hγ₂_ball hγ₂_eq) t₂ ⟨ht₂.1, hle⟩
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul] at hbnd
    have habs : |t₂ - t₁| = t₁ - t₂ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbnd.trans_eq (by rw [habs]; ring_nf)

omit [NormedSpace ℝ E] in
private theorem continuousOn_field_Icc {G : E → ℝ → E} {T : ℝ}
    (hcont : ∀ x : E, ContinuousOn (fun t ↦ G x t) (Icc 0 T))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R)) :
    ContinuousOn (fun p : E × ℝ ↦ G p.1 p.2) (univ ×ˢ Icc 0 T) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ, Metric.tendsto_nhds]
  obtain ⟨K, hK⟩ := hlocLip (‖x₀‖ + 1) (by positivity)
  intro ε hε
  have h1 : ∀ᶠ x : E in 𝓝 x₀, x ∈ Metric.ball x₀ 1 := Metric.ball_mem_nhds x₀ zero_lt_one
  have h2 : ∀ᶠ t : ℝ in 𝓝[Icc 0 T] t₀, dist (G x₀ t) (G x₀ t₀) < ε / 2 :=
    Metric.tendsto_nhds.1 (hcont x₀ t₀ ht₀) (ε / 2) (half_pos hε)
  have h3 : ∀ᶠ x : E in 𝓝 x₀, (K : ℝ) * ‖x - x₀‖ < ε / 2 := by
    have hc : Continuous (fun x : E ↦ (K : ℝ) * ‖x - x₀‖) := by fun_prop
    have h0 : Tendsto (fun x : E ↦ (K : ℝ) * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
      simpa using (hc.continuousAt (x := x₀)).tendsto
    exact h0.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem h1 h3)
    (Filter.inter_mem self_mem_nhdsWithin h2)]
    with ⟨x, t⟩ ⟨⟨hx_ball, hx_lip⟩, ht_mem, ht_cont⟩
  dsimp only
  change (K : ℝ) * ‖x - x₀‖ < ε / 2 at hx_lip
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := by simp [Metric.mem_closedBall]
  have hx_mem : x ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx_ball
    linarith [norm_sub_norm_le x x₀]
  have hlip_pt : ‖G x t - G x₀ t‖ ≤ (K : ℝ) * ‖x - x₀‖ := by
    simpa [dist_eq_norm] using (hK t ht_mem).dist_le_mul x hx_mem x₀ hx₀_mem
  have hcont_pt : ‖G x₀ t - G x₀ t₀‖ < ε / 2 := by simpa [dist_eq_norm] using ht_cont
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (G x t) (G x₀ t) (G x₀ t₀)]

end Helpers

/-! ### 2. Construction and Regularity of the Two-Sided Carathéodory ODE Flow `odeFlow` -/

section ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_caratheodory_trajectory (G : E → ℝ → E) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    (t₁ : ℝ) (x₁ : E) :
    ∃ γ : ℝ → E, t₁ ∈ Icc 0 T →
      ContinuousOn γ (Icc 0 T) ∧ γ t₁ = x₁ ∧
      (∀ t ∈ Icc 0 T, γ t = x₁ + ∫ s in t₁..t, G (γ s) s) ∧
      AbsolutelyContinuousOnInterval γ 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (G (γ t) t) t) := by
  by_cases ht₁ : t₁ ∈ Icc 0 T
  · obtain ⟨a, b, hb, ha_int, hgb⟩ := hgrowth
    have hzero := integrableOn_field_zero hmeas ha_int hgb
    have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..T, |a s| :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
    let R : ℝ := (‖x₁‖ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T) + 1
    have hR_pos : 0 < R := by
      have : 0 ≤ (‖x₁‖ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T) := by positivity
      linarith
    obtain ⟨K, hK⟩ := hlocLip R hR_pos.le
    have hf_back := isCaratheodoryLipschitzOn_retracted hR_pos.le ht₁.1
      (Icc_subset_Icc_right ht₁.2) hmeas hzero hK
    have hf_fwd := isCaratheodoryLipschitzOn_retracted hR_pos.le ht₁.2
      (Icc_subset_Icc_left ht₁.1) hmeas hzero hK
    have hf_all := isCaratheodoryLipschitzOn_retracted hR_pos.le hT Subset.rfl hmeas hzero hK
    let γ : ℝ → E := fun t ↦
      if t ≤ t₁ then hf_back.backwardSol x₁ t else hf_fwd.forwardSol x₁ t
    have hγ_t₁ : γ t₁ = x₁ := by simp [γ]
    have hγ_back : EqOn γ (hf_back.backwardSol x₁) (Icc 0 t₁) := fun t ht ↦
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2).elim
    have hγ_fwd : EqOn γ (hf_fwd.forwardSol x₁) (Icc t₁ T) := fun t ht ↦ by
      by_cases hle : t ≤ t₁
      · have heq : t = t₁ := le_antisymm hle ht.1; subst heq; simp [γ]
      · exact ite_eq_right_iff.mpr fun h ↦ (hle h).elim
    have hIcc_union : Icc 0 T = Icc 0 t₁ ∪ Icc t₁ T := by
      ext t; simp only [mem_Icc, mem_union]
      exact ⟨fun ⟨h0, h1⟩ ↦ (le_total t t₁).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans ht₁.2⟩) (fun ⟨h0, h1⟩ ↦ ⟨ht₁.1.trans h0, h1⟩)⟩
    have hpiece : ∀ {u v : ℝ} {φ : ℝ → E}, ContinuousOn φ (Icc u v) → EqOn γ φ (Icc u v) →
        ∀ t, Tendsto γ (𝓝[Icc u v] t) (𝓝 (γ t)) := fun {u v _} hφ heq t ↦ by
      by_cases hm : t ∈ Icc u v
      · exact (hφ t hm).congr heq (heq hm)
      · have hemp : (Icc u v)ᶜ ∩ Icc u v ∈ 𝓝[Icc u v] t :=
          Filter.inter_mem_inf (isClosed_Icc.isOpen_compl.mem_nhds hm) (mem_principal_self _)
        rw [compl_inter_self] at hemp; rw [empty_mem_iff_bot.mp hemp]; exact tendsto_bot
    have hγ_cont : ContinuousOn γ (Icc 0 T) := by
      rw [hIcc_union]; intro t _; rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
      exact ⟨hpiece (hf_back.continuousOn_backwardSol x₁) hγ_back t,
        hpiece (hf_fwd.continuousOn_forwardSol x₁) hγ_fwd t⟩
    have hγ_ret_eq : ∀ t ∈ Icc 0 T, γ t = x₁ + ∫ s in t₁..t, retractedField G R s (γ s) := by
      intro t ht
      rcases le_total t t₁ with hle | hle
      · rw [hγ_back ⟨ht.1, hle⟩, hf_back.backwardSol_eq_sub_intervalIntegral x₁ t ⟨ht.1, hle⟩,
          sub_eq_add_neg, ← intervalIntegral.integral_symm]
        refine congrArg (x₁ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_comm, uIcc_of_le hle] at hs; rw [hγ_back ⟨ht.1.trans hs.1, hs.2⟩]
      · rw [hγ_fwd ⟨hle, ht.2⟩, hf_fwd.forwardSol_eq_add_intervalIntegral x₁ t ⟨hle, ht.2⟩]
        refine congrArg (x₁ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_of_le hle] at hs; rw [hγ_fwd ⟨hs.1, hs.2.trans ht.2⟩]
    have hF_bound : ∀ s ∈ Icc 0 T, ‖retractedField G R s (γ s)‖ ≤ a s + b * ‖γ s‖ := fun s hs ↦
      (hgb _ s hs).trans (by
        gcongr; rw [TauCeti.norm_radialRetraction hR_pos.le]; exact min_le_left _ _)
    have hγ_le_R : ∀ s ∈ Icc 0 T, ‖γ s‖ ≤ R := fun s hs ↦ by
      have hbnd := norm_curve_le_of_integral_growth hT hb ha_int hγ_cont ht₁ x₁ hγ_ret_eq
        hF_bound s hs
      dsimp [R]; linarith
    have hfield_eq : ∀ s ∈ Icc 0 T, retractedField G R s (γ s) = G (γ s) s := fun s hs ↦ by
      dsimp only [retractedField]; rw [TauCeti.radialRetraction_of_norm_le (hγ_le_R s hs)]
    have hγ_eq : ∀ t ∈ Icc 0 T, γ t = x₁ + ∫ s in t₁..t, G (γ s) s := fun t ht ↦
      (hγ_ret_eq t ht).trans (congrArg (x₁ + ·) (intervalIntegral.integral_congr fun s hs ↦
        hfield_eq s (uIcc_subset_Icc ht₁ ht hs)))
    have hg_int : IntegrableOn (fun s ↦ G (γ s) s) (Icc 0 T) :=
      (hf_all.integrableOn_comp hγ_cont).congr_fun hfield_eq measurableSet_Icc
    have hγ_eq_zero : ∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, G (γ s) s := fun t ht ↦ by
      have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_sub hg_int ht₁ h0)
        (intervalIntegrable_of_integrableOn_sub hg_int h0 ht)
      rw [hγ_eq t ht, hγ_eq 0 h0, add_assoc, hadj]
    have hac_deriv :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hg_int).mpr hγ_eq_zero
    exact ⟨γ, fun _ ↦ ⟨hγ_cont, hγ_t₁, hγ_eq, hac_deriv.1, hac_deriv.2⟩⟩
  · exact ⟨fun _ ↦ x₁, fun h ↦ (ht₁ h).elim⟩

/-- Two-sided Carathéodory ODE solution flow `Φ(t₂, t₁, x₁)` on `[0, T]² × E` for a Banach-space
vector field `G : E → ℝ → E` that is a.e. strongly measurable in time, uniformly locally Lipschitz
in state on closed balls, and satisfies an `L¹([0, T])` linear growth bound. -/
noncomputable def odeFlow (G : E → ℝ → E) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    (t₂ t₁ : ℝ) (x₁ : E) : E :=
  Classical.choose (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁) t₂

variable (G : E → ℝ → E) {T : ℝ} (hT : 0 ≤ T)
  (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
  (hlocLip : ∀ R : ℝ, 0 ≤ R →
    ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
  (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
    ∀ x : E, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)

/-- Continuity on `[0, T]` of the trajectory `t₂ ↦ odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁`
for `t₁ ∈ [0, T]`. -/
theorem continuousOn_odeFlow_time {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (x₁ : E) :
    ContinuousOn (fun t₂ ↦ odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁) (Set.Icc 0 T) :=
  ((Classical.choose_spec (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁)) ht₁).1

/-- At `t₂ = t₁ ∈ [0, T]`, `odeFlow` returns the initial state `x₁`. -/
theorem odeFlow_self {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (x₁ : E) :
    odeFlow G hT hmeas hlocLip hgrowth t₁ t₁ x₁ = x₁ :=
  ((Classical.choose_spec (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁))
    ht₁).2.1

/-- Integral equation `Φ(t₂, t₁, x₁) = x₁ + ∫_{t₁}^{t₂} G(Φ(s, t₁, x₁), s) ds` for
`t₁, t₂ ∈ [0, T]`. -/
theorem odeFlow_eq_integral {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (x₁ : E) :
    odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁ =
      x₁ + ∫ s in t₁..t₂, G (odeFlow G hT hmeas hlocLip hgrowth s t₁ x₁) s :=
  ((Classical.choose_spec (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁))
    ht₁).2.2.1 t₂ ht₂

/-- Absolute continuity on `[0, T]` of `t₂ ↦ odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁` for
`t₁ ∈ [0, T]`. -/
theorem absolutelyContinuousOnInterval_odeFlow {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (x₁ : E) :
    AbsolutelyContinuousOnInterval (fun t₂ ↦ odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁) 0 T :=
  ((Classical.choose_spec (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁))
    ht₁).2.2.2.1

/-- Almost-everywhere differentiability `(∂/∂t) Φ(t, t₁, x₁) = G(Φ(t, t₁, x₁), t)` on `[0, T]`
for `t₁ ∈ [0, T]`. -/
theorem ae_hasDerivAt_odeFlow {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (x₁ : E) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt (fun s ↦ odeFlow G hT hmeas hlocLip hgrowth s t₁ x₁)
        (G (odeFlow G hT hmeas hlocLip hgrowth t t₁ x₁) t) t :=
  ((Classical.choose_spec (exists_caratheodory_trajectory G hT hmeas hlocLip hgrowth t₁ x₁))
    ht₁).2.2.2.2

/-- Classical derivative specialization: when `t ↦ G x t` is continuous on `[0, T]` for every
`x : E`, `s ↦ odeFlow G hT hmeas hlocLip hgrowth s t₁ x₁` has derivative `G(Φ(t, t₁, x₁), t)`
within `[0, T]` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_odeFlow_of_continuousOn
    (hcont : ∀ x : E, ContinuousOn (fun t ↦ G x t) (Set.Icc 0 T))
    {t₁ t : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x₁ : E) :
    HasDerivWithinAt (fun s ↦ odeFlow G hT hmeas hlocLip hgrowth s t₁ x₁)
      (G (odeFlow G hT hmeas hlocLip hgrowth t t₁ x₁) t) (Set.Icc 0 T) t := by
  let γ : ℝ → E := fun s ↦ odeFlow G hT hmeas hlocLip hgrowth s t₁ x₁
  have hg_cont : ContinuousOn (fun s ↦ G (γ s) s) (Icc 0 T) :=
    (continuousOn_field_Icc hcont hlocLip).comp
      ((continuousOn_odeFlow_time G hT hmeas hlocLip hgrowth ht₁ x₁).prodMk continuousOn_id)
      fun s hs ↦ ⟨trivial, hs⟩
  let g_sub : Icc 0 T → E := (Icc 0 T).domRestrict fun s ↦ G (γ s) s
  let g_ext : ℝ → E := IccExtend hT g_sub
  have hg_ext : Continuous g_ext := (continuousOn_iff_continuous_domRestrict.mp hg_cont).Icc_extend'
  have hΨ_deriv : HasDerivAt (fun r ↦ x₁ + ∫ s in t₁..r, g_ext s) (g_ext t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable t₁ t)
      (hg_ext.stronglyMeasurableAtFilter _ _) hg_ext.continuousAt).const_add x₁
  have hΨ_eq : EqOn γ (fun r ↦ x₁ + ∫ s in t₁..r, g_ext s) (Icc 0 T) := fun r hr ↦
    (odeFlow_eq_integral G hT hmeas hlocLip hgrowth ht₁ hr x₁).trans
      (congrArg (x₁ + ·) (intervalIntegral.integral_congr fun s hs ↦
        (IccExtend_of_mem hT g_sub (uIcc_subset_Icc ht₁ hr hs)).symm))
  have hgt : g_ext t = G (γ t) t := IccExtend_of_mem hT g_sub ht
  rw [hgt] at hΨ_deriv
  exact hΨ_deriv.hasDerivWithinAt.congr hΨ_eq (hΨ_eq ht)

/-! ### 3. Two-Sided Uniqueness, Cocycle Property, Grönwall Lipschitz Bounds, and Continuity -/

/-- Uniqueness of integral solutions on `[0, T]`: any continuous curve `γ` on `[0, T]` satisfying
`γ t = γ t₁ + ∫_{t₁}^t G(γ s, s) ds` coincides with `odeFlow` through `(t₁, γ t₁)`. -/
theorem eq_odeFlow_of_eq_integral {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Set.Icc 0 T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hγ_eq : ∀ t ∈ Set.Icc 0 T, γ t = γ t₁ + ∫ s in t₁..t, G (γ s) s) :
    γ t₂ = odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ (γ t₁) := by
  obtain ⟨a, b, hb, ha_int, hgb⟩ := hgrowth
  let hgr : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖ := ⟨a, b, hb, ha_int, hgb⟩
  let ψ : ℝ → E := fun s ↦ odeFlow G hT hmeas hlocLip hgr s t₁ (γ t₁)
  have hψ_cont := continuousOn_odeFlow_time G hT hmeas hlocLip hgr ht₁ (γ t₁)
  obtain ⟨R_raw, hR_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun s ↦ ‖γ s‖ + ‖ψ s‖) (Icc 0 T) from hγ_cont.norm.add hψ_cont.norm)
  let R : ℝ := max R_raw 0
  obtain ⟨K, hK⟩ := hlocLip R (le_max_right R_raw 0)
  have hball : ∀ s ∈ Icc 0 T, γ s ∈ Metric.closedBall 0 R ∧ ψ s ∈ Metric.closedBall 0 R := by
    intro s hs
    have hbnd := hR_raw s hs
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hbnd
    have hle : ‖γ s‖ + ‖ψ s‖ ≤ R := hbnd.trans (le_max_left _ _)
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg (ψ s)],
      by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg (γ s)]⟩
  have hψ_t₁ : odeFlow G hT hmeas hlocLip hgr t₁ t₁ (γ t₁) = γ t₁ :=
    odeFlow_self G hT hmeas hlocLip hgr ht₁ (γ t₁)
  have hdiff := norm_sub_le_of_eq_integral_closedBall (le_max_right R_raw 0) hmeas
    (integrableOn_field_zero hmeas ha_int hgb) hK hγ_cont hψ_cont
    (fun s hs ↦ (hball s hs).1) (fun s hs ↦ (hball s hs).2) ht₁ ht₂ hγ_eq
    (fun _ ht ↦ by rw [hψ_t₁]; exact odeFlow_eq_integral G hT hmeas hlocLip hgr ht₁ ht (γ t₁))
  rw [hψ_t₁, sub_self, norm_zero, mul_zero] at hdiff
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)

/-- Uniqueness of Carathéodory solutions on `[0, T]`: any curve `γ` that is absolutely continuous on
`[0, T]` and satisfies `HasDerivAt γ (G (γ t) t) t` for a.e. `t ∈ [0, T]` coincides with `odeFlow`
through `(t₁, γ t₁)`. -/
theorem eq_odeFlow_of_ae_hasDerivAt {γ : ℝ → E} (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T)
    (hγ_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt γ (G (γ t) t) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    γ t₂ = odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ (γ t₁) := by
  have hγ_cont : ContinuousOn γ (Icc 0 T) := by simpa only [uIcc_of_le hT] using hγ_ac.continuousOn
  have hg_int := integrableOn_comp_field hT hmeas hlocLip hgrowth hγ_cont
  have h0_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_int).mp ⟨hγ_ac, hγ_deriv⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  refine eq_odeFlow_of_eq_integral G hT hmeas hlocLip hgrowth hγ_cont ht₁ ht₂ fun t ht ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_sub hg_int h0 ht₁)
    (intervalIntegrable_of_integrableOn_sub hg_int ht₁ ht)
  rw [h0_eq t ht, h0_eq t₁ ht₁, ← hadj, add_assoc]

/-- Classical uniqueness specialization on `[0, T]`: when `t ↦ G x t` is continuous on `[0, T]` for
every `x : E`, any continuous curve `γ` on `[0, T]` with derivative `G(γ t, t)` within `[0, T]` at
every `t ∈ [0, T]` coincides with `odeFlow` through `(t₁, γ t₁)`. -/
theorem eq_odeFlow_of_hasDerivWithinAt
    (hcont : ∀ x : E, ContinuousOn (fun t ↦ G x t) (Set.Icc 0 T))
    {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Set.Icc 0 T))
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (G (γ t) t) (Set.Icc 0 T) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    γ t₂ = odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ (γ t₁) := by
  have hg_cont : ContinuousOn (fun s ↦ G (γ s) s) (Icc 0 T) :=
    (continuousOn_field_Icc hcont hlocLip).comp (hγ_cont.prodMk continuousOn_id)
      fun s hs ↦ ⟨trivial, hs⟩
  have hsub_eq : ∀ {c d : ℝ}, c ∈ Icc 0 T → d ∈ Icc 0 T → c ≤ d →
      ∫ s in c..d, G (γ s) s = γ d - γ c := fun hc hd hcd ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
      (hγ_cont.mono (Icc_subset_Icc hc.1 hd.2))
      (fun s hs ↦ (hγ_deriv s ⟨(hc.1.trans_lt hs.1).le, (hs.2.trans_le hd.2).le⟩).hasDerivAt
        (Icc_mem_nhds (hc.1.trans_lt hs.1) (hs.2.trans_le hd.2)))
      (hg_cont.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  refine eq_odeFlow_of_eq_integral G hT hmeas hlocLip hgrowth hγ_cont ht₁ ht₂ fun t ht ↦ ?_
  rcases le_total t₁ t with hle | hle
  · rw [hsub_eq ht₁ ht hle, add_sub_cancel]
  · rw [intervalIntegral.integral_symm, hsub_eq ht ht₁ hle]; abel

/-- Two-time cocycle identity `Φ(t₃, t₂, Φ(t₂, t₁, x₁)) = Φ(t₃, t₁, x₁)` for `t₁, t₂, t₃ ∈ [0, T]`.
-/
theorem odeFlow_trans {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (ht₃ : t₃ ∈ Set.Icc 0 T) (x₁ : E) :
    odeFlow G hT hmeas hlocLip hgrowth t₃ t₂ (odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁) =
      odeFlow G hT hmeas hlocLip hgrowth t₃ t₁ x₁ :=
  (eq_odeFlow_of_ae_hasDerivAt G hT hmeas hlocLip hgrowth
    (absolutelyContinuousOnInterval_odeFlow G hT hmeas hlocLip hgrowth ht₁ x₁)
    (ae_hasDerivAt_odeFlow G hT hmeas hlocLip hgrowth ht₁ x₁) ht₂ ht₃).symm

/-- A priori trajectory norm bound on `[0, T]` derived from an `L¹([0, T])` linear growth bound
`‖G x t‖ ≤ a t + b ‖x‖`. -/
theorem norm_odeFlow_le {a : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha_int : IntegrableOn a (Set.Icc 0 T))
    (hgb : ∀ x : E, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ : E) :
    ‖odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁‖ ≤
      (‖x₁‖ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T) :=
  norm_curve_le_of_integral_growth hT hb ha_int
    (continuousOn_odeFlow_time G hT hmeas hlocLip hgrowth ht₁ x₁) ht₁ x₁
    (fun _ ht ↦ odeFlow_eq_integral G hT hmeas hlocLip hgrowth ht₁ ht x₁)
    (fun s hs ↦ hgb _ s hs) t₂ ht₂

/-- Two-sided Grönwall Lipschitz bound for `odeFlow` on any closed ball `Metric.closedBall 0 R₀`. -/
theorem norm_odeFlow_sub_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ L_G : ℝ, 0 ≤ L_G ∧
      ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T →
        ∀ x ∈ Metric.closedBall (0 : E) R₀, ∀ y ∈ Metric.closedBall (0 : E) R₀,
          ‖odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x -
              odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ y‖ ≤
            Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖ := by
  obtain ⟨a, b, hb, ha_int, hgb⟩ := hgrowth
  let hgr : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖ := ⟨a, b, hb, ha_int, hgb⟩
  have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..T, |a s| :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  let R : ℝ := (R₀ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T)
  have hR : 0 ≤ R := by positivity
  obtain ⟨K, hK⟩ := hlocLip R hR
  refine ⟨2 * (K : ℝ), by positivity, fun {t₁ t₂} ht₁ ht₂ x hx y hy ↦ ?_⟩
  have hball : ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ s ∈ Icc 0 T,
      odeFlow G hT hmeas hlocLip hgr s t₁ z ∈ Metric.closedBall 0 R := fun z hz s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    exact (norm_odeFlow_le G hT hmeas hlocLip hgr hb ha_int hgb ht₁ hs z).trans
      (by dsimp [R]; gcongr)
  have hx_self := odeFlow_self G hT hmeas hlocLip hgr ht₁ x
  have hy_self := odeFlow_self G hT hmeas hlocLip hgr ht₁ y
  simpa only [hx_self, hy_self] using norm_sub_le_of_eq_integral_closedBall hR hmeas
    (integrableOn_field_zero hmeas ha_int hgb) hK
    (continuousOn_odeFlow_time G hT hmeas hlocLip hgr ht₁ x)
    (continuousOn_odeFlow_time G hT hmeas hlocLip hgr ht₁ y)
    (hball x hx) (hball y hy) ht₁ ht₂
    (fun t ht ↦ by rw [hx_self]; exact odeFlow_eq_integral G hT hmeas hlocLip hgr ht₁ ht x)
    (fun t ht ↦ by rw [hy_self]; exact odeFlow_eq_integral G hT hmeas hlocLip hgr ht₁ ht y)

/-- Two-sided Grönwall Lipschitz bound for `odeFlow` on any compact subset `X ⊆ E`. -/
theorem norm_odeFlow_sub_le_of_compact {X : Set E} (hX : IsCompact X) :
    ∃ L_G : ℝ, 0 ≤ L_G ∧
      ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T →
        ∀ x ∈ X, ∀ y ∈ X,
          ‖odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x -
              odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ y‖ ≤
            Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖ := by
  obtain ⟨R_raw, hR_raw⟩ := hX.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨L_G, hLG, hLip⟩ := norm_odeFlow_sub_le G hT hmeas hlocLip hgrowth (le_max_right R_raw 0)
  exact ⟨L_G, hLG, fun {t₁ t₂} ht₁ ht₂ x hx y hy ↦ hLip ht₁ ht₂ x
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hR_raw x hx).trans (le_max_left _ _))
    y (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hR_raw y hy).trans (le_max_left _ _))⟩

/-- Joint continuity of `(t₁, t₂, x₁) ↦ odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁` on
`[0, T] × [0, T] × E`. -/
theorem continuousOn_odeFlow :
    ContinuousOn
      (fun p : ℝ × ℝ × E ↦ odeFlow G hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨a, b, hb, ha_int, hgb⟩ := hgrowth
  let hgr : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖ := ⟨a, b, hb, ha_int, hgb⟩
  let S : Set (ℝ × ℝ × E) := Icc 0 T ×ˢ Icc 0 T ×ˢ univ
  intro ⟨t₁, t₂, x₁⟩ ⟨ht₁, ht₂, _⟩
  let R₀ : ℝ := ‖x₁‖ + 1
  have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..T, |a s| :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  let R_max : ℝ := max R₀ ((R₀ + ∫ s in (0 : ℝ)..T, |a s|) * Real.exp (b * T))
  obtain ⟨L_G, hLG, hLip⟩ := norm_odeFlow_sub_le G hT hmeas hlocLip hgr
    (le_trans (by positivity : (0 : ℝ) ≤ R₀) (le_max_left _ _))
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : E) R_max := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by linarith : ‖x₁‖ ≤ R₀).trans (le_max_left _ _)
  have htime := continuousOn_odeFlow_time G hT hmeas hlocLip hgr ht₁ x₁
  have hterm1 : Tendsto (fun p : ℝ × ℝ × E ↦ Real.exp (L_G * T) * ‖p.2.2 - x₁‖)
      (𝓝[S] (t₁, t₂, x₁)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ × E ↦ Real.exp (L_G * T) * ‖p.2.2 - x₁‖) := by fun_prop
    simpa using (hc.continuousAt (x := (t₁, t₂, x₁))).tendsto.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun p : ℝ × ℝ × E ↦
      Real.exp (L_G * T) * ‖x₁ - odeFlow G hT hmeas hlocLip hgr p.1 t₁ x₁‖)
      (𝓝[S] (t₁, t₂, x₁)) (𝓝 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ × E ↦
        Real.exp (L_G * T) * ‖x₁ - odeFlow G hT hmeas hlocLip hgr p.1 t₁ x₁‖) S :=
      continuousOn_const.mul (continuousOn_const.sub
        (htime.comp continuousOn_fst fun p (hp : p ∈ S) ↦ hp.1)).norm
    simpa [odeFlow_self G hT hmeas hlocLip hgr ht₁ x₁] using
      (hc (t₁, t₂, x₁) ⟨ht₁, ht₂, trivial⟩).tendsto
  have hterm3 : Tendsto (fun p : ℝ × ℝ × E ↦
      ‖odeFlow G hT hmeas hlocLip hgr p.2.1 t₁ x₁ - odeFlow G hT hmeas hlocLip hgr t₂ t₁ x₁‖)
      (𝓝[S] (t₁, t₂, x₁)) (𝓝 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ × E ↦
        ‖odeFlow G hT hmeas hlocLip hgr p.2.1 t₁ x₁ - odeFlow G hT hmeas hlocLip hgr t₂ t₁ x₁‖) S :=
      ((htime.comp (continuous_fst.comp continuous_snd).continuousOn
        fun p (hp : p ∈ S) ↦ hp.2.1).sub continuousOn_const).norm
    simpa using (hc (t₁, t₂, x₁) ⟨ht₁, ht₂, trivial⟩).tendsto
  have hsum := by simpa using (hterm1.add hterm2).add hterm3
  have hball_nhds : ∀ᶠ p : ℝ × ℝ × E in 𝓝[S] (t₁, t₂, x₁), p ∈ S ∧ p.2.2 ∈ Metric.ball x₁ 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      ((continuous_snd.comp continuous_snd : Continuous fun p : ℝ × ℝ × E ↦ p.2.2).continuousAt
        (Metric.ball_mem_nhds x₁ zero_lt_one)))
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
  filter_upwards [hball_nhds] with ⟨s₁, s₂, y₁⟩ ⟨⟨hs₁, hs₂, _⟩, hy₁⟩
  dsimp only
  have hy₁_mem : y₁ ∈ Metric.closedBall (0 : E) R_max := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyd : ‖y₁ - x₁‖ < 1 := by simpa [dist_eq_norm] using hy₁
    exact (by linarith [norm_sub_norm_le y₁ x₁] : ‖y₁‖ ≤ R₀).trans (le_max_left _ _)
  have hflow_s₁_mem :
      odeFlow G hT hmeas hlocLip hgr s₁ t₁ x₁ ∈ Metric.closedBall (0 : E) R_max := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_odeFlow_le G hT hmeas hlocLip hgr hb ha_int hgb ht₁ hs₁ x₁).trans
      (by gcongr; linarith)).trans (le_max_right _ _)
  have hexp_s : Real.exp (L_G * |s₂ - s₁|) ≤ Real.exp (L_G * T) := by
    gcongr; rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  have hd1 := (hLip hs₁ hs₂ y₁ hy₁_mem x₁ hx₁_mem).trans
    (mul_le_mul_of_nonneg_right hexp_s (norm_nonneg _))
  have hd2 : ‖odeFlow G hT hmeas hlocLip hgr s₂ s₁ x₁ -
      odeFlow G hT hmeas hlocLip hgr s₂ t₁ x₁‖ ≤
      Real.exp (L_G * T) * ‖x₁ - odeFlow G hT hmeas hlocLip hgr s₁ t₁ x₁‖ := by
    rw [← odeFlow_trans G hT hmeas hlocLip hgr ht₁ hs₁ hs₂ x₁]
    exact (hLip hs₁ hs₂ x₁ hx₁_mem _ hflow_s₁_mem).trans
      (mul_le_mul_of_nonneg_right hexp_s (norm_nonneg _))
  have htri := (norm_sub_le_norm_sub_add_norm_sub
      (odeFlow G hT hmeas hlocLip hgr s₂ s₁ y₁) (odeFlow G hT hmeas hlocLip hgr s₂ t₁ x₁)
      (odeFlow G hT hmeas hlocLip hgr t₂ t₁ x₁)).trans
    (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _
      (odeFlow G hT hmeas hlocLip hgr s₂ s₁ x₁) _) _)
  linarith

/-- Joint continuity and uniform continuity of `(t₁, t₂, x₁) ↦ odeFlow ... t₂ t₁ x₁` on
`[0, T] × [0, T] × X` for any compact subset `X ⊆ E`. -/
theorem continuousOn_odeFlow_compact {X : Set E} (hX : IsCompact X) :
    ContinuousOn
      (fun p : ℝ × ℝ × E ↦ odeFlow G hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X) ∧
    UniformContinuousOn
      (fun p : ℝ × ℝ × E ↦ odeFlow G hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X) := by
  have hcont := (continuousOn_odeFlow G hT hmeas hlocLip hgrowth).mono
    (prod_mono_right (prod_mono_right (subset_univ X)))
  exact ⟨hcont,
    (isCompact_Icc.prod (isCompact_Icc.prod hX)).uniformContinuousOn_of_continuous hcont⟩

end ODEFlow

/-! ### 4. Euclidean Flow, Discontinuous-Time Witness, and Non-Integrable Counterexample -/

section Euclidean

/-- Specialization of `odeFlow` to finite-dimensional Euclidean state spaces
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanODEFlow (n : ℕ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    (t₂ t₁ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁

variable (n : ℕ) (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
  (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
  (hlocLip : ∀ R : ℝ, 0 ≤ R →
    ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
  (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
    ∀ x, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)

/-- Definitional unfolding of `euclideanODEFlow`. -/
theorem euclideanODEFlow_def :
    euclideanODEFlow n G hT hmeas hlocLip hgrowth = odeFlow G hT hmeas hlocLip hgrowth := by
  rfl

/-- Pointwise evaluation of `euclideanODEFlow`. -/
@[simp, grind =]
theorem euclideanODEFlow_apply (t₂ t₁ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    euclideanODEFlow n G hT hmeas hlocLip hgrowth t₂ t₁ x₁ =
      odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x₁ := by
  rfl

end Euclidean

/-- Genuinely time-discontinuous Carathéodory ODE witness on `ℝ`: the step-forced vector field
`G(x, t) = 1_{[1/2, 1]}(t) - x` on `[0, 1]` is not continuous on `[0, 1]` at `x = 0`, yet satisfies
all hypotheses of `odeFlow` (`AEStronglyMeasurable`, uniform `1`-Lipschitz, and `L¹([0, 1])` linear
growth), producing an absolutely continuous two-sided flow on `[0, 1]`. -/
theorem odeFlow_discontinuous_time_witness :
    let I : Set ℝ := Set.Icc 0 1
    let G : ℝ → ℝ → ℝ := fun x t ↦ (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t - x
    ∃ (hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ x : ℝ, ∀ t ∈ I, ‖G x t‖ ≤ a t + b * ‖x‖),
      ¬ ContinuousOn (fun t ↦ G 0 t) I ∧
      AbsolutelyContinuousOnInterval
        (fun t₂ ↦ odeFlow G zero_le_one hmeas hlocLip hgrowth t₂ 0 0) 0 1 := by
  dsimp only
  let ind : ℝ → ℝ := (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ ind t - x) (volume.restrict (Icc 0 1)) :=
    fun _ ↦
      ((measurable_const.indicator measurableSet_Icc).sub measurable_const).aestronglyMeasurable
  have hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith K (fun x ↦ ind t - x) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨1, fun _ _ ↦ LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, norm_sub_rev])⟩
  have hind_le : ∀ t : ℝ, ‖ind t‖ ≤ 1 := fun t ↦ by
    dsimp only [ind]
    by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; norm_num
    · rw [Set.indicator_of_notMem ht]; norm_num
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Icc 0 1) ∧
      ∀ x : ℝ, ∀ t ∈ Icc 0 1, ‖ind t - x‖ ≤ a t + b * ‖x‖ :=
    ⟨fun _ ↦ 1, 1, zero_le_one, continuousOn_const.integrableOn_Icc,
      fun x t _ ↦ by linarith [norm_sub_le (ind t) x, hind_le t]⟩
  have hnot_cont : ¬ ContinuousOn (fun t ↦ ind t - (0 : ℝ)) (Icc 0 1) := by
    intro hc
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp
      (hc (1 / 2) ⟨by norm_num, by norm_num⟩) (1 / 2) (by norm_num)
    let t₀ : ℝ := max 0 (1 / 2 - δ / 2)
    have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    have ht₀_lt : t₀ < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hd := hmap ht₀_mem (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
      linarith [le_max_right (0 : ℝ) (1 / 2 - δ / 2)])
    have hv_half : ind (1 / 2) - (0 : ℝ) = 1 := by
      have hm : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      dsimp only [ind]; rw [Set.indicator_of_mem hm, sub_zero]
    have hv_t₀ : ind t₀ - (0 : ℝ) = 0 := by
      have hm : t₀ ∉ Icc (1 / 2 : ℝ) 1 := fun h ↦ ht₀_lt.not_ge h.1
      dsimp only [ind]; rw [Set.indicator_of_notMem hm, sub_zero]
    rw [hv_t₀, hv_half, Real.dist_eq] at hd; norm_num at hd
  exact ⟨hmeas, hlocLip, hgrowth, hnot_cont,
    absolutelyContinuousOnInterval_odeFlow _ zero_le_one hmeas hlocLip hgrowth
      (left_mem_Icc.mpr zero_le_one) 0⟩

/-- Counterexample showing that Lebesgue measurability and nonnegativity of the linear growth
envelope `a` alone (without `L¹([0, 1])` integrability) do not ensure existence of either a
Carathéodory absolutely continuous solution or a continuous classical solution on `[0, 1]`: for
`G(x, t) = if t = 0 then 0 else t⁻¹` on `I = [0, 1]` and `a(t) = G(0, t)`, `a` is measurable and
nonnegative, `t ↦ G x t` is a.e. strongly measurable on `I`, and `G(·, t)` is uniformly
`0`-Lipschitz with `‖G x t‖ ≤ a t + 0 * ‖x‖`, yet `a ∉ L¹(I)`, no curve `γ` is absolutely
continuous on `[0, 1]` with `γ'(t) = G(γ(t), t)` a.e. on `I`, and no continuous curve `γ` on `I`
satisfies `γ'(t) = G(γ(t), t)` on `(0, 1)`. -/
theorem ass_twosided_nonintegrable_blowup_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let G : ℝ → ℝ → ℝ := fun _ t ↦ if t = 0 then 0 else t⁻¹
    let a : ℝ → ℝ := fun t ↦ G 0 t
    Measurable a ∧
    (∀ x : ℝ, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict I)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ I,
      LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R)) ∧
    (∀ t ∈ I, 0 ≤ a t) ∧
    (∀ x : ℝ, ∀ t ∈ I, ‖G x t‖ ≤ a t + 0 * ‖x‖) ∧
    ¬ IntegrableOn a I ∧
    (¬ ∃ γ : ℝ → ℝ, AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∀ᵐ t ∂volume.restrict I, HasDerivAt γ (G (γ t) t) t) ∧
    (¬ ∃ γ : ℝ → ℝ, ContinuousOn γ I ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (G (γ t) t) t) := by
  dsimp only
  have ha_eq : (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) = fun t : ℝ ↦ t⁻¹ := by
    ext t; by_cases ht : t = 0 <;> simp [ht]
  have ha_meas : Measurable (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else t⁻¹) := by
    rw [ha_eq]; exact measurable_id.inv
  have hnot_int : ¬ IntegrableOn (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else t⁻¹) (Icc 0 1) := by
    rw [ha_eq]; intro hint
    have hlog : ∀ n : ℕ, (n : ℝ) + 1 ≤ ∫ t in Icc (0 : ℝ) 1, |t⁻¹| := fun n ↦ by
      have hpos : (0 : ℝ) < Real.exp (-((n : ℝ) + 1)) := Real.exp_pos _
      have hle1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      have hmono := setIntegral_mono_set hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ h ↦ Icc_subset_Icc_left hpos.le h)
      have heq_ii : ∫ t in Icc (Real.exp (-((n : ℝ) + 1))) 1, |t⁻¹| =
          ∫ t in Real.exp (-((n : ℝ) + 1))..1, t⁻¹ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle1]
        exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hle1] at ht; exact abs_of_pos (inv_pos.2 (lt_of_lt_of_le hpos ht.1))
      have hftc : ∫ t in Real.exp (-((n : ℝ) + 1))..1, t⁻¹ = (n : ℝ) + 1 := by
        rw [integral_inv_of_pos hpos zero_lt_one, one_div, Real.log_inv, Real.log_exp]; ring
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (∫ t in Icc (0 : ℝ) 1, |t⁻¹|); linarith [hlog n]
  refine ⟨ha_meas, fun _ ↦ ha_meas.aestronglyMeasurable,
    fun _ _ ↦ ⟨0, fun _ _ ↦ LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp)⟩,
    fun t ht ↦ by by_cases h0 : t = 0 <;> simp [h0, inv_nonneg.2 ht.1],
    fun _ t ht ↦ by by_cases h0 : t = 0 <;> simp [h0, Real.norm_of_nonneg (inv_nonneg.2 ht.1)],
    hnot_int, ?_, ?_⟩
  · rintro ⟨γ, hγ_ac, hγ_deriv⟩
    have hae_uIoc : ∀ᵐ t : ℝ, t ∈ uIoc 0 1 → HasDerivAt γ (if t = 0 then (0 : ℝ) else t⁻¹) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_deriv] with t ht hmem
      rw [uIoc_of_le zero_le_one] at hmem; exact ht (Ioc_subset_Icc_self hmem)
    exact hnot_int ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (AbsolutelyContinuousOnInterval.intervalIntegrable_of_ae_hasDerivAt hγ_ac hae_uIoc))
  · rintro ⟨γ, hγ_cont, hγ_deriv⟩
    have hconst : ∀ ε ∈ Ioo (0 : ℝ) 1, γ ε = γ 1 + Real.log ε := fun ε hε ↦ by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ γ t - Real.log t) (fun _ ↦ 0) hε.2
        ((hγ_cont.mono (Icc_subset_Icc_left hε.1.le)).sub (Real.continuousOn_log.mono
          fun t ht ↦ (lt_of_lt_of_le hε.1 ht.1).ne')) fun t ht ↦ by
        have hp : 0 < t := lt_trans hε.1 ht.1
        simpa [sub_self] using (show HasDerivAt γ t⁻¹ t by
          simpa [hp.ne'] using hγ_deriv t ⟨hp, ht.2⟩).fun_sub (Real.hasDerivAt_log hp.ne')
      rcases div_eq_zero_iff.1 hc.symm with hdiff | hne
      · simp only [Real.log_one, sub_zero] at hdiff; linarith
      · linarith [hε.2]
    obtain ⟨n, hn⟩ := exists_nat_gt (γ 1 - γ 0 + 1)
    obtain ⟨δ, hδ, hmap⟩ := (Metric.continuousWithinAt_iff.1
      (hγ_cont 0 (left_mem_Icc.2 zero_le_one))) 1 zero_lt_one
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    let N : ℕ := max n m
    let tN : ℝ := Real.exp (-((N : ℝ) + 1))
    have htN_pos : 0 < tN := Real.exp_pos _
    have htN_lt1 : tN < 1 := by dsimp [tN]; rw [Real.exp_lt_one_iff]; linarith
    have htN_lt_δ : tN < δ := by
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN_ge : (m : ℝ) ≤ N := Nat.cast_le.2 (le_max_right _ _)
      have hmul : 1 < ((N : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (by linarith)
      exact ((show tN = (Real.exp ((N : ℝ) + 1))⁻¹ from Real.exp_neg _).trans_le
        (inv_anti₀ hposN (by linarith [Real.add_one_le_exp ((N : ℝ) + 1)]))).trans_lt
        (by rw [inv_eq_one_div, div_lt_iff₀ hposN]; linarith)
    have htN_eq := hconst tN ⟨htN_pos, htN_lt1⟩
    rw [show Real.log tN = -((N : ℝ) + 1) from Real.log_exp _] at htN_eq
    have hmapped : dist (γ tN) (γ 0) < 1 := hmap ⟨htN_pos.le, htN_lt1.le⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg htN_pos.le]; exact htN_lt_δ)
    rw [Real.dist_eq] at hmapped
    have h1 := (abs_lt.1 hmapped).1
    have hn_le : (n : ℝ) ≤ N := Nat.cast_le.2 (le_max_left _ _)
    linarith

end Papers.arxiv_2509_20615
