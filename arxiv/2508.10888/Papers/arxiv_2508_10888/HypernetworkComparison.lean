module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.HypernetworkCCOT
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Comparisons Between `CCOT`, `UCOT`, and `CGW` Distances

Formalizes Sections 5.3–5.4 of `CGW_arXiv_revised.tex`
(`arXiv:2508.10888v2`) on arbitrary Polish measure networks and hypernetworks under standard Lean
axioms:
- Section 5.3, Proposition 8: `ccotDist_scaledGaussian_le_ucotDist` for
  `Ω(z) = exp(-z^2 / 2)` (`scaledGaussianConeKernel`), together with complementary
  `gaussianConeKernel` (`exp(-z^2)`) bounds `one_div_sqrt_two_mul_ccotDist_gaussian_le_ucotDist`
  and `ccotDist_half_gaussian_le_sqrt_two_mul_ucotDist`.
- Section 5.4, Proposition 9:
  `ccotDist_toHypernetwork_le_cgwDist`.
- Section 5.4, Theorem 3:
  `ccotLoss_eq_cgwLoss_of_posSemidef` and `ccotDist_toHypernetwork_eq_cgwDist_of_posSemidef`
  (using the squared-distance optimality hypothesis `CCOT_δ^2 = L_δ` matching the squared
  conclusion `CCOT_δ^2 = L_δ = H_δ = CGW_δ^2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u u' v v' w w'

private lemma prod_real_univ {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] :
    (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; rfl

/-! ### 1. Comparison Between `UCOT` and `CCOT` (Section 5.3, Proposition 8) -/

private lemma rnDeriv_prod_ae_of_ac {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {pA μA : Measure A} {pB μB : Measure B} [IsFiniteMeasure pA] [IsFiniteMeasure μA]
    [IsFiniteMeasure pB] [IsFiniteMeasure μB] (hpA : pA ≪ μA) (hpB : pB ≪ μB) :
    (pA.prod pB).rnDeriv (μA.prod μB) =ᵐ[μA.prod μB]
      fun z : A × B ↦ pA.rnDeriv μA z.1 * pB.rnDeriv μB z.2 := by
  let g : A × B → ℝ≥0∞ := fun z ↦ pA.rnDeriv μA z.1 * pB.rnDeriv μB z.2
  have hg : Measurable g := ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
    ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  have hwd : pA.prod pB = (μA.prod μB).withDensity g := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht), setLIntegral_prod g hg.aemeasurable]
    simp_rw [show ∀ a, ∫⁻ b in t, g (a, b) ∂μB = pA.rnDeriv μA a * pB t from fun a ↦ by
      dsimp only [g]
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hpB]]
    rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hpA]
  exact hwd ▸ Measure.rnDeriv_withDensity (μA.prod μB) hg

private lemma real_univ_restrict_rnDeriv_pos_eq_integral {A : Type*} [MeasurableSpace A]
    (p μ : Measure A) [IsFiniteMeasure p] [IsFiniteMeasure μ] (hp : p ≪ μ) :
    μ.restrict {a | 0 < p.rnDeriv μ a} = p.withDensity (fun a ↦ (p.rnDeriv μ a)⁻¹) ∧
      Integrable (fun a ↦ (p.rnDeriv μ a).toReal⁻¹) p ∧
      ∫ a, (p.rnDeriv μ a).toReal⁻¹ ∂p = (μ.restrict {a | 0 < p.rnDeriv μ a}).real univ := by
  let S : Set A := {a | 0 < p.rnDeriv μ a}
  have hS : MeasurableSet S := Measure.measurable_rnDeriv p μ measurableSet_Ioi
  have hp_eq : p = μ.withDensity (p.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq p μ hp).symm
  have hwd : μ.restrict S = p.withDensity (fun a ↦ (p.rnDeriv μ a)⁻¹) := by
    rw [← withDensity_indicator_one hS]
    nth_rw 1 [hp_eq]
    rw [show (fun a ↦ (p.rnDeriv μ a)⁻¹) = (p.rnDeriv μ)⁻¹ from rfl,
      ← withDensity_mul μ (Measure.measurable_rnDeriv p μ) (Measure.measurable_rnDeriv p μ).inv]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top p μ] with a ha
    by_cases haS : a ∈ S
    · simp [haS, ENNReal.mul_inv_cancel (Set.mem_ofPred.1 haS).ne' ha.ne]
    · simp [haS, le_antisymm (not_lt.1 (Set.mem_ofPred.not.1 haS)) bot_le]
  have hlin : ∫⁻ a, (p.rnDeriv μ a)⁻¹ ∂p = (μ.restrict S) univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hwd]
  have hint : Integrable (fun a ↦ (p.rnDeriv μ a).toReal⁻¹) p := by
    simpa [ENNReal.toReal_inv] using integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv p μ).inv.aemeasurable (hlin ▸ measure_ne_top _ _)
  have hlt_ae : ∀ᵐ a ∂p, (p.rnDeriv μ a)⁻¹ < ⊤ :=
    (Measure.rnDeriv_pos hp).mono fun _ ha ↦ ENNReal.inv_lt_top.2 ha
  have hinveq : (fun a ↦ (p.rnDeriv μ a).toReal⁻¹) = fun a ↦ (p.rnDeriv μ a)⁻¹.toReal :=
    funext fun a ↦ (ENNReal.toReal_inv (p.rnDeriv μ a)).symm
  have heq2 : (∫ a, (p.rnDeriv μ a)⁻¹.toReal ∂p) = (∫⁻ a, (p.rnDeriv μ a)⁻¹ ∂p).toReal :=
    integral_toReal (Measure.measurable_rnDeriv p μ).inv.aemeasurable hlt_ae
  refine ⟨hwd, hint, ?_⟩; rw [hinveq, heq2, hlin, Measure.real]

private lemma klDiv_prod_lower_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {pA μA : Measure A} {pB μB : Measure B} [IsFiniteMeasure pA] [IsFiniteMeasure μA]
    [IsFiniteMeasure pB] [IsFiniteMeasure μB] (hpA0 : pA ≠ 0) (hpB0 : pB ≠ 0)
    (hkl : InformationTheory.klDiv (pA.prod pB) (μA.prod μB) ≠ ⊤) :
    pA ≪ μA ∧ pB ≪ μB ∧
      Integrable (fun a ↦ Real.log (pA.rnDeriv μA a).toReal) pA ∧
      Integrable (fun b ↦ Real.log (pB.rnDeriv μB b).toReal) pB ∧
      Integrable (fun a ↦ (pA.rnDeriv μA a).toReal⁻¹) pA ∧
      Integrable (fun b ↦ (pB.rnDeriv μB b).toReal⁻¹) pB ∧
      (∫ a, (pA.rnDeriv μA a).toReal⁻¹ ∂pA) * (∫ b, (pB.rnDeriv μB b).toReal⁻¹ ∂pB) ≤
        μA.real univ * μB.real univ ∧
      (InformationTheory.klDiv (pA.prod pB) (μA.prod μB)).toReal =
        μA.real univ * μB.real univ - pA.real univ * pB.real univ +
          ∫ z : A × B, Real.log ((pA.rnDeriv μA z.1).toReal * (pB.rnDeriv μB z.2).toReal)
            ∂(pA.prod pB) := by
  obtain ⟨hac, hint_llr⟩ := InformationTheory.klDiv_ne_top_iff.1 hkl
  have hpA_ac : pA ≪ μA := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    have h1 := hac (by rw [Measure.prod_prod, hμs, zero_mul] : (μA.prod μB) (s ×ˢ univ) = 0)
    rw [Measure.prod_prod, mul_eq_zero] at h1
    exact h1.resolve_right (Measure.measure_univ_ne_zero.2 hpB0)
  have hpB_ac : pB ≪ μB := Measure.AbsolutelyContinuous.mk fun t ht hμt ↦ by
    have h1 := hac (by rw [Measure.prod_prod, hμt, mul_zero] : (μA.prod μB) (univ ×ˢ t) = 0)
    rw [Measure.prod_prod, mul_eq_zero] at h1
    exact h1.resolve_left (Measure.measure_univ_ne_zero.2 hpA0)
  have hlog_eq : (fun z : A × B ↦ Real.log ((pA.rnDeriv μA z.1).toReal *
      (pB.rnDeriv μB z.2).toReal)) =ᵐ[pA.prod pB] llr (pA.prod pB) (μA.prod μB) := by
    filter_upwards [hac.ae_le (rnDeriv_prod_ae_of_ac hpA_ac hpB_ac)] with z hz
    rw [llr, hz, ENNReal.toReal_mul]
  have hlog_sum : (fun z : A × B ↦ Real.log (pA.rnDeriv μA z.1).toReal +
      Real.log (pB.rnDeriv μB z.2).toReal) =ᵐ[pA.prod pB] llr (pA.prod pB) (μA.prod μB) := by
    filter_upwards [hlog_eq, Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_pos hpA_ac),
      Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_pos hpB_ac),
      Measure.quasiMeasurePreserving_fst.ae (hpA_ac.ae_le (Measure.rnDeriv_lt_top pA μA)),
      Measure.quasiMeasurePreserving_snd.ae (hpB_ac.ae_le (Measure.rnDeriv_lt_top pB μB))] with
      z hz hpa hpb hta htb
    rw [← hz, Real.log_mul (ENNReal.toReal_pos hpa.ne' hta.ne).ne'
      (ENNReal.toReal_pos hpb.ne' htb.ne).ne']
  have hlog_prod := hint_llr.congr hlog_sum.symm
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, Integrable (fun a ↦ Real.log (pA.rnDeriv μA a).toReal +
      Real.log (pB.rnDeriv μB b₀).toReal) pA := by
    by_contra! hnone
    exact absurd (ae_iff.1 hlog_prod.prod_left_ae) fun h0 ↦
      (Measure.measure_univ_ne_zero.2 hpB0) (measure_mono_null (fun b _ ↦ hnone b) h0)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, Integrable (fun b ↦ Real.log (pA.rnDeriv μA a₀).toReal +
      Real.log (pB.rnDeriv μB b).toReal) pB := by
    by_contra! hnone
    exact absurd (ae_iff.1 hlog_prod.prod_right_ae) fun h0 ↦
      (Measure.measure_univ_ne_zero.2 hpA0) (measure_mono_null (fun a _ ↦ hnone a) h0)
  have hint_logA : Integrable (fun a ↦ Real.log (pA.rnDeriv μA a).toReal) pA :=
    (hb₀.sub (integrable_const (Real.log (pB.rnDeriv μB b₀).toReal))).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hint_logB : Integrable (fun b ↦ Real.log (pB.rnDeriv μB b).toReal) pB :=
    (ha₀.sub (integrable_const (Real.log (pA.rnDeriv μA a₀).toReal))).congr
      (Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨_, hint_invA, hmassA⟩ := real_univ_restrict_rnDeriv_pos_eq_integral pA μA hpA_ac
  obtain ⟨_, hint_invB, hmassB⟩ := real_univ_restrict_rnDeriv_pos_eq_integral pB μB hpB_ac
  have hmass_le : (∫ a, (pA.rnDeriv μA a).toReal⁻¹ ∂pA) *
      (∫ b, (pB.rnDeriv μB b).toReal⁻¹ ∂pB) ≤ μA.real univ * μB.real univ := by
    rw [hmassA, hmassB, Measure.real, Measure.real, Measure.real, Measure.real]
    exact mul_le_mul (ENNReal.toReal_mono (measure_ne_top μA _) (Measure.restrict_le_self univ))
      (ENNReal.toReal_mono (measure_ne_top μB _) (Measure.restrict_le_self univ))
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hkl_eq := InformationTheory.toReal_klDiv hac hint_llr
  rw [← integral_congr_ae hlog_eq, prod_real_univ, prod_real_univ] at hkl_eq
  refine ⟨hpA_ac, hpB_ac, hint_logA, hint_logB, hint_invA, hint_invB, hmass_le, ?_⟩; linarith

private lemma map_withDensity_inv_rnDeriv {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (α : Measure Z) (μ : Measure W) [IsFiniteMeasure α] [IsFiniteMeasure μ]
    {proj : Z → W} (hproj : Measurable proj) (h : α.map proj ≪ μ) :
    (α.withDensity fun z ↦ ((α.map proj).rnDeriv μ (proj z))⁻¹).map proj =
      μ.restrict {w | 0 < (α.map proj).rnDeriv μ w} := by
  rw [(real_univ_restrict_rnDeriv_pos_eq_integral (α.map proj) μ h).1]
  ext s hs; rw [Measure.map_apply hproj hs, withDensity_apply _ (hproj hs), withDensity_apply _ hs]
  exact (setLIntegral_map hs (Measure.measurable_rnDeriv _ _).inv hproj).symm

private lemma isFiniteMeasure_withDensity_of_map {Z W : Type*} [MeasurableSpace Z]
    [MeasurableSpace W] (α : Measure Z) {μ : Measure W} [IsFiniteMeasure μ]
    {proj : Z → W} {d : W → ℝ≥0∞} (hp : Measurable proj)
    (hm : (α.withDensity (fun z ↦ d (proj z))).map proj =
      μ.restrict {w | 0 < (α.map proj).rnDeriv μ w}) :
    IsFiniteMeasure (α.withDensity (fun z ↦ d (proj z))) :=
  ⟨by rw [← preimage_univ (f := proj), ← Measure.map_apply hp .univ, hm]; exact measure_lt_top _ _⟩

private lemma semiCoupling_of_withDensity_inv {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [Inhabited Z] [Inhabited W] (α : Measure (Z × W)) (μZ : Measure Z) (μW : Measure W)
    [IsFiniteMeasure α] [IsFiniteMeasure μZ] [IsFiniteMeasure μW]
    (hpZ : α.map Prod.fst ≪ μZ) (hpW : α.map Prod.snd ≪ μW) :
    let γ₀_ac := α.withDensity fun p : Z × W ↦ ((α.map Prod.fst).rnDeriv μZ p.1)⁻¹
    let γ₁_ac := α.withDensity fun p : Z × W ↦ ((α.map Prod.snd).rnDeriv μW p.2)⁻¹
    ∃ (γ₀ γ₁ : Measure (Z × W)), IsHeteroSemiCoupling γ₀ γ₁ μZ μW ∧
      γ₀_ac ≤ γ₀ ∧ γ₁_ac ≤ γ₁ := by
  intro γ₀_ac γ₁_ac
  let SX : Set Z := {x | 0 < (α.map Prod.fst).rnDeriv μZ x}
  let SY : Set W := {y | 0 < (α.map Prod.snd).rnDeriv μW y}
  have hSX : MeasurableSet SX := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hSY : MeasurableSet SY := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  refine ⟨γ₀_ac + (μZ.restrict SXᶜ).prod (Measure.dirac (default : W)),
    γ₁_ac + (Measure.dirac (default : Z)).prod (μW.restrict SYᶜ),
    ⟨?_, ?_⟩, Measure.le_add_right le_rfl, Measure.le_add_right le_rfl⟩
  · rw [Measure.map_add _ _ measurable_fst, map_withDensity_inv_rnDeriv α μZ measurable_fst hpZ,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact Measure.restrict_add_restrict_compl hSX
  · rw [Measure.map_add _ _ measurable_snd, map_withDensity_inv_rnDeriv α μW measurable_snd hpW,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.restrict_add_restrict_compl hSY

private lemma prodHellingerPairing_ccot_ge_withDensity
    (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    [Nonempty HX.Carrier] [Nonempty HY.Carrier] [Nonempty HX.Carrier'] [Nonempty HY.Carrier']
    (γ : Measure (HX.Carrier × HY.Carrier)) [IsFiniteMeasure γ]
    (γ' : Measure (HX.Carrier' × HY.Carrier')) [IsFiniteMeasure γ']
    (hpX : γ.map Prod.fst ≪ HX.μ) (hpY : γ.map Prod.snd ≪ HY.μ)
    (hpX' : γ'.map Prod.fst ≪ HX.μ') (hpY' : γ'.map Prod.snd ≪ HY.μ') :
    ∃ (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')),
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
      ∫ q, ccotDistortionKernel δ Ω HX HY q * Real.sqrt
          (((γ.map Prod.fst).rnDeriv HX.μ q.1.1).toReal⁻¹ *
            ((γ.map Prod.snd).rnDeriv HY.μ q.1.2).toReal⁻¹ *
            (((γ'.map Prod.fst).rnDeriv HX.μ' q.2.1).toReal⁻¹ *
              ((γ'.map Prod.snd).rnDeriv HY.μ' q.2.2).toReal⁻¹)) ∂(γ.prod γ') ≤
        prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' := by
  inhabit HX.Carrier; inhabit HY.Carrier; inhabit HX.Carrier'; inhabit HY.Carrier'
  obtain ⟨γ₀, γ₁, hγ, hle₀, hle₁⟩ := semiCoupling_of_withDensity_inv γ HX.μ HY.μ hpX hpY
  obtain ⟨γ₀', γ₁', hγ', hle₀', hle₁'⟩ := semiCoupling_of_withDensity_inv γ' HX.μ' HY.μ' hpX' hpY'
  have hfin := hγ.isFiniteMeasure_fst; have hfin1 := hγ.isFiniteMeasure_snd
  have hfin' := hγ'.isFiniteMeasure_fst; have hfin1' := hγ'.isFiniteMeasure_snd
  have hf₀ := isFiniteMeasure_of_le γ₀ hle₀; have hf₁ := isFiniteMeasure_of_le γ₁ hle₁
  have hf₀' := isFiniteMeasure_of_le γ₀' hle₀'; have hf₁' := isFiniteMeasure_of_le γ₁' hle₁'
  have hΦm := measurable_ccotDistortionKernel δ HX HY hΩ
  have hΦnn : ∀ p, 0 ≤ ccotDistortionKernel δ Ω HX HY p := fun p ↦ by
    rw [ccotDistortionKernel_apply]; exact hΩ.nonneg _
  have hΦb : ∀ p, |ccotDistortionKernel δ Ω HX HY p| ≤ 1 := fun p ↦ by
    rw [abs_of_nonneg (hΦnn p), ccotDistortionKernel_apply]; exact hΩ.le_one _
  have hmono := prodHellingerPairing_mono_measures hΦm hΦnn hΦb hle₀ hle₁ hle₀' hle₁'
  have heq_ac := prodHellingerPairing_eq_of_ac hΦm hΦnn
    (withDensity_absolutelyContinuous γ (fun p ↦ ((γ.map Prod.fst).rnDeriv HX.μ p.1)⁻¹))
    (withDensity_absolutelyContinuous γ (fun p ↦ ((γ.map Prod.snd).rnDeriv HY.μ p.2)⁻¹))
    (withDensity_absolutelyContinuous γ' (fun p ↦ ((γ'.map Prod.fst).rnDeriv HX.μ' p.1)⁻¹))
    (withDensity_absolutelyContinuous γ' (fun p ↦ ((γ'.map Prod.snd).rnDeriv HY.μ' p.2)⁻¹))
  have h0_ae := Measure.rnDeriv_withDensity γ
    ((Measure.measurable_rnDeriv (γ.map Prod.fst) HX.μ).inv.comp measurable_fst)
  have h1_ae := Measure.rnDeriv_withDensity γ
    ((Measure.measurable_rnDeriv (γ.map Prod.snd) HY.μ).inv.comp measurable_snd)
  have h0'_ae := Measure.rnDeriv_withDensity γ'
    ((Measure.measurable_rnDeriv (γ'.map Prod.fst) HX.μ').inv.comp measurable_fst)
  have h1'_ae := Measure.rnDeriv_withDensity γ'
    ((Measure.measurable_rnDeriv (γ'.map Prod.snd) HY.μ').inv.comp measurable_snd)
  have hint_eq : ∫ q, ccotDistortionKernel δ Ω HX HY q * Real.sqrt
        (((γ.map Prod.fst).rnDeriv HX.μ q.1.1).toReal⁻¹ *
          ((γ.map Prod.snd).rnDeriv HY.μ q.1.2).toReal⁻¹ *
          (((γ'.map Prod.fst).rnDeriv HX.μ' q.2.1).toReal⁻¹ *
            ((γ'.map Prod.snd).rnDeriv HY.μ' q.2.2).toReal⁻¹)) ∂(γ.prod γ') =
      prodHellingerPairing (ccotDistortionKernel δ Ω HX HY)
        (γ.withDensity fun p ↦ ((γ.map Prod.fst).rnDeriv HX.μ p.1)⁻¹)
        (γ.withDensity fun p ↦ ((γ.map Prod.snd).rnDeriv HY.μ p.2)⁻¹)
        (γ'.withDensity fun p ↦ ((γ'.map Prod.fst).rnDeriv HX.μ' p.1)⁻¹)
        (γ'.withDensity fun p ↦ ((γ'.map Prod.snd).rnDeriv HY.μ' p.2)⁻¹) := by
    rw [heq_ac]; refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0_ae,
      Measure.quasiMeasurePreserving_fst.ae h1_ae,
      Measure.quasiMeasurePreserving_snd.ae h0'_ae,
      Measure.quasiMeasurePreserving_snd.ae h1'_ae] with q h0 h1 h0' h1'
    dsimp only [Function.comp_apply] at h0 h1 h0' h1'
    change _ = ccotDistortionKernel δ Ω HX HY q *
      (Real.sqrt ((γ.withDensity (((γ.map Prod.fst).rnDeriv HX.μ)⁻¹ ∘ Prod.fst)).rnDeriv
        γ q.1).toReal *
        Real.sqrt ((γ'.withDensity (((γ'.map Prod.fst).rnDeriv HX.μ')⁻¹ ∘ Prod.fst)).rnDeriv
          γ' q.2).toReal) *
      (Real.sqrt ((γ.withDensity (((γ.map Prod.snd).rnDeriv HY.μ)⁻¹ ∘ Prod.snd)).rnDeriv
        γ q.1).toReal *
        Real.sqrt ((γ'.withDensity (((γ'.map Prod.snd).rnDeriv HY.μ')⁻¹ ∘ Prod.snd)).rnDeriv
          γ' q.2).toReal)
    rw [h0, h1, h0', h1']; simp only [Pi.inv_apply, ENNReal.toReal_inv]
    have hn0 : 0 ≤ ((γ.map Prod.fst).rnDeriv HX.μ q.1.1).toReal⁻¹ :=
      inv_nonneg.2 ENNReal.toReal_nonneg
    have hn1 : 0 ≤ ((γ.map Prod.snd).rnDeriv HY.μ q.1.2).toReal⁻¹ :=
      inv_nonneg.2 ENNReal.toReal_nonneg
    have hn0' : 0 ≤ ((γ'.map Prod.fst).rnDeriv HX.μ' q.2.1).toReal⁻¹ :=
      inv_nonneg.2 ENNReal.toReal_nonneg
    rw [Real.sqrt_mul (mul_nonneg hn0 hn1), Real.sqrt_mul hn0, Real.sqrt_mul hn0']; ring
  exact ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', hint_eq.trans_le hmono⟩

private lemma ae_toReal_rnDeriv_pos_of_map_ac {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) (μ : Measure B) [IsFiniteMeasure α] [IsFiniteMeasure μ]
    {proj : A → B} (hproj : Measurable proj) (h : α.map proj ≪ μ) :
    ∀ᵐ z ∂α, 0 < ((α.map proj).rnDeriv μ (proj z)).toReal :=
  (ae_of_ae_map hproj.aemeasurable (Measure.rnDeriv_pos h)).mp
    ((ae_of_ae_map hproj.aemeasurable (h.ae_le (Measure.rnDeriv_lt_top (α.map proj) μ))).mono
      fun _ ht hp ↦ ENNReal.toReal_pos hp.ne' ht.ne)

private lemma integral_log_prod_map {A A' B B' : Type*} [MeasurableSpace A] [MeasurableSpace A']
    [MeasurableSpace B] [MeasurableSpace B'] (μ : Measure A) (μ' : Measure A')
    (ν : Measure B) (ν' : Measure B') [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {f : A → B} {f' : A' → B'}
    (hf : Measurable f) (hf' : Measurable f') (h1 : μ.map f ≪ ν) (h2 : μ'.map f' ≪ ν') :
    ∫ z : B × B', Real.log (((μ.map f).rnDeriv ν z.1).toReal *
      ((μ'.map f').rnDeriv ν' z.2).toReal) ∂((μ.map f).prod (μ'.map f')) =
      ∫ q : A × A', Real.log ((μ.map f).rnDeriv ν (f q.1)).toReal +
        Real.log ((μ'.map f').rnDeriv ν' (f' q.2)).toReal ∂(μ.prod μ') := by
  rw [integral_congr_ae (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_pos h1),
      Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_pos h2),
      Measure.quasiMeasurePreserving_fst.ae (h1.ae_le (Measure.rnDeriv_lt_top (μ.map f) ν)),
      Measure.quasiMeasurePreserving_snd.ae (h2.ae_le (Measure.rnDeriv_lt_top (μ'.map f') ν'))]
      with z ha hb hta htb
    exact Real.log_mul (ENNReal.toReal_pos ha.ne' hta.ne).ne'
      (ENNReal.toReal_pos hb.ne' htb.ne).ne')]
  have hm : Measurable fun z : B × B' ↦
      Real.log ((μ.map f).rnDeriv ν z.1).toReal + Real.log ((μ'.map f').rnDeriv ν' z.2).toReal :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.log.comp measurable_fst).add
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.log.comp measurable_snd)
  rw [Measure.map_prod_map μ μ' hf hf']
  exact integral_map (hf.prodMap hf').aemeasurable hm.aestronglyMeasurable

private lemma ucotLoss_lower_bound (c : ℝ) (hc : 1 / 2 ≤ c)
    (δ : ℝ) (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩ_exp : ∀ z : ℝ, 0 ≤ z → Ω (z / (2 * δ)) = Real.exp (-c * z ^ 2))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    (γ : Measure (HX.Carrier × HY.Carrier)) [IsFiniteMeasure γ]
    (γ' : Measure (HX.Carrier' × HY.Carrier')) [IsFiniteMeasure γ']
    (hntop : ucotLossENNReal HX HY γ γ' ≠ ⊤) :
    ccotDist δ Ω HX HY ^ 2 ≤ 8 * c * δ ^ 2 * (ucotLossENNReal HX HY γ γ').toReal := by
  by_cases hzero : γ = 0 ∨ γ' = 0
  · have hprod0 : γ.prod γ' = 0 := by rcases hzero with rfl | rfl <;> simp
    have hmapF0 : (γ.map Prod.fst).prod (γ'.map Prod.fst) = 0 := by
      rcases hzero with rfl | rfl <;> simp
    have hmapS0 : (γ.map Prod.snd).prod (γ'.map Prod.snd) = 0 := by
      rcases hzero with rfl | rfl <;> simp
    have hloss_eq : (ucotLossENNReal HX HY γ γ').toReal =
        HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ := by
      rw [ucotLossENNReal_def, hprod0, hmapF0, hmapS0, lintegral_zero_measure, zero_add,
        InformationTheory.klDiv_zero_left, InformationTheory.klDiv_zero_left,
        ENNReal.toReal_add (measure_ne_top (HX.μ.prod HX.μ') _)
          (measure_ne_top (HY.μ.prod HY.μ') _),
        ← Measure.real, ← Measure.real, prod_real_univ, prod_real_univ]
    have hm : 0 ≤ HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ := by
      positivity
    have hccot : ccotDist δ Ω HX HY ^ 2 ≤
        4 * δ ^ 2 * (HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ) := by
      by_cases hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
          (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
      · obtain ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩ := hne
        refine (ccotDist_sq_le_ccotLoss δ Ω hγ hγ').trans ?_
        rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ']
        have hnn := prodHellingerPairing_nonneg (Φ := ccotDistortionKernel δ Ω HX HY)
          (fun p ↦ by rw [ccotDistortionKernel_apply]; exact hΩ.nonneg _) γ₀ γ₁ γ₀' γ₁'
        nlinarith [sq_nonneg δ]
      · rw [ccotDist_eq_of_not_exists δ Ω HX HY hne, mul_pow, mul_pow, Real.sq_sqrt hm, sq_abs]
        exact le_of_eq (by ring)
    rw [hloss_eq]; nlinarith [sq_nonneg δ]
  · push Not at hzero; rcases hzero with ⟨hγ0, hγ'0⟩
    have hneXY : Nonempty (HX.Carrier × HY.Carrier) := by
      by_contra h; rw [not_nonempty_iff] at h; exact hγ0 (Subsingleton.elim γ 0)
    have hneXY' : Nonempty (HX.Carrier' × HY.Carrier') := by
      by_contra h; rw [not_nonempty_iff] at h; exact hγ'0 (Subsingleton.elim γ' 0)
    have : Nonempty HX.Carrier := ⟨hneXY.some.1⟩
    have : Nonempty HY.Carrier := ⟨hneXY.some.2⟩
    have : Nonempty HX.Carrier' := ⟨hneXY'.some.1⟩
    have : Nonempty HY.Carrier' := ⟨hneXY'.some.2⟩
    have hpX0 : γ.map Prod.fst ≠ 0 := by
      rw [← Measure.measure_univ_ne_zero, Measure.map_apply measurable_fst .univ, preimage_univ]
      exact Measure.measure_univ_ne_zero.2 hγ0
    have hpY0 : γ.map Prod.snd ≠ 0 := by
      rw [← Measure.measure_univ_ne_zero, Measure.map_apply measurable_snd .univ, preimage_univ]
      exact Measure.measure_univ_ne_zero.2 hγ0
    have hpX'0 : γ'.map Prod.fst ≠ 0 := by
      rw [← Measure.measure_univ_ne_zero, Measure.map_apply measurable_fst .univ, preimage_univ]
      exact Measure.measure_univ_ne_zero.2 hγ'0
    have hpY'0 : γ'.map Prod.snd ≠ 0 := by
      rw [← Measure.measure_univ_ne_zero, Measure.map_apply measurable_snd .univ, preimage_univ]
      exact Measure.measure_univ_ne_zero.2 hγ'0
    rw [ucotLossENNReal_def] at hntop
    have h1_ntop :=
      lt_top_iff_ne_top.1 (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 hntop.lt_top).1).1
    have hklX_ntop :=
      lt_top_iff_ne_top.1 (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 hntop.lt_top).1).2
    have hklY_ntop := lt_top_iff_ne_top.1 (ENNReal.add_lt_top.1 hntop.lt_top).2
    obtain ⟨hpX, hpX', hlogX, hlogX', hinvX, hinvX', hmassX_le, hklX_eq⟩ :=
      klDiv_prod_lower_bound hpX0 hpX'0 hklX_ntop
    obtain ⟨hpY, hpY', hlogY, hlogY', hinvY, hinvY', hmassY_le, hklY_eq⟩ :=
      klDiv_prod_lower_bound hpY0 hpY'0 hklY_ntop
    let pX := γ.map Prod.fst; let pX' := γ'.map Prod.fst
    let pY := γ.map Prod.snd; let pY' := γ'.map Prod.snd
    let fX : HX.Carrier → ℝ := fun x ↦ (pX.rnDeriv HX.μ x).toReal⁻¹
    let fX' : HX.Carrier' → ℝ := fun x' ↦ (pX'.rnDeriv HX.μ' x').toReal⁻¹
    let gY : HY.Carrier → ℝ := fun y ↦ (pY.rnDeriv HY.μ y).toReal⁻¹
    let gY' : HY.Carrier' → ℝ := fun y' ↦ (pY'.rnDeriv HY.μ' y').toReal⁻¹
    let Δ : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') → ℝ :=
      fun q ↦ HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)
    have hΔ_m : Measurable Δ := (HX.measurable_ω.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
      (HY.measurable_ω.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    obtain ⟨MX, hMX⟩ := HX.bdd_ω; obtain ⟨MY, hMY⟩ := HY.bdd_ω
    have hΔ_int : Integrable (fun q ↦ Δ q ^ 2) (γ.prod γ') :=
      (integrable_const ((max MX 0 + max MY 0) ^ 2)).mono'
        (hΔ_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := HX.nonneg_ω (q.1.1, q.2.1); have := hMX (q.1.1, q.2.1)
          have := HY.nonneg_ω (q.1.2, q.2.2); have := hMY (q.1.2, q.2.2)
          have hΔb : |Δ q| ≤ max MX 0 + max MY 0 := abs_le.2
            ⟨by linarith [le_max_right MX 0, le_max_left MY 0],
             by linarith [le_max_left MX 0, le_max_right MY 0]⟩
          rw [← sq_abs (Δ q)]; exact sq_le_sq' (by linarith [abs_nonneg (Δ q)]) hΔb)
    have hucot_real : (ucotLossENNReal HX HY γ γ').toReal = ∫ q, Δ q ^ 2 ∂(γ.prod γ') +
        (InformationTheory.klDiv (pX.prod pX') (HX.μ.prod HX.μ')).toReal +
        (InformationTheory.klDiv (pY.prod pY') (HY.μ.prod HY.μ')).toReal := by
      rw [ucotLossENNReal_def,
        ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1_ntop, hklX_ntop⟩) hklY_ntop,
        ENNReal.toReal_add h1_ntop hklX_ntop,
        ← ofReal_integral_eq_lintegral_ofReal hΔ_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hff'_int : Integrable (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
        fX q.1.1 * fX' q.2.1) (γ.prod γ') :=
      (hinvX.comp_measurable measurable_fst).mul_prod (hinvX'.comp_measurable measurable_fst)
    have hgg'_int : Integrable (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
        gY q.1.2 * gY' q.2.2) (γ.prod γ') :=
      (hinvY.comp_measurable measurable_snd).mul_prod (hinvY'.comp_measurable measurable_snd)
    have hff'_eq : ∫ q, fX q.1.1 * fX' q.2.1 ∂(γ.prod γ') =
        (∫ x, fX x ∂pX) * (∫ x', fX' x' ∂pX') := by
      rw [integral_prod_mul (f := fun z : HX.Carrier × HY.Carrier ↦ fX z.1)
          (g := fun z' : HX.Carrier' × HY.Carrier' ↦ fX' z'.1),
        ← integral_map measurable_fst.aemeasurable hinvX.aestronglyMeasurable,
        ← integral_map measurable_fst.aemeasurable hinvX'.aestronglyMeasurable]
    have hgg'_eq : ∫ q, gY q.1.2 * gY' q.2.2 ∂(γ.prod γ') =
        (∫ y, gY y ∂pY) * (∫ y', gY' y' ∂pY') := by
      rw [integral_prod_mul (f := fun z : HX.Carrier × HY.Carrier ↦ gY z.2)
          (g := fun z' : HX.Carrier' × HY.Carrier' ↦ gY' z'.2),
        ← integral_map measurable_snd.aemeasurable hinvY.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hinvY'.aestronglyMeasurable]
    have hlog_pX_int : Integrable (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
        Real.log (pX.rnDeriv HX.μ q.1.1).toReal + Real.log (pX'.rnDeriv HX.μ' q.2.1).toReal)
        (γ.prod γ') :=
      (((hlogX.comp_measurable measurable_fst).mul_prod (integrable_const (1 : ℝ))).add
        ((integrable_const (1 : ℝ)).mul_prod (hlogX'.comp_measurable measurable_fst))).congr
        (Eventually.of_forall fun _ ↦ by simp [pX, pX'])
    have hlog_pY_int : Integrable (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
        Real.log (pY.rnDeriv HY.μ q.1.2).toReal + Real.log (pY'.rnDeriv HY.μ' q.2.2).toReal)
        (γ.prod γ') :=
      (((hlogY.comp_measurable measurable_snd).mul_prod (integrable_const (1 : ℝ))).add
        ((integrable_const (1 : ℝ)).mul_prod (hlogY'.comp_measurable measurable_snd))).congr
        (Eventually.of_forall fun _ ↦ by simp [pY, pY'])
    let s : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') → ℝ :=
      fun q ↦ Real.sqrt (fX q.1.1 * gY q.1.2 * (fX' q.2.1 * gY' q.2.2))
    have hs_m : Measurable s :=
      ((((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv.comp
          (measurable_fst.comp measurable_fst)).mul
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv.comp
          (measurable_snd.comp measurable_fst))).mul
        (((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv.comp
          (measurable_fst.comp measurable_snd)).mul
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv.comp
          (measurable_snd.comp measurable_snd)))).sqrt
    have hsΩ_int : Integrable (fun q ↦ ccotDistortionKernel δ Ω HX HY q * s q) (γ.prod γ') :=
      ((hff'_int.add hgg'_int).div_const 2).mono'
        ((measurable_ccotDistortionKernel δ HX HY hΩ).mul hs_m).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, ccotDistortionKernel_apply, abs_of_nonneg (hΩ.nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : 0 ≤ fX q.1.1 * fX' q.2.1 :=
            mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (inv_nonneg.2 ENNReal.toReal_nonneg)
          have h2 : 0 ≤ gY q.1.2 * gY' q.2.2 :=
            mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (inv_nonneg.2 ENNReal.toReal_nonneg)
          have hsq : s q =
              Real.sqrt (fX q.1.1 * fX' q.2.1) * Real.sqrt (gY q.1.2 * gY' q.2.2) := by
            dsimp only [s]; rw [← Real.sqrt_mul h1]; congr 1; ring
          have hs1 := Real.sq_sqrt h1; have hs2 := Real.sq_sqrt h2
          have hle1 := hΩ.le_one (|Δ q| / (2 * δ))
          have hsn : s q ≤ (fX q.1.1 * fX' q.2.1 + gY q.1.2 * gY' q.2.2) / 2 := by
            rw [hsq]; nlinarith [sq_nonneg (Real.sqrt (fX q.1.1 * fX' q.2.1) -
              Real.sqrt (gY q.1.2 * gY' q.2.2))]
          exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hle1).trans hsn)
    have hpt_ineq : ∀ᵐ q ∂(γ.prod γ'), -2 * (ccotDistortionKernel δ Ω HX HY q * s q) ≤
        2 * c * (Δ q ^ 2 - 2 + (Real.log (pX.rnDeriv HX.μ q.1.1).toReal +
          Real.log (pX'.rnDeriv HX.μ' q.2.1).toReal) +
          (Real.log (pY.rnDeriv HY.μ q.1.2).toReal +
            Real.log (pY'.rnDeriv HY.μ' q.2.2).toReal)) +
        (2 * c - 1) * (fX q.1.1 * fX' q.2.1 + gY q.1.2 * gY' q.2.2) := by
      filter_upwards
        [Measure.quasiMeasurePreserving_fst.ae
          (ae_toReal_rnDeriv_pos_of_map_ac γ HX.μ measurable_fst hpX),
        Measure.quasiMeasurePreserving_snd.ae
          (ae_toReal_rnDeriv_pos_of_map_ac γ' HX.μ' measurable_fst hpX'),
        Measure.quasiMeasurePreserving_fst.ae
          (ae_toReal_rnDeriv_pos_of_map_ac γ HY.μ measurable_snd hpY),
        Measure.quasiMeasurePreserving_snd.ae
          (ae_toReal_rnDeriv_pos_of_map_ac γ' HY.μ' measurable_snd hpY')]
        with q hu1 hu2 hu3 hu4
      have hΩ_eq : ccotDistortionKernel δ Ω HX HY q = Real.exp (-c * Δ q ^ 2) := by
        rw [ccotDistortionKernel_apply]; simpa [Δ] using hΩ_exp |Δ q| (abs_nonneg _)
      rw [hΩ_eq]
      set f1 := (pX.rnDeriv HX.μ q.1.1).toReal⁻¹; set f2 := (pX'.rnDeriv HX.μ' q.2.1).toReal⁻¹
      set g1 := (pY.rnDeriv HY.μ q.1.2).toReal⁻¹; set g2 := (pY'.rnDeriv HY.μ' q.2.2).toReal⁻¹
      have hspos : 0 < s q := by positivity
      have hlog_s : Real.log (s q) = -(1 / 2 : ℝ) *
          ((Real.log (pX.rnDeriv HX.μ q.1.1).toReal +
            Real.log (pX'.rnDeriv HX.μ' q.2.1).toReal) +
          (Real.log (pY.rnDeriv HY.μ q.1.2).toReal +
            Real.log (pY'.rnDeriv HY.μ' q.2.2).toReal)) := by
        dsimp only [s, fX, gY, fX', gY']
        rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_inv, Real.log_inv, Real.log_inv, Real.log_inv]; ring
      have hlog_ineq := Real.log_le_sub_one_of_pos (mul_pos hspos (Real.exp_pos (-c * Δ q ^ 2)))
      rw [Real.log_mul hspos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ineq
      have hamgm : 2 * s q ≤ f1 * f2 + g1 * g2 := by
        have hsq : s q = Real.sqrt (f1 * f2) * Real.sqrt (g1 * g2) := by
          dsimp only [s, fX, gY, fX', gY', f1, f2, g1, g2]
          rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
        have hs1 := Real.sq_sqrt (by positivity : 0 ≤ f1 * f2)
        have hs2 := Real.sq_sqrt (by positivity : 0 ≤ g1 * g2)
        rw [hsq]; nlinarith [sq_nonneg (Real.sqrt (f1 * f2) - Real.sqrt (g1 * g2))]
      have h1 : 0 ≤ (4 * c - 2) * (s q - 1 - Real.log (s q)) :=
        mul_nonneg (by linarith) (by linarith [Real.log_le_sub_one_of_pos hspos])
      have h2 : 0 ≤ (2 * c - 1) * (f1 * f2 + g1 * g2 - 2 * s q) :=
        mul_nonneg (by linarith) (sub_nonneg.2 hamgm)
      rw [hlog_s] at h1; dsimp only [f1, f2, g1, g2] at h2; linarith
    have hΔ2_int : Integrable (fun q ↦ Δ q ^ 2 - 2) (γ.prod γ') := hΔ_int.sub (integrable_const 2)
    have hint_mono := integral_mono_ae (hsΩ_int.const_mul (-2))
      ((((hΔ2_int.fun_add hlog_pX_int).fun_add hlog_pY_int).const_mul (2 * c)).fun_add
        ((hff'_int.fun_add hgg'_int).const_mul (2 * c - 1))) hpt_ineq
    have hpX_mass : (γ.map Prod.fst).real univ * (γ'.map Prod.fst).real univ =
        (γ.prod γ').real univ := by
      rw [prod_real_univ, Measure.real, Measure.real, Measure.map_apply measurable_fst .univ,
        preimage_univ, Measure.map_apply measurable_fst .univ, preimage_univ,
        ← Measure.real, ← Measure.real]
    have hpY_mass : (γ.map Prod.snd).real univ * (γ'.map Prod.snd).real univ =
        (γ.prod γ').real univ := by
      rw [prod_real_univ, Measure.real, Measure.real, Measure.map_apply measurable_snd .univ,
        preimage_univ, Measure.map_apply measurable_snd .univ, preimage_univ,
        ← Measure.real, ← Measure.real]
    rw [integral_const_mul,
      integral_add (((hΔ2_int.fun_add hlog_pX_int).fun_add hlog_pY_int).const_mul (2 * c))
        ((hff'_int.fun_add hgg'_int).const_mul (2 * c - 1)),
      integral_const_mul, integral_const_mul,
      integral_add (hΔ2_int.fun_add hlog_pX_int) hlog_pY_int,
      integral_add hΔ2_int hlog_pX_int, integral_sub hΔ_int (integrable_const 2),
      integral_const, smul_eq_mul, integral_add hff'_int hgg'_int, hff'_eq, hgg'_eq,
      ← integral_log_prod_map γ γ' HX.μ HX.μ' measurable_fst measurable_fst hpX hpX',
      ← integral_log_prod_map γ γ' HY.μ HY.μ' measurable_snd measurable_snd hpY hpY'] at hint_mono
    have hint_mono' : -2 * ∫ q, ccotDistortionKernel δ Ω HX HY q * s q ∂(γ.prod γ') ≤
        2 * c * ((ucotLossENNReal HX HY γ γ').toReal -
          (HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ)) +
        (2 * c - 1) * ((∫ x, fX x ∂pX) * (∫ x', fX' x' ∂pX') +
          (∫ y, gY y ∂pY) * (∫ y', gY' y' ∂pY')) := by
      rw [hucot_real, hklX_eq, hklY_eq, hpX_mass, hpY_mass]
      convert hint_mono using 2; ring
    have hmass_sum : (2 * c - 1) * ((∫ x, fX x ∂pX) * (∫ x', fX' x' ∂pX') +
        (∫ y, gY y ∂pY) * (∫ y', gY' y' ∂pY')) ≤
        (2 * c - 1) * (HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ) :=
      mul_le_mul_of_nonneg_left (add_le_add hmassX_le hmassY_le) (by linarith)
    obtain ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', hpair_ge⟩ :=
      prodHellingerPairing_ccot_ge_withDensity δ hΩ HX HY γ γ' hpX hpY hpX' hpY'
    have hcomb : HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ -
        2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' ≤
        2 * c * (ucotLossENNReal HX HY γ γ').toReal := by linarith
    have hloss_le := ccotDist_sq_le_ccotLoss δ Ω hγ hγ'
    rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ'] at hloss_le
    nlinarith [mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * δ ^ 2 by positivity)]

private lemma ccotDist_le_ucot_of_exp (c : ℝ) (hc : 1 / 2 ≤ c)
    (δ : ℝ) (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩ_exp : ∀ z : ℝ, 0 ≤ z → Ω (z / (2 * δ)) = Real.exp (-c * z ^ 2))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    ccotDist δ Ω HX HY ^ 2 ≤ 8 * c * δ ^ 2 * ucotDist HX HY ^ 2 := by
  have h8 : 0 < 8 * c * δ ^ 2 := by positivity
  have hle := le_ucotDist_sq_of_forall HX HY (c := ccotDist δ Ω HX HY ^ 2 / (8 * c * δ ^ 2))
    fun γ _ γ' _ hntop ↦ by
      rw [div_le_iff₀ h8]
      exact (ucotLoss_lower_bound c hc δ hδ hΩ hΩ_exp HX HY γ γ' hntop).trans_eq (mul_comm _ _)
  rwa [div_le_iff₀ h8, mul_comm] at hle

/-- `CCOT`–`UCOT` comparison for the scaled Gaussian cone kernel `Ω(z) = exp(-z^2 / 2)` at
`δ = 1 / 2`: `ccotDist (1 / 2) scaledGaussianConeKernel HX HY ≤ ucotDist HX HY`. -/
theorem ccotDist_scaledGaussian_le_ucotDist
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    ccotDist (1 / 2) scaledGaussianConeKernel HX HY ≤ ucotDist HX HY := by
  have h1 := ccotDist_le_ucot_of_exp (1 / 2) le_rfl (1 / 2) (by norm_num)
    isConeKernel_scaledGaussianConeKernel (fun z hz ↦ by
      rw [show z / (2 * (1 / 2 : ℝ)) = z by ring, scaledGaussianConeKernel_eq_exp,
        max_eq_left hz]; congr 1; ring) HX HY
  rw [← Real.sqrt_sq (ccotDist_nonneg (1 / 2) scaledGaussianConeKernel HX HY),
    ← Real.sqrt_sq (ucotDist_nonneg HX HY)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Complementary `CCOT`–`UCOT` bound for `gaussianConeKernel` (`exp(-z^2)`) at
`δ = 1 / Real.sqrt 2`:
`(1 / Real.sqrt 2) * ccotDist (1 / Real.sqrt 2) gaussianConeKernel HX HY ≤ ucotDist HX HY`. -/
theorem one_div_sqrt_two_mul_ccotDist_gaussian_le_ucotDist
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    (1 / Real.sqrt 2) * ccotDist (1 / Real.sqrt 2) gaussianConeKernel HX HY ≤ ucotDist HX HY := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have h1 := ccotDist_le_ucot_of_exp (1 / 2) le_rfl (1 / Real.sqrt 2) (by positivity)
    isConeKernel_gaussianConeKernel (fun z hz ↦ by
      rw [gaussianConeKernel_def, max_eq_left (div_nonneg hz (by positivity)),
        show -(z / (2 * (1 / Real.sqrt 2))) ^ 2 = -(1 / 2) * z ^ 2 by
          rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring]) HX HY
  have hsq : ((1 / Real.sqrt 2) * ccotDist (1 / Real.sqrt 2) gaussianConeKernel HX HY) ^ 2 ≤
      ucotDist HX HY ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have h4 : 8 * (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ 2 = 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [h1, h4]
  rw [← Real.sqrt_sq (mul_nonneg (by positivity)
    (ccotDist_nonneg (1 / Real.sqrt 2) gaussianConeKernel HX HY)),
    ← Real.sqrt_sq (ucotDist_nonneg HX HY)]
  exact Real.sqrt_le_sqrt hsq

/-- Complementary `CCOT`–`UCOT` bound for `gaussianConeKernel` (`exp(-z^2)`) at `δ = 1 / 2`:
`ccotDist (1 / 2) gaussianConeKernel HX HY ≤ Real.sqrt 2 * ucotDist HX HY`. -/
theorem ccotDist_half_gaussian_le_sqrt_two_mul_ucotDist
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    ccotDist (1 / 2) gaussianConeKernel HX HY ≤ Real.sqrt 2 * ucotDist HX HY := by
  have h1 := ccotDist_le_ucot_of_exp 1 (by norm_num) (1 / 2) (by norm_num)
    isConeKernel_gaussianConeKernel (fun z hz ↦ by
      rw [show z / (2 * (1 / 2 : ℝ)) = z by ring, gaussianConeKernel_def, max_eq_left hz]
      congr 1; ring) HX HY
  have hsq : ccotDist (1 / 2) gaussianConeKernel HX HY ^ 2 ≤
      (Real.sqrt 2 * ucotDist HX HY) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
  rw [← Real.sqrt_sq (ccotDist_nonneg (1 / 2) gaussianConeKernel HX HY),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (ucotDist_nonneg HX HY))]
  exact Real.sqrt_le_sqrt hsq

/-! ### 2. Relationship Between `CCOT_δ` and `CGW_δ` (Section 5.4, Proposition 9 & Theorem 3) -/

/-- Viewing measure networks `NX` and `NY` as measure hypernetworks via `toHypernetwork` always
satisfies `ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ≤ cgwDist δ Ω NX NY`. -/
theorem ccotDist_toHypernetwork_le_cgwDist (δ : ℝ) (Ω : ℝ → ℝ)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ≤ cgwDist δ Ω NX NY := by
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
  · rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω NX.toHypernetwork NY.toHypernetwork),
      ← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]
    refine Real.sqrt_le_sqrt (le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY hne
      fun γ₀ γ₁ hγ ↦ ?_)
    rw [← ccotLoss_toHypernetwork_diag δ Ω NX NY γ₀ γ₁]
    exact ccotDist_sq_le_ccotLoss δ Ω hγ hγ
  · rw [ccotDist_eq_of_not_exists δ Ω NX.toHypernetwork NY.toHypernetwork (fun h ↦ hne h.1),
      cgwDist_eq_of_not_exists δ Ω NX NY hne]
    change 2 * |δ| * Real.sqrt (NX.μ.real univ * NX.μ.real univ +
        NY.μ.real univ * NY.μ.real univ) ≤ _
    rw [← sq, ← sq]

/-- Bochner-integral positivity for bounded measurable positive-semidefinite kernels:
if `Matrix.PosSemidef k`, `|k z w| ≤ M`, `k` is product-measurable, and `Integrable g γ`, then
`0 ≤ ∫ q : Z × Z, k q.1 q.2 * (g q.1 * g q.2) ∂(γ.prod γ)`. -/
theorem integral_posSemidef_mul_nonneg {Z : Type*} [MeasurableSpace Z]
    (γ : Measure Z) [IsFiniteMeasure γ]
    {k : Z → Z → ℝ} (hkm : Measurable fun q : Z × Z ↦ k q.1 q.2)
    {M : ℝ} (hkb : ∀ z w, |k z w| ≤ M) (hk : Matrix.PosSemidef k)
    {g : Z → ℝ} (hg : Integrable g γ) :
    0 ≤ ∫ q : Z × Z, k q.1 q.2 * (g q.1 * g q.2) ∂(γ.prod γ) := by
  rcases eq_or_ne γ 0 with rfl | hγ0; · simp
  have hγpos : 0 < γ univ := pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 hγ0)
  have hγntop : γ univ ≠ ⊤ := measure_ne_top γ univ
  let ρ : Measure Z := (γ univ)⁻¹ • γ
  have hρprob : IsProbabilityMeasure ρ := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hγpos.ne' hγntop]⟩
  have hprod_pos : γ.prod γ = (γ univ * γ univ) • (ρ.prod ρ) := by
    conv_lhs => rw [show γ = (γ univ) • ρ by
      rw [smul_smul, ENNReal.mul_inv_cancel hγpos.ne' hγntop, one_smul]]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hbd_trunc : ∀ (C : ℝ) (_ : 0 ≤ C) (f : Z → ℝ), Measurable f → (∀ z, |f z| ≤ C) →
      0 ≤ ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) := by
    intro C hC f hfm hfb
    have hstep : ∀ N : ℕ, 2 ≤ N → 0 ≤ (N : ℝ) * (M * C ^ 2) + ((N : ℝ) * ((N : ℝ) - 1)) *
        ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) := by
      intro N hN
      let μN : Measure (Fin N → Z) := Measure.pi fun _ ↦ ρ
      have h0 : 0 ≤ ∫ w : Fin N → Z,
          ∑ i : Fin N, ∑ j : Fin N, k (w i) (w j) * (f (w i) * f (w j)) ∂μN := by
        refine integral_nonneg fun w ↦ ?_
        have hvec := (hk.submatrix w).dotProduct_mulVec_nonneg (fun i : Fin N ↦ f (w i))
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at hvec
        exact hvec.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          change f (w i) * (k (w i) (w j) * f (w j)) = _; ring)
      have hterm_m : ∀ i j : Fin N,
          Measurable fun w : Fin N → Z ↦ k (w i) (w j) * (f (w i) * f (w j)) := fun i j ↦
        (hkm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j) :
            Measurable fun w : Fin N → Z ↦ (w i, w j))).fun_mul
          ((hfm.comp (measurable_pi_apply i : Measurable fun w : Fin N → Z ↦ w i)).fun_mul
            (hfm.comp (measurable_pi_apply j : Measurable fun w : Fin N → Z ↦ w j)))
      have hterm_int : ∀ i j : Fin N,
          Integrable (fun w : Fin N → Z ↦ k (w i) (w j) * (f (w i) * f (w j))) μN := fun i j ↦
        (integrable_const (max M 0 * C ^ 2)).mono' (hterm_m i j).aestronglyMeasurable
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul ((hkb (w i) (w j)).trans (le_max_left M 0))
              (by rw [sq]; exact mul_le_mul (hfb (w i)) (hfb (w j)) (abs_nonneg _) hC)
              (by positivity) (le_trans (abs_nonneg _) ((hkb (w i) (w j)).trans (le_max_left M 0))))
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j)] at h0
      simp_rw [integral_finsetSum _ (fun j _ ↦ hterm_int _ j)] at h0
      have hdiag : ∀ i : Fin N,
          ∫ w : Fin N → Z, k (w i) (w i) * (f (w i) * f (w i)) ∂μN ≤ M * C ^ 2 := fun i ↦ by
        simpa [measure_univ] using integral_mono (hterm_int i i) (integrable_const (M * C ^ 2))
          fun w ↦ mul_le_mul (abs_le.1 (hkb (w i) (w i))).2
            (by rw [← sq]; exact sq_le_sq' (abs_le.1 (hfb (w i))).1 (abs_le.1 (hfb (w i))).2)
            (mul_self_nonneg _) (by linarith [abs_nonneg (k (w i) (w i)), hkb (w i) (w i)])
      have hoff : ∀ i j : Fin N, i ≠ j →
          ∫ w : Fin N → Z, k (w i) (w j) * (f (w i) * f (w j)) ∂μN =
            ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) := fun i j hij ↦ by
        let e : (Fin N → Z) → Z × Z := fun w ↦ (w i, w j)
        have he : Measurable e := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hmap : μN.map e = ρ.prod ρ := by
          refine Measure.ext_prod fun {s t} hs ht ↦ ?_
          rw [Measure.prod_prod, Measure.map_apply he (hs.prod ht)]
          have hpre : e ⁻¹' (s ×ˢ t) =
              Set.univ.pi fun l : Fin N ↦ if l = i then s else if l = j then t else univ := by
            ext w; simp only [e, mem_preimage, mem_prod, mem_univ_pi]
            refine ⟨fun ⟨hws, hwt⟩ l ↦ ?_, fun hw ↦ ⟨by simpa using hw i, by
              simpa [hij.symm] using hw j⟩⟩
            by_cases hli : l = i
            · subst hli; simpa
            · by_cases hlj : l = j
              · subst hlj; simp [hij.symm, hwt]
              · simp [hli, hlj]
          rw [hpre, Measure.pi_pi]
          have hfac : ∀ l : Fin N, ρ (if l = i then s else if l = j then t else univ) =
              (if l = i then ρ s else 1) * (if l = j then ρ t else 1) := fun l ↦ by
            by_cases hli : l = i
            · subst hli; simp [hij]
            · by_cases hlj : l = j
              · subst hlj; simp [hij.symm]
              · simp [hli, hlj]
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_eq_left]
        rw [← hmap]
        have hkm_p : Measurable fun q : Z × Z ↦ k q.1 q.2 * (f q.1 * f q.2) :=
          hkm.fun_mul ((hfm.comp measurable_fst).fun_mul (hfm.comp measurable_snd))
        exact (integral_map he.aemeasurable hkm_p.aestronglyMeasurable).symm
      have hrow : ∀ i : Fin N,
          ∑ j : Fin N, ∫ w : Fin N → Z, k (w i) (w j) * (f (w i) * f (w j)) ∂μN ≤
            M * C ^ 2 + ((N : ℝ) - 1) *
              ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        linarith [hdiag i]
      have hsplit : ∑ i : Fin N, ∑ j : Fin N,
            ∫ w : Fin N → Z, k (w i) (w j) * (f (w i) * f (w j)) ∂μN ≤
          (N : ℝ) * (M * C ^ 2) + ((N : ℝ) * ((N : ℝ) - 1)) *
            ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) :=
        (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      exact h0.trans hsplit
    by_contra! hneg
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 + max 1 (-(M * C ^ 2) /
      (∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ))))
    have hN2 : 2 ≤ N := by
      have : (1 : ℝ) < N := lt_of_le_of_lt (by linarith [le_max_left (1 : ℝ) (-(M * C ^ 2) /
        (∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ)))]) hN_gt
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hdiv := div_nonneg (hstep N hN2) hN_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne', mul_assoc, mul_div_cancel_left₀ _ hN_pos.ne']
      at hdiv
    have hgt' : -(M * C ^ 2) / (∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ)) <
        (N : ℝ) - 1 := by
      linarith [le_max_right (1 : ℝ) (-(M * C ^ 2) /
        (∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ)))]
    have hmul : ((N : ℝ) - 1) * ∫ q : Z × Z, k q.1 q.2 * (f q.1 * f q.2) ∂(ρ.prod ρ) <
        -(M * C ^ 2) := by rw [div_lt_iff_of_neg hneg] at hgt'; linarith
    linarith
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg₀_aeρ : g =ᵐ[ρ] g₀ :=
    Measure.smul_absolutelyContinuous.ae_le hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ ρ := (hg.smul_measure (ENNReal.inv_ne_top.2 hγpos.ne')).congr hg₀_aeρ
  let gN : ℕ → Z → ℝ := fun n z ↦ max (-(n : ℝ)) (min (n : ℝ) (g₀ z))
  have hgN_m : ∀ n, Measurable (gN n) := fun n ↦ measurable_const.max (measurable_const.min hg₀_m)
  have htend := tendsto_integral_of_dominated_convergence (fun q ↦ max M 0 * (|g₀ q.1| * |g₀ q.2|))
    (fun n ↦ (hkm.mul (((hgN_m n).comp measurable_fst).mul
      ((hgN_m n).comp measurable_snd))).aestronglyMeasurable)
    ((hg₀_int.abs.mul_prod hg₀_int.abs).const_mul (max M 0))
    (fun n ↦ Eventually.of_forall fun q ↦ by
      change |k q.1 q.2 * (gN n q.1 * gN n q.2)| ≤ _
      rw [abs_mul, abs_mul]
      have hgn : ∀ z, |gN n z| ≤ |g₀ z| := fun z ↦ abs_le.2
        ⟨le_max_of_le_right (le_min ((neg_nonpos.2 (abs_nonneg _)).trans (Nat.cast_nonneg n))
          (neg_abs_le _)),
         max_le ((neg_nonpos.2 (Nat.cast_nonneg n)).trans (abs_nonneg _))
          (min_le_of_right_le (le_abs_self _))⟩
      exact mul_le_mul ((hkb q.1 q.2).trans (le_max_left M 0))
        (mul_le_mul (hgn q.1) (hgn q.2) (abs_nonneg _) (abs_nonneg _)) (by positivity)
        (le_max_right M 0)) (Eventually.of_forall fun q ↦ by
      have hgn_ev : ∀ z, ∀ᶠ n : ℕ in atTop, gN n z = g₀ z := fun z ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |g₀ z|
        refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hle : |g₀ z| ≤ n := hN.le.trans (by exact_mod_cast hn)
        dsimp only [gN]; rw [min_eq_right (abs_le.1 hle).2, max_eq_right (abs_le.1 hle).1]
      exact Filter.Tendsto.const_mul (k q.1 q.2)
        ((tendsto_const_nhds.congr' (by filter_upwards [hgn_ev q.1] with n hn; exact hn.symm)).mul
         (tendsto_const_nhds.congr' (by filter_upwards [hgn_ev q.2] with n hn; exact hn.symm))))
  have hρ_lim : 0 ≤ ∫ q : Z × Z, k q.1 q.2 * (g₀ q.1 * g₀ q.2) ∂(ρ.prod ρ) :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ hbd_trunc n (Nat.cast_nonneg n) (gN n)
      (hgN_m n) fun z ↦ abs_le.2
        ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩)
  have hρ_eq : ∫ q : Z × Z, k q.1 q.2 * (g q.1 * g q.2) ∂(ρ.prod ρ) =
      ∫ q : Z × Z, k q.1 q.2 * (g₀ q.1 * g₀ q.2) ∂(ρ.prod ρ) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg₀_aeρ,
      Measure.quasiMeasurePreserving_snd.ae hg₀_aeρ] with q h1 h2; rw [h1, h2]
  rw [hprod_pos, integral_smul_measure, smul_eq_mul, hρ_eq]
  exact mul_nonneg ENNReal.toReal_nonneg hρ_lim

private lemma cgw_ccot_posSemidef_diff {δ : ℝ} (_ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hk : Matrix.PosSemidef fun z w : NX.Carrier × NY.Carrier ↦
      Ω (|NX.ω (z.1, w.1) - NY.ω (z.2, w.2)| / (2 * δ)))
    {γ₀ γ₁ γ₀' γ₁' : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' NX.μ NY.μ) :
    cgwLoss δ Ω NX NY γ₀ γ₁ + cgwLoss δ Ω NX NY γ₀' γ₁' ≤
      2 * ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀' γ₁' := by
  have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
  have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
  set γ : Measure (NX.Carrier × NY.Carrier) := γ₀ + γ₁ + γ₀' + γ₁'
  have h0 : γ₀ ≪ γ := ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).trans
    (Measure.le_add_right le_rfl) |>.absolutelyContinuous
  have h1 : γ₁ ≪ γ := ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).trans
    (Measure.le_add_right le_rfl) |>.absolutelyContinuous
  have h0' : γ₀' ≪ γ := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
    |>.absolutelyContinuous
  have h1' : γ₁' ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  let Φ := cgwDistortionKernel δ Ω NX NY
  have hΦm : Measurable Φ := measurable_cgwDistortionKernel δ NX NY hΩ
  have hΦnn : ∀ q, 0 ≤ Φ q := fun q ↦ by
    dsimp [Φ]; rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _
  have hΦb : ∀ q, |Φ q| ≤ 1 := fun q ↦ by
    rw [abs_of_nonneg (hΦnn q)]; dsimp [Φ]; rw [cgwDistortionKernel_apply]; exact hΩ.le_one _
  have hint_sq : ∀ (α β : Measure (NX.Carrier × NY.Carrier))
      [IsFiniteMeasure α] [IsFiniteMeasure β],
      Integrable (fun z ↦ Real.sqrt ((α.rnDeriv γ z).toReal * (β.rnDeriv γ z).toReal)) γ :=
    fun α β _ _ ↦
      ((Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2).mono'
        ((Measure.measurable_rnDeriv α γ).ennreal_toReal.mul
          (Measure.measurable_rnDeriv β γ).ennreal_toReal).sqrt.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have ha : (0 : ℝ) ≤ (α.rnDeriv γ z).toReal := ENNReal.toReal_nonneg
          have hb : (0 : ℝ) ≤ (β.rnDeriv γ z).toReal := ENNReal.toReal_nonneg
          have hsq := Real.sq_sqrt (mul_nonneg ha hb)
          have hle : Real.sqrt ((α.rnDeriv γ z).toReal * (β.rnDeriv γ z).toReal) ≤
              ((α.rnDeriv γ z).toReal + (β.rnDeriv γ z).toReal) / 2 := by
            rw [Real.sqrt_mul ha]
            nlinarith [sq_nonneg (Real.sqrt (α.rnDeriv γ z).toReal -
              Real.sqrt (β.rnDeriv γ z).toReal), Real.sq_sqrt ha, Real.sq_sqrt hb]
          simpa [Pi.add_apply] using hle)
  let r : NX.Carrier × NY.Carrier → ℝ :=
    fun z ↦ Real.sqrt ((γ₀.rnDeriv γ z).toReal * (γ₁.rnDeriv γ z).toReal)
  let r' : NX.Carrier × NY.Carrier → ℝ :=
    fun z ↦ Real.sqrt ((γ₀'.rnDeriv γ z).toReal * (γ₁'.rnDeriv γ z).toReal)
  have hmr : Measurable r :=
    ((Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.mul
      (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal).sqrt
  have hmr' : Measurable r' :=
    ((Measure.measurable_rnDeriv γ₀' γ).ennreal_toReal.mul
      (Measure.measurable_rnDeriv γ₁' γ).ennreal_toReal).sqrt
  have hintr : Integrable r γ := hint_sq γ₀ γ₁
  have hintr' : Integrable r' γ := hint_sq γ₀' γ₁'
  have hpos := integral_posSemidef_mul_nonneg γ (k := fun z w ↦ Φ (z, w)) hΦm (fun z w ↦ hΦb (z, w))
    (by simpa [Φ, cgwDistortionKernel_apply] using hk) (hintr.sub hintr')
  have hir_int : ∀ {u v : NX.Carrier × NY.Carrier → ℝ}, Measurable u → Measurable v →
      Integrable u γ → Integrable v γ → Integrable (fun q ↦ Φ q * (u q.1 * v q.2)) (γ.prod γ) :=
    fun {u v} hu hv hiu hiv ↦ (hiu.abs.mul_prod hiv.abs).mono' (hΦm.mul
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hΦb q))
  have hirr := hir_int hmr hmr hintr hintr; have hir'r' := hir_int hmr' hmr' hintr' hintr'
  have hirr' := hir_int hmr hmr' hintr hintr'; have hir'r := hir_int hmr' hmr hintr' hintr
  have hswap_eq : ∫ q, Φ q * (r' q.1 * r q.2) ∂(γ.prod γ) =
      ∫ q, Φ q * (r q.1 * r' q.2) ∂(γ.prod γ) := by
    calc ∫ q, Φ q * (r' q.1 * r q.2) ∂(γ.prod γ)
        = ∫ q, Φ q * (r' q.1 * r q.2) ∂((γ.prod γ).map Prod.swap) := by rw [Measure.prod_swap]
      _ = ∫ q, Φ (q.2, q.1) * (r' q.2 * r q.1) ∂(γ.prod γ) :=
          integral_map measurable_swap.aemeasurable (hΦm.mul
            ((hmr'.comp measurable_fst).mul (hmr.comp measurable_snd))).aestronglyMeasurable
      _ = ∫ q, Φ q * (r q.1 * r' q.2) ∂(γ.prod γ) := by
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          have hsym : Φ (q.2, q.1) = Φ q := by
            have hsym' := hk.isHermitian.apply q.2 q.1
            simpa [Φ, cgwDistortionKernel_apply] using hsym'.symm
          dsimp only; rw [hsym]; ring
  have hdiff_id : ∫ q, Φ q * ((r q.1 - r' q.1) * (r q.2 - r' q.2)) ∂(γ.prod γ) =
      (∫ q, Φ q * (r q.1 * r q.2) ∂(γ.prod γ)) + (∫ q, Φ q * (r' q.1 * r' q.2) ∂(γ.prod γ)) -
        2 * ∫ q, Φ q * (r q.1 * r' q.2) ∂(γ.prod γ) := by
    rw [show ∫ q, Φ q * ((r q.1 - r' q.1) * (r q.2 - r' q.2)) ∂(γ.prod γ) =
        ∫ q, (Φ q * (r q.1 * r q.2) + Φ q * (r' q.1 * r' q.2)) -
          (Φ q * (r q.1 * r' q.2) + Φ q * (r' q.1 * r q.2)) ∂(γ.prod γ) from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
      integral_sub (hirr.fun_add hir'r') (hirr'.fun_add hir'r), integral_add hirr hir'r',
      integral_add hirr' hir'r, hswap_eq]; ring
  have hquad_nonneg : 2 * ∫ q, Φ q * (r q.1 * r' q.2) ∂(γ.prod γ) ≤
      (∫ q, Φ q * (r q.1 * r q.2) ∂(γ.prod γ)) + (∫ q, Φ q * (r' q.1 * r' q.2) ∂(γ.prod γ)) := by
    have hpos' : 0 ≤ ∫ q, Φ q * ((r q.1 - r' q.1) * (r q.2 - r' q.2)) ∂(γ.prod γ) := hpos
    linarith
  have hp_ac : ∀ {α₀ α₁ β₀ β₁ : Measure (NX.Carrier × NY.Carrier)}
      [IsFiniteMeasure α₀] [IsFiniteMeasure α₁] [IsFiniteMeasure β₀] [IsFiniteMeasure β₁]
      (hα0 : α₀ ≪ γ) (hα1 : α₁ ≪ γ) (hβ0 : β₀ ≪ γ) (hβ1 : β₁ ≪ γ),
      prodHellingerPairing Φ α₀ α₁ β₀ β₁ =
        ∫ q, Φ q * (Real.sqrt ((α₀.rnDeriv γ q.1).toReal * (α₁.rnDeriv γ q.1).toReal) *
          Real.sqrt ((β₀.rnDeriv γ q.2).toReal * (β₁.rnDeriv γ q.2).toReal)) ∂(γ.prod γ) :=
    fun hα0 hα1 hβ0 hβ1 ↦ by
      rw [prodHellingerPairing_eq_of_ac hΦm hΦnn hα0 hα1 hβ0 hβ1]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]; ring
  have hp1 : prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ = ∫ q, Φ q * (r q.1 * r q.2) ∂(γ.prod γ) :=
    hp_ac h0 h1 h0 h1
  have hp2 : prodHellingerPairing Φ γ₀' γ₁' γ₀' γ₁' =
      ∫ q, Φ q * (r' q.1 * r' q.2) ∂(γ.prod γ) := hp_ac h0' h1' h0' h1'
  have hp12 : prodHellingerPairing (ccotDistortionKernel δ Ω NX.toHypernetwork NY.toHypernetwork)
      γ₀ γ₁ γ₀' γ₁' = ∫ q, Φ q * (r q.1 * r' q.2) ∂(γ.prod γ) := by
    rw [ccotDistortionKernel_toHypernetwork]; exact hp_ac h0 h1 h0' h1'
  have hccot : ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀' γ₁' =
      4 * δ ^ 2 * (NX.μ.real univ * NX.μ.real univ + NY.μ.real univ * NY.μ.real univ) -
        8 * δ ^ 2 * prodHellingerPairing
          (ccotDistortionKernel δ Ω NX.toHypernetwork NY.toHypernetwork) γ₀ γ₁ γ₀' γ₁' :=
    ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ'
  rw [cgwLoss_eq_prodHellingerPairing δ hΩ hγ, cgwLoss_eq_prodHellingerPairing δ hΩ hγ', hccot]
  change _ ≤ _; rw [hp12, hp1, hp2]
  nlinarith [mul_le_mul_of_nonneg_left hquad_nonneg (by positivity : 0 ≤ 8 * δ ^ 2)]

/-- Loss-level attainment for `CCOT`–`CGW` equivalence under a positive-semidefinite distortion
kernel: when `(z, w) ↦ Ω(|ω_X(z.1, w.1) - ω_Y(z.2, w.2)| / (2 * δ))` is positive semidefinite and
`(γ₀, γ₁), (γ₀', γ₁')` minimize `ccotLoss`, both diagonal `CGW` losses equal `ccotDist ^ 2` and
`cgwDist ^ 2`. -/
theorem ccotLoss_eq_cgwLoss_of_posSemidef {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hk : Matrix.PosSemidef fun z w : NX.Carrier × NY.Carrier ↦
      Ω (|NX.ω (z.1, w.1) - NY.ω (z.2, w.2)| / (2 * δ)))
    {γ₀ γ₁ γ₀' γ₁' : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' NX.μ NY.μ)
    (hopt : ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀' γ₁' =
      ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2) :
    ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 =
        ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ ∧
      ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ =
        ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀' γ₁' γ₀' γ₁' ∧
      ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 = cgwLoss δ Ω NX NY γ₀ γ₁ ∧
      cgwLoss δ Ω NX NY γ₀ γ₁ = cgwLoss δ Ω NX NY γ₀' γ₁' ∧
      cgwLoss δ Ω NX NY γ₀' γ₁' = cgwDist δ Ω NX NY ^ 2 := by
  have hle1 : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 ≤ cgwLoss δ Ω NX NY γ₀ γ₁ := by
    rw [← ccotLoss_toHypernetwork_diag]; exact ccotDist_sq_le_ccotLoss δ Ω hγ hγ
  have hle2 : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 ≤
      cgwLoss δ Ω NX NY γ₀' γ₁' := by
    rw [← ccotLoss_toHypernetwork_diag]; exact ccotDist_sq_le_ccotLoss δ Ω hγ' hγ'
  have hsum := cgw_ccot_posSemidef_diff hδ hΩ NX NY hk hγ hγ'
  have heq1 : cgwLoss δ Ω NX NY γ₀ γ₁ = ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 := by
    linarith
  have heq2 : cgwLoss δ Ω NX NY γ₀' γ₁' = ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 := by
    linarith
  have hcgw_eq : cgwDist δ Ω NX NY ^ 2 = ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 :=
    le_antisymm ((cgwDist_sq_le_cgwLoss δ Ω hγ).trans heq1.le)
      (sq_le_sq' (by linarith [ccotDist_nonneg δ Ω NX.toHypernetwork NY.toHypernetwork,
        cgwDist_nonneg δ Ω NX NY]) (ccotDist_toHypernetwork_le_cgwDist δ Ω NX NY))
  refine ⟨?_, ?_, heq1.symm, heq1.trans heq2.symm, heq2.trans hcgw_eq.symm⟩
  · rw [ccotLoss_toHypernetwork_diag, heq1]
  · rw [ccotLoss_toHypernetwork_diag, ccotLoss_toHypernetwork_diag, heq1, heq2]

/-- `CCOT = CGW` under a positive-semidefinite distortion kernel: when
`(z, w) ↦ Ω(|ω_X(z.1, w.1) - ω_Y(z.2, w.2)| / (2 * δ))` is positive semidefinite,
`ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork = cgwDist δ Ω NX NY` unconditionally. -/
theorem ccotDist_toHypernetwork_eq_cgwDist_of_posSemidef {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hk : Matrix.PosSemidef fun z w : NX.Carrier × NY.Carrier ↦
      Ω (|NX.ω (z.1, w.1) - NY.ω (z.2, w.2)| / (2 * δ))) :
    ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork = cgwDist δ Ω NX NY := by
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
  · refine le_antisymm (ccotDist_toHypernetwork_le_cgwDist δ Ω NX NY) ?_
    rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω NX.toHypernetwork NY.toHypernetwork),
      ← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]
    refine Real.sqrt_le_sqrt (le_ccotDist_sq_of_forall_of_nonempty δ Ω
      NX.toHypernetwork NY.toHypernetwork ⟨hne, hne⟩ fun γ₀ γ₁ γ₀' γ₁' hγ hγ' ↦ ?_)
    have hsum := cgw_ccot_posSemidef_diff hδ hΩ NX NY hk hγ hγ'
    linarith [cgwDist_sq_le_cgwLoss δ Ω hγ, cgwDist_sq_le_cgwLoss δ Ω hγ']
  · rw [ccotDist_eq_of_not_exists δ Ω NX.toHypernetwork NY.toHypernetwork (fun h ↦ hne h.1),
      cgwDist_eq_of_not_exists δ Ω NX NY hne]
    change 2 * |δ| * Real.sqrt (NX.μ.real univ * NX.μ.real univ +
        NY.μ.real univ * NY.μ.real univ) = _
    rw [← sq, ← sq]

end Papers.arxiv_2508_10888
