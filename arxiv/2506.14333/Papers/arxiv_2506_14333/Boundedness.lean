module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.Pullback

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Main `L^q → L^p` Boundedness Theorem for Two-variable Hausdorff-type Operators

Formalization of Minkowski's integral inequality (Eq. (7), `Bdd_Lq_Lp_arXiv.tex:186-190`) and
the main mixed-norm boundedness theorem (Section 2, Theorem 2.4 / Theorem 4,
`Bdd_Lq_Lp_arXiv.tex:174-239`) from A. R. Mirotin, *Boundedness of Hausdorff-type operators with
two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`).

## Main declarations

* `Papers.arxiv_2506_14333.eLpNorm_integral_le_lintegral_eLpNorm`: Bochner Minkowski integral
  inequality for `1 ≤ p < ∞` on products of s-finite measure spaces.
* `Papers.arxiv_2506_14333.ae_integrable_hausdorffOp`,
  `Papers.arxiv_2506_14333.hausdorffOp_ae_congr`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffOp`: `ν`-a.e. slice integrability, `ν'`-a.e.
  congruence, and `L^q(ν') → L^p(ν)` seminorm bounds for `hausdorffOp` across all exponent regimes
  `1 ≤ p ≤ q ≤ ∞`.
* `Papers.arxiv_2506_14333.hausdorffOpCLM`, `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffOpCLM_le`: bundled bounded `ℂ`-linear operator
  `Lp ℂ q ν' →L[ℂ] Lp ℂ p ν` and its operator norm bound.

## Source correspondence

* Section 2, Theorem 2.4 (Theorem 4, `Bdd_Lq_Lp_arXiv.tex:174-239`, Eqs. (7)–(11)):
  `eLpNorm_integral_le_lintegral_eLpNorm`, `ae_integrable_hausdorffOp`, `hausdorffOp_ae_congr`,
  `eLpNorm_hausdorffOp_le`, `memLp_hausdorffOp`, `hausdorffOpCLM`, `coeFn_hausdorffOpCLM`,
  `coeFn_hausdorffOpCLM_of_ae_eq`, `norm_hausdorffOpCLM_le`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal

section MinkowskiIntegral

private lemma eLpNorm_lintegral_enorm_le {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure S} [SFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {F : Ω → S → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫⁻ u, ‖F u x‖ₑ ∂μ) p ν ≤ ∫⁻ u, eLpNorm (fun x ↦ F u x) p ν ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hswap_enorm : AEMeasurable (Function.uncurry fun x u ↦ ‖F u x‖ₑ) (ν.prod μ) :=
    hF.prod_swap.eNorm
  have hint_ae : AEMeasurable (fun x ↦ ∫⁻ u, ‖F u x‖ₑ ∂μ) ν :=
    hswap_enorm.lintegral_prod_right
  calc
    eLpNorm (fun x ↦ ∫⁻ u, ‖F u x‖ₑ ∂μ) p ν
        = (∫⁻ x, (∫⁻ u, ‖F u x‖ₑ ∂μ) ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
          TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hint_ae
    _ ≤ ∫⁻ u, (∫⁻ x, ‖F u x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ∂μ :=
          TauCeti.lintegral_Lp_lintegral_le hswap_enorm hp_real
    _ = ∫⁻ u, eLpNorm (fun x ↦ F u x) p ν ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hF.prodMk_left] with u hu
          exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu).symm

/-- **Bochner Minkowski integral inequality**: for `1 ≤ p < ∞` and a jointly a.e. strongly
measurable family `F : Ω → S → E` on a product of s-finite measure spaces, the `L^p(ν)` seminorm
of `x ↦ ∫ u, F u x ∂μ` is at most `∫⁻ u, eLpNorm (fun x ↦ F u x) p ν ∂μ`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ν : Measure S} [SFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {F : Ω → S → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫ u, F u x ∂μ) p ν ≤ ∫⁻ u, eLpNorm (fun x ↦ F u x) p ν ∂μ := by
  have hint_asm : AEStronglyMeasurable (fun x ↦ ∫ u, F u x ∂μ) ν :=
    hF.prod_swap.integral_prod_right'
  refine (eLpNorm_mono_eNorm hint_asm fun x ↦ ?_).trans
    (eLpNorm_lintegral_enorm_le hp hptop hF)
  simpa only [eNorm_eq_self] using eNorm_integral_le_lintegral_eNorm (fun u ↦ F u x)

end MinkowskiIntegral

section Helpers

private lemma ae_comp_of_ae_eq {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace S'] {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'}
    {m : Ω → ℝ} [SFinite μ] [SFinite ν] (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) {f g : S' → ℂ} (hfg : f =ᵐ[ν'] g) :
    (∀ u, (fun x ↦ f (A u x)) =ᵐ[ν] fun x ↦ g (A u x)) ∧
      (∀ᵐ z ∂μ.prod ν, f (A z.1 z.2) = g (A z.1 z.2)) ∧
      (∀ᵐ x ∂ν, ∀ᵐ u ∂μ, f (A u x) = g (A u x)) := by
  let E' : Set S' := toMeasurable ν' {x' | f x' ≠ g x'}
  have hE'_meas : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hE'_null : ν' E' = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hfg
  let Z : Set (Ω × S) := (Function.uncurry A) ⁻¹' E'
  have hZ_meas : MeasurableSet Z := hA_meas hE'_meas
  have hZ_sec : ∀ u : Ω, ν (Prod.mk u ⁻¹' Z) = 0 := fun u ↦
    hagree.measure_preimage_eq_zero u hE'_null
  have hu_ae : ∀ u : Ω, (fun x ↦ f (A u x)) =ᵐ[ν] fun x ↦ g (A u x) := by
    intro u
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (hZ_sec u))
    exact subset_toMeasurable ν' {x' | f x' ≠ g x'} hx
  have hZ_ae_sec : ∀ u : Ω, ∀ᵐ x ∂ν, (u, x) ∉ Z := fun u ↦
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) (hZ_sec u))
  have hprod_ae : ∀ᵐ z ∂μ.prod ν, z ∉ Z :=
    (Measure.ae_prod_iff_ae_ae hZ_meas.compl).mpr (.of_forall hZ_ae_sec)
  have hcomm_ae : ∀ᵐ x ∂ν, ∀ᵐ u ∂μ, (u, x) ∉ Z :=
    (Measure.ae_ae_comm hZ_meas.compl).mp (.of_forall hZ_ae_sec)
  refine ⟨hu_ae, hprod_ae.mono fun z hz ↦ ?_, hcomm_ae.mono fun x hx ↦ hx.mono fun u hu ↦ ?_⟩
  · by_contra hne
    exact hz (subset_toMeasurable ν' {x' | f x' ≠ g x'} hne)
  · by_contra hne
    exact hu (subset_toMeasurable ν' {x' | f x' ≠ g x'} hne)

private lemma aestronglyMeasurable_prod_hausdorffKernel {Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {Φ : Ω → S → ℂ} {A : Ω → S → S'}
    {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ} [SFinite μ] [SFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) {f : S' → ℂ} (hf_asm : AEStronglyMeasurable f ν') :
    AEStronglyMeasurable (Function.uncurry fun u x ↦ Φ u x * f (A u x)) (μ.prod ν) := by
  let f₀ : S' → ℂ := hf_asm.mk f
  have hf₀_meas : Measurable f₀ := hf_asm.measurable_mk
  have hmeas : Measurable (Function.uncurry fun u x ↦ Φ u x * f₀ (A u x)) :=
    hΦ.mul (hf₀_meas.comp hA_meas)
  have hprod_eq := (ae_comp_of_ae_eq hA_meas hagree hf_asm.ae_eq_mk).2.1
  refine hmeas.aestronglyMeasurable.congr (hprod_eq.mono fun z hz ↦ ?_)
  change Φ z.1 z.2 * f₀ (A z.1 z.2) = Φ z.1 z.2 * f (A z.1 z.2)
  rw [hz]

private lemma aestronglyMeasurable_comp_of_aestronglyMeasurable {Ω S S' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S'] {A : Ω → S → S'}
    {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ}
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    {f : S' → ℂ} (hf_asm : AEStronglyMeasurable f ν') (u : Ω) :
    AEStronglyMeasurable (fun x ↦ f (A u x)) ν := by
  let f₀ : S' → ℂ := hf_asm.mk f
  have hf₀_meas : Measurable f₀ := hf_asm.measurable_mk
  have hE'_null : ν' {x' | f x' ≠ f₀ x'} = 0 := ae_iff.mp hf_asm.ae_eq_mk
  have hNu_null : ν (A u ⁻¹' {x' | f x' ≠ f₀ x'}) = 0 :=
    hagree.measure_preimage_eq_zero u hE'_null
  have hu_ae : (fun x ↦ f (A u x)) =ᵐ[ν] fun x ↦ f₀ (A u x) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hNu_null
  exact (hf₀_meas.comp (hA_meas.comp measurable_prodMk_left)).aestronglyMeasurable.congr
    hu_ae.symm

private lemma lintegral_eLpNorm_hausdorffKernel_le {Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {Φ : Ω → S → ℂ} {A : Ω → S → S'}
    {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ} [SFinite ν]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hptop : p ≠ ∞)
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) {f : S' → ℂ} (hf : MemLp f q ν') :
    ∫⁻ u, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ∂μ ≤
      hausdorffMixedNorm Φ μ ν m p q * eLpNorm f q ν' := by
  have hholder : ENNReal.HolderTriple (p * hausdorffExponentR p q) q p :=
    holderTriple_mul_hausdorffExponentR hp hpq hptop
  have hsec_le : ∀ u : Ω, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ≤
      eLpNorm (Φ u) (p * hausdorffExponentR p q) ν * eLpNorm (fun x ↦ f (A u x)) q ν := by
    intro u
    have hΦu : AEStronglyMeasurable (Φ u) ν :=
      (hΦ.comp measurable_prodMk_left).aestronglyMeasurable
    have hfu : AEStronglyMeasurable (fun x ↦ f (A u x)) ν :=
      aestronglyMeasurable_comp_of_aestronglyMeasurable hA_meas hagree hf.aestronglyMeasurable u
    exact eLpNorm_smul_le_mul_eLpNorm hΦu hfu
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [hausdorffMixedNorm_top_right Φ μ ν m hptop]
    have hle : ∀ u : Ω, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ≤
        eLpNorm (Φ u) p ν * eLpNorm f ∞ ν' := by
      intro u
      have h1 := hsec_le u
      rw [hausdorffExponentR_top, mul_one] at h1
      have h2 := eLpNorm_top_comp_le_of_agreesWeaklyWith hagree u
        (hA_meas.comp measurable_prodMk_left) (f := f)
      exact h1.trans (by gcongr)
    calc
      ∫⁻ u, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ∂μ
          ≤ ∫⁻ u, eLpNorm (Φ u) p ν * eLpNorm f ∞ ν' ∂μ := lintegral_mono hle
      _ = (∫⁻ u, eLpNorm (Φ u) p ν ∂μ) * eLpNorm f ∞ ν' :=
          lintegral_mul_const _ (measurable_eLpNorm_hausdorffKernel hΦ p)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
    rw [hausdorffMixedNorm_of_ne_top Φ μ ν m hq]
    have hle : ∀ u : Ω, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ≤
        (eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
          ENNReal.ofReal (m u ^ (-(1 / q.toReal)))) * eLpNorm f q ν' := by
      intro u
      have h2 := eLpNorm_comp_le_of_agreesWeaklyWith hagree u hq0 hq (f := f)
      exact (hsec_le u).trans (by rw [mul_assoc]; gcongr)
    calc
      ∫⁻ u, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ∂μ
          ≤ ∫⁻ u, (eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
              ENNReal.ofReal (m u ^ (-(1 / q.toReal)))) * eLpNorm f q ν' ∂μ :=
            lintegral_mono hle
      _ = (∫⁻ u, eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
              ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ∂μ) * eLpNorm f q ν' :=
            lintegral_mul_const _ (measurable_hausdorffMixedNorm_integrand hΦ hagree.measurable p q)

private lemma ae_lintegral_enorm_hausdorff_lt_top_of_top {Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {Φ : Ω → S → ℂ} {A : Ω → S → S'}
    {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ} [SFinite μ] [SFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) {f : S' → ℂ} (hf : MemLp f ∞ ν') :
    ∀ᵐ x ∂ν, ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ ≤ hausdorffMixedNorm Φ μ ν m ∞ ∞ * eLpNorm f ∞ ν' := by
  let f₀ : S' → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  have hf_bound : ∀ᵐ x' ∂ν', ‖f x'‖ₑ ≤ eLpNorm f ∞ ν' := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hf₀_bound : ∀ᵐ x' ∂ν', ‖f₀ x'‖ₑ ≤ eLpNorm f ∞ ν' := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hf_bound] with x' hx' hbx
    dsimp only [f₀]
    rwa [← hx']
  let E' : Set S' := {x' | eLpNorm f ∞ ν' < ‖f₀ x'‖ₑ}
  have hE'_meas : MeasurableSet E' := measurableSet_lt measurable_const hf₀_meas.eNorm
  have hE'_null : ν' E' = 0 := by
    simpa only [E', not_le] using ae_iff.mp hf₀_bound
  let Z : Set (Ω × S) := (Function.uncurry A) ⁻¹' E'
  have hZ_meas : MeasurableSet Z := hA_meas hE'_meas
  have hZ_sec : ∀ u : Ω, ∀ᵐ x ∂ν, (u, x) ∉ Z := fun u ↦
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx)
      (hagree.measure_preimage_eq_zero u hE'_null))
  have hcomm_bound : ∀ᵐ x ∂ν, ∀ᵐ u ∂μ, ‖f₀ (A u x)‖ₑ ≤ eLpNorm f ∞ ν' := by
    have hcomm_Z : ∀ᵐ x ∂ν, ∀ᵐ u ∂μ, (u, x) ∉ Z :=
      (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun u x ↦ (u, x) ∉ Z)
        hZ_meas.compl).mp (.of_forall hZ_sec)
    filter_upwards [hcomm_Z] with x hx
    filter_upwards [hx] with u hu
    by_contra! hlt
    exact hu hlt
  have hcomm_eq := (ae_comp_of_ae_eq hA_meas hagree hf.aestronglyMeasurable.ae_eq_mk).2.2
  have hΦ_ess : ∀ᵐ x ∂ν, ∫⁻ u, ‖Φ u x‖ₑ ∂μ ≤ hausdorffMixedNorm Φ μ ν m ∞ ∞ := by
    have h := ae_le_eLpNormEssSup (f := fun x ↦ ∫⁻ u, ‖Φ u x‖ₑ ∂μ) (μ := ν)
    filter_upwards [h] with x hx
    simpa only [hausdorffMixedNorm_top_top, eNorm_eq_self] using hx
  filter_upwards [hΦ_ess, hcomm_eq, hcomm_bound] with x hx_ess hx_eq hx_bd
  calc
    ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ
        = ∫⁻ u, ‖Φ u x‖ₑ * ‖f (A u x)‖ₑ ∂μ := by simp only [eNorm_mul]
    _ = ∫⁻ u, ‖Φ u x‖ₑ * ‖f₀ (A u x)‖ₑ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hx_eq] with u hu
          rw [hu]
    _ ≤ ∫⁻ u, ‖Φ u x‖ₑ * eLpNorm f ∞ ν' ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hx_bd] with u hu
          gcongr
    _ = (∫⁻ u, ‖Φ u x‖ₑ ∂μ) * eLpNorm f ∞ ν' :=
          lintegral_mul_const _ (hΦ.comp measurable_prodMk_right).eNorm
    _ ≤ hausdorffMixedNorm Φ μ ν m ∞ ∞ * eLpNorm f ∞ ν' := by gcongr

end Helpers

section MainTheorem

variable {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {Φ : Ω → S → ℂ} {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'}
  {m : Ω → ℝ}

/-- Slice integrability for `hausdorffOp` across all exponent regimes `1 ≤ p ≤ q ≤ ∞`. -/
theorem ae_integrable_hausdorffOp [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) {f : S' → ℂ} (hf : MemLp f q ν') :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ := by
  have hprod_asm : AEStronglyMeasurable (Function.uncurry fun u x ↦ Φ u x * f (A u x))
      (μ.prod ν) :=
    aestronglyMeasurable_prod_hausdorffKernel hΦ hA_meas hagree hf.aestronglyMeasurable
  have hsec_asm : ∀ᵐ x ∂ν, AEStronglyMeasurable (fun u ↦ Φ u x * f (A u x)) μ :=
    hprod_asm.prod_swap.prodMk_left
  rcases eq_or_ne p ∞ with rfl | hptop
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    have hlt := ae_lintegral_enorm_hausdorff_lt_top_of_top hΦ hA_meas hagree hf
    have hmul_lt : hausdorffMixedNorm Φ μ ν m ∞ ∞ * eLpNorm f ∞ ν' < ⊤ :=
      ENNReal.mul_lt_top hΦ_fin hf.eLpNorm_lt_top
    filter_upwards [hsec_asm, hlt] with x hx_asm hx_le
    exact ⟨hx_asm, hx_le.trans_lt hmul_lt⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hG_norm : eLpNorm (fun x ↦ ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ) p ν ≤
        hausdorffMixedNorm Φ μ ν m p q * eLpNorm f q ν' :=
      (eLpNorm_lintegral_enorm_le hp hptop hprod_asm).trans
        (lintegral_eLpNorm_hausdorffKernel_le hp hpq hptop hΦ hA_meas hagree hf)
    have hG_lt : eLpNorm (fun x ↦ ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ) p ν ≠ ∞ :=
      (hG_norm.trans_lt (ENNReal.mul_lt_top hΦ_fin hf.eLpNorm_lt_top)).ne
    have hlt : ∀ᵐ x ∂ν, ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ < ⊤ :=
      TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hG_lt
    filter_upwards [hsec_asm, hlt] with x hx_asm hx_lt
    exact ⟨hx_asm, hx_lt⟩

/-- Congruence of `hausdorffOp` under `ν'`-a.e. equality of inputs `f =ᵐ[ν'] g`, together with
`ν`-a.e. slice integrability of the `g`-integrand. -/
theorem hausdorffOp_ae_congr [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) {f g : S' → ℂ} (hf : MemLp f q ν')
    (hfg : f =ᵐ[ν'] g) :
    hausdorffOp Φ A μ f =ᵐ[ν] hausdorffOp Φ A μ g ∧
      ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * g (A u x)) μ := by
  have hcomm := (ae_comp_of_ae_eq hA_meas hagree hfg).2.2
  have hint_f := ae_integrable_hausdorffOp hp hpq hΦ hA_meas hagree hΦ_fin hf
  have hcongr : hausdorffOp Φ A μ f =ᵐ[ν] hausdorffOp Φ A μ g := by
    filter_upwards [hcomm] with x hx
    simp only [hausdorffOp_apply, smul_eq_mul]
    refine integral_congr_ae (hx.mono fun u hu ↦ ?_)
    dsimp only
    rw [hu]
  have hint_g : ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * g (A u x)) μ := by
    filter_upwards [hint_f, hcomm] with x hfx hx
    exact hfx.congr (hx.mono fun u hu ↦ by dsimp only; rw [hu])
  exact ⟨hcongr, hint_g⟩

/-- `L^q(ν') → L^p(ν)` seminorm bound for `hausdorffOp` across all exponent regimes
`1 ≤ p ≤ q ≤ ∞`. -/
theorem eLpNorm_hausdorffOp_le [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) {f : S' → ℂ} (hf : MemLp f q ν') :
    eLpNorm (hausdorffOp Φ A μ f) p ν ≤ hausdorffMixedNorm Φ μ ν m p q * eLpNorm f q ν' := by
  have hprod_asm : AEStronglyMeasurable (Function.uncurry fun u x ↦ Φ u x * f (A u x))
      (μ.prod ν) :=
    aestronglyMeasurable_prod_hausdorffKernel hΦ hA_meas hagree hf.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hptop
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    have hout_asm0 : AEStronglyMeasurable (fun x ↦ ∫ u, Φ u x * f (A u x) ∂μ) ν :=
      hprod_asm.prod_swap.integral_prod_right'
    have hout_asm : AEStronglyMeasurable (hausdorffOp Φ A μ f) ν := by
      simpa only [hausdorffOp_def, smul_eq_mul] using hout_asm0
    rw [eLpNorm_exponent_top hout_asm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_lintegral_enorm_hausdorff_lt_top_of_top hΦ hA_meas hagree hf] with x hx
    calc
      ‖hausdorffOp Φ A μ f x‖ₑ = ‖∫ u, Φ u x * f (A u x) ∂μ‖ₑ := by
            simp only [hausdorffOp_apply, smul_eq_mul]
      _ ≤ ∫⁻ u, ‖Φ u x * f (A u x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ hausdorffMixedNorm Φ μ ν m ∞ ∞ * eLpNorm f ∞ ν' := hx
  · calc
      eLpNorm (hausdorffOp Φ A μ f) p ν
          = eLpNorm (fun x ↦ ∫ u, Φ u x * f (A u x) ∂μ) p ν := by
            simp only [hausdorffOp_def, smul_eq_mul]
      _ ≤ ∫⁻ u, eLpNorm (fun x ↦ Φ u x * f (A u x)) p ν ∂μ :=
            eLpNorm_integral_le_lintegral_eLpNorm hp hptop hprod_asm
      _ ≤ hausdorffMixedNorm Φ μ ν m p q * eLpNorm f q ν' :=
            lintegral_eLpNorm_hausdorffKernel_le hp hpq hptop hΦ hA_meas hagree hf

/-- `MemLp` preservation for `hausdorffOp` from `L^q(ν')` to `L^p(ν)` across all exponent regimes
`1 ≤ p ≤ q ≤ ∞`. -/
theorem memLp_hausdorffOp [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) {f : S' → ℂ} (hf : MemLp f q ν') :
    MemLp (hausdorffOp Φ A μ f) p ν :=
  (eLpNorm_hausdorffOp_le hp hpq hΦ hA_meas hagree hΦ_fin hf).trans_lt
    (ENNReal.mul_lt_top hΦ_fin hf.eLpNorm_lt_top)

private noncomputable def hausdorffOpLM [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) :
    Lp ℂ q ν' →ₗ[ℂ] Lp ℂ p ν where
  toFun f := (memLp_hausdorffOp hp hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f)).toLp
    (hausdorffOp Φ A μ f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have hcongr := (hausdorffOp_ae_congr hp hpq hΦ hA_meas hagree hΦ_fin
      (Lp.memLp (f + g)) (Lp.coeFn_add f g)).1
    have hint_f := ae_integrable_hausdorffOp hp hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f)
    have hint_g := ae_integrable_hausdorffOp hp hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp g)
    filter_upwards [hcongr, hint_f, hint_g] with x hx hfx hgx
    rw [hx, Pi.add_apply]
    exact hausdorffOp_add hfx hgx
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have hcongr := (hausdorffOp_ae_congr hp hpq hΦ hA_meas hagree hΦ_fin
      (Lp.memLp (c • f)) (Lp.coeFn_smul c f)).1
    filter_upwards [hcongr] with x hx
    rw [hx, Pi.smul_apply]
    exact hausdorffOp_const_smul Φ A μ c f x

/-- Bundled bounded `ℂ`-linear Hausdorff-type operator `Lp ℂ q ν' →L[ℂ] Lp ℂ p ν` for a jointly
measurable kernel `Φ` of finite mixed norm and a jointly measurable weakly agreeing family `A`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOpCLM [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) :
    Lp ℂ q ν' →L[ℂ] Lp ℂ p ν :=
  LinearMap.mkContinuous (hausdorffOpLM Fact.out hpq hΦ hA_meas hagree hΦ_fin)
    (hausdorffMixedNorm Φ μ ν m p q).toReal fun f ↦ by
      have hmem := memLp_hausdorffOp Fact.out hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f)
      change ‖hmem.toLp (hausdorffOp Φ A μ f)‖ ≤ (hausdorffMixedNorm Φ μ ν m p q).toReal * ‖f‖
      rw [Lp.norm_toLp _ hmem, Lp.norm_def,
        ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top hΦ_fin.ne (Lp.eLpNorm_ne_top f)) ?_
      exact eLpNorm_hausdorffOp_le Fact.out hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f)

/-- Almost-everywhere representative of `hausdorffOpCLM`. -/
theorem coeFn_hausdorffOpCLM [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) (f : Lp ℂ q ν') :
    hausdorffOpCLM hpq hΦ hA_meas hagree hΦ_fin f =ᵐ[ν] hausdorffOp Φ A μ f :=
  MemLp.coeFn_toLp (memLp_hausdorffOp Fact.out hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f))

/-- Almost-everywhere representative of `hausdorffOpCLM` evaluated against any `ν'`-a.e. equal
function `g : S' → ℂ`. -/
theorem coeFn_hausdorffOpCLM_of_ae_eq [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) {f : Lp ℂ q ν'} {g : S' → ℂ}
    (hfg : (f : S' → ℂ) =ᵐ[ν'] g) :
    hausdorffOpCLM hpq hΦ hA_meas hagree hΦ_fin f =ᵐ[ν] hausdorffOp Φ A μ g :=
  (coeFn_hausdorffOpCLM hpq hΦ hA_meas hagree hΦ_fin f).trans
    (hausdorffOp_ae_congr Fact.out hpq hΦ hA_meas hagree hΦ_fin (Lp.memLp f) hfg).1

/-- Operator norm bound for `hausdorffOpCLM`. -/
theorem norm_hausdorffOpCLM_le [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν m p q < ⊤) :
    ‖hausdorffOpCLM hpq hΦ hA_meas hagree hΦ_fin‖ ≤ (hausdorffMixedNorm Φ μ ν m p q).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end MainTheorem

end Papers.arxiv_2506_14333
