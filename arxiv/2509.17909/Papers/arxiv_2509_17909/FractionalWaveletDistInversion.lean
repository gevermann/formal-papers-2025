module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalWaveletInversion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Distributional FRWT Continuity, Kernel Pairing, and Inversion (Theorems 4.3–4.4)

This module formalizes Theorems 4.3 and Repaired Theorem 4.4 of Section 4.1
(*Continuity theorems for the FRWT of distributions*) of Snježana Maksimović, *Asymptotic
results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`) under standard Lean axioms, together with the repairs documented in
`README.md#formalization-notes`.

## Main declarations

* **Dual embeddings & projections (Theorem 4.3)**: `toChirpLizorkin`, `toChirpLizorkinWeak`,
  `toChirpLizorkinCLM`, `schwartzToChirpLizorkinDual`, `schwartzToYDual`, `schwartzToYPlusDual`.
* **Distributional FRWT analysis & dual continuity (`\eqref{anpair}`)**: `frwtFullDist`,
  `frwtFullDistStrongCLM`, `frwtFullDistWeakCLM`, `frwtFullDist_lizorkin`, `frwtDist`,
  `frwtDistStrongCLM`, `frwtDistWeakCLM`, `frwtDist_lizorkin`.
* **Kernel-pairing coincidence**: `frwtFullKernelSchwartz`, `frwtFullKernelDist`,
  `apply_frwtFullKernelTransposeCLM`, `frwtFullDist_apply_eq_integral_frwtFullKernelDist`,
  `apply_frwtKernelTransposeCLM`, `frwtDist_apply_eq_integral_frwtKernelDist`.
* **Synthesis adjoints & distributional synthesis (`\eqref{sypair}`)**: `frwtFullAdjointCLM`,
  `frwtAdjointCLM`, `integral_frwtFullSynthSchwartzCLM_mul`,
  `integral_frwtHalfSynthRepairedCLM_mul`, `integral_frwtSynthSchwartzCLM_mul`,
  `frwtFullSynthDist`, `frwtHalfSynthRepairedDist`, `frwtSynthDist`.
* **Repaired Theorem 4.4**: `frwtFullKernelTransposeLizorkinCLM_frwtFullAdjointCLM`,
  `frwtFull_dist_inversion`, `frwtFull_dist_inversion_tempered`,
  `frwtFull_dist_inversion_normalized`, `frwtKernelTransposeLizorkinCLM_frwtAdjointCLM`,
  `frwt_dist_inversion_of_even_fourierNorm`, `frwt_dist_inversion_of_even_fourierNorm_tempered`,
  `frwt_dist_inversion_of_even_fourierNorm_normalized`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.1 (`\eqref{anpair}`, `\eqref{sypair}`, Theorem 4.3, Theorem 4.4 `\label{ivw}`,
  lines 382–405).

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2509_17909/Errata.lean`, and
`Papers/arxiv_2509_17909/ErrataWavelet.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform LineDeriv NNReal Pointwise RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Auxiliary dual embeddings and projections (Theorem 4.3) -/

/-- Canonical linear restriction `𝓢'(ℝ, ℂ) →ₗ[ℂ] ChirpLizorkinDual α`. -/
def toChirpLizorkin (α : ℝ) : 𝓢'(ℝ, ℂ) →ₗ[ℂ] ChirpLizorkinDual α where
  toFun f :=
    { toFun := fun φ ↦ f (φ : 𝓢(ℝ, ℂ))
      map_add' := fun φ₁ φ₂ ↦ f.map_add φ₁.1 φ₂.1
      map_smul' := fun c φ ↦ f.map_smul c φ.1
      cont := f.continuous.comp continuous_subtype_val }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toChirpLizorkin_apply (α : ℝ) (f : 𝓢'(ℝ, ℂ)) (φ : chirpLizorkinSubmodule α) :
    toChirpLizorkin α f φ = f (φ : 𝓢(ℝ, ℂ)) := by rfl

/-- Weak*-continuous restriction `𝓢'(ℝ, ℂ) →L[ℂ] (chirpLizorkinSubmodule α →SLₚₜ[RingHom.id ℂ] ℂ)`.
-/
def toChirpLizorkinWeak (α : ℝ) :
    𝓢'(ℝ, ℂ) →L[ℂ] (chirpLizorkinSubmodule α →SLₚₜ[RingHom.id ℂ] ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (chirpLizorkinSubmodule α).subtypeL

@[simp]
theorem toChirpLizorkinWeak_apply (α : ℝ) (f : 𝓢'(ℝ, ℂ)) (φ : chirpLizorkinSubmodule α) :
    toChirpLizorkinWeak α f φ = f (φ : 𝓢(ℝ, ℂ)) := by rfl

/-- Strong-dual continuous linear restriction `StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] ChirpLizorkinDual α`.
-/
def toChirpLizorkinCLM (α : ℝ) : StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] ChirpLizorkinDual α :=
  ContinuousLinearMap.precomp ℂ (chirpLizorkinSubmodule α).subtypeL

@[simp]
theorem toChirpLizorkinCLM_apply (α : ℝ) (f : StrongDual ℂ 𝓢(ℝ, ℂ))
    (φ : chirpLizorkinSubmodule α) :
    toChirpLizorkinCLM α f φ = f (φ : 𝓢(ℝ, ℂ)) := by rfl

private theorem integrable_inv_one_add_sq_prod' :
    Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) volume := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq

private theorem schwartz1D_l1_seminorm_bound (f : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖f t‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f) *
        ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (integrable_inv_one_add_sq.const_mul _) (.of_forall fun t ↦ ?_)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have h0 : ‖f t‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := by simpa using f.le_seminorm' ℂ 0 0 t
  have h2 : |t| ^ 2 * ‖f t‖ ≤ SchwartzMap.seminorm ℂ 2 0 f := by
    simpa using f.le_seminorm' ℂ 2 0 t
  have hmul : (1 + t ^ 2) * ‖f t‖ ≤
      SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f := by
    rw [add_mul, one_mul, ← sq_abs t]
    exact add_le_add h0 h2
  calc ‖f t‖ = ((1 + t ^ 2) * ‖f t‖) * (1 + t ^ 2)⁻¹ := by field_simp [hpos.ne']
    _ ≤ (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f) * (1 + t ^ 2)⁻¹ := by
        gcongr

private theorem schwartz2D_pointwise_bound (F : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    ‖F p‖ ≤ 2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) *
      ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
  rcases p with ⟨x, ξ⟩
  have hwt : 0 < (1 + x ^ 2) * (1 + ξ ^ 2) := by positivity
  have hx_n : |x| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hxi_n : |ξ| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hx2 : x ^ 2 ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_n 2
  have hxi2 : ξ ^ 2 ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ 2 := by
    rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg ξ) hxi_n 2
  have hsq : (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) := by
    have hu : 0 ≤ (‖((x, ξ) : ℝ × ℝ)‖ ^ 2 - 1) ^ 2 := sq_nonneg _
    have hu4 : ‖((x, ξ) : ℝ × ℝ)‖ ^ 4 = (‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 := by ring
    nlinarith
  have hwt_n : (1 + x ^ 2) * (1 + ξ ^ 2) ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) :=
    calc (1 + x ^ 2) * (1 + ξ ^ 2)
        ≤ (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) := by gcongr
      _ = (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 := by ring
      _ ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) := hsq
  have h0 : ‖F (x, ξ)‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := by
    simpa [norm_iteratedFDeriv_zero] using F.le_seminorm ℂ 0 0 (x, ξ)
  have h4 : ‖((x, ξ) : ℝ × ℝ)‖ ^ 4 * ‖F (x, ξ)‖ ≤ SchwartzMap.seminorm ℂ 4 0 F := by
    simpa [norm_iteratedFDeriv_zero] using F.le_seminorm ℂ 4 0 (x, ξ)
  have hmul : (1 + x ^ 2) * (1 + ξ ^ 2) * ‖F (x, ξ)‖ ≤
      2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) :=
    calc (1 + x ^ 2) * (1 + ξ ^ 2) * ‖F (x, ξ)‖
        ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) * ‖F (x, ξ)‖ := by gcongr
      _ = 2 * (‖F (x, ξ)‖ + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4 * ‖F (x, ξ)‖) := by ring
      _ ≤ 2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) := by gcongr
  calc ‖F (x, ξ)‖
      = ((1 + x ^ 2) * (1 + ξ ^ 2) * ‖F (x, ξ)‖) * ((1 + x ^ 2) * (1 + ξ ^ 2))⁻¹ := by
        field_simp [hwt.ne']
    _ ≤ 2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) *
          ((1 + x ^ 2) * (1 + ξ ^ 2))⁻¹ := by gcongr
    _ = 2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) *
          ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) := by rw [mul_inv]

private theorem schwartz2D_integrable (F : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (F : ℝ × ℝ → ℂ) volume :=
  (integrable_inv_one_add_sq_prod'.const_mul _).mono' F.continuous.aestronglyMeasurable
    (.of_forall (schwartz2D_pointwise_bound F))

private theorem schwartz2D_l1_seminorm_bound (F : 𝓢(ℝ × ℝ, ℂ)) :
    ∫ p : ℝ × ℝ, ‖F p‖ ≤
      2 * (SchwartzMap.seminorm ℂ 0 0 F + SchwartzMap.seminorm ℂ 4 0 F) *
        ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (integrable_inv_one_add_sq_prod'.const_mul _) (.of_forall (schwartz2D_pointwise_bound F))

private theorem isVonNBounded_seminorm_zero_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set 𝓢(E, ℂ)} (hS : Bornology.IsVonNBounded ℂ S) :
    ∃ M : ℝ, 0 < M ∧ ∀ φ ∈ S, SchwartzMap.seminorm ℂ 0 0 φ ≤ M := by
  let U : Set 𝓢(E, ℂ) := (SchwartzMap.seminorm ℂ 0 0).ball 0 1
  have hU : U ∈ 𝓝 (0 : 𝓢(E, ℂ)) := by
    have hcont : Continuous ⇑(SchwartzMap.seminorm ℂ 0 0 : Seminorm ℂ 𝓢(E, ℂ)) :=
      (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, 0)
    have hmem : {φ : 𝓢(E, ℂ) | SchwartzMap.seminorm ℂ 0 0 φ < 1} ∈ 𝓝 (0 : 𝓢(E, ℂ)) :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simp)
    exact Filter.mem_of_superset hmem fun φ hφ ↦ by simpa [U, Seminorm.mem_ball_zero] using hφ
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp ((Bornology.isVonNBounded_iff S).mp hS U hU)
  let M : ℝ := max 1 r
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM_pos, fun φ hφ ↦ ?_⟩
  have hsub : S ⊆ (M : ℂ) • U := hr (M : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le]; exact le_max_right _ _)
  obtain ⟨ψ, hψ, hψ_eq⟩ := hsub hφ
  have hψ_lt : SchwartzMap.seminorm ℂ 0 0 ψ < 1 := by simpa [U, Seminorm.mem_ball_zero] using hψ
  rw [← hψ_eq, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 0) ψ]

private def schwartzToStrongDual1D : 𝓢(ℝ, ℂ) →L[ℂ] StrongDual ℂ 𝓢(ℝ, ℂ) :=
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] StrongDual ℂ 𝓢(ℝ, ℂ) :=
    { toFun := fun f ↦ (SchwartzMap.integralCLM ℂ (volume : Measure ℝ)).comp
        (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ).flip f)
      map_add' := fun f₁ f₂ ↦ by ext φ; simp [ContinuousLinearMap.comp_apply, map_add]
      map_smul' := fun c f ↦ by ext φ; simp [ContinuousLinearMap.comp_apply, map_smul] }
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero, (ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
    rintro ⟨S, V⟩ ⟨hS, hV⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨M, hM_pos, hM⟩ := isVonNBounded_seminorm_zero_bound hS
    let I₁ : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
    have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
    let δ : ℝ := ε / (M * I₁ + 1)
    have hδ_pos : 0 < δ := by positivity
    let q : Seminorm ℂ 𝓢(ℝ, ℂ) := SchwartzMap.seminorm ℂ 0 0 + SchwartzMap.seminorm ℂ 2 0
    have hq_cont : Continuous ⇑q :=
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, 0)).add
        ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (2, 0))
    have hnhds : {f : 𝓢(ℝ, ℂ) | q f < δ} ∈ 𝓝 (0 : 𝓢(ℝ, ℂ)) :=
      (isOpen_lt hq_cont continuous_const).mem_nhds (by simpa [q] using hδ_pos)
    refine Filter.mem_of_superset hnhds fun f hf φ hφ ↦ hε ?_
    rw [Metric.mem_ball, dist_zero_right]
    change ‖∫ t : ℝ, φ t * f t‖ < ε
    have hbd : ‖∫ t : ℝ, φ t * f t‖ ≤ M * (q f * I₁) :=
      calc ‖∫ t : ℝ, φ t * f t‖
          ≤ ∫ t : ℝ, ‖φ t * f t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, M * ‖f t‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((f.integrable (μ := volume)).norm.const_mul M) (.of_forall fun t ↦ ?_)
            have hφt : ‖φ t‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
              simpa using φ.le_seminorm' ℂ 0 0 t
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hφt.trans (hM φ hφ)) (norm_nonneg _)
        _ = M * ∫ t : ℝ, ‖f t‖ := integral_const_mul _ _
        _ ≤ M * (q f * I₁) := mul_le_mul_of_nonneg_left (schwartz1D_l1_seminorm_bound f) hM_pos.le
    have hq_lt : q f < δ := hf
    have hq0 : 0 ≤ q f := apply_nonneg q f
    calc ‖∫ t : ℝ, φ t * f t‖ ≤ (M * I₁) * q f := by linarith
      _ ≤ (M * I₁ + 1) * q f := by gcongr; linarith
      _ < (M * I₁ + 1) * δ := by gcongr
      _ = ε := by dsimp [δ]; field_simp [(by positivity : M * I₁ + 1 ≠ 0)]
  { toLinearMap := L, cont := hcont }

private theorem schwartz2D_mul_integrable (Φ F : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ Φ p * F p) volume := by
  have hbd : ∀ p : ℝ × ℝ, ‖Φ p * F p‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ * ‖F p‖ := fun p ↦ by
    have hΦp : ‖Φ p‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ := by
      simpa [norm_iteratedFDeriv_zero] using Φ.le_seminorm ℂ 0 0 p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hΦp (norm_nonneg _)
  exact ((schwartz2D_integrable F).norm.const_mul _).mono'
    (Φ.continuous.mul F.continuous).aestronglyMeasurable (.of_forall hbd)

private def schwartzToStrongDual2D : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] StrongDual ℂ 𝓢(ℝ × ℝ, ℂ) :=
  let L : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] StrongDual ℂ 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := fun F ↦
        let T : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun Φ ↦ ∫ p : ℝ × ℝ, Φ p * F p
            map_add' := fun Φ₁ Φ₂ ↦ by
              change ∫ p : ℝ × ℝ, (Φ₁ p + Φ₂ p) * F p =
                (∫ p : ℝ × ℝ, Φ₁ p * F p) + ∫ p : ℝ × ℝ, Φ₂ p * F p
              simp_rw [add_mul]
              exact integral_add (schwartz2D_mul_integrable Φ₁ F)
                (schwartz2D_mul_integrable Φ₂ F)
            map_smul' := fun c Φ ↦ by
              change ∫ p : ℝ × ℝ, (c * Φ p) * F p = c * ∫ p : ℝ × ℝ, Φ p * F p
              simp_rw [mul_assoc]
              exact integral_const_mul c _ }
        have hTcont : Continuous T := by
          refine continuous_of_continuousAt_zero T ?_
          rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
          intro ε hε
          let C : ℝ := ∫ p : ℝ × ℝ, ‖F p‖
          have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
          let δ : ℝ := ε / (C + 1)
          have hδ : 0 < δ := by positivity
          have hq : Continuous ⇑(SchwartzMap.seminorm ℂ 0 0 : Seminorm ℂ 𝓢(ℝ × ℝ, ℂ)) :=
            (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).continuous_seminorm (0, 0)
          refine Filter.mem_of_superset
            ((isOpen_lt hq continuous_const).mem_nhds (by simpa using hδ)) fun Φ hΦ ↦ ?_
          change dist (T Φ) 0 < ε; rw [dist_zero_right]
          have hbd : ‖T Φ‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ * C := by
            change ‖∫ p : ℝ × ℝ, Φ p * F p‖ ≤ _
            calc ‖∫ p : ℝ × ℝ, Φ p * F p‖
                ≤ ∫ p : ℝ × ℝ, ‖Φ p * F p‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ p : ℝ × ℝ, SchwartzMap.seminorm ℂ 0 0 Φ * ‖F p‖ := by
                  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                    ((schwartz2D_integrable F).norm.const_mul _) (.of_forall fun p ↦ ?_)
                  have hΦp : ‖Φ p‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ := by
                    simpa [norm_iteratedFDeriv_zero] using Φ.le_seminorm ℂ 0 0 p
                  dsimp only; rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right hΦp (norm_nonneg _)
              _ = SchwartzMap.seminorm ℂ 0 0 Φ * C := integral_const_mul _ _
          have hΦ_lt : SchwartzMap.seminorm ℂ 0 0 Φ < δ := hΦ
          have hΦ0 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 Φ := apply_nonneg _ _
          calc ‖T Φ‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ * C := hbd
            _ ≤ SchwartzMap.seminorm ℂ 0 0 Φ * (C + 1) := by gcongr; linarith
            _ < δ * (C + 1) := by gcongr
            _ = ε := by dsimp [δ]; field_simp [(by positivity : C + 1 ≠ 0)]
        { toLinearMap := T, cont := hTcont }
      map_add' := fun F₁ F₂ ↦ by
        ext Φ
        change ∫ p : ℝ × ℝ, Φ p * (F₁ p + F₂ p) =
          (∫ p : ℝ × ℝ, Φ p * F₁ p) + ∫ p : ℝ × ℝ, Φ p * F₂ p
        simp_rw [mul_add]
        exact integral_add (schwartz2D_mul_integrable Φ F₁) (schwartz2D_mul_integrable Φ F₂)
      map_smul' := fun c F ↦ by
        ext Φ
        change ∫ p : ℝ × ℝ, Φ p * (c * F p) = c * ∫ p : ℝ × ℝ, Φ p * F p
        simp_rw [mul_left_comm (Φ _) c (F _)]
        exact integral_const_mul c _ }
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero, (ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
    rintro ⟨S, V⟩ ⟨hS, hV⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨M, hM_pos, hM⟩ := isVonNBounded_seminorm_zero_bound hS
    let I₂ : ℝ := ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹
    have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
    let δ : ℝ := ε / (2 * M * I₂ + 1)
    have hδ_pos : 0 < δ := by positivity
    let q : Seminorm ℂ 𝓢(ℝ × ℝ, ℂ) :=
      SchwartzMap.seminorm ℂ 0 0 + SchwartzMap.seminorm ℂ 4 0
    have hq_cont : Continuous ⇑q :=
      ((schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).continuous_seminorm (0, 0)).add
        ((schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).continuous_seminorm (4, 0))
    have hnhds : {F : 𝓢(ℝ × ℝ, ℂ) | q F < δ} ∈ 𝓝 (0 : 𝓢(ℝ × ℝ, ℂ)) :=
      (isOpen_lt hq_cont continuous_const).mem_nhds (by simpa [q] using hδ_pos)
    refine Filter.mem_of_superset hnhds fun F hF Φ hΦ ↦ hε ?_
    rw [Metric.mem_ball, dist_zero_right]
    change ‖∫ p : ℝ × ℝ, Φ p * F p‖ < ε
    have hbd : ‖∫ p : ℝ × ℝ, Φ p * F p‖ ≤ M * (2 * q F * I₂) :=
      calc ‖∫ p : ℝ × ℝ, Φ p * F p‖
          ≤ ∫ p : ℝ × ℝ, ‖Φ p * F p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × ℝ, M * ‖F p‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((schwartz2D_integrable F).norm.const_mul M) (.of_forall fun p ↦ ?_)
            have hΦp : ‖Φ p‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ := by
              simpa [norm_iteratedFDeriv_zero] using Φ.le_seminorm ℂ 0 0 p
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hΦp.trans (hM Φ hΦ)) (norm_nonneg _)
        _ = M * ∫ p : ℝ × ℝ, ‖F p‖ := integral_const_mul _ _
        _ ≤ M * (2 * q F * I₂) :=
            mul_le_mul_of_nonneg_left (schwartz2D_l1_seminorm_bound F) hM_pos.le
    have hq_lt : q F < δ := hF
    have hq0 : 0 ≤ q F := apply_nonneg q F
    calc ‖∫ p : ℝ × ℝ, Φ p * F p‖ ≤ (2 * M * I₂) * q F := by linarith
      _ ≤ (2 * M * I₂ + 1) * q F := by gcongr; linarith
      _ < (2 * M * I₂ + 1) * δ := by gcongr
      _ = ε := by dsimp [δ]; field_simp [(by positivity : 2 * M * I₂ + 1 ≠ 0)]
  { toLinearMap := L, cont := hcont }

/-- Continuous linear embedding `𝓢(ℝ, ℂ) →L[ℂ] ChirpLizorkinDual α`. -/
def schwartzToChirpLizorkinDual (α : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] ChirpLizorkinDual α :=
  (toChirpLizorkinCLM α).comp schwartzToStrongDual1D

@[simp]
theorem schwartzToChirpLizorkinDual_apply (α : ℝ) (f : 𝓢(ℝ, ℂ))
    (φ : chirpLizorkinSubmodule α) :
    schwartzToChirpLizorkinDual α f φ = ∫ t : ℝ, f t * (φ : 𝓢(ℝ, ℂ)) t := by
  change ∫ t : ℝ, (φ : 𝓢(ℝ, ℂ)) t * f t = _
  refine integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)

/-- Continuous linear embedding `𝓢(ℝ × ℝ, ℂ) →L[ℂ] SchwartzYDual`. -/
def schwartzToYDual : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] SchwartzYDual :=
  (ContinuousLinearMap.precomp ℂ schwartzYSubmodule.subtypeL).comp schwartzToStrongDual2D

@[simp]
theorem schwartzToYDual_apply (F : 𝓢(ℝ × ℝ, ℂ)) (Φ : schwartzYSubmodule) :
    schwartzToYDual F Φ = ∫ p : ℝ × ℝ, F p * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  change ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F p = _
  refine integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)

/-- Continuous linear embedding `𝓢(ℝ × ℝ, ℂ) →L[ℂ] SchwartzYPlusDual`. -/
def schwartzToYPlusDual : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] SchwartzYPlusDual :=
  (ContinuousLinearMap.precomp ℂ schwartzYPlusSubmodule.subtypeL).comp schwartzToStrongDual2D

@[simp]
theorem schwartzToYPlusDual_apply (F : 𝓢(ℝ × ℝ, ℂ)) (Φ : schwartzYPlusSubmodule) :
    schwartzToYPlusDual F Φ = ∫ p : ℝ × ℝ, F p * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  change ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F p = _
  refine integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)

/-! ### 2. Distributional FRWT analysis and dual continuity (`\eqref{anpair}`, Theorem 4.3) -/

/-- Repaired full-plane distributional FRWT `W_g^α f ∈ SchwartzYDual` defined via `\eqref{anpair}`:
`⟨W_g^α f, Φ⟩ = ⟨f, frwtFullKernelTransposeCLM α hsin g Φ⟩`. -/
def frwtFullDist (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) :
    SchwartzYDual :=
  (f : 𝓢(ℝ, ℂ) →L[ℂ] ℂ).comp (frwtFullKernelTransposeCLM α hsin g)

theorem frwtFullDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) :
    frwtFullDist α hsin g f = (f : 𝓢(ℝ, ℂ) →L[ℂ] ℂ).comp (frwtFullKernelTransposeCLM α hsin g) :=
  by rfl

@[simp]
theorem frwtFullDist_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (Φ : schwartzYSubmodule) :
    frwtFullDist α hsin g f Φ = f (frwtFullKernelTransposeCLM α hsin g Φ) := by rfl

/-- **Theorem 4.3 (weak* evaluation continuity, full plane)**: `f ↦ ⟨frwtFullDist α hsin g f, Φ⟩`
is continuous on `𝓢'(ℝ, ℂ)` for every `Φ : schwartzYSubmodule`. -/
theorem continuous_frwtFullDist_eval (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYSubmodule) :
    Continuous (fun f : 𝓢'(ℝ, ℂ) ↦ frwtFullDist α hsin g f Φ) := by
  simpa only [frwtFullDist_apply] using
    continuous_eval_const (frwtFullKernelTransposeCLM α hsin g Φ)

/-- **Theorem 4.3 (strong-dual continuity, full plane)**: continuous linear map
`StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] SchwartzYDual`. -/
def frwtFullDistStrongCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] SchwartzYDual :=
  ContinuousLinearMap.precomp ℂ (frwtFullKernelTransposeCLM α hsin g)

@[simp]
theorem frwtFullDistStrongCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : StrongDual ℂ 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule) :
    frwtFullDistStrongCLM α hsin g f Φ = f (frwtFullKernelTransposeCLM α hsin g Φ) := by rfl

/-- **Theorem 4.3 (weak* continuity, full plane)**: continuous linear map
`𝓢'(ℝ, ℂ) →L[ℂ] (schwartzYSubmodule →SLₚₜ[RingHom.id ℂ] ℂ)`. -/
def frwtFullDistWeakCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    𝓢'(ℝ, ℂ) →L[ℂ] (schwartzYSubmodule →SLₚₜ[RingHom.id ℂ] ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (frwtFullKernelTransposeCLM α hsin g)

@[simp]
theorem frwtFullDistWeakCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (Φ : schwartzYSubmodule) :
    frwtFullDistWeakCLM α hsin g f Φ = frwtFullDist α hsin g f Φ := by rfl

/-- **Theorem 4.3 (Lizorkin dual continuity, full plane)**: continuous linear extension of
`W_g^α` to `ChirpLizorkinDual (-α) →L[ℂ] SchwartzYDual` when
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtFullDist_lizorkin (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    ChirpLizorkinDual (-α) →L[ℂ] SchwartzYDual :=
  ContinuousLinearMap.precomp ℂ (frwtFullKernelTransposeLizorkinCLM α hsin hg)

@[simp]
theorem frwtFullDist_lizorkin_apply (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : ChirpLizorkinDual (-α))
    (Φ : schwartzYSubmodule) :
    frwtFullDist_lizorkin α hsin hg f Φ = f (frwtFullKernelTransposeLizorkinCLM α hsin hg Φ) := by
  rfl

@[simp]
theorem frwtFullDist_lizorkin_toChirpLizorkin (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢'(ℝ, ℂ)) :
    frwtFullDist_lizorkin α hsin hg (toChirpLizorkin (-α) f) = frwtFullDist α hsin g f := by
  ext Φ; simp

/-- Repaired half-plane distributional FRWT `W_g^α f ∈ SchwartzYPlusDual` defined via
`\eqref{anpair}`: `⟨W_g^α f, Φ⟩ = ⟨f, frwtKernelTransposeCLM α hsin g Φ⟩`. -/
def frwtDist (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) :
    SchwartzYPlusDual :=
  (f : 𝓢(ℝ, ℂ) →L[ℂ] ℂ).comp (frwtKernelTransposeCLM α hsin g)

theorem frwtDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) :
    frwtDist α hsin g f = (f : 𝓢(ℝ, ℂ) →L[ℂ] ℂ).comp (frwtKernelTransposeCLM α hsin g) := by rfl

@[simp]
theorem frwtDist_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) :
    frwtDist α hsin g f Φ = f (frwtKernelTransposeCLM α hsin g Φ) := by rfl

theorem frwtDist_eq_frwtFullDist (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) :
    frwtDist α hsin g f Φ = frwtFullDist α hsin g f (schwartzYPlusToYCLM Φ) := by
  rw [frwtDist_apply, frwtKernelTransposeCLM_def, ContinuousLinearMap.comp_apply,
    frwtFullDist_apply]

/-- **Theorem 4.3 (weak* evaluation continuity, half plane)**: `f ↦ ⟨frwtDist α hsin g f, Φ⟩`
is continuous on `𝓢'(ℝ, ℂ)` for every `Φ : schwartzYPlusSubmodule`. -/
theorem continuous_frwtDist_eval (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) :
    Continuous (fun f : 𝓢'(ℝ, ℂ) ↦ frwtDist α hsin g f Φ) := by
  simpa only [frwtDist_apply] using continuous_eval_const (frwtKernelTransposeCLM α hsin g Φ)

/-- **Theorem 4.3 (strong-dual continuity, half plane)**: continuous linear map
`StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] SchwartzYPlusDual`. -/
def frwtDistStrongCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] SchwartzYPlusDual :=
  ContinuousLinearMap.precomp ℂ (frwtKernelTransposeCLM α hsin g)

@[simp]
theorem frwtDistStrongCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : StrongDual ℂ 𝓢(ℝ, ℂ)) (Φ : schwartzYPlusSubmodule) :
    frwtDistStrongCLM α hsin g f Φ = f (frwtKernelTransposeCLM α hsin g Φ) := by rfl

/-- **Theorem 4.3 (weak* continuity, half plane)**: continuous linear map
`𝓢'(ℝ, ℂ) →L[ℂ] (schwartzYPlusSubmodule →SLₚₜ[RingHom.id ℂ] ℂ)`. -/
def frwtDistWeakCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    𝓢'(ℝ, ℂ) →L[ℂ] (schwartzYPlusSubmodule →SLₚₜ[RingHom.id ℂ] ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (frwtKernelTransposeCLM α hsin g)

@[simp]
theorem frwtDistWeakCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) :
    frwtDistWeakCLM α hsin g f Φ = frwtDist α hsin g f Φ := by rfl

/-- **Theorem 4.3 (Lizorkin dual continuity, half plane)**: continuous linear extension of
half-plane `W_g^α` to `ChirpLizorkinDual (-α) →L[ℂ] SchwartzYPlusDual` when
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtDist_lizorkin (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    ChirpLizorkinDual (-α) →L[ℂ] SchwartzYPlusDual :=
  ContinuousLinearMap.precomp ℂ (frwtKernelTransposeLizorkinCLM α hsin hg)

@[simp]
theorem frwtDist_lizorkin_apply (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : ChirpLizorkinDual (-α))
    (Φ : schwartzYPlusSubmodule) :
    frwtDist_lizorkin α hsin hg f Φ = f (frwtKernelTransposeLizorkinCLM α hsin hg Φ) := by rfl

@[simp]
theorem frwtDist_lizorkin_toChirpLizorkin (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢'(ℝ, ℂ)) :
    frwtDist_lizorkin α hsin hg (toChirpLizorkin (-α) f) = frwtDist α hsin g f := by ext Φ; simp

/-! ### 3. Kernel-pairing coincidence (`frwtFullKernelDist`, `frwtKernelDist`) -/

/-- Full-plane fractional wavelet test Schwartz function
`t ↦ |ξ|^{-1/2} * conj(g((t - x) / ξ)) * exp(i cot(α) (t² - x²) / 2)` in `𝓢(ℝ, ℂ)`
(defined to be `0` at `ξ = 0`, for `Real.sin α ≠ 0`). -/
def frwtFullKernelSchwartz (α : ℝ) (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    𝓢(ℝ, ℂ) :=
  if hξ : ξ = 0 then 0
  else
    ((((Real.sqrt |ξ|)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) x) •
      chirpCLM (frftCot α)
        (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ) (conjSchwartz g)))

theorem frwtFullKernelSchwartz_zero_snd (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    frwtFullKernelSchwartz α hsin g x 0 = 0 := by
  simp [frwtFullKernelSchwartz]

theorem frwtFullKernelSchwartz_apply_of_ne_zero (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (t : ℝ) :
    frwtFullKernelSchwartz α hsin g x ξ t =
      (((Real.sqrt |ξ|)⁻¹ : ℝ) : ℂ) * star (g ((t - x) / ξ)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) x := by
  simp only [frwtFullKernelSchwartz, hξ, ↓reduceDIte, smul_apply, smul_eq_mul, chirpCLM_apply,
    SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
  rw [div_eq_inv_mul]; ring

theorem frwtFullKernelSchwartz_eq_frwtKernelSchwartz_of_pos (α : ℝ) (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtFullKernelSchwartz α hsin g x ξ = frwtKernelSchwartz α g x ξ := by
  ext t
  rw [frwtFullKernelSchwartz_apply_of_ne_zero α hsin g x hξ.ne' t,
    frwtKernelSchwartz_apply_of_pos α g x hξ t, abs_of_pos hξ]

/-- Full-plane kernel-pairing distributional FRWT
`W_g^α f (x, ξ) = ⟨f(t), |ξ|^{-1/2} conj(g((t - x)/ξ)) e^{i c₁ (t² - x²)/2}⟩` on `f : 𝓢'(ℝ, ℂ)`.
-/
def frwtFullKernelDist (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (x ξ : ℝ) : ℂ :=
  f (frwtFullKernelSchwartz α hsin g x ξ)

theorem frwtFullKernelDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (x ξ : ℝ) :
    frwtFullKernelDist α hsin g f x ξ = f (frwtFullKernelSchwartz α hsin g x ξ) := by rfl

theorem frwtFullKernelDist_eq_frwtKernelDist_of_pos (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtFullKernelDist α hsin g f x ξ = frwtKernelDist α g f x ξ := by
  rw [frwtFullKernelDist_def, frwtKernelDist_def,
    frwtFullKernelSchwartz_eq_frwtKernelSchwartz_of_pos α hsin g x hξ]

theorem frwtFullKernelDist_coe_schwartz (α : ℝ) (hsin : Real.sin α ≠ 0) (g f : 𝓢(ℝ, ℂ))
    (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    frwtFullKernelDist α hsin g (f : 𝓢'(ℝ, ℂ)) x ξ = frwtFullFun α g f x ξ := by
  rw [frwtFullKernelDist_def, SchwartzMap.coe_apply, frwtFullFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, frwtFullKernelSchwartz_apply_of_ne_zero α hsin g x hξ t, Complex.ofReal_inv]
  ring

private theorem continuousOn_compSubConst_inv_dilate (h : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      if hξ : p.2 = 0 then (0 : 𝓢(ℝ, ℂ))
      else SchwartzMap.compSubConstCLM ℂ p.1 (dilateCLM p.2⁻¹ (inv_ne_zero hξ) h)) ySpace := by
  let F : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    if hξ : p.2 = 0 then 0
    else SchwartzMap.compSubConstCLM ℂ p.1 (dilateCLM p.2⁻¹ (inv_ne_zero hξ) h)
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {p : ℝ × ℝ | p.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  rw [hy_open.continuousOn_iff]
  intro ⟨x₀, ξ₀⟩ hξ₀_mem
  have hξ₀ : ξ₀ ≠ 0 := (mem_ySpace_iff (x₀, ξ₀)).mp hξ₀_mem
  rw [ContinuousAt, (schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ (F (x₀, ξ₀))]
  rintro ⟨k, n⟩ ε hε
  let δ₁ : ℝ := min 1 (|ξ₀| / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min one_pos (half_pos (abs_pos.mpr hξ₀))
  let M : ℝ := 2 ^ (k + 1) * (2 / |ξ₀|) ^ n *
    ((|x₀| + 1) ^ (k + 1) * SchwartzMap.seminorm ℂ 0 n h +
      (|ξ₀| + 1) ^ (k + 1) * SchwartzMap.seminorm ℂ (k + 1) n h)
  have hM_nonneg : 0 ≤ M := by positivity
  let R : ℝ := max 1 (4 * (M + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₁ : Set (ℝ × ℝ) := Metric.closedBall (x₀, ξ₀) δ₁
  have hball_bd (p : ℝ × ℝ) (hp : p ∈ K₁) :
      p.2 ≠ 0 ∧ |p.1| ≤ |x₀| + 1 ∧ |p.2| ≤ |ξ₀| + 1 ∧ |p.2|⁻¹ ≤ 2 / |ξ₀| := by
    have hd := Metric.mem_closedBall.mp hp
    have hd1 : |p.1 - x₀| ≤ 1 := by
      simpa [Real.dist_eq] using
        (le_max_left (dist p.1 x₀) (dist p.2 ξ₀)).trans (hd.trans (min_le_left _ _))
    have hd2 : |p.2 - ξ₀| ≤ |ξ₀| / 2 := by
      simpa [Real.dist_eq] using
        (le_max_right (dist p.1 x₀) (dist p.2 ξ₀)).trans (hd.trans (min_le_right _ _))
    have hd2_1 : |p.2 - ξ₀| ≤ 1 := by
      simpa [Real.dist_eq] using
        (le_max_right (dist p.1 x₀) (dist p.2 ξ₀)).trans (hd.trans (min_le_left _ _))
    have hlo : |ξ₀| / 2 ≤ |p.2| := by linarith [abs_sub_abs_le_abs_sub ξ₀ p.2, abs_sub_comm ξ₀ p.2]
    have hp2_ne : p.2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlo; linarith [abs_pos.mpr hξ₀]
    refine ⟨hp2_ne, by linarith [abs_sub_abs_le_abs_sub p.1 x₀],
      by linarith [abs_sub_abs_le_abs_sub p.2 ξ₀], ?_⟩
    rw [← one_div, div_le_iff₀ (abs_pos.mpr hp2_ne)]
    calc 1 = (2 / |ξ₀|) * (|ξ₀| / 2) := by field_simp [abs_ne_zero.mpr hξ₀]
      _ ≤ (2 / |ξ₀|) * |p.2| := by gcongr
  let G : (ℝ × ℝ) × ℝ → ℂ := fun qt ↦
    (((qt.1.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (h : ℝ → ℂ) ((qt.2 - qt.1.1) / qt.1.2)
  have hG_cont : ContinuousOn G (K₁ ×ˢ Icc (-R) R) := by
    intro ⟨q, t⟩ hqt
    have hq2 : q.2 ≠ 0 := (hball_bd q hqt.1).1
    have hc_fst : ContinuousAt (fun r : (ℝ × ℝ) × ℝ ↦ r.1) (q, t) := continuousAt_fst
    have hinv_at : ContinuousAt (fun r : (ℝ × ℝ) × ℝ ↦ r.1.2⁻¹) (q, t) :=
      (continuousAt_snd.comp hc_fst).inv₀ hq2
    have hdiv_at : ContinuousAt (fun r : (ℝ × ℝ) × ℝ ↦ (r.2 - r.1.1) / r.1.2) (q, t) :=
      (continuousAt_snd.sub (continuousAt_fst.comp hc_fst)).div
        (continuousAt_snd.comp hc_fst) hq2
    have hc1 : ContinuousAt (fun r : (ℝ × ℝ) × ℝ ↦ (((r.1.2⁻¹ : ℝ) : ℂ) ^ n)) (q, t) :=
      (Complex.continuous_ofReal.continuousAt.comp hinv_at).pow n
    have hc2 : ContinuousAt
        (fun r : (ℝ × ℝ) × ℝ ↦ iteratedDeriv n (h : ℝ → ℂ) ((r.2 - r.1.1) / r.1.2)) (q, t) :=
      ((h.smooth n).continuous_iteratedDeriv' n).continuousAt.comp hdiv_at
    exact (hc1.mul hc2).continuousWithinAt
  have hG_uc : UniformContinuousOn G (K₁ ×ˢ Icc (-R) R) :=
    ((isCompact_closedBall (x₀, ξ₀) δ₁).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hG_cont
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hG_uc
    (ε / (2 * (1 + R) ^ k)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (x₀, ξ₀) (lt_min hδ₁_pos hδ₂_pos)] with q hq
  have hq1 : q ∈ K₁ := Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hq2 : dist q (x₀, ξ₀) < δ₂ := lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _)
  obtain ⟨hq_ne, _, _, _⟩ := hball_bd q hq1
  have hF_deriv (p : ℝ × ℝ) {hp : p.2 ≠ 0} (t : ℝ) :
      iteratedDeriv n (F p : ℝ → ℂ) t = G (p, t) := by
    have hfun : (F p : ℝ → ℂ) = fun s : ℝ ↦ (fun y : ℝ ↦ h (p.2⁻¹ * y)) (s - p.1) := by
      ext s; simp [F, hp, SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply]
    have hsh := congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ h (p.2⁻¹ * y)) p.1) t
    have hdc := congrFun (iteratedDeriv_comp_const_smul (n := n) (h.smooth n) p.2⁻¹) (t - p.1)
    rw [hfun, hsh, hdc, Complex.real_smul, Complex.ofReal_pow, ← div_eq_inv_mul]
  have htail (p : ℝ × ℝ) (hp : p.2 ≠ 0) (hpm : p ∈ K₁) {t : ℝ} (ht : R < |t|) :
      |t| ^ k * ‖iteratedDeriv n (F p : ℝ → ℂ) t‖ ≤ ε / 4 := by
    obtain ⟨_, hx, hxi, hinv⟩ := hball_bd p hpm
    have heq_t : t = p.1 + p.2 * ((t - p.1) / p.2) := by field_simp [hp]; ring
    have htri : |t| ≤ |p.1| + |p.2| * |(t - p.1) / p.2| := by
      calc |t| = |p.1 + p.2 * ((t - p.1) / p.2)| := congrArg abs heq_t
        _ ≤ |p.1| + |p.2 * ((t - p.1) / p.2)| := abs_add_le _ _
        _ = |p.1| + |p.2| * |(t - p.1) / p.2| := by rw [abs_mul]
    have hpow_t : |t| ^ (k + 1) ≤
        2 ^ (k + 1) * (|p.1| ^ (k + 1) + |p.2| ^ (k + 1) * |(t - p.1) / p.2| ^ (k + 1)) := by
      have hm : |p.1| + |p.2| * |(t - p.1) / p.2| ≤
          2 * max |p.1| (|p.2| * |(t - p.1) / p.2|) := by
        linarith [le_max_left |p.1| (|p.2| * |(t - p.1) / p.2|),
          le_max_right |p.1| (|p.2| * |(t - p.1) / p.2|)]
      have hle := ((pow_le_pow_left₀ (abs_nonneg t) htri (k + 1)).trans
        (pow_le_pow_left₀ (by positivity) hm (k + 1))).trans_eq (mul_pow _ _ _)
      rcases le_total |p.1| (|p.2| * |(t - p.1) / p.2|) with h | h
      · rw [max_eq_right h, mul_pow] at hle
        exact hle.trans (by gcongr; linarith [pow_nonneg (abs_nonneg p.1) (k + 1)])
      · rw [max_eq_left h] at hle
        have h0 : 0 ≤ |p.2| ^ (k + 1) * |(t - p.1) / p.2| ^ (k + 1) := by positivity
        exact hle.trans (by gcongr; linarith)
    have hnorm_G : ‖iteratedDeriv n (F p : ℝ → ℂ) t‖ =
        |p.2|⁻¹ ^ n * ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖ := by
      rw [hF_deriv p (hp := hp) t]
      simp [G, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hh0 : ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖ ≤ SchwartzMap.seminorm ℂ 0 n h := by
      simpa using h.le_seminorm' ℂ 0 n ((t - p.1) / p.2)
    have hhk : |(t - p.1) / p.2| ^ (k + 1) * ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖ ≤
        SchwartzMap.seminorm ℂ (k + 1) n h :=
      h.le_seminorm' ℂ (k + 1) n ((t - p.1) / p.2)
    have hk1_bd : |t| ^ (k + 1) * ‖iteratedDeriv n (F p : ℝ → ℂ) t‖ ≤ M := by
      rw [hnorm_G]
      calc |t| ^ (k + 1) * (|p.2|⁻¹ ^ n * ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖)
          ≤ 2 ^ (k + 1) * (|p.1| ^ (k + 1) + |p.2| ^ (k + 1) * |(t - p.1) / p.2| ^ (k + 1)) *
              (|p.2|⁻¹ ^ n * ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖) := by gcongr
        _ = 2 ^ (k + 1) * |p.2|⁻¹ ^ n *
              (|p.1| ^ (k + 1) * ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖ +
                |p.2| ^ (k + 1) * (|(t - p.1) / p.2| ^ (k + 1) *
                  ‖iteratedDeriv n (h : ℝ → ℂ) ((t - p.1) / p.2)‖)) := by ring
        _ ≤ 2 ^ (k + 1) * (2 / |ξ₀|) ^ n *
              ((|x₀| + 1) ^ (k + 1) * SchwartzMap.seminorm ℂ 0 n h +
                (|ξ₀| + 1) ^ (k + 1) * SchwartzMap.seminorm ℂ (k + 1) n h) := by gcongr
        _ = M := rfl
    have ht_pos : 0 < |t| := lt_trans hR_pos ht
    have hMR : M / R ≤ ε / 4 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      have h4R : 4 * (M + 1) / ε ≤ R := le_max_right _ _
      have := (div_le_iff₀ hε).mp h4R
      linarith
    calc |t| ^ k * ‖iteratedDeriv n (F p : ℝ → ℂ) t‖
        = (|t| ^ (k + 1) * ‖iteratedDeriv n (F p : ℝ → ℂ) t‖) / |t| := by
          rw [pow_succ]; field_simp [ht_pos.ne']
      _ ≤ M / R := by gcongr
      _ ≤ ε / 4 := hMR
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine (SchwartzMap.seminorm_le_bound' ℂ k n (F q - F (x₀, ξ₀)) (half_pos hε).le
      fun t ↦ ?_).trans_lt (half_lt_self hε)
  have hsub_d : iteratedDeriv n (⇑(F q - F (x₀, ξ₀))) t =
      iteratedDeriv n (F q : ℝ → ℂ) t - iteratedDeriv n (F (x₀, ξ₀) : ℝ → ℂ) t := by
    change iteratedDeriv n ((F q : ℝ → ℂ) - (F (x₀, ξ₀) : ℝ → ℂ)) t = _
    exact iteratedDeriv_sub ((F q).smooth n).contDiffAt ((F (x₀, ξ₀)).smooth n).contDiffAt
  rw [hsub_d]
  by_cases ht : |t| ≤ R
  · have ht_mem : t ∈ Icc (-R) R := abs_le.mp ht
    have hd_pair : dist (q, t) ((x₀, ξ₀), t) < δ₂ := by simpa [Prod.dist_eq] using hq2
    have hG_lt := hδ₂ (q, t) ⟨hq1, ht_mem⟩ ((x₀, ξ₀), t)
      ⟨Metric.mem_closedBall_self hδ₁_pos.le, ht_mem⟩ hd_pair
    rw [dist_eq_norm, ← hF_deriv q (hp := hq_ne) t, ← hF_deriv (x₀, ξ₀) (hp := hξ₀) t] at hG_lt
    have htk : |t| ^ k ≤ (1 + R) ^ k := pow_le_pow_left₀ (abs_nonneg t) (by linarith) k
    calc |t| ^ k * ‖iteratedDeriv n (F q : ℝ → ℂ) t - iteratedDeriv n (F (x₀, ξ₀) : ℝ → ℂ) t‖
        ≤ (1 + R) ^ k * (ε / (2 * (1 + R) ^ k)) := by gcongr
      _ = ε / 2 := by field_simp [(by positivity : (1 + R) ^ k ≠ 0)]
  · have hlt : R < |t| := lt_of_not_ge ht
    have h1 := htail q hq_ne hq1 hlt
    have h2 := htail (x₀, ξ₀) hξ₀ (Metric.mem_closedBall_self hδ₁_pos.le) hlt
    calc |t| ^ k * ‖iteratedDeriv n (F q : ℝ → ℂ) t - iteratedDeriv n (F (x₀, ξ₀) : ℝ → ℂ) t‖
        ≤ |t| ^ k *
            (‖iteratedDeriv n (F q : ℝ → ℂ) t‖ + ‖iteratedDeriv n (F (x₀, ξ₀) : ℝ → ℂ) t‖) := by
          gcongr; exact norm_sub_le _ _
      _ = |t| ^ k * ‖iteratedDeriv n (F q : ℝ → ℂ) t‖ +
            |t| ^ k * ‖iteratedDeriv n (F (x₀, ξ₀) : ℝ → ℂ) t‖ := by ring
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
      _ = ε / 2 := by ring

private theorem continuousOn_frwtFullKernelSchwartz (α : ℝ) (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frwtFullKernelSchwartz α hsin g p.1 p.2) ySpace := by
  let S : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    ((((Real.sqrt |p.2|)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) p.1) •
      chirpCLM (frftCot α)
        (if hξ : p.2 = 0 then 0
          else SchwartzMap.compSubConstCLM ℂ p.1
            (dilateCLM p.2⁻¹ (inv_ne_zero hξ) (conjSchwartz g)))
  have hS : ContinuousOn S ySpace := by
    have hc_sc : ContinuousOn (fun p : ℝ × ℝ ↦
        (((Real.sqrt |p.2|)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) p.1) ySpace := by
      intro p hp
      have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp hp
      have hs : Real.sqrt |p.2| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hp0)).ne'
      have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (((Real.sqrt |q.2|)⁻¹ : ℝ) : ℂ)) p :=
        Complex.continuous_ofReal.continuousAt.comp
          ((continuous_abs.comp continuous_snd).sqrt.continuousAt.inv₀ hs)
      have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ chirpFun (-frftCot α) q.1) p :=
        ((hasTemperateGrowth_chirpFun (-frftCot α)).1.continuous.comp continuous_fst).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hc_ch : ContinuousOn (fun p : ℝ × ℝ ↦ chirpCLM (frftCot α)
        (if hξ : p.2 = 0 then (0 : 𝓢(ℝ, ℂ))
          else SchwartzMap.compSubConstCLM ℂ p.1
            (dilateCLM p.2⁻¹ (inv_ne_zero hξ) (conjSchwartz g)))) ySpace :=
      (chirpCLM (frftCot α)).continuous.comp_continuousOn
        (continuousOn_compSubConst_inv_dilate (conjSchwartz g))
    exact hc_sc.smul hc_ch
  refine hS.congr fun p hp ↦ ?_
  have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp hp
  simp [S, frwtFullKernelSchwartz, hp0]

/-- **Kernel-pairing coincidence (full plane)**: for `Real.sin α ≠ 0`, `f : 𝓢'(ℝ, ℂ)`,
`g : 𝓢(ℝ, ℂ)`, and `Φ : schwartzYSubmodule`, `p ↦ frwtFullKernelDist α hsin g f p.1 p.2 * Φ p`
is integrable and equals `f (frwtFullKernelTransposeCLM α hsin g Φ)`. -/
theorem apply_frwtFullKernelTransposeCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (Φ : schwartzYSubmodule) :
    Integrable (fun p : ℝ × ℝ ↦ frwtFullKernelDist α hsin g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p)
        volume ∧
      f (frwtFullKernelTransposeCLM α hsin g Φ) =
        ∫ p : ℝ × ℝ, frwtFullKernelDist α hsin g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  let Ψ : ℝ × ℝ → 𝓢(ℝ, ℂ) :=
    fun p ↦ (Φ : 𝓢(ℝ × ℝ, ℂ)) p • frwtFullKernelSchwartz α hsin g p.1 p.2
  let W : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    if hξ : p.2 = 0 then 0
    else ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) p.1) •
      SchwartzMap.compSubConstCLM ℂ p.1 (dilateCLM p.2⁻¹ (inv_ne_zero hξ) (conjSchwartz g))
  have hΨ_eq (p : ℝ × ℝ) : Ψ p = chirpCLM (frftCot α) (W p) := by
    by_cases hp : p.2 = 0
    · simp [Ψ, W, hp, frwtFullKernelSchwartz_zero_snd]
    · simp only [Ψ, W, frwtFullKernelSchwartz, hp, ↓reduceDIte, map_smul, ← mul_smul]
      congr 1; ring
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {p : ℝ × ℝ | p.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hΨ_cont : ContinuousOn Ψ ySpace :=
    (Φ : 𝓢(ℝ × ℝ, ℂ)).continuous.continuousOn.smul (continuousOn_frwtFullKernelSchwartz α hsin g)
  have hΨ_zero : ∀ p : ℝ × ℝ, p ∉ ySpace → Ψ p = 0 := fun p hp ↦ by
    have hp0 : p.2 = 0 := by by_contra hne; exact hp ((mem_ySpace_iff p).mpr hne)
    simp [Ψ, hp0, frwtFullKernelSchwartz_zero_snd]
  have hW_deriv (p : ℝ × ℝ) (m : ℕ) (t : ℝ) :
      iteratedDeriv m (W p : ℝ → ℂ) t =
        if p.2 ≠ 0 then
          (chirpMultYCLM (-frftCot α) (rpowMulYCLM (2 : ℝ) Φ) : 𝓢(ℝ × ℝ, ℂ)) p *
            (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            (((p.2⁻¹ : ℝ) : ℂ) ^ m) *
            iteratedDeriv m (conjSchwartz g : ℝ → ℂ) ((t - p.1) / p.2)
        else 0 := by
    by_cases hp : p.2 = 0
    · simp [W, hp]
    · have hfun : (W p : ℝ → ℂ) = fun s : ℝ ↦
          ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) p.1) *
            (fun y : ℝ ↦ conjSchwartz g (p.2⁻¹ * y)) (s - p.1) := by
        ext s; simp [W, hp, smul_apply, smul_eq_mul, SchwartzMap.compSubConstCLM_apply,
          dilateCLM_apply, dilateFun_apply]
      have hsh := congrFun
        (iteratedDeriv_comp_sub_const m (fun y : ℝ ↦ conjSchwartz g (p.2⁻¹ * y)) p.1) t
      have hdc := congrFun
        (iteratedDeriv_comp_const_smul (n := m) ((conjSchwartz g).smooth m) p.2⁻¹) (t - p.1)
      rw [hfun, iteratedDeriv_const_mul_field, hsh, hdc, Complex.real_smul, ← div_eq_inv_mul]
      simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, chirpMultYCLM_apply_coe,
        rpowMulYCLM_apply_coe, Real.rpow_two, sq_abs, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_pow]
      have hp2 : ((p.2 : ℂ) ^ 2) * ((p.2 : ℂ) ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp))
      calc ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * (Real.sqrt |p.2| : ℂ)⁻¹ * chirpFun (-frftCot α) p.1) *
            ((p.2 : ℂ)⁻¹ ^ m * iteratedDeriv m (conjSchwartz g : ℝ → ℂ) ((t - p.1) / p.2))
          = ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * ((Real.sqrt |p.2| : ℂ)⁻¹ *
              (((p.2 : ℂ) ^ 2) * ((p.2 : ℂ) ^ 2)⁻¹)) * chirpFun (-frftCot α) p.1) *
              ((p.2 : ℂ)⁻¹ ^ m * iteratedDeriv m (conjSchwartz g : ℝ → ℂ) ((t - p.1) / p.2)) := by
              rw [hp2, mul_one]
        _ = _ := by ring
  have hW_sem_bd (k' n' : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ,
      SchwartzMap.seminorm ℂ k' n' (W p) ≤ B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    obtain ⟨I, C, hC0, hC⟩ := waveletFullSynthIntegrand_bound (conjSchwartz g) k' n'
    let Φ₁ : schwartzYSubmodule := chirpMultYCLM (-frftCot α) (rpowMulYCLM (2 : ℝ) Φ)
    let B : ℝ := C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ₁ : 𝓢(ℝ × ℝ, ℂ)))
    refine ⟨B, by positivity, fun p ↦ ?_⟩
    refine SchwartzMap.seminorm_le_bound' ℂ k' n' (W p) (by positivity) fun t ↦ ?_
    rw [hW_deriv p n' t]; exact hC Φ₁ t p
  have hΨ_int : ∀ k n : ℕ, Integrable (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Ψ p))
      volume := by
    intro k n
    let q_kn : Seminorm ℂ 𝓢(ℝ, ℂ) :=
      (schwartzSeminormFamily ℂ ℝ ℂ (k, n)).comp (chirpCLM (frftCot α)).toLinearMap
    have hq_cont : Continuous ⇑q_kn :=
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp
        (chirpCLM (frftCot α)).continuous
    obtain ⟨J, C₀, _, hC₀⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q_kn hq_cont
    choose BJ hBJ0 hBJ using fun m : ℕ × ℕ ↦ hW_sem_bd m.1 m.2
    let B : ℝ := (C₀ : ℝ) * ∑ m ∈ J, BJ m
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Ψ p))
        volume := by
      have hind : (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Ψ p)) =
          ySpace.indicator (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Ψ p)) := by
        ext p; by_cases hp : p ∈ ySpace <;> simp [hp, hΨ_zero]
      rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Ψ p)) ySpace :=
        ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp_continuousOn hΨ_cont
      exact hcont.aestronglyMeasurable hy_open.measurableSet
    refine (integrable_inv_one_add_sq_prod'.const_mul B).mono' hmeas (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), hΨ_eq p]
    have h1 : SchwartzMap.seminorm ℂ k n (chirpCLM (frftCot α) (W p)) ≤
        (C₀ : ℝ) * (J.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (W p) := by
      simpa only [q_kn, Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
        NNReal.smul_def, smul_eq_mul, SchwartzMap.schwartzSeminormFamily_apply] using
        Seminorm.le_def.mp hC₀ (W p)
    have hsup : (J.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (W p) ≤
        ∑ m ∈ J, BJ m * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
      refine Seminorm.finset_sup_apply_le
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hBJ0 m) (by positivity)) fun m hm ↦ ?_
      exact (hBJ m p).trans (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hBJ0 j) (by positivity)) hm)
    calc SchwartzMap.seminorm ℂ k n (chirpCLM (frftCot α) (W p))
        ≤ (C₀ : ℝ) * ∑ m ∈ J, BJ m * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
          h1.trans (mul_le_mul_of_nonneg_left hsup C₀.2)
      _ = B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by rw [← Finset.sum_mul]; dsimp [B]; ring
  let Φ₁ : schwartzYSubmodule := chirpMultYCLM (-frftCot α) (rpowMulYCLM (2 : ℝ) Φ)
  let u : 𝓢(ℝ, ℂ) := ((2 * Real.pi : ℝ) : ℂ) • waveletFullSynthSchwartzCLM (conjSchwartz g) Φ₁
  have hkt_eq : frwtFullKernelTransposeCLM α hsin g Φ = chirpCLM (frftCot α) u := by
    rw [frwtFullKernelTransposeCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
      frwtFullSynthSchwartzCLM_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, frftCot_neg, neg_neg, ← map_smul]
  have hu_deriv (m : ℕ) (t : ℝ) :
      Integrable (fun p : ℝ × ℝ ↦ iteratedDeriv m (W p : ℝ → ℂ) t) volume ∧
      iteratedDeriv m (u : ℝ → ℂ) t = ∫ p : ℝ × ℝ, iteratedDeriv m (W p : ℝ → ℂ) t := by
    obtain ⟨hint, hid⟩ := iteratedDeriv_waveletFullSynthSchwartzCLM (conjSchwartz g) Φ₁ m t
    have hint_eq : (fun p : ℝ × ℝ ↦ iteratedDeriv m (W p : ℝ → ℂ) t) = fun p : ℝ × ℝ ↦
        if p.2 ≠ 0 then
          (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            (((p.2⁻¹ : ℝ) : ℂ) ^ m) * iteratedDeriv m (conjSchwartz g : ℝ → ℂ) ((t - p.1) / p.2)
        else 0 := funext fun p ↦ hW_deriv p m t
    refine ⟨hint_eq ▸ hint, ?_⟩
    have hu_coe : (u : ℝ → ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) • (waveletFullSynthSchwartzCLM (conjSchwartz g) Φ₁ : ℝ → ℂ) := rfl
    rw [hu_coe, iteratedDeriv_const_smul_field, smul_eq_mul, hid, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Complex.ofReal_one, one_mul, hint_eq]
  have hderiv_comm (n : ℕ) (t : ℝ) :
      iteratedDeriv n (frwtFullKernelTransposeCLM α hsin g Φ : ℝ → ℂ) t =
        ∫ p : ℝ × ℝ, iteratedDeriv n (Ψ p : ℝ → ℂ) t := by
    have hch_cd : ContDiffAt ℝ n (chirpFun (frftCot α)) t :=
      ((hasTemperateGrowth_chirpFun (frftCot α)).1.of_le (by simp)).contDiffAt
    have hu_cd : ContDiffAt ℝ n (u : ℝ → ℂ) t := (u.smooth n).contDiffAt
    have hlhs_fun : (frwtFullKernelTransposeCLM α hsin g Φ : ℝ → ℂ) =
        chirpFun (frftCot α) * (u : ℝ → ℂ) := by ext s; rw [hkt_eq, chirpCLM_apply]; rfl
    have hrhs_fun (p : ℝ × ℝ) : (Ψ p : ℝ → ℂ) = chirpFun (frftCot α) * (W p : ℝ → ℂ) := by
      ext s; rw [hΨ_eq p, chirpCLM_apply]; rfl
    rw [hlhs_fun, iteratedDeriv_mul hch_cd hu_cd]
    simp_rw [fun p ↦ (hu_deriv _ t).2]
    have hint_term (j : ℕ) : Integrable (fun p : ℝ × ℝ ↦
        (n.choose j : ℂ) * iteratedDeriv j (chirpFun (frftCot α)) t *
          iteratedDeriv (n - j) (W p : ℝ → ℂ) t) volume :=
      (hu_deriv (n - j) t).1.const_mul _
    have hsum_eq : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
          iteratedDeriv j (chirpFun (frftCot α)) t *
            ∫ p : ℝ × ℝ, iteratedDeriv (n - j) (W p : ℝ → ℂ) t) =
        ∫ p : ℝ × ℝ, ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv j (chirpFun (frftCot α)) t *
            iteratedDeriv (n - j) (W p : ℝ → ℂ) t := by
      have h1 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
            iteratedDeriv j (chirpFun (frftCot α)) t *
              ∫ p : ℝ × ℝ, iteratedDeriv (n - j) (W p : ℝ → ℂ) t) =
          ∑ j ∈ Finset.range (n + 1), ∫ p : ℝ × ℝ, (n.choose j : ℂ) *
            iteratedDeriv j (chirpFun (frftCot α)) t *
              iteratedDeriv (n - j) (W p : ℝ → ℂ) t :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← integral_const_mul]
      rw [h1, ← integral_finsetSum (Finset.range (n + 1)) fun j _ ↦ hint_term j]
    rw [hsum_eq]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    have hWp_cd : ContDiffAt ℝ n (W p : ℝ → ℂ) t := ((W p).smooth n).contDiffAt
    rw [hrhs_fun p, iteratedDeriv_mul hch_cd hWp_cd]
  obtain ⟨hf_int, hf_eq⟩ := tempered_apply_of_pointwise_integral hy_open.measurableSet
    hΨ_cont hΨ_zero hΨ_int hderiv_comm f
  have hfun_eq : (fun p : ℝ × ℝ ↦ f (Ψ p)) = fun p : ℝ × ℝ ↦
      frwtFullKernelDist α hsin g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
    ext p; simp [Ψ, map_smul, smul_eq_mul, frwtFullKernelDist_def, mul_comm]
  rw [hfun_eq] at hf_int hf_eq
  exact ⟨hf_int, hf_eq⟩

/-- **Kernel-pairing coincidence for `frwtFullDist` (`\eqref{anpair}`)**:
`frwtFullDist α hsin g f Φ = ∫ p, frwtFullKernelDist α hsin g f p.1 p.2 * Φ p`. -/
theorem frwtFullDist_apply_eq_integral_frwtFullKernelDist (α : ℝ) (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (Φ : schwartzYSubmodule) :
    frwtFullDist α hsin g f Φ =
      ∫ p : ℝ × ℝ, frwtFullKernelDist α hsin g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p :=
  (frwtFullDist_apply α hsin g f Φ).trans (apply_frwtFullKernelTransposeCLM α hsin g f Φ).2

/-- **Kernel-pairing coincidence (half plane)**: for `Real.sin α ≠ 0`, `f : 𝓢'(ℝ, ℂ)`,
`g : 𝓢(ℝ, ℂ)`, and `Φ : schwartzYPlusSubmodule`,
`p ↦ if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * Φ p else 0` is integrable and equals
`f (frwtKernelTransposeCLM α hsin g Φ)`. -/
theorem apply_frwtKernelTransposeCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (Φ : schwartzYPlusSubmodule) :
    Integrable (fun p : ℝ × ℝ ↦
        if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p else 0) volume ∧
      f (frwtKernelTransposeCLM α hsin g Φ) =
        ∫ p : ℝ × ℝ,
          if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p else 0 := by
  have hfull := apply_frwtFullKernelTransposeCLM α hsin g f (schwartzYPlusToYCLM Φ)
  have hfun : (fun p : ℝ × ℝ ↦
      frwtFullKernelDist α hsin g f p.1 p.2 * (schwartzYPlusToYCLM Φ : 𝓢(ℝ × ℝ, ℂ)) p) =
      fun p : ℝ × ℝ ↦
        if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p else 0 := by
    ext p; rw [schwartzYPlusToYCLM_apply_coe]
    by_cases hp : 0 < p.2
    · simp [hp, frwtFullKernelDist_eq_frwtKernelDist_of_pos α hsin g f p.1 hp]
    · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
        rw [← schwartzYPlusSubmodule_def]; exact Φ.2
      have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
      simp [hp, h0]
  rw [hfun] at hfull
  simpa only [frwtKernelTransposeCLM_def, ContinuousLinearMap.comp_apply] using hfull

/-- **Kernel-pairing coincidence for `frwtDist` (`\eqref{anpair}`)**:
`frwtDist α hsin g f Φ = ∫ p, if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * Φ p else 0`. -/
theorem frwtDist_apply_eq_integral_frwtKernelDist (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (Φ : schwartzYPlusSubmodule) :
    frwtDist α hsin g f Φ =
      ∫ p : ℝ × ℝ,
        if 0 < p.2 then frwtKernelDist α g f p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p else 0 :=
  (frwtDist_apply α hsin g f Φ).trans (apply_frwtKernelTransposeCLM α hsin g f Φ).2

theorem frwtFullDist_coe_schwartz (α : ℝ) (hsin : Real.sin α ≠ 0) (g u : 𝓢(ℝ, ℂ))
    (Φ : schwartzYSubmodule) :
    frwtFullDist α hsin g (u : 𝓢'(ℝ, ℂ)) Φ =
      ∫ p : ℝ × ℝ, frwtFullFun α g u p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  rw [frwtFullDist_apply_eq_integral_frwtFullKernelDist]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  by_cases hp : p.2 = 0
  · have h0 : (Φ : 𝓢(ℝ × ℝ, ℂ)) p = 0 := by
      have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 = 0} := by
        rw [← schwartzYSubmodule_def]; exact Φ.2
      exact SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem hp
    simp [h0]
  · rw [frwtFullKernelDist_coe_schwartz α hsin g u p.1 hp]

private theorem frwtKernelDist_coe_schwartz' (α : ℝ) (hsin : Real.sin α ≠ 0) (g u : 𝓢(ℝ, ℂ))
    (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtKernelDist α g (u : 𝓢'(ℝ, ℂ)) x ξ = frwtFun α g u x ξ := by
  rw [← frwtFullKernelDist_eq_frwtKernelDist_of_pos α hsin g (u : 𝓢'(ℝ, ℂ)) x hξ,
    frwtFullKernelDist_coe_schwartz α hsin g u x hξ.ne', frwtFullFun_eq_frwtFun_of_pos α g u x hξ]

theorem frwtDist_coe_schwartz (α : ℝ) (hsin : Real.sin α ≠ 0) (g u : 𝓢(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) :
    frwtDist α hsin g (u : 𝓢'(ℝ, ℂ)) Φ =
      ∫ p : ℝ × ℝ, if 0 < p.2 then frwtFun α g u p.1 p.2 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p else 0 := by
  rw [frwtDist_apply_eq_integral_frwtKernelDist]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  by_cases hp : 0 < p.2
  · simp [hp, frwtKernelDist_coe_schwartz' α hsin g u p.1 hp]
  · simp [hp]

/-! ### 4. Synthesis adjoints and distributional synthesis (`\eqref{sypair}`, Theorem 4.3) -/

/-- Full-plane synthesis adjoint `chirpLizorkinSubmodule (-α) →L[ℂ] schwartzYSubmodule`
defined by `φ ↦ (2π)⁻¹ |ξ|^{-2} W_{\overline g}^{-α} φ` for `Real.sin α ≠ 0`. -/
def frwtFullAdjointCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    chirpLizorkinSubmodule (-α) →L[ℂ] schwartzYSubmodule :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) • ((rpowMulYCLM (-2 : ℝ)).comp
    (frwtFullSchwartzCLM (-α) (by simpa [Real.sin_neg] using hsin)
      (conjSchwartz_mem_lizorkinSubmodule hg)))

theorem frwtFullAdjointCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    frwtFullAdjointCLM α hsin hg = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) • ((rpowMulYCLM (-2 : ℝ)).comp
      (frwtFullSchwartzCLM (-α) (by simpa [Real.sin_neg] using hsin)
        (conjSchwartz_mem_lizorkinSubmodule hg))) := by
  rw [frwtFullAdjointCLM]

@[simp]
theorem frwtFullAdjointCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (φ : chirpLizorkinSubmodule (-α)) (p : ℝ × ℝ) :
    ((frwtFullAdjointCLM α hsin hg φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      if p.2 = 0 then 0
      else (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ((|p.2| ^ (-2 : ℝ) : ℝ) : ℂ) *
        frwtFullFun (-α) (conjSchwartz g) (φ : 𝓢(ℝ, ℂ)) p.1 p.2 := by
  rw [frwtFullAdjointCLM_def, smul_apply, Submodule.coe_smul, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, rpowMulYCLM_apply_coe, frwtFullSchwartzCLM_apply_coe]
  by_cases hp : p.2 = 0 <;> [simp [hp]; (simp only [hp, ↓reduceIte]; ring)]

/-- **Fubini duality identity (`\eqref{sypair}`, full plane)**: for `Real.sin α ≠ 0`, `g ∈ 𝓢₀(ℝ)`,
`Φ : schwartzYSubmodule`, and `φ : chirpLizorkinSubmodule (-α)`,
`∫ t, frwtFullSynthSchwartzCLM α hsin g Φ t * φ t = ∫ p, Φ p * frwtFullAdjointCLM α hsin hg φ p`. -/
theorem integral_frwtFullSynthSchwartzCLM_mul (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    ∫ t : ℝ, frwtFullSynthSchwartzCLM α hsin g Φ t * (φ : 𝓢(ℝ, ℂ)) t =
      ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        ((frwtFullAdjointCLM α hsin hg φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p := by
  let Φ₁ : schwartzYSubmodule := chirpMultYCLM (frftCot α) Φ
  let F : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
    (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      ((if q.2.2 ≠ 0 then
          (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) q.2 * (((Real.sqrt |q.2.2|)⁻¹ * (q.2.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            (((q.2.2⁻¹ : ℝ) : ℂ) ^ 0) * iteratedDeriv 0 (g : ℝ → ℂ) ((q.1 - q.2.1) / q.2.2)
        else 0) * chirpFun (-frftCot α) q.1 * (φ : 𝓢(ℝ, ℂ)) q.1)
  have hy_open : IsOpen ({q : ℝ × (ℝ × ℝ) | q.2.2 ≠ 0}) :=
    isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_snd)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    let S : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | q.2.2 ≠ 0}
    have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Φ₁ : 𝓢(ℝ × ℝ, ℂ)) q.2 * (((Real.sqrt |q.2.2|)⁻¹ * (q.2.2 ^ 2)⁻¹ : ℝ) : ℂ) *
          g ((q.1 - q.2.1) / q.2.2) * chirpFun (-frftCot α) q.1 * (φ : 𝓢(ℝ, ℂ)) q.1)) S := by
      intro q hq
      have hq0 : q.2.2 ≠ 0 := hq
      have hsqrt_ne : Real.sqrt |q.2.2| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hq0)).ne'
      have hc1 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) r.2) q :=
        (Φ₁ : 𝓢(ℝ × ℝ, ℂ)).continuous.continuousAt.comp continuousAt_snd
      have hc2 : ContinuousAt
          (fun r : ℝ × (ℝ × ℝ) ↦ (((Real.sqrt |r.2.2|)⁻¹ * (r.2.2 ^ 2)⁻¹ : ℝ) : ℂ)) q :=
        Complex.continuous_ofReal.continuousAt.comp
          ((((continuous_abs.comp (continuous_snd.comp continuous_snd)).sqrt.continuousAt).inv₀
            hsqrt_ne).mul (((continuous_snd.comp continuous_snd).pow 2).continuousAt.inv₀
              (pow_ne_zero 2 hq0)))
      have hc3 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ g ((r.1 - r.2.1) / r.2.2)) q :=
        g.continuous.continuousAt.comp
          ((continuousAt_fst.sub (continuousAt_fst.comp continuousAt_snd)).div
            (continuousAt_snd.comp continuousAt_snd) hq0)
      have hc4 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ chirpFun (-frftCot α) r.1) q :=
        ((hasTemperateGrowth_chirpFun (-frftCot α)).1.continuous.comp
          continuous_fst).continuousAt
      have hc5 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ (φ : 𝓢(ℝ, ℂ)) r.1) q :=
        (φ : 𝓢(ℝ, ℂ)).continuous.continuousAt.comp continuousAt_fst
      exact (continuousAt_const.mul
        ((((hc1.mul hc2).mul hc3).mul hc4).mul hc5)).continuousWithinAt
    have hind : F = S.indicator (fun q : ℝ × (ℝ × ℝ) ↦ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Φ₁ : 𝓢(ℝ × ℝ, ℂ)) q.2 * (((Real.sqrt |q.2.2|)⁻¹ * (q.2.2 ^ 2)⁻¹ : ℝ) : ℂ) *
          g ((q.1 - q.2.1) / q.2.2) * chirpFun (-frftCot α) q.1 * (φ : 𝓢(ℝ, ℂ)) q.1)) := by
      ext q; by_cases hq : q.2.2 ≠ 0 <;> simp [F, S, hq]
    rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
    exact hcont.aestronglyMeasurable hy_open.measurableSet
  obtain ⟨I, C, hC0, hC⟩ := waveletFullSynthIntegrand_bound g 0 0
  let S₁ : ℝ := I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ₁ : 𝓢(ℝ × ℝ, ℂ))
  let Mφ : ℝ := SchwartzMap.seminorm ℂ 0 0 (φ : 𝓢(ℝ, ℂ)) +
    SchwartzMap.seminorm ℂ 2 0 (φ : 𝓢(ℝ, ℂ))
  let B : ℝ := (2 * Real.pi)⁻¹ * (C * S₁) * Mφ
  have hF_int : Integrable F (volume.prod volume) := by
    refine ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq_prod').const_mul B).mono'
      hF_meas (.of_forall fun ⟨t, p⟩ ↦ ?_)
    have h1 := hC Φ₁ t p
    have h1' : ‖if p.2 ≠ 0 then
          (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            (((p.2⁻¹ : ℝ) : ℂ) ^ 0) * iteratedDeriv 0 (g : ℝ → ℂ) ((t - p.1) / p.2)
        else 0‖ ≤ C * S₁ * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
      simpa only [pow_zero, one_mul] using h1
    have hφ0 : ‖(φ : 𝓢(ℝ, ℂ)) t‖ ≤ SchwartzMap.seminorm ℂ 0 0 (φ : 𝓢(ℝ, ℂ)) := by
      simpa using (φ : 𝓢(ℝ, ℂ)).le_seminorm' ℂ 0 0 t
    have hφ2 : |t| ^ 2 * ‖(φ : 𝓢(ℝ, ℂ)) t‖ ≤ SchwartzMap.seminorm ℂ 2 0 (φ : 𝓢(ℝ, ℂ)) := by
      simpa using (φ : 𝓢(ℝ, ℂ)).le_seminorm' ℂ 2 0 t
    have hφ_bd : ‖(φ : 𝓢(ℝ, ℂ)) t‖ ≤ Mφ * (1 + t ^ 2)⁻¹ := by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hmul : (1 + t ^ 2) * ‖(φ : 𝓢(ℝ, ℂ)) t‖ ≤ Mφ := by
        rw [add_mul, one_mul, ← sq_abs t]; exact add_le_add hφ0 hφ2
      calc ‖(φ : 𝓢(ℝ, ℂ)) t‖ = ((1 + t ^ 2) * ‖(φ : 𝓢(ℝ, ℂ)) t‖) * (1 + t ^ 2)⁻¹ := by
            field_simp [hpos.ne']
        _ ≤ Mφ * (1 + t ^ 2)⁻¹ := by gcongr
    have hnormF : ‖F (t, p)‖ = (2 * Real.pi)⁻¹ *
        (‖if p.2 ≠ 0 then
            (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
              (((p.2⁻¹ : ℝ) : ℂ) ^ 0) * iteratedDeriv 0 (g : ℝ → ℂ) ((t - p.1) / p.2)
          else 0‖ * ‖(φ : 𝓢(ℝ, ℂ)) t‖) := by
      by_cases hp : p.2 ≠ 0
      · simp [F, hp, Complex.norm_real, norm_chirpFun]
      · simp [F, hp]
    rw [hnormF]
    calc (2 * Real.pi)⁻¹ *
          (‖if p.2 ≠ 0 then
              (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
                (((p.2⁻¹ : ℝ) : ℂ) ^ 0) * iteratedDeriv 0 (g : ℝ → ℂ) ((t - p.1) / p.2)
            else 0‖ * ‖(φ : 𝓢(ℝ, ℂ)) t‖)
        ≤ (2 * Real.pi)⁻¹ * ((C * S₁ * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) *
            (Mφ * (1 + t ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1' hφ_bd (norm_nonneg _) (by positivity)) (by positivity)
      _ = B * ((1 + t ^ 2)⁻¹ * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by dsimp [B]; ring
  have hlhs_eq : ∫ t : ℝ, frwtFullSynthSchwartzCLM α hsin g Φ t * (φ : 𝓢(ℝ, ℂ)) t =
      ∫ t : ℝ, ∫ p : ℝ × ℝ, F (t, p) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
    rw [frwtFullSynthSchwartzCLM_apply, frwtFullSynthFun_def, mul_assoc, ← integral_mul_const,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
    by_cases hp : p.2 ≠ 0
    · simp only [F, hp, ne_eq, not_false_eq_true, ↓reduceIte, pow_zero,
        iteratedDeriv_zero, Φ₁, chirpMultYCLM_apply_coe]
      push_cast; ring
    · simp [F, hp]
  rw [hlhs_eq, MeasureTheory.integral_integral_swap (f := fun t p ↦ F (t, p)) hF_int]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  by_cases hp : p.2 = 0
  · have h0 : (Φ : 𝓢(ℝ × ℝ, ℂ)) p = 0 := by
      have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 = 0} := by
        rw [← schwartzYSubmodule_def]; exact Φ.2
      exact SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem hp
    simp [F, hp, h0]
  · simp only [frwtFullAdjointCLM_apply_coe, hp, ↓reduceIte, frwtFullFun_def]
    have hre : (fun t : ℝ ↦ F (t, p)) = fun t : ℝ ↦
        ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
          ((|p.2| ^ (-2 : ℝ) : ℝ) : ℂ) * ((Real.sqrt |p.2|)⁻¹ : ℂ)) *
          ((φ : 𝓢(ℝ, ℂ)) t * star (conjSchwartz g ((t - p.1) / p.2)) *
            chirpFun (frftCot (-α)) t * chirpFun (-frftCot (-α)) p.1) := by
      ext t
      have hrp : ((|p.2| ^ (-2 : ℝ) : ℝ) : ℂ) = ((p.2 : ℂ) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg p.2),
          Real.rpow_natCast, sq_abs, Complex.ofReal_inv, Complex.ofReal_pow]
      simp only [F, hp, ne_eq, not_false_eq_true, ↓reduceIte, pow_zero, iteratedDeriv_zero,
        Φ₁, chirpMultYCLM_apply_coe, hrp, conjSchwartz_apply, star_star, frftCot_neg, neg_neg]
      push_cast; ring
    rw [hre, integral_const_mul]; ring

/-- Half-plane synthesis adjoint `chirpLizorkinSubmodule (-α) →L[ℂ] schwartzYPlusSubmodule`
defined by restricting `frwtFullAdjointCLM α hsin hg` via `schwartzYToPlusCLM`. -/
def frwtAdjointCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    chirpLizorkinSubmodule (-α) →L[ℂ] schwartzYPlusSubmodule :=
  schwartzYToPlusCLM.comp (frwtFullAdjointCLM α hsin hg)

theorem frwtAdjointCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    frwtAdjointCLM α hsin hg = schwartzYToPlusCLM.comp (frwtFullAdjointCLM α hsin hg) := by rfl

@[simp]
theorem frwtAdjointCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (φ : chirpLizorkinSubmodule (-α)) (p : ℝ × ℝ) :
    ((frwtAdjointCLM α hsin hg φ : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      if 0 < p.2 then
        (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ((|p.2| ^ (-2 : ℝ) : ℝ) : ℂ) *
          frwtFun (-α) (conjSchwartz g) (φ : 𝓢(ℝ, ℂ)) p.1 p.2
      else 0 := by
  rw [frwtAdjointCLM_def, ContinuousLinearMap.comp_apply, schwartzYToPlusCLM_apply_coe,
    frwtFullAdjointCLM_apply_coe]
  by_cases hp : 0 < p.2
  · simp [hp, hp.ne', frwtFullFun_eq_frwtFun_of_pos]
  · simp [hp]

/-- **Fubini duality identity (`\eqref{sypair}`, half-plane repaired)**: for `Real.sin α ≠ 0`,
`g ∈ 𝓢₀(ℝ)`, `Φ : schwartzYPlusSubmodule`, and `φ : chirpLizorkinSubmodule (-α)`,
`∫ t, frwtHalfSynthRepairedCLM α hsin g Φ t * φ t = ∫ p, Φ p * frwtAdjointCLM α hsin hg φ p`.
-/
theorem integral_frwtHalfSynthRepairedCLM_mul (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    ∫ t : ℝ, frwtHalfSynthRepairedCLM α hsin g Φ t * (φ : 𝓢(ℝ, ℂ)) t =
      ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        ((frwtAdjointCLM α hsin hg φ : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p := by
  rw [frwtHalfSynthRepairedCLM_def, ContinuousLinearMap.comp_apply,
    integral_frwtFullSynthSchwartzCLM_mul α hsin hg (schwartzYPlusToYCLM Φ) φ]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  rw [schwartzYPlusToYCLM_apply_coe, frwtAdjointCLM_def, ContinuousLinearMap.comp_apply,
    schwartzYToPlusCLM_apply_coe]
  by_cases hp : 0 < p.2
  · simp [hp]
  · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact Φ.2
    have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
    simp [hp, h0]

/-- **Fubini duality identity (`\eqref{sypair}`, original half-plane synthesis)**: for
`Real.sin α ≠ 0`, `g ∈ 𝓢₀(ℝ)`, `Φ : schwartzYPlusSubmodule`, and `φ : chirpLizorkinSubmodule (-α)`,
`∫ t, frwtSynthSchwartzCLM α hsin g Φ t * φ t` equals
`∫ p, Φ p * rpowMulYPlusCLM (1/2) (frwtAdjointCLM α hsin hg φ) p`. -/
theorem integral_frwtSynthSchwartzCLM_mul (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    ∫ t : ℝ, frwtSynthSchwartzCLM α hsin g Φ t * (φ : 𝓢(ℝ, ℂ)) t =
      ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        ((rpowMulYPlusCLM (1 / 2 : ℝ) (frwtAdjointCLM α hsin hg φ) : schwartzYPlusSubmodule) :
          𝓢(ℝ × ℝ, ℂ)) p := by
  rw [frwtSynthSchwartzCLM_def, ContinuousLinearMap.comp_apply,
    integral_frwtHalfSynthRepairedCLM_mul α hsin hg (rpowMulYPlusCLM (1 / 2 : ℝ) Φ) φ]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  simp only [rpowMulYPlusCLM_apply_coe]; ring

/-- **Theorem 4.3 (`\eqref{sypair}`, full plane)**: continuous linear synthesis operator
`SchwartzYDual →L[ℂ] ChirpLizorkinDual (-α)` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtFullSynthDist (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) : SchwartzYDual →L[ℂ] ChirpLizorkinDual (-α) :=
  ContinuousLinearMap.precomp ℂ (frwtFullAdjointCLM α hsin hg)

theorem frwtFullSynthDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    frwtFullSynthDist α hsin hg = ContinuousLinearMap.precomp ℂ (frwtFullAdjointCLM α hsin hg) := by
  rfl

@[simp]
theorem frwtFullSynthDist_apply (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (F : SchwartzYDual)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtFullSynthDist α hsin hg F φ = F (frwtFullAdjointCLM α hsin hg φ) := by rfl

theorem frwtFullSynthDist_schwartzToYDual (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtFullSynthDist α hsin hg (schwartzToYDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ =
      schwartzToChirpLizorkinDual (-α) (frwtFullSynthSchwartzCLM α hsin g Φ) φ := by
  rw [frwtFullSynthDist_apply, schwartzToYDual_apply, schwartzToChirpLizorkinDual_apply,
    integral_frwtFullSynthSchwartzCLM_mul α hsin hg Φ φ]

/-- **Theorem 4.3 (`\eqref{sypair}`, half-plane repaired)**: continuous linear synthesis operator
`SchwartzYPlusDual →L[ℂ] ChirpLizorkinDual (-α)` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtHalfSynthRepairedDist (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    SchwartzYPlusDual →L[ℂ] ChirpLizorkinDual (-α) :=
  ContinuousLinearMap.precomp ℂ (frwtAdjointCLM α hsin hg)

theorem frwtHalfSynthRepairedDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    frwtHalfSynthRepairedDist α hsin hg =
      ContinuousLinearMap.precomp ℂ (frwtAdjointCLM α hsin hg) := by rfl

@[simp]
theorem frwtHalfSynthRepairedDist_apply (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (F : SchwartzYPlusDual)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtHalfSynthRepairedDist α hsin hg F φ = F (frwtAdjointCLM α hsin hg φ) := by rfl

theorem frwtHalfSynthRepairedDist_schwartzToYPlusDual (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtHalfSynthRepairedDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ =
      schwartzToChirpLizorkinDual (-α) (frwtHalfSynthRepairedCLM α hsin g Φ) φ := by
  rw [frwtHalfSynthRepairedDist_apply, schwartzToYPlusDual_apply, schwartzToChirpLizorkinDual_apply,
    integral_frwtHalfSynthRepairedCLM_mul α hsin hg Φ φ]

/-- **Theorem 4.3 (`\eqref{sypair}`, original half-plane synthesis)**: continuous linear synthesis
operator `SchwartzYPlusDual →L[ℂ] ChirpLizorkinDual (-α)` for `Real.sin α ≠ 0` pairing with
`rpowMulYPlusCLM (1 / 2) ∘ frwtAdjointCLM α hsin hg`. -/
def frwtSynthDist (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    SchwartzYPlusDual →L[ℂ] ChirpLizorkinDual (-α) :=
  ContinuousLinearMap.precomp ℂ ((rpowMulYPlusCLM (1 / 2 : ℝ)).comp (frwtAdjointCLM α hsin hg))

theorem frwtSynthDist_def (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    frwtSynthDist α hsin hg = ContinuousLinearMap.precomp ℂ
      ((rpowMulYPlusCLM (1 / 2 : ℝ)).comp (frwtAdjointCLM α hsin hg)) := by rfl

@[simp]
theorem frwtSynthDist_apply (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (F : SchwartzYPlusDual)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtSynthDist α hsin hg F φ =
      F (rpowMulYPlusCLM (1 / 2 : ℝ) (frwtAdjointCLM α hsin hg φ)) := by rfl

theorem frwtSynthDist_schwartzToYPlusDual (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtSynthDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ =
      schwartzToChirpLizorkinDual (-α) (frwtSynthSchwartzCLM α hsin g Φ) φ := by
  rw [frwtSynthDist_apply, schwartzToYPlusDual_apply, schwartzToChirpLizorkinDual_apply,
    integral_frwtSynthSchwartzCLM_mul α hsin hg Φ φ]

/-! ### 5. Repaired Theorem 4.4: Distributional inversion -/

private theorem rpowMulYCLM_two_comp_neg_two (X : schwartzYSubmodule) :
    rpowMulYCLM (2 : ℝ) (rpowMulYCLM (-2 : ℝ) X) = X := by
  ext p
  rw [rpowMulYCLM_apply_coe, rpowMulYCLM_apply_coe]
  by_cases hp : p.2 = 0
  · have h0 : (X : 𝓢(ℝ × ℝ, ℂ)) p = 0 := by
      have hmem : (X : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 = 0} := by
        rw [← schwartzYSubmodule_def]; exact X.2
      exact SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem hp
    simp [h0]
  · have hmul : |p.2| ^ (2 : ℝ) * |p.2| ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hp), add_neg_cancel, Real.rpow_zero]
    rw [← mul_assoc, ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul]

/-- Test-space inversion on `chirpLizorkinSubmodule (-α)` (full plane):
`frwtFullKernelTransposeLizorkinCLM α hsin hg (frwtFullAdjointCLM α hsin hg φ)` equals
`waveletAdmissibilityConst g • φ`. -/
theorem frwtFullKernelTransposeLizorkinCLM_frwtFullAdjointCLM (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (φ : chirpLizorkinSubmodule (-α)) :
    frwtFullKernelTransposeLizorkinCLM α hsin hg (frwtFullAdjointCLM α hsin hg φ) =
      (waveletAdmissibilityConst g : ℂ) • φ := by
  ext t
  rw [frwtFullKernelTransposeLizorkinCLM_apply_coe, frwtFullKernelTransposeCLM_def,
    frwtFullAdjointCLM_def]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, map_smul,
    rpowMulYCLM_two_comp_neg_two]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    Complex.ofReal_one, one_mul, frwtFullSynthSchwartzCLM_apply]
  have hrec := frwtFull_reconstruction_schwartz (α := -α) (by simpa [Real.sin_neg] using hsin)
    (conjSchwartz_mem_lizorkinSubmodule hg) (φ : 𝓢(ℝ, ℂ)) t
  rw [waveletAdmissibilityConst_conjSchwartz] at hrec
  rw [Submodule.coe_smul, smul_apply, smul_eq_mul, ← hrec, frwtFullSynthFun_def,
    frwtFullSynthFun_def]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  by_cases hp : p.2 ≠ 0 <;> simp [hp]

/-- **Repaired Theorem 4.4 (`\label{ivw}`, full plane on `ChirpLizorkinDual (-α)`)**: for
`Real.sin α ≠ 0`, `g ∈ SchwartzMap.lizorkinSubmodule ℝ`, and `f : ChirpLizorkinDual (-α)`,
`frwtFullSynthDist α hsin hg (frwtFullDist_lizorkin α hsin hg f) =
(waveletAdmissibilityConst g : ℂ) • f`. -/
theorem frwtFull_dist_inversion (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : ChirpLizorkinDual (-α)) :
    frwtFullSynthDist α hsin hg (frwtFullDist_lizorkin α hsin hg f) =
      (waveletAdmissibilityConst g : ℂ) • f := by
  ext φ
  rw [frwtFullSynthDist_apply, frwtFullDist_lizorkin_apply,
    frwtFullKernelTransposeLizorkinCLM_frwtFullAdjointCLM α hsin hg φ, map_smul, smul_apply]

/-- **Repaired Theorem 4.4 (`\label{ivw}`, full plane on `𝓢'(ℝ, ℂ)`)**: for `Real.sin α ≠ 0`,
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`, `f : 𝓢'(ℝ, ℂ)`, and `φ ∈ chirpLizorkinSubmodule (-α)`,
`frwtFullSynthDist α hsin hg (frwtFullDist α hsin g f) φ = (waveletAdmissibilityConst g : ℂ) * f φ`.
-/
theorem frwtFull_dist_inversion_tempered (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : 𝓢'(ℝ, ℂ))
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtFullSynthDist α hsin hg (frwtFullDist α hsin g f) φ =
      (waveletAdmissibilityConst g : ℂ) * f (φ : 𝓢(ℝ, ℂ)) := by
  rw [← frwtFullDist_lizorkin_toChirpLizorkin α hsin hg f, frwtFull_dist_inversion α hsin hg]
  rfl

/-- Normalized **Repaired Theorem 4.4 (`\label{ivw}`, full plane)** for `Real.sin α ≠ 0` and
nonzero `g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem frwtFull_dist_inversion_normalized (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (hg0 : g ≠ 0) (f : ChirpLizorkinDual (-α)) :
    ((waveletAdmissibilityConst g : ℂ)⁻¹) •
        frwtFullSynthDist α hsin hg (frwtFullDist_lizorkin α hsin hg f) = f := by
  have hpos : (waveletAdmissibilityConst g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (waveletAdmissibilityConst_pos hg hg0).ne'
  rw [frwtFull_dist_inversion α hsin hg, smul_smul, inv_mul_cancel₀ hpos, one_smul]

/-- Test-space inversion on `chirpLizorkinSubmodule (-α)` (half plane, even Fourier norm):
`frwtKernelTransposeLizorkinCLM α hsin hg (frwtAdjointCLM α hsin hg φ)` equals
`(waveletAdmissibilityConst g / 2) • φ`. -/
theorem frwtKernelTransposeLizorkinCLM_frwtAdjointCLM (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (heven : ∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖)
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtKernelTransposeLizorkinCLM α hsin hg (frwtAdjointCLM α hsin hg φ) =
      ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ) • φ := by
  ext t
  rw [frwtKernelTransposeLizorkinCLM_apply_coe, frwtKernelTransposeCLM_def,
    ContinuousLinearMap.comp_apply, frwtFullKernelTransposeCLM_def, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, frwtFullSynthSchwartzCLM_apply,
    frwtFullSynthFun_def, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  have heven_conj : ∀ w : ℝ, ‖fourierSymm (conjSchwartz g) (-w)‖ =
      ‖fourierSymm (conjSchwartz g) w‖ := fun w ↦ by
    rw [fourierSymm_conjSchwartz, fourierSymm_conjSchwartz, norm_star, norm_star, neg_neg,
      ← heven w]
  have hrec := frwt_reconstruction_schwartz_of_even_fourierNorm (α := -α)
    (by simpa [Real.sin_neg] using hsin) (conjSchwartz_mem_lizorkinSubmodule hg) heven_conj
    (φ : 𝓢(ℝ, ℂ)) t
  rw [waveletAdmissibilityConst_conjSchwartz] at hrec
  rw [Submodule.coe_smul, smul_apply, smul_eq_mul, ← hrec, frwtHalfSynthRepairedFun_def,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  by_cases hp : 0 < p.2
  · simp only [hp, hp.ne', ne_eq, not_false_eq_true, ↓reduceIte, rpowMulYCLM_apply_coe,
      schwartzYPlusToYCLM_apply_coe, frwtAdjointCLM_apply_coe, abs_of_pos hp]
    have hp2 : ((p.2 ^ (2 : ℝ) : ℝ) : ℂ) * ((p.2 ^ (-2 : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    calc ((p.2 ^ (2 : ℝ) : ℝ) : ℂ) *
          ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ((p.2 ^ (-2 : ℝ) : ℝ) : ℂ) *
            frwtFun (-α) (conjSchwartz g) (φ : 𝓢(ℝ, ℂ)) p.1 p.2) *
          ((Real.sqrt p.2)⁻¹ : ℂ) * conjSchwartz g ((t - p.1) / p.2) *
          chirpFun (-frftCot (-α)) t * chirpFun (frftCot (-α)) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
        = (((p.2 ^ (2 : ℝ) : ℝ) : ℂ) * ((p.2 ^ (-2 : ℝ) : ℝ) : ℂ)) *
            ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
              (frwtFun (-α) (conjSchwartz g) (φ : 𝓢(ℝ, ℂ)) p.1 p.2 *
                ((Real.sqrt p.2)⁻¹ : ℂ) * conjSchwartz g ((t - p.1) / p.2) *
                chirpFun (-frftCot (-α)) t * chirpFun (frftCot (-α)) p.1 *
                ((p.2 ^ 2 : ℝ)⁻¹ : ℂ))) := by ring
      _ = _ := by rw [hp2, one_mul]
  · simp [hp, frwtAdjointCLM_apply_coe]

/-- **Repaired Theorem 4.4 (`\label{ivw}`, half plane under even `‖ℱ g‖`)**: for
`Real.sin α ≠ 0` and `g ∈ SchwartzMap.lizorkinSubmodule ℝ` with `∀ w, ‖ℱ g (-w)‖ = ‖ℱ g w‖`,
`frwtHalfSynthRepairedDist α hsin hg (frwtDist_lizorkin α hsin hg f) =
(waveletAdmissibilityConst g / 2) • f`. -/
theorem frwt_dist_inversion_of_even_fourierNorm (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (heven : ∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖)
    (f : ChirpLizorkinDual (-α)) :
    frwtHalfSynthRepairedDist α hsin hg (frwtDist_lizorkin α hsin hg f) =
      ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ) • f := by
  ext φ
  rw [frwtHalfSynthRepairedDist_apply, frwtDist_lizorkin_apply,
    frwtKernelTransposeLizorkinCLM_frwtAdjointCLM α hsin hg heven φ, map_smul, smul_apply]

/-- **Repaired Theorem 4.4 (`\label{ivw}`, half plane on `𝓢'(ℝ, ℂ)` under even `‖ℱ g‖`)**: for
`Real.sin α ≠ 0`, `g ∈ SchwartzMap.lizorkinSubmodule ℝ` with `∀ w, ‖ℱ g (-w)‖ = ‖ℱ g w‖`,
`f : 𝓢'(ℝ, ℂ)`, and `φ ∈ chirpLizorkinSubmodule (-α)`,
`frwtHalfSynthRepairedDist α hsin hg (frwtDist α hsin g f) φ =
(waveletAdmissibilityConst g / 2) * f φ`. -/
theorem frwt_dist_inversion_of_even_fourierNorm_tempered (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (heven : ∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖) (f : 𝓢'(ℝ, ℂ))
    (φ : chirpLizorkinSubmodule (-α)) :
    frwtHalfSynthRepairedDist α hsin hg (frwtDist α hsin g f) φ =
      ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ) * f (φ : 𝓢(ℝ, ℂ)) := by
  rw [← frwtDist_lizorkin_toChirpLizorkin α hsin hg f,
    frwt_dist_inversion_of_even_fourierNorm α hsin hg heven]
  rfl

/-- Normalized **Repaired Theorem 4.4 (`\label{ivw}`, half plane under even `‖ℱ g‖`)** for
`Real.sin α ≠ 0` and nonzero `g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem frwt_dist_inversion_of_even_fourierNorm_normalized (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (hg0 : g ≠ 0)
    (heven : ∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖)
    (f : ChirpLizorkinDual (-α)) :
    (((waveletAdmissibilityConst g / 2 : ℝ) : ℂ)⁻¹) •
        frwtHalfSynthRepairedDist α hsin hg (frwtDist_lizorkin α hsin hg f) = f := by
  have hpos : ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (half_pos (waveletAdmissibilityConst_pos hg hg0)).ne'
  rw [frwt_dist_inversion_of_even_fourierNorm α hsin hg heven, smul_smul, inv_mul_cancel₀ hpos,
    one_smul]

end Papers.arxiv_2509_17909
