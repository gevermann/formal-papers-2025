module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.Duality
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Papers.arxiv_2502_07568.OrliczSpaces

import TauCeti.Analysis.Convolution.Jensen
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Mollification Estimates and Fractional Energy Contraction (`arXiv:2502.07568v2`, Sections 2.3 & 3)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
standard mollifier rescalings, the $C^2$ Orlicz convolution estimate (Section 2.3,
`Lemma \ref{lema.desig}`), contraction of the fractional Orlicz energy $\mathcal{J}_s$ under
mollification (Section 3, `Lemma \ref{lema.reg}`), gradient and modular contraction estimates for
mollifications, and weak-star lower semicontinuity of the limit energy along vanishing-radius
mollifications of functions in $E^A$ from Ignacio Ceresa Dussel, Julián Fernández Bonder, and
Ariel Salort, *$\Gamma$-convergence of energy functionals in fractional Orlicz spaces beyond the
$\Delta_2$ condition*, `arXiv:2502.07568v2` (`CFBS_arxiv.tex`,
Section 2.3 lines 393–422, Section 3 lines 448–473 and 661–668).

## Main declarations

* **Mollifier rescaling and regularization**:
  `mollifierKernel`, `mollifierKernel_def`,
  `mollifierKernel_nonneg`, `contDiff_mollifierKernel`,
  `hasCompactSupport_mollifierKernel`,
  `tsupport_mollifierKernel_subset_closedBall`,
  `integral_mollifierKernel`,
  `mollify`, `mollify_def`.
* **$C^2$ convolution bound (`Lemma \ref{lema.desig}`)**:
  `mollifierC2Const`, `mollifierC2Const_def`,
  `mollifierC2Const_lt_top`, `ec2Norm_convolution_le`,
  `ec2Norm_mollify_le`, `ec2Norm_mollify_sub_le`.
* **Fractional energy decrease under mollification (`Lemma \ref{lema.reg}`)**:
  `fracEnergy_mollify_le`.
* **Gradient and modular bounds under mollification**:
  `inner_gradient_mollify_eq`,
  `norm_gradient_mollify_le_convolution_norm`,
  `limitEnergyClassical_mollify_le_limitEnergy`,
  `lintegral_nFunction_mollify_le`.
* **Weak-star gradient compactness along mollifications**:
  `limitEnergy_le_liminf_limitEnergyClassical_mollify`.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 2.3 (`\eqref{regu}`, `\eqref{regularizada}`, lines 393–402):
  `mollifierKernel`, `mollify`.
* Section 2.3, `Lemma \ref{lema.desig}` (lines 405–422):
  `ec2Norm_convolution_le`, `ec2Norm_mollify_le`,
  `ec2Norm_mollify_sub_le`.
* Section 3, `Lemma \ref{lema.reg}` (lines 448–473): `fracEnergy_mollify_le`.
* Section 3, `Theorem \ref{teo.liminf}` (Step 2 modular bound, lines 629–632, and Step 5 limit
  $\varepsilon \to 0$, lines 661–668): `lintegral_nFunction_mollify_le`,
  `limitEnergy_le_liminf_limitEnergyClassical_mollify`.
* Section 3, `Lemma \ref{lema.cota}` (mollification prerequisites, lines 672–706):
  `inner_gradient_mollify_eq`, `norm_gradient_mollify_le_convolution_norm`,
  `limitEnergyClassical_mollify_le_limitEnergy`.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal ContDiff Convolution Distributions InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

/-! ### Standard mollifiers and regularization -/

section MollifierKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Rescaled mollifier kernel `ρ_ε(x) = ε ^ (-d) * ρ (ε⁻¹ • x)` where `d = Module.finrank ℝ E`. -/
def mollifierKernel (ρ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε ^ (-(Module.finrank ℝ E : ℝ)) * ρ (ε⁻¹ • x)

omit [MeasurableSpace E] in
/-- Definitional unfolding of `mollifierKernel`. -/
theorem mollifierKernel_def (ρ : E → ℝ) (ε : ℝ) (x : E) :
    mollifierKernel ρ ε x = ε ^ (-(Module.finrank ℝ E : ℝ)) * ρ (ε⁻¹ • x) := (rfl)

/-- Regularization `u_ε = u * ρ_ε` of `u : E → ℝ` against `mollifierKernel ρ ε`. -/
def mollify (μ : Measure E) (ρ : E → ℝ) (ε : ℝ) (u : E → ℝ) : E → ℝ :=
  u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, μ] mollifierKernel ρ ε

/-- Definitional unfolding of `mollify`. -/
theorem mollify_def (μ : Measure E) (ρ : E → ℝ) (ε : ℝ) (u : E → ℝ) :
    mollify μ ρ ε u =
      u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, μ] mollifierKernel ρ ε := (rfl)

omit [MeasurableSpace E] in
theorem mollifierKernel_nonneg {ρ : E → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ mollifierKernel ρ ε x :=
  mul_nonneg (Real.rpow_nonneg hε _) (hρ _)

omit [MeasurableSpace E] in
theorem contDiff_mollifierKernel {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel ρ ε) :=
  contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))

omit [MeasurableSpace E] in
theorem hasCompactSupport_mollifierKernel {ρ : E → ℝ} (hρ : HasCompactSupport ρ)
    {ε : ℝ} (hε : ε ≠ 0) : HasCompactSupport (mollifierKernel ρ ε) := by
  have h1 : HasCompactSupport (fun x : E ↦ ρ (ε⁻¹ • x)) :=
    hρ.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero hε)))
  exact h1.comp_left (mul_zero _)

omit [MeasurableSpace E] in
theorem tsupport_mollifierKernel_subset_closedBall {ρ : E → ℝ} {R : ℝ}
    (hsupp : tsupport ρ ⊆ Metric.closedBall 0 R) {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierKernel ρ ε) ⊆ Metric.closedBall 0 (ε * R) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  simp only [Function.mem_support, mollifierKernel_def, ne_eq, mul_eq_zero, not_or] at hx
  have hmem := hsupp (subset_tsupport ρ hx.2)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
    inv_mul_le_iff₀ hε] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hmem

theorem integral_mollifierKernel [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρ_cont : Continuous ρ)
    (hρ_int : ∫ x, ρ x ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, mollifierKernel ρ ε x ∂μ = 1 := by
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 ε hε.ne')).toMeasurableEquiv
  have he_fun : (e : E → E) = fun x : E ↦ ε • x := rfl
  have hmap : Measure.map e μ = ENNReal.ofReal |(ε ^ d)⁻¹| • μ := by
    rw [he_fun]
    simpa [d] using Measure.map_addHaar_smul μ hε.ne'
  have h1 : ∫ y, ρ (ε⁻¹ • y) ∂(Measure.map e μ) = ∫ x, ρ x ∂μ := by
    have hφ_meas : AEStronglyMeasurable (fun y ↦ ρ (ε⁻¹ • y)) (Measure.map e μ) :=
      (hρ_cont.comp (continuous_const_smul ε⁻¹)).aestronglyMeasurable
    rw [integral_map e.measurableEmbedding.measurable.aemeasurable hφ_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hex : e x = ε • x := rfl
    rw [hex, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 (pow_pos hε d)), smul_eq_mul] at h1
  rw [show mollifierKernel ρ ε = fun x ↦ ε ^ (-(d : ℝ)) * ρ (ε⁻¹ • x) from rfl,
    integral_const_mul]
  have hd_ne : (ε ^ d) ≠ 0 := (pow_pos hε d).ne'
  have hint_eq : ∫ x, ρ (ε⁻¹ • x) ∂μ = ε ^ d * ∫ x, ρ x ∂μ := by
    calc ∫ x, ρ (ε⁻¹ • x) ∂μ = ε ^ d * ((ε ^ d)⁻¹ * ∫ x, ρ (ε⁻¹ • x) ∂μ) := by
          field_simp [hd_ne]
      _ = ε ^ d * ∫ x, ρ x ∂μ := by rw [h1]
  rw [hint_eq, ← mul_assoc, Real.rpow_neg hε.le, Real.rpow_natCast, inv_mul_cancel₀ hd_ne,
    one_mul, hρ_int]

end MollifierKernel

/-! ### `C²` Orlicz convolution bound (`Lemma \ref{lema.desig}`) -/

section ConvolutionC2Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Explicit finite constant bounding `ec2Norm (u * ρ)` in terms of `‖u‖_A` for a smooth
compactly supported kernel `ρ`. -/
def mollifierC2Const (A : ℝ → ℝ) (μ : Measure E) (ρ : E → ℝ) : ℝ≥0∞ :=
  2 * (eLuxemburgNorm (toYoungFunction (nComplement A)) ρ μ +
    eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ ρ) μ +
    eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ)

/-- Definitional unfolding of `mollifierC2Const`. -/
theorem mollifierC2Const_def (A : ℝ → ℝ) (μ : Measure E) (ρ : E → ℝ) :
    mollifierC2Const A μ ρ =
      2 * (eLuxemburgNorm (toYoungFunction (nComplement A)) ρ μ +
        eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ ρ) μ +
        eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ) := (rfl)

section HaarC2
variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma measurePreserving_sub_left (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    MeasurePreserving (fun t : E ↦ x - t) μ μ := by
  have h1 : MeasurePreserving (fun y : E ↦ x + y) μ μ := measurePreserving_add_left μ x
  have h2 : MeasurePreserving (fun t : E ↦ (-1 : ℝ) • t) μ μ := by
    refine ⟨(continuous_const_smul (-1 : ℝ)).measurable, ?_⟩
    simpa [abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one] using
      Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)
  have hfun : (fun t : E ↦ x - t) = (fun y : E ↦ x + y) ∘ (fun t : E ↦ (-1 : ℝ) • t) :=
    funext fun t ↦ by simp [sub_eq_add_neg]
  rw [hfun]
  exact h1.comp h2

private lemma eLuxemburgNorm_lt_top_of_continuous_hasCompactSupport
    {G : Type*} [NormedAddCommGroup G]
    {A : ℝ → ℝ} (hA : IsNFunction A) {g : E → G}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    eLuxemburgNorm (toYoungFunction (nComplement A)) g μ < (∞ : ℝ≥0∞) := by
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_cpt
  have hheart := memOrliczHeart_of_bdd_support hA.nComplement hg_cont.aestronglyMeasurable
    hg_cpt.isCompact.measurableSet (hg_cpt.isCompact.measure_lt_top (μ := μ)).ne
    (le_trans (norm_nonneg _) (hM 0)) hM (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
  exact (hheart.memOrlicz hA.nComplement).eLuxemburgNorm_lt_top

theorem mollifierC2Const_lt_top {A : ℝ → ℝ} (hA : IsNFunction A) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ) :
    mollifierC2Const A μ ρ < (∞ : ℝ≥0∞) := by
  rw [mollifierC2Const_def]
  refine ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩)
  · exact eLuxemburgNorm_lt_top_of_continuous_hasCompactSupport hA hρ_cd.continuous hρ_cpt
  · exact eLuxemburgNorm_lt_top_of_continuous_hasCompactSupport hA
      (hρ_cd.continuous_fderiv (by simp)) (hρ_cpt.fderiv ℝ)
  · exact eLuxemburgNorm_lt_top_of_continuous_hasCompactSupport hA
      (hρ_cd.continuous_iteratedFDeriv (by simp)) (hρ_cpt.iteratedFDeriv 2)

private lemma eLuxemburgNorm_sub_left_eq {Φ : ℝ → ℝ} {G : Type*} [SeminormedAddCommGroup G]
    (g : E → G) (x : E) :
    eLuxemburgNorm (toYoungFunction Φ) (fun t ↦ g (x - t)) μ =
      eLuxemburgNorm (toYoungFunction Φ) g μ := by
  let e : E ≃ᵐ E := MeasurableEquiv.subLeft x
  have he_mp : MeasurePreserving e μ μ := measurePreserving_sub_left μ x
  have heq : ∀ k : ℝ≥0, ∫⁻ t, toYoungFunction Φ (‖g (x - t)‖₊ / k) ∂μ =
      ∫⁻ y, toYoungFunction Φ (‖g y‖₊ / k) ∂μ := fun k ↦
    he_mp.lintegral_comp_emb e.measurableEmbedding
      (fun y ↦ toYoungFunction Φ (‖g y‖₊ / k))
  simp only [eLuxemburgNorm_def, heq]

private lemma enorm_convolution_le_orlicz {F' G' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : ℝ →L[ℝ] F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ}
    (hu : AEStronglyMeasurable u μ) {g : E → F'} (hg : Continuous g) (x : E) :
    ‖(u ⋆[L, μ] g) x‖ₑ ≤
      2 * eLuxemburgNorm (toYoungFunction (nComplement A)) g μ *
        eLuxemburgNorm (toYoungFunction A) u μ := by
  have h1 : ‖(u ⋆[L, μ] g) x‖ₑ ≤ ∫⁻ t, ‖L (u t) (g (x - t))‖ₑ ∂μ := by
    rw [convolution_def]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 : ∫⁻ t, ‖L (u t) (g (x - t))‖ₑ ∂μ ≤ ∫⁻ t, ‖u t‖ₑ * ‖g (x - t)‖ₑ ∂μ := by
    refine lintegral_mono fun t ↦ ?_
    have hle : ‖L (u t) (g (x - t))‖ ≤ ‖u t‖ * ‖g (x - t)‖ := by
      calc ‖L (u t) (g (x - t))‖ ≤ ‖L‖ * ‖u t‖ * ‖g (x - t)‖ := L.le_opNorm₂ (u t) (g (x - t))
        _ ≤ 1 * ‖u t‖ * ‖g (x - t)‖ := by gcongr
        _ = ‖u t‖ * ‖g (x - t)‖ := by ring
    calc ‖L (u t) (g (x - t))‖ₑ ≤ ENNReal.ofReal (‖u t‖ * ‖g (x - t)‖) := by
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hle
      _ = ‖u t‖ₑ * ‖g (x - t)‖ₑ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hg_sub : AEStronglyMeasurable (fun t ↦ g (x - t)) μ :=
    (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h3 := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hA.isYoungFunction hu hg_sub
  rw [← toYoungFunction_nComplement hA, eLuxemburgNorm_sub_left_eq] at h3
  exact (h1.trans h2).trans (h3.trans_eq (by ring))

private lemma opNorm_lsmul_flip_le_one :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp [mul_comm]

end HaarC2

end ConvolutionC2Estimate

section PrecompHelper

private lemma opNorm_precompR_le_one {E' F' G' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace ℝ E'] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    [SeminormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : ℝ →L[ℝ] F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) : ‖L.precompR E'‖ ≤ 1 :=
  (ContinuousLinearMap.norm_precompR_le E' L).trans hL

end PrecompHelper

section ConvolutionC2Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

section HaarC2
variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_iteratedFDeriv_two_eq (f : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  refine le_antisymm ?_ ?_
  · refine (iteratedFDeriv ℝ 2 f x).opNorm_le_bound
      (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) fun m ↦ ?_
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
    calc
      ‖((fderiv ℝ (fderiv ℝ f) x) (m 0)) (m 1)‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f) x) (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖m 0‖) * ‖m 1‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ f) x‖ * (‖m 0‖ * ‖m 1‖) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_two] at h
    simpa [mul_assoc] using h

/-- **`Lemma \ref{lema.desig}` (`arXiv:2502.07568v2`, Section 2.3)**: for any `u ∈ L^A(μ)` and
`ρ ∈ C^∞_c(E)`, the convolution `u * ρ` has extended $C^2$ norm bounded by
`mollifierC2Const A μ ρ * eLuxemburgNorm (toYoungFunction A) u μ`. -/
theorem ec2Norm_convolution_le {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ) :
    ec2Norm (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, μ] ρ) ≤
      mollifierC2Const A μ ρ * eLuxemburgNorm (toYoungFunction A) u μ := by
  have hu_loc : LocallyIntegrable u μ := MemOrlicz.locallyIntegrable hA hu
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let L0 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  let L1 : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := L0.precompR E
  let L2 : ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := L1.precompR E
  have hL0 : ‖L0‖ ≤ 1 := opNorm_lsmul_flip_le_one
  have hL1 : ‖L1‖ ≤ 1 := opNorm_precompR_le_one L0 hL0
  have hL2 : ‖L2‖ ≤ 1 := opNorm_precompR_le_one L1 hL1
  have h_fderiv : fderiv ℝ (u ⋆[L0, μ] ρ) = u ⋆[L1, μ] fderiv ℝ ρ :=
    funext fun x ↦ (hρ_cpt.hasFDerivAt_convolution_right L0 hu_loc
      (hρ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)) x).fderiv
  have h_fderiv2 : fderiv ℝ (fderiv ℝ (u ⋆[L0, μ] ρ)) = u ⋆[L2, μ] fderiv ℝ (fderiv ℝ ρ) := by
    rw [h_fderiv]
    exact funext fun x ↦ ((hρ_cpt.fderiv ℝ).hasFDerivAt_convolution_right L1 hu_loc
      ((hρ_cd.fderiv_right (m := 1) (by simp)).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)) x).fderiv
  have hb0 : (⨆ x : E, ‖(u ⋆[L0, μ] ρ) x‖ₑ) ≤
      2 * eLuxemburgNorm (toYoungFunction (nComplement A)) ρ μ *
        eLuxemburgNorm (toYoungFunction A) u μ :=
    iSup_le fun x ↦ enorm_convolution_le_orlicz L0 hL0 hA hu.aestronglyMeasurable hρ_cd.continuous x
  have hb1 : (⨆ x : E, ‖fderiv ℝ (u ⋆[L0, μ] ρ) x‖ₑ) ≤
      2 * eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ ρ) μ *
        eLuxemburgNorm (toYoungFunction A) u μ := by
    rw [h_fderiv]
    exact iSup_le fun x ↦ enorm_convolution_le_orlicz L1 hL1 hA hu.aestronglyMeasurable
      (hρ_cd.continuous_fderiv (by simp)) x
  have hb2 : (⨆ x : E, ‖iteratedFDeriv ℝ 2 (u ⋆[L0, μ] ρ) x‖ₑ) ≤
      2 * eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ *
        eLuxemburgNorm (toYoungFunction A) u μ := by
    refine iSup_le fun x ↦ ?_
    have hnorm2 : ‖iteratedFDeriv ℝ 2 (u ⋆[L0, μ] ρ) x‖ₑ =
        ‖fderiv ℝ (fderiv ℝ (u ⋆[L0, μ] ρ)) x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_two_eq]
    have hnorm2_ρ : eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ (fderiv ℝ ρ)) μ =
        eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ := by
      have heq_k : ∀ k : ℝ≥0,
          ∫⁻ y, toYoungFunction (nComplement A) (‖fderiv ℝ (fderiv ℝ ρ) y‖₊ / k) ∂μ =
            ∫⁻ y, toYoungFunction (nComplement A) (‖iteratedFDeriv ℝ 2 ρ y‖₊ / k) ∂μ := fun k ↦ by
        refine lintegral_congr fun y ↦ ?_
        have hn : ‖fderiv ℝ (fderiv ℝ ρ) y‖₊ = ‖iteratedFDeriv ℝ 2 ρ y‖₊ := by
          ext; exact (norm_iteratedFDeriv_two_eq ρ y).symm
        rw [hn]
      simp only [eLuxemburgNorm_def, heq_k]
    rw [hnorm2, h_fderiv2, ← hnorm2_ρ]
    exact enorm_convolution_le_orlicz L2 hL2 hA hu.aestronglyMeasurable
      ((hρ_cd.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)) x
  rw [ec2Norm_def, mollifierC2Const_def]
  calc
    (⨆ x : E, ‖(u ⋆[L0, μ] ρ) x‖ₑ) + (⨆ x : E, ‖fderiv ℝ (u ⋆[L0, μ] ρ) x‖ₑ) +
        (⨆ x : E, ‖iteratedFDeriv ℝ 2 (u ⋆[L0, μ] ρ) x‖ₑ)
      ≤ 2 * eLuxemburgNorm (toYoungFunction (nComplement A)) ρ μ *
            eLuxemburgNorm (toYoungFunction A) u μ +
          2 * eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ ρ) μ *
            eLuxemburgNorm (toYoungFunction A) u μ +
          2 * eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ *
            eLuxemburgNorm (toYoungFunction A) u μ := add_le_add (add_le_add hb0 hb1) hb2
    _ = 2 * (eLuxemburgNorm (toYoungFunction (nComplement A)) ρ μ +
          eLuxemburgNorm (toYoungFunction (nComplement A)) (fderiv ℝ ρ) μ +
          eLuxemburgNorm (toYoungFunction (nComplement A)) (iteratedFDeriv ℝ 2 ρ) μ) *
        eLuxemburgNorm (toYoungFunction A) u μ := by ring

/-- Specialization of `ec2Norm_convolution_le` to the rescaled mollifier `mollifierKernel ρ ε`. -/
theorem ec2Norm_mollify_le {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0) :
    ec2Norm (mollify μ ρ ε u) ≤
      mollifierC2Const A μ (mollifierKernel ρ ε) * eLuxemburgNorm (toYoungFunction A) u μ := by
  rw [mollify_def]
  exact ec2Norm_convolution_le hA hu (contDiff_mollifierKernel hρ_cd ε)
    (hasCompactSupport_mollifierKernel hρ_cpt hε)

/-- Difference `C^2` bound `ec2Norm (mollify μ ρ ε u - mollify μ ρ ε v) ≤ C_ε * ‖u - v‖_A`. -/
theorem ec2Norm_mollify_sub_le {A : ℝ → ℝ} (hA : IsNFunction A) {u v : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) (hv : MemOrlicz (toYoungFunction A) v μ)
    {ρ : E → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    {ε : ℝ} (hε : ε ≠ 0) :
    ec2Norm (mollify μ ρ ε u - mollify μ ρ ε v) ≤
      mollifierC2Const A μ (mollifierKernel ρ ε) *
        eLuxemburgNorm (toYoungFunction A) (u - v) μ := by
  have hρ_ε_cpt := hasCompactSupport_mollifierKernel hρ_cpt hε
  have hρ_ε_cont := (contDiff_mollifierKernel hρ_cd ε).continuous
  have hsub : mollify μ ρ ε u - mollify μ ρ ε v = mollify μ ρ ε (u - v) := by
    ext x
    simp only [Pi.sub_apply, mollify_def, convolution_def]
    have hi_u := hρ_ε_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (MemOrlicz.locallyIntegrable hA hu) hρ_ε_cont x
    have hi_v := hρ_ε_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (MemOrlicz.locallyIntegrable hA hv) hρ_ε_cont x
    rw [← integral_sub hi_u hi_v]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  rw [hsub]
  exact ec2Norm_mollify_le hA (hu.sub hA.isYoungFunction hv) hρ_cd hρ_cpt hε

end HaarC2

end ConvolutionC2Estimate

/-! ### Fractional energy decrease under mollification (`Lemma \ref{lema.reg}`) -/

section EnergyDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma measurePreserving_sub_left' (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    MeasurePreserving (fun t : E ↦ x - t) μ μ := by
  have h1 : MeasurePreserving (fun y : E ↦ x + y) μ μ := measurePreserving_add_left μ x
  have h2 : MeasurePreserving (fun t : E ↦ (-1 : ℝ) • t) μ μ := by
    refine ⟨(continuous_const_smul (-1 : ℝ)).measurable, ?_⟩
    simpa [abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one] using
      Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)
  have hfun : (fun t : E ↦ x - t) = (fun y : E ↦ x + y) ∘ (fun t : E ↦ (-1 : ℝ) • t) :=
    funext fun t ↦ by simp [sub_eq_add_neg]
  rw [hfun]
  exact h1.comp h2

private lemma lintegral_ofReal_div_rpow_convolution_le {A : ℝ → ℝ} (hA : IsNFunction A)
    {ρ_ε : E → ℝ} (hρε_nn : 0 ≤ᵐ[μ] ρ_ε) (hρε_int : ∫ x, ρ_ε x ∂μ = 1)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g μ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (A (|(ρ_ε ⋆[lsmul ℝ ℝ, μ] g) x| / c)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (A (|g x| / c)) ∂μ := by
  let Φ : ℝ → ℝ := fun t ↦ A (t / c)
  have hΦ_conv : ConvexOn ℝ (Ici 0) Φ := by
    refine ⟨convex_Ici 0, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul, Φ]
    have hdiv : (α * a + β * b) / c = α * (a / c) + β * (b / c) := by ring
    rw [hdiv]
    exact hA.convexOn.2 (mem_univ _) (mem_univ _) hα hβ hαβ
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a ha b hb hab ↦
    hA.strictMonoOn_Ici.monotoneOn (div_nonneg ha hc) (div_nonneg hb hc)
      (div_le_div_of_nonneg_right hab hc)
  calc
    ∫⁻ x, ENNReal.ofReal (A (|(ρ_ε ⋆[lsmul ℝ ℝ, μ] g) x| / c)) ∂μ
        = ∫⁻ x, ENNReal.ofReal (Φ ‖(ρ_ε ⋆[lsmul ℝ ℝ, μ] g) x‖) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simp only [Φ, Real.norm_eq_abs]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Φ ‖g x‖) ∂μ :=
          hΦ_conv.lintegral_ofReal_map_norm_convolution_le (μ := μ) hΦ_mono
            hρε_nn hρε_int hg_meas
    _ = ∫⁻ x, ENNReal.ofReal (A (|g x| / c)) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simp only [Φ, Real.norm_eq_abs]

/-- **`Lemma \ref{lema.reg}` (`arXiv:2502.07568v2`, Section 3)**: for any $N$-function `A`,
`u ∈ L^A(μ)`, smooth compactly supported probability kernel `ρ`, and `ε > 0`,
`fracEnergy A μ s (mollify μ ρ ε u) ≤ fracEnergy A μ s u`. -/
theorem fracEnergy_mollify_le {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂μ = 1) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    fracEnergy A μ s (mollify μ ρ ε u) ≤ fracEnergy A μ s u := by
  have hu_loc : LocallyIntegrable u μ := MemOrlicz.locallyIntegrable hA hu
  have hρε_cpt : HasCompactSupport (mollifierKernel ρ ε) :=
    hasCompactSupport_mollifierKernel hρ_cpt hε.ne'
  have hρε_cont : Continuous (mollifierKernel ρ ε) := (contDiff_mollifierKernel hρ_cd ε).continuous
  have hρε_nn : 0 ≤ᵐ[μ] mollifierKernel ρ ε :=
    Eventually.of_forall (mollifierKernel_nonneg hρ_nn hε.le)
  have hρε_int : ∫ x, mollifierKernel ρ ε x ∂μ = 1 :=
    integral_mollifierKernel hρ_cd.continuous hρ_int hε
  have huε_cont : Continuous (mollify μ ρ ε u) :=
    (hρε_cpt.contDiff_convolution_right (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip hu_loc
      (contDiff_mollifierKernel hρ_cd ε)).continuous
  rw [fracEnergy_eq_lintegral_shift hA huε_cont.aemeasurable,
    fracEnergy_eq_lintegral_shift hA hu.aestronglyMeasurable.aemeasurable]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun h ↦ ?_) zero_le
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  let g : E → ℝ := fun x ↦ u (x + h) - u x
  have hu_shift_mem : MemOrlicz (toYoungFunction A) (fun x ↦ u (x + h)) μ := by
    let e_add : E ≃ᵐ E := MeasurableEquiv.addRight h
    have he_add_mp : MeasurePreserving e_add μ μ := measurePreserving_add_right μ h
    refine memOrlicz_iff.2 ⟨((he_add_mp.aestronglyMeasurable_comp_iff
      e_add.measurableEmbedding).2 hu.aestronglyMeasurable), ?_⟩
    have heq_k : ∀ k : ℝ≥0, ∫⁻ x, toYoungFunction A (‖u (x + h)‖₊ / k) ∂μ =
        ∫⁻ y, toYoungFunction A (‖u y‖₊ / k) ∂μ := fun k ↦
      he_add_mp.lintegral_comp_emb e_add.measurableEmbedding
        (fun y ↦ toYoungFunction A (‖u y‖₊ / k))
    have heq : eLuxemburgNorm (toYoungFunction A) (fun x ↦ u (x + h)) μ =
        eLuxemburgNorm (toYoungFunction A) u μ := by
      simp only [eLuxemburgNorm_def, heq_k]
    rw [heq]
    exact hu.eLuxemburgNorm_lt_top
  have hg_loc : LocallyIntegrable g μ := (MemOrlicz.locallyIntegrable hA hu_shift_mem).sub hu_loc
  have hg_diff : ∀ x, mollify μ ρ ε u (x + h) - mollify μ ρ ε u x =
      (mollifierKernel ρ ε ⋆[lsmul ℝ ℝ, μ] g) x := fun x ↦ by
    rw [mollify_def, convolution_def, convolution_def, convolution_def]
    have hi1 : Integrable (fun t ↦ (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x + h - t))) μ :=
      hρε_cpt.convolutionExists_right _ hu_loc hρε_cont (x + h)
    have hi2 : Integrable (fun t ↦ (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x - t))) μ :=
      hρε_cpt.convolutionExists_right _ hu_loc hρε_cont x
    have hi_shift : Integrable
        (fun t ↦ (lsmul ℝ ℝ).flip (u (t + h)) (mollifierKernel ρ ε (x - t))) μ := by
      have h1 := ((measurePreserving_add_right μ h).integrable_comp hi1.aestronglyMeasurable).2 hi1
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      simp [add_sub_add_right_eq_sub]
    have h_int_shift : (∫ t, (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x + h - t)) ∂μ) =
        ∫ t, (lsmul ℝ ℝ).flip (u (t + h)) (mollifierKernel ρ ε (x - t)) ∂μ := by
      let e_add : E ≃ᵐ E := MeasurableEquiv.addRight h
      have he_add_mp : MeasurePreserving e_add μ μ := measurePreserving_add_right μ h
      have he_add_apply : ∀ t : E, e_add t = t + h := fun _ ↦ rfl
      calc
        (∫ t, (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x + h - t)) ∂μ)
            = ∫ t, (lsmul ℝ ℝ).flip (u (e_add t))
                (mollifierKernel ρ ε (x + h - e_add t)) ∂μ :=
              (he_add_mp.integral_comp'
                (fun t ↦ (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x + h - t)))).symm
        _ = ∫ t, (lsmul ℝ ℝ).flip (u (t + h)) (mollifierKernel ρ ε (x - t)) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
              dsimp only
              rw [he_add_apply, add_sub_add_right_eq_sub]
    rw [h_int_shift, ← integral_sub hi_shift hi2]
    let e_sub : E ≃ᵐ E := MeasurableEquiv.subLeft x
    have he_mp : MeasurePreserving e_sub μ μ := measurePreserving_sub_left' μ x
    have he_sub : ∀ t : E, e_sub t = x - t := fun _ ↦ rfl
    calc
      (∫ t, ((lsmul ℝ ℝ).flip (u (t + h)) (mollifierKernel ρ ε (x - t)) -
          (lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x - t))) ∂μ)
          = ∫ t, (lsmul ℝ ℝ) (mollifierKernel ρ ε (e_sub t)) (g (x - e_sub t)) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            simp only [he_sub, sub_sub_cancel, flip_apply, lsmul_apply, smul_eq_mul, g]
            ring
      _ = ∫ y, (lsmul ℝ ℝ) (mollifierKernel ρ ε y) (g (x - y)) ∂μ :=
            he_mp.integral_comp' (fun y ↦ (lsmul ℝ ℝ) (mollifierKernel ρ ε y) (g (x - y)))
  calc
    ∫⁻ x, ENNReal.ofReal (A (|mollify μ ρ ε u (x + h) - mollify μ ρ ε u x| / ‖h‖ ^ s)) ∂μ
        = ∫⁻ x, ENNReal.ofReal
            (A (|(mollifierKernel ρ ε ⋆[lsmul ℝ ℝ, μ] g) x| / ‖h‖ ^ s)) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [hg_diff x]
    _ ≤ ∫⁻ x, ENNReal.ofReal (A (|g x| / ‖h‖ ^ s)) ∂μ :=
          lintegral_ofReal_div_rpow_convolution_le hA hρε_nn hρε_int hg_loc.aestronglyMeasurable
            (Real.rpow_nonneg (norm_nonneg h) s)

end EnergyDecrease

/-! ### Gradient and modular bounds under mollification -/

section MollifyEnergyBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gradient of a mollification against a weak derivative**: if `u ∈ L^1_loc(μ)` admits weak
gradient `g` on `E` and `ρ ∈ C^∞_c(E)`, then for `ε > 0` and `x, v : E`,
`⟪∇ (mollify μ ρ ε u) x, v⟫ = ∫ y, mollifierKernel ρ ε (x - y) * ⟪g y, v⟫ ∂μ`. -/
theorem inner_gradient_mollify_eq {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu_loc : LocallyIntegrable u μ) {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε)
    (x v : E) :
    inner ℝ (gradient (mollify μ ρ ε u) x) v =
      ∫ y, mollifierKernel ρ ε (x - y) * inner ℝ (g y) v ∂μ := by
  let ρ_ε : E → ℝ := mollifierKernel ρ ε
  have hρε_cd : ContDiff ℝ (⊤ : ℕ∞) ρ_ε := contDiff_mollifierKernel hρ_cd ε
  have hρε_cpt : HasCompactSupport ρ_ε := hasCompactSupport_mollifierKernel hρ_cpt hε.ne'
  let L0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have h_fderiv : fderiv ℝ (mollify μ ρ ε u) x = (u ⋆[L0.precompR E, μ] fderiv ℝ ρ_ε) x := by
    rw [mollify_def]
    exact (hρε_cpt.hasFDerivAt_convolution_right L0 hu_loc
      (hρε_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)) x).fderiv
  have h_lhs : inner ℝ (gradient (mollify μ ρ ε u) x) v =
      ∫ y, fderiv ℝ ρ_ε (x - y) v * u y ∂μ := by
    rw [inner_gradient_left, h_fderiv, convolution_precompR_apply L0 hu_loc (hρε_cpt.fderiv ℝ)
      (hρε_cd.continuous_fderiv (by simp)) x v, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [L0]
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun y ↦ ρ_ε (x - y), hρε_cd.comp (contDiff_const.sub contDiff_id),
      hρε_cpt.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩
  have h_lineDeriv : ∀ y : E, lineDeriv ℝ (ψ : E → ℝ) y v = -fderiv ℝ ρ_ε (x - y) v := by
    intro y
    have h1 : HasFDerivAt ρ_ε (fderiv ℝ ρ_ε (x - y)) (x - y) :=
      (hρε_cd.differentiable (by simp) (x - y)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
      simpa [Pi.sub_def] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    have hcomp : HasFDerivAt (ψ : E → ℝ)
        ((fderiv ℝ ρ_ε (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y := h1.comp y h2
    have hld := (hcomp.hasLineDerivAt v).lineDeriv
    simpa using hld
  have h_ibp :=
    (TauCeti.hasWeakFDerivOn_iff.1 hg v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have h_neg : -∫ y, fderiv ℝ ρ_ε (x - y) v * u y ∂μ =
      -∫ y, ρ_ε (x - y) * inner ℝ (g y) v ∂μ := by
    calc
      -∫ y, fderiv ℝ ρ_ε (x - y) v * u y ∂μ
          = ∫ y, (-fderiv ℝ ρ_ε (x - y) v) * u y ∂μ := by
            rw [← integral_neg]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            ring
      _ = ∫ y, lineDeriv ℝ (ψ : E → ℝ) y v • u y ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [h_lineDeriv y, smul_eq_mul]
      _ = -∫ y, (ψ : E → ℝ) y • (innerSL ℝ (g y) v) ∂μ := h_ibp
      _ = -∫ y, ρ_ε (x - y) * inner ℝ (g y) v ∂μ := by
            refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
            dsimp only
            rw [smul_eq_mul, innerSL_apply_apply]
            rfl
  exact h_lhs.trans (neg_inj.1 h_neg)

/-- **Pointwise gradient norm bound under mollification**: under the hypotheses of
`inner_gradient_mollify_eq` with `0 ≤ ρ`,
`‖∇ (mollify μ ρ ε u) x‖ ≤ (mollifierKernel ρ ε ⋆[lsmul ℝ ℝ, μ] (fun z ↦ ‖g z‖)) x`. -/
theorem norm_gradient_mollify_le_convolution_norm {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu_loc : LocallyIntegrable u μ) {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) {ρ : E → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    (hρ_nn : ∀ y, 0 ≤ ρ y) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖gradient (mollify μ ρ ε u) x‖ ≤
      (mollifierKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun z ↦ ‖g z‖)) x := by
  let ρ_ε : E → ℝ := mollifierKernel ρ ε
  let w : E := gradient (mollify μ ρ ε u) x
  have hconv_eq : (ρ_ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun z ↦ ‖g z‖)) x =
      ∫ y, ρ_ε (x - y) * ‖g y‖ ∂μ := by
    rw [convolution_def]
    let e_sub : E ≃ᵐ E := MeasurableEquiv.subLeft x
    have he_mp : MeasurePreserving e_sub μ μ := measurePreserving_sub_left μ x
    have he_sub : ∀ t : E, e_sub t = x - t := fun _ ↦ rfl
    calc
      (∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ρ_ε t) ‖g (x - t)‖ ∂μ)
          = ∫ y, (ContinuousLinearMap.lsmul ℝ ℝ) (ρ_ε (e_sub y)) ‖g (x - e_sub y)‖ ∂μ :=
            (he_mp.integral_comp' (fun t ↦
              (ContinuousLinearMap.lsmul ℝ ℝ) (ρ_ε t) ‖g (x - t)‖)).symm
      _ = ∫ y, ρ_ε (x - y) * ‖g y‖ ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp [he_sub]
  rw [hconv_eq]
  by_cases hw : w = 0
  · change ‖w‖ ≤ ∫ y, ρ_ε (x - y) * ‖g y‖ ∂μ
    rw [hw, norm_zero]
    exact integral_nonneg fun y ↦
      mul_nonneg (mollifierKernel_nonneg hρ_nn hε.le _) (norm_nonneg _)
  have hρε_cd : ContDiff ℝ (⊤ : ℕ∞) ρ_ε := contDiff_mollifierKernel hρ_cd ε
  have hρε_cpt : HasCompactSupport ρ_ε := hasCompactSupport_mollifierKernel hρ_cpt hε.ne'
  have hg_loc : LocallyIntegrable g μ := locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_gradient
  have hi2 : Integrable (fun y ↦ ρ_ε (x - y) * ‖g y‖) μ := by
    have hi := hρε_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_gradient.norm) hρε_cd.continuous x
    refine hi.congr (Eventually.of_forall fun y ↦ ?_)
    simp
  have hi1 : Integrable (fun y ↦ ρ_ε (x - y) * inner ℝ (g y) w) μ := by
    have hm1 : AEStronglyMeasurable (fun y ↦ ρ_ε (x - y) * inner ℝ (g y) w) μ :=
      (hρε_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (((innerSL ℝ).flip w).continuous.comp_aestronglyMeasurable hg_loc.aestronglyMeasurable)
    refine (hi2.mul_const ‖w‖).mono' hm1 (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mollifierKernel_nonneg hρ_nn hε.le _), Real.norm_eq_abs,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (g y) w)
      (mollifierKernel_nonneg hρ_nn hε.le _)
  have hsq : ‖w‖ * ‖w‖ ≤ (∫ y, ρ_ε (x - y) * ‖g y‖ ∂μ) * ‖w‖ := by
    calc
      ‖w‖ * ‖w‖ = inner ℝ w w := by rw [real_inner_self_eq_norm_sq, sq]
      _ = ∫ y, ρ_ε (x - y) * inner ℝ (g y) w ∂μ :=
            inner_gradient_mollify_eq hu_loc hg hρ_cd hρ_cpt hε x w
      _ ≤ ∫ y, ρ_ε (x - y) * ‖g y‖ * ‖w‖ ∂μ := by
            refine integral_mono hi1 (hi2.mul_const ‖w‖) fun y ↦ ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (abs_real_inner_le_norm (g y) w))
              (mollifierKernel_nonneg hρ_nn hε.le _)
      _ = (∫ y, ρ_ε (x - y) * ‖g y‖ ∂μ) * ‖w‖ := integral_mul_const _ _
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.2 hw)

/-- **Classical limit energy of a mollification is at most the weak limit energy**: for any
$N$-function `A`, smooth compactly supported probability kernel `ρ`, `u ∈ L^1_loc(μ)`, and `ε > 0`,
`limitEnergyClassical A μ (mollify μ ρ ε u) ≤ limitEnergy A μ u`. -/
theorem limitEnergyClassical_mollify_le_limitEnergy {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_cpt : HasCompactSupport ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂μ = 1)
    {u : E → ℝ} (hu_loc : LocallyIntegrable u μ) {ε : ℝ} (hε : 0 < ε) :
    limitEnergyClassical A μ (mollify μ ρ ε u) ≤ limitEnergy A μ u := by
  rw [limitEnergy_def]
  refine le_iInf₂ fun g hg ↦ ?_
  by_cases hE : Subsingleton E
  · have h0 : limitEnergyClassical A μ (mollify μ ρ ε u) = 0 := by
      rw [limitEnergyClassical_def]
      have hgrad : ∀ x, gradient (mollify μ ρ ε u) x = 0 := fun _ ↦ Subsingleton.elim _ 0
      simp [hgrad, limitYoungFuncVec_zero A μ hA.map_zero]
    rw [h0]
    exact zero_le
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
    let A₀ : ℝ → ℝ := limitYoungFunc A μ e
    have hA₀ : IsNFunction A₀ := isNFunction_limitYoungFunc hA he
    have hA₀_conv : ConvexOn ℝ (Ici 0) A₀ :=
      ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ hA₀.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    have hA₀_mono : MonotoneOn A₀ (Ici 0) := hA₀.strictMonoOn_Ici.monotoneOn
    have hρε_nn : 0 ≤ᵐ[μ] mollifierKernel ρ ε :=
      Eventually.of_forall (mollifierKernel_nonneg hρ_nn hε.le)
    have hρε_int : ∫ x, mollifierKernel ρ ε x ∂μ = 1 :=
      integral_mollifierKernel hρ_cd.continuous hρ_int hε
    have hg_loc : LocallyIntegrable g μ :=
      locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_gradient
    have hg_norm_meas : AEStronglyMeasurable (fun z : E ↦ ‖g z‖) μ :=
      hg_loc.aestronglyMeasurable.norm
    rw [limitEnergyClassical_def]
    calc
      ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (gradient (mollify μ ρ ε u) x)) ∂μ
          = ∫⁻ x, ENNReal.ofReal (A₀ ‖gradient (mollify μ ρ ε u) x‖) ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            dsimp [A₀]
            rw [limitYoungFuncVec_eq_limitYoungFunc hA he]
      _ ≤ ∫⁻ x, ENNReal.ofReal
            (A₀ ‖(mollifierKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
              (fun z ↦ ‖g z‖)) x‖) ∂μ := by
            refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
            have hle := norm_gradient_mollify_le_convolution_norm hu_loc hg hρ_cd hρ_cpt hρ_nn hε x
            have hconv_nn : 0 ≤
                (mollifierKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
                  (fun z ↦ ‖g z‖)) x :=
              (norm_nonneg _).trans hle
            rw [Real.norm_of_nonneg hconv_nn]
            exact hA₀_mono (norm_nonneg _) hconv_nn hle
      _ ≤ ∫⁻ x, ENNReal.ofReal (A₀ ‖‖g x‖‖) ∂μ :=
            hA₀_conv.lintegral_ofReal_map_norm_convolution_le (μ := μ) hA₀_mono
              hρε_nn hρε_int hg_norm_meas
      _ = ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            dsimp [A₀]
            rw [abs_of_nonneg (norm_nonneg _), limitYoungFuncVec_eq_limitYoungFunc hA he]

/-- **Jensen modular inequality for mollifications**: for any $N$-function `A`, smooth compactly
supported probability kernel `ρ`, `u ∈ L^1_loc(μ)`, `ε > 0`, and `c ≥ 0`,
`∫⁻ x, ENNReal.ofReal (A (c * |mollify μ ρ ε u x|)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (A (c * |u x|)) ∂μ`
(`CFBS_arxiv.tex`, line 631). -/
theorem lintegral_nFunction_mollify_le {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂μ = 1)
    {u : E → ℝ} (hu_loc : LocallyIntegrable u μ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (A (c * |mollify μ ρ ε u x|)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (A (c * |u x|)) ∂μ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [hA.map_zero]
  have hρε_nn : 0 ≤ᵐ[μ] mollifierKernel ρ ε :=
    Eventually.of_forall (mollifierKernel_nonneg hρ_nn hε.le)
  have hρε_int : ∫ x, mollifierKernel ρ ε x ∂μ = 1 :=
    integral_mollifierKernel hρ_cd.continuous hρ_int hε
  have hmoll_eq : ∀ x, mollify μ ρ ε u x =
      (mollifierKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x := fun x ↦ by
    rw [mollify_def, convolution_def, convolution_def]
    let e_sub : E ≃ᵐ E := MeasurableEquiv.subLeft x
    have he_mp : MeasurePreserving e_sub μ μ := measurePreserving_sub_left μ x
    have he_sub : ∀ t : E, e_sub t = x - t := fun _ ↦ rfl
    calc
      (∫ t, (ContinuousLinearMap.lsmul ℝ ℝ).flip (u t) (mollifierKernel ρ ε (x - t)) ∂μ)
          = ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierKernel ρ ε (e_sub t))
              (u (x - e_sub t)) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            simp [he_sub]
      _ = ∫ y, (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierKernel ρ ε y) (u (x - y)) ∂μ :=
            he_mp.integral_comp' (fun y ↦
              (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierKernel ρ ε y) (u (x - y)))
  have hconv := lintegral_ofReal_div_rpow_convolution_le hA hρε_nn hρε_int
    hu_loc.aestronglyMeasurable (inv_nonneg.2 hc_pos.le)
  calc
    ∫⁻ x, ENNReal.ofReal (A (c * |mollify μ ρ ε u x|)) ∂μ
        = ∫⁻ x, ENNReal.ofReal
            (A (|(mollifierKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x| / c⁻¹)) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [hmoll_eq x, div_inv_eq_mul, mul_comm]
    _ ≤ ∫⁻ x, ENNReal.ofReal (A (|u x| / c⁻¹)) ∂μ := hconv
    _ = ∫⁻ x, ENNReal.ofReal (A (c * |u x|)) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [div_inv_eq_mul, mul_comm]

end MollifyEnergyBounds

/-! ### Weak-star lower semicontinuity along vanishing-radius mollifications -/

section MollifyLiminf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Local $L^1$ convergence of mollifications on compact sets**: for `u ∈ L^1_loc(μ)`, any
compact set `K`, and vanishing radii `ε m → 0` with `0 < ε m`,
`∫⁻ x in K, ‖mollify μ ρ (ε m) u x - u x‖ₑ ∂μ → 0`. -/
theorem tendsto_setLIntegral_enorm_mollify_sub {μ : Measure E}
    [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_cpt : HasCompactSupport ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂μ = 1)
    {u : E → ℝ} (hu : LocallyIntegrable u μ) {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m)
    (hε_tend : Tendsto ε atTop (𝓝 0)) {K : Set E} (hK : IsCompact K) :
    Tendsto (fun m ↦ ∫⁻ x in K, ‖mollify μ ρ (ε m) u x - u x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R > (0 : ℝ), tsupport ρ ⊆ Metric.closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hρ_cpt.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let S : Set E := Metric.cthickening R K
  have hS : IsCompact S := hK.cthickening
  let f : E → ℝ := S.indicator u
  have hf_int : Integrable f μ :=
    (hu.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  have h_congr :
      ∀ᶠ m in atTop, ∀ x ∈ K, mollify μ ρ (ε m) u x - u x = mollify μ ρ (ε m) f x - f x := by
    filter_upwards [hε_tend.eventually (Iio_mem_nhds zero_lt_one)] with m hm x hx
    dsimp only [f]
    rw [Set.indicator_of_mem (Metric.self_subset_cthickening K hx) u]
    refine congrArg (· - u x) ?_
    rw [mollify_def, mollify_def, convolution_def, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ S
    · simp [ht]
    · have hker : mollifierKernel ρ (ε m) (x - t) = 0 := by
        by_contra hne
        have hmem := tsupport_mollifierKernel_subset_closedBall hR_supp (hε_pos m)
          (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        apply ht
        refine Metric.mem_cthickening_of_dist_le _ x _ _ hx ?_
        rw [dist_eq_norm, norm_sub_rev]
        exact hmem.trans (mul_le_of_le_one_left hR_pos.le hm.le)
      simp [hker]
  let g : E → ℝ≥0∞ := fun y ↦ ∫⁻ x, ‖f (x - y) - f x‖ₑ ∂μ
  have hg_tend : Tendsto g (𝓝 0) (𝓝 0) := by
    have ht1 := ((memLp_one_iff_integrable.2 hf_int).tendsto_eLpNorm_comp_add_sub
      le_rfl ENNReal.one_ne_top).comp (by simpa using continuous_neg.tendsto (0 : E))
    refine ht1.congr fun y ↦ ?_
    dsimp only [Function.comp_def, g]
    have hf_sub_y : Integrable (fun x ↦ f (x + -y)) μ :=
      ((measurePreserving_add_right μ (-y)).integrable_comp hf_int.aestronglyMeasurable).2 hf_int
    have hmeas : AEStronglyMeasurable (fun x ↦ f (x + -y) - f x) μ :=
      (hf_sub_y.sub hf_int).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
    simp_rw [sub_eq_add_neg]
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ∞ with rfl | hη_top
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1
    (hg_tend.eventually (Iic_mem_nhds hη))
  have hεR : Tendsto (fun m ↦ ε m * R) atTop (𝓝 0) := by
    simpa using hε_tend.mul tendsto_const_nhds
  filter_upwards [h_congr, hεR.eventually (Iio_mem_nhds hδ_pos)] with m hm_congr hm_rad
  let ρ_m : E → ℝ := mollifierKernel ρ (ε m)
  have hρm_cpt : HasCompactSupport ρ_m := hasCompactSupport_mollifierKernel hρ_cpt (hε_pos m).ne'
  have hρm_cont : Continuous ρ_m := (contDiff_mollifierKernel hρ_cd (ε m)).continuous
  have hρm_nn : ∀ y, 0 ≤ ρ_m y := mollifierKernel_nonneg hρ_nn (hε_pos m).le
  have hρm_int : ∫ y, ρ_m y ∂μ = 1 := integral_mollifierKernel hρ_cd.continuous hρ_int (hε_pos m)
  have hρm_lint : ∫⁻ y, ENNReal.ofReal (ρ_m y) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hρm_cont.integrable_of_hasCompactSupport hρm_cpt) (Eventually.of_forall hρm_nn),
      hρm_int, ENNReal.ofReal_one]
  have hm_prod : AEMeasurable
      (fun p : E × E ↦ ENNReal.ofReal (ρ_m p.2) * ‖f (p.1 - p.2) - f p.1‖ₑ) (μ.prod μ) := by
    have hm1 : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (ρ_m p.2)) (μ.prod μ) :=
      (ENNReal.continuous_ofReal.comp (hρm_cont.comp continuous_snd)).aemeasurable
    have hm2 : AEMeasurable (fun p : E × E ↦ f (p.1 - p.2)) (μ.prod μ) :=
      hf_int.aemeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
    have hm3 : AEMeasurable (fun p : E × E ↦ f p.1) (μ.prod μ) :=
      hf_int.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact hm1.mul (hm2.sub hm3).eNorm
  have h_set_le : ∫⁻ x in K, ‖mollify μ ρ (ε m) u x - u x‖ₑ ∂μ ≤
      ∫⁻ x, ‖mollify μ ρ (ε m) f x - f x‖ₑ ∂μ :=
    (setLIntegral_congr_fun hK.measurableSet (fun x hx ↦ by rw [hm_congr x hx])).trans_le
      (setLIntegral_le_lintegral K _)
  have h_pt_le : ∀ x, ‖mollify μ ρ (ε m) f x - f x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (ρ_m y) * ‖f (x - y) - f x‖ₑ ∂μ := fun x ↦ by
    let e_sub : E ≃ᵐ E := MeasurableEquiv.subLeft x
    have he_mp : MeasurePreserving e_sub μ μ := measurePreserving_sub_left' μ x
    have he_sub : ∀ t : E, e_sub t = x - t := fun _ ↦ rfl
    have hi1 : Integrable (fun y ↦ ρ_m y * f (x - y)) μ := by
      have hf_sub : Integrable (fun y ↦ f (x - y)) μ :=
        (he_mp.integrable_comp hf_int.aestronglyMeasurable).2 hf_int
      obtain ⟨M_ρ, hM_ρ⟩ := hρm_cont.bounded_above_of_compact_support hρm_cpt
      exact hf_sub.bdd_mul hρm_cont.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM_ρ y)
    have hi2 : Integrable (fun y ↦ ρ_m y * f x) μ :=
      (hρm_cont.integrable_of_hasCompactSupport hρm_cpt).mul_const (f x)
    have hdiff : mollify μ ρ (ε m) f x - f x = ∫ y, ρ_m y * (f (x - y) - f x) ∂μ := by
      rw [mollify_def, convolution_def]
      have hconv_eq : (∫ t, (lsmul ℝ ℝ).flip (f t) (ρ_m (x - t)) ∂μ) =
          ∫ y, ρ_m y * f (x - y) ∂μ := by
        calc
          (∫ t, (lsmul ℝ ℝ).flip (f t) (ρ_m (x - t)) ∂μ)
              = ∫ t, ρ_m (e_sub t) * f (x - e_sub t) ∂μ := by
                refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
                simp only [he_sub, sub_sub_cancel, flip_apply, lsmul_apply, smul_eq_mul]
          _ = ∫ y, ρ_m y * f (x - y) ∂μ :=
                he_mp.integral_comp' (fun y ↦ ρ_m y * f (x - y))
      have hfx : f x = ∫ y, ρ_m y * f x ∂μ := by
        rw [integral_mul_const, hρm_int, one_mul]
      rw [hconv_eq]
      conv_lhs => rhs; rw [hfx]
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hdiff]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hρm_nn y)]
  calc
    ∫⁻ x in K, ‖mollify μ ρ (ε m) u x - u x‖ₑ ∂μ
        ≤ ∫⁻ x, ‖mollify μ ρ (ε m) f x - f x‖ₑ ∂μ := h_set_le
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ_m y) * ‖f (x - y) - f x‖ₑ ∂μ ∂μ := lintegral_mono h_pt_le
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ρ_m y) * ‖f (x - y) - f x‖ₑ ∂μ ∂μ :=
          lintegral_lintegral_swap hm_prod
    _ = ∫⁻ y, ENNReal.ofReal (ρ_m y) * g y ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y, ENNReal.ofReal (ρ_m y) * η ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball (0 : E) δ
          · rw [Metric.mem_ball, dist_zero_right] at hy
            exact mul_le_mul_of_nonneg_left
              (hδ_ball (by rwa [dist_zero_right])) zero_le
          · have hnot : y ∉ tsupport ρ_m := fun hmem ↦ hy (by
              have hb := tsupport_mollifierKernel_subset_closedBall hR_supp
                (hε_pos m) hmem
              rw [Metric.mem_closedBall, dist_zero_right] at hb
              rw [Metric.mem_ball, dist_zero_right]
              exact hb.trans_lt hm_rad)
            simp [ρ_m, image_eq_zero_of_notMem_tsupport hnot]
    _ = η := by rw [lintegral_mul_const' _ _ hη_top, hρm_lint, one_mul]

/-- **Lower semicontinuity of the limit energy along vanishing-radius mollifications**:
for any $N$-function `A`, `u ∈ L^A(μ)`, smooth compactly supported probability kernel `ρ`, and
`ε_m > 0` with `ε_m → 0`,
`limitEnergy A μ u ≤ liminf_{m→∞} limitEnergyClassical A μ (mollify μ ρ (ε m) u)`. -/
theorem limitEnergy_le_liminf_limitEnergyClassical_mollify {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρ_cpt : HasCompactSupport ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x ∂μ = 1)
    {u : E → ℝ} (hu : MemOrlicz (toYoungFunction A) u μ) {ε : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < ε m) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    limitEnergy A μ u ≤
      liminf (fun m ↦ limitEnergyClassical A μ (mollify μ ρ (ε m) u)) atTop := by
  by_cases hE : Subsingleton E
  · have hg0 : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ ((0 : E → E) x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      rw [Subsingleton.elim v 0]
      exact (TauCeti.hasWeakLineDerivOn_zero_direction
        ((MemOrlicz.locallyIntegrable hA hu).locallyIntegrableOn
          (s := (⊤ : Opens E)))).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
    rw [limitEnergy_eq_of_hasWeakFDerivOn (A := A) hg0]
    have h0 : (∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ ((0 : E → E) x)) ∂μ) = 0 := by
      simp [limitYoungFuncVec_zero A μ hA.map_zero]
    rw [h0]
    exact bot_le
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
    let A₀ : ℝ → ℝ := limitYoungFunc A μ e
    have hA₀ : IsNFunction A₀ := isNFunction_limitYoungFunc hA he
    have hFactA₀ : Fact (IsNFunction A₀) := ⟨hA₀⟩
    set L : ℝ≥0∞ := liminf (fun m ↦ limitEnergyClassical A μ (mollify μ ρ (ε m) u)) atTop
    rcases eq_or_ne L ∞ with hL_top | hL_fin
    · rw [hL_top]; exact le_top
    let P : ℕ → ℕ → Prop := fun n m ↦
      limitEnergyClassical A μ (mollify μ ρ (ε m) u) < L + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
    have hfreq : ∀ n : ℕ, ∃ᶠ m in atTop, P n m := by
      intro n
      refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
      have hne : (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        rw [ne_eq, ENNReal.coe_eq_zero]
        exact inv_ne_zero (Nat.cast_add_one_ne_zero n)
      exact ENNReal.lt_add_right hL_fin hne
    have h_ex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n (φ n) := by
      have hstep : ∀ (n k : ℕ), ∃ m > k, P n m := fun n k ↦ by
        obtain ⟨m, hmP, hkm⟩ := ((hfreq n).and_eventually (eventually_gt_atTop k)).exists
        exact ⟨m, hkm, hmP⟩
      choose next hnext_gt hnext_P using hstep
      let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev ↦ next (n + 1) prev)
      refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ hnext_gt (n + 1) (φ n), fun n ↦ ?_⟩
      cases n with
      | zero => exact hnext_P 0 0
      | succ n => exact hnext_P (n + 1) (φ n)
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := h_ex
    let M₀ : ℝ≥0 := L.toNNReal + 1
    have hM₀_ge : ∀ n : ℕ,
        limitEnergyClassical A μ (mollify μ ρ (ε (φ n)) u) ≤ (M₀ : ℝ≥0∞) := fun n ↦ by
      refine (hφ_lt n).le.trans ?_
      have h1 : ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      calc
        L + (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ L + 1 :=
          add_le_add_right (ENNReal.coe_le_coe.2 h1) L
        _ = (M₀ : ℝ≥0∞) := by simp [M₀, ENNReal.coe_toNNReal hL_fin]
    let u_n : ℕ → E → ℝ := fun n ↦ mollify μ ρ (ε (φ n)) u
    let g_n : ℕ → E → E := fun n ↦ gradient (u_n n)
    have hu_n_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u_n n) := fun n ↦
      (hasCompactSupport_mollifierKernel hρ_cpt (hε_pos (φ n)).ne').contDiff_convolution_right
        (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip (MemOrlicz.locallyIntegrable hA hu)
        (contDiff_mollifierKernel hρ_cd (ε (φ n)))
    have hg_n_cont : ∀ n, Continuous (g_n n) := fun n ↦
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hu_n_cd n).continuous_fderiv (by simp))
    have hmod_eq : ∀ n, orliczModular (toYoungFunction A₀) (g_n n) μ =
        limitEnergyClassical A μ (u_n n) := fun n ↦ by
      rw [orliczModular_def, limitEnergyClassical_def]
      refine lintegral_congr fun x ↦ ?_
      rw [toYoungFunction_apply, coe_nnNorm, limitYoungFuncVec_eq_limitYoungFunc hA he]
    let c₀ : ℝ≥0 := ⟨max (M₀ : ℝ) 1, le_trans zero_le_one (le_max_right _ _)⟩
    have hc₀1 : (1 : ℝ) ≤ (c₀ : ℝ) := le_max_right _ _
    have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀1
    have hg_n_norm : ∀ n, eLuxemburgNorm (toYoungFunction A₀) (g_n n) μ ≤ (c₀ : ℝ≥0∞) := fun n ↦ by
      rw [eLuxemburgNorm_le_coe_iff hA₀.isYoungFunction (hg_n_cont n).aestronglyMeasurable hc₀_pos]
      calc
        ∫⁻ x, toYoungFunction A₀ (‖g_n n x‖₊ / c₀) ∂μ
            ≤ ∫⁻ x, ((c₀⁻¹ : ℝ≥0) : ℝ≥0∞) * toYoungFunction A₀ ‖g_n n x‖₊ ∂μ :=
              lintegral_mono fun x ↦ by
                simpa [div_eq_inv_mul] using hA₀.isYoungFunction.map_mul_le
                  (inv_le_one_of_one_le₀ (NNReal.coe_le_coe.1 hc₀1)) ‖g_n n x‖₊
        _ = ((c₀⁻¹ : ℝ≥0) : ℝ≥0∞) * orliczModular (toYoungFunction A₀) (g_n n) μ := by
              rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
        _ ≤ ((c₀⁻¹ : ℝ≥0) : ℝ≥0∞) * (M₀ : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_left (hmod_eq n ▸ hM₀_ge n) zero_le
        _ ≤ 1 := by
              rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
              push_cast
              have hc₀_gt : (0 : ℝ) < (c₀ : ℝ) := NNReal.coe_pos.2 hc₀_pos
              rw [inv_mul_le_iff₀ hc₀_gt, mul_one]
              exact le_max_left _ _
    have hg_n_mem : ∀ n, MemOrlicz (toYoungFunction A₀) (g_n n) μ := fun n ↦
      memOrlicz_iff.2 ⟨(hg_n_cont n).aestronglyMeasurable,
        (hg_n_norm n).trans_lt ENNReal.coe_lt_top⟩
    let G_n : ℕ → OrliczSpace E A₀ μ := fun n ↦ (hg_n_mem n).toOrliczSpace (g_n n)
    have hG_bdd : ∀ n, ‖G_n n‖ ≤ (c₀ : ℝ) := fun n ↦ by
      rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def]
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hg_n_norm n)
    obtain ⟨ψ, G₀, hψ_mono, hG_wstar⟩ :=
      OrliczSpace.exists_subseq_weakStar_tendsto (Φ := A₀) (μ := μ) ⟨(c₀ : ℝ), hG_bdd⟩
    let g₀ : E → E := G₀
    have hg₀_weak : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g₀ x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance,
        (MemOrlicz.locallyIntegrable hA hu).locallyIntegrableOn (s := (⊤ : Opens E)), ?_,
        fun φ_t ↦ ?_⟩
      · have hg₀_loc : LocallyIntegrable g₀ μ :=
          MemOrlicz.locallyIntegrable hA₀ (OrliczSpace.memOrlicz G₀)
        intro x _
        exact ⟨Metric.ball x 1, nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one),
          (((innerSL ℝ).flip v).integrable_comp
            ((hg₀_loc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
              Metric.ball_subset_closedBall))⟩
      · let K : Set E := tsupport (φ_t : E → ℝ)
        have hK : IsCompact K := φ_t.hasCompactSupport
        let dφ : E → ℝ := fun x ↦ lineDeriv ℝ (φ_t : E → ℝ) x v
        have hdφ_eq : dφ = fun x ↦ fderiv ℝ (φ_t : E → ℝ) x v := funext fun x ↦
          (φ_t.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        have hdφ_cont : Continuous dφ := by
          rw [hdφ_eq]
          exact (φ_t.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        have hdφ_cpt : HasCompactSupport dφ := by
          rw [hdφ_eq]
          exact (φ_t.hasCompactSupport.fderiv ℝ).comp_left (g := fun f : E →L[ℝ] ℝ ↦ f v) rfl
        obtain ⟨C_φ, hC_φ⟩ := hdφ_cont.bounded_above_of_compact_support hdφ_cpt
        let C₀ : ℝ := max C_φ 0
        have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
        have hdφ_bound : ∀ x, |dφ x| ≤ C₀ := fun x ↦
          (hC_φ x).trans (le_max_left _ _)
        have hdφ_supp : ∀ x, x ∉ K → dφ x = 0 := fun x hx ↦
          TauCeti.lineDeriv_of_notMem_tsupport hx v
        have h_lhs_tend : Tendsto (fun k ↦ ∫ x, dφ x • u_n (ψ k) x ∂μ) atTop
            (𝓝 (∫ x, dφ x • u x ∂μ)) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          have ht_moll := tendsto_setLIntegral_enorm_mollify_sub hρ_cd hρ_cpt hρ_nn hρ_int
            (MemOrlicz.locallyIntegrable hA hu) (fun k ↦ hε_pos (φ (ψ k)))
            (hε_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hK
          let η : ℝ≥0∞ := ENNReal.ofReal (δ / (2 * (C₀ + 1)))
          have hη : 0 < η := ENNReal.ofReal_pos.2 (by positivity)
          obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht_moll η hη)
          refine ⟨N, fun k hk ↦ ?_⟩
          have hu_loc : LocallyIntegrable u μ := MemOrlicz.locallyIntegrable hA hu
          have hun_loc : LocallyIntegrable (u_n (ψ k)) μ :=
            (hu_n_cd (ψ k)).continuous.locallyIntegrable
          have hint_dφ : ∀ {w_fn : E → ℝ}, LocallyIntegrable w_fn μ →
              Integrable (fun x ↦ dφ x • w_fn x) μ := fun {w_fn} hw_loc ↦ by
            have heq : (fun x ↦ dφ x • w_fn x) = K.indicator (fun x ↦ dφ x • w_fn x) :=
              funext fun x ↦ by
                by_cases hx : x ∈ K
                · simp [hx]
                · simp [hx, hdφ_supp x hx]
            rw [heq]
            have h_on : IntegrableOn (fun x ↦ dφ x • w_fn x) K μ :=
              (hw_loc.integrableOn_isCompact hK).bdd_mul hdφ_cont.aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by
                  simpa [Real.norm_eq_abs] using hdφ_bound x)
            exact h_on.integrable_indicator hK.measurableSet
          have hi_un : Integrable (fun x ↦ dφ x • u_n (ψ k) x) μ := hint_dφ hun_loc
          have hi_u : Integrable (fun x ↦ dφ x • u x) μ := hint_dφ hu_loc
          rw [Real.dist_eq, ← integral_sub hi_un hi_u]
          have hset_int : (∫ x, (dφ x • u_n (ψ k) x - dφ x • u x) ∂μ) =
              ∫ x in K, (dφ x • u_n (ψ k) x - dφ x • u x) ∂μ := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
            simp [hdφ_supp x hx]
          rw [hset_int]
          have hmeas_k : AEStronglyMeasurable (fun x ↦ u_n (ψ k) x - u x) (μ.restrict K) :=
            (hun_loc.integrableOn_isCompact hK).aestronglyMeasurable.sub
              (hu_loc.integrableOn_isCompact hK).aestronglyMeasurable
          have h_norm_le : ‖∫ x in K, (dφ x • u_n (ψ k) x - dφ x • u x) ∂μ‖ ≤
              C₀ * (∫⁻ x in K, ‖u_n (ψ k) x - u x‖ₑ ∂μ).toReal := by
            calc
              ‖∫ x in K, (dφ x • u_n (ψ k) x - dφ x • u x) ∂μ‖
                  ≤ ∫ x in K, ‖dφ x • u_n (ψ k) x - dφ x • u x‖ ∂μ :=
                    norm_integral_le_integral_norm _
              _ ≤ ∫ x in K, C₀ * ‖u_n (ψ k) x - u x‖ ∂μ := by
                    refine setIntegral_mono_on ((hi_un.sub hi_u).norm.integrableOn)
                      (((hun_loc.integrableOn_isCompact hK).sub
                        (hu_loc.integrableOn_isCompact hK)).norm.const_mul C₀)
                      hK.measurableSet fun x _ ↦ ?_
                    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_right (hdφ_bound x) (norm_nonneg _)
              _ = C₀ * ∫ x in K, ‖u_n (ψ k) x - u x‖ ∂μ := integral_const_mul _ _
              _ = C₀ * (∫⁻ x in K, ‖u_n (ψ k) x - u x‖ₑ ∂μ).toReal := by
                    congr 1
                    exact integral_norm_eq_lintegral_eNorm hmeas_k
          have h_enorm_lt : (∫⁻ x in K, ‖u_n (ψ k) x - u x‖ₑ ∂μ).toReal ≤ δ / (2 * (C₀ + 1)) := by
            have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN k hk)
            rwa [ENNReal.toReal_ofReal (by positivity)] at hle
          calc
            ‖∫ x in K, (dφ x • u_n (ψ k) x - dφ x • u x) ∂μ‖
                ≤ C₀ * (δ / (2 * (C₀ + 1))) :=
                  h_norm_le.trans (mul_le_mul_of_nonneg_left h_enorm_lt hC₀_nn)
            _ < δ := by
                  have hC_lt : C₀ / (C₀ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
                  have hrew : C₀ * (δ / (2 * (C₀ + 1))) = (δ / 2) * (C₀ / (C₀ + 1)) := by
                    field_simp
                  rw [hrew]
                  nlinarith
        let w_t : E → E := fun x ↦ (φ_t : E → ℝ) x • v
        have hw_t_cont : Continuous w_t := φ_t.continuous.smul continuous_const
        have hw_t_cpt : HasCompactSupport w_t := φ_t.hasCompactSupport.smul_right
        obtain ⟨M_w, hM_w⟩ := hw_t_cont.bounded_above_of_compact_support hw_t_cpt
        have hw_t_mem : MemOrlicz (toYoungFunction (nComplement A₀)) w_t μ :=
          (memOrliczHeart_of_bdd_support hA₀.nComplement hw_t_cont.aestronglyMeasurable
            hK.measurableSet hK.measure_lt_top.ne (le_trans (norm_nonneg _) (hM_w 0)) hM_w
            (fun x hx ↦ by simp [w_t, image_eq_zero_of_notMem_tsupport hx])).memOrlicz
              hA₀.nComplement
        have hw_t_cl : hw_t_mem.toOrliczSpace w_t ∈ orliczClosure E (nComplement A₀) μ :=
          mem_orliczClosure_of_ae_bound_of_support hK.measurableSet hK.measure_lt_top.ne
            (le_trans (norm_nonneg _) (hM_w 0))
            ((OrliczSpace.coeFn_toOrliczSpace hw_t_mem).mono fun x hx ↦ hx ▸ hM_w x)
            ((OrliczSpace.coeFn_toOrliczSpace hw_t_mem).mono fun x hx hxK ↦ by
              rw [hx]; simp [w_t, image_eq_zero_of_notMem_tsupport hxK])
        have h_rhs_tend : Tendsto (fun k ↦ -∫ x, (φ_t : E → ℝ) x • (innerSL ℝ (g_n (ψ k) x) v) ∂μ)
            atTop (𝓝 (-∫ x, (φ_t : E → ℝ) x • (innerSL ℝ (g₀ x) v) ∂μ)) := by
          refine Tendsto.neg ?_
          have hw_pair := hG_wstar ⟨hw_t_mem.toOrliczSpace w_t, hw_t_cl⟩
          have hlim_eq : (∫ x, ⟪(G₀ : E → E) x, (⟨hw_t_mem.toOrliczSpace w_t, hw_t_cl⟩ :
              orliczClosure E (nComplement A₀) μ).1 x⟫_ℝ ∂μ) =
              ∫ x, (φ_t : E → ℝ) x • (innerSL ℝ (g₀ x) v) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [OrliczSpace.coeFn_toOrliczSpace hw_t_mem] with x hx2
            rw [hx2]
            simp [g₀, w_t, innerSL_apply_apply, real_inner_smul_right, mul_comm]
          rw [hlim_eq] at hw_pair
          refine hw_pair.congr fun k ↦ ?_
          refine integral_congr_ae ?_
          filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_n_mem (ψ k)),
            OrliczSpace.coeFn_toOrliczSpace hw_t_mem] with x hx1 hx2
          dsimp only [G_n]
          rw [hx1, hx2]
          simp [w_t, innerSL_apply_apply, real_inner_smul_right, mul_comm]
        have h_eq_k : ∀ k, ∫ x, dφ x • u_n (ψ k) x ∂μ =
            -∫ x, (φ_t : E → ℝ) x • (innerSL ℝ (g_n (ψ k) x) v) ∂μ := fun k ↦ by
          have hw_k := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
            (μ := μ) (Ω := (⊤ : Opens E)) ((hu_n_cd (ψ k)).of_le (by simp)).contDiffOn
          exact ((TauCeti.hasWeakFDerivOn_iff.1 hw_k)
            v).integral_lineDeriv_smul_eq_neg_integral_smul φ_t
        exact tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr fun k ↦ (h_eq_k k).symm)
    rw [limitEnergy_eq_of_hasWeakFDerivOn (A := A) hg₀_weak]
    have hmod_g₀ : (∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g₀ x)) ∂μ) =
        orliczModular (toYoungFunction A₀) G₀ μ := by
      rw [orliczModular_def]
      refine lintegral_congr fun x ↦ ?_
      rw [toYoungFunction_apply, coe_nnNorm, limitYoungFuncVec_eq_limitYoungFunc hA he]
    rw [hmod_g₀]
    refine (OrliczSpace.orliczModular_le_liminf_of_weakStar (hΦ := ⟨hA₀⟩) hG_wstar).trans ?_
    have hmod_Gn : ∀ k, orliczModular (toYoungFunction A₀) (G_n (ψ k)) μ =
        limitEnergyClassical A μ (u_n (ψ k)) := fun k ↦ by
      rw [orliczModular_congr_ae (OrliczSpace.coeFn_toOrliczSpace (hg_n_mem (ψ k))), hmod_eq]
    simp_rw [hmod_Gn]
    have h_add_tend :
        Tendsto (fun k : ℕ ↦ L + (((ψ k + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 L) := by
      have h0 : Tendsto (fun k : ℕ ↦ (((ψ k + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_nhds_zero]
        intro η hη
        rcases eq_or_ne η ∞ with rfl | hη_top
        · exact Eventually.of_forall fun _ ↦ le_top
        have hpos : (0 : ℝ) < η.toNNReal := ENNReal.toNNReal_pos hη.ne' hη_top
        obtain ⟨N, hN⟩ := exists_nat_gt (η.toNNReal : ℝ)⁻¹
        refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
        have hle_k : (N : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.2 (hk.trans (hψ_mono.id_le k))
        have hinv : ((ψ k : ℝ) + 1)⁻¹ ≤ η.toNNReal := by
          rw [inv_le_comm₀ (by positivity) hpos]
          linarith
        calc
          (((ψ k + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (((ψ k : ℝ) + 1)⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos (by positivity)]
            simp [ENNReal.ofReal_add]
          _ ≤ ENNReal.ofReal (η.toNNReal : ℝ) := ENNReal.ofReal_le_ofReal hinv
          _ = η := by simp [ENNReal.coe_toNNReal hη_top]
      simpa using tendsto_const_nhds.add h0
    exact (liminf_le_liminf (Eventually.of_forall fun k ↦ (hφ_lt (ψ k)).le)).trans_eq
      h_add_tend.liminf_eq

end MollifyLiminf

end Papers.arxiv_2502_07568
