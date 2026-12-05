module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.SymF

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# PSF Joint Continuity, Paraxial Box, and Local Stationarity (`prop:localstationarity`)

Establishes joint continuity and axial bounds for `pointSpreadFunction3D`, the anisotropic
paraxial box `paraxialBox`, and the repaired quantitative local stationarity theorem
(`prop:localstationarity`) with $\varepsilon^{-1}$-rescaled group action for `arXiv:2505.07566`
under standard Lean axioms.

## Main declarations

* `isBounded_piIcc`, `continuousOn_pointSpreadFunction3D_prod`,
  `norm_pointSpreadFunction3D_le_of_axial`, `integrableOn_psf_norm_of_axial`,
  `integrableOn_rescaledField_mul_psf_of_axial`: joint continuity, axial bounds, and integrability.
* `paraxialBox`, `paraxialBox_def`, `mem_paraxialBox_iff`, `isClosed_paraxialBox`,
  `measurableSet_paraxialBox`, `add_mem_paraxialBox_add`, `volume_paraxialBox`,
  `volume_real_paraxialBox`: anisotropic paraxial focal box API.
* `ae_ae_rescaledField_add`, `prop_localstationarity`, `prop_localstationarity_dualFocalSpot`:
  repaired quantitative local stationarity with $\varepsilon^{-1}$-rescaled group action,
  $O(\eta^{3/2})$ interior error, dual-focal-spot truncation, and boundary-collar remainders.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 4.4, Proposition `\label{prop:localstationarity}` (`L1051--1077`).

## Formalization notes

In `prop:localstationarity` (`L1056`, `L1074`), stationarity of `rescaledField ε n` shifts the
underlying realization by `(ε⁻¹ • h) +ᵥ ϖ` rather than `h +ᵥ ϖ`, and cutting off to the
paraxial focal box produces explicit exterior-domain and boundary-collar terms
(`prop_localstationarity`).
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D
local notation "pInv" => paraxialMapInv
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-- Boundedness of any subset of a closed coordinate box $[a, b]^d$ in $\mathbb{R}^d$. -/
theorem isBounded_piIcc {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hS : ∀ u ∈ S, ∀ i : Fin d, u i ∈ Icc a b) : Bornology.IsBounded S := by
  let B := max |a| |b| + 1
  refine isBounded_iff_forall_norm_le.mpr ⟨d * B, fun u hu ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have hna : -max |a| |b| ≤ a := neg_le.mp ((neg_le_abs a).trans (le_max_left _ _))
  have hsum : ∑ i : Fin d, (u i) ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi : |u i| ≤ B := (abs_le.mpr ⟨hna.trans (hS u hu i).1,
      (hS u hu i).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩).trans
        (by dsimp only [B]; linarith)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc ∑ i : Fin d, (u i) ^ 2 ≤ d * B ^ 2 := by simpa using hsum
    _ ≤ (d * B) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · norm_num
        · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [sq_nonneg B]

private lemma volume_real_probeCube (d : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume.real (probeCube d ℓ) = (2 * ℓ) ^ d := by
  have heq : probeCube d ℓ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Icc (fun _ : Fin d ↦ -ℓ) (fun _ : Fin d ↦ ℓ) := by
    ext u; simp only [mem_probeCube_iff, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and
  rw [Measure.real, heq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [sub_neg_eq_add, ← two_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hℓ]

private lemma axialCoord_ge_dist_probeEmbed {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 3)) (xr : EuclideanSpace ℝ (Fin 2)) (hx : δ ≤ axialCoord x) :
    δ ≤ dist x (probeEmbed xr) ∧ x ≠ probeEmbed xr := by
  have hax_eq : axialCoord x = axialCoord (x - probeEmbed xr) := by
    rw [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial, sub_zero]
  have h1 : δ ≤ ‖x - probeEmbed xr‖ :=
    hx.trans (hax_eq ▸ (le_abs_self _).trans (abs_axialCoord_le_norm _))
  have hne : x ≠ probeEmbed xr := fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith
  exact ⟨by simpa [dist_eq_norm] using h1, hne⟩

private lemma continuousOn_hg3_probeEmbed
    {U : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ)
    {k : ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hk : Continuous k) (hx : Continuous x)
    (hax : ∀ p ∈ (U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      δ ≤ axialCoord (x p)) :
    ContinuousOn (fun p ↦ hg3 (k p) (x p) (probeEmbed p.2))
      ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hpr : Continuous fun p : ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) ↦ (‖x p - probeEmbed p.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp
      (hx.sub ((isometry_probeEmbed 2).continuous.comp continuous_snd)).norm
  have hex : ContinuousOn (fun p : ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) ↦ cexp (cI * ((k p : ℝ) : ℂ) *
      (‖x p - probeEmbed p.2‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x p - probeEmbed p.2‖ : ℂ)))
      ((U ×ˢ univ) ×ˢ univ) :=
    ((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hk)).mul
      hpr)).continuousOn).div (continuous_const.mul hpr).continuousOn fun p hp ↦ by
        have hne := (axialCoord_ge_dist_probeEmbed hδ (x p) p.2 (hax p hp)).2
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  exact hex.congr fun p hp ↦
    HelmholtzPDE.helmholtzGreen3D_eq_of_ne (k p)
      (axialCoord_ge_dist_probeEmbed hδ (x p) p.2 (hax p hp)).2

private lemma continuousOn_psf_inner_ball (ℓ cStar c : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ)
    (hU_ax : ∀ p ∈ U, δ ≤ axialCoord p.1 ∧ δ ≤ axialCoord p.2) :
    ContinuousOn (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
      ∫ xr in probeCube 2 ℓ, hg3 (q.2 / c) q.1.1 (probeEmbed xr) *
        starRingEnd ℂ (hg3 (q.2 / cStar) q.1.2 (probeEmbed xr))) (U ×ˢ univ) := by
  have hG_joint : ContinuousOn (fun p : ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      hg3 (p.1.2 / c) p.1.1.1 (probeEmbed p.2) *
        starRingEnd ℂ (hg3 (p.1.2 / cStar) p.1.1.2 (probeEmbed p.2)))
      ((U ×ˢ univ) ×ˢ univ) :=
    (continuousOn_hg3_probeEmbed hδ (continuous_snd.comp continuous_fst |>.div_const c)
      (continuous_fst.comp continuous_fst |>.comp continuous_fst)
      fun p hp ↦ (hU_ax _ hp.1.1).1).mul
      (Complex.continuous_conj.continuousOn.comp
        (continuousOn_hg3_probeEmbed hδ (continuous_snd.comp continuous_fst |>.div_const cStar)
          (continuous_snd.comp continuous_fst |>.comp continuous_fst)
          fun p hp ↦ (hU_ax _ hp.1.1).2) fun _ _ ↦ mem_univ _)
  have _ : IsFiniteMeasure (volume.restrict (probeCube 2 ℓ)) :=
    isFiniteMeasure_restrict.mpr
      (isBounded_piIcc fun _ h i ↦ (mem_probeCube_iff.mp h) i).measure_lt_top.ne
  refine continuousOn_of_dominated (μ := volume.restrict (probeCube 2 ℓ))
    (bound := fun _ ↦ (4 * Real.pi * δ)⁻¹ ^ 2)
    (fun q hq ↦ (continuousOn_univ.mp (hG_joint.comp (Continuous.continuousOn
      (continuous_const.prodMk continuous_id)) fun xr _ ↦ ⟨hq, mem_univ xr⟩)).aestronglyMeasurable)
    (fun q hq ↦ .of_forall fun xr ↦ ?_) (integrable_const _) (.of_forall fun xr ↦
      hG_joint.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun q hq ↦ ⟨hq, mem_univ xr⟩)
  rw [norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul
    (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hδ
      (axialCoord_ge_dist_probeEmbed hδ _ xr (hU_ax q.1 hq.1).1).1)
    (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hδ
      (axialCoord_ge_dist_probeEmbed hδ _ xr (hU_ax q.1 hq.1).2).1)
    (norm_nonneg _) (by positivity)

private lemma continuousOn_pointSpreadFunction3D_on (ℓ : ℝ) {Bset : Set ℝ} {Rw' : ℝ}
    (hB_sub : Bset ⊆ closedBall 0 Rw') (hB_fin : volume Bset < ⊤) (cStar c : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ)
    (hU_ax : ∀ p ∈ U, δ ≤ axialCoord p.1 ∧ δ ≤ axialCoord p.2) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      pointSpreadFunction3D ℓ Bset cStar c p.1 p.2) U := by
  have hJ_cont := continuousOn_psf_inner_ball ℓ cStar c hδ hU_ax
  have hP_bdd : Bornology.IsBounded (probeCube 2 ℓ) :=
    isBounded_piIcc fun _ h i ↦ (mem_probeCube_iff.mp h) i
  let CJ : ℝ := (4 * Real.pi * δ)⁻¹ ^ 2 * volume.real (probeCube 2 ℓ)
  have _ : IsFiniteMeasure (volume.restrict Bset) := isFiniteMeasure_restrict.mpr hB_fin.ne
  have hJp : ∀ p ∈ U, Continuous fun w : ℝ ↦ ∫ xr in probeCube 2 ℓ,
      hg3 (w / c) p.1 (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) p.2 (probeEmbed xr)) :=
    fun p hp ↦ continuousOn_univ.mp (hJ_cont.comp (Continuous.continuousOn
      (continuous_const.prodMk continuous_id)) fun w _ ↦ ⟨hp, mem_univ w⟩)
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      pointSpreadFunction3D ℓ Bset cStar c p.1 p.2) =
    fun p ↦ ∫ w in Bset, ((w ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 ℓ,
      hg3 (w / c) p.1 (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) p.2 (probeEmbed xr))) ^ 2
    from funext fun p ↦ pointSpreadFunction3D_apply ℓ Bset cStar c p.1 p.2]
  refine continuousOn_of_dominated (μ := volume.restrict Bset) (bound := fun _ ↦ Rw' ^ 2 * CJ ^ 2)
    (fun p hp ↦ ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul
      ((hJp p hp).pow 2)).aestronglyMeasurable)
    (fun p hp ↦ ?_) (integrable_const _) (.of_forall fun w ↦ continuousOn_const.mul ((hJ_cont.comp
      (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun p hp ↦ ⟨hp, mem_univ w⟩).pow 2))
  filter_upwards [(ae_restrict_mem measurableSet_closedBall).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono hB_sub le_rfl))] with w hw
  have hw_le : w ^ 2 ≤ Rw' ^ 2 := by
    simpa [sq_abs, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg w)
      (by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hw) 2
  have hJ_le : ‖∫ xr in probeCube 2 ℓ, hg3 (w / c) p.1 (probeEmbed xr) *
      starRingEnd ℂ (hg3 (w / cStar) p.2 (probeEmbed xr))‖ ≤ CJ := by
    refine norm_setIntegral_le_of_norm_le_const hP_bdd.measure_lt_top fun xr _ ↦ ?_
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul
      (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hδ
        (axialCoord_ge_dist_probeEmbed hδ _ xr (hU_ax p hp).1).1)
      (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hδ
        (axialCoord_ge_dist_probeEmbed hδ _ xr (hU_ax p hp).2).1)
      (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
  exact mul_le_mul hw_le (pow_le_pow_left₀ (norm_nonneg _) hJ_le 2)
    (by positivity) (by positivity)

/-- **Joint continuity of `pointSpreadFunction3D`**: on the open half-space product
$\{z \mid z^\parallel > 0\} \times \{y \mid y^\parallel > 0\}$, $(z, y) \mapsto F^c(z, y)$ is
jointly continuous whenever the bandwidth set `Bset` is bounded. -/
theorem continuousOn_pointSpreadFunction3D_prod (ℓ : ℝ) {Bset : Set ℝ}
    (hB : Bornology.IsBounded Bset) (cStar c : ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      pointSpreadFunction3D ℓ Bset cStar c p.1 p.2)
      ({z : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord z} ×ˢ
        {y : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord y}) := by
  have hS_open : IsOpen ({z : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord z} ×ˢ
      {y : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord y}) := by
    rw [show ({z : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord z} ×ˢ
        {y : EuclideanSpace ℝ (Fin 3) | 0 < axialCoord y}) =
        {z : EuclideanSpace ℝ (Fin 3) | 0 < z (Fin.last 2)} ×ˢ
        {y : EuclideanSpace ℝ (Fin 3) | 0 < y (Fin.last 2)} by
      ext ⟨z, y⟩; simp [axialCoord_apply]]
    exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last 2))).prod
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last 2)))
  rw [hS_open.continuousOn_iff]
  rintro ⟨z0, y0⟩ ⟨hz0, hy0⟩
  have hz0' : 0 < axialCoord z0 := hz0
  have hy0' : 0 < axialCoord y0 := hy0
  let δ := min (axialCoord z0) (axialCoord y0) / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let U : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := ball z0 δ ×ˢ ball y0 δ
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hU_ax : ∀ p ∈ U, δ ≤ axialCoord p.1 ∧ δ ≤ axialCoord p.2 := fun p hp ↦ by
    have hz := (abs_axialCoord_le_norm (p.1 - z0)).trans (mem_ball_iff_norm.mp hp.1).le
    have hy := (abs_axialCoord_le_norm (p.2 - y0)).trans (mem_ball_iff_norm.mp hp.2).le
    rw [axialCoord_sub] at hz hy
    have hzδ : δ ≤ axialCoord z0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hyδ : δ ≤ axialCoord y0 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hy).1]⟩
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.mp hB
  let Rw' := max Rw 0
  have hB_sub : Bset ⊆ closedBall 0 Rw' := fun w hw ↦
    mem_closedBall_zero_iff.mpr ((Real.norm_eq_abs w ▸ hRw w hw).trans (le_max_left _ _))
  have hF_cont_U := continuousOn_pointSpreadFunction3D_on ℓ hB_sub hB.measure_lt_top cStar c hδ
    hU_ax
  exact hF_cont_U.continuousAt
    (hU_open.mem_nhds ⟨mem_ball_self (x := z0) hδ, mem_ball_self (x := y0) hδ⟩)

/-- Uniform bound on `pointSpreadFunction3D` when `0 ≤ ℓ`, `Bset ⊆ Icc 0 wMax`, and
$z^\parallel \ge z_{\min} > 0$, $y^\parallel \ge y_{\min} > 0$. -/
theorem norm_pointSpreadFunction3D_le_of_axial {ℓ wMax zMin yMin : ℝ}
    (hℓ : 0 ≤ ℓ) (hwMax : 0 ≤ wMax) {Bset : Set ℝ} (hB : Bset ⊆ Icc 0 wMax)
    (hzMin : 0 < zMin) (hyMin : 0 < yMin) (cStar c : ℝ)
    {z y : EuclideanSpace ℝ (Fin 3)} (hz : zMin ≤ axialCoord z) (hy : yMin ≤ axialCoord y) :
    ‖pointSpreadFunction3D ℓ Bset cStar c z y‖ ≤
      wMax ^ 3 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2 := by
  rw [pointSpreadFunction3D_apply]
  have hvol_B : volume Bset < ⊤ :=
    (measure_mono hB).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hreal_B : volume.real Bset ≤ wMax := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hwMax]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hB).trans_eq (by rw [Real.volume_Icc, sub_zero]))
  have hP_bdd : Bornology.IsBounded (probeCube 2 ℓ) :=
    isBounded_piIcc fun _ h i ↦ (mem_probeCube_iff.mp h) i
  have hax_d : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ m : ℝ, 0 < m → m ≤ axialCoord x →
      ∀ xr : EuclideanSpace ℝ (Fin 2), m ≤ dist x (probeEmbed xr) := fun x m _ hx xr ↦ by
    rw [dist_eq_norm]
    exact hx.trans (by
      simpa [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial] using
        le_trans (le_abs_self _) (abs_axialCoord_le_norm (x - probeEmbed xr)))
  have hle : ∀ w ∈ Bset, ‖((w ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 ℓ,
      hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2‖ ≤
      wMax ^ 2 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2 :=
      fun w hw ↦ by
    have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
      exact pow_le_pow_left₀ (hB hw).1 (hB hw).2 2
    have hJ : ‖∫ xr in probeCube 2 ℓ, hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))‖ ≤
        4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹ := by
      refine (norm_setIntegral_le_of_norm_le_const hP_bdd.measure_lt_top
        (C := (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) fun xr _ ↦ ?_).trans_eq ?_
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hzMin
            (hax_d z _ hzMin hz xr))
          (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hyMin (hax_d y _ hyMin hy xr))
          (norm_nonneg _) (by positivity)
      · rw [volume_real_probeCube 2 hℓ]; ring
    rw [norm_mul, norm_pow]
    exact mul_le_mul hw2 (pow_le_pow_left₀ (norm_nonneg _) hJ 2) (by positivity) (by positivity)
  calc _ ≤ (wMax ^ 2 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2) *
        volume.real Bset :=
      norm_setIntegral_le_of_norm_le_const hvol_B
        (C := wMax ^ 2 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2) hle
    _ ≤ (wMax ^ 2 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2) * wMax :=
        mul_le_mul_of_nonneg_left hreal_B (by positivity)
    _ = _ := by ring

/-- Integrability of $\lVert F^c(z_0, \cdot) \rVert$ on a bounded measurable domain $D$ when
$z_0^\parallel \ge z_{\min} > 0$ and $y^\parallel \ge y_{\min} > 0$ for all $y \in D$. -/
theorem integrableOn_psf_norm_of_axial {ℓ wMax zMin yMin : ℝ} (hℓ : 0 ≤ ℓ) (hwMax : 0 ≤ wMax)
    {Bset : Set ℝ} (hB : Bset ⊆ Icc 0 wMax) (hzMin : 0 < zMin) (hyMin : 0 < yMin)
    (cStar c : ℝ) {D : Set (EuclideanSpace ℝ (Fin 3))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) (hD_ax : ∀ y ∈ D, yMin ≤ axialCoord y)
    {z0 : EuclideanSpace ℝ (Fin 3)} (hz0 : zMin ≤ axialCoord z0) :
    IntegrableOn (fun y ↦ ‖pointSpreadFunction3D ℓ Bset cStar c z0 y‖) D := by
  have hF_cont := continuousOn_pointSpreadFunction3D_prod ℓ
    ((Metric.isBounded_Icc 0 wMax).subset hB) cStar c
  have hFc : ContinuousOn (pointSpreadFunction3D ℓ Bset cStar c z0) D := hF_cont.comp
    (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun y hy ↦
    ⟨hzMin.trans_le hz0, hyMin.trans_le (hD_ax y hy)⟩
  have hMF : ∀ y ∈ D, ‖pointSpreadFunction3D ℓ Bset cStar c z0 y‖ ≤
      wMax ^ 3 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2 :=
    fun y hy ↦ norm_pointSpreadFunction3D_le_of_axial hℓ hwMax hB hzMin hyMin cStar c hz0
      (hD_ax y hy)
  have _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  exact Integrable.of_bound (hFc.norm.aestronglyMeasurable hD_meas) _
    ((ae_restrict_mem hD_meas).mono fun y hy ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hMF y hy)

/-- Integrability of $(n_\varepsilon(\cdot, \varpi') - n^\star) F^c(z_0, \cdot)$ on $D$ for
bounded stationary fields when $z_0^\parallel \ge z_{\min} > 0$ and $y^\parallel \ge y_{\min} > 0$.
-/
theorem integrableOn_rescaledField_mul_psf_of_axial {ℓ wMax zMin yMin : ℝ} (hℓ : 0 ≤ ℓ)
    (hwMax : 0 ≤ wMax) {Bset : Set ℝ} (hB : Bset ⊆ Icc 0 wMax) (hzMin : 0 < zMin)
    (hyMin : 0 < yMin) (cStar c : ℝ) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    (hD_ax : ∀ y ∈ D, yMin ≤ axialCoord y) {z0 : EuclideanSpace ℝ (Fin 3)}
    (hz0 : zMin ≤ axialCoord z0) {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin 3)) Ω] {P : Measure Ω}
    {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar : ℝ} (M ε : ℝ)
    (hn_stat : IsStationaryField P n) (hn_bdd : ∀ x ϖ, |n x ϖ - nStar| ≤ M)
    (hM : 0 ≤ M) (ϖ' : Ω) :
    IntegrableOn (fun y ↦ ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) *
      pointSpreadFunction3D ℓ Bset cStar c z0 y) D := by
  have hF_cont := continuousOn_pointSpreadFunction3D_prod ℓ
    ((Metric.isBounded_Icc 0 wMax).subset hB) cStar c
  have hFc : ContinuousOn (pointSpreadFunction3D ℓ Bset cStar c z0) D := hF_cont.comp
    (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun y hy ↦
    ⟨hzMin.trans_le hz0, hyMin.trans_le (hD_ax y hy)⟩
  have hMF : ∀ y ∈ D, ‖pointSpreadFunction3D ℓ Bset cStar c z0 y‖ ≤
      wMax ^ 3 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2 :=
    fun y hy ↦ norm_pointSpreadFunction3D_le_of_axial hℓ hwMax hB hzMin hyMin cStar c hz0
      (hD_ax y hy)
  have _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  have hm_res : Measurable fun y ↦ ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) := by
    simp only [rescaledField_def]
    exact Complex.continuous_ofReal.measurable.comp (((isStationaryField_iff.mp hn_stat).1.comp
      ((measurable_const_smul ε⁻¹).prodMk measurable_const)).sub measurable_const)
  refine Integrable.of_bound ((hm_res.aestronglyMeasurable.mono_measure
    Measure.restrict_le_self).mul (hFc.aestronglyMeasurable hD_meas))
    (M * (wMax ^ 3 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin)⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2)) ?_
  filter_upwards [ae_restrict_mem hD_meas] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rescaledField_apply]
  exact mul_le_mul (hn_bdd _ _) (hMF y hy) (norm_nonneg _) hM

/-- Anisotropic paraxial focal box around `y0` with transverse half-width $\eta^{1/2} R$ and
axial half-width $\eta R$. -/
def paraxialBox (η : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | (∀ i : Fin 2, (y - y0) i.castSucc ∈ Icc (-(Real.sqrt η * R)) (Real.sqrt η * R)) ∧
    (y - y0) (Fin.last 2) ∈ Icc (-(η * R)) (η * R)}

/-- Unfolding identity for `paraxialBox`. -/
theorem paraxialBox_def (η : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    paraxialBox η y0 R =
      {y | (∀ i : Fin 2, (y - y0) i.castSucc ∈ Icc (-(Real.sqrt η * R)) (Real.sqrt η * R)) ∧
        (y - y0) (Fin.last 2) ∈ Icc (-(η * R)) (η * R)} := by rw [paraxialBox]

/-- Membership characterization for `paraxialBox`. -/
@[simp, grind =] theorem mem_paraxialBox_iff {η : ℝ} {y0 y : EuclideanSpace ℝ (Fin 3)} {R : ℝ} :
    y ∈ paraxialBox η y0 R ↔
      (∀ i : Fin 2, (y - y0) i.castSucc ∈ Icc (-(Real.sqrt η * R)) (Real.sqrt η * R)) ∧
      (y - y0) (Fin.last 2) ∈ Icc (-(η * R)) (η * R) := by rw [paraxialBox]; rfl

/-- `paraxialBox` is closed. -/
theorem isClosed_paraxialBox (η : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    IsClosed (paraxialBox η y0 R) := by
  rw [show paraxialBox η y0 R = (⋂ i : Fin 2, (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (y - y0) (Fin.castSucc i)) ⁻¹' Icc (-(Real.sqrt η * R)) (Real.sqrt η * R)) ∩
      ((fun y : EuclideanSpace ℝ (Fin 3) ↦ (y - y0) (Fin.last 2)) ⁻¹' Icc (-(η * R)) (η * R)) by
    ext y; simp]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage
    ((PiLp.continuous_apply 2 _ (Fin.castSucc i)).comp (continuous_id.sub continuous_const))).inter
    (isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ (Fin.last 2)).comp
      (continuous_id.sub continuous_const)))

/-- `paraxialBox` is measurable. -/
theorem measurableSet_paraxialBox (η : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    MeasurableSet (paraxialBox η y0 R) := (isClosed_paraxialBox η y0 R).measurableSet

/-- Translation equivariance of `paraxialBox`. -/
theorem add_mem_paraxialBox_add (η : ℝ) (y0 y h : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    y + h ∈ paraxialBox η (y0 + h) R ↔ y ∈ paraxialBox η y0 R := by
  simp only [mem_paraxialBox_iff, add_sub_add_right_eq_sub]

/-- Extended-real volume of `paraxialBox η y0 R` equals $\mathrm{ofReal}((2 R)^3 \eta^2)$. -/
theorem volume_paraxialBox {η : ℝ} (hη : 0 ≤ η) (y0 : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) : volume (paraxialBox η y0 R) = ENNReal.ofReal ((2 * R) ^ 3 * η ^ 2) := by
  let a : Fin 3 → ℝ := ![-(Real.sqrt η * R), -(Real.sqrt η * R), -(η * R)]
  let b : Fin 3 → ℝ := ![Real.sqrt η * R, Real.sqrt η * R, η * R]
  have hpre : paraxialBox η y0 R = (fun y ↦ y - y0) ⁻¹'
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Icc a b) := by
    ext y; simp only [mem_paraxialBox_iff, mem_preimage, mem_Icc, Pi.le_def, a, b]
    constructor <;> intro h
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
        first | exact (h.1 0).1 | exact (h.1 1).1 | exact h.2.1 |
          exact (h.1 0).2 | exact (h.1 1).2 | exact h.2.2
    · refine ⟨fun i ↦ ?_, ⟨h.1 2, h.2 2⟩⟩
      fin_cases i <;> [exact ⟨h.1 0, h.2 0⟩; exact ⟨h.1 1, h.2 1⟩]
  rw [hpre, (measurePreserving_sub_right volume y0).measure_preimage
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measurable
      isClosed_Icc.measurableSet).nullMeasurableSet),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_three]
  have hs0 : b 0 - a 0 = 2 * R * Real.sqrt η := by simp [a, b]; ring
  have hs1 : b 1 - a 1 = 2 * R * Real.sqrt η := by simp [a, b]; ring
  have hs2 : b 2 - a 2 = 2 * R * η := by simp [a, b]; ring
  rw [hs0, hs1, hs2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; calc 2 * R * Real.sqrt η * (2 * R * Real.sqrt η) * (2 * R * η)
      = (2 * R) ^ 3 * ((Real.sqrt η * Real.sqrt η) * η) := by ring
    _ = (2 * R) ^ 3 * η ^ 2 := by rw [Real.mul_self_sqrt hη, sq]

/-- Real volume of `paraxialBox η y0 R` equals $(2 R)^3 \eta^2$ for $\eta \ge 0$ and $R \ge 0$. -/
theorem volume_real_paraxialBox {η : ℝ} (hη : 0 ≤ η) (y0 : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) : volume.real (paraxialBox η y0 R) = (2 * R) ^ 3 * η ^ 2 := by
  rw [Measure.real, volume_paraxialBox hη y0 hR, ENNReal.toReal_ofReal (by positivity)]

private lemma norm_rTr_le_of_mem_paraxialBox {η : ℝ} (hη : 0 < η)
    {y0 y : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 ≤ R) (hy : y ∈ paraxialBox η y0 R) :
    ‖rTr η y‖ ≤ ‖rTr η y0‖ + 2 * R := by
  have hdiff : ‖rTr η y - rTr η y0‖ ≤ 2 * R := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcomp : ∀ i : Fin 2, (rTr η y i - rTr η y0 i) ^ 2 ≤ R ^ 2 := fun i ↦ by
      have hi := (mem_paraxialBox_iff.mp hy).1 i
      have hleR : |rTr η y i - rTr η y0 i| ≤ R := by
        rw [show rTr η y i - rTr η y0 i = (Real.sqrt η)⁻¹ * (y - y0) i.castSucc by
            simp [rescaledTransverse_coord, mul_sub], abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hη))]
        calc _ ≤ (Real.sqrt η)⁻¹ * (Real.sqrt η * R) :=
              mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hi.1, hi.2⟩)
                (inv_nonneg.mpr (Real.sqrt_nonneg η))
          _ = R := by field_simp [Real.sqrt_ne_zero'.mpr hη]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hleR 2
    have h0 := hcomp 0; have h1 := hcomp 1
    simp only [PiLp.sub_apply] at h0 h1 ⊢; nlinarith [sq_nonneg R]
  calc ‖rTr η y‖ = ‖(rTr η y - rTr η y0) + rTr η y0‖ := by rw [sub_add_cancel]
    _ ≤ ‖rTr η y - rTr η y0‖ + ‖rTr η y0‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Joint Fubini shift lemma: for a stationary random field `n`, for almost every realization
$\varpi$, the spatial shift `y ↦ y + h` agrees almost everywhere on $\mathbb{R}^d$ with the
group action `(ε⁻¹ • h) +ᵥ ϖ`. -/
theorem ae_ae_rescaledField_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hn_stat : IsStationaryField P n)
    {ε : ℝ} (_hε : ε ≠ 0) (h : EuclideanSpace ℝ (Fin d))
    (hv_meas : Measurable (fun ϖ : Ω ↦ (ε⁻¹ • h) +ᵥ ϖ)) :
    ∀ᵐ ϖ ∂P, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      rescaledField ε n (y + h) ϖ = rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (E × Ω) :=
    {p | rescaledField ε n (p.1 + h) p.2 = rescaledField ε n p.1 ((ε⁻¹ • h) +ᵥ p.2)}
  have hm := (isStationaryField_iff.mp hn_stat).1
  have hS_meas : MeasurableSet S := measurableSet_eq_fun
    (by simp only [rescaledField_def]; exact hm.comp (((measurable_const_smul ε⁻¹).comp
      (measurable_fst.add_const h)).prodMk measurable_snd))
    (by simp only [rescaledField_def]; exact hm.comp (((measurable_const_smul ε⁻¹).comp
      measurable_fst).prodMk (hv_meas.comp measurable_snd)))
  have hprod : ∀ᵐ p ∂((volume : Measure E).prod P), p ∈ S := by
    rw [ae_iff]; change ((volume : Measure E).prod P) Sᶜ = 0
    rw [Measure.prod_apply hS_meas.compl]
    have hzero : ∀ y : E, P (Prod.mk y ⁻¹' S)ᶜ = 0 := fun y ↦ by
      have hz : ∀ᵐ ϖ ∂P, Prod.mk y ϖ ∈ S := by
        filter_upwards [(isStationaryField_iff.mp hn_stat).2 (ε⁻¹ • y) (ε⁻¹ • h)] with ϖ hϖ
        simpa [S, rescaledField_apply, smul_add] using hϖ
      change P (Prod.mk y ⁻¹' S)ᶜ = 0
      exact ae_iff.mp hz
    simp [hzero]
  exact (Measure.ae_ae_comm hS_meas).mp (Measure.ae_ae_of_ae_prod hprod)

/-- **Repaired quantitative local stationarity (`prop:localstationarity`)**: for any bounded
measurable domain $D$ with $y^\parallel \ge y_{\min} > 0$, stationary $M$-bounded random field $n$,
and shift $h = \varphi_c^{-1}(\eta \Delta z)$, shifting the imaging point to $\varphi_c(y_0) +
\eta \Delta z$ equals evaluating at $\varphi_c(y_0)$ under the $\varepsilon^{-1}$-rescaled group
shift $(\varepsilon^{-1} h) +ᵥ \varpi$, up to an $O(M \eta^{3/2})$ interior error over the
paraxial box and explicit exterior-box and boundary-collar remainders. -/
theorem prop_localstationarity {c cStar ℓ0 w_max yMin R0 R ΔR : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hw_max : 0 ≤ w_max)
    (hyMin : 0 < yMin) (hR0 : 0 ≤ R0) (hR : 0 ≤ R) (hΔR : 0 ≤ ΔR) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ η0 ≤ 1 ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max →
      ∀ η ∈ Ioo 0 η0, ∀ (D : Set (EuclideanSpace ℝ (Fin 3))),
        MeasurableSet D → Bornology.IsBounded D → (∀ y ∈ D, yMin ≤ axialCoord y) →
        ∀ (y0 Δz : EuclideanSpace ℝ (Fin 3)),
          ‖rTr η y0‖ ≤ R0 → yMin ≤ axialCoord y0 → ‖Δz‖ ≤ ΔR →
          ∀ {Ω : Type*} [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin 3)) Ω]
            {P : Measure Ω} [IsProbabilityMeasure P]
            {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M ε : ℝ},
            IsStationaryField P n → (∀ x ϖ, |n x ϖ - nStar| ≤ M) → 0 ≤ M → ε ≠ 0 →
            Measurable (fun ϖ : Ω ↦ (ε⁻¹ • pInv c cStar (η • Δz)) +ᵥ ϖ) →
            let ℓ := Real.sqrt η * ℓ0
            let Bset := (fun w ↦ w / η) '' B0set
            let z := pMap c cStar y0
            let h := pInv c cStar (η • Δz)
            let Fshift := pointSpreadFunction3D ℓ Bset cStar c (z + η • Δz)
            let Fref := pointSpreadFunction3D ℓ Bset cStar c z
            ∀ᵐ ϖ ∂P,
              ‖(∫ y in D, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) -
                (∫ y in D, ((rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) *
                  Fref y)‖ ≤
                C * M * η ^ (3 / 2 : ℝ) +
                  M * (∫ y in D \ paraxialBox η (y0 + h) R, ‖Fshift y‖) +
                  M * (∫ y in D \ paraxialBox η y0 R, ‖Fref y‖) +
                  M * (∫ y in D \ ((· + (-h)) ⁻¹' D), ‖Fshift y‖) +
                  M * (∫ y in D \ ((· + h) ⁻¹' D), ‖Fref y‖) := by
  let V := ((cStar / c) ^ 2 + cStar / c) * ΔR; let Rsym := R0 + 2 * R + V
  obtain ⟨Csym, η1, hCsym, hη1, hη1_le, hsym⟩ :=
    lem_symF hc hcStar hℓ0 hw_max (show 0 < yMin / 2 by positivity) (show 0 ≤ Rsym by positivity)
      hΔR
  let η0 := min η1 ((min (yMin / 2) ((c / cStar) * yMin / 2)) / max (max R (max V ΔR)) 1)
  refine ⟨Csym * (2 * R) ^ 3, η0, by positivity, lt_min hη1 (div_pos (lt_min (by positivity)
    (by positivity)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))),
    (min_le_left _ _).trans hη1_le,
    fun B0set hB0 η hη D hD_meas hD_bdd hD_ax y0 Δz hy0P hy0A hΔz Ω _ _ P _ n nStar M ε
      hn_stat hn_bdd hM hε hv_meas ↦ ?_⟩
  let ℓ := Real.sqrt η * ℓ0; let Bset := (fun w ↦ w / η) '' B0set
  let z : EuclideanSpace ℝ (Fin 3) := pMap c cStar y0
  let h : EuclideanSpace ℝ (Fin 3) := pInv c cStar (η • Δz)
  let Fshift := pointSpreadFunction3D ℓ Bset cStar c (z + η • Δz)
  let Fref := pointSpreadFunction3D ℓ Bset cStar c z
  have hη_in1 : η ∈ Ioo 0 η1 := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hmx : 0 < max (max R (max V ΔR)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_le := hη.2.le.trans (min_le_right _ _)
  have hηΔ : η * ΔR ≤ (c / cStar) * yMin / 2 := calc
    η * ΔR ≤ (((c / cStar) * yMin / 2) / max (max R (max V ΔR)) 1) *
        max (max R (max V ΔR)) 1 := by
      have h1 : η ≤ ((c / cStar) * yMin / 2) / max (max R (max V ΔR)) 1 :=
        hη_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) hmx.le)
      have h2 : ΔR ≤ max (max R (max V ΔR)) 1 :=
        ((le_max_right V ΔR).trans (le_max_right R _)).trans (le_max_left _ _)
      gcongr
    _ = (c / cStar) * yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hz_ax : (c / cStar) * yMin ≤ axialCoord z := by
    simp only [z, axialCoord_paraxialMap]
    exact mul_le_mul_of_nonneg_left hy0A (div_pos hc hcStar).le
  have hzsh_ax : (c / cStar) * yMin / 2 ≤ axialCoord (z + η • Δz) := by
    simp only [axialCoord_add, axialCoord_smul]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ((abs_axialCoord_le_norm Δz).trans hΔz)).1
      hη.1.le
    dsimp only [z] at hz_ax; linarith
  have hBset_sub : Bset ⊆ Icc 0 (w_max / η) := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸
    ⟨div_nonneg (hB0 hw).1 hη.1.le, div_le_div_of_nonneg_right (hB0 hw).2 hη.1.le⟩
  have hFshift_int : IntegrableOn (fun y ↦ ‖Fshift y‖) D := integrableOn_psf_norm_of_axial
    (mul_nonneg (Real.sqrt_nonneg η) hℓ0.le) (div_nonneg hw_max hη.1.le) hBset_sub
    (by positivity) hyMin cStar c hD_meas hD_bdd hD_ax hzsh_ax
  have hqF_int1 : ∀ ϖ', IntegrableOn (fun y ↦ ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) *
      Fshift y) D := fun ϖ' ↦
    integrableOn_rescaledField_mul_psf_of_axial (mul_nonneg (Real.sqrt_nonneg η) hℓ0.le)
      (div_nonneg hw_max hη.1.le) hBset_sub (by positivity) hyMin cStar c hD_meas hD_bdd
      hD_ax hzsh_ax M ε hn_stat hn_bdd hM ϖ'
  have hFref_int : IntegrableOn (fun y ↦ ‖Fref y‖) D := integrableOn_psf_norm_of_axial
    (mul_nonneg (Real.sqrt_nonneg η) hℓ0.le) (div_nonneg hw_max hη.1.le) hBset_sub
    (by positivity) hyMin cStar c hD_meas hD_bdd hD_ax ((half_le_self (by positivity)).trans hz_ax)
  have hqF_int2 : ∀ ϖ', IntegrableOn (fun y ↦ ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) *
      Fref y) D := fun ϖ' ↦
    integrableOn_rescaledField_mul_psf_of_axial (mul_nonneg (Real.sqrt_nonneg η) hℓ0.le)
      (div_nonneg hw_max hη.1.le) hBset_sub (by positivity) hyMin cStar c hD_meas hD_bdd
      hD_ax ((half_le_self (by positivity)).trans hz_ax) M ε hn_stat hn_bdd hM ϖ'
  let D_fwd := (· + (-h)) ⁻¹' D; let D_back := (· + h) ⁻¹' D
  let Ω0 := paraxialBox η y0 R; let Ωh := paraxialBox η (y0 + h) R
  let A_shift := D_fwd ∩ Ωh; let A_ref := D_back ∩ Ω0
  have hDfwd_m : MeasurableSet D_fwd := (measurable_id.add_const (-h)) hD_meas
  have hDback_m : MeasurableSet D_back := (measurable_id.add_const h) hD_meas
  have hAs_m : MeasurableSet A_shift := hDfwd_m.inter (measurableSet_paraxialBox η _ R)
  have hAr_m : MeasurableSet A_ref := hDback_m.inter (measurableSet_paraxialBox η _ R)
  have hpre_eq : (· + h) ⁻¹' (D ∩ A_shift) = D ∩ A_ref := by
    ext y'; simp only [mem_preimage, mem_inter_iff, A_shift, A_ref, D_fwd, D_back, Ω0, Ωh,
      add_mem_paraxialBox_add, add_neg_cancel_right]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3⟩
  filter_upwards [ae_ae_rescaledField_add hn_stat hε h hv_meas] with ϖ hϖ
  have hsp1 : (∫ y in D, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) =
      (∫ y in D ∩ A_shift, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) +
      (∫ y in D \ A_shift, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hD_meas.diff hAs_m), inter_union_sdiff D A_shift]
    · exact (hqF_int1 ϖ).mono_set inter_subset_left
    · exact (hqF_int1 ϖ).mono_set sdiff_subset
  have hsp2 : (∫ y in D, ((rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fref y) =
      (∫ y in D ∩ A_ref, ((rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fref y) +
      (∫ y in D \ A_ref, ((rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fref y) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hD_meas.diff hAr_m), inter_union_sdiff D A_ref]
    · exact (hqF_int2 _).mono_set inter_subset_left
    · exact (hqF_int2 _).mono_set sdiff_subset
  have hchg : (∫ y in D ∩ A_shift, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) =
      ∫ y' in D ∩ A_ref, ((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) *
        Fshift (y' + h) := by
    rw [← (measurePreserving_add_right volume h).setIntegral_preimage_emb
      (Homeomorph.addRight h).measurableEmbedding
      (fun y ↦ ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) (D ∩ A_shift), hpre_eq]
    exact setIntegral_congr_ae (hD_meas.inter hAr_m)
      (hϖ.mono fun y' hy' _ ↦ by rw [hy'])
  have hcore_int1 : IntegrableOn (fun y' ↦
      ((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fshift (y' + h)) (D ∩ A_ref) := by
    have h1 := (hqF_int1 ϖ).mono_set (inter_subset_left (t := A_shift))
    rw [← (measurePreserving_add_right volume h).integrableOn_comp_preimage
      (Homeomorph.addRight h).measurableEmbedding, hpre_eq] at h1
    exact h1.congr ((ae_restrict_of_ae hϖ).mono fun y' hy' ↦ by
      dsimp only [Function.comp_apply]; rw [hy'])
  have hcore : ‖(∫ y' in D ∩ A_ref, ((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) *
        Fshift (y' + h)) -
      (∫ y' in D ∩ A_ref, ((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fref y')‖ ≤
      (Csym * (2 * R) ^ 3) * M * η ^ (3 / 2 : ℝ) := by
    rw [← integral_sub hcore_int1 ((hqF_int2 _).mono_set inter_subset_left)]
    have hvol_le : volume.real (D ∩ A_ref) ≤ (2 * R) ^ 3 * η ^ 2 :=
      (measureReal_mono (inter_subset_right.trans inter_subset_right)
        (by rw [volume_paraxialBox hη.1.le y0 hR]; exact ENNReal.ofReal_lt_top.ne)).trans_eq
        (volume_real_paraxialBox hη.1.le y0 hR)
    have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
    have hle_pt : ∀ y' ∈ D ∩ A_ref,
        ‖((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fshift (y' + h) -
          ((rescaledField ε n y' ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) * Fref y'‖ ≤
        M * (Csym * η ^ (-(1 / 2 : ℝ))) := fun y' hy' ↦ by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, rescaledField_apply]
      have htr_h : ‖rTr η h‖ ≤ V := by
        have htr_eq : rTr η h = Real.sqrt η • transverseProj (pInv c cStar Δz) := by
          rw [show h = 0 + η • pInv c cStar Δz by
              simp only [h, paraxialMapInv_apply, paraxialMap_smul, zero_add],
            rescaledTransverse_add_smul hη.1, rescaledTransverse_apply, transverseProj_zero,
            smul_zero, zero_add]
        rw [htr_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η)]
        exact (mul_le_mul (Real.sqrt_le_one.mpr ((hη.2.le).trans
          ((min_le_left _ _).trans hη1_le))) ((norm_transverseProj_le_norm _).trans
          (norm_paraxialMapInv_le hc hcStar hΔR hΔz)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul V)
      have hyh_tr : ‖rTr η (y' + h)‖ ≤ Rsym := by
        have h1 := norm_rTr_le_of_mem_paraxialBox hη.1 hR
          ((add_mem_paraxialBox_add η y0 y' h R).mpr hy'.2.2)
        have h2 : ‖rTr η (y0 + h)‖ ≤ R0 + V := by
          rw [rescaledTransverse_add]; exact (norm_add_le _ _).trans (add_le_add hy0P htr_h)
        dsimp only [Rsym]; linarith
      have hsym_pt := hsym B0set hB0 η hη_in1 Δz y0 (y' + h) hΔz
        (hy0P.trans (by dsimp only [Rsym]; linarith)) hyh_tr (by linarith)
        (by linarith [hD_ax (y' + h) hy'.2.1])
      rw [add_sub_cancel_right] at hsym_pt
      exact mul_le_mul (hn_bdd _ _) hsym_pt (norm_nonneg _) hM
    refine (norm_setIntegral_le_of_norm_le_const (hD_bdd.subset inter_subset_left).measure_lt_top
      hle_pt).trans ?_
    calc _ ≤ (M * (Csym * η ^ (-(1 / 2 : ℝ)))) * ((2 * R) ^ 3 * η ^ 2) :=
          mul_le_mul_of_nonneg_left hvol_le
            (mul_nonneg hM (mul_nonneg hCsym (Real.rpow_nonneg hη.1.le _)))
      _ = (Csym * (2 * R) ^ 3) * M * (η ^ (2 : ℕ) * η ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_natCast η 2, ← Real.rpow_add hη.1]; norm_num
  have htail : ∀ (F : EuclideanSpace ℝ (Fin 3) → ℂ) (S T : Set (EuclideanSpace ℝ (Fin 3))) (ϖ' : Ω),
      MeasurableSet S → MeasurableSet T → IntegrableOn (fun y ↦ ‖F y‖) D →
      ‖∫ y in D \ (T ∩ S), ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) * F y‖ ≤
        M * (∫ y in D \ S, ‖F y‖) + M * (∫ y in D \ T, ‖F y‖) := fun F S T ϖ' hS hT hFi ↦ by
    have hsub : D \ (T ∩ S) ⊆ (D \ S) ∪ (D \ T) := fun y hy ↦ by
      rcases not_and_or.mp hy.2 with h1 | h2
      · exact Or.inr ⟨hy.1, h1⟩
      · exact Or.inl ⟨hy.1, h2⟩
    have h1 : ‖∫ y in D \ (T ∩ S), ((rescaledField ε n y ϖ' - nStar : ℝ) : ℂ) * F y‖ ≤
        ∫ y in D \ (T ∩ S), M * ‖F y‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) ((hFi.mono_set sdiff_subset).const_mul M)
        (.of_forall fun y ↦ ?_))
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rescaledField_apply]
      exact mul_le_mul_of_nonneg_right (hn_bdd _ _) (norm_nonneg _)
    have h2 : ∫ y in D \ (T ∩ S), M * ‖F y‖ ≤ ∫ y in (D \ S) ∪ (D \ T), M * ‖F y‖ :=
      setIntegral_mono_set ((hFi.mono_set (union_subset sdiff_subset sdiff_subset)).const_mul M)
        (.of_forall fun _ ↦ mul_nonneg hM (norm_nonneg _)) (.of_forall fun _ hy ↦ hsub hy)
    have h3 : ∫ y in (D \ S) ∪ (D \ T), M * ‖F y‖ ≤
        (∫ y in D \ S, M * ‖F y‖) + ∫ y in D \ T, M * ‖F y‖ := by
      rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
        ((hD_meas.diff hT).diff (hD_meas.diff hS)) ((hFi.mono_set sdiff_subset).const_mul M)
        ((hFi.mono_set (sdiff_subset.trans sdiff_subset)).const_mul M)]
      have hmono : ∫ x in (D \ T) \ (D \ S), M * ‖F x‖ ≤ ∫ y in D \ T, M * ‖F y‖ :=
        setIntegral_mono_set ((hFi.mono_set (sdiff_subset (t := T))).const_mul M)
          (.of_forall fun _ ↦ mul_nonneg hM (norm_nonneg _)) (.of_forall fun _ hy ↦ hy.1)
      linarith
    simp_rw [integral_const_mul] at h1 h2 h3; linarith
  have htail1 := htail Fshift Ωh D_fwd ϖ (measurableSet_paraxialBox η _ R) hDfwd_m hFshift_int
  have htail2 := htail Fref Ω0 D_back ((ε⁻¹ • h) +ᵥ ϖ) (measurableSet_paraxialBox η _ R) hDback_m
    hFref_int
  rw [hsp1, hsp2, hchg, show ((∫ y' in D ∩ A_ref, _ * Fshift (y' + h)) + ∫ y in D \ A_shift, _) -
      ((∫ y' in D ∩ A_ref, _ * Fref y') + ∫ y in D \ A_ref, _) =
    ((∫ y' in D ∩ A_ref, _ * Fshift (y' + h)) - ∫ y' in D ∩ A_ref, _ * Fref y') +
      ((∫ y in D \ A_shift, _) - ∫ y in D \ A_ref, _) by ring]
  have htot := (norm_add_le _ _).trans (add_le_add hcore ((norm_sub_le _ _).trans
    (add_le_add htail1 htail2)))
  linarith

/-- **Dual-focal-spot specialization of `prop_localstationarity`**: when the dual focal spots
$\Omega_{\mathrm{shift}} \subseteq \mathrm{paraxialBox}\,\eta\,(y_0 + h)\,R$ and
$\Omega_{\mathrm{ref}} \subseteq \mathrm{paraxialBox}\,\eta\,y_0\,R$ satisfy `IsDualFocalSpot3D`
at threshold $\delta$, the exterior-box remainders are controlled by
$M \delta (\int_D \lVert F_{\mathrm{shift}} \rVert + \int_D \lVert F_{\mathrm{ref}} \rVert)$. -/
theorem prop_localstationarity_dualFocalSpot {c cStar ℓ0 w_max yMin R0 R ΔR : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hw_max : 0 ≤ w_max)
    (hyMin : 0 < yMin) (hR0 : 0 ≤ R0) (hR : 0 ≤ R) (hΔR : 0 ≤ ΔR) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ η0 ≤ 1 ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max →
      ∀ η ∈ Ioo 0 η0, ∀ (D : Set (EuclideanSpace ℝ (Fin 3))),
        MeasurableSet D → Bornology.IsBounded D → (∀ y ∈ D, yMin ≤ axialCoord y) →
        ∀ (y0 Δz : EuclideanSpace ℝ (Fin 3)),
          ‖rTr η y0‖ ≤ R0 → yMin ≤ axialCoord y0 → ‖Δz‖ ≤ ΔR →
          ∀ {δ : ℝ} {Ω_shift Ω_ref : Set (EuclideanSpace ℝ (Fin 3))},
            let ℓ := Real.sqrt η * ℓ0
            let Bset := (fun w ↦ w / η) '' B0set
            let z := pMap c cStar y0
            let h := pInv c cStar (η • Δz)
            let Fshift := pointSpreadFunction3D ℓ Bset cStar c (z + η • Δz)
            let Fref := pointSpreadFunction3D ℓ Bset cStar c z
            IsDualFocalSpot3D D ℓ Bset cStar c δ (z + η • Δz) Ω_shift →
            IsDualFocalSpot3D D ℓ Bset cStar c δ z Ω_ref →
            Ω_shift ⊆ paraxialBox η (y0 + h) R → Ω_ref ⊆ paraxialBox η y0 R →
            ∀ {Ω : Type*} [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin 3)) Ω]
              {P : Measure Ω} [IsProbabilityMeasure P]
              {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M ε : ℝ},
              IsStationaryField P n → (∀ x ϖ, |n x ϖ - nStar| ≤ M) → 0 ≤ M → ε ≠ 0 →
              Measurable (fun ϖ : Ω ↦ (ε⁻¹ • h) +ᵥ ϖ) →
              ∀ᵐ ϖ ∂P,
                ‖(∫ y in D, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * Fshift y) -
                  (∫ y in D, ((rescaledField ε n y ((ε⁻¹ • h) +ᵥ ϖ) - nStar : ℝ) : ℂ) *
                    Fref y)‖ ≤
                  C * M * η ^ (3 / 2 : ℝ) +
                    M * δ * ((∫ y in D, ‖Fshift y‖) + (∫ y in D, ‖Fref y‖)) +
                    M * ((∫ y in D \ ((· + (-h)) ⁻¹' D), ‖Fshift y‖) +
                      (∫ y in D \ ((· + h) ⁻¹' D), ‖Fref y‖)) := by
  obtain ⟨C, η1, hC, hη1, hη1_le, hloc⟩ :=
    prop_localstationarity hc hcStar hℓ0 hw_max hyMin hR0 hR hΔR
  let η0 := min η1 (((c / cStar) * yMin / 2) / max ΔR 1)
  refine ⟨C, η0, hC, lt_min hη1 (div_pos (by positivity) (lt_of_lt_of_le zero_lt_one
    (le_max_right _ _))), (min_le_left _ _).trans hη1_le, fun B0set hB0 η hη D hD_meas hD_bdd hD_ax
    y0 Δz hy0P hy0A hΔz δ Ω_shift Ω_ref hds1 hds2 hΩ1 hΩ2 Ω _ _ P _ n nStar M ε hn_stat
    hn_bdd hM hε hv ↦ ?_⟩
  have hmx : 0 < max ΔR 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hηΔ : η * ΔR ≤ (c / cStar) * yMin / 2 := calc
    η * ΔR ≤ (((c / cStar) * yMin / 2) / max ΔR 1) * max ΔR 1 := by
      have h1 : η ≤ ((c / cStar) * yMin / 2) / max ΔR 1 := hη.2.le.trans (min_le_right _ _)
      have h2 : ΔR ≤ max ΔR 1 := le_max_left ΔR 1
      gcongr
    _ = (c / cStar) * yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hz_ax : (c / cStar) * yMin ≤ axialCoord (pMap c cStar y0) := by
    simp only [axialCoord_paraxialMap]; exact mul_le_mul_of_nonneg_left hy0A (div_pos hc hcStar).le
  have hzsh_ax : (c / cStar) * yMin / 2 ≤ axialCoord (pMap c cStar y0 + η • Δz) := by
    simp only [axialCoord_add, axialCoord_smul]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ((abs_axialCoord_le_norm Δz).trans hΔz)).1
      hη.1.le
    linarith
  have hBset_sub : (fun w ↦ w / η) '' B0set ⊆ Icc 0 (w_max / η) := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸
    ⟨div_nonneg (hB0 hw).1 hη.1.le, div_le_div_of_nonneg_right (hB0 hw).2 hη.1.le⟩
  have hFi : ∀ z0, (c / cStar) * yMin / 2 ≤ axialCoord z0 →
      IntegrableOn (fun y ↦ ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
        cStar c z0 y‖) D := fun z0 hz0 ↦ integrableOn_psf_norm_of_axial
    (mul_nonneg (Real.sqrt_nonneg _) hℓ0.le) (div_nonneg hw_max hη.1.le) hBset_sub
    (by positivity) hyMin cStar c hD_meas hD_bdd hD_ax hz0
  have hsub1 : D \ paraxialBox η (y0 + pInv c cStar (η • Δz)) R ⊆ D \ closure Ω_shift :=
    fun y hy ↦ ⟨hy.1, fun hc1 ↦ hy.2 ((isClosed_paraxialBox _ _ _).closure_subset_iff.mpr hΩ1 hc1)⟩
  have h1 : ∫ y in D \ paraxialBox η (y0 + pInv c cStar (η • Δz)) R,
      ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
        (pMap c cStar y0 + η • Δz) y‖ ≤ δ * ∫ y in D, ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
          ((fun w ↦ w / η) '' B0set) cStar c (pMap c cStar y0 + η • Δz) y‖ :=
    (setIntegral_mono_set ((hFi _ hzsh_ax).mono_set sdiff_subset)
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hsub1)).trans
      (isDualFocalSpot3D_iff.mp hds1).2.le
  have hz_ax2 : (c / cStar) * yMin / 2 ≤ axialCoord (pMap c cStar y0) := by
    linarith [hz_ax, mul_pos (div_pos hc hcStar) hyMin]
  have hsub2 : D \ paraxialBox η y0 R ⊆ D \ closure Ω_ref :=
    fun y hy ↦ ⟨hy.1, fun hc2 ↦ hy.2 ((isClosed_paraxialBox _ _ _).closure_subset_iff.mpr hΩ2 hc2)⟩
  have h2 : ∫ y in D \ paraxialBox η y0 R, ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
      ((fun w ↦ w / η) '' B0set) cStar c (pMap c cStar y0) y‖ ≤ δ * ∫ y in D,
      ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
        (pMap c cStar y0) y‖ :=
    (setIntegral_mono_set ((hFi _ hz_ax2).mono_set sdiff_subset)
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hsub2)).trans
      (isDualFocalSpot3D_iff.mp hds2).2.le
  filter_upwards [hloc B0set hB0 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩ D hD_meas hD_bdd hD_ax
    y0 Δz hy0P hy0A hΔz hn_stat hn_bdd hM hε hv] with ϖ hϖ
  have h1' := mul_le_mul_of_nonneg_left h1 hM; have h2' := mul_le_mul_of_nonneg_left h2 hM
  linarith

end Papers.arxiv_2505_07566

end
