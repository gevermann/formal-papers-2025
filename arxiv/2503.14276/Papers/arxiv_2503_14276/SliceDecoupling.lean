module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkeun Oh, "On decoupling and
   restriction estimates", arXiv:2503.14276 (arXiv:2503.14276v1),
   https://arxiv.org/abs/2503.14276, DOI: https://doi.org/10.1017/s030500412510145x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14276.Defs
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SmallCap

import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SlabExtension
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Proposition 2.1 and Slice-Wise Small-Cap Decoupling

Proposition 2.1 of `arXiv:2503.14276v1` and the Fubini / partial Fourier
slicing theorem lifting `ℝ^{m + 1}` small-cap decoupling onto `ℝ^m × ℝ^{m + 1}` slabs in
`ℝ^{2 m + 1}`.

## Main declarations

* `Papers.arxiv_2503_14276.prop_2_1`, `Papers.arxiv_2503_14276.prop_2_1_toReal`:
  Proposition 2.1, small-cap decoupling at scale `unitScaleVec m`
  from `HyperbolicParaboloidRestrictionConjectureFor m v`.
* `Papers.arxiv_2503_14276.inner_hpSplitJoin`, `Papers.arxiv_2503_14276.norm_sq_hpSplitJoin`:
  inner-product and Euclidean-norm compatibility of `hpSplitJoin`.
* `Papers.arxiv_2503_14276.decoupling_rightSlice_of_smallCap`:
  slice-wise small-cap decoupling on `EuclideanSpace ℝ (Fin (2 * m + 1))` for functions Fourier
  supported on `{ξ | hpSplitLeft ξ ∈ leftBox ∧ hpSplitRight ξ ∈ hpNbhd vR R_tilde⁻¹}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14276v1`):
* Section 2, Proposition 2.1: `prop_2_1`, `prop_2_1_toReal`.
* Section 2, Proof of Lemma 2.2 (`\label{0224.lem22}`, frequency decomposition in the last `d`
  variables `ξ_d, ..., ξ_{2d - 2}`): `decoupling_rightSlice_of_smallCap`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2503_14276

open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform TemperedDistribution

/-! ### Proposition 2.1: small-cap decoupling from the restriction conjecture -/

/-- **Proposition 2.1** (`\label{0224.prop21}`, Proposition 1.5 of Guth–Maldague–Oh): for `1 ≤ m`,
`IsSignVec v`, `2 ≤ p ≤ 2 + 2 / m`, and `ε > 0`, `HyperbolicParaboloidRestrictionConjectureFor m v`
implies small-cap `ℓ^p(L^p)` decoupling at scale `unitScaleVec m = (1, ..., 1)`. -/
theorem prop_2_1 {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    (hConj : HyperbolicParaboloidRestrictionConjectureFor m v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 2 / (m : ℝ)) (hε : 0 < ε) :
    IsAnisotropicLpDecoupling v (unitScaleVec m) p ((m : ℝ) * (1 / 2 - 1 / p) + ε) := by
  rw [isAnisotropicLpDecoupling_iff]
  have h := hp_smallCap_decoupling_of_restriction hm hv hConj hp2 hp_hi hε
  have hα : hpSmallCapExp m = unitScaleVec m :=
    funext fun i ↦ (hpSmallCapExp_apply m i).trans (unitScaleVec_apply i).symm
  rwa [hα] at h

/-- Real-valued `.toReal` formulation of Proposition 2.1. -/
theorem prop_2_1_toReal {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    (hConj : HyperbolicParaboloidRestrictionConjectureFor m v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 2 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          (eLpNorm F (ENNReal.ofReal p) volume).toReal ≤
            C * R ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε) *
              (∑ γ ∈ (hpGridCollection v (unitScaleVec m) R).attach,
                (eLpNorm (freqProj γ.1 (measurableSet_of_mem_hpGridCollection γ.2) F)
                  (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  have h := hp_smallCap_decoupling_of_restriction_toReal hm hv hConj hp2 hp_hi hε
  have hα : hpSmallCapExp m = unitScaleVec m :=
    funext fun i ↦ (hpSmallCapExp_apply m i).trans (unitScaleVec_apply i).symm
  rwa [hα] at h

/-! ### Inner product and norm compatibility of `hpSplitJoin` -/

/-- Orthogonal decomposition of the inner product on `EuclideanSpace ℝ (Fin (2 * m + 1))` under
`hpSplitJoin`. -/
theorem inner_hpSplitJoin {m : ℕ} (xL ξL : EuclideanSpace ℝ (Fin m))
    (xR ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪hpSplitJoin xL xR, hpSplitJoin ξL ξR⟫ = ⟪xL, ξL⟫ + ⟪xR, ξR⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    hpSplitJoin_last, sum_fin_two_mul, hpSplitJoin_left_castSucc, hpSplitJoin_right_castSucc]
  ring

/-- Squared Euclidean norm splitting under `hpSplitJoin`. -/
theorem norm_sq_hpSplitJoin {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖hpSplitJoin ξL ξR‖ ^ 2 = ‖ξL‖ ^ 2 + ‖ξR‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_hpSplitJoin, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private theorem norm_le_norm_hpSplitLeft_add_hpSplitRight {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖ξ‖ ≤ ‖hpSplitLeft ξ‖ + ‖hpSplitRight ξ‖ := by
  have hsq : ‖ξ‖ ^ 2 ≤ (‖hpSplitLeft ξ‖ + ‖hpSplitRight ξ‖) ^ 2 := by
    calc ‖ξ‖ ^ 2
        = ‖hpSplitJoin (hpSplitLeft ξ) (hpSplitRight ξ)‖ ^ 2 := by
          rw [hpSplitJoin_hpSplitLeft_hpSplitRight]
      _ = ‖hpSplitLeft ξ‖ ^ 2 + ‖hpSplitRight ξ‖ ^ 2 := norm_sq_hpSplitJoin _ _
      _ ≤ (‖hpSplitLeft ξ‖ + ‖hpSplitRight ξ‖) ^ 2 := by
          nlinarith [norm_nonneg (hpSplitLeft ξ), norm_nonneg (hpSplitRight ξ)]
  exact (sq_le_sq₀ (norm_nonneg ξ) (by positivity)).mp hsq

/-! ### Slice-wise small-cap decoupling on `ℝ^m × ℝ^{m + 1}` -/

private theorem integrable_fourierInv_split_factor {m : ℕ}
    {H : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ} (hH : Integrable H volume)
    (xL : EuclideanSpace ℝ (Fin m)) (xR : EuclideanSpace ℝ (Fin (m + 1))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ) volume := by
  refine Integrable.mono' hH.norm ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id))).aestronglyMeasurable).smul
      hH.aestronglyMeasurable
  · simp [Circle.norm_smul]

private theorem continuous_fourierInv_split {m : ℕ}
    {H : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ} (hH : Integrable H volume) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)), 𝐞 ⟪hpSplitJoin p.1 p.2, ξ⟫ • H ξ) := by
  refine continuous_of_dominated (fun p ↦ (integrable_fourierInv_split_factor hH p.1 p.2).1)
    (fun p ↦ Filter.Eventually.of_forall fun ξ ↦ by simp [Circle.norm_smul]) hH.norm ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  have hcont_inn : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
      ⟪hpSplitJoin p.1 p.2, ξ⟫) :=
    continuous_hpSplitJoin.inner continuous_const
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp hcont_inn)).smul
    continuous_const

private theorem continuous_fourierInv_split_slice {m : ℕ}
    {H : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ} (hH : Integrable H volume)
    (xL : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun xR : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)), 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ) := by
  refine continuous_of_dominated (fun xR ↦ (integrable_fourierInv_split_factor hH xL xR).1)
    (fun xR ↦ Filter.Eventually.of_forall fun ξ ↦ by simp [Circle.norm_smul]) hH.norm ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  have hcont_inn : Continuous (fun xR : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ⟪hpSplitJoin xL xR, ξ⟫) :=
    (continuous_hpSplitJoin.comp (continuous_const.prodMk continuous_id)).inner continuous_const
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp hcont_inn)).smul
    continuous_const

private theorem continuous_eLpNorm_pow_eq_of_ae {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : Lp ℂ 2 μ} {f : E → ℂ}
    (hf : Continuous f) (hae : (⇑g : E → ℂ) =ᵐ[μ] f) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_congr_ae hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private theorem slice_fourierInv_eq {m : ℕ}
    {H : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ} (hH_int : Integrable H volume)
    (hH_mem2 : MemLp H 2 volume) (hH_sm : StronglyMeasurable H)
    {leftBox : Set (EuclideanSpace ℝ (Fin m))} (hLB_meas : MeasurableSet leftBox)
    (hLB_bd : Bornology.IsBounded leftBox)
    {vR : Fin m → ℝ} {Rtilde : ℝ}
    (hH_zero : ∀ ξ, (hpSplitLeft ξ ∉ leftBox ∨ hpSplitRight ξ ∉ hpNbhd vR Rtilde⁻¹) → H ξ = 0)
    (xL : EuclideanSpace ℝ (Fin m)) :
    ∃ gLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
      HasFourierSupport (hpNbhd vR Rtilde⁻¹) gLp ∧
      (⇑gLp =ᵐ[volume] fun xR ↦
        ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)), 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ) ∧
      ∀ (γ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hγ : MeasurableSet γ),
        Bornology.IsBounded γ →
        ⇑(freqProj γ hγ gLp) =ᵐ[volume] fun xR ↦
          ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)),
            𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • ((hpSplitRight ⁻¹' γ).indicator H ξ) := by
  let H_split : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun p ↦ H (hpSplitJoin p.1 p.2)
  let w : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun ξR ↦ ∫ ξL, 𝐞 ⟪xL, ξL⟫ • H_split (ξL, ξR)
  have hmp := measurePreserving_hpSplitMeasEquiv_symm m
  have hH_split_eq : H_split = H ∘ (hpSplitMeasEquiv m).symm := funext fun p ↦ by
    dsimp only [H_split]; simp
  have hH_split_int : Integrable H_split (volume.prod volume) := by
    rw [hH_split_eq]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hH_int).comp_measurePreserving hmp)
  have hH_split_mem2 : MemLp H_split 2 (volume.prod volume) := by
    rw [hH_split_eq]; exact hH_mem2.comp_measurePreserving hmp
  have hH_split_sm : StronglyMeasurable H_split := by
    rw [hH_split_eq]; exact hH_sm.comp_measurable (hpSplitMeasEquiv m).symm.measurable
  have hmod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        𝐞 ⟪xL, p.1⟫ • H_split p) (volume.prod volume) := by
    refine Integrable.mono' hH_split_int.norm ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_fst))).aestronglyMeasurable).smul
        hH_split_int.aestronglyMeasurable
    · simp [Circle.norm_smul]
  have hw_int : Integrable w volume := hmod_int.integral_prod_right
  have hw_asm : AEStronglyMeasurable w volume := hw_int.aestronglyMeasurable
  have hLB_lt_top : volume leftBox < ∞ := hLB_bd.measure_lt_top
  have hH2_lint : (∫⁻ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)),
      ‖H_split p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)) < ∞ := by
    have he := hH_split_mem2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hH_split_mem2.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at he
    rw [← ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
    exact he
  have hcs_pt : ∀ ξR : EuclideanSpace ℝ (Fin (m + 1)),
      ‖w ξR‖ₑ ^ (2 : ℝ) ≤ volume leftBox * ∫⁻ ξL, ‖H_split (ξL, ξR)‖ₑ ^ (2 : ℝ) := by
    intro ξR
    have hvan : ∀ ξL ∉ leftBox, 𝐞 ⟪xL, ξL⟫ • H_split (ξL, ξR) = 0 := fun ξL hξL ↦ by
      have h0 : H_split (ξL, ξR) = 0 := hH_zero (hpSplitJoin ξL ξR) (Or.inl (by simpa using hξL))
      simp [h0]
    have hw_eq_set : w ξR = ∫ ξL in leftBox, 𝐞 ⟪xL, ξL⟫ • H_split (ξL, ξR) := by
      dsimp only [w]
      rw [← integral_indicator hLB_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξL ↦ ?_)
      by_cases hmem : ξL ∈ leftBox
      · simp [hmem]
      · simp [hmem, hvan ξL hmem]
    have hnorm1 : ‖w ξR‖ₑ ≤ ∫⁻ ξL in leftBox, ‖H_split (ξL, ξR)‖ₑ := by
      rw [hw_eq_set]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
      exact Filter.Eventually.of_forall fun ξL ↦ by simp
    have hH2_meas : AEMeasurable (fun ξL : EuclideanSpace ℝ (Fin m) ↦ ‖H_split (ξL, ξR)‖ₑ)
        (volume.restrict leftBox) :=
      ((hH_split_sm.comp_measurable
        (measurable_id.prodMk measurable_const)).eNorm).aemeasurable.restrict
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict leftBox)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (2 : ℝ) 2)
      (f := fun _ ↦ (1 : ℝ≥0∞)) (aemeasurable_const (b := (1 : ℝ≥0∞))) hH2_meas
    have h1_int : (∫⁻ _ : EuclideanSpace ℝ (Fin m) in leftBox, (1 : ℝ≥0∞) ^ (2 : ℝ)) =
        volume leftBox := by
      simp
    rw [one_div, h1_int] at hhold
    have hle : ‖w ξR‖ₑ ≤ (volume leftBox) ^ (2 : ℝ)⁻¹ *
        (∫⁻ ξL in leftBox, ‖H_split (ξL, ξR)‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
      hnorm1.trans (by simpa using hhold)
    have hsq := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    exact hsq.trans (mul_le_mul' le_rfl (setLIntegral_le_lintegral leftBox _))
  have hw_mem2 : MemLp w 2 volume := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw_asm,
      ENNReal.toReal_ofNat, one_div, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
    have htonelli : (∫⁻ ξR : EuclideanSpace ℝ (Fin (m + 1)),
          ∫⁻ ξL : EuclideanSpace ℝ (Fin m), ‖H_split (ξL, ξR)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)),
          ‖H_split p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) :=
      (lintegral_prod_symm (fun p ↦ ‖H_split p‖ₑ ^ (2 : ℝ))
        (hH_split_sm.eNorm.pow_const (2 : ℝ)).aemeasurable).symm
    calc ∫⁻ ξR : EuclideanSpace ℝ (Fin (m + 1)), ‖w ξR‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ ξR, volume leftBox * ∫⁻ ξL, ‖H_split (ξL, ξR)‖ₑ ^ (2 : ℝ) :=
          lintegral_mono hcs_pt
      _ = volume leftBox * ∫⁻ ξR, ∫⁻ ξL, ‖H_split (ξL, ξR)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ hLB_lt_top.ne
      _ = volume leftBox * ∫⁻ p, ‖H_split p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by rw [htonelli]
      _ < ∞ := ENNReal.mul_lt_top hLB_lt_top hH2_lint
  let gLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := 𝓕⁻ (hw_mem2.toLp w)
  have hFg : (𝓕 gLp : Lp ℂ 2 volume) = hw_mem2.toLp w :=
    FourierInvPair.fourier_fourierInv_eq (hw_mem2.toLp w)
  refine ⟨gLp, ?_, ?_, ?_⟩
  · rw [hasFourierSupport_iff, hFg]
    filter_upwards [hw_mem2.coeFn_toLp] with ξR hξR hnot
    rw [hξR]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξL ↦ ?_)
    have h0 : H_split (ξL, ξR) = 0 := hH_zero (hpSplitJoin ξL ξR) (Or.inr (by simpa using hnot))
    simp [h0]
  · have hw_mem1 : MemLp w 1 volume := memLp_one_iff_integrable.mpr hw_int
    let v₁ : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := hw_mem1.toLp w
    have htd : 𝓕 (gLp : TemperedDistribution (EuclideanSpace ℝ (Fin (m + 1))) ℂ) =
        (v₁ : TemperedDistribution (EuclideanSpace ℝ (Fin (m + 1))) ℂ) := by
      rw [Lp.fourier_toTemperedDistribution_eq gLp, hFg]
      ext φ
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem2.coeFn_toLp, hw_mem1.coeFn_toLp] with ξR h1 h2
      rw [h1, h2]
    have hae_inv := Lp.ae_eq_fourierInv_of_fourier_eq htd
    have hinv_eq : ∀ xR, 𝓕⁻ (⇑v₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) xR =
        ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)), 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ := fun xR ↦ by
      have hv1_ae : ⇑v₁ =ᵐ[volume] w := hw_mem1.coeFn_toLp
      have h1 : 𝓕⁻ (⇑v₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) xR = 𝓕⁻ w xR := by
        rw [Real.fourierInv_eq, Real.fourierInv_eq]
        refine integral_congr_ae ?_
        filter_upwards [hv1_ae] with ξR hξR
        rw [hξR]
      rw [h1, Real.fourierInv_eq]
      have hfull_int : Integrable
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
            𝐞 ⟪hpSplitJoin xL xR, hpSplitJoin p.1 p.2⟫ • H_split p) (volume.prod volume) := by
        have hcomp := (memLp_one_iff_integrable.mp
          ((memLp_one_iff_integrable.mpr
            (integrable_fourierInv_split_factor hH_int xL xR)).comp_measurePreserving hmp))
        simpa only [Function.comp_def, hpSplitMeasEquiv_symm_apply] using hcomp
      have hsw : (∫ ξR, 𝐞 ⟪ξR, xR⟫ • w ξR) =
          ∫ ξR, ∫ ξL, 𝐞 ⟪hpSplitJoin xL xR, hpSplitJoin ξL ξR⟫ • H_split (ξL, ξR) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξR ↦ ?_)
        dsimp only [w]
        rw [Circle.smul_def, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξL ↦ ?_)
        dsimp only
        rw [← Circle.smul_def, smul_smul, ← AddChar.map_add_eq_mul, inner_hpSplitJoin, add_comm,
          real_inner_comm xR ξR]
      rw [hsw, ← integral_prod_symm _ hfull_int]
      have hint_eq := hmp.integral_comp'
        (fun ξ ↦ 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ)
      simpa only [Function.comp_def, hpSplitMeasEquiv_symm_apply] using hint_eq
    filter_upwards [hae_inv] with xR hxR
    exact hxR.trans (hinv_eq xR)
  · intro γ hγ hγ_bd
    have hrepr := freqProj_integral_repr_of_isBounded hγ hγ_bd gLp
    filter_upwards [hrepr] with xR hxR
    rw [hxR]
    have hset_eq : (∫ ξR in γ, 𝐞 ⟪xR, ξR⟫ • ⇑(𝓕 gLp : Lp ℂ 2 volume) ξR) =
        ∫ ξR in γ, 𝐞 ⟪xR, ξR⟫ • w ξR := by
      rw [hFg]
      refine setIntegral_congr_ae₀ hγ.nullMeasurableSet ?_
      filter_upwards [hw_mem2.coeFn_toLp] with ξR hξR _
      rw [hξR]
    rw [hset_eq, ← integral_indicator hγ]
    have hHγ_int : Integrable ((hpSplitRight ⁻¹' γ).indicator H) volume :=
      hH_int.indicator (hγ.preimage continuous_hpSplitRight.measurable)
    have hfull_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
          𝐞 ⟪hpSplitJoin xL xR, hpSplitJoin p.1 p.2⟫ •
            ((hpSplitRight ⁻¹' γ).indicator H (hpSplitJoin p.1 p.2))) (volume.prod volume) := by
      have hcomp := (memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr
          (integrable_fourierInv_split_factor hHγ_int xL xR)).comp_measurePreserving hmp))
      simpa only [Function.comp_def, hpSplitMeasEquiv_symm_apply] using hcomp
    have hind_eq : (∫ ξR, γ.indicator (fun ξR ↦ 𝐞 ⟪xR, ξR⟫ • w ξR) ξR) =
        ∫ ξR, ∫ ξL, 𝐞 ⟪hpSplitJoin xL xR, hpSplitJoin ξL ξR⟫ •
          ((hpSplitRight ⁻¹' γ).indicator H (hpSplitJoin ξL ξR)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξR ↦ ?_)
      by_cases hξR : ξR ∈ γ
      · have hmem : ∀ ξL, hpSplitJoin ξL ξR ∈ hpSplitRight ⁻¹' γ := fun ξL ↦ by simp [hξR]
        rw [Set.indicator_of_mem hξR]
        dsimp only [w]
        rw [Circle.smul_def, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξL ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem (hmem ξL), ← Circle.smul_def, smul_smul, ← AddChar.map_add_eq_mul,
          add_comm, inner_hpSplitJoin]
      · have hnot : ∀ ξL, hpSplitJoin ξL ξR ∉ hpSplitRight ⁻¹' γ := fun ξL ↦ by simp [hξR]
        rw [Set.indicator_of_notMem hξR]
        simp [hnot]
    rw [hind_eq, ← integral_prod_symm _ hfull_int]
    have hint_eq := hmp.integral_comp'
      (fun ξ ↦ 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • ((hpSplitRight ⁻¹' γ).indicator H ξ))
    simpa only [Function.comp_def, hpSplitMeasEquiv_symm_apply] using hint_eq

/-- **Slice-wise small-cap decoupling on `ℝ^m × ℝ^{m + 1}`:** for `1 ≤ m`, `hvR : IsSignVec vR`,
`hConj : HyperbolicParaboloidRestrictionConjectureFor m vR`, `2 ≤ p ≤ 2 + 2 / m`, and `ε' > 0`,
any `G ∈ L²(ℝ^{2 m + 1})` with Fourier support in `leftBox × hpNbhd vR R_tilde⁻¹` (`R_tilde ≥ 1`)
satisfies small-cap decoupling in the right `ℝ^{m + 1}` coordinates with constant `C_sc` from
Proposition 2.1 (completely independent of `R_tilde`, `leftBox`, and `G`). -/
theorem decoupling_rightSlice_of_smallCap {m : ℕ} (hm : 1 ≤ m) {vR : Fin m → ℝ}
    (hvR : IsSignVec vR) (hConj : HyperbolicParaboloidRestrictionConjectureFor m vR)
    {p ε' : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 2 / (m : ℝ)) (hε' : 0 < ε') :
    ∃ C_sc : ℝ, 0 < C_sc ∧ ∀ {Rtilde : ℝ}, 1 ≤ Rtilde →
      ∀ {leftBox : Set (EuclideanSpace ℝ (Fin m))},
        MeasurableSet leftBox → Bornology.IsBounded leftBox →
        ∀ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))),
          HasFourierSupport
            {ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) |
              hpSplitLeft ξ ∈ leftBox ∧ hpSplitRight ξ ∈ hpNbhd vR Rtilde⁻¹} G →
            eLpNorm G (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
                (∑ γ ∈ (hpGridCollection vR (hpSmallCapExp m) Rtilde).attach,
                  eLpNorm (freqProj (hpSplitRight ⁻¹' γ.1)
                    ((measurableSet_of_mem_hpGridCollection γ.2).preimage
                      continuous_hpSplitRight.measurable) G) (ENNReal.ofReal p) volume ^ p) ^
                  (1 / p) := by
  obtain ⟨C_sc, hCsc_pos, hsc⟩ :=
    hp_smallCap_decoupling_of_restriction hm hvR hConj hp2 hp_hi hε'
  refine ⟨C_sc, hCsc_pos, fun {Rtilde} hRt {leftBox} hLB_meas hLB_bd G hG_supp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hRt_pos : 0 < Rtilde := zero_lt_one.trans_le hRt
  let S : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
    {ξ | hpSplitLeft ξ ∈ leftBox ∧ hpSplitRight ξ ∈ hpNbhd vR Rtilde⁻¹}
  have hS_meas : MeasurableSet S :=
    (hLB_meas.preimage continuous_hpSplitLeft.measurable).inter
      ((measurableSet_hpNbhd vR Rtilde⁻¹).preimage continuous_hpSplitRight.measurable)
  have hS_bd : Bornology.IsBounded S := by
    obtain ⟨RL, hRL⟩ := hLB_bd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    obtain ⟨RR, hRR⟩ := (isCompact_hpNbhd hvR Rtilde⁻¹).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (m + 1)))
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (2 * m + 1))))
        (r := RL + RR)).subset fun ξ hξ ↦ ?_
    have hL := hRL hξ.1
    have hR := hRR hξ.2
    rw [Metric.mem_closedBall, dist_zero_right] at hL hR ⊢
    exact (norm_le_norm_hpSplitLeft_add_hpSplitRight ξ).trans (add_le_add hL hR)
  let H : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ := S.indicator ⇑(𝓕 G : Lp ℂ 2 volume)
  have hH_int : Integrable H volume :=
    (integrableOn_fourier_of_isBounded hS_bd G).integrable_indicator hS_meas
  have hH_ae : H =ᵐ[volume] ⇑(𝓕 G : Lp ℂ 2 volume) := by
    filter_upwards [(hasFourierSupport_iff S G).mp hG_supp] with ξ hξ
    by_cases hmem : ξ ∈ S
    · simp [H, hmem]
    · dsimp only [H]; rw [Set.indicator_of_notMem hmem]; exact (hξ hmem).symm
  have hH_mem2 : MemLp H 2 volume := (Lp.memLp (𝓕 G : Lp ℂ 2 volume)).ae_eq hH_ae.symm
  have hH_sm : StronglyMeasurable H :=
    (Lp.stronglyMeasurable (𝓕 G : Lp ℂ 2 volume)).indicator hS_meas
  have hH_zero :
      ∀ ξ, (hpSplitLeft ξ ∉ leftBox ∨ hpSplitRight ξ ∉ hpNbhd vR Rtilde⁻¹) → H ξ = 0 :=
    fun ξ hnot ↦ Set.indicator_of_notMem (by rintro ⟨h1, h2⟩; rcases hnot with h1' | h2' <;>
      contradiction) _
  let G_cont : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun xL xR ↦
    ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)), 𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • H ξ
  have hG_cont_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦ G_cont p.1 p.2) :=
    (continuous_fourierInv_split hH_int).measurable
  have hG_ae : ⇑G =ᵐ[volume] fun x ↦ G_cont (hpSplitLeft x) (hpSplitRight x) := by
    have hself := freqProj_eq_self_of_hasFourierSupport hS_meas hG_supp
    have hrepr := freqProj_integral_repr_of_isBounded hS_meas hS_bd G
    filter_upwards [hrepr] with x hx
    rw [← hself, hx]
    dsimp only [G_cont]
    rw [hpSplitJoin_hpSplitLeft_hpSplitRight, ← integral_indicator hS_meas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      by_cases hmem : ξ ∈ S <;> simp [H, hmem])
  let Γ := hpGridCollection vR (hpSmallCapExp m) Rtilde
  let Gγ_cont (γ : Γ) : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun xL xR ↦ ∫ ξ : EuclideanSpace ℝ (Fin (2 * m + 1)),
      𝐞 ⟪hpSplitJoin xL xR, ξ⟫ • ((hpSplitRight ⁻¹' γ.1).indicator H ξ)
  have hGγ_meas : ∀ γ : Γ, Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦ Gγ_cont γ p.1 p.2) :=
    fun γ ↦ (continuous_fourierInv_split
      (hH_int.indicator ((measurableSet_of_mem_hpGridCollection γ.2).preimage
        continuous_hpSplitRight.measurable))).measurable
  have hGγ_ae : ∀ γ : Γ,
      ⇑(freqProj (hpSplitRight ⁻¹' γ.1) ((measurableSet_of_mem_hpGridCollection γ.2).preimage
        continuous_hpSplitRight.measurable) G) =ᵐ[volume]
        fun x ↦ Gγ_cont γ (hpSplitLeft x) (hpSplitRight x) := by
    intro γ
    have hT_meas : MeasurableSet (hpSplitRight ⁻¹' γ.1) :=
      (measurableSet_of_mem_hpGridCollection γ.2).preimage continuous_hpSplitRight.measurable
    have hTS_bd : Bornology.IsBounded (S ∩ hpSplitRight ⁻¹' γ.1) :=
      hS_bd.subset Set.inter_subset_left
    have hproj_inter : freqProj (hpSplitRight ⁻¹' γ.1) hT_meas G =
        freqProj (S ∩ hpSplitRight ⁻¹' γ.1) (hS_meas.inter hT_meas) G := by
      have heq := freqProj_freqProj_eq_inter (S₁ := hpSplitRight ⁻¹' γ.1) (S₂ := S)
        hT_meas hS_meas G
      rw [freqProj_eq_self_of_hasFourierSupport hS_meas hG_supp] at heq
      simpa only [Set.inter_comm] using heq
    rw [hproj_inter]
    have hrepr := freqProj_integral_repr_of_isBounded (hS_meas.inter hT_meas) hTS_bd G
    filter_upwards [hrepr] with x hx
    rw [hx]
    dsimp only [Gγ_cont]
    rw [hpSplitJoin_hpSplitLeft_hpSplitRight, ← integral_indicator (hS_meas.inter hT_meas)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hmemS : ξ ∈ S <;> by_cases hmemT : ξ ∈ hpSplitRight ⁻¹' γ.1 <;>
      simp [H, hmemS, hmemT]
  let K_R : ℝ := C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')
  have hKR_pos : 0 < K_R := by dsimp [K_R]; positivity
  have hslice_ineq : ∀ xL : EuclideanSpace ℝ (Fin m),
      (∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)), ‖G_cont xL xR‖ₑ ^ p) ≤
        ENNReal.ofReal (K_R ^ p) * ∑ γ ∈ Γ.attach,
          ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)), ‖Gγ_cont γ xL xR‖ₑ ^ p := by
    intro xL
    obtain ⟨gLp, hg_supp, hg_ae, hgγ_ae⟩ :=
      slice_fourierInv_eq hH_int hH_mem2 hH_sm hLB_meas hLB_bd hH_zero xL
    have hdec := hsc hRt gLp hg_supp
    have hpow := ENNReal.rpow_le_rpow hdec hp_pos.le
    change _ ≤ (ENNReal.ofReal K_R * _) ^ p at hpow
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hKR_pos.le hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hlhs : eLpNorm gLp (ENNReal.ofReal p) volume ^ p =
        ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)), ‖G_cont xL xR‖ₑ ^ p :=
      continuous_eLpNorm_pow_eq_of_ae (continuous_fourierInv_split_slice hH_int xL) hg_ae hp_pos
    have hrhs : ∀ γ : Γ,
        eLpNorm (freqProj γ.1 (measurableSet_of_mem_hpGridCollection γ.2) gLp)
          (ENNReal.ofReal p) volume ^ p =
        ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)), ‖Gγ_cont γ xL xR‖ₑ ^ p := fun γ ↦
      continuous_eLpNorm_pow_eq_of_ae
        (continuous_fourierInv_split_slice
          (hH_int.indicator ((measurableSet_of_mem_hpGridCollection γ.2).preimage
            continuous_hpSplitRight.measurable)) xL)
        (hgγ_ae γ.1 (measurableSet_of_mem_hpGridCollection γ.2)
          (isCompact_of_mem_hpGridCollection hvR γ.2).isBounded) hp_pos
    rw [hlhs] at hpow
    refine hpow.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun γ _ ↦ hrhs γ
  have hmp_split := measurePreserving_hpSplitMeasEquiv m
  have hG_norm_eq : eLpNorm G (ENNReal.ofReal p) volume ^ p =
      ∫⁻ xL : EuclideanSpace ℝ (Fin m), ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)),
        ‖G_cont xL xR‖ₑ ^ p := by
    have hG_asm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ G_cont (hpSplitLeft x) (hpSplitRight x))
        volume :=
      (hG_cont_meas.comp
        (continuous_hpSplitLeft.measurable.prodMk
          continuous_hpSplitRight.measurable)).aestronglyMeasurable
    rw [eLpNorm_congr_ae hG_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hG_asm,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
    have hcomp : (∫⁻ x : EuclideanSpace ℝ (Fin (2 * m + 1)),
          ‖G_cont (hpSplitLeft x) (hpSplitRight x)‖ₑ ^ p) =
        ∫⁻ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)),
          ‖G_cont z.1 z.2‖ₑ ^ p ∂(volume.prod volume) := by
      simpa only [Function.comp_def, hpSplitMeasEquiv_apply] using
        hmp_split.lintegral_comp_emb (f := fun z ↦ ‖G_cont z.1 z.2‖ₑ ^ p)
          (hpSplitMeasEquiv m).measurableEmbedding
    rw [hcomp, lintegral_prod _ (hG_cont_meas.eNorm.pow_const p).aemeasurable]
  have hGγ_norm_eq : ∀ γ : Γ,
      eLpNorm (freqProj (hpSplitRight ⁻¹' γ.1) ((measurableSet_of_mem_hpGridCollection γ.2).preimage
        continuous_hpSplitRight.measurable) G) (ENNReal.ofReal p) volume ^ p =
      ∫⁻ xL : EuclideanSpace ℝ (Fin m), ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)),
        ‖Gγ_cont γ xL xR‖ₑ ^ p := by
    intro γ
    have hGγ_asm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ Gγ_cont γ (hpSplitLeft x) (hpSplitRight x))
        volume :=
      ((hGγ_meas γ).comp
        (continuous_hpSplitLeft.measurable.prodMk
          continuous_hpSplitRight.measurable)).aestronglyMeasurable
    rw [eLpNorm_congr_ae (hGγ_ae γ),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hGγ_asm,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
    have hcomp : (∫⁻ x : EuclideanSpace ℝ (Fin (2 * m + 1)),
          ‖Gγ_cont γ (hpSplitLeft x) (hpSplitRight x)‖ₑ ^ p) =
        ∫⁻ z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)),
          ‖Gγ_cont γ z.1 z.2‖ₑ ^ p ∂(volume.prod volume) := by
      simpa only [Function.comp_def, hpSplitMeasEquiv_apply] using
        hmp_split.lintegral_comp_emb (f := fun z ↦ ‖Gγ_cont γ z.1 z.2‖ₑ ^ p)
          (hpSplitMeasEquiv m).measurableEmbedding
    rw [hcomp, lintegral_prod _ ((hGγ_meas γ).eNorm.pow_const p).aemeasurable]
  have h_all_p : eLpNorm G (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal (K_R ^ p) * ∑ γ ∈ Γ.attach,
        eLpNorm (freqProj (hpSplitRight ⁻¹' γ.1)
          ((measurableSet_of_mem_hpGridCollection γ.2).preimage
            continuous_hpSplitRight.measurable) G) (ENNReal.ofReal p) volume ^ p := by
    rw [hG_norm_eq]
    calc (∫⁻ xL : EuclideanSpace ℝ (Fin m), ∫⁻ xR : EuclideanSpace ℝ (Fin (m + 1)),
            ‖G_cont xL xR‖ₑ ^ p)
        ≤ ∫⁻ xL, ENNReal.ofReal (K_R ^ p) * ∑ γ ∈ Γ.attach,
            ∫⁻ xR, ‖Gγ_cont γ xL xR‖ₑ ^ p := lintegral_mono hslice_ineq
      _ = ENNReal.ofReal (K_R ^ p) * ∫⁻ xL, ∑ γ ∈ Γ.attach, ∫⁻ xR, ‖Gγ_cont γ xL xR‖ₑ ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (K_R ^ p) * ∑ γ ∈ Γ.attach,
            ∫⁻ xL, ∫⁻ xR, ‖Gγ_cont γ xL xR‖ₑ ^ p := by
          congr 1
          exact lintegral_finsetSum' Γ.attach fun γ _ ↦
            (((hGγ_meas γ).eNorm.pow_const p).lintegral_prod_right').aemeasurable
      _ = ENNReal.ofReal (K_R ^ p) * ∑ γ ∈ Γ.attach,
            eLpNorm (freqProj (hpSplitRight ⁻¹' γ.1)
              ((measurableSet_of_mem_hpGridCollection γ.2).preimage
                continuous_hpSplitRight.measurable) G) (ENNReal.ofReal p) volume ^ p := by
          congr 1
          exact Finset.sum_congr rfl fun γ _ ↦ (hGγ_norm_eq γ).symm
  have hrpow := ENNReal.rpow_le_rpow h_all_p (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hKR_pos.le p) (by positivity),
    ← Real.rpow_mul hKR_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

end Papers.arxiv_2503_14276
end
