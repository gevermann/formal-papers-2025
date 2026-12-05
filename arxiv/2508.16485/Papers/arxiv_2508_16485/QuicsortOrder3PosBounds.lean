module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortOrder3Phi

/-!
# Third-Order QUICSORT Position Remainder Bound and `L_4` Stage Helpers

This module provides the `L_4` Brownian stage bounds retaining the `√(d * h)` factor, `L_2`
Hessian/third-derivative operator helpers, the stationary ULD `L_p` hypothesis bundle, and the
general stationary `L_2` bound `lpNorm_quicsortRemX3_le` for the third-order QUICSORT position
remainder `quicsortRemX3`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».three_quarter_root_le`: `(3 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 / 3`.
* `Papers.«arxiv-2508.16485».lpNorm_bmH_add_six_bmK_L4`,
  `Papers.«arxiv-2508.16485».lpNorm_bmW_sub_twelve_bmK_L4`: `L_4` stage bounds retaining `√(d * h)`.
* `Papers.«arxiv-2508.16485».lpNorm_hessian_apply_le_o3`,
  `Papers.«arxiv-2508.16485».lpNorm_thirdDeriv_L4_le`: `L_2` derivative helpers.
* `Papers.«arxiv-2508.16485».stationary_uld_lp_hypotheses_o3`: stationary ULD `L_p` hypotheses.
* `Papers.«arxiv-2508.16485».lpNorm_quicsortRemX3_le`: general `L_2` bound for `R_X^{(3)}`.

## Source correspondence

* `thm:QUICSORT_remainder_bounds` (`eq:QUICSORT_remainder_strong_bounds_3`, lines 1734–1748) in
  Appendix C of `arXiv:2508.16485v1`.

## Formalization notes

* Line 1740 / 1744 (`C_X^{(3)}`): omits the `σ` factor in `γ σ u M₁`; `quicsortRemCX3` includes
  `γ * uldSigma γ u * u * M₁`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### `L_4` Stage Helpers Retaining `√(d * h)` and Derivative Bounds -/

section StageAndThirdDerivHelpers

/-- Numeric bound `3 ^ (1 / 4) ≤ 4 / 3`. -/
theorem three_quarter_root_le : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 / 3 := by
  have hpow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra! hlt
  have h1 := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 4 ≠ 0)
  rw [hpow] at h1; norm_num at h1

/-- `L_4` bound for `H_n + 6 K_n` retaining the `√(d * h)` factor (`L1774`). -/
theorem lpNorm_bmH_add_six_bmK_L4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    MemLp (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ∧
      lpNorm (fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ≤
        Real.sqrt (d * (t₁ - t₀)) := by
  have hmemH := memLp_bmH hW t₀ hlt 4
  have hmemK := memLp_bmK hW t₀ hlt 4
  have hK := lpNorm_bmK_le hW t₀ hlt (p := 2) (by omega)
  have hH := lpNorm_bmH_le hW t₀ hlt (p := 2) (by omega)
  norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at hK hH hmemH hmemK
  have h6K := lpNorm_memLp_smul (6 : ℝ) hmemK hK
  have hadd := lpNorm_memLp_add (by norm_num) hmemH h6K.1 hH h6K.2
  refine ⟨hadd.1, hadd.2.trans ?_⟩
  set C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  set r : ℝ := Real.sqrt (d * (t₁ - t₀))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrdh : Real.sqrt d * Real.sqrt (t₁ - (t₀ : ℝ)) = r :=
    (Real.sqrt_mul (Nat.cast_nonneg d) (t₁ - t₀)).symm
  have hinv12 : (Real.sqrt 12)⁻¹ = Real.sqrt (1 / 12) := by rw [one_div, Real.sqrt_inv]
  have hinv720 : (Real.sqrt 720)⁻¹ = Real.sqrt (1 / 720) := by rw [one_div, Real.sqrt_inv]
  have hsq12 : Real.sqrt (1 / 12) ≤ 1 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq720 : 6 * Real.sqrt (1 / 720) ≤ 1 / 4 := by
    have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1' : 6 * Real.sqrt (1 / 720) = Real.sqrt (1 / 20) := by
      rw [h6, ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h1', Real.sqrt_le_left (by norm_num)]; norm_num
  have hc : C * (7 / 12 : ℝ) ≤ 1 := by nlinarith [three_quarter_root_le]
  rw [hinv12, hinv720, mul_assoc (Real.sqrt (1 / 12)) _ _,
    mul_assoc (Real.sqrt (1 / 720)) _ _, hrdh, show |(6 : ℝ)| = 6 by norm_num]
  calc C * (Real.sqrt (1 / 12) * r) + 6 * (C * (Real.sqrt (1 / 720) * r))
      = (C * r) * (Real.sqrt (1 / 12) + 6 * Real.sqrt (1 / 720)) := by ring
    _ ≤ (C * r) * (7 / 12) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (C * (7 / 12)) * r := by ring
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hc hr
    _ = r := one_mul _

/-- `L_4` bound for `W_n - 12 K_n` retaining the `√(d * h)` factor (`L1774`). -/
theorem lpNorm_bmW_sub_twelve_bmK_L4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    MemLp (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ∧
      lpNorm (fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω) 4 P ≤
        2 * Real.sqrt (d * (t₁ - t₀)) := by
  have hmemW := memLp_bmW hW t₀ hlt 4
  have hmemK := memLp_bmK hW t₀ hlt 4
  have hW4 := lpNorm_bmW_le hW t₀ hlt (p := 2) (by omega)
  have hK4 := lpNorm_bmK_le hW t₀ hlt (p := 2) (by omega)
  norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at hW4 hK4 hmemW hmemK
  have h12K := lpNorm_memLp_smul (12 : ℝ) hmemK hK4
  have hsub := lpNorm_memLp_sub (by norm_num) hmemW h12K.1 hW4 h12K.2
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  set C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  set r : ℝ := Real.sqrt (d * (t₁ - t₀))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrdh : Real.sqrt d * Real.sqrt (t₁ - (t₀ : ℝ)) = r :=
    (Real.sqrt_mul (Nat.cast_nonneg d) (t₁ - t₀)).symm
  have hinv720 : (Real.sqrt 720)⁻¹ = Real.sqrt (1 / 720) := by rw [one_div, Real.sqrt_inv]
  have hsq720 : 12 * Real.sqrt (1 / 720) ≤ 1 / 2 := by
    have h12 : (12 : ℝ) = Real.sqrt 144 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1' : 12 * Real.sqrt (1 / 720) = Real.sqrt (1 / 5) := by
      rw [h12, ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h1', Real.sqrt_le_left (by norm_num)]; norm_num
  have hc : C * (3 / 2 : ℝ) ≤ 2 := by nlinarith [three_quarter_root_le]
  rw [hinv720, mul_assoc (Real.sqrt (1 / 720)) _ _, hrdh, show |(12 : ℝ)| = 12 by norm_num]
  calc C * r + 12 * (C * (Real.sqrt (1 / 720) * r))
      = (C * r) * (1 + 12 * Real.sqrt (1 / 720)) := by ring
    _ ≤ (C * r) * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (C * (3 / 2)) * r := by ring
    _ ≤ 2 * r := mul_le_mul_of_nonneg_right hc hr

/-- Combined `MemLp` and `L_2` bound for `hessian f (X ω) (Z ω)` under `(A.2), (A.3)`. -/
theorem lpNorm_hessian_apply_le_o3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hZ : MemLp Z 2 P) {B : ℝ} (hB : lpNorm Z 2 P ≤ B) :
    MemLp (fun ω ↦ hessian f (X ω) (Z ω)) 2 P ∧
      lpNorm (fun ω ↦ hessian f (X ω) (Z ω)) 2 P ≤ M₁ * B := by
  have hm : AEStronglyMeasurable (fun ω ↦ hessian f (X ω) (Z ω)) P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ha3.lipschitzWith_hessian.continuous.comp_aestronglyMeasurable hX).prodMk
        hZ.aestronglyMeasurable)
  let Mnn : ℝ≥0 := M₁.toNNReal
  have hM : (Mnn : ℝ) = M₁ := Real.coe_toNNReal M₁ ha2.nonneg
  have hsm : eLpNorm (fun ω ↦ (Mnn : ℝ) • Z ω) 2 P = (Mnn : ℝ≥0∞) * eLpNorm Z 2 P := by
    have h0 := eLpNorm_const_smul (Mnn : ℝ) Z 2 P
    change eLpNorm (fun ω ↦ (Mnn : ℝ) • Z ω) 2 P = _ at h0
    simpa [ENNReal.ofReal_coe_nnreal] using h0
  have he : eLpNorm (fun ω ↦ hessian f (X ω) (Z ω)) 2 P ≤ (Mnn : ℝ≥0∞) * eLpNorm Z 2 P := by
    rw [← hsm]
    refine eLpNorm_mono_ae hm (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Mnn), hM]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le _) (norm_nonneg _))
  have hfin : (Mnn : ℝ≥0∞) * eLpNorm Z 2 P < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hZ
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hM] at htr
  exact ⟨he.trans_lt hfin,
    le_trans (by simpa only [lpNorm] using htr) (mul_le_mul_of_nonneg_left hB ha2.nonneg)⟩

/-- Combined `MemLp` and `L_2` bound for `thirdDeriv f (X ω) (A ω) (B ω)` from `L_4` bounds. -/
theorem lpNorm_thirdDeriv_L4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {X A B : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hA : MemLp A 4 P) (hB : MemLp B 4 P) {Ba Bb : ℝ}
    (hBa : lpNorm A 4 P ≤ Ba) (hBb : lpNorm B 4 P ≤ Bb) (hBa0 : 0 ≤ Ba) :
    MemLp (fun ω ↦ thirdDeriv f (X ω) (A ω) (B ω)) 2 P ∧
      lpNorm (fun ω ↦ thirdDeriv f (X ω) (A ω) (B ω)) 2 P ≤ M₂ * Ba * Bb := by
  have hm : AEStronglyMeasurable (fun ω ↦ thirdDeriv f (X ω) (A ω) (B ω)) P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((ha4.continuous_thirdDeriv.comp_aestronglyMeasurable hX).prodMk
          hA.aestronglyMeasurable)).prodMk hB.aestronglyMeasurable)
  have b := memLp_lpNorm_thirdDeriv_two ha3 hm hA hB
  refine ⟨b.1, b.2.trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hBa hBb lpNorm_nonneg hBa0) ha3.nonneg).trans_eq
    (by ring)

/-- Stationary ULD `L_p` hypotheses for `X = uldPos ... t₀` and `V = uldVel ... t₀`. -/
theorem stationary_uld_lp_hypotheses_o3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let X := uldPos f γ u W x₀ v₀ t₀
    let V := uldVel f γ u W x₀ v₀ t₀
    AEStronglyMeasurable X P ∧
      (MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d)) ∧
      (MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) ∧
      (MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) ∧
      (MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
        lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d)) ∧
      (MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
        lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d)) :=
  ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).2.1.aestronglyMeasurable,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).1,
      global_lp_bounds_v_two ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 2) (by omega)).1,
      global_lp_bounds_v_four ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 3) (by omega)).1,
      global_lp_bounds_v_six ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).2.2,
      global_lp_bounds_nabla_f_two ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 2) (by omega)).2.2,
      global_lp_bounds_nabla_f_four ha1 ha2 hγ hu hW hz₀ hind ht₀⟩⟩

end StageAndThirdDerivHelpers

/-! ### General Stationary `L_2` QUICSORT Position Remainder Bound (Order 3) -/

section OrderThreePositionBound

/-- General stationary `L_2` bound for the third-order QUICSORT position remainder `R_X^{(3)}`. -/
theorem lpNorm_quicsortRemX3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RX3 := fun ω ↦ quicsortRemX3 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RX3 2 P ∧ lpNorm RX3 2 P ≤ quicsortRemCX3 γ u M₁ M₂ * d * h ^ 4 := by
  intro h RX3
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have hWK0 := (lpNorm_bmW_sub_twelve_bmK_le hW t₀ hlt hh1).1
  have hWK := lpNorm_memLp_smul (uldSigma γ u) hWK0.1 hWK0.2
  rw [abs_of_nonneg hσ] at hWK
  have hV1_raw := (lpNorm_quicsortV1_le hγ.le hu hW hV2 hV4 hV6 t₀ hlt hh1).1
  have hV1 : MemLp (fun ω ↦ V ω + uldSigma γ u •
        (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ V ω + uldSigma γ u •
        (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
        (Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d := by
    simpa only [quicsortV1_def] using hV1_raw
  have hu_g := lpNorm_memLp_smul u hg2.1 hg2.2
  rw [abs_of_pos hu, Real.sqrt_mul hM1 d] at hu_g
  have hHV1 := lpNorm_hessian_apply_le_o3 ha2 ha3 hX hV1.1 hV1.2
  have hu_HV1 := lpNorm_memLp_smul u hHV1.1 hHV1.2
  rw [abs_of_pos hu] at hu_HV1
  have hHWK0 := lpNorm_hessian_apply_le_o3 ha2 ha3 hX hWK0.1 hWK0.2
  have hsu_HWK0 := lpNorm_memLp_smul (uldSigma γ u * u) hHWK0.1 hHWK0.2
  rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hsu_HWK0
  have hI2M := lpNorm_quicsortI2_le ha3 lambdaMinus_pos.le lambdaMinus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hI2P := lpNorm_quicsortI2_le ha3 lambdaPlus_pos.le lambdaPlus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hIT1 := lpNorm_quicsortITilde1_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hI2M' : MemLp (fun ω ↦ quicsortI2 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI2 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
    simpa only [← quicsortLMinus_def] using hI2M
  have hI2P' : MemLp (fun ω ↦ quicsortI2 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI2 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
    simpa only [← quicsortLPlus_def] using hI2P
  have hIT1' : MemLp (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
    simpa only [← quicsortLPlus_def] using hIT1
  have s1 := lpNorm_memLp_smul (phiFn γ h 1 lambdaPlus) hI2M'.1 hI2M'.2
  have s2 := lpNorm_memLp_smul (phiFn γ h 1 lambdaMinus) hI2P'.1 hI2P'.2
  have s3 := lpNorm_memLp_smul (phiFn γ h 1 lambdaMinus) hIT1'.1 hIT1'.2
  have s12 := lpNorm_memLp_add one_le_two s1.1 s2.1 s1.2 s2.2
  have s123 := lpNorm_memLp_add one_le_two s12.1 s3.1 s12.2 s3.2
  have t6 := lpNorm_memLp_smul ((1 / 2 : ℝ) * u * h) s123.1 s123.2
  have t1 := lpNorm_memLp_smul
    (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2 + (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) hV1.1 hV1.2
  have t2 := lpNorm_memLp_smul (phiFn γ h 2 1 / h -
    ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 + (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)) hWK.1 hWK.2
  have t3 := lpNorm_memLp_smul
    (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
      (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)) hu_g.1 hu_g.2
  have t4 := lpNorm_memLp_smul (-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus -
    (-(1 / 6 : ℝ) * h ^ 3)) hu_HV1.1 hu_HV1.2
  have t5 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
    phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3))
    hsu_HWK0.1 hsu_HWK0.2
  have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
  have h1234 := lpNorm_memLp_add one_le_two h123.1 t4.1 h123.2 t4.2
  have h12345 := lpNorm_memLp_add one_le_two h1234.1 t5.1 h1234.2 t5.2
  have hcomb := lpNorm_memLp_sub one_le_two h12345.1 t6.1 h12345.2 t6.2
  have hRX3_eq : RX3 = fun ω ↦
      (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2 + (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) •
        (V ω + uldSigma γ u • (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
      (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 +
        (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)) •
        (uldSigma γ u • (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
      (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)) • (u • gradient f (X ω)) +
      (-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3)) •
        (u • hessian f (X ω) (V ω + uldSigma γ u •
          (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))) +
      (-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3)) •
        ((uldSigma γ u * u) • hessian f (X ω) (bmW W (t₀ : ℝ) t₁ ω -
          (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) -
      ((1 / 2 : ℝ) * u * h) • (phiFn γ h 1 lambdaPlus • quicsortI2 f (X ω)
          (quicsortLMinus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) + phiFn γ h 1 lambdaMinus • quicsortI2 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) + phiFn γ h 1 lambdaMinus • quicsortITilde1 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω)
            (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) := by
    funext ω; dsimp only [RX3]; exact quicsortRemX3_def ..
  rw [hRX3_eq]
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have c1 := abs_phiFn_one_sub_cubic_le hγ hh0.le zero_le_one
  rw [one_mul, one_pow, mul_one,
    show (1 / 6 : ℝ) * γ ^ 2 * 1 ^ 3 * h ^ 3 = (1 / 6 : ℝ) * γ ^ 2 * h ^ 3 by ring,
    show (1 / 24 : ℝ) * γ ^ 3 * 1 ^ 4 * h ^ 4 = (1 / 24 : ℝ) * γ ^ 3 * h ^ 4 by ring] at c1
  have c2 := abs_phiFn_two_1_div_sub_cubic_le hγ hh0
  have c3 := abs_phiFn_one_lambda_sum_sub_cubic_le hγ hh0.le
  have c4 := abs_remX3_hess1_le hγ hh0.le
  have c5 := abs_remX3_hess2_le hγ hh0.le
  have b1p := abs_phiFn_one_le hγ hh0.le lambdaPlus_pos.le
  have b1m := abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
  have hsd := sqrt_nat_le_cast d
  have h1_bd : |phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2 + (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)| *
        ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
      ((1 / 24 : ℝ) * γ ^ 3 * Real.sqrt u + (7 / 288 : ℝ) * γ ^ 3 * uldSigma γ u) *
        d * h ^ 4 :=
    (mul_le_mul c1 (mul_le_mul_of_nonneg_left hsd (by positivity)) (by positivity)
      (by positivity)).trans_eq (by ring)
  have h2_bd : |phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 +
          (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)| * (uldSigma γ u * ((3 / 2 : ℝ) * Real.sqrt d)) ≤
      (1 / 80 : ℝ) * γ ^ 3 * uldSigma γ u * d * h ^ 4 :=
    (mul_le_mul c2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsd (by norm_num)) hσ)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h3_bd : |-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
          (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)| *
        (u * (Real.sqrt M₁ * Real.sqrt d)) ≤
      (1 / 24 : ℝ) * γ ^ 2 * u * Real.sqrt M₁ * d * h ^ 4 :=
    (mul_le_mul c3 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsd (by positivity)) hu.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h4_bd : |-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3)| *
        (u * (M₁ * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d))) ≤
      ((1 / 12 : ℝ) * γ * u * Real.sqrt u * M₁ + (7 / 144 : ℝ) * γ * uldSigma γ u * u * M₁) *
        d * h ^ 4 :=
    (mul_le_mul c4
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsd (by positivity)) hM1) hu.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h5_bd : |-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3)| *
        (uldSigma γ u * u * (M₁ * ((3 / 2 : ℝ) * Real.sqrt d))) ≤
      (7 / 288 : ℝ) * γ * uldSigma γ u * u * M₁ * d * h ^ 4 :=
    (mul_le_mul c5
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsd (by norm_num)) hM1) (mul_nonneg hσ hu.le))
      (by positivity) (by positivity)).trans_eq (by ring)
  have h6_bd : |(1 / 2 : ℝ) * u * h| *
        (|phiFn γ h 1 lambdaPlus| * ((1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          |phiFn γ h 1 lambdaMinus| * ((1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          |phiFn γ h 1 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
            (Real.sqrt M₁ + lambdaMinus * M₁ * h *
              (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) ≤
      (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 4 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)]
    have hnnA : 0 ≤ (1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by positivity
    have hnnB : 0 ≤ (1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by positivity
    have hnnC : 0 ≤ (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
        (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
      have := lambdaMinus_pos; positivity
    have s1b := mul_le_mul_of_nonneg_right b1p hnnA
    have s2b := mul_le_mul_of_nonneg_right b1m hnnB
    have s3b : |phiFn γ h 1 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
          (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) ≤
        (lambdaMinus * h) * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * (d : ℝ)) :=
      mul_le_mul b1m (mul_le_mul_of_nonneg_left hsd (by have := lambdaMinus_pos; positivity))
        hnnC (mul_nonneg lambdaMinus_pos.le hh0.le)
    have hsum12 : (lambdaPlus * h) * ((1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          (lambdaMinus * h) * ((1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) =
        (1 / 12 : ℝ) * h ^ 3 * M₂ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
      linear_combination ((1 / 2 : ℝ) * h ^ 3 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) *
          (lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus + lambdaPlus_mul_lambdaMinus)
    have h_split : (1 / 2 : ℝ) * u * h * ((1 / 12 : ℝ) * h ^ 3 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d +
          (lambdaMinus * h) * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
            (Real.sqrt M₁ + lambdaMinus * M₁ * h *
              (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * (d : ℝ))) =
        ((2 / 27 : ℝ) * (u ^ 2 * M₂) + (2 / 9 : ℝ) * (uldSigma γ u * u * Real.sqrt u * M₂) +
          (1 / 6 : ℝ) * (uldSigma γ u ^ 2 * u * M₂) +
          lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) * d * h ^ 4 +
        (lambdaMinus ^ 2 * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
          lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 5 := by
      have hru : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      linear_combination ((1 / 24 : ℝ) * u * M₂ * (16 / 9 : ℝ) * d * h ^ 4) * hru
    have hh1' : h ≤ 1 := hh1
    have hlm0 : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
    have hlm_nn : 0 ≤ lambdaMinus := lambdaMinus_pos.le
    have hlm_sq : lambdaMinus ^ 2 ≤ 1 := sq_le_one_iff₀ hlm_nn |>.mpr hlm0
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have p1 : 0 ≤ u ^ 2 * M₂ := by positivity
    have p2 : 0 ≤ uldSigma γ u * u * Real.sqrt u * M₂ := by positivity
    have p3 : 0 ≤ uldSigma γ u ^ 2 * u * M₂ := by positivity
    have p4 : 0 ≤ u ^ 2 * M₁ * Real.sqrt M₁ := by positivity
    have p5 : 0 ≤ u ^ 2 * Real.sqrt u * M₁ ^ 2 := by positivity
    have p6 : 0 ≤ uldSigma γ u * u ^ 2 * M₁ ^ 2 := by positivity
    have hh5 : h ^ 5 ≤ h ^ 4 := by
      calc h ^ 5 = h * h ^ 4 := by ring
        _ ≤ 1 * h ^ 4 := mul_le_mul_of_nonneg_right hh1' (pow_nonneg hh0.le 4)
        _ = h ^ 4 := one_mul _
    have q14 : ((2 / 27 : ℝ) * (u ^ 2 * M₂) + (2 / 9 : ℝ) * (uldSigma γ u * u * Real.sqrt u * M₂) +
          (1 / 6 : ℝ) * (uldSigma γ u ^ 2 * u * M₂) +
          lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) * d * h ^ 4 ≤
        (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
          u ^ 2 * M₁ * Real.sqrt M₁) * d * h ^ 4 := by
      have hlm1 : lambdaMinus * (1 / 6 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd0) (pow_nonneg hh0.le 4)
      have t4' := (mul_le_mul_of_nonneg_right hlm1 p4).trans_eq (one_mul _)
      linarith only [p1, p2, p3, t4']
    have q5 : (lambdaMinus ^ 2 * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
          lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 5 ≤
        (u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 4 := by
      have hlm1 : lambdaMinus ^ 2 * (1 / 6 : ℝ) ≤ 1 := by
        linarith only [hlm_sq, sq_nonneg lambdaMinus]
      have hlm2 : lambdaMinus ^ 2 * (2 / 9 : ℝ) ≤ 1 := by
        linarith only [hlm_sq, sq_nonneg lambdaMinus]
      have h56 : lambdaMinus ^ 2 * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
            lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2) ≤
          u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2 := by
        have a1 := (mul_le_mul_of_nonneg_right hlm1 p5).trans_eq (one_mul _)
        have a2 := (mul_le_mul_of_nonneg_right hlm2 p6).trans_eq (one_mul _)
        exact add_le_add a1 a2
      exact mul_le_mul (mul_le_mul_of_nonneg_right h56 hd0) hh5 (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1b s2b) s3b)
      (by positivity)).trans (by rw [hsum12, h_split]; exact (add_le_add q14 q5).trans_eq (by ring))
  rw [quicsortRemCX3_def]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    h4_bd) h5_bd) h6_bd
  refine hsum.trans ?_
  have hr : ((1 / 24 : ℝ) * γ ^ 3 * Real.sqrt u + (7 / 288 : ℝ) * γ ^ 3 * uldSigma γ u) * d *
        h ^ 4 + (1 / 80 : ℝ) * γ ^ 3 * uldSigma γ u * d * h ^ 4 +
      (1 / 24 : ℝ) * γ ^ 2 * u * Real.sqrt M₁ * d * h ^ 4 +
      ((1 / 12 : ℝ) * γ * u * Real.sqrt u * M₁ +
        (7 / 144 : ℝ) * γ * uldSigma γ u * u * M₁) * d * h ^ 4 +
      (7 / 288 : ℝ) * γ * uldSigma γ u * u * M₁ * d * h ^ 4 +
      (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 4 =
      ((1 / 24 : ℝ) * (γ ^ 3 * Real.sqrt u) + (53 / 1440 : ℝ) * (γ ^ 3 * uldSigma γ u) +
        (1 / 24 : ℝ) * (γ ^ 2 * u * Real.sqrt M₁) + (1 / 12 : ℝ) * (γ * u * Real.sqrt u * M₁) +
        (7 / 96 : ℝ) * (γ * uldSigma γ u * u * M₁) +
        (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 4 := by ring
  rw [hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d))
    (pow_nonneg hh0.le 4)
  have pA : 0 ≤ γ ^ 3 * Real.sqrt u := by positivity
  have pB : 0 ≤ γ ^ 3 * uldSigma γ u := by positivity
  have pC : 0 ≤ γ ^ 2 * u * Real.sqrt M₁ := by positivity
  have pD : 0 ≤ γ * u * Real.sqrt u * M₁ := by positivity
  have pE : 0 ≤ γ * uldSigma γ u * u * M₁ := by positivity
  linarith only [pA, pB, pC, pD, pE]

end OrderThreePositionBound

end Papers.arxiv_2508_16485

end
