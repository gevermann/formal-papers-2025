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

public import Papers.arxiv_2508_16485.LangevinGlobalBounds
public import Papers.arxiv_2508_16485.UldTaylorExpansion
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# ULD Remainder Constants, `L_p` Integral Bounds, and Order-1 Remainder Bounds

This module defines the explicit Appendix C ULD remainder constants (`uldRemCX1`–`3`,
`uldRemCV1`–`3`), establishes reusable `L_p` Minkowski/iterated-integral bounds and stationary
displacement bounds, and proves the first-order strong `L_2` and weak expectation bounds
(`eq:ULD_remainder_strong_bounds_1`, `eq:ULD_remainder_weak_bounds_1`). Orders 2–3 and
`SolvesULD` specializations follow in `UldHigherRemainderBounds`.

## Source correspondence

* `thm:ULD_remainder_bounds`, `eq:ULD_remainder_strong_bounds_1`–`3`, and
  `eq:ULD_remainder_weak_bounds_1`–`3` in Appendix C (lines 1439–1520) of `arXiv:2508.16485v1`.

## Formalization notes

* Line 1393 (`eq:ULD_position_remainder_expansion_2`): uses the repaired inner upper limit `r₂`
  (already defined in `uldRemX2`).
* Line 1461: the paper's proof assumes `γ ^ 2 ≥ 2 * u * M₁` without stating it in
  `thm:ULD_remainder_bounds`; the formalization replaces `γ ^ 2 - u * m` by `γ ^ 2 + u * M₁`
  and `γ ^ 2 + 2 * u * M₁`, making the theorem valid for all `γ > 0` and `u > 0`.
* Lines 1479, 1497, and 1510: the paper drops an outer factor of `u` in the last `- u • (...)`
  term of each remainder bound (writing `u` instead of `u^2` in `R_x^{(3)}` and `R_v^{(2)}`,
  and `u^{1.5}` instead of `u^{2.5}` in `R_v^{(3)}`); `uldRemCX3`, `uldRemCV2`, and
  `uldRemCV3` include the exact `u^2` and `u^{2.5}` powers.
* Lines 1506–1511: the triple integral `∫∫∫ (r₂ - t₀) dr₃ dr₂ dr₁` equals `h ^ 4 / 12` rather
  than `h ^ 4 / 24`, so the `γ u^2 M₂ d` and `u^{2.5} √M₁ M₂ d` coefficients in `C_v^{(3)}`
  are `4 √3 / 24` and `3 √3 / 24` rather than `3 √3 / 24` and `2 √3 / 24`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Explicit ULD Remainder Constants -/

section Constants

/-- First-order ULD position remainder constant `C_x^{(1)}`. -/
def uldRemCX1 (γ u M₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (γ * Real.sqrt u + u * Real.sqrt M₁)

/-- Definitional expansion of `uldRemCX1`. -/
theorem uldRemCX1_def (γ u M₁ : ℝ) :
    uldRemCX1 γ u M₁ = (1 / 2 : ℝ) * (γ * Real.sqrt u + u * Real.sqrt M₁) := by rw [uldRemCX1]

/-- Positivity of `uldRemCX1`. -/
theorem uldRemCX1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (_hM : 0 ≤ M₁) :
    0 < uldRemCX1 γ u M₁ := by
  rw [uldRemCX1_def]
  have h1 : 0 < γ * Real.sqrt u := mul_pos hγ (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ u * Real.sqrt M₁ := mul_nonneg hu.le (Real.sqrt_nonneg M₁)
  linarith

/-- Second-order ULD position remainder constant `C_x^{(2)}`. -/
def uldRemCX2 (γ u M₁ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (γ ^ 2 * Real.sqrt u + γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u)

/-- Definitional expansion of `uldRemCX2`. -/
theorem uldRemCX2_def (γ u M₁ : ℝ) :
    uldRemCX2 γ u M₁ =
      (1 / 6 : ℝ) * (γ ^ 2 * Real.sqrt u + γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u) := by
  rw [uldRemCX2]

/-- Positivity of `uldRemCX2`. -/
theorem uldRemCX2_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M₁) :
    0 < uldRemCX2 γ u M₁ := by
  rw [uldRemCX2_def]
  have h1 : 0 < γ ^ 2 * Real.sqrt u := mul_pos (sq_pos_of_pos hγ) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u := by positivity
  linarith

/-- Third-order ULD position remainder constant `C_x^{(3)}`. -/
def uldRemCX3 (γ u M₁ M₂ : ℝ) : ℝ :=
  (1 / 24 : ℝ) *
    (γ * (γ ^ 2 + u * M₁) * Real.sqrt u + u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ +
      γ * u * M₁ * Real.sqrt u + Real.sqrt 3 * M₂ * u ^ 2)

/-- Definitional expansion of `uldRemCX3`. -/
theorem uldRemCX3_def (γ u M₁ M₂ : ℝ) :
    uldRemCX3 γ u M₁ M₂ =
      (1 / 24 : ℝ) *
        (γ * (γ ^ 2 + u * M₁) * Real.sqrt u + u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ +
          γ * u * M₁ * Real.sqrt u + Real.sqrt 3 * M₂ * u ^ 2) := by
  rw [uldRemCX3]

/-- Positivity of `uldRemCX3`. -/
theorem uldRemCX3_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 < uldRemCX3 γ u M₁ M₂ := by
  rw [uldRemCX3_def]
  have h1 : 0 < γ * (γ ^ 2 + u * M₁) * Real.sqrt u :=
    mul_pos (mul_pos hγ (by positivity)) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ + γ * u * M₁ * Real.sqrt u +
      Real.sqrt 3 * M₂ * u ^ 2 := by positivity
  linarith

/-- First-order ULD momentum remainder constant `C_v^{(1)}`. -/
def uldRemCV1 (γ u M₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (γ ^ 2 * Real.sqrt u + γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u)

/-- Definitional expansion of `uldRemCV1`. -/
theorem uldRemCV1_def (γ u M₁ : ℝ) :
    uldRemCV1 γ u M₁ =
      (1 / 2 : ℝ) * (γ ^ 2 * Real.sqrt u + γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u) := by
  rw [uldRemCV1]

/-- Positivity of `uldRemCV1`. -/
theorem uldRemCV1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM : 0 ≤ M₁) :
    0 < uldRemCV1 γ u M₁ := by
  rw [uldRemCV1_def]
  have h1 : 0 < γ ^ 2 * Real.sqrt u := mul_pos (sq_pos_of_pos hγ) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ * u * Real.sqrt M₁ + u * M₁ * Real.sqrt u := by positivity
  linarith

/-- Second-order ULD momentum remainder constant `C_v^{(2)}`. -/
def uldRemCV2 (γ u M₁ M₂ : ℝ) : ℝ :=
  (1 / 6 : ℝ) *
    (γ * (γ ^ 2 + u * M₁) * Real.sqrt u + u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ +
      γ * u * M₁ * Real.sqrt u + Real.sqrt 3 * M₂ * u ^ 2)

/-- Definitional expansion of `uldRemCV2`. -/
theorem uldRemCV2_def (γ u M₁ M₂ : ℝ) :
    uldRemCV2 γ u M₁ M₂ =
      (1 / 6 : ℝ) *
        (γ * (γ ^ 2 + u * M₁) * Real.sqrt u + u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ +
          γ * u * M₁ * Real.sqrt u + Real.sqrt 3 * M₂ * u ^ 2) := by
  rw [uldRemCV2]

/-- Positivity of `uldRemCV2`. -/
theorem uldRemCV2_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 < uldRemCV2 γ u M₁ M₂ := by
  rw [uldRemCV2_def]
  have h1 : 0 < γ * (γ ^ 2 + u * M₁) * Real.sqrt u :=
    mul_pos (mul_pos hγ (by positivity)) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ u * (γ ^ 2 + u * M₁) * Real.sqrt M₁ + γ * u * M₁ * Real.sqrt u +
      Real.sqrt 3 * M₂ * u ^ 2 := by positivity
  linarith

/-- Third-order ULD momentum remainder constant `C_v^{(3)}`. -/
def uldRemCV3 (γ u M₁ M₂ M₃ : ℝ) : ℝ :=
  (1 / 24 : ℝ) *
    (γ ^ 2 * (γ ^ 2 + 2 * u * M₁) * Real.sqrt u +
      γ * u * (γ ^ 2 + 2 * u * M₁) * Real.sqrt M₁ +
      u * (γ ^ 2 + u * M₁) * M₁ * Real.sqrt u +
      4 * Real.sqrt 3 * γ * u ^ 2 * M₂ +
      3 * Real.sqrt 3 * u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
      Real.sqrt 15 * u ^ 2 * Real.sqrt u * M₃)

/-- Definitional expansion of `uldRemCV3`. -/
theorem uldRemCV3_def (γ u M₁ M₂ M₃ : ℝ) :
    uldRemCV3 γ u M₁ M₂ M₃ =
      (1 / 24 : ℝ) *
        (γ ^ 2 * (γ ^ 2 + 2 * u * M₁) * Real.sqrt u +
          γ * u * (γ ^ 2 + 2 * u * M₁) * Real.sqrt M₁ +
          u * (γ ^ 2 + u * M₁) * M₁ * Real.sqrt u +
          4 * Real.sqrt 3 * γ * u ^ 2 * M₂ +
          3 * Real.sqrt 3 * u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
          Real.sqrt 15 * u ^ 2 * Real.sqrt u * M₃) := by
  rw [uldRemCV3]

/-- Positivity of `uldRemCV3`. -/
theorem uldRemCV3_pos {γ u M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) : 0 < uldRemCV3 γ u M₁ M₂ M₃ := by
  rw [uldRemCV3_def]
  have h1 : 0 < γ ^ 2 * (γ ^ 2 + 2 * u * M₁) * Real.sqrt u :=
    mul_pos (mul_pos (sq_pos_of_pos hγ) (by positivity)) (Real.sqrt_pos.mpr hu)
  have h2 : 0 ≤ γ * u * (γ ^ 2 + 2 * u * M₁) * Real.sqrt M₁ +
      u * (γ ^ 2 + u * M₁) * M₁ * Real.sqrt u + 4 * Real.sqrt 3 * γ * u ^ 2 * M₂ +
      3 * Real.sqrt 3 * u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ +
      Real.sqrt 15 * u ^ 2 * Real.sqrt u * M₃ := by positivity
  linarith

end Constants

/-! ### Dimension Powers and Iterated Minkowski Integral Helpers -/

section Helpers

/-- For any natural dimension `d`, `√d ≤ d`. -/
theorem sqrt_nat_le_cast (d : ℕ) : Real.sqrt d ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs1 : (1 : ℝ) ≤ Real.sqrt d := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
    have hmul := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg d)
    simpa [Real.mul_self_sqrt (Nat.cast_nonneg d)] using hmul

/-- Identity `(d : ℝ) ^ (1.5 : ℝ) = d * √d` for natural `d`. -/
theorem rpow_three_halves_nat (d : ℕ) : (d : ℝ) ^ (1.5 : ℝ) = (d : ℝ) * Real.sqrt d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Monotonicity `(d : ℝ) ≤ (d : ℝ) ^ (1.5 : ℝ)` for natural `d`. -/
theorem cast_le_rpow_three_halves_nat (d : ℕ) : (d : ℝ) ≤ (d : ℝ) ^ (1.5 : ℝ) := by
  rw [rpow_three_halves_nat]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hs1 : (1 : ℝ) ≤ Real.sqrt d := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith

/-- Monotonicity `√d ≤ (d : ℝ) ^ (1.5 : ℝ)` for natural `d`. -/
theorem sqrt_le_rpow_three_halves_nat (d : ℕ) : Real.sqrt d ≤ (d : ℝ) ^ (1.5 : ℝ) :=
  (sqrt_nat_le_cast d).trans (cast_le_rpow_three_halves_nat d)

private def clampLocal (a b r : ℝ) : ℝ := max a (min b r)

private lemma clampLocal_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampLocal a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampLocal_eq {a b r : ℝ} (hr : r ∈ Icc a b) : clampLocal a b r = r := by
  dsimp only [clampLocal]; rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Joint `MemLp` and Minkowski `L_p` bound for an interval integral of a path-continuous
process. -/
theorem memLp_and_lpNorm_intervalIntegral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {X : ℝ → Ω → E} (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    {C : ℝ → ℝ} (hC_int : IntegrableOn C (Ioc a b) volume)
    (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ C r) :
    MemLp (fun ω ↦ ∫ r in a..b, X r ω) p P ∧
      lpNorm (fun ω ↦ ∫ r in a..b, X r ω) p P ≤ ∫ r in a..b, C r := by
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  let X' : ℝ → Ω → E := fun r ω ↦ X (clampLocal a b r) ω
  have hX'_c : ∀ ω, Continuous (fun r ↦ X' r ω) := fun ω ↦
    (hX_c ω).comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (clampLocal_mem hab)
  have hX'_m : ∀ r, Measurable (X' r) := fun r ↦ hX_m _ (clampLocal_mem hab r)
  have hX'_uncurry : Measurable (Function.uncurry X') :=
    measurable_uncurry_of_continuous_of_measurable hX'_c hX'_m
  have hae_eq : Function.uncurry X =ᵐ[μI.prod P] Function.uncurry X' := by
    change ∀ᵐ z ∂(μI.prod P), Function.uncurry X z = Function.uncurry X' z
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) (by
      rw [Measure.prod_prod,
        show μI (Ioc a b)ᶜ = 0 by
          rw [Measure.restrict_apply' measurableSet_Ioc, compl_inter_self, measure_empty],
        zero_mul] :
        (μI.prod P) ((Ioc a b)ᶜ ×ˢ (univ : Set Ω)) = 0)
    refine ⟨fun hmem ↦ hz ?_, mem_univ z.2⟩
    change X z.1 z.2 = X (clampLocal a b z.1) z.2
    rw [clampLocal_eq ⟨hmem.1.le, hmem.2⟩]
  have hX_meas : AEStronglyMeasurable (Function.uncurry X) (μI.prod P) :=
    hX'_uncurry.aestronglyMeasurable.congr hae_eq.symm
  have hp0 : p ≠ 0 := by positivity
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hm_norm : Measurable (fun r : ℝ ↦
      ((∫⁻ ω, ‖X' r ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)).toReal) := by
    have hm1 : Measurable (fun z : ℝ × Ω ↦ ‖X' z.1 z.2‖ₑ ^ p.toReal) :=
      (hX'_uncurry.eNorm).pow_const p.toReal
    exact ((hm1.lintegral_prod_right').pow_const (1 / p.toReal)).ennreal_toReal
  have hae_lp : (fun r : ℝ ↦
      ((∫⁻ ω, ‖X' r ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)).toReal) =ᵐ[μI]
      fun r ↦ lpNorm (X r) p P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    have hmem := hX_mem r hr'
    have heq : ∀ ω, X' r ω = X r ω := fun ω ↦ by dsimp only [X']; rw [clampLocal_eq hr']
    simp_rw [heq]
    rw [lpNorm, eLpNorm_eq_eLpNorm' hp0 hp_top hmem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
  have hX_int : IntegrableOn (fun r ↦ lpNorm (X r) p P) (Ioc a b) volume := by
    refine hC_int.mono' (hm_norm.aestronglyMeasurable.congr hae_lp) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    exact hX_bd r ⟨hr.1.le, hr.2⟩
  have hmink := lpNorm_intervalIntegral_le hab hp hp_top hX_meas
    (fun r hr ↦ hX_mem r ⟨hr.1.le, hr.2⟩) hX_int
  have hmeas_int : Measurable (fun ω ↦ ∫ r in a..b, X r ω) :=
    measurable_intervalIntegral_of_continuousOn_of_measurable hab hX_c hX_m
  have h_eLp : eLpNorm (fun ω ↦ ∫ r in a..b, X r ω) p P ≤
      ENNReal.ofReal (∫ r in a..b, lpNorm (X r) p P) := by
    have hX_swap : AEStronglyMeasurable (fun z : Ω × ℝ ↦ X z.2 z.1) (P.prod μI) :=
      hX_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_swap.quasiMeasurePreserving)
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_int.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    have h1 : (∫⁻ ω, ‖∫ r in a..b, X r ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) ≤
        (∫⁻ ω, (∫⁻ r, ‖X r ω‖ₑ ∂μI) ^ p.toReal ∂P) ^ (1 / p.toReal) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity)
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [intervalIntegral.integral_of_le hab]
      exact eNorm_integral_le_lintegral_eNorm _
    have h2 := h1.trans (TauCeti.lintegral_Lp_lintegral_le (f := fun ω r ↦ ‖X r ω‖ₑ)
      hX_swap.eNorm hp1)
    have hae_r : (fun r ↦ (∫⁻ ω, ‖X r ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)) =ᵐ[μI]
        fun r ↦ ENNReal.ofReal (lpNorm (X r) p P) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hmem := hX_mem r ⟨hr.1.le, hr.2⟩
      rw [ofReal_lpNorm hmem, eLpNorm_eq_eLpNorm' hp0 hp_top hmem.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
    rwa [lintegral_congr_ae hae_r,
      ← ofReal_integral_eq_lintegral_ofReal hX_int (.of_forall fun _ ↦ lpNorm_nonneg),
      ← intervalIntegral.integral_of_le hab] at h2
  have hmem_int : MemLp (fun ω ↦ ∫ r in a..b, X r ω) p P :=
    h_eLp.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem_int, hmink.trans ?_⟩
  exact intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hX_int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hC_int)
    fun r hr ↦ hX_bd r hr

/-- Propagation of polynomial `L_p` growth `B * (r - a)^k` under primitive integration. -/
theorem primitive_pow_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    (k : ℕ) (B : ℝ) (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ B * (r - a) ^ k) :
    (∀ ω, ContinuousOn (fun r₁ ↦ ∫ r in a..r₁, X r ω) (Icc a b)) ∧
      (∀ r₁ ∈ Icc a b, Measurable (fun ω ↦ ∫ r in a..r₁, X r ω)) ∧
      (∀ r₁ ∈ Icc a b, MemLp (fun ω ↦ ∫ r in a..r₁, X r ω) p P) ∧
      (∀ r₁ ∈ Icc a b,
        lpNorm (fun ω ↦ ∫ r in a..r₁, X r ω) p P ≤
          (B / ((k : ℝ) + 1)) * (r₁ - a) ^ (k + 1)) := by
  have hcont : ∀ ω, ContinuousOn (fun r₁ ↦ ∫ r in a..r₁, X r ω) (Icc a b) := fun ω ↦
    continuousOn_intervalIntegral_Icc hab (hX_c ω)
  have hstep : ∀ r₁ ∈ Icc a b, MemLp (fun ω ↦ ∫ r in a..r₁, X r ω) p P ∧
      lpNorm (fun ω ↦ ∫ r in a..r₁, X r ω) p P ≤ (B / ((k : ℝ) + 1)) * (r₁ - a) ^ (k + 1) := by
    intro r₁ hr₁
    have hsub : Icc a r₁ ⊆ Icc a b := Icc_subset_Icc_right hr₁.2
    have hC_int : IntegrableOn (fun r ↦ B * (r - a) ^ k) (Ioc a r₁) volume :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow k)
        |>.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hres := memLp_and_lpNorm_intervalIntegral_le hr₁.1 hp hp_top
      (fun ω ↦ (hX_c ω).mono hsub) (fun r hr ↦ hX_m r (hsub hr))
      (fun r hr ↦ hX_mem r (hsub hr)) hC_int (fun r hr ↦ hX_bd r (hsub hr))
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    have hd : ∀ r ∈ uIcc a r₁,
        HasDerivAt (fun t : ℝ ↦ (B / ((k : ℝ) + 1)) * (t - a) ^ (k + 1))
          (B * (r - a) ^ k) r := fun r _ ↦ by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hpow := ((hasDerivAt_id r).sub_const a).pow (k + 1)
      refine (hpow.const_mul (B / ((k : ℝ) + 1))).congr_deriv ?_
      simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow k)).intervalIntegrable a r₁)
    rw [hid]
    simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
  refine ⟨hcont, fun r₁ hr₁ ↦ measurable_intervalIntegral_of_continuousOn_of_measurable hr₁.1
    (fun ω ↦ (hX_c ω).mono (Icc_subset_Icc_right hr₁.2))
    (fun r hr ↦ hX_m r (Icc_subset_Icc_right hr₁.2 hr)),
    fun r₁ hr₁ ↦ (hstep r₁ hr₁).1, fun r₁ hr₁ ↦ (hstep r₁ hr₁).2⟩

/-- Double iterated integral `L_p` bound under uniform bound `B`. -/
theorem iterated2_const_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    (B : ℝ) (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, X r₂ ω) p P ∧
      lpNorm (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, X r₂ ω) p P ≤
        (1 / 2 : ℝ) * (b - a) ^ 2 * B := by
  have h1 := primitive_pow_bound hab hp hp_top hX_c hX_m hX_mem 0 B
    (fun r hr ↦ by simpa using hX_bd r hr)
  have h2 := primitive_pow_bound hab hp hp_top h1.1 h1.2.1 h1.2.2.1 1 B
    (fun r hr ↦ (h1.2.2.2 r hr).trans_eq (by ring))
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine ⟨h2.2.2.1 b hb, (h2.2.2.2 b hb).trans_eq (by ring)⟩

/-- Triple iterated integral `L_p` bound under uniform bound `B`. -/
theorem iterated3_const_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    (B : ℝ) (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, X r₃ ω) p P ∧
      lpNorm (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, X r₃ ω) p P ≤
        (1 / 6 : ℝ) * (b - a) ^ 3 * B := by
  have h1 := primitive_pow_bound hab hp hp_top hX_c hX_m hX_mem 0 B
    (fun r hr ↦ by simpa using hX_bd r hr)
  have h2 := primitive_pow_bound hab hp hp_top h1.1 h1.2.1 h1.2.2.1 1 B
    (fun r hr ↦ (h1.2.2.2 r hr).trans_eq (by ring))
  have h3 := primitive_pow_bound hab hp hp_top h2.1 h2.2.1 h2.2.2.1 2 (B / 2)
    (fun r hr ↦ (h2.2.2.2 r hr).trans_eq (by ring))
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine ⟨h3.2.2.1 b hb, (h3.2.2.2 b hb).trans_eq (by ring)⟩

/-- Quadruple iterated integral `L_p` bound under uniform bound `B`. -/
theorem iterated4_const_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    (B : ℝ) (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, X r₄ ω) p P ∧
      lpNorm (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, X r₄ ω) p P ≤
        (1 / 24 : ℝ) * (b - a) ^ 4 * B := by
  have h1 := primitive_pow_bound hab hp hp_top hX_c hX_m hX_mem 0 B
    (fun r hr ↦ by simpa using hX_bd r hr)
  have h2 := primitive_pow_bound hab hp hp_top h1.1 h1.2.1 h1.2.2.1 1 B
    (fun r hr ↦ (h1.2.2.2 r hr).trans_eq (by ring))
  have h3 := primitive_pow_bound hab hp hp_top h2.1 h2.2.1 h2.2.2.1 2 (B / 2)
    (fun r hr ↦ (h2.2.2.2 r hr).trans_eq (by ring))
  have h4 := primitive_pow_bound hab hp hp_top h3.1 h3.2.1 h3.2.2.1 3 (B / 6)
    (fun r hr ↦ (h3.2.2.2 r hr).trans_eq (by ring))
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine ⟨h4.2.2.1 b hb, (h4.2.2.2 b hb).trans_eq (by ring)⟩

/-- Triple iterated integral `L_p` bound under linear bound `B * (r - a)`. -/
theorem iterated3_linear_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r)) (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) p P)
    (B : ℝ) (hX_bd : ∀ r ∈ Icc a b, lpNorm (X r) p P ≤ B * (r - a)) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, X r₃ ω) p P ∧
      lpNorm (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, X r₃ ω) p P ≤
        (1 / 24 : ℝ) * (b - a) ^ 4 * B := by
  have h1 := primitive_pow_bound hab hp hp_top hX_c hX_m hX_mem 1 B
    (fun r hr ↦ by simpa using hX_bd r hr)
  have h2 := primitive_pow_bound hab hp hp_top h1.1 h1.2.1 h1.2.2.1 2 (B / 2)
    (fun r hr ↦ (h1.2.2.2 r hr).trans_eq (by ring))
  have h3 := primitive_pow_bound hab hp hp_top h2.1 h2.2.1 h2.2.2.1 3 (B / 6)
    (fun r hr ↦ (h2.2.2.2 r hr).trans_eq (by ring))
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine ⟨h3.2.2.1 b hb, (h3.2.2.2 b hb).trans_eq (by ring)⟩

/-- Combined `MemLp` and `lpNorm` triangle inequality for addition. -/
theorem lpNorm_memLp_add {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f p P) (hg : MemLp g p P) {B₁ B₂ : ℝ}
    (h1 : lpNorm f p P ≤ B₁) (h2 : lpNorm g p P ≤ B₂) :
    MemLp (fun ω ↦ f ω + g ω) p P ∧ lpNorm (fun ω ↦ f ω + g ω) p P ≤ B₁ + B₂ :=
  ⟨hf.add hg, (lpNorm_add_le hf hp).trans (add_le_add h1 h2)⟩

/-- Combined `MemLp` and `lpNorm` triangle inequality for subtraction. -/
theorem lpNorm_memLp_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f p P) (hg : MemLp g p P) {B₁ B₂ : ℝ}
    (h1 : lpNorm f p P ≤ B₁) (h2 : lpNorm g p P ≤ B₂) :
    MemLp (fun ω ↦ f ω - g ω) p P ∧ lpNorm (fun ω ↦ f ω - g ω) p P ≤ B₁ + B₂ :=
  ⟨hf.sub hg, (lpNorm_sub_le hf hp).trans (add_le_add h1 h2)⟩

/-- Combined `MemLp` and `lpNorm` scaling bound. -/
theorem lpNorm_memLp_smul {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {p : ℝ≥0∞} (c : ℝ) {f : Ω → E}
    (hf : MemLp f p P) {B : ℝ} (h1 : lpNorm f p P ≤ B) :
    MemLp (fun ω ↦ c • f ω) p P ∧ lpNorm (fun ω ↦ c • f ω) p P ≤ |c| * B := by
  refine ⟨hf.const_smul c, ?_⟩
  have h0 := (lpNorm_const_smul c f P).le.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg c))
  simp only [coe_nnNorm, Real.norm_eq_abs] at h0
  exact h0

/-- Combined `MemLp` and `lpNorm` negation bound. -/
theorem lpNorm_memLp_neg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} {f : Ω → E} (hf : MemLp f p P) {B : ℝ}
    (h1 : lpNorm f p P ≤ B) :
    MemLp (fun ω ↦ -f ω) p P ∧ lpNorm (fun ω ↦ -f ω) p P ≤ B :=
  ⟨hf.neg, (lpNorm_neg f p P).le.trans h1⟩

/-- Measurability of `ω ↦ hessian f (x ω) (y ω)` when `hessian f` is continuous. -/
theorem meas_hessian_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous (hessian f))
    {x y : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω ↦ hessian f (x ω) (y ω)) :=
  ((hf.comp continuous_fst).clm_apply continuous_snd).measurable.comp (hx.prodMk hy)

/-- Measurability of `ω ↦ thirdDeriv f (x ω) (y ω) (z ω)` when `thirdDeriv f` is continuous. -/
theorem meas_thirdDeriv_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous (thirdDeriv f))
    {x y z : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) : Measurable (fun ω ↦ thirdDeriv f (x ω) (y ω) (z ω)) :=
  (((hf.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
    (continuous_snd.comp continuous_snd)).measurable.comp (hx.prodMk (hy.prodMk hz))

/-- Combined `MemLp` and `L_2` Cauchy–Schwarz bound for `thirdDeriv f (x ω) (a ω) (b ω)`. -/
theorem memLp_lpNorm_thirdDeriv_two {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    {x a b : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ thirdDeriv f (x ω) (a ω) (b ω)) P)
    (ha : MemLp a 4 P) (hb : MemLp b 4 P) :
    MemLp (fun ω ↦ thirdDeriv f (x ω) (a ω) (b ω)) 2 P ∧
      lpNorm (fun ω ↦ thirdDeriv f (x ω) (a ω) (b ω)) 2 P ≤
        M₂ * lpNorm a 4 P * lpNorm b 4 P := by
  have ha' : MemLp a (2 * (2 : ℝ≥0∞)) P := by norm_num; exact ha
  have hb' : MemLp b (2 * (2 : ℝ≥0∞)) P := by norm_num; exact hb
  have h := lpNorm_le_mul_lpNorm_two_mul ha3.nonneg hh ha' hb'
    fun ω ↦ ha3.norm_thirdDeriv_apply_le (x ω) (a ω) (b ω)
  simpa only [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using h

/-- Combined `MemLp` and `L_p` operator-norm bound for `hessian f (x ω) (v ω)`. -/
theorem hessian_apply_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {p : ℝ≥0∞} {x v : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ hessian f (x ω) (v ω)) P)
    (hmem : MemLp v p P) :
    MemLp (fun ω ↦ hessian f (x ω) (v ω)) p P ∧
      lpNorm (fun ω ↦ hessian f (x ω) (v ω)) p P ≤ M₁ * lpNorm v p P :=
  ⟨(hmem.norm.const_mul M₁).mono' hh (.of_forall fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le (x ω)) (norm_nonneg _))),
    (lpNorm_hessian_bounds ha1 ha2 ha3.differentiable_gradient hh hmem).2⟩

/-- Combined `MemLp` and `L_2` triangle bound for `γ^2 • I - (c * u) • hessian f x I`. -/
theorem gamma_sq_sub_hessian_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    {x I : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ hessian f (x ω) (I ω)) P)
    (hI : MemLp I 2 P) {B : ℝ} (hB : lpNorm I 2 P ≤ B) :
    MemLp (fun ω ↦ γ ^ 2 • I ω - (c * u) • hessian f (x ω) (I ω)) 2 P ∧
      lpNorm (fun ω ↦ γ ^ 2 • I ω - (c * u) • hessian f (x ω) (I ω)) 2 P ≤
        (γ ^ 2 + c * u * M₁) * B := by
  have hs1 := lpNorm_memLp_smul (γ ^ 2) hI hB
  rw [abs_of_nonneg (sq_nonneg γ)] at hs1
  have hhm := hessian_apply_memLp ha1 ha2 ha3 hh hI
  have hs2 := lpNorm_memLp_smul (c * u) hhm.1
    (hhm.2.trans (mul_le_mul_of_nonneg_left hB ha2.nonneg))
  rw [abs_of_nonneg (mul_nonneg hc hu)] at hs2
  have hsub := lpNorm_memLp_sub one_le_two hs1.1 hs2.1 hs1.2 hs2.2
  exact ⟨hsub.1, hsub.2.trans_eq (by ring)⟩

/-- Stationary `L_{2p}` membership of `uldVel`, `uldPos`, and `gradient f ∘ uldPos`. -/
theorem uld_pos_grad_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {r : ℝ} (hr : 0 ≤ r) {p : ℕ} (_hp : 1 ≤ p) :
    MemLp (uldVel f γ u W x₀ v₀ r) ((2 * p : ℕ) : ℝ≥0∞) P ∧
      MemLp (uldPos f γ u W x₀ v₀ r) ((2 * p : ℕ) : ℝ≥0∞) P ∧
      MemLp (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ r ω)) ((2 * p : ℕ) : ℝ≥0∞) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hq : ((2 * p : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (2 * p)
  have hv_law := hasLaw_uldVel_gaussianVec ha1 ha2 hγ hu hW hz₀ hind hr
  have hx_law := hasLaw_uldPos_targetGibbsMeasure ha1 ha2 hγ hu hW hz₀ hind hr
  have hv_mem : MemLp (uldVel f γ u W x₀ v₀ r) ((2 * p : ℕ) : ℝ≥0∞) P :=
    hv_law.memLp (memLp_id_gaussianVec hu.le hq)
  have hx_mem : MemLp (uldPos f γ u W x₀ v₀ r) ((2 * p : ℕ) : ℝ≥0∞) P :=
    hx_law.memLp (ha1.memLp_id_targetGibbsMeasure hq)
  have hg_mem : MemLp (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ r ω))
      ((2 * p : ℕ) : ℝ≥0∞) P := by
    have hgrad_cont : Continuous (gradient f) := ha2.continuous_gradient
    have hmeas : AEStronglyMeasurable (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ r ω)) P :=
      hgrad_cont.measurable.aemeasurable.comp_aemeasurable hx_law.aemeasurable
        |>.aestronglyMeasurable
    refine ((memLp_const (‖gradient f 0‖)).add (hx_mem.norm.const_mul M₁)).mono' hmeas
      (.of_forall fun ω ↦ ?_)
    have h1 := norm_sub_norm_le (gradient f (uldPos f γ u W x₀ v₀ r ω)) (gradient f 0)
    have h2 := ha2.lipschitz (uldPos f γ u W x₀ v₀ r ω) 0
    simp only [sub_zero] at h2
    change ‖gradient f (uldPos f γ u W x₀ v₀ r ω)‖ ≤
      ‖gradient f 0‖ + M₁ * ‖uldPos f γ u W x₀ v₀ r ω‖
    linarith
  exact ⟨hv_mem, hx_mem, hg_mem⟩

/-- Produces measurable initial random variables `(x₀', v₀')` a.e. equal to `(x₀, v₀)` while
preserving the Gibbs law, Brownian independence, and entire ULD paths. -/
theorem exists_measurable_uld_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ u : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (_hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    ∃ x₀' v₀' : Ω → EuclideanSpace ℝ (Fin d),
      Measurable x₀' ∧ Measurable v₀' ∧
      HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P ∧
      IndepFun (fun ω ↦ (x₀' ω, v₀' ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      ∀ᵐ ω ∂P, ∀ r : ℝ,
        uldPos f γ u W x₀ v₀ r ω = uldPos f γ u W x₀' v₀' r ω ∧
        uldVel f γ u W x₀ v₀ r ω = uldVel f γ u W x₀' v₀' r ω := by
  let z₀' := hz₀.aemeasurable.mk (fun ω ↦ phasePack d (x₀ ω, v₀ ω))
  let x₀' : Ω → EuclideanSpace ℝ (Fin d) := phaseFst d ∘ z₀'
  let v₀' : Ω → EuclideanSpace ℝ (Fin d) := phaseSnd d ∘ z₀'
  have hx₀' : Measurable x₀' :=
    (phaseFst d).continuous.measurable.comp hz₀.aemeasurable.measurable_mk
  have hv₀' : Measurable v₀' :=
    (phaseSnd d).continuous.measurable.comp hz₀.aemeasurable.measurable_mk
  have hae_z : (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) =ᵐ[P] z₀' := hz₀.aemeasurable.ae_eq_mk
  have hz₀' : HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P := by
    have hpack : (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) = z₀' :=
      funext fun ω ↦ phasePack_phaseFst_phaseSnd (z₀' ω)
    rw [hpack]; exact hz₀.congr hae_z.symm
  have hae_pair : (fun ω ↦ (x₀ ω, v₀ ω)) =ᵐ[P] (fun ω ↦ (x₀' ω, v₀' ω)) :=
    hae_z.mono fun ω hω ↦ by
      have h1 := congrArg (phaseFst d) hω
      have h2 := congrArg (phaseSnd d) hω
      simp only [phaseFst_phasePack, phaseSnd_phasePack] at h1 h2
      exact Prod.ext h1 h2
  have hind' : IndepFun (fun ω ↦ (x₀' ω, v₀' ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind.congr hae_pair .rfl
  refine ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae_z.mono fun ω hω r ↦ ?_⟩
  simp only [uldPos_def, uldVel_def, uldFlow_def, hω, x₀', v₀', Function.comp_apply,
    phasePack_phaseFst_phaseSnd, and_self]

end Helpers

/-! ### Stationary Displacement Bound (`L_{2p}` of `x_r - x_{t₀}`) and Order-1 Bounds -/

section DisplacementAndOrderOne

/-- Stationary `L_{2p}` displacement bound `‖x_r - x_{t₀}‖_{L_{2p}} ≤ (r - t₀) C(p) √(u d)` for
`0 ≤ t₀ ≤ r`. -/
theorem lpNorm_uldPos_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr : t₀ ≤ r) {p : ℕ} (hp : 1 ≤ p) :
    MemLp (fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω)
        ((2 * p : ℕ) : ℝ≥0∞) P ∧
      lpNorm (fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω)
          ((2 * p : ℕ) : ℝ≥0∞) P ≤
        (r - t₀) * ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
          Real.sqrt (u * d) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  have hsol' := solvesULD_uldPos_uldVel r ha2 γ u hW.continuous_path x₀' v₀'
  have hcont : ∀ ω, ContinuousOn (fun s ↦ uldVel f γ u W x₀' v₀' s ω) (Icc t₀ r) :=
    fun ω ↦ (continuous_uldVel f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hmeas : ∀ s ∈ Icc t₀ r, Measurable (uldVel f γ u W x₀' v₀' s) := fun s hs ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hs.1)
  have hmem : ∀ s ∈ Icc t₀ r,
      MemLp (uldVel f γ u W x₀' v₀' s) ((2 * p : ℕ) : ℝ≥0∞) P := fun s hs ↦
    (uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1) hp).1
  have hbd : ∀ s ∈ Icc t₀ r,
      lpNorm (uldVel f γ u W x₀' v₀' s) ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (u * d) *
          (s - t₀) ^ 0 := fun s hs ↦ by
    simpa only [pow_zero, mul_one] using
      global_lp_bounds_v ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1) hp
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    have : 1 ≤ 2 * p := by omega
    exact_mod_cast this
  have hprim := primitive_pow_bound hr hp1 (ENNReal.natCast_ne_top (2 * p))
    hcont hmeas hmem 0 _ hbd
  have heq_sub : (fun ω ↦ ∫ s in t₀..r, uldVel f γ u W x₀' v₀' s ω) =ᵐ[P]
      fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω := by
    refine hae.mono fun ω hω ↦ ?_
    have hp_eq := hsol'.pos_sub_eq ht₀ hr le_rfl ω
    dsimp only
    rw [(hω r).1, (hω t₀).1, hp_eq, add_sub_cancel_left]
  have hrm := right_mem_Icc.mpr hr
  have hmem_int := hprim.2.2.1 r hrm
  have hlp_int := hprim.2.2.2 r hrm
  refine ⟨hmem_int.ae_eq heq_sub, ?_⟩
  rw [show lpNorm (fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω)
      ((2 * p : ℕ) : ℝ≥0∞) P =
      lpNorm (fun ω ↦ ∫ s in t₀..r, uldVel f γ u W x₀' v₀' s ω) ((2 * p : ℕ) : ℝ≥0∞) P by
    simp only [lpNorm, eLpNorm_congr_ae heq_sub]]
  refine hlp_int.trans_eq ?_
  norm_num; ring

/-- First-order ULD remainder strong `L₂` bounds (`eq:ULD_remainder_strong_bounds_1`). -/
theorem uld_remainder_strong_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    (MemLp (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) ∧
    (MemLp (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  let x' := uldPos f γ u W x₀' v₀'
  let v' := uldVel f γ u W x₀' v₀'
  have hx_c : ∀ ω, ContinuousOn (fun r ↦ x' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldPos f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hv_c : ∀ ω, ContinuousOn (fun r ↦ v' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldVel f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x' r) := fun r hr ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v' r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hg_c : ∀ ω, ContinuousOn (fun r ↦ gradient f (x' r ω)) (Icc t₀ t₁) := fun ω ↦
    ha2.continuous_gradient.comp_continuousOn (hx_c ω)
  have hg_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ gradient f (x' r ω)) := fun r hr ↦
    ha2.continuous_gradient.measurable.comp (hx_m r hr)
  have hv_mem : ∀ r ∈ Icc t₀ t₁, MemLp (v' r) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).1
  have hg_mem : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ gradient f (x' r ω)) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).2.2
  have hiv2 := iterated2_const_bound hlt one_le_two ENNReal.ofNat_ne_top hv_c hv_m hv_mem
    (Real.sqrt (u * d)) fun r hr ↦
      global_lp_bounds_v_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hig2 := iterated2_const_bound hlt one_le_two ENNReal.ofNat_ne_top hg_c hg_m hg_mem
    (Real.sqrt (M₁ * d)) fun r hr ↦
      global_lp_bounds_nabla_f_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hae_x1 : (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemX1_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hae_v1 : (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemV1_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hrx1 : MemLp (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
    have t1 := lpNorm_memLp_neg (lpNorm_memLp_smul γ hiv2.1 hiv2.2).1
      (lpNorm_memLp_smul γ hiv2.1 hiv2.2).2
    have t2 := lpNorm_memLp_smul u hig2.1 hig2.2
    have hcomb := lpNorm_memLp_sub one_le_two t1.1 t2.1 t1.2 t2.2
    simp only [uldRemX1_def]
    refine ⟨hcomb.1, hcomb.2.trans_eq ?_⟩
    rw [abs_of_pos hγ, abs_of_pos hu, Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg,
      uldRemCX1_def]
    ring
  have hrv1 : MemLp (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
    have t1 := lpNorm_memLp_smul (γ ^ 2) hiv2.1 hiv2.2
    have t2 := lpNorm_memLp_smul (γ * u) hig2.1 hig2.2
    have hdiff_c : ∀ ω, ContinuousOn (fun r ↦ gradient f (x' r ω) - gradient f (x' t₀ ω))
        (Icc t₀ t₁) := fun ω ↦ (hg_c ω).sub continuousOn_const
    have hdiff_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ gradient f (x' r ω) -
        gradient f (x' t₀ ω)) := fun r hr ↦
      (hg_m r hr).sub (hg_m t₀ (left_mem_Icc.mpr hlt))
    have hdiff_mem : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ gradient f (x' r ω) -
        gradient f (x' t₀ ω)) 2 P := fun r hr ↦
      (hg_mem r hr).sub (hg_mem t₀ (left_mem_Icc.mpr hlt))
    have hdiff_bd : ∀ r ∈ Icc t₀ t₁, lpNorm (fun ω ↦ gradient f (x' r ω) -
        gradient f (x' t₀ ω)) 2 P ≤ (M₁ * Real.sqrt (u * d)) * (r - t₀) := fun r hr ↦ by
      have hsub_dx := lpNorm_uldPos_sub_le ha1 ha2 hγ.le hu hW hz₀' hind' ht₀ hr.1
        (p := 1) le_rfl
      have hdx_bd : lpNorm (fun ω ↦ x' r ω - x' t₀ ω) 2 P ≤ (r - t₀) * Real.sqrt (u * d) := by
        simpa [Nat.doubleFactorial] using hsub_dx.2
      have hlip : lpNorm (fun ω ↦ gradient f (x' r ω) - gradient f (x' t₀ ω)) 2 P ≤
          M₁ * lpNorm (fun ω ↦ x' r ω - x' t₀ ω) 2 P := by
        let Mnn : ℝ≥0 := M₁.toNNReal
        have hM_eq : (Mnn : ℝ) = M₁ := Real.coe_toNNReal M₁ ha2.nonneg
        have hmeas_d : AEStronglyMeasurable
            (fun ω ↦ gradient f (x' r ω) - gradient f (x' t₀ ω)) P :=
          (hdiff_m r hr).aestronglyMeasurable
        have hsm : eLpNorm (fun ω ↦ (Mnn : ℝ) • (x' r ω - x' t₀ ω)) 2 P =
            (Mnn : ℝ≥0∞) * eLpNorm (fun ω ↦ x' r ω - x' t₀ ω) 2 P := by
          have h0 := eLpNorm_const_smul (Mnn : ℝ) (fun ω ↦ x' r ω - x' t₀ ω) 2 P
          change eLpNorm (fun ω ↦ (Mnn : ℝ) • (x' r ω - x' t₀ ω)) 2 P = _ at h0
          simpa [ENNReal.ofReal_coe_nnreal] using h0
        have he : eLpNorm (fun ω ↦ gradient f (x' r ω) - gradient f (x' t₀ ω)) 2 P ≤
            (Mnn : ℝ≥0∞) * eLpNorm (fun ω ↦ x' r ω - x' t₀ ω) 2 P := by
          rw [← hsm]
          refine eLpNorm_mono_ae hmeas_d (.of_forall fun ω ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Mnn), hM_eq]
          exact ha2.lipschitz _ _
        have hfin : (Mnn : ℝ≥0∞) * eLpNorm (fun ω ↦ x' r ω - x' t₀ ω) 2 P < ∞ :=
          ENNReal.mul_lt_top ENNReal.coe_lt_top hsub_dx.1
        have htr := ENNReal.toReal_mono hfin.ne he
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hM_eq] at htr
        simpa only [lpNorm] using htr
      exact hlip.trans ((mul_le_mul_of_nonneg_left hdx_bd ha2.nonneg).trans_eq (by ring))
    have hdiff_p := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top
      hdiff_c hdiff_m hdiff_mem 1 (M₁ * Real.sqrt (u * d))
      (fun r hr ↦ by simpa using hdiff_bd r hr)
    have hrm := right_mem_Icc.mpr hlt
    have t3 := lpNorm_memLp_smul u (hdiff_p.2.2.1 t₁ hrm) (hdiff_p.2.2.2 t₁ hrm)
    have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
    have hcomb := lpNorm_memLp_sub one_le_two h12.1 t3.1 h12.2 t3.2
    simp only [uldRemV1_def]
    refine ⟨hcomb.1, hcomb.2.trans_eq ?_⟩
    rw [abs_of_pos (sq_pos_of_pos hγ), abs_of_pos (mul_pos hγ hu), abs_of_pos hu,
      Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg, uldRemCV1_def]
    ring
  refine ⟨⟨hrx1.1.ae_eq hae_x1, ?_⟩, ⟨hrv1.1.ae_eq hae_v1, ?_⟩⟩
  · simpa [lpNorm, eLpNorm_congr_ae hae_x1] using hrx1.2
  · simpa [lpNorm, eLpNorm_congr_ae hae_v1] using hrv1.2

/-- First-order ULD remainder weak bounds (`eq:ULD_remainder_weak_bounds_1`). -/
theorem uld_remainder_weak_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    ‖∫ ω, uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 ∧
    ‖∫ ω, uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := uld_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

end DisplacementAndOrderOne

end Papers.arxiv_2508_16485

end
