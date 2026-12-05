module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Model
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.MeasureTheory.Measure.StieltjesTimeChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time-Dilated Control Vector Field, Hamiltonian, Adjoint RHS, and Stieltjes Time Change

Formalization of the time-dilation transformation in Section 9 (`sec:3iscdtimecontrol`) of
D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators* (`arXiv:2504.18035v1`):

- Time-dilated polynomial control vector field `dilatedField` under `dt = (1 + x^2 + α * ξ) ds`
  and its exact scaling relation `dilatedField = (1 + x^2 + α * ξ) • rescaledField`
  (`dilatedField_eq_smul_rescaledField`);
- Pontryagin Hamiltonian `dilatedHamiltonian`, switching functions `alphaSwitchFn` and
  `xiSwitchFn`, linearity in `α` (`dilatedHamiltonian_alpha_linear`) and in `ξ`
  (`dilatedHamiltonian_xi_linear`), and adjoint right-hand sides `costateRhsFst`,
  `costateRhsSnd`;
- Rigorous Carathéodory trajectory bijection between the original time-optimal problems
  (`\eqref{3iscdalpha0}`, `\eqref{3iscdxi0}`) and the time-dilated linear-in-control problems
  (`\eqref{3iscdalpha}`, `\eqref{3iscdxi}`) via Revuz–Yor Stieltjes time change
  (`timeDilation_forward`, `timeDilation_backward`).

## Main declarations

- `Papers.arxiv_2504_18035.dilatedFst`, `Papers.arxiv_2504_18035.dilatedSnd`,
  `Papers.arxiv_2504_18035.dilatedField`,
  `Papers.arxiv_2504_18035.dilatedField_eq_smul_rescaledField`: time-dilated polynomial field.
- `Papers.arxiv_2504_18035.dilatedHamiltonian`, `Papers.arxiv_2504_18035.alphaSwitchFn`,
  `Papers.arxiv_2504_18035.xiSwitchFn`,
  `Papers.arxiv_2504_18035.dilatedHamiltonian_alpha_linear`,
  `Papers.arxiv_2504_18035.dilatedHamiltonian_xi_linear`: Hamiltonian and switching functions.
- `Papers.arxiv_2504_18035.costateRhsFst`, `Papers.arxiv_2504_18035.costateRhsSnd`: costate
  right-hand sides.
- `Papers.arxiv_2504_18035.aestronglyMeasurable_dilatedField`,
  `Papers.arxiv_2504_18035.timeDilation_forward`,
  `Papers.arxiv_2504_18035.timeDilation_backward`: measurability and Carathéodory time-change
  equivalence.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 9 (`sec:3iscdtimecontrol`), Subsections 9.1–9.2 (`\eqref{3iscdalpha0}`,
  `\eqref{3iscdalpha}`, `\eqref{3iscdxi0}`, `\eqref{3iscdxi}`):
  `dilatedField`, `dilatedHamiltonian`, `alphaSwitchFn`, `xiSwitchFn`,
  `dilatedHamiltonian_alpha_linear`, `dilatedHamiltonian_xi_linear`, `costateRhsFst`,
  `costateRhsSnd`, `timeDilation_forward`, `timeDilation_backward`.

## Formalization Notes

None in the definitions or time-change trajectory equivalence. Note that `dt = (1 + x^2 + α * ξ) ds`
rescales clock time by the state-dependent positive factor `1 + x^2 + α * ξ`, so `T` and `S` are
strictly increasing functions of each other (`S ≤ T ≤ (1 + M_x^2 + M_α M_ξ) S`) rather than
identical clock durations when `α` varies.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Time-Dilated Vector Field, Hamiltonian, and Adjoint Equations -/

section DilatedControlDefinitions

/-- First component of the time-dilated vector field under `dt = (1 + x^2 + α * ξ) ds`:
`x * (1 - x / γ) * (1 + x^2 + α * ξ) - x^2 * y`. -/
noncomputable def dilatedFst (γ α ξ x y : ℝ) : ℝ :=
  x * (1 - x / γ) * (1 + x ^ 2 + α * ξ) - x ^ 2 * y

theorem dilatedFst_def (γ α ξ x y : ℝ) :
    dilatedFst γ α ξ x y = x * (1 - x / γ) * (1 + x ^ 2 + α * ξ) - x ^ 2 * y := rfl

/-- Second component of the time-dilated vector field under `dt = (1 + x^2 + α * ξ) ds`:
`δ * (x^2 + ξ) * y - (1 + x^2 + α * ξ) * (m * y + ε * y^2)`. -/
noncomputable def dilatedSnd (δ m ε α ξ x y : ℝ) : ℝ :=
  δ * (x ^ 2 + ξ) * y - (1 + x ^ 2 + α * ξ) * (m * y + ε * y ^ 2)

theorem dilatedSnd_def (δ m ε α ξ x y : ℝ) :
    dilatedSnd δ m ε α ξ x y =
      δ * (x ^ 2 + ξ) * y - (1 + x ^ 2 + α * ξ) * (m * y + ε * y ^ 2) := rfl

/-- Time-dilated polynomial control vector field for `\eqref{3iscdalpha}` and `\eqref{3iscdxi}`. -/
noncomputable def dilatedField (γ δ m ε α ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (dilatedFst γ α ξ p.1 p.2, dilatedSnd δ m ε α ξ p.1 p.2)

theorem dilatedField_def (γ δ m ε α ξ : ℝ) (p : ℝ × ℝ) :
    dilatedField γ δ m ε α ξ p =
      (dilatedFst γ α ξ p.1 p.2, dilatedSnd δ m ε α ξ p.1 p.2) := rfl

@[simp, grind =]
theorem dilatedField_apply (γ δ m ε α ξ x y : ℝ) :
    dilatedField γ δ m ε α ξ (x, y) =
      (dilatedFst γ α ξ x y, dilatedSnd δ m ε α ξ x y) := rfl

/-- Exact scaling relation `dilatedField = (1 + x^2 + α * ξ) • rescaledField` whenever
`1 + x^2 + α * ξ ≠ 0`. -/
theorem dilatedField_eq_smul_rescaledField {γ δ m ε α ξ : ℝ} {p : ℝ × ℝ}
    (hden : 1 + p.1 ^ 2 + α * ξ ≠ 0) :
    dilatedField γ δ m ε α ξ p = (1 + p.1 ^ 2 + α * ξ) • rescaledField γ δ m ε α ξ p := by
  ext <;> rw [dilatedField_def, dilatedFst_def, dilatedSnd_def, rescaledField_def,
    rescaledFst_def, rescaledSnd_def]
  · change _ = (1 + p.1 ^ 2 + α * ξ) * (p.1 * (1 - p.1 / γ) - p.1 ^ 2 * p.2 / (1 + p.1 ^ 2 + α * ξ))
    field_simp [hden]
  · change _ = (1 + p.1 ^ 2 + α * ξ) *
      (δ * (p.1 ^ 2 + ξ) * p.2 / (1 + p.1 ^ 2 + α * ξ) - m * p.2 - ε * p.2 ^ 2)
    have h1 : (1 + p.1 ^ 2 + α * ξ) *
        (δ * (p.1 ^ 2 + ξ) * p.2 / (1 + p.1 ^ 2 + α * ξ) - m * p.2 - ε * p.2 ^ 2) =
        (1 + p.1 ^ 2 + α * ξ) * (δ * (p.1 ^ 2 + ξ) * p.2 / (1 + p.1 ^ 2 + α * ξ)) -
          (1 + p.1 ^ 2 + α * ξ) * (m * p.2 + ε * p.2 ^ 2) := by
      ring
    rw [h1, mul_div_cancel₀ _ hden]

/-- Pontryagin Hamiltonian `ℍ(x, y, p, q, α, ξ) = p * f_dil + q * g_dil` (minimizing convention). -/
noncomputable def dilatedHamiltonian (γ δ m ε α ξ x y p q : ℝ) : ℝ :=
  p * dilatedFst γ α ξ x y + q * dilatedSnd δ m ε α ξ x y

theorem dilatedHamiltonian_def (γ δ m ε α ξ x y p q : ℝ) :
    dilatedHamiltonian γ δ m ε α ξ x y p q =
      p * dilatedFst γ α ξ x y + q * dilatedSnd δ m ε α ξ x y := rfl

/-- Switching function `∂ℍ/∂α = p x ξ (1 - x/γ) - q ξ (m y + ε y^2)` for `α`-control. -/
noncomputable def alphaSwitchFn (γ m ε ξ x y p q : ℝ) : ℝ :=
  p * x * ξ * (1 - x / γ) - q * ξ * (m * y + ε * y ^ 2)

theorem alphaSwitchFn_def (γ m ε ξ x y p q : ℝ) :
    alphaSwitchFn γ m ε ξ x y p q =
      p * x * ξ * (1 - x / γ) - q * ξ * (m * y + ε * y ^ 2) := rfl

/-- Switching function `∂ℍ/∂ξ = p x (1 - x/γ) α + δ q y - q α y (m + ε y)` for `ξ`-control. -/
noncomputable def xiSwitchFn (γ δ m ε α x y p q : ℝ) : ℝ :=
  p * x * (1 - x / γ) * α + δ * q * y - q * α * y * (m + ε * y)

theorem xiSwitchFn_def (γ δ m ε α x y p q : ℝ) :
    xiSwitchFn γ δ m ε α x y p q =
      p * x * (1 - x / γ) * α + δ * q * y - q * α * y * (m + ε * y) := rfl

/-- Linearity of `dilatedHamiltonian` in `α`:
`ℍ = alphaSwitchFn * α + [p x ((1 - x/γ)(1+x^2) - xy) + q y (δ(x^2+ξ) - (1+x^2)(m + ε y))]`. -/
theorem dilatedHamiltonian_alpha_linear (γ δ m ε α ξ x y p q : ℝ) :
    dilatedHamiltonian γ δ m ε α ξ x y p q =
      alphaSwitchFn γ m ε ξ x y p q * α +
        (p * x * ((1 - x / γ) * (1 + x ^ 2) - x * y) +
          q * y * (δ * (x ^ 2 + ξ) - (1 + x ^ 2) * (m + ε * y))) := by
  simp only [dilatedHamiltonian, dilatedFst, dilatedSnd, alphaSwitchFn]
  ring

/-- Linearity of `dilatedHamiltonian` in `ξ`:
`ℍ = xiSwitchFn * ξ + [p x ((1 - x/γ)(1+x^2) - xy) + q y (δ x^2 - (1+x^2)(m + ε y))]`. -/
theorem dilatedHamiltonian_xi_linear (γ δ m ε α ξ x y p q : ℝ) :
    dilatedHamiltonian γ δ m ε α ξ x y p q =
      xiSwitchFn γ δ m ε α x y p q * ξ +
        (p * x * ((1 - x / γ) * (1 + x ^ 2) - x * y) +
          q * y * (δ * x ^ 2 - (1 + x ^ 2) * (m + ε * y))) := by
  simp only [dilatedHamiltonian, dilatedFst, dilatedSnd, xiSwitchFn]
  ring

/-- Adjoint RHS `-∂ℍ/∂x` for the first costate variable `p`. -/
noncomputable def costateRhsFst (γ δ m ε α ξ x y p q : ℝ) : ℝ :=
  -p * (1 + α * ξ - 2 * (1 + α * ξ) / γ * x - 2 * x * y + 3 * x ^ 2 - 4 / γ * x ^ 3) -
    2 * q * x * y * (δ - m - ε * y)

theorem costateRhsFst_def (γ δ m ε α ξ x y p q : ℝ) :
    costateRhsFst γ δ m ε α ξ x y p q =
      -p * (1 + α * ξ - 2 * (1 + α * ξ) / γ * x - 2 * x * y + 3 * x ^ 2 - 4 / γ * x ^ 3) -
        2 * q * x * y * (δ - m - ε * y) := rfl

/-- Adjoint RHS `-∂ℍ/∂y` for the second costate variable `q`. -/
noncomputable def costateRhsSnd (δ m ε α ξ x y p q : ℝ) : ℝ :=
  p * x ^ 2 - q * (δ * (x ^ 2 + ξ) - (1 + x ^ 2 + α * ξ) * (m + 2 * ε * y))

theorem costateRhsSnd_def (δ m ε α ξ x y p q : ℝ) :
    costateRhsSnd δ m ε α ξ x y p q =
      p * x ^ 2 - q * (δ * (x ^ 2 + ξ) - (1 + x ^ 2 + α * ξ) * (m + 2 * ε * y)) := rfl

end DilatedControlDefinitions

/-! ### 2. Time-Dilation Trajectory Equivalence (`dt = (1 + x^2 + α * ξ) ds`) -/

section TimeDilation

private lemma timeChange_integral_identity {S c₀ M : ℝ} {w : ℝ → ℝ}
    {F G : ℝ → ℝ × ℝ} (hS : 0 < S) (hc₀ : 0 < c₀)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 S)))
    (hw_lo : ∀ s ∈ Icc 0 S, c₀ ≤ w s) (hw_hi : ∀ s ∈ Icc 0 S, w s ≤ M)
    (hF_meas_vol : AEStronglyMeasurable F (volume.restrict (Icc 0 S)))
    (hFG : ∀ r ∈ Icc 0 S, w r • F r = G r)
    {z : ℝ → ℝ × ℝ} (hz_sol : ∀ s ∈ Icc 0 S, z s = z 0 + ∫ r in (0 : ℝ)..s, G r) :
    let τ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, w r
    let T : ℝ := τ S
    ∃ σ : ℝ → ℝ, 0 < T ∧ c₀ * S ≤ T ∧
      StrictMonoOn τ (Icc 0 S) ∧ ContinuousOn τ (Icc 0 S) ∧
      ContinuousOn σ (Icc 0 T) ∧ σ 0 = 0 ∧ σ T = S ∧
      (∀ s ∈ Icc 0 S, σ (τ s) = s) ∧ (∀ t ∈ Icc 0 T, τ (σ t) = t) ∧
      ∀ t ∈ Icc 0 T, z (σ t) = z 0 + ∫ u in (0 : ℝ)..t, F (σ u) := by
  intro τ T
  have hw_nn : ∀ s ∈ Icc 0 S, 0 ≤ w s := fun s hs ↦ by linarith [hw_lo s hs]
  have hw_int : IntegrableOn w (Icc 0 S) := by
    refine (integrableOn_const (C := max M c₀) (hs := measure_Icc_lt_top.ne)).mono' hw_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (hw_nn s hs)]
    exact (hw_hi s hs).trans (le_max_left M c₀)
  have hinc : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc 0 S → s₂ ∈ Icc 0 S → s₁ ≤ s₂ →
      c₀ * (s₂ - s₁) ≤ τ s₂ - τ s₁ := fun hs₁ hs₂ h12 ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁.1).mpr
        (hw_int.mono_set (Icc_subset_Icc_right hs₁.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2)))
    have hle := intervalIntegral.integral_mono_on h12 intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2)))
      (fun r hr ↦ hw_lo r ⟨hs₁.1.trans hr.1, hr.2.trans hs₂.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    dsimp only [τ]
    nlinarith
  have h0 : τ 0 = 0 := by simp [τ]
  have hST : c₀ * S ≤ T := by
    have h := hinc (left_mem_Icc.mpr hS.le) (right_mem_Icc.mpr hS.le) hS.le
    rw [h0, sub_zero, sub_zero] at h; exact h
  have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hc₀ hS) hST
  have hstr : StrictMonoOn τ (Icc 0 S) := fun _ hs₁ _ hs₂ h12 ↦ by
    have h1 := hinc hs₁ hs₂ h12.le
    have h2 : 0 < c₀ * (_ - _) := mul_pos hc₀ (sub_pos.mpr h12)
    linarith
  have hct : ContinuousOn τ (Icc 0 S) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hS.le ▸ hw_int)
    rwa [uIcc_of_le hS.le] at h
  have hst : IsCompactStieltjesOn τ S T :=
    ⟨hS, hT_pos, hstr.monotoneOn, h0, rfl, fun s hs ↦
      (hct s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio S, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hs.1.le.trans hx.2, hx.1.le⟩⟩)⟩
  have hclamped : ∀ s ∈ Icc 0 S, clampedRightLim τ S T s = τ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact clampedRightLim_of_ge τ hS.le le_rfl
    · rw [clampedRightLim_of_mem_Ico τ S T ⟨hs.1, hs_lt⟩]
      exact ((hct s hs).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio S, isOpen_Iio, hs_lt, fun _ hx ↦ ⟨hs.1.trans hx.2, hx.1.le⟩⟩)).rightLim_eq
  let w' : ℝ → ℝ := Set.indicator (Icc 0 S) (fun r ↦ max c₀ (hw_meas.mk w r))
  have hw'_meas : Measurable w' :=
    (measurable_const.max hw_meas.stronglyMeasurable_mk.measurable).indicator measurableSet_Icc
  have hw'_ae : w' =ᵐ[volume.restrict (Icc 0 S)] w := by
    filter_upwards [hw_meas.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with r hr hmem
    simp only [w', Set.indicator_of_mem hmem, ← hr]
    exact max_eq_right (hw_lo r hmem)
  have hw'_nn : ∀ s, 0 ≤ w' s := fun s ↦ by
    by_cases hs : s ∈ Icc 0 S
    · simp only [w', Set.indicator_of_mem hs]; exact le_trans hc₀.le (le_max_left _ _)
    · simp [w', hs]
  have hw'_int : IntegrableOn w' (Icc 0 S) :=
    hw_int.congr_fun_ae hw'_ae.symm
  have hmeas_eq : hst.measure = (volume.restrict (Icc 0 S)).withDensity
      (fun s ↦ ENNReal.ofReal (w' s)) := by
    let ν : Measure ℝ := (volume.restrict (Icc 0 S)).withDensity (fun s ↦ ENNReal.ofReal (w' s))
    have : IsFiniteMeasure hst.measure := hst.isFiniteMeasure
    have : IsFiniteMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw'_int (Eventually.of_forall hw'_nn)]
      exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [hst.measure_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hcongr_w : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ S →
        ∫ r in a..b, w r = ∫ r in a..b, w' r := fun a b ha hab hb ↦ by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw'_ae] with r hr hmem
      rw [uIoc_of_le hab] at hmem
      exact (hr ⟨ha.trans hmem.1.le, hmem.2.trans hb⟩).symm
    by_cases hs0 : s < 0
    · rw [clampedRightLim_of_neg τ S T hs0, ENNReal.ofReal_zero]
      have hemp : Iic s ∩ Icc 0 S = ∅ := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]; grind
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    · push Not at hs0
      by_cases hsS : s ≤ S
      · rw [hclamped s ⟨hs0, hsS⟩]
        have hinter : Iic s ∩ Icc 0 S = Icc 0 s := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
        rw [hinter, ← ofReal_integral_eq_lintegral_ofReal
          (hw'_int.mono_set (Icc_subset_Icc_right hsS)) (Eventually.of_forall hw'_nn),
          ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hs0]
        dsimp only [τ]
        rw [hcongr_w 0 s le_rfl hs0 hsS]
      · push Not at hsS
        rw [clampedRightLim_of_ge τ hS.le hsS.le]
        have hinter : Iic s ∩ Icc 0 S = Icc 0 S := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
        rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hw'_int (Eventually.of_forall hw'_nn),
          ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hS.le]
        dsimp only [T, τ]
        rw [hcongr_w 0 S le_rfl hS.le le_rfl]
  let σ : ℝ → ℝ := rightInvIcc τ S T
  have hσ_cont : ContinuousOn σ (Icc 0 T) :=
    hst.continuousOn_rightInvIcc_Icc_iff_strictMonoOn.mpr hstr
  have hσ0 : σ 0 = 0 := rightInvIcc_of_nonpos τ S T (r := 0) le_rfl
  have hσT : σ T = S := rightInvIcc_of_ge τ hT_pos (r := T) le_rfl
  have hinv_r : ∀ t ∈ Icc 0 T, τ (σ t) = t := fun t ht ↦
    hst.apply_rightInvIcc_eq_of_continuousWithinAt ht (hct (σ t) (hst.rightInvIcc_mem_Icc t))
  have hinv_l : ∀ s ∈ Icc 0 S, σ (τ s) = s := fun s hs ↦
    hstr.injOn (hst.rightInvIcc_mem_Icc (τ s)) hs
      (hinv_r (τ s) ⟨(hst.monotoneOn (left_mem_Icc.mpr hS.le) hs hs.1).trans_eq'
        (by simp [hst.apply_zero]),
        (hst.monotoneOn hs (right_mem_Icc.mpr hS.le) hs.2).trans_eq hst.apply_right⟩)
  refine ⟨σ, hT_pos, hST, hstr, hct, hσ_cont, hσ0, hσT, hinv_l, hinv_r, fun t ht ↦ ?_⟩
  let s : ℝ := σ t
  have hs : s ∈ Icc 0 S := hst.rightInvIcc_mem_Icc t
  have hτs : τ s = t := hinv_r t ht
  have hF_meas : AEStronglyMeasurable F (hst.measure.restrict (Icc 0 s)) := by
    rw [hmeas_eq, restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hs.2)]
    have hF_sub : AEStronglyMeasurable F (volume.restrict (Icc 0 s)) :=
      hF_meas_vol.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl)
    exact hF_sub.mono_ac (withDensity_absolutelyContinuous _ _)
  have htc := hst.setIntegral_Icc_subinterval_rightInvIcc_eq (F := F) (s₁ := 0) (s₂ := s)
    le_rfl hs.2 hF_meas
  rw [clampedLeftLim_of_nonpos τ S T le_rfl, hclamped s hs, hτs] at htc
  have hdens : (∫ r in Icc 0 s, F r ∂hst.measure) = ∫ r in Icc 0 s, w' r • F r := by
    rw [hmeas_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (f := fun r ↦ ENNReal.ofReal (w' r))
      (ENNReal.measurable_ofReal.comp hw'_meas).aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hs.2)]
    exact setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by
      rw [ENNReal.toReal_ofReal (hw'_nn r)]
  have hG_eq : ∫ r in Icc 0 s, w' r • F r = ∫ r in (0 : ℝ)..s, G r := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hs.1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw'_ae] with r hr hmem
    rw [uIoc_of_le hs.1] at hmem
    have hrS : r ∈ Icc 0 S := ⟨hmem.1.le, hmem.2.trans hs.2⟩
    rw [hr hrS, hFG r hrS]
  rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← htc, hdens, hG_eq]
  exact hz_sol s hs

private lemma aestronglyMeasurable_rescaledField {γ δ m ε : ℝ} {S : ℝ}
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 S)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 S)))
    (hz_cont : ContinuousOn z (Icc 0 S)) :
    AEStronglyMeasurable
      (fun r ↦ rescaledField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r))
      (volume.restrict (Icc 0 S)) := by
  have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
    aestronglyMeasurable_const
  have hx : AEStronglyMeasurable (fun r ↦ (z r).1) (volume.restrict (Icc 0 S)) :=
    (continuous_fst.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
  have hy : AEStronglyMeasurable (fun r ↦ (z r).2) (volume.restrict (Icc 0 S)) :=
    (continuous_snd.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
  have hden := (hc1.add (hx.pow 2)).add (hα_meas.mul hξ_meas)
  have hx_div : AEStronglyMeasurable (fun r ↦ (z r).1 / γ) (volume.restrict (Icc 0 S)) :=
    hx.mul_const γ⁻¹ |>.congr (Eventually.of_forall fun r ↦ (div_eq_mul_inv (z r).1 γ).symm)
  have h1 : AEStronglyMeasurable
      (fun r ↦ (z r).1 * (1 - (z r).1 / γ) -
        (z r).1 ^ 2 * (z r).2 / (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r))
      (volume.restrict (Icc 0 S)) :=
    (hx.mul (hc1.sub hx_div)).sub (((hx.pow 2).mul hy).aemeasurable.div hden.aemeasurable
      |>.aestronglyMeasurable)
  have h2 : AEStronglyMeasurable
      (fun r ↦ δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2 / (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) -
        m * (z r).2 - ε * (z r).2 ^ 2)
      (volume.restrict (Icc 0 S)) :=
    ((((aestronglyMeasurable_const.mul ((hx.pow 2).add hξ_meas)).mul hy).aemeasurable.div
      hden.aemeasurable).aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul hy) |>.sub (aestronglyMeasurable_const.mul (hy.pow 2))
  have heq : (fun r ↦ rescaledField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)) =
      fun r ↦
        ((z r).1 * (1 - (z r).1 / γ) -
          (z r).1 ^ 2 * (z r).2 / (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r),
         δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2 / (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) -
          m * (z r).2 - ε * (z r).2 ^ 2) := by
    ext r <;> rfl
  rw [heq]
  exact h1.prodMk h2

/-- Strong measurability of `r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)` on `[0, S]`
for measurable controls `α_ctrl, ξ_ctrl` and a continuous trajectory `z`. -/
theorem aestronglyMeasurable_dilatedField {γ δ m ε : ℝ} {S : ℝ}
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 S)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 S)))
    (hz_cont : ContinuousOn z (Icc 0 S)) :
    AEStronglyMeasurable
      (fun r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r))
      (volume.restrict (Icc 0 S)) := by
  have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
    aestronglyMeasurable_const
  have hx : AEStronglyMeasurable (fun r ↦ (z r).1) (volume.restrict (Icc 0 S)) :=
    (continuous_fst.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
  have hy : AEStronglyMeasurable (fun r ↦ (z r).2) (volume.restrict (Icc 0 S)) :=
    (continuous_snd.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
  have hden := (hc1.add (hx.pow 2)).add (hα_meas.mul hξ_meas)
  have hx_div : AEStronglyMeasurable (fun r ↦ (z r).1 / γ) (volume.restrict (Icc 0 S)) :=
    hx.mul_const γ⁻¹ |>.congr (Eventually.of_forall fun r ↦ (div_eq_mul_inv (z r).1 γ).symm)
  have h1 : AEStronglyMeasurable
      (fun r ↦ (z r).1 * (1 - (z r).1 / γ) * (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) -
        (z r).1 ^ 2 * (z r).2)
      (volume.restrict (Icc 0 S)) :=
    ((hx.mul (hc1.sub hx_div)).mul hden).sub ((hx.pow 2).mul hy)
  have h2 : AEStronglyMeasurable
      (fun r ↦ δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2 -
        (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) * (m * (z r).2 + ε * (z r).2 ^ 2))
      (volume.restrict (Icc 0 S)) :=
    ((aestronglyMeasurable_const.mul ((hx.pow 2).add hξ_meas)).mul hy).sub
      (hden.mul ((aestronglyMeasurable_const.mul hy).add
        (aestronglyMeasurable_const.mul (hy.pow 2))))
  have heq : (fun r ↦ dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z r)) =
      fun r ↦
        ((z r).1 * (1 - (z r).1 / γ) * (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) -
          (z r).1 ^ 2 * (z r).2,
         δ * ((z r).1 ^ 2 + ξ_ctrl r) * (z r).2 -
          (1 + (z r).1 ^ 2 + α_ctrl r * ξ_ctrl r) * (m * (z r).2 + ε * (z r).2 ^ 2)) := by
    ext r <;> rfl
  rw [heq]
  exact h1.prodMk h2

/-- **Forward time dilation (`dt = (1 + x^2 + α * ξ) ds`)**:
every Carathéodory solution `z_s` of the dilated control system `\eqref{3iscdalpha}` /
`\eqref{3iscdxi}` on `[0, S]` with nonnegative bounded measurable controls `α_ctrl, ξ_ctrl`
corresponds via `t(s) = ∫₀ˢ (1 + x(r)^2 + α(r)ξ(r)) dr` to a Carathéodory solution
`z_t(t) = z_s(σ t)` of the original system `\eqref{3iscdalpha0}` / `\eqref{3iscdxi0}` on `[0, T]`
(`T = t(S) ≥ S`) with matching endpoints. -/
theorem timeDilation_forward {γ δ m ε : ℝ} {S : ℝ} (hS : 0 < S)
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z_s : ℝ → ℝ × ℝ}
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 S)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 S)))
    (hα_nn : ∀ s ∈ Icc 0 S, 0 ≤ α_ctrl s) (hξ_nn : ∀ s ∈ Icc 0 S, 0 ≤ ξ_ctrl s)
    (hα_bdd : ∃ M₁, ∀ s ∈ Icc 0 S, α_ctrl s ≤ M₁)
    (hξ_bdd : ∃ M₂, ∀ s ∈ Icc 0 S, ξ_ctrl s ≤ M₂)
    (hz_cont : ContinuousOn z_s (Icc 0 S))
    (hz_sol : ∀ s ∈ Icc 0 S,
      z_s s = z_s 0 + ∫ r in (0 : ℝ)..s, dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z_s r)) :
    let w : ℝ → ℝ := fun r ↦ 1 + (z_s r).1 ^ 2 + α_ctrl r * ξ_ctrl r
    let τ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, w r
    let T : ℝ := τ S
    ∃ σ : ℝ → ℝ, 0 < T ∧ S ≤ T ∧
      StrictMonoOn τ (Icc 0 S) ∧ ContinuousOn τ (Icc 0 S) ∧
      ContinuousOn σ (Icc 0 T) ∧ σ 0 = 0 ∧ σ T = S ∧
      (∀ s ∈ Icc 0 S, σ (τ s) = s) ∧ (∀ t ∈ Icc 0 T, τ (σ t) = t) ∧
      ∀ t ∈ Icc 0 T, z_s (σ t) = z_s 0 +
        ∫ u in (0 : ℝ)..t, rescaledField γ δ m ε (α_ctrl (σ u)) (ξ_ctrl (σ u)) (z_s (σ u)) := by
  intro w τ T
  have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 S)) :=
    aestronglyMeasurable_const
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 S)) :=
    (hc1.add
      ((continuous_fst.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
        |>.pow 2)).add (hα_meas.mul hξ_meas)
  have hw_lo : ∀ s ∈ Icc 0 S, 1 ≤ w s := fun s hs ↦ by
    dsimp only [w]
    nlinarith [sq_nonneg (z_s s).1, mul_nonneg (hα_nn s hs) (hξ_nn s hs)]
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn hz_cont)
  obtain ⟨M₁, hM₁⟩ := hα_bdd
  obtain ⟨M₂, hM₂⟩ := hξ_bdd
  have hw_hi : ∀ s ∈ Icc 0 S, w s ≤ 1 + (max Mx 0) ^ 2 + max M₁ 0 * max M₂ 0 := fun s hs ↦ by
    have hx1 : |(z_s s).1| ≤ max Mx 0 := (hMx s hs).trans (le_max_left _ _)
    have hxsq : (z_s s).1 ^ 2 ≤ (max Mx 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx1 2
    have hmul : α_ctrl s * ξ_ctrl s ≤ max M₁ 0 * max M₂ 0 :=
      mul_le_mul ((hM₁ s hs).trans (le_max_left _ _)) ((hM₂ s hs).trans (le_max_left _ _))
        (hξ_nn s hs) (le_trans (hα_nn s hs) ((hM₁ s hs).trans (le_max_left _ _)))
    dsimp only [w]; linarith
  have hF_meas := aestronglyMeasurable_rescaledField (γ := γ) (δ := δ) (m := m) (ε := ε)
    hα_meas hξ_meas hz_cont
  have hFG : ∀ r ∈ Icc 0 S,
      w r • rescaledField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z_s r) =
        dilatedField γ δ m ε (α_ctrl r) (ξ_ctrl r) (z_s r) := fun r hr ↦
    (dilatedField_eq_smul_rescaledField (by linarith [hw_lo r hr])).symm
  simpa only [one_mul] using
    timeChange_integral_identity hS one_pos hw_meas hw_lo hw_hi hF_meas hFG hz_sol

/-- **Backward time dilation (`ds = dt / (1 + x^2 + α * ξ)`)**:
every Carathéodory solution `z_t` of the original control system `\eqref{3iscdalpha0}` /
`\eqref{3iscdxi0}` on `[0, T]` with nonnegative bounded measurable controls `α_ctrl, ξ_ctrl`
corresponds via `s(t) = ∫₀ᵗ (1 + x(u)^2 + α(u)ξ(u))⁻¹ du` to a Carathéodory solution
`z_s(s) = z_t(τ s)` of the dilated system `\eqref{3iscdalpha}` / `\eqref{3iscdxi}` on `[0, S]`
(`S = s(T) ≤ T`) with matching endpoints. -/
theorem timeDilation_backward {γ δ m ε : ℝ} {T : ℝ} (hT : 0 < T)
    {α_ctrl ξ_ctrl : ℝ → ℝ} {z_t : ℝ → ℝ × ℝ}
    (hα_meas : AEStronglyMeasurable α_ctrl (volume.restrict (Icc 0 T)))
    (hξ_meas : AEStronglyMeasurable ξ_ctrl (volume.restrict (Icc 0 T)))
    (hα_nn : ∀ t ∈ Icc 0 T, 0 ≤ α_ctrl t) (hξ_nn : ∀ t ∈ Icc 0 T, 0 ≤ ξ_ctrl t)
    (hα_bdd : ∃ M₁, ∀ t ∈ Icc 0 T, α_ctrl t ≤ M₁)
    (hξ_bdd : ∃ M₂, ∀ t ∈ Icc 0 T, ξ_ctrl t ≤ M₂)
    (hz_cont : ContinuousOn z_t (Icc 0 T))
    (hz_sol : ∀ t ∈ Icc 0 T,
      z_t t = z_t 0 + ∫ u in (0 : ℝ)..t, rescaledField γ δ m ε (α_ctrl u) (ξ_ctrl u) (z_t u)) :
    let w : ℝ → ℝ := fun u ↦ (1 + (z_t u).1 ^ 2 + α_ctrl u * ξ_ctrl u)⁻¹
    let sMap : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
    let S : ℝ := sMap T
    ∃ τ : ℝ → ℝ, 0 < S ∧ S ≤ T ∧
      StrictMonoOn sMap (Icc 0 T) ∧ ContinuousOn sMap (Icc 0 T) ∧
      ContinuousOn τ (Icc 0 S) ∧ τ 0 = 0 ∧ τ S = T ∧
      (∀ t ∈ Icc 0 T, τ (sMap t) = t) ∧ (∀ s ∈ Icc 0 S, sMap (τ s) = s) ∧
      ∀ s ∈ Icc 0 S, z_t (τ s) = z_t 0 +
        ∫ r in (0 : ℝ)..s, dilatedField γ δ m ε (α_ctrl (τ r)) (ξ_ctrl (τ r)) (z_t (τ r)) := by
  intro w sMap S
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn hz_cont)
  obtain ⟨M₁, hM₁⟩ := hα_bdd
  obtain ⟨M₂, hM₂⟩ := hξ_bdd
  let M_den : ℝ := 1 + (max Mx 0) ^ 2 + max M₁ 0 * max M₂ 0
  have hM_den : 1 ≤ M_den := by
    dsimp only [M_den]
    nlinarith [sq_nonneg (max Mx 0), le_max_right M₁ 0, le_max_right M₂ 0]
  have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_const
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 T)) :=
    ((hc1.add
      ((continuous_fst.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
        |>.pow 2)).add (hα_meas.mul hξ_meas)).aemeasurable.inv.aestronglyMeasurable
  have hden_ge : ∀ t ∈ Icc 0 T, 1 ≤ 1 + (z_t t).1 ^ 2 + α_ctrl t * ξ_ctrl t := fun t ht ↦ by
    nlinarith [sq_nonneg (z_t t).1, mul_nonneg (hα_nn t ht) (hξ_nn t ht)]
  have hden_le : ∀ t ∈ Icc 0 T, 1 + (z_t t).1 ^ 2 + α_ctrl t * ξ_ctrl t ≤ M_den := fun t ht ↦ by
    have hx1 : |(z_t t).1| ≤ max Mx 0 := (hMx t ht).trans (le_max_left _ _)
    have hxsq : (z_t t).1 ^ 2 ≤ (max Mx 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx1 2
    have hmul : α_ctrl t * ξ_ctrl t ≤ max M₁ 0 * max M₂ 0 :=
      mul_le_mul ((hM₁ t ht).trans (le_max_left _ _)) ((hM₂ t ht).trans (le_max_left _ _))
        (hξ_nn t ht) (le_trans (hα_nn t ht) ((hM₁ t ht).trans (le_max_left _ _)))
    dsimp only [M_den]; linarith
  have hw_lo : ∀ t ∈ Icc 0 T, M_den⁻¹ ≤ w t := fun t ht ↦ by
    dsimp only [w]
    exact (inv_le_inv₀ (by positivity) (by linarith [hden_ge t ht])).mpr (hden_le t ht)
  have hw_hi : ∀ t ∈ Icc 0 T, w t ≤ 1 := fun t ht ↦ by
    dsimp only [w]
    exact inv_le_one_of_one_le₀ (hden_ge t ht)
  have hS_le : S ≤ T := by
    have hw_int : IntegrableOn w (Icc 0 T) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hw_meas
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hden_ge t ht]))]
            exact hw_hi t ht)
    have hle := intervalIntegral.integral_mono_on hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int)
      intervalIntegrable_const hw_hi
    simpa [S, sMap] using hle
  have hF_meas := aestronglyMeasurable_dilatedField (γ := γ) (δ := δ) (m := m) (ε := ε)
    hα_meas hξ_meas hz_cont
  have hFG : ∀ u ∈ Icc 0 T,
      w u • dilatedField γ δ m ε (α_ctrl u) (ξ_ctrl u) (z_t u) =
        rescaledField γ δ m ε (α_ctrl u) (ξ_ctrl u) (z_t u) := fun u hu ↦ by
    have hne : 1 + (z_t u).1 ^ 2 + α_ctrl u * ξ_ctrl u ≠ 0 := by linarith [hden_ge u hu]
    rw [dilatedField_eq_smul_rescaledField hne, smul_smul]
    dsimp only [w]
    rw [inv_mul_cancel₀ hne, one_smul]
  obtain ⟨τ, hS_pos, _, hstr, hct, hτ_cont, hτ0, hτS, hinv_l, hinv_r, hsol⟩ :=
    timeChange_integral_identity hT (inv_pos.mpr (by linarith)) hw_meas hw_lo hw_hi hF_meas hFG
      hz_sol
  exact ⟨τ, hS_pos, hS_le, hstr, hct, hτ_cont, hτ0, hτS, hinv_l, hinv_r, hsol⟩

end TimeDilation

end Papers.arxiv_2504_18035

end
