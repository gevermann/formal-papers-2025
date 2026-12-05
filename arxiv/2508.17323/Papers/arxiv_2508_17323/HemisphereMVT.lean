module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.LossGradients

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper-Hemisphere Mean Value Theorems and Source-Errata Counterexamples

Formalizes the weighted upper-hemisphere Mean Value Theorem in both intrinsic surface-integral form
and polar-coordinate form, together with smooth and coordinate-permutation-invariant counterexamples
to the unadjusted $\sin(2\tau^*)$ scalar formula and the single-point vector mean-value formula in
Section 4.3 of `arXiv:2508.17323v1` (*Is the Frequency Principle always valid?* by Qijia Zhai).
All proofs rely only on standard Lean axioms.

## Main declarations

* **Hemisphere Mean Value Theorems**: `exists_hemisphere_relu_mvt`, `exists_polar_hemisphere_mvt`.
* **Counterexample to extra $\sin(2\tau^*)$ factor**: `hemisphereMvtCounterexampleTarget`,
  `hemisphereMvtCounterexampleTarget_def`, `hemisphereMvtCounterexampleTarget_apply`,
  `integral_hemisphereMvtCounterexample`, `hemisphereMvtCounterexample_rhs_lt`,
  `not_exists_hemisphere_mvt_mul_sin_two`.
* **Counterexample to single-point vector Mean Value Theorem**:
  `activeHemisphereMoment_northPole_const_neg_one`, `hemisphereAvgVec_ne_northPole`,
  `not_exists_perm_hemisphereAvgVec_eq_activeHemisphereMoment`.

## Source correspondence

* Section 4.3 (`sphereharmoic0331.tex`, lines 1375–1418): active-hemisphere weighted integrals and
  representative points $(\tau_i^*, \phi_i^*)$ and $(\tau_i^\dagger, \phi_i^\dagger)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_mvt {F : Type*} [NormedAddCommGroup F] {f : S2 → F}
    (hf : Continuous f) : Integrable f (volume : Measure E3).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_activeHemisphere_smul_mvt (u : E3) {D : S2 → ℝ} (hD : Continuous D) :
    Integrable (fun ω : S2 ↦ (if 0 < inner ℝ u (ω : E3) then D ω else 0) • (ω : E3))
      (volume : Measure E3).toSphere := by
  have hcont : Continuous (fun ω : S2 ↦ inner ℝ u (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ u (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  refine ((integrable_toSphere_of_continuous_mvt (hD.smul continuous_subtype_val)).indicator
    hS).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : 0 < inner ℝ u (ω : E3)
  · simp [S, h]
  · simp [S, h]

private lemma integrable_activeHemisphere_scalar_mvt (u : E3) {f : S2 → ℝ} (hf : Continuous f) :
    Integrable (fun ω : S2 ↦ if 0 < inner ℝ u (ω : E3) then f ω else 0)
      (volume : Measure E3).toSphere := by
  have hcont : Continuous (fun ω : S2 ↦ inner ℝ u (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ u (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  refine ((integrable_toSphere_of_continuous_mvt hf).indicator hS).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : 0 < inner ℝ u (ω : E3)
  · simp [S, h]
  · simp [S, h]

private lemma capChord_ne_zero {u x : E3} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (hux : 0 ≤ inner ℝ u x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • u + t • x ≠ 0 := by
  intro h0
  have hsq : ‖(1 - t) • u + t • x‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hx, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    at hsq
  have hcross : 0 ≤ 2 * (t * ((1 - t) * inner ℝ u x)) :=
    mul_nonneg zero_le_two (mul_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) hux))
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- Weighted Mean Value Theorem on the active upper hemisphere $\{\omega \in \mathbb{S}^2 :
\langle u, \omega \rangle \ge 0\}$ for any unit vector $u$ and continuous $D \in C(\mathbb{S}^2,
\mathbb{R})$. -/
theorem exists_hemisphere_relu_mvt {u : E3} (hu : ‖u‖ = 1) {D : S2 → ℝ} (hD : Continuous D) :
    ∃ ωStar : S2, 0 ≤ inner ℝ u (ωStar : E3) ∧
      (∫ ω, D ω * Real.relu (inner ℝ u (ω : E3))
        ∂(volume : Measure E3).toSphere) = π * D ωStar := by
  let K : Set S2 := {ω | 0 ≤ inner ℝ u (ω : E3)}
  let uS : S2 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have huS : uS ∈ K := by change 0 ≤ inner ℝ u u; rw [real_inner_self_eq_norm_sq, hu]; positivity
  have hK_comp : IsCompact K :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).isCompact
  obtain ⟨ωMin, hMinK, hMin⟩ := hK_comp.exists_isMinOn ⟨uS, huS⟩ hD.continuousOn
  obtain ⟨ωMax, hMaxK, hMax⟩ := hK_comp.exists_isMaxOn ⟨uS, huS⟩ hD.continuousOn
  let I : ℝ := ∫ ω, D ω * Real.relu (inner ℝ u (ω : E3)) ∂(volume : Measure E3).toSphere
  have hr_cont : Continuous (fun ω : S2 ↦ Real.relu (inner ℝ u (ω : E3))) :=
    Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)
  have hint_Dr := integrable_toSphere_of_continuous_mvt (hD.mul hr_cont)
  have hint_r := integrable_toSphere_of_continuous_mvt hr_cont
  have hMin_le : D ωMin ≤ I / π := by
    have hi : ∫ ω, D ωMin * Real.relu (inner ℝ u (ω : E3)) ∂(volume : Measure E3).toSphere ≤ I :=
      integral_mono (hint_r.const_mul (D ωMin)) hint_Dr fun ω ↦ by
        by_cases h0 : 0 ≤ inner ℝ u (ω : E3)
        · exact mul_le_mul_of_nonneg_right (hMin h0) (Real.relu_nonneg _)
        · simp [Real.relu_of_nonpos (le_of_not_ge h0)]
    rw [integral_const_mul, integral_relu_inner_sphere hu] at hi
    exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  have hMax_ge : I / π ≤ D ωMax := by
    have hi : I ≤ ∫ ω, D ωMax * Real.relu (inner ℝ u (ω : E3)) ∂(volume : Measure E3).toSphere :=
      integral_mono hint_Dr (hint_r.const_mul (D ωMax)) fun ω ↦ by
        by_cases h0 : 0 ≤ inner ℝ u (ω : E3)
        · exact mul_le_mul_of_nonneg_right (hMax h0) (Real.relu_nonneg _)
        · simp [Real.relu_of_nonpos (le_of_not_ge h0)]
    rw [integral_const_mul, integral_relu_inner_sphere hu] at hi
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hexists_between : ∀ ω₁ ∈ K, ∀ y ∈ Set.uIcc (D uS) (D ω₁), ∃ ωStar ∈ K, D ωStar = y :=
    fun ω₁ hω₁ y hy ↦ by
      let cl : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
      have hcl_mem : ∀ s : ℝ, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      let γ : ℝ → E3 := fun s ↦ (1 - cl s) • u + cl s • (ω₁ : E3)
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).smul
          continuous_const).add
          ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const)
      have hγ_ne : ∀ s : ℝ, γ s ≠ 0 := fun s ↦
        capChord_ne_zero hu (mem_sphere_zero_iff_norm.mp ω₁.2) hω₁ (hcl_mem s)
      let p : ℝ → S2 := fun s ↦ ⟨‖γ s‖⁻¹ • γ s, mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ_ne s))])⟩
      have hp_cont : Continuous p :=
        ((hγ_cont.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hγ_ne s)).smul hγ_cont).subtype_mk _
      have hp0 : p 0 = uS := Subtype.ext (by
        change ‖γ 0‖⁻¹ • γ 0 = u
        rw [show γ 0 = u by simp [γ, cl], hu, inv_one, one_smul])
      have hp1 : p 1 = ω₁ := Subtype.ext (by
        change ‖γ 1‖⁻¹ • γ 1 = (ω₁ : E3)
        rw [show γ 1 = (ω₁ : E3) by simp [γ, cl], mem_sphere_zero_iff_norm.mp ω₁.2, inv_one,
          one_smul])
      have hpK : ∀ s : ℝ, p s ∈ K := fun s ↦ by
        change 0 ≤ inner ℝ u (‖γ s‖⁻¹ • γ s)
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (sub_nonneg.mpr (hcl_mem s).2) (mul_nonneg (hcl_mem s).1 hω₁))
      have hy' : y ∈ Set.uIcc ((D ∘ p) 0) ((D ∘ p) 1) := by
        simpa only [Function.comp_apply, hp0, hp1] using hy
      obtain ⟨s, _, hFs⟩ := intermediate_value_uIcc (hD.comp hp_cont).continuousOn hy'
      exact ⟨p s, hpK s, hFs⟩
  rcases le_total (I / π) (D uS) with hle | hge
  · obtain ⟨ωStar, hStarK, hDStar⟩ := hexists_between ωMin hMinK (I / π)
      (Set.mem_uIcc.mpr (Or.inr ⟨hMin_le, hle⟩))
    exact ⟨ωStar, hStarK, by rw [hDStar, mul_div_cancel₀ _ Real.pi_pos.ne']⟩
  · obtain ⟨ωStar, hStarK, hDStar⟩ := hexists_between ωMax hMaxK (I / π)
      (Set.mem_uIcc.mpr (Or.inl ⟨hge, hMax_ge⟩))
    exact ⟨ωStar, hStarK, by rw [hDStar, mul_div_cancel₀ _ Real.pi_pos.ne']⟩

/-- Polar upper-hemisphere weighted Mean Value Theorem for jointly continuous $D : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$. -/
theorem exists_polar_hemisphere_mvt {D : ℝ → ℝ → ℝ} (hD : Continuous (Function.uncurry D)) :
    ∃ τStar ∈ Set.Icc (0 : ℝ) (π / 2), ∃ φStar ∈ Set.Icc (0 : ℝ) (2 * π),
      (∫ τ in (0 : ℝ)..(π / 2),
        (∫ φ in (0 : ℝ)..(2 * π), D τ φ) * (Real.cos τ * Real.sin τ)) =
        π * D τStar φStar := by
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (π / 2) ×ˢ Set.Icc (0 : ℝ) (2 * π)
  have hR_ne : R.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨pMin, hpMinR, hMin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hR_ne
    hD.continuousOn
  obtain ⟨pMax, hpMaxR, hMax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hR_ne
    hD.continuousOn
  have hc_eval : ∀ c : ℝ, (∫ τ in (0 : ℝ)..(π / 2),
      (∫ _ in (0 : ℝ)..(2 * π), c) * (Real.cos τ * Real.sin τ)) = π * c := fun c ↦ by
    have hinner : ∀ τ : ℝ, (∫ _ in (0 : ℝ)..(2 * π), c) * (Real.cos τ * Real.sin τ) =
        (2 * π * c) * (Real.cos τ * Real.sin τ) := fun τ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ : ℝ ↦ (Real.sin τ) ^ 2 / 2)
      (fun τ _ ↦ (((Real.hasDerivAt_sin τ).fun_pow 2).div_const (2 : ℝ)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))]
    simp; ring
  let I : ℝ := ∫ τ in (0 : ℝ)..(π / 2),
    (∫ φ in (0 : ℝ)..(2 * π), D τ φ) * (Real.cos τ * Real.sin τ)
  have hint_D : IntervalIntegrable
      (fun τ ↦ (∫ φ in (0 : ℝ)..(2 * π), D τ φ) * (Real.cos τ * Real.sin τ)) volume 0 (π / 2) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 (2 * π)).mul
      (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable 0 (π / 2)
  have hint_c : ∀ c : ℝ, IntervalIntegrable
      (fun τ ↦ (∫ _ in (0 : ℝ)..(2 * π), c) * (Real.cos τ * Real.sin τ)) volume 0 (π / 2) :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)
  have hMin_le : Function.uncurry D pMin ≤ I / π := by
    have hle := intervalIntegral.integral_mono_on (by positivity) (hint_c _) hint_D fun τ hτ ↦
      mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_on (by positivity)
        (continuous_const.intervalIntegrable 0 (2 * π))
        ((hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π))
        fun φ hφ ↦ show Function.uncurry D pMin ≤ Function.uncurry D (τ, φ) from hMin ⟨hτ, hφ⟩)
        (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩)
          (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩))
    rw [hc_eval] at hle; exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  have hMax_ge : I / π ≤ Function.uncurry D pMax := by
    have hle := intervalIntegral.integral_mono_on (by positivity) hint_D (hint_c _) fun τ hτ ↦
      mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_on (by positivity)
        ((hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π))
        (continuous_const.intervalIntegrable 0 (2 * π))
        fun φ hφ ↦ show Function.uncurry D (τ, φ) ≤ Function.uncurry D pMax from hMax ⟨hτ, hφ⟩)
        (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩)
          (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩))
    rw [hc_eval] at hle; exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  let seg : ℝ → ℝ × ℝ := fun s ↦ (1 - s) • pMin + s • pMax
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc zero_le_one (hD.comp hseg_cont).continuousOn
    (by simpa [seg] using And.intro hMin_le hMax_ge)
  have hpR : seg s ∈ R :=
    ((convex_Icc _ _).prod (convex_Icc _ _)) hpMinR hpMaxR (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
  exact ⟨(seg s).1, hpR.1, (seg s).2, hpR.2,
    by rw [show D (seg s).1 (seg s).2 = (Function.uncurry D ∘ seg) s by rfl, hFs,
      mul_div_cancel₀ _ Real.pi_pos.ne']⟩

/-- Smooth zonal polynomial target $h(\omega) = -(1 - 2 \omega_2^2 + 2 \omega_2^4)$ refuting the
extra $\sin(2\tau^*)$ factor in the hemisphere mean-value formula. -/
def hemisphereMvtCounterexampleTarget (ω : S2) : ℝ :=
  -(1 - 2 * ((ω : E3) 2) ^ 2 + 2 * ((ω : E3) 2) ^ 4)

/-- Unapplied definition of `hemisphereMvtCounterexampleTarget`. -/
theorem hemisphereMvtCounterexampleTarget_def :
    hemisphereMvtCounterexampleTarget =
      fun ω : S2 ↦ -(1 - 2 * ((ω : E3) 2) ^ 2 + 2 * ((ω : E3) 2) ^ 4) := by rfl

/-- Evaluation formula for `hemisphereMvtCounterexampleTarget`. -/
@[simp, grind =] theorem hemisphereMvtCounterexampleTarget_apply (ω : S2) :
    hemisphereMvtCounterexampleTarget ω =
      -(1 - 2 * ((ω : E3) 2) ^ 2 + 2 * ((ω : E3) 2) ^ 4) := by rfl

/-- Exact upper-hemisphere error integral $\frac{2\pi}{3}$ for `hemisphereMvtCounterexampleTarget`
at $m = 1$, $a = (0)$, $w = (e_3)$. -/
theorem integral_hemisphereMvtCounterexample :
    let hPolar : ℝ → ℝ → ℝ :=
      fun τ φ ↦ hemisphereMvtCounterexampleTarget (SphericalHarmonic.colatSpherePoint τ φ)
    (∫ τ in (0 : ℝ)..(π / 2),
      (∫ φ in (0 : ℝ)..(2 * π), polarError ![0] ![northPole] hPolar τ φ) *
        (Real.cos τ * Real.sin τ)) = 2 * π / 3 := by
  intro hPolar
  have hinner : ∀ τ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * π), polarError ![0] ![northPole] hPolar τ φ) *
        (Real.cos τ * Real.sin τ) =
      (2 * π) * ((1 - 2 * (Real.cos τ) ^ 2 + 2 * (Real.cos τ) ^ 4) *
        (Real.cos τ * Real.sin τ)) := fun τ ↦ by
    have hconst : (fun φ ↦ polarError ![0] ![northPole] hPolar τ φ) =
        fun _ ↦ 1 - 2 * (Real.cos τ) ^ 2 + 2 * (Real.cos τ) ^ 4 := by ext φ; simp [hPolar]
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ -(Real.cos τ) ^ 2 / 2 + (Real.cos τ) ^ 4 / 2 - (Real.cos τ) ^ 6 / 3)
    (fun τ _ ↦ by
      have hc := Real.hasDerivAt_cos τ
      exact ((((hc.fun_pow 2).neg.div_const (2 : ℝ)).add ((hc.fun_pow 4).div_const (2 : ℝ))).sub
        ((hc.fun_pow 6).div_const (3 : ℝ))).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))]
  simp; ring

/-- Uniform strict upper bound $\pi \, D(\tau^*, \phi^*) \sin(2\tau^*) \le \frac{3\pi}{5} <
\frac{2\pi}{3}$ for `hemisphereMvtCounterexampleTarget`. -/
theorem hemisphereMvtCounterexample_rhs_lt (τStar φStar : ℝ) :
    let hPolar : ℝ → ℝ → ℝ :=
      fun τ φ ↦ hemisphereMvtCounterexampleTarget (SphericalHarmonic.colatSpherePoint τ φ)
    π * polarError ![0] ![northPole] hPolar τStar φStar * Real.sin (2 * τStar) ≤
      (3 / 5 : ℝ) * π ∧ (3 / 5 : ℝ) * π < 2 * π / 3 := by
  intro hPolar
  have hD : polarError ![0] ![northPole] hPolar τStar φStar =
      1 - (1 / 2 : ℝ) * (Real.sin (2 * τStar)) ^ 2 := by
    simp only [polarError_apply, shallowReluPolar_apply, shallowReluSphere_apply,
      Fin.sum_univ_one, Matrix.cons_val_zero, zero_mul, zero_sub, hPolar,
      hemisphereMvtCounterexampleTarget_apply, SphericalHarmonic.coe_colatSpherePoint,
      SphericalHarmonic.polarPoint3D_two, neg_neg, Real.sin_two_mul]
    linear_combination 2 * (Real.cos τStar) ^ 2 * Real.sin_sq_add_cos_sq τStar
  let s : ℝ := Real.sin (2 * τStar)
  have hpoly : (1 - (1 / 2 : ℝ) * s ^ 2) * s ≤ 3 / 5 := by
    have hid : 25 * (5 * s ^ 3 - 10 * s + 6) =
        (5 * s - 4) ^ 2 * (5 * s + 8) + (22 - 10 * s) := by ring
    nlinarith [Real.neg_one_le_sin (2 * τStar), Real.sin_le_one (2 * τStar),
      mul_nonneg (sq_nonneg (5 * s - 4)) (by linarith [Real.neg_one_le_sin (2 * τStar)] :
        0 ≤ 5 * s + 8)]
  refine ⟨?_, by linarith [Real.pi_pos]⟩
  rw [hD, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le).trans_eq (by ring)

/-- Refutation of the unadjusted $\pi \, D(\tau^*, \phi^*) \sin(2\tau^*)$ upper-hemisphere formula
on `hemisphereMvtCounterexampleTarget`. -/
theorem not_exists_hemisphere_mvt_mul_sin_two :
    let hPolar : ℝ → ℝ → ℝ :=
      fun τ φ ↦ hemisphereMvtCounterexampleTarget (SphericalHarmonic.colatSpherePoint τ φ)
    ¬ ∃ τStar φStar : ℝ,
      (∫ τ in (0 : ℝ)..(π / 2),
        (∫ φ in (0 : ℝ)..(2 * π), polarError ![0] ![northPole] hPolar τ φ) *
          (Real.cos τ * Real.sin τ)) =
        π * polarError ![0] ![northPole] hPolar τStar φStar * Real.sin (2 * τStar) := by
  intro hPolar ⟨τStar, φStar, heq⟩
  linarith [integral_hemisphereMvtCounterexample,
    (hemisphereMvtCounterexample_rhs_lt τStar φStar).1,
    (hemisphereMvtCounterexample_rhs_lt τStar φStar).2]

private lemma activeHemisphereMoment_coord (u : E3) {D : S2 → ℝ} (hD : Continuous D) (k : Fin 3) :
    activeHemisphereMoment u D k =
      ∫ ω : S2, (if 0 < inner ℝ u (ω : E3) then D ω else 0) * (ω : E3) k
        ∂(volume : Measure E3).toSphere ∧
      Integrable (fun ω : S2 ↦ (if 0 < inner ℝ u (ω : E3) then D ω else 0) * (ω : E3) k)
        (volume : Measure E3).toSphere := by
  let proj : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
  have hk_cont : Continuous (fun ω : S2 ↦ (ω : E3) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val
  refine ⟨?_, (integrable_activeHemisphere_scalar_mvt u (hD.mul hk_cont)).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      by_cases h0 : 0 < inner ℝ u (ω : E3)
      · simp [h0]
      · simp [h0])⟩
  change proj (activeHemisphereMoment u D) = _
  rw [activeHemisphereMoment_def,
    ← ContinuousLinearMap.integral_comp_comm proj (integrable_activeHemisphere_smul_mvt u hD)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    by_cases h0 : 0 < inner ℝ u (ω : E3) <;> simp [proj, h0])

/-- Exact active-hemisphere moment evaluation: for $m = 1$, $a = (0)$, $w = (e_3)$, and constant
target $h = -1$ (so $D \equiv 1$), `activeHemisphereMoment northPole D` equals $\pi e_3$. -/
theorem activeHemisphereMoment_northPole_const_neg_one :
    activeHemisphereMoment northPole (sphereError ![0] ![northPole] (fun _ ↦ (-1 : ℝ))) =
      π • northPole := by
  have hD : sphereError ![0] ![northPole] (fun _ ↦ (-1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ω; simp
  rw [hD]
  have hcoord := fun k ↦
    activeHemisphereMoment_coord northPole (continuous_const (y := (1 : ℝ))) k
  ext k; fin_cases k <;> dsimp
  · rw [(hcoord 0).1, SphericalHarmonic.integral_unitSphere3D_real (hcoord 0).2]
    change _ = π * northPole 0; rw [northPole_zero, mul_zero]
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
    have hφ : (fun φ ↦ (if 0 < inner ℝ northPole (SphericalHarmonic.colatSpherePoint τ φ : E3)
          then (1 : ℝ) else 0) * (SphericalHarmonic.colatSpherePoint τ φ : E3) 0) =
        fun φ ↦ ((if 0 < Real.cos τ then (1 : ℝ) else 0) * Real.sin τ) * Real.cos φ := by
      ext φ; rw [inner_northPole_colatSpherePoint, SphericalHarmonic.coe_colatSpherePoint,
        SphericalHarmonic.polarPoint3D_zero]; ring
    rw [hφ, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi,
      Real.sin_zero, sub_self, mul_zero, zero_mul]
  · rw [(hcoord 1).1, SphericalHarmonic.integral_unitSphere3D_real (hcoord 1).2]
    change _ = π * northPole 1; rw [northPole_one, mul_zero]
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
    have hφ : (fun φ ↦ (if 0 < inner ℝ northPole (SphericalHarmonic.colatSpherePoint τ φ : E3)
          then (1 : ℝ) else 0) * (SphericalHarmonic.colatSpherePoint τ φ : E3) 1) =
        fun φ ↦ ((if 0 < Real.cos τ then (1 : ℝ) else 0) * Real.sin τ) * Real.sin φ := by
      ext φ; rw [inner_northPole_colatSpherePoint, SphericalHarmonic.coe_colatSpherePoint,
        SphericalHarmonic.polarPoint3D_one]; ring
    rw [hφ, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero,
      Real.cos_two_pi, sub_self, mul_zero, zero_mul]
  · rw [(hcoord 2).1]
    have hrelu : (fun ω : S2 ↦
        (if 0 < inner ℝ northPole (ω : E3) then (1 : ℝ) else 0) * (ω : E3) 2) =
        fun ω : S2 ↦ Real.relu (inner ℝ northPole (ω : E3)) := by
      ext ω
      have h2 : (ω : E3) 2 = inner ℝ northPole (ω : E3) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
      rw [h2]
      by_cases h0 : 0 < inner ℝ northPole (ω : E3)
      · simp only [h0, ↓reduceIte, one_mul, Real.relu_of_nonneg h0.le]
      · simp only [h0, ↓reduceIte, zero_mul, Real.relu_of_nonpos (not_lt.mp h0)]
    rw [hrelu, integral_relu_inner_sphere norm_northPole]
    change π = π * northPole 2; rw [northPole_two, mul_one]

private lemma not_perm_hemisphereAvgVec_eq_northPole (σ : Equiv.Perm (Fin 3)) (τDag φDag : ℝ) :
    ¬ ∀ k : Fin 3, ((π * 1 : ℝ) • hemisphereAvgVec τDag φDag) (σ k) = (π • northPole) k := by
  intro h
  have hv : ∀ k : Fin 3, hemisphereAvgVec τDag φDag (σ k) = northPole k := fun k ↦ by
    have hk := h k
    simp only [PiLp.smul_apply, smul_eq_mul, mul_one] at hk
    exact mul_left_cancel₀ Real.pi_pos.ne' hk
  let v := hemisphereAvgVec τDag φDag
  have hsum_sq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
    have hperm : ∑ k : Fin 3, (v k) ^ 2 = ∑ k : Fin 3, (v (σ k)) ^ 2 :=
      (Equiv.sum_comp σ fun k ↦ (v k) ^ 2).symm
    have hn : ∑ k : Fin 3, (v (σ k)) ^ 2 = 1 := by
      dsimp only [v]
      simp_rw [hv, Fin.sum_univ_three, northPole_zero, northPole_one, northPole_two]; norm_num
    rw [Fin.sum_univ_three] at hperm; linarith
  have htrig : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 4 * (Real.sin τDag) ^ 2 := by
    simp only [v, hemisphereAvgVec_zero, hemisphereAvgVec_one, hemisphereAvgVec_two,
      Real.sin_two_mul]
    linear_combination
      4 * (Real.sin τDag) ^ 2 * Real.cos_sq_add_sin_sq τDag +
        4 * (Real.sin τDag) ^ 4 * Real.cos_sq_add_sin_sq φDag
  have hv0_sq : (v 0) ^ 2 = 3 / 4 := by
    simp only [v, hemisphereAvgVec_zero, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq τDag]
  have hn_sq : ∀ idx : Fin 3, (northPole idx) ^ 2 = 0 ∨ (northPole idx) ^ 2 = 1 := fun idx ↦ by
    fin_cases idx <;> simp
  have hk0 : v 0 = northPole (σ.symm 0) := by simpa [v] using hv (σ.symm 0)
  rcases hn_sq (σ.symm 0) with h0 | h1 <;>
    linarith [show (v 0) ^ 2 = (northPole (σ.symm 0)) ^ 2 by rw [hk0]]

/-- Refutation of the vector Mean Value Theorem formula: $(\pi \cdot 1) \, \bar{y}(\tau^\dagger,
\phi^\dagger) \neq \pi e_3$ for all $(\tau^\dagger, \phi^\dagger) \in \mathbb{R}^2$. -/
theorem hemisphereAvgVec_ne_northPole (τDag φDag : ℝ) :
    ((π * 1 : ℝ) • hemisphereAvgVec τDag φDag) ≠ π • northPole := fun heq ↦
  not_perm_hemisphereAvgVec_eq_northPole (Equiv.refl (Fin 3)) τDag φDag fun k ↦
    congrArg (fun u ↦ u k) heq

/-- Coordinate-permutation-invariant refutation of the single-point vector Mean Value Theorem at
$m = 1$, $a = (0)$, $w = (e_3)$, and $h = -1$. -/
theorem not_exists_perm_hemisphereAvgVec_eq_activeHemisphereMoment :
    ¬ ∃ (σ : Equiv.Perm (Fin 3)) (τDag φDag : ℝ), ∀ k : Fin 3,
      ((π * polarError ![0] ![northPole] (fun _ _ ↦ (-1 : ℝ)) τDag φDag) •
        hemisphereAvgVec τDag φDag) (σ k) =
        activeHemisphereMoment northPole
          (sphereError ![0] ![northPole] (fun _ ↦ (-1 : ℝ))) k := by
  rintro ⟨σ, τDag, φDag, h⟩
  rw [activeHemisphereMoment_northPole_const_neg_one] at h
  have hp : polarError ![0] ![northPole] (fun _ _ ↦ (-1 : ℝ)) τDag φDag = 1 := by
    simp [polarError_apply, shallowReluPolar_apply, shallowReluSphere_apply]
  rw [hp] at h
  exact not_perm_hemisphereAvgVec_eq_northPole σ τDag φDag h

end Papers.arxiv_2508_17323
