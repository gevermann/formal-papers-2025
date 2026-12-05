module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_19140.FirstExtremals

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Global Real-Analytic Continuation of `firstExp` Across `{h₃ = 0}`

Expresses the normal exponential map `(θ, φ, t) ↦ firstExp ε θ φ t` in terms of the entire
real-analytic functions `sinhc τ = sinh τ / τ`, `coshc1 τ = (cosh τ - 1) / τ`, and
`sinhc2 τ = (sinh τ - τ) / τ²` (`τ = (sinh θ * sin φ / ε) * t`), establishing:

- `contDiff_firstExp`: `ContDiff ℝ ω` regularity on all of `ℝ³`, smoothly uniting the curved
  regime `sinh θ * sin φ ≠ 0` and the flat regime `sinh θ * sin φ = 0`;
- `firstExp_sub_pi`: reflection symmetry `firstExp ε θ (φ - π) t = (x, -y, -z)`;
- `firstExp_jacobian_at_zero_phi`: nonvanishing of the `3 × 3` Jacobian determinant of
  `(θ, φ, t) ↦ firstExp ε θ φ t` along the flat slice `φ = 0` (`θ > 0, t > 0`).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Sections 2.3, 2.5, 2.9):
  normal extremal exponential mapping across `{h₃ = 0}` and real-analyticity of the Lorentzian
  distance on `interior D` (`Theorem 8`).

## Formalization Notes

- None.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Entire Real-Analytic Auxiliary Functions `sinhc`, `coshc1`, `sinhc2` -/

private def sinhcℂ (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sinh z / z

private def coshc1ℂ (z : ℂ) : ℂ :=
  if z = 0 then 0 else (Complex.cosh z - 1) / z

private lemma continuousAt_of_tendsto_nhdsNE {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {a : α}
    (h : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : ContinuousAt f a := by
  rw [ContinuousAt, ← nhdsWithin_univ, ← Set.compl_union_self {a}, nhdsWithin_union,
    nhdsWithin_singleton]
  exact h.sup (tendsto_pure_nhds f a)

private lemma analyticAt_sinhcℂ_zero : AnalyticAt ℂ sinhcℂ 0 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : sinhcℂ =ᶠ[𝓝 z] fun w ↦ Complex.sinh w / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [sinhcℂ, hw]
    exact ((Complex.differentiable_sinh z).div (differentiable_id z) hz).congr_of_eventuallyEq heq
  · refine continuousAt_of_tendsto_nhdsNE ?_
    have h0 : sinhcℂ 0 = 1 := by simp [sinhcℂ]
    rw [h0]
    have hlim := (Complex.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [Complex.sinh_zero, Complex.cosh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp [sinhcℂ, hz0]

private lemma differentiable_sinhcℂ : Differentiable ℂ sinhcℂ := by
  intro z
  by_cases hz : z = 0
  · subst hz; exact analyticAt_sinhcℂ_zero.differentiableAt
  · have heq : sinhcℂ =ᶠ[𝓝 z] fun w ↦ Complex.sinh w / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [sinhcℂ, hw]
    exact ((Complex.differentiable_sinh z).div (differentiable_id z) hz).congr_of_eventuallyEq heq

private lemma analyticAt_coshc1ℂ_zero : AnalyticAt ℂ coshc1ℂ 0 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : coshc1ℂ =ᶠ[𝓝 z] fun w ↦ (Complex.cosh w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [coshc1ℂ, hw]
    exact (((Complex.differentiable_cosh z).sub (differentiable_const 1 z)).div
      (differentiable_id z) hz).congr_of_eventuallyEq heq
  · refine continuousAt_of_tendsto_nhdsNE ?_
    have h0 : coshc1ℂ 0 = 0 := by simp [coshc1ℂ]
    rw [h0]
    have hlim := (Complex.hasDerivAt_cosh 0).tendsto_slope_zero
    simp only [Complex.cosh_zero, Complex.sinh_zero, smul_eq_mul, inv_mul_eq_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp [coshc1ℂ, hz0]

private lemma differentiable_coshc1ℂ : Differentiable ℂ coshc1ℂ := by
  intro z
  by_cases hz : z = 0
  · subst hz; exact analyticAt_coshc1ℂ_zero.differentiableAt
  · have heq : coshc1ℂ =ᶠ[𝓝 z] fun w ↦ (Complex.cosh w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [coshc1ℂ, hw]
    exact (((Complex.differentiable_cosh z).sub (differentiable_const 1 z)).div
      (differentiable_id z) hz).congr_of_eventuallyEq heq

private def sinhc2ℂ (z : ℂ) : ℂ :=
  if z = 0 then deriv sinhcℂ 0 else (sinhcℂ z - 1) / z

private lemma analyticAt_sinhc2ℂ_zero : AnalyticAt ℂ sinhc2ℂ 0 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : sinhc2ℂ =ᶠ[𝓝 z] fun w ↦ (sinhcℂ w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [sinhc2ℂ, hw]
    exact (((differentiable_sinhcℂ z).sub (differentiable_const 1 z)).div
      (differentiable_id z) hz).congr_of_eventuallyEq heq
  · refine continuousAt_of_tendsto_nhdsNE ?_
    have h0 : sinhc2ℂ 0 = deriv sinhcℂ 0 := by simp [sinhc2ℂ]
    rw [h0]
    have hlim := (differentiable_sinhcℂ 0).hasDerivAt.tendsto_slope_zero
    simp only [sinhcℂ, ↓reduceIte, smul_eq_mul, inv_mul_eq_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp [sinhc2ℂ, sinhcℂ, hz0]

private lemma differentiable_sinhc2ℂ : Differentiable ℂ sinhc2ℂ := by
  intro z
  by_cases hz : z = 0
  · subst hz; exact analyticAt_sinhc2ℂ_zero.differentiableAt
  · have heq : sinhc2ℂ =ᶠ[𝓝 z] fun w ↦ (sinhcℂ w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [sinhc2ℂ, hw]
    exact (((differentiable_sinhcℂ z).sub (differentiable_const 1 z)).div
      (differentiable_id z) hz).congr_of_eventuallyEq heq

private lemma deriv_sinhcℂ_zero : deriv sinhcℂ 0 = 0 := by
  have heven : ∀ z : ℂ, sinhcℂ (-z) = sinhcℂ z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [sinhcℂ, hz, neg_ne_zero.mpr hz, ↓reduceIte, Complex.sinh_neg]; ring
  have hd : HasDerivAt (fun z ↦ sinhcℂ (-z)) (-deriv sinhcℂ 0) 0 := by
    have hcomp := (differentiable_sinhcℂ (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    exact hcomp.congr_deriv (by simp)
  have hd' : HasDerivAt sinhcℂ (-deriv sinhcℂ 0) 0 := by
    simpa only [heven] using hd
  have huniq := hd'.unique (differentiable_sinhcℂ 0).hasDerivAt
  linear_combination -huniq / 2

private def sinhc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sinh x / x

private def coshc1 (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Real.cosh x - 1) / x

private def sinhc2 (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Real.sinh x - x) / x ^ 2

private lemma sinhc_ofReal (x : ℝ) : (sinhc x : ℂ) = sinhcℂ x := by
  by_cases hx : x = 0
  · simp [sinhc, sinhcℂ, hx]
  · simp [sinhc, sinhcℂ, hx, Complex.ofReal_sinh]

private lemma coshc1_ofReal (x : ℝ) : (coshc1 x : ℂ) = coshc1ℂ x := by
  by_cases hx : x = 0
  · simp [coshc1, coshc1ℂ, hx]
  · simp [coshc1, coshc1ℂ, hx, Complex.ofReal_cosh]

private lemma sinhc2_ofReal (x : ℝ) : (sinhc2 x : ℂ) = sinhc2ℂ x := by
  by_cases hx : x = 0
  · simp [sinhc2, sinhc2ℂ, hx, deriv_sinhcℂ_zero]
  · simp only [sinhc2, sinhc2ℂ, hx, Complex.ofReal_eq_zero, ↓reduceIte, sinhcℂ]
    push_cast [Complex.ofReal_sinh]
    field_simp [Complex.ofReal_ne_zero.mpr hx]

private lemma contDiff_sinhc : ContDiff ℝ ω sinhc := by
  have hℂ : ContDiff ℂ ω sinhcℂ :=
    AnalyticOnNhd.contDiff (𝕜 := ℂ) fun z _ ↦ differentiable_sinhcℂ.analyticAt z
  have hℝ : ContDiff ℝ ω (fun x : ℝ ↦ sinhcℂ x) :=
    (hℂ.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hre : (fun x : ℝ ↦ Complex.reCLM (sinhcℂ x)) = sinhc := by
    funext x; rw [← sinhc_ofReal]; rfl
  rw [← hre]
  exact Complex.reCLM.contDiff.comp hℝ

private lemma contDiff_coshc1 : ContDiff ℝ ω coshc1 := by
  have hℂ : ContDiff ℂ ω coshc1ℂ :=
    AnalyticOnNhd.contDiff (𝕜 := ℂ) fun z _ ↦ differentiable_coshc1ℂ.analyticAt z
  have hℝ : ContDiff ℝ ω (fun x : ℝ ↦ coshc1ℂ x) :=
    (hℂ.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hre : (fun x : ℝ ↦ Complex.reCLM (coshc1ℂ x)) = coshc1 := by
    funext x; rw [← coshc1_ofReal]; rfl
  rw [← hre]
  exact Complex.reCLM.contDiff.comp hℝ

private lemma contDiff_sinhc2 : ContDiff ℝ ω sinhc2 := by
  have hℂ : ContDiff ℂ ω sinhc2ℂ :=
    AnalyticOnNhd.contDiff (𝕜 := ℂ) fun z _ ↦ differentiable_sinhc2ℂ.analyticAt z
  have hℝ : ContDiff ℝ ω (fun x : ℝ ↦ sinhc2ℂ x) :=
    (hℂ.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hre : (fun x : ℝ ↦ Complex.reCLM (sinhc2ℂ x)) = sinhc2 := by
    funext x; rw [← sinhc2_ofReal]; rfl
  rw [← hre]
  exact Complex.reCLM.contDiff.comp hℝ

private lemma sinhc_zero : sinhc 0 = 1 := by simp [sinhc]
private lemma coshc1_zero : coshc1 0 = 0 := by simp [coshc1]
private lemma sinhc2_zero : sinhc2 0 = 0 := by simp [sinhc2]

private lemma sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [sinhc, hx, neg_ne_zero.mpr hx, ↓reduceIte, Real.sinh_neg]; ring

private lemma coshc1_neg (x : ℝ) : coshc1 (-x) = -coshc1 x := by
  by_cases hx : x = 0
  · simp [hx, coshc1_zero]
  · simp [coshc1, hx, neg_ne_zero.mpr hx, Real.cosh_neg, div_neg]

private lemma sinhc2_neg (x : ℝ) : sinhc2 (-x) = -sinhc2 x := by
  by_cases hx : x = 0
  · simp [hx, sinhc2_zero]
  · simp only [sinhc2, hx, neg_ne_zero.mpr hx, ↓reduceIte, Real.sinh_neg, even_two, Even.neg_pow]
    ring

private lemma hasDerivAt_sinhc_zero : HasDerivAt sinhc 0 0 := by
  have heven : ∀ x : ℝ, sinhc (-x) = sinhc x := sinhc_neg
  have hd0 : HasDerivAt sinhc (deriv sinhc 0) 0 :=
    (contDiff_sinhc.differentiable (by simp) 0).hasDerivAt
  have hd : HasDerivAt (fun x : ℝ ↦ sinhc (-x)) (-deriv sinhc 0) 0 := by
    have hcomp := (contDiff_sinhc.differentiable (by simp) (-0)).hasDerivAt.comp
      (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact hcomp.congr_deriv (by simp)
  have hd' : HasDerivAt sinhc (-deriv sinhc 0) 0 := by
    simpa only [heven] using hd
  have h0 : deriv sinhc 0 = 0 := by
    have huniq := hd'.unique hd0
    linarith
  rwa [h0] at hd0

private lemma hasDerivAt_coshc1_zero : HasDerivAt coshc1 (1 / 2) 0 := by
  have h_eq : ∀ x : ℝ, coshc1 x = (x / 2) * (sinhc (x / 2)) ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx, coshc1_zero]
    · have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
      simp only [coshc1, hx, ↓reduceIte, sinhc, hx2]
      have hcosh : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
        have h := Real.cosh_two_mul (x / 2)
        have hcs := Real.cosh_sq_sub_sinh_sq (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at h; linarith
      rw [hcosh]; field_simp [hx]
  have hsc0 : HasDerivAt sinhc 0 ((0 : ℝ) / 2) := by
    convert hasDerivAt_sinhc_zero using 2; norm_num
  have hd_half : HasDerivAt (fun x : ℝ ↦ sinhc (x / 2)) (0 * (1 / 2)) 0 := by
    have hcomp := hsc0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
    exact hcomp.congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ ↦ (x / 2) * (sinhc (x / 2)) ^ 2)
      ((1 / 2) * (sinhc (0 / 2)) ^ 2 + (0 / 2) * (2 * sinhc (0 / 2) ^ 1 * (0 * (1 / 2)))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const 2).mul (hd_half.pow 2)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall h_eq) |>.congr_deriv ?_
  simp [sinhc_zero]

private lemma deriv_sinhc2_zero_nonneg : 0 ≤ deriv sinhc2 0 := by
  have hd0 : HasDerivAt sinhc2 (deriv sinhc2 0) 0 :=
    (contDiff_sinhc2.differentiable (by simp) 0).hasDerivAt
  have hlim : Tendsto (fun x : ℝ ↦ x⁻¹ • (sinhc2 (0 + x) - sinhc2 0)) (𝓝[>] 0)
      (𝓝 (deriv sinhc2 0)) :=
    hd0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
  simp only [zero_add, sub_zero, smul_eq_mul, sinhc2, hx.ne', ↓reduceIte]
  have hsinh_ge : x ≤ Real.sinh x := by
    have hm : MonotoneOn (fun y : ℝ ↦ Real.sinh y - y) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy ↦ by
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun z : ℝ ↦ Real.sinh z - z) (Real.cosh y - 1) y :=
          (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; exact sub_nonneg.mpr (Real.one_le_cosh y)
    have h0 : Real.sinh 0 - 0 = 0 := by simp
    have := hm (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx.le
    linarith
  exact mul_nonneg (inv_nonneg.mpr hx.le) (div_nonneg (sub_nonneg.mpr hsinh_ge) (sq_nonneg x))

/-! ### 2. Global Real-Analyticity, Reflection Symmetry, and Flat-Slice Jacobian -/

private lemma firstExp_eq_entire {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    firstExp ε θ φ t =
      let τ := (Real.sinh θ * Real.sin φ / ε) * t
      (t * Real.cosh θ * sinhc τ + t * Real.sinh θ * Real.cos φ * coshc1 τ,
       t * Real.sinh θ * Real.cos φ * sinhc τ + t * Real.cosh θ * coshc1 τ,
       (t ^ 2 / 2) * sinhc2 τ + (ε ^ 2 / 2) * (Real.sinh τ + τ)) := by
  dsimp only
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · rw [firstExp_of_mul_ne_zero hb, firstCurvedExtremal_def]
    by_cases ht : t = 0
    · subst ht; simp [sinhc_zero, coshc1_zero, sinhc2_zero]
    · have hτ : (Real.sinh θ * Real.sin φ / ε) * t ≠ 0 := mul_ne_zero (div_ne_zero hb hε) ht
      simp only [sinhc, coshc1, sinhc2, hτ, ↓reduceIte, neg_neg]
      ext <;> dsimp only <;> field_simp [hε, hb, ht]; ring
  · have hb0 : Real.sinh θ * Real.sin φ = 0 := not_ne_iff.mp hb
    rw [firstExp_of_mul_eq_zero hb0, firstFlatExtremal_def]
    have hτ : (Real.sinh θ * Real.sin φ / ε) * t = 0 := by simp [hb0]
    rw [hτ]
    ext <;> dsimp only <;> simp only [sinhc_zero, coshc1_zero, sinhc2_zero, Real.sinh_zero] <;> ring

/-- For `ε ≠ 0`, the exponential mapping `(θ, φ, t) ↦ firstExp ε θ φ t` is real-analytic
(`ContDiff ℝ ω`) on all of `ℝ³`, including across the flat slice `sinh θ * sin φ = 0`. -/
theorem contDiff_firstExp {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ω (fun p : HeisVec ↦ firstExp ε p.1 p.2.1 p.2.2) := by
  have heq : (fun p : HeisVec ↦ firstExp ε p.1 p.2.1 p.2.2) =
      fun p : HeisVec ↦
        let τ := (Real.sinh p.1 * Real.sin p.2.1 / ε) * p.2.2
        (p.2.2 * Real.cosh p.1 * sinhc τ +
          p.2.2 * Real.sinh p.1 * Real.cos p.2.1 * coshc1 τ,
         p.2.2 * Real.sinh p.1 * Real.cos p.2.1 * sinhc τ +
          p.2.2 * Real.cosh p.1 * coshc1 τ,
         (p.2.2 ^ 2 / 2) * sinhc2 τ + (ε ^ 2 / 2) * (Real.sinh τ + τ)) :=
    funext fun p ↦ firstExp_eq_entire hε p.1 p.2.1 p.2.2
  rw [heq]
  have hp1 : ContDiff ℝ ω (fun p : HeisVec ↦ p.1) := contDiff_fst
  have hp2 : ContDiff ℝ ω (fun p : HeisVec ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hp3 : ContDiff ℝ ω (fun p : HeisVec ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hsh1 := Real.contDiff_sinh.comp hp1
  have hch1 := Real.contDiff_cosh.comp hp1
  have hsn2 := Real.contDiff_sin.comp hp2
  have hcs2 := Real.contDiff_cos.comp hp2
  have hτ : ContDiff ℝ ω (fun p : HeisVec ↦ (Real.sinh p.1 * Real.sin p.2.1 / ε) * p.2.2) :=
    ((hsh1.mul hsn2).div_const ε).mul hp3
  have hsc := contDiff_sinhc.comp hτ
  have hcc1 := contDiff_coshc1.comp hτ
  have hsc2 := contDiff_sinhc2.comp hτ
  have hshτ := Real.contDiff_sinh.comp hτ
  exact (((hp3.mul hch1).mul hsc).add (((hp3.mul hsh1).mul hcs2).mul hcc1)).prodMk
    (((((hp3.mul hsh1).mul hcs2).mul hsc).add ((hp3.mul hch1).mul hcc1)).prodMk
      ((((hp3.pow 2).div_const 2).mul hsc2).add (contDiff_const.mul (hshτ.add hτ))))

/-- Reflection symmetry `φ ↦ φ - π` of `firstExp`: shifting `φ` by `-π` reflects both `y` and
`z` while preserving `x`. -/
lemma firstExp_sub_pi {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    firstExp ε θ (φ - Real.pi) t =
      ((firstExp ε θ φ t).1, -(firstExp ε θ φ t).2.1, -(firstExp ε θ φ t).2.2) := by
  rw [firstExp_eq_entire hε θ (φ - Real.pi) t, firstExp_eq_entire hε θ φ t]
  dsimp only
  have hτ : (Real.sinh θ * Real.sin (φ - Real.pi) / ε) * t =
      -((Real.sinh θ * Real.sin φ / ε) * t) := by
    rw [Real.sin_sub_pi]; ring
  rw [hτ, Real.cos_sub_pi, sinhc_neg, coshc1_neg, sinhc2_neg, Real.sinh_neg]
  ext <;> dsimp only <;> ring

/-- Nonvanishing of the `3 × 3` Jacobian determinant of `(θ, φ, t) ↦ firstExp ε θ φ t` along the
flat slice `φ = 0` (`0 < ε`, `0 < θ`, `0 < t`). -/
lemma firstExp_jacobian_at_zero_phi {ε θ t : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (ht : 0 < t) :
    (jacMatrix3 (fderiv ℝ (fun p : HeisVec ↦ firstExp ε p.1 p.2.1 p.2.2) (θ, 0, t))).det ≠ 0 := by
  let f : HeisVec → HeisVec := fun p ↦ firstExp ε p.1 p.2.1 p.2.2
  have hf_cd : ContDiff ℝ ω f := contDiff_firstExp hε.ne'
  have hf_diff : DifferentiableAt ℝ f (θ, 0, t) :=
    hf_cd.differentiable (by simp) (θ, 0, t)
  let L := fderiv ℝ f (θ, 0, t)
  let e1 : HeisVec := (1, 0, 0)
  let e2 : HeisVec := (0, 1, 0)
  let e3 : HeisVec := (0, 0, 1)
  have hcol1 : L e1 = (t * Real.sinh θ, t * Real.cosh θ, 0) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (θ + s, (0 : ℝ), t)) e1 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ θ + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add θ
      exact hd1.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    have hf0 : HasFDerivAt f L (θ + 0, (0 : ℝ), t) := by
      simpa only [add_zero] using hf_diff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ f (θ + s, (0 : ℝ), t)) (L e1) 0 := by
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hf0 hγ
    have hcurve : (fun s : ℝ ↦ f (θ + s, (0 : ℝ), t)) =
        fun s : ℝ ↦ (t * Real.cosh (θ + s), t * Real.sinh (θ + s), (0 : ℝ)) := by
      funext s
      dsimp [f]; rw [firstExp_of_mul_eq_zero (by simp), firstFlatExtremal_def]
      simp [mul_comm]
    have hd_curve : HasDerivAt (fun s : ℝ ↦ (t * Real.cosh (θ + s), t * Real.sinh (θ + s), (0 : ℝ)))
        (t * Real.sinh θ, t * Real.cosh θ, (0 : ℝ)) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ θ + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add θ
      have h1 : HasDerivAt (fun s : ℝ ↦ t * Real.cosh (θ + s)) (t * Real.sinh θ) 0 := by
        have hc := ((Real.hasDerivAt_cosh (θ + 0)).comp (0 : ℝ) ha).const_mul t
        exact hc.congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ t * Real.sinh (θ + s)) (t * Real.cosh θ) 0 := by
        have hs := ((Real.hasDerivAt_sinh (θ + 0)).comp (0 : ℝ) ha).const_mul t
        exact hs.congr_deriv (by simp)
      exact h1.prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    rw [hcurve] at hline
    exact hline.unique hd_curve
  have hcol3 : L e3 = (Real.cosh θ, Real.sinh θ, 0) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (θ, (0 : ℝ), t + s)) e3 0 := by
      have hd3 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
      exact (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd3)
    have hf0 : HasFDerivAt f L (θ, (0 : ℝ), t + 0) := by
      simpa only [add_zero] using hf_diff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ f (θ, (0 : ℝ), t + s)) (L e3) 0 := by
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hf0 hγ
    have hcurve : (fun s : ℝ ↦ f (θ, (0 : ℝ), t + s)) =
        fun s : ℝ ↦ ((t + s) * Real.cosh θ, (t + s) * Real.sinh θ, (0 : ℝ)) := by
      funext s
      dsimp [f]; rw [firstExp_of_mul_eq_zero (by simp), firstFlatExtremal_def]
      simp [mul_comm]
    have hd_curve : HasDerivAt (fun s : ℝ ↦ ((t + s) * Real.cosh θ, (t + s) * Real.sinh θ, (0 : ℝ)))
        (Real.cosh θ, Real.sinh θ, (0 : ℝ)) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
      have h1 : HasDerivAt (fun s : ℝ ↦ (t + s) * Real.cosh θ) (Real.cosh θ) 0 :=
        (ha.mul_const (Real.cosh θ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (t + s) * Real.sinh θ) (Real.sinh θ) 0 :=
        (ha.mul_const (Real.sinh θ)).congr_deriv (by ring)
      exact h1.prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    rw [hcurve] at hline
    exact hline.unique hd_curve
  have hcol2_z : (L e2).2.2 =
      (t ^ 2 / 2) * (deriv sinhc2 0 * (t * Real.sinh θ / ε)) +
        (ε ^ 2 / 2) * (2 * (t * Real.sinh θ / ε)) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (θ, s, t)) e2 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    have hline_vec : HasDerivAt (fun s : ℝ ↦ f (θ, s, t)) (L e2) 0 := by
      simpa only [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hf_diff.hasFDerivAt hγ
    have hline : HasDerivAt (fun s : ℝ ↦ (f (θ, s, t)).2.2) ((L e2).2.2) 0 :=
      hline_vec.snd.snd
    let c₀ : ℝ := t * Real.sinh θ / ε
    have hcurve : (fun s : ℝ ↦ (f (θ, s, t)).2.2) =
        fun s : ℝ ↦ (t ^ 2 / 2) * sinhc2 (c₀ * Real.sin s) +
          (ε ^ 2 / 2) * (Real.sinh (c₀ * Real.sin s) + c₀ * Real.sin s) := by
      funext s
      dsimp [f]; rw [firstExp_eq_entire hε.ne' θ s t]
      have hτ : (Real.sinh θ * Real.sin s / ε) * t = c₀ * Real.sin s := by dsimp [c₀]; ring
      rw [hτ]
    have hτ_s : HasDerivAt (fun s : ℝ ↦ c₀ * Real.sin s) c₀ 0 := by
      have hs := (Real.hasDerivAt_sin 0).const_mul c₀
      exact hs.congr_deriv (by simp)
    have hd_sc2 : HasDerivAt (fun s : ℝ ↦ sinhc2 (c₀ * Real.sin s)) (deriv sinhc2 0 * c₀) 0 := by
      have hc := (contDiff_sinhc2.differentiable (by simp) (c₀ * Real.sin 0)).hasDerivAt.comp
        (0 : ℝ) hτ_s
      exact hc.congr_deriv (by simp [mul_comm])
    have hd_sh : HasDerivAt (fun s : ℝ ↦ Real.sinh (c₀ * Real.sin s)) c₀ 0 := by
      have hc := (Real.hasDerivAt_sinh (c₀ * Real.sin 0)).comp (0 : ℝ) hτ_s
      exact hc.congr_deriv (by simp)
    have hd_curve : HasDerivAt (fun s : ℝ ↦ (t ^ 2 / 2) * sinhc2 (c₀ * Real.sin s) +
        (ε ^ 2 / 2) * (Real.sinh (c₀ * Real.sin s) + c₀ * Real.sin s))
        ((t ^ 2 / 2) * (deriv sinhc2 0 * c₀) + (ε ^ 2 / 2) * (2 * c₀)) 0 := by
      refine ((hd_sc2.const_mul (t ^ 2 / 2)).add
        ((hd_sh.add hτ_s).const_mul (ε ^ 2 / 2))).congr_deriv ?_
      ring
    rw [hcurve] at hline
    exact hline.unique hd_curve
  rw [jacMatrix3_det_eq]
  change (L e1).1 * (L e2).2.1 * (L e3).2.2 - (L e1).1 * (L e3).2.1 * (L e2).2.2 -
    (L e2).1 * (L e1).2.1 * (L e3).2.2 + (L e2).1 * (L e3).2.1 * (L e1).2.2 +
    (L e3).1 * (L e1).2.1 * (L e2).2.2 - (L e3).1 * (L e2).2.1 * (L e1).2.2 ≠ 0
  rw [hcol1, hcol3, hcol2_z]
  dsimp only
  have hcs := Real.cosh_sq_sub_sinh_sq θ
  have hc₀_pos : 0 < t * Real.sinh θ / ε := div_pos (mul_pos ht (Real.sinh_pos_iff.mpr hθ)) hε
  have h_pos : 0 < t * ((t ^ 2 / 2) * (deriv sinhc2 0 * (t * Real.sinh θ / ε)) +
      (ε ^ 2 / 2) * (2 * (t * Real.sinh θ / ε))) := by
    have hd_nonneg := deriv_sinhc2_zero_nonneg
    positivity
  have hdet_eq :
      t * Real.sinh θ * (L e2).2.1 * 0 -
        t * Real.sinh θ * Real.sinh θ * ((t ^ 2 / 2) *
          (deriv sinhc2 0 * (t * Real.sinh θ / ε)) + (ε ^ 2 / 2) * (2 * (t * Real.sinh θ / ε))) -
        (L e2).1 * (t * Real.cosh θ) * 0 +
        (L e2).1 * Real.sinh θ * 0 +
        Real.cosh θ * (t * Real.cosh θ) * ((t ^ 2 / 2) *
          (deriv sinhc2 0 * (t * Real.sinh θ / ε)) + (ε ^ 2 / 2) * (2 * (t * Real.sinh θ / ε))) -
        Real.cosh θ * (L e2).2.1 * 0 =
      (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) *
        (t * ((t ^ 2 / 2) * (deriv sinhc2 0 * (t * Real.sinh θ / ε)) +
          (ε ^ 2 / 2) * (2 * (t * Real.sinh θ / ε)))) := by ring
  rw [hdet_eq, hcs, one_mul]
  exact h_pos.ne'

end Papers.arxiv_2511_19140
