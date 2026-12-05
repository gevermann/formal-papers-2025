module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Rafael López, "A Note on Helicoidal Singular Minimal
Surfaces", arXiv:2507.13669 (2025-07-18), https://arxiv.org/abs/2507.13669v1.
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2507_13669/README.md. -/

public import Papers.arxiv_2507_13669.HelicoidalCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classification of Helicoidal Singular Minimal Surfaces

Main rigidity and classification results for unit-speed helicoidal $\alpha$-singular minimal
surfaces in Euclidean 3-space:

1. **Proposition 2.1**: no non-rotational helicoidal surface ($h \neq 0$) can be
   an $\alpha$-singular minimal surface ($\alpha \neq 0$) with respect to the twist axis vector
   $\vec{v} = (0, 0, 1)$, proved in arbitrary open-domain and full halfspace-intersection forms
   (`Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open`,
   `Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis`).
2. **Theorem 1.1**: if a helicoidal surface invariant under
   $\{\mathcal{H}_t : t \in \mathbb{R}\}$ with pitch $h \neq 0$ is an $\alpha$-singular minimal
   surface ($\alpha \neq 0$) with respect to a vector $\vec{v} \in \mathbb{R}^3$ (generalizing
   $\|\vec{v}\| = 1$), then the twist axis lies in
   $\{p \in \mathbb{R}^3 \mid \langle p, \vec{v} \rangle = 0\}$, $\alpha = -1$, and the surface is
   a circular cylinder about the $z$-axis (`x` constant nonzero, and for unit speed
   $z(s) = \pm s + z_0$). Proved on general halfspace intersections, open rectangles, and globally
   on `Set.univ` with exact cylinder set equality.

## Main declarations

- `Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open`,
  `Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis`.
- `Papers.arxiv_2507_13669.exists_angle_mem_halfSpace_of_orth`.
- `Papers.arxiv_2507_13669.helicoidal_classification_of_isSingularMinimalOn`,
  `Papers.arxiv_2507_13669.helicoidal_classification_of_isSingularMinimalOn_rect`,
  `Papers.arxiv_2507_13669.helicoidal_classification_of_isSingularMinimalOn_univ`.

## Source correspondence

Corresponds to Section 1 (`\label{t1}`, lines 102–104) and Section 2 (`\label{pr1}`,
lines 163–189, and proof of `\label{t1}`, lines 191–235) of
`helicoidal-singular-for-arxiv.tex`:
- Proposition 2.1: `pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open`,
  `pitch_eq_zero_of_isSingularMinimalOn_zAxis`.
- Theorem 1.1: `helicoidal_classification_of_isSingularMinimalOn`,
  `helicoidal_classification_of_isSingularMinimalOn_rect`,
  `helicoidal_classification_of_isSingularMinimalOn_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13669

open Function Matrix MeasureTheory ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Analytic and ODE helpers -/

section Helpers

private lemma eq_zero_of_trig_lin_eqOn {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    {a₀ a₁ a₂ a₃ : ℝ} (h : ∀ t ∈ J, a₀ + a₁ * t + a₂ * Real.sin t + a₃ * Real.cos t = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  let f : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * Real.sin t + a₃ * Real.cos t
  let f₁ : ℝ → ℝ := fun t ↦ a₁ + a₂ * Real.cos t - a₃ * Real.sin t
  let f₂ : ℝ → ℝ := fun t ↦ -a₂ * Real.sin t - a₃ * Real.cos t
  let f₃ : ℝ → ℝ := fun t ↦ -a₂ * Real.cos t + a₃ * Real.sin t
  have hf : ∀ t : ℝ, HasDerivAt f (f₁ t) t := fun t ↦ by
    refine (((((hasDerivAt_const t a₀).add ((hasDerivAt_id t).const_mul a₁)).add
      ((Real.hasDerivAt_sin t).const_mul a₂)).add
      ((Real.hasDerivAt_cos t).const_mul a₃))).congr_deriv ?_
    dsimp only [f₁]; ring
  have hf₁ : ∀ t : ℝ, HasDerivAt f₁ (f₂ t) t := fun t ↦ by
    refine (((hasDerivAt_const t a₁).add ((Real.hasDerivAt_cos t).const_mul a₂)).sub
      ((Real.hasDerivAt_sin t).const_mul a₃)).congr_deriv ?_
    dsimp only [f₂]; ring
  have hf₂ : ∀ t : ℝ, HasDerivAt f₂ (f₃ t) t := fun t ↦ by
    refine (((Real.hasDerivAt_sin t).const_mul (-a₂)).sub
      ((Real.hasDerivAt_cos t).const_mul a₃)).congr_deriv ?_
    dsimp only [f₃]; ring
  have h1 : ∀ t ∈ J, f₁ t = 0 := fun t ht ↦
    (hf t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hJ.mem_nhds ht) h))
  have h2 : ∀ t ∈ J, f₂ t = 0 := fun t ht ↦
    (hf₁ t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hJ.mem_nhds ht) h1))
  have h3 : ∀ t ∈ J, f₃ t = 0 := fun t ht ↦
    (hf₂ t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hJ.mem_nhds ht) h2))
  obtain ⟨t₀, ht₀⟩ := hJne
  have hz0 : a₀ + a₁ * t₀ + a₂ * Real.sin t₀ + a₃ * Real.cos t₀ = 0 := h t₀ ht₀
  have hz1 : a₁ + a₂ * Real.cos t₀ - a₃ * Real.sin t₀ = 0 := h1 t₀ ht₀
  have hz2 : -a₂ * Real.sin t₀ - a₃ * Real.cos t₀ = 0 := h2 t₀ ht₀
  have hz3 : -a₂ * Real.cos t₀ + a₃ * Real.sin t₀ = 0 := h3 t₀ ht₀
  have ha2 : a₂ = 0 := by
    linear_combination -(Real.sin t₀) * hz2 - (Real.cos t₀) * hz3 - a₂ * (Real.cos_sq_add_sin_sq t₀)
  have ha3 : a₃ = 0 := by
    linear_combination -(Real.cos t₀) * hz2 + (Real.sin t₀) * hz3 - a₃ * (Real.cos_sq_add_sin_sq t₀)
  have ha1 : a₁ = 0 := by linear_combination hz1 - (Real.cos t₀) * ha2 + (Real.sin t₀) * ha3
  have ha0 : a₀ = 0 := by
    linear_combination hz0 - t₀ * ha1 - (Real.sin t₀) * ha2 - (Real.cos t₀) * ha3
  exact ⟨ha0, ha1, ha2, ha3⟩

private lemma continuousAt_deriv_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    ContinuousAt (deriv f) s := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_num)
  have heq : deriv f = fun u ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ f u) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hf1.continuousAt)

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_num)
  have heq : deriv f = fun u ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ f u) := rfl
  have hd : ContDiffAt ℝ 1 (deriv f) s := by
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).contDiffAt.comp s hf1
  exact (hd.differentiableAt one_ne_zero).hasDerivAt

private lemma second_deriv_eq_zero_of_deriv_eqOn_zero {x : ℝ → ℝ} {I' : Set ℝ}
    (hI' : IsOpen I') (hdx : ∀ s ∈ I', deriv x s = 0) {s₀ : ℝ} (hs₀ : s₀ ∈ I') :
    deriv (deriv x) s₀ = 0 :=
  (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.mono (hI'.mem_nhds hs₀) hdx) |>.deriv

private lemma second_deriv_z_eq_zero_of_unitSpeed {x z : ℝ → ℝ} {I' : Set ℝ}
    (hI' : IsOpen I') (hx : ContDiffOn ℝ 2 x I') (hz : ContDiffOn ℝ 2 z I')
    (hus : ∀ u ∈ I', deriv x u ^ 2 + deriv z u ^ 2 = 1)
    {s : ℝ} (hs : s ∈ I') (hdx_zero : deriv x s = 0) :
    deriv (deriv z) s = 0 := by
  have hxs := hx.contDiffAt (hI'.mem_nhds hs)
  have hzs := hz.contDiffAt (hI'.mem_nhds hs)
  have hd_us : HasDerivAt (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hI'.mem_nhds hs) hus)
  have hd_us' : HasDerivAt (fun u ↦ deriv x u ^ 2 + deriv z u ^ 2)
      (2 * (deriv x s * deriv (deriv x) s + deriv z s * deriv (deriv z) s)) s := by
    convert ((hasDerivAt_deriv_of_two hxs).pow 2).add ((hasDerivAt_deriv_of_two hzs).pow 2) using 1
    ring
  have horth : deriv x s * deriv (deriv x) s + deriv z s * deriv (deriv z) s = 0 := by
    linarith [hd_us.unique hd_us']
  rw [hdx_zero, zero_mul, zero_add] at horth
  have hdz_ne : deriv z s ≠ 0 := fun h0 ↦ by
    have h1 := hus s hs
    rw [hdx_zero, h0] at h1
    norm_num at h1
  exact (mul_eq_zero.mp horth).resolve_left hdz_ne

private lemma helicoidalParam_singularMinimal_coeffs {x z : ℝ → ℝ} {I' J' : Set ℝ} {h α : ℝ}
    {v : ℝ³} (hI' : IsOpen I') (hJ' : IsOpen J') (hJ'ne : J'.Nonempty)
    (hx : ContDiffOn ℝ 2 x I') (hz : ContDiffOn ℝ 2 z I')
    (hus : ∀ u ∈ I', deriv x u ^ 2 + deriv z u ^ 2 = 1)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v {p : ℝ² | p 0 ∈ I' ∧ p 1 ∈ J'}) :
    ∀ s ∈ I',
      0 < x s ^ 2 + h ^ 2 * deriv x s ^ 2 ∧
      α * h * v 2 * x s * deriv x s = 0 ∧
      α * h * deriv x s * (v 0 ^ 2 + v 1 ^ 2) = 0 ∧
      ((deriv x s = 0 ∧ deriv (deriv x) s = 0) →
        h * v 2 * deriv z s * x s ^ 2 = 0 ∧
        (1 + α) * deriv z s * x s ^ 3 * v 1 = 0 ∧
        (1 + α) * deriv z s * x s ^ 3 * v 0 = 0) := by
  rw [isSingularMinimalOn_iff] at hsm
  intro s hs
  have hxs := hx.contDiffAt (hI'.mem_nhds hs)
  have hzs := hz.contDiffAt (hI'.mem_nhds hs)
  have hxd := (hxs.differentiableAt (by norm_num)).hasDerivAt
  have hzd := (hzs.differentiableAt (by norm_num)).hasDerivAt
  have huss := hus s hs
  obtain ⟨t₀, ht₀⟩ := hJ'ne
  have hp₀ : toLp 2 ![s, t₀] ∈ {p : ℝ² | p 0 ∈ I' ∧ p 1 ∈ J'} := by simpa using ⟨hs, ht₀⟩
  have hreg : 0 < x s ^ 2 + h ^ 2 * deriv x s ^ 2 := by
    have := (normalCross_helicoidalParam_ne_zero_iff
      (p := toLp 2 ![s, t₀]) hxd hzd huss).mp (hsm _ hp₀).1
    simpa using this
  let D : ℝ := x s ^ 2 + h ^ 2 * deriv x s ^ 2
  let S : ℝ := √D
  let κ : ℝ := deriv x s * deriv (deriv z) s - deriv z s * deriv (deriv x) s
  let num : ℝ := κ * (x s ^ 3 + h ^ 2 * x s) +
    deriv z s * (2 * h ^ 2 * deriv x s ^ 2 + x s ^ 2)
  let A₀ : ℝ := v 2 * (z s * num - α * x s * deriv x s * D)
  let A₁ : ℝ := h * v 2 * num
  let A₂ : ℝ := (num * x s + α * deriv z s * x s * D) * v 1 - α * h * deriv x s * D * v 0
  let A₃ : ℝ := (num * x s + α * deriv z s * x s * D) * v 0 + α * h * deriv x s * D * v 1
  have htrig : ∀ t ∈ J', A₀ + A₁ * t + A₂ * Real.sin t + A₃ * Real.cos t = 0 := fun t ht ↦ by
    let p : ℝ² := toLp 2 ![s, t]
    have hp : p ∈ {q : ℝ² | q 0 ∈ I' ∧ q 1 ∈ J'} := by simpa [p] using ⟨hs, ht⟩
    obtain ⟨_, hhalf, hEq⟩ := hsm p hp
    rw [mem_halfSpace_iff] at hhalf
    have hH : sumMeanCurvature (helicoidalParam x z h) p = num / S ^ 3 := by
      simpa [p, D, S, num, κ] using sumMeanCurvature_helicoidalParam (p := p) hxs hzs huss hreg
    have hN : unitNormal (helicoidalParam x z h) p =
        S⁻¹ • toLp 2 ![h * deriv x s * Real.sin t - x s * deriv z s * Real.cos t,
          -h * deriv x s * Real.cos t - x s * deriv z s * Real.sin t, x s * deriv x s] := by
      simpa [p, D, S] using unitNormal_helicoidalParam (p := p) hxd hzd huss
    let nvt : ℝ := x s * deriv x s * v 2 +
      (h * deriv x s * v 0 - x s * deriv z s * v 1) * Real.sin t +
      (-h * deriv x s * v 1 - x s * deriv z s * v 0) * Real.cos t
    have hNv : ⟪unitNormal (helicoidalParam x z h) p, v⟫ = S⁻¹ * nvt := by
      rw [hN, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, nvt]
      ring
    have hPv : ⟪helicoidalParam x z h p, v⟫ =
        (z s + h * t) * v 2 + x s * v 1 * Real.sin t + x s * v 0 * Real.cos t := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, p, helicoidalParam_apply_zero,
        helicoidalParam_apply_one, helicoidalParam_apply_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hH, hNv] at hEq
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hreg
    have hS3 : S ^ 3 = D * S := by
      rw [show S ^ 3 = S ^ 2 * S from by ring, Real.sq_sqrt hreg.le]
    have hmul := congrArg (· * (D * S * ⟪helicoidalParam x z h p, v⟫)) hEq
    have hLHS : (num / S ^ 3) * (D * S * ⟪helicoidalParam x z h p, v⟫) =
        num * ⟪helicoidalParam x z h p, v⟫ := by
      rw [hS3]; field_simp [hreg.ne', hS_pos.ne']; exact mul_div_cancel_right₀ _ hreg.ne'
    have hRHS : (α * (S⁻¹ * nvt / ⟪helicoidalParam x z h p, v⟫)) *
        (D * S * ⟪helicoidalParam x z h p, v⟫) = α * D * nvt := by
      field_simp [hS_pos.ne', hhalf.ne']
    rw [hLHS, hRHS, hPv] at hmul
    linear_combination hmul
  obtain ⟨hA0, hA1, hA2, hA3⟩ := eq_zero_of_trig_lin_eqOn hJ' ⟨t₀, ht₀⟩ htrig
  have hcomb1 : α * h * v 2 * x s * deriv x s * D = 0 := by
    linear_combination -h * hA0 + z s * hA1
  have hcomb2 : (α * h * deriv x s * (v 0 ^ 2 + v 1 ^ 2)) * D = 0 := by
    linear_combination v 1 * hA3 - v 0 * hA2
  refine ⟨hreg, mul_eq_zero.mp hcomb1 |>.resolve_right hreg.ne',
    mul_eq_zero.mp hcomb2 |>.resolve_right hreg.ne', ?_⟩
  rintro ⟨hdx0, hddx0⟩
  have hddz0 := second_deriv_z_eq_zero_of_unitSpeed hI' hx hz hus hs hdx0
  have hκ0 : κ = 0 := by dsimp [κ]; rw [hdx0, hddz0, hddx0]; ring
  have hD0 : D = x s ^ 2 := by dsimp [D]; rw [hdx0]; ring
  have hnum0 : num = deriv z s * x s ^ 2 := by dsimp [num]; rw [hκ0, hdx0]; ring
  refine ⟨by simpa [A₁, hnum0, mul_assoc] using hA1, ?_, ?_⟩
  · have hA2' := hA2
    simp only [A₂, hnum0, hD0, hdx0, mul_zero, zero_mul, sub_zero] at hA2'
    linear_combination hA2'
  · have hA3' := hA3
    simp only [A₃, hnum0, hD0, hdx0, mul_zero, zero_mul, add_zero] at hA3'
    linear_combination hA3'

private lemma ne_zero_and_deriv_eq_zero_of_mul_deriv_eq_zero {x : ℝ → ℝ} {I' : Set ℝ} {h : ℝ}
    (hI' : IsOpen I') (hx : ContDiffOn ℝ 2 x I')
    (hmul : ∀ s ∈ I', x s * deriv x s = 0)
    (hreg : ∀ s ∈ I', 0 < x s ^ 2 + h ^ 2 * deriv x s ^ 2) :
    ∀ s ∈ I', x s ≠ 0 ∧ deriv x s = 0 := by
  have hx_ne : ∀ s ∈ I', x s ≠ 0 := fun s hs hxs ↦ by
    have hreg_s := hreg s hs
    rw [hxs, zero_pow two_ne_zero, zero_add] at hreg_s
    have hdx_ne : deriv x s ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, mul_zero] at hreg_s
      exact lt_irrefl 0 hreg_s
    have hcont : ContinuousAt (deriv x) s :=
      continuousAt_deriv_of_two (hx.contDiffAt (hI'.mem_nhds hs))
    have hev_zero : x =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hI'.mem_nhds hs, hcont.eventually_ne hdx_ne] with u hu hdu
      exact (mul_eq_zero.mp (hmul u hu)).resolve_right hdu
    exact hdx_ne ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_zero |>.deriv)
  exact fun s hs ↦ ⟨hx_ne s hs, (mul_eq_zero.mp (hmul s hs)).resolve_left (hx_ne s hs)⟩

private lemma deriv_eq_const_sign_of_sq_eq_one {z : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (hz : ContDiffOn ℝ 2 z I)
    (hzsq : ∀ s ∈ I, deriv z s ^ 2 = 1) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    (deriv z s₀ = 1 ∨ deriv z s₀ = -1) ∧ ∀ s ∈ I, deriv z s = deriv z s₀ := by
  let ε : ℝ := deriv z s₀
  have hεsign : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp (hzsq s₀ hs₀)
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rcases hεsign with h | h <;> linarith
  let U₁ : Set ℝ := {s ∈ I | 0 < ε * deriv z s}
  let U₂ : Set ℝ := {s ∈ I | ε * deriv z s < 0}
  have hcont : ∀ s ∈ I, ContinuousAt (fun u ↦ ε * deriv z u) s := fun s hsI ↦
    continuousAt_const.mul (continuousAt_deriv_of_two (hz.contDiffAt (hI.mem_nhds hsI)))
  have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hspos⟩ ↦
    Filter.inter_mem (hI.mem_nhds hsI) ((hcont s hsI).eventually (isOpen_Ioi.mem_nhds hspos))
  have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hsneg⟩ ↦
    Filter.inter_mem (hI.mem_nhds hsI) ((hcont s hsI).eventually (isOpen_Iio.mem_nhds hsneg))
  have hne : ∀ s ∈ I, ε * deriv z s ≠ 0 := fun s hsI ↦ mul_ne_zero hε_ne
    (fun h0 ↦ by have := hzsq s hsI; rw [h0] at this; norm_num at this)
  have hcov : I ⊆ U₁ ∪ U₂ := fun s hsI ↦ by
    rcases lt_or_gt_of_ne (hne s hsI) with hlt | hgt
    · exact Or.inr ⟨hsI, hlt⟩
    · exact Or.inl ⟨hsI, hgt⟩
  have hI₁ : (I ∩ U₁).Nonempty := ⟨s₀, hs₀, hs₀, by dsimp [ε]; linarith [hzsq s₀ hs₀]⟩
  have hU₂_empty : ¬ (I ∩ U₂).Nonempty := fun hI₂ ↦ by
    obtain ⟨s, _, ⟨_, hpos⟩, ⟨_, hneg⟩⟩ := hIc U₁ U₂ hU₁ hU₂ hcov hI₁ hI₂
    linarith
  refine ⟨hεsign, fun s hsI ↦ ?_⟩
  have hpos : 0 < ε * deriv z s := by
    by_contra hle
    exact hU₂_empty ⟨s, hsI, hsI, lt_of_le_of_ne (not_lt.mp hle) (hne s hsI)⟩
  rcases hεsign with h1 | h1 <;> rcases sq_eq_one_iff.mp (hzsq s hsI) with h2 | h2 <;> nlinarith

private lemma affine_and_cylinder_of_x_const {x z : ℝ → ℝ} {I : Set ℝ} {h x₀ : ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (hIne : I.Nonempty) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) (hx_all : ∀ s ∈ I, x s = x₀) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ z₀ : ℝ, ∀ s ∈ I, z s = ε * s + z₀) ∧
      ∀ p : ℝ², p 0 ∈ I →
        helicoidalParam x z h p 0 ^ 2 + helicoidalParam x z h p 1 ^ 2 = x₀ ^ 2 := by
  have hdx_all : ∀ s ∈ I, deriv x s = 0 := fun s hsI ↦
    (hasDerivAt_const s x₀).congr_of_eventuallyEq
      (Filter.Eventually.mono (hI.mem_nhds hsI) hx_all) |>.deriv
  have hzsq : ∀ s ∈ I, deriv z s ^ 2 = 1 := fun s hsI ↦ by
    have h1 := hus s hsI; rw [hdx_all s hsI, zero_pow two_ne_zero, zero_add] at h1; exact h1
  obtain ⟨s₀, hs₀⟩ := hIne
  obtain ⟨hsign, hconst⟩ := deriv_eq_const_sign_of_sq_eq_one hI hIc hz hzsq hs₀
  let ε := deriv z s₀
  let g : ℝ → ℝ := fun s ↦ z s - ε * s
  have hg_diff : DifferentiableOn ℝ g I :=
    (hz.differentiableOn (by norm_num)).sub ((differentiableOn_id).const_mul ε)
  have hg_zero : I.EqOn (deriv g) 0 := fun s hs ↦ by
    have hzd := (hz.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num) |>.hasDerivAt
    have hd : HasDerivAt g (deriv z s - ε) s :=
      (hzd.fun_sub ((hasDerivAt_id s).const_mul ε)).congr_deriv (by ring)
    rw [hd.deriv, hconst s hs, sub_self, Pi.zero_apply]
  refine ⟨⟨ε, hsign, z s₀ - ε * s₀, fun s hs ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have hcs := hI.is_const_of_deriv_eq_zero hIc hg_diff hg_zero hs hs₀
    dsimp only [g] at hcs; linarith
  · rw [helicoidalParam_apply_zero, helicoidalParam_apply_one, hx_all (p 0) hp]
    linear_combination (x₀ ^ 2) * Real.cos_sq_add_sin_sq (p 1)

private lemma open_rect_subset_of_mem_open {U : Set ℝ²} (hU : IsOpen U) {p : ℝ²} (hp : p ∈ U) :
    ∃ δ > 0, ∀ s ∈ Ioo (p 0 - δ) (p 0 + δ), ∀ t ∈ Ioo (p 1 - δ) (p 1 + δ),
      toLp 2 ![s, t] ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨r / 2, half_pos hr, fun s hs t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs_abs : |s - p 0| < r / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht_abs : |t - p 1| < r / 2 := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  nlinarith [abs_lt.mp hs_abs, abs_lt.mp ht_abs, sq_pos_of_pos hr]

private lemma isOpen_param_inter_halfSpace {x z : ℝ → ℝ} {I : Set ℝ} {h : ℝ} {v : ℝ³}
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I) :
    IsOpen {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v} :=
  isOpen_iff_mem_nhds.mpr fun p ⟨hpI, hpH⟩ ↦ by
    have hcont : ContinuousAt (helicoidalParam x z h) p :=
      (contDiffAt_helicoidalParam (hx.contDiffAt (hI.mem_nhds hpI))
        (hz.contDiffAt (hI.mem_nhds hpI))).continuousAt
    have h0 : ContinuousAt (fun q : ℝ² ↦ q 0) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.continuousAt
    exact Filter.inter_mem (h0.eventually (hI.mem_nhds hpI))
      (hcont.eventually ((isOpen_halfSpace v).mem_nhds hpH))

end Helpers

/-! ### Proposition 2.1: impossibility of `v = (0, 0, 1)` when `h ≠ 0` -/

section Proposition21

/-- **Vertical-axis rigidity (open-domain form).** A `C²` unit-speed helicoidal surface with
pitch `h` that is an `α`-singular minimal surface (`α ≠ 0`) with respect to `v = (0, 0, 1)` on any
nonempty open subset `U ⊆ I × ℝ` must be purely rotational (`h = 0`). -/
theorem pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open {x z : ℝ → ℝ} {I : Set ℝ}
    {U : Set ℝ²} {h α : ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUI : ∀ p ∈ U, p 0 ∈ I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) (hα : α ≠ 0)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α (EuclideanSpace.single 2 1) U) :
    h = 0 := by
  by_contra hh
  obtain ⟨p₀, hp₀⟩ := hUne
  obtain ⟨δ, hδ, hbox⟩ := open_rect_subset_of_mem_open hU hp₀
  let I' := Ioo (p₀ 0 - δ) (p₀ 0 + δ)
  let J' := Ioo (p₀ 1 - δ) (p₀ 1 + δ)
  have hI'_sub : I' ⊆ I := fun s hs ↦ hUI _ (hbox s hs (p₀ 1) ⟨by linarith, by linarith⟩)
  have hrect_sub : {p : ℝ² | p 0 ∈ I' ∧ p 1 ∈ J'} ⊆ U := fun p ⟨hp0, hp1⟩ ↦
    (show toLp 2 ![p 0, p 1] = p by ext k; fin_cases k <;> rfl) ▸ hbox (p 0) hp0 (p 1) hp1
  have hcoeffs := helicoidalParam_singularMinimal_coeffs isOpen_Ioo isOpen_Ioo ⟨p₀ 1, by linarith,
    by linarith⟩ (hx.mono hI'_sub) (hz.mono hI'_sub) (fun s hs ↦ hus s (hI'_sub hs))
    (hsm.mono hrect_sub)
  have he2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by
    simp [EuclideanSpace.single]
  have hmul : ∀ s ∈ I', x s * deriv x s = 0 := fun s hs ↦ by
    have hc := (hcoeffs s hs).2.1
    rw [he2, mul_one] at hc
    simp only [mul_eq_zero, hα, hh, false_or] at hc
    rcases hc with h | h <;> simp [h]
  have hconst := ne_zero_and_deriv_eq_zero_of_mul_deriv_eq_zero isOpen_Ioo (hx.mono hI'_sub)
    hmul (fun s hs ↦ (hcoeffs s hs).1)
  have hs₀ : p₀ 0 ∈ I' := ⟨by linarith, by linarith⟩
  have hdx0 : deriv x (p₀ 0) = 0 := (hconst (p₀ 0) hs₀).2
  have hddx0 : deriv (deriv x) (p₀ 0) = 0 :=
    second_deriv_eq_zero_of_deriv_eqOn_zero isOpen_Ioo (fun u hu ↦ (hconst u hu).2) hs₀
  have hA1 := ((hcoeffs (p₀ 0) hs₀).2.2.2 ⟨hdx0, hddx0⟩).1
  rw [he2, mul_one] at hA1
  have hdz_ne : deriv z (p₀ 0) ≠ 0 := fun h0 ↦ by
    have h1 := hus (p₀ 0) (hI'_sub hs₀)
    rw [hdx0, h0] at h1
    norm_num at h1
  have hx_ne : x (p₀ 0) ≠ 0 := (hconst (p₀ 0) hs₀).1
  simp only [mul_eq_zero, hh, hdz_ne, or_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, hx_ne] at hA1

/-- **Vertical-axis rigidity.** Let a `C²` unit-speed profile curve `(x, 0, z)` on a nonempty open
set `I` generate a helicoidal surface with pitch `h`. If its open intersection with
`halfSpace (EuclideanSpace.single 2 1)` satisfies the `α`-singular minimal equation (`α ≠ 0`) with
respect to `v = (0, 0, 1)`, then `h = 0`. -/
theorem pitch_eq_zero_of_isSingularMinimalOn_zAxis {x z : ℝ → ℝ} {I : Set ℝ} {h α : ℝ}
    (hI : IsOpen I) (hIne : I.Nonempty) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) (hα : α ≠ 0)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α (EuclideanSpace.single 2 1)
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace (EuclideanSpace.single 2 1)}) :
    h = 0 := by
  by_contra hh
  obtain ⟨s₀, hs₀⟩ := hIne
  let t₀ : ℝ := (1 - z s₀) / h
  have hmem : toLp 2 ![s₀, t₀] ∈
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace (EuclideanSpace.single 2 1)} := by
    refine ⟨by simpa using hs₀, ?_⟩
    rw [mem_halfSpace_iff, EuclideanSpace.inner_single_right]
    simp only [helicoidalParam_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, conj_trivial,
      one_mul, t₀]
    have : z s₀ + h * ((1 - z s₀) / h) = 1 := by field_simp [hh]; ring
    linarith
  exact hh (pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open
    (isOpen_param_inter_halfSpace hI hx hz) ⟨_, hmem⟩ (fun _ hp ↦ hp.1) hx hz hus hα hsm)

end Proposition21

/-! ### Theorem 1.1: full classification of helicoidal singular minimal surfaces -/

section Theorem11

private lemma local_classification_of_rect {x z : ℝ → ℝ} {I' J' : Set ℝ} {h α : ℝ} {v : ℝ³}
    (hI' : IsOpen I') (hI'c : IsPreconnected I') (hJ' : IsOpen J') (hJ'ne : J'.Nonempty)
    (hx : ContDiffOn ℝ 2 x I') (hz : ContDiffOn ℝ 2 z I')
    (hus : ∀ s ∈ I', deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hh : h ≠ 0) (hα : α ≠ 0) (hv : v ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ I')
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v {p : ℝ² | p 0 ∈ I' ∧ p 1 ∈ J'}) :
    v 2 = 0 ∧ α = -1 ∧ x s₀ ≠ 0 ∧ ∀ s ∈ I', x s = x s₀ := by
  have hcoeffs := helicoidalParam_singularMinimal_coeffs hI' hJ' hJ'ne hx hz hus hsm
  have hreg : ∀ s ∈ I', 0 < x s ^ 2 + h ^ 2 * deriv x s ^ 2 := fun s hs ↦ (hcoeffs s hs).1
  have hv2 : v 2 = 0 := by
    by_contra hv2_ne
    have hmul : ∀ s ∈ I', x s * deriv x s = 0 := fun s hs ↦ by
      have hc := (hcoeffs s hs).2.1
      simp only [mul_eq_zero, hα, hh, hv2_ne, false_or] at hc
      rcases hc with h | h <;> simp [h]
    have hconst := ne_zero_and_deriv_eq_zero_of_mul_deriv_eq_zero hI' hx hmul hreg
    have hdx0 : deriv x s₀ = 0 := (hconst s₀ hs₀).2
    have hddx0 : deriv (deriv x) s₀ = 0 :=
      second_deriv_eq_zero_of_deriv_eqOn_zero hI' (fun u hu ↦ (hconst u hu).2) hs₀
    have hA1 := ((hcoeffs s₀ hs₀).2.2.2 ⟨hdx0, hddx0⟩).1
    have hdz_ne : deriv z s₀ ≠ 0 := fun h0 ↦ by
      have h1 := hus s₀ hs₀
      rw [hdx0, h0] at h1
      norm_num at h1
    have hx_ne : x s₀ ≠ 0 := (hconst s₀ hs₀).1
    simp only [mul_eq_zero, hh, hv2_ne, hdz_ne, or_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, hx_ne] at hA1
  have hv01_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h0 ↦
    hv (by ext k; fin_cases k <;> simp [show v 0 = 0 by nlinarith, show v 1 = 0 by nlinarith, hv2])
  have hdx_zero : ∀ s ∈ I', deriv x s = 0 := fun s hs ↦ by
    have hc := (hcoeffs s hs).2.2.1
    simpa [hα, hh, hv01_ne] using hc
  have hx_const : ∀ s ∈ I', x s = x s₀ := fun s hs ↦
    hI'.is_const_of_deriv_eq_zero hI'c (hx.differentiableOn (by norm_num)) hdx_zero hs hs₀
  have hx₀_ne : x s₀ ≠ 0 := by
    have hr := hreg s₀ hs₀
    rw [hdx_zero s₀ hs₀, zero_pow two_ne_zero, mul_zero, add_zero] at hr
    exact sq_pos_iff.mp hr
  have hddx0 : deriv (deriv x) s₀ = 0 :=
    second_deriv_eq_zero_of_deriv_eqOn_zero hI' hdx_zero hs₀
  have hdz_ne : deriv z s₀ ≠ 0 := fun h0 ↦ by
    have h1 := hus s₀ hs₀
    rw [hdx_zero s₀ hs₀, h0] at h1
    norm_num at h1
  obtain ⟨_, hA2, hA3⟩ := (hcoeffs s₀ hs₀).2.2.2 ⟨hdx_zero s₀ hs₀, hddx0⟩
  have hα_eq : α = -1 := by
    simp only [mul_eq_zero, hdz_ne, hx₀_ne, or_false, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff] at hA2 hA3
    have h1α : 1 + α = 0 := by
      rcases hA3 with h | h
      · exact h
      · rcases hA2 with h2 | h2
        · exact h2
        · exfalso; rw [h, h2] at hv01_ne; norm_num at hv01_ne
    linarith
  exact ⟨hv2, hα_eq, hx₀_ne, hx_const⟩

/-- If `v : ℝ³` is nonzero and orthogonal to the `z`-axis (`v 2 = 0`), then for any `s` with
`x s ≠ 0` there exists an angle `t` such that
`helicoidalParam x z h (toLp 2 ![s, t]) ∈ halfSpace v`. -/
theorem exists_angle_mem_halfSpace_of_orth {x z : ℝ → ℝ} {h : ℝ} {v : ℝ³}
    (hv2 : v 2 = 0) (hv : v ≠ 0) {s : ℝ} (hxs : x s ≠ 0) :
    ∃ t : ℝ, helicoidalParam x z h (toLp 2 ![s, t]) ∈ halfSpace v := by
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (by ext k; fin_cases k <;> simp [h0.1, h0.2, hv2])
  let a := x s * v 0
  let b := x s * v 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    rcases hv01 with hv0 | hv1
    · exact Or.inl (mul_ne_zero hxs hv0)
    · exact Or.inr (mul_ne_zero hxs hv1)
  have hex : ∃ t : ℝ, 0 < a * Real.cos t + b * Real.sin t := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · refine ⟨-(Real.pi / 2), ?_⟩
        simp [ha, Real.sin_neg, Real.sin_pi_div_two]; linarith
      · refine ⟨Real.pi / 2, ?_⟩
        simp [ha, Real.sin_pi_div_two, hgt]
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · refine ⟨Real.pi, ?_⟩
        simp [Real.cos_pi, Real.sin_pi]; linarith
      · refine ⟨0, ?_⟩
        simp [Real.cos_zero, Real.sin_zero, hgt]
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  rw [mem_halfSpace_iff, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, helicoidalParam_apply_zero,
    helicoidalParam_apply_one, helicoidalParam_apply_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hv2]
  linear_combination ht

/-- **Classification of helicoidal singular minimal surfaces.** Let a `C²` unit-speed profile
curve `(x, 0, z)` on a connected open set `I` generate a helicoidal surface with pitch `h ≠ 0`. If
its nonempty open intersection with `halfSpace v` satisfies the `α`-singular minimal equation
(`α ≠ 0`, generalizing `‖v‖ = 1` to arbitrary `v : ℝ³`), then the twist axis lies in
`{p | ⟪p, v⟫ = 0}`, `α = -1`, `x` is a nonzero constant `x₀`, `z(s) = ±s + z₀`, and every point
of the surface lies on the circular cylinder `p 0 ^ 2 + p 1 ^ 2 = x₀ ^ 2`. -/
theorem helicoidal_classification_of_isSingularMinimalOn {x z : ℝ → ℝ} {I : Set ℝ}
    {h α : ℝ} {v : ℝ³} (hI : IsOpen I) (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I)
    (hz : ContDiffOn ℝ 2 z I) (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hh : h ≠ 0) (hα : α ≠ 0)
    (hUne : ({p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v} : Set ℝ²).Nonempty)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}) :
    v 2 = 0 ∧ zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ∧ α = -1 ∧
      ∃ x₀ ≠ 0,
        (∀ s ∈ I, x s = x₀) ∧
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ z₀ : ℝ, ∀ s ∈ I, z s = ε * s + z₀) ∧
        ∀ p : ℝ², p 0 ∈ I →
          helicoidalParam x z h p 0 ^ 2 + helicoidalParam x z h p 1 ^ 2 = x₀ ^ 2 := by
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}
  obtain ⟨p₀, hp₀⟩ := hUne
  have hv : v ≠ 0 := fun hv0 ↦ by
    have hh0 := hp₀.2
    rw [mem_halfSpace_iff, hv0, inner_zero_right] at hh0
    exact lt_irrefl 0 hh0
  have hU_open : IsOpen U := isOpen_param_inter_halfSpace hI hx hz
  obtain ⟨δ₀, hδ₀, hbox₀⟩ := open_rect_subset_of_mem_open hU_open hp₀
  let I₀' := Ioo (p₀ 0 - δ₀) (p₀ 0 + δ₀)
  let J₀' := Ioo (p₀ 1 - δ₀) (p₀ 1 + δ₀)
  have hI₀'_sub : I₀' ⊆ I := fun s hs ↦ (hbox₀ s hs (p₀ 1) ⟨by linarith, by linarith⟩).1
  have hrect₀ : {p : ℝ² | p 0 ∈ I₀' ∧ p 1 ∈ J₀'} ⊆ U := fun p ⟨hp0, hp1⟩ ↦
    (show toLp 2 ![p 0, p 1] = p by ext k; fin_cases k <;> rfl) ▸ hbox₀ (p 0) hp0 (p 1) hp1
  obtain ⟨hv2, hα_eq, hx₀_ne, _⟩ := local_classification_of_rect isOpen_Ioo isPreconnected_Ioo
    isOpen_Ioo ⟨p₀ 1, by linarith, by linarith⟩ (hx.mono hI₀'_sub) (hz.mono hI₀'_sub)
    (fun s hs ↦ hus s (hI₀'_sub hs)) hh hα hv (s₀ := p₀ 0) ⟨by linarith, by linarith⟩
    (hsm.mono hrect₀)
  let x₀ := x (p₀ 0)
  let A : Set ℝ := {s ∈ I | x s = x₀}
  let B : Set ℝ := {s ∈ I | x s ≠ x₀}
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hsne⟩ ↦
    Filter.inter_mem (hI.mem_nhds hsI)
      ((hx.contDiffAt (hI.mem_nhds hsI)).continuousAt.eventually_ne hsne)
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hseq⟩ ↦ by
    have hxs_ne : x s ≠ 0 := by rw [hseq]; exact hx₀_ne
    obtain ⟨t_s, ht_s⟩ := exists_angle_mem_halfSpace_of_orth hv2 hv hxs_ne
    obtain ⟨δ, hδ, hbox⟩ := open_rect_subset_of_mem_open hU_open ⟨by simpa using hsI, ht_s⟩
    let I' := Ioo (s - δ) (s + δ)
    have hI'_sub : I' ⊆ I := fun u hu ↦ (hbox u (by simpa [I'] using hu) t_s (by simp [hδ])).1
    have hrect : {p : ℝ² | p 0 ∈ I' ∧ p 1 ∈ Ioo (t_s - δ) (t_s + δ)} ⊆ U := fun p ⟨hp0, hp1⟩ ↦
      (show toLp 2 ![p 0, p 1] = p by ext k; fin_cases k <;> rfl) ▸
        hbox (p 0) (by simpa [I'] using hp0) (p 1) (by simpa using hp1)
    have hloc := local_classification_of_rect isOpen_Ioo isPreconnected_Ioo isOpen_Ioo
      ⟨t_s, by linarith, by linarith⟩ (hx.mono hI'_sub) (hz.mono hI'_sub)
      (fun u hu ↦ hus u (hI'_sub hu)) hh hα hv (s₀ := s) ⟨by linarith, by linarith⟩
      (hsm.mono hrect)
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : s ∈ I'))
      fun u hu ↦ ⟨hI'_sub hu, (hloc.2.2.2 u hu).trans hseq⟩
  have hcov : I ⊆ A ∪ B := fun s hsI ↦ by
    by_cases h : x s = x₀ <;> [exact Or.inl ⟨hsI, h⟩; exact Or.inr ⟨hsI, h⟩]
  have hIB_empty : ¬ (I ∩ B).Nonempty := fun hIB ↦ by
    obtain ⟨s, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ :=
      hIc A B hA_open hB_open hcov ⟨p₀ 0, hp₀.1, hp₀.1, rfl⟩ hIB
    exact h2 h1
  have hx_all : ∀ s ∈ I, x s = x₀ := fun s hsI ↦ by_contra fun hne ↦ hIB_empty ⟨s, hsI, hsI, hne⟩
  exact ⟨hv2, (zAxis_subset_orthogonal_iff v).mpr hv2, hα_eq, x₀, hx₀_ne, hx_all,
    affine_and_cylinder_of_x_const hI hIc ⟨p₀ 0, hp₀.1⟩ hz hus hx_all⟩

/-- **Classification of helicoidal singular minimal surfaces (open-rectangle form).** Assumes
`IsSingularMinimalOn` on a nonempty open parameter rectangle `{p | p 0 ∈ I ∧ p 1 ∈ J}` (without
assuming `‖v‖ = 1`, which follows up to scale since `halfSpace v` is nonempty). -/
theorem helicoidal_classification_of_isSingularMinimalOn_rect {x z : ℝ → ℝ} {I J : Set ℝ}
    {h α : ℝ} {v : ℝ³} (hI : IsOpen I) (hIc : IsPreconnected I) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJne : J.Nonempty) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hus : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) (hh : h ≠ 0) (hα : α ≠ 0)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    v 2 = 0 ∧ zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ∧ α = -1 ∧
      ∃ x₀ ≠ 0,
        (∀ s ∈ I, x s = x₀) ∧
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ z₀ : ℝ, ∀ s ∈ I, z s = ε * s + z₀) ∧
        ∀ p : ℝ², p 0 ∈ I →
          helicoidalParam x z h p 0 ^ 2 + helicoidalParam x z h p 1 ^ 2 = x₀ ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := hIne
  obtain ⟨t₀, ht₀⟩ := hJne
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [isSingularMinimalOn_iff] at hsm
    have hmem := (hsm (toLp 2 ![s₀, t₀]) (by simpa using ⟨hs₀, ht₀⟩)).2.1
    rw [mem_halfSpace_iff, hv0, inner_zero_right] at hmem
    exact lt_irrefl 0 hmem
  obtain ⟨hv2, hα_eq, hx₀_ne, hx_all⟩ :=
    local_classification_of_rect hI hIc hJ ⟨t₀, ht₀⟩ hx hz hus hh hα hv_ne hs₀ hsm
  exact ⟨hv2, (zAxis_subset_orthogonal_iff v).mpr hv2, hα_eq, x s₀, hx₀_ne, hx_all,
    affine_and_cylinder_of_x_const hI hIc ⟨s₀, hs₀⟩ hz hus hx_all⟩

/-- **Classification of helicoidal singular minimal surfaces (global cylinder-image form).** When
the unit-speed profile curve is defined on all of `ℝ`, the image of `helicoidalParam x z h` equals
the entire right circular cylinder `{q : ℝ³ | q 0 ^ 2 + q 1 ^ 2 = x₀ ^ 2}`. -/
theorem helicoidal_classification_of_isSingularMinimalOn_univ {x z : ℝ → ℝ} {h α : ℝ}
    {v : ℝ³} (hx : ContDiff ℝ 2 x) (hz : ContDiff ℝ 2 z)
    (hus : ∀ s : ℝ, deriv x s ^ 2 + deriv z s ^ 2 = 1) (hh : h ≠ 0) (hα : α ≠ 0)
    (hUne : ({p : ℝ² | helicoidalParam x z h p ∈ halfSpace v} : Set ℝ²).Nonempty)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | helicoidalParam x z h p ∈ halfSpace v}) :
    v 2 = 0 ∧ zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ∧ α = -1 ∧
      ∃ x₀ ≠ 0,
        (∀ s : ℝ, x s = x₀) ∧
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ z₀ : ℝ, ∀ s : ℝ, z s = ε * s + z₀) ∧
        Set.range (helicoidalParam x z h) = {q : ℝ³ | q 0 ^ 2 + q 1 ^ 2 = x₀ ^ 2} := by
  have hUne' : ({p : ℝ² | p 0 ∈ (univ : Set ℝ) ∧
      helicoidalParam x z h p ∈ halfSpace v} : Set ℝ²).Nonempty := by
    simpa using hUne
  have hsm' : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | p 0 ∈ (univ : Set ℝ) ∧ helicoidalParam x z h p ∈ halfSpace v} := by
    simpa using hsm
  obtain ⟨hv2, hzax, hα_eq, x₀, hx₀_ne, hx_all, ⟨ε, hε, z₀, hz_all⟩, hcyl⟩ :=
    helicoidal_classification_of_isSingularMinimalOn isOpen_univ isPreconnected_univ
      hx.contDiffOn hz.contDiffOn (fun s _ ↦ hus s) hh hα hUne' hsm'
  refine ⟨hv2, hzax, hα_eq, x₀, hx₀_ne, fun s ↦ hx_all s (mem_univ s),
    ⟨ε, hε, z₀, fun s ↦ hz_all s (mem_univ s)⟩, ?_⟩
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact hcyl p (mem_univ (p 0))
  · intro hq
    let w : ℂ := ⟨q 0 / x₀, q 1 / x₀⟩
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [w]
      have hx₀2 : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀_ne
      field_simp [hx₀_ne]
      linear_combination hq
    have hw_norm : ‖w‖ = 1 := sq_eq_one_iff.mp hw_sq |>.resolve_right (by linarith [norm_nonneg w])
    have hw_ne : w ≠ 0 := by rw [← norm_ne_zero_iff, hw_norm]; norm_num
    let t := Complex.arg w
    let s := ε * (q 2 - z₀ - h * t)
    refine ⟨toLp 2 ![s, t], ?_⟩
    have hcos : Real.cos t = q 0 / x₀ := by
      dsimp [t]; rw [Complex.cos_arg hw_ne, hw_norm, div_one]
    have hsin : Real.sin t = q 1 / x₀ := by
      dsimp [t]; rw [Complex.sin_arg, hw_norm, div_one]
    ext k
    fin_cases k
    · change helicoidalParam x z h (toLp 2 ![s, t]) 0 = q 0
      rw [helicoidalParam_apply_zero]
      simp [hx_all s (mem_univ s), hcos, mul_div_cancel₀ _ hx₀_ne]
    · change helicoidalParam x z h (toLp 2 ![s, t]) 1 = q 1
      rw [helicoidalParam_apply_one]
      simp [hx_all s (mem_univ s), hsin, mul_div_cancel₀ _ hx₀_ne]
    · change helicoidalParam x z h (toLp 2 ![s, t]) 2 = q 2
      rw [helicoidalParam_apply_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz_all s (mem_univ s), s]
      rcases hε with rfl | rfl <;> ring

end Theorem11

end

end Papers.arxiv_2507_13669
