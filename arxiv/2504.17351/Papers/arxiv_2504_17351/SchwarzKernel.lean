module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Schwarz Integral, Boundary Limits, and the FTC Cancellation Kernel

This module establishes two complex-analytic ingredients supporting the boundary limit
representation for biharmonic integrals on the unit disk in S. V. Gryshchuk and S. A. Plaksa,
"A hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points" (`arXiv:2504.17351`).

First, it relates the complex Schwarz integral and its additive constant `schwarzConst` to the
unit circle average and `TauCeti.planarPoissonIntegral`, and proves boundary recovery for
`CircleIntegrable` real data at any point of continuity along the unit circle (in particular on the
complement of a finite singular set). Second, it introduces the cancellation kernel `K(S, Z)` and
its antiderivative, proving its vanishing circle integral on the open unit disk, its boundary form
`(S ^ 2 * Z₀)⁻¹`, and the exact `L¹` norm identity `∫_{0}^{2π} ‖K(e^{iθ}, Z)‖ dθ = 4π`.

## Main declarations

* `schwarzIntegral`, `schwarzConst`: the complex Schwarz integral and the constant
  `C_{\widetilde{\varphi}_l}`.
* `re_schwarzConst_eq`, `schwarzConst_re`, `schwarzConst_im`: `schwarzConst φ` is real and equals
  half the unit circle average of `φ`.
* `re_schwarzIntegral_eq_planarPoissonIntegral`: equality of `(schwarzIntegral φ Z).re` and
  `TauCeti.planarPoissonIntegral φ 0 1 Z` on `Metric.ball (0 : ℂ) 1`.
* `tendsto_planarPoissonIntegral_of_continuousWithinAt`,
  `tendsto_re_schwarzIntegral_of_continuousWithinAt`,
  `tendsto_planarPoissonIntegral_of_continuousOn_sdiff`,
  `tendsto_re_schwarzIntegral_of_continuousOn_sdiff`: boundary limits from `Metric.ball (0 : ℂ) 1`
  at points of continuity on `Metric.sphere (0 : ℂ) 1` (or away from a finite singular set).
* `cauchyUnitCircleK`, `cauchyUnitCircleKPrim`, `hasDerivAt_cauchyUnitCircleKPrim`: cancellation
  kernel `K(S, Z)` and its complex antiderivative in `S`.
* `circleIntegral_cauchyUnitCircleK_eq_zero`, `cauchyUnitCircleK_eq_of_mem_sphere`,
  `circleIntegral_sq_mul_inv_eq_zero`, `continuousOn_cauchyUnitCircleK`,
  `circleIntegrable_cauchyUnitCircleK`, `circleIntegral_cauchyUnitCircleK_eq_zero_of_mem_sphere`:
  regularity and vanishing circle integrals in the disk and on the circle.
* `norm_cauchyUnitCircleK_eq`, `integral_norm_cauchyUnitCircleK_eq`: exact pointwise identity
  `‖K(S, Z)‖ = 1 + poissonKernel 0 Z S` and unit-circle `L¹` norm `4π`.

## Source correspondence

Supports Lemma `\label{FormsU13BikhIntKolCp}` and equation `\eqref{int-const}` in
`main.tex` (`arXiv:2504.17351`):
* `\eqref{int-const}`: `schwarzConst`, `re_schwarzConst_eq`.
* Supporting boundary limit for `\label{FormsU13BikhIntKolCp}`:
  `re_schwarzIntegral_eq_planarPoissonIntegral`, `tendsto_re_schwarzIntegral_of_continuousWithinAt`.
* Supporting FTC cancellation kernel for `\label{FormsU13BikhIntKolCp}`:
  `cauchyUnitCircleK`, `circleIntegral_cauchyUnitCircleK_eq_zero`,
  `integral_norm_cauchyUnitCircleK_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Schwarz Integral and Boundary Limits -/

section SchwarzIntegral

/-- The complex Schwarz integral over the unit circle for real-valued boundary data `φ`. -/
noncomputable def schwarzIntegral (φ : ℂ → ℝ) (Z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ((φ S : ℂ) / S) * ((S + Z) / (S - Z))

/-- Definitional unfolding for `schwarzIntegral`. -/
theorem schwarzIntegral_def (φ : ℂ → ℝ) (Z : ℂ) :
    schwarzIntegral φ Z =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ((φ S : ℂ) / S) * ((S + Z) / (S - Z)) :=
  rfl

/-- The constant `(4πi)⁻¹ ∮_{|S|=1} (φ(S) / S) dS` associated with real boundary data `φ`. -/
noncomputable def schwarzConst (φ : ℂ → ℝ) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ((φ S : ℂ) / S)

/-- Definitional unfolding for `schwarzConst`. -/
theorem schwarzConst_def (φ : ℂ → ℝ) :
    schwarzConst φ = (4 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ((φ S : ℂ) / S) :=
  rfl

/-- The Schwarz constant `schwarzConst φ` is real and equals half the unit circle average of
`φ`. -/
theorem re_schwarzConst_eq (φ : ℂ → ℝ) :
    schwarzConst φ = (Real.circleAverage φ 0 1 / 2 : ℝ) := by
  rw [schwarzConst_def, circleIntegral]
  have hsimp :
      (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • ((φ (circleMap 0 1 θ) : ℂ) / circleMap 0 1 θ)) =
        fun θ : ℝ ↦ Complex.I * (φ (circleMap 0 1 θ) : ℂ) := by
    ext θ
    have hne : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_circleMap, smul_eq_mul]
    field_simp [hne]
  rw [hsimp, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- The real part of `schwarzConst φ` equals half the unit circle average of `φ`. -/
@[simp]
theorem schwarzConst_re (φ : ℂ → ℝ) :
    (schwarzConst φ).re = Real.circleAverage φ 0 1 / 2 := by
  rw [re_schwarzConst_eq, Complex.ofReal_re]

/-- The imaginary part of `schwarzConst φ` vanishes. -/
@[simp]
theorem schwarzConst_im (φ : ℂ → ℝ) : (schwarzConst φ).im = 0 := by
  rw [re_schwarzConst_eq, Complex.ofReal_im]

/-- The complex Schwarz integral equals the unit circle average of the Herglotz–Riesz kernel
applied to `(φ · : ℂ)`. -/
theorem schwarzIntegral_eq_circleAverage_herglotzRieszKernel (φ : ℂ → ℝ) (Z : ℂ) :
    schwarzIntegral φ Z =
      Real.circleAverage (fun S ↦ herglotzRieszKernel 0 Z S • (φ S : ℂ)) 0 1 := by
  rw [schwarzIntegral_def, Real.circleAverage_eq_circleIntegral (F := ℂ) one_ne_zero]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun S _ ↦ ?_
  simp only [herglotzRieszKernel_def, sub_zero, smul_eq_mul]
  ring

/-- For circle-integrable real boundary data `φ` and `Z` in the open unit disk, the real part of
the Schwarz integral equals the planar Poisson integral of `φ`. -/
theorem re_schwarzIntegral_eq_planarPoissonIntegral {φ : ℂ → ℝ} {Z : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hZ : Z ∈ Metric.ball (0 : ℂ) 1) :
    (schwarzIntegral φ Z).re = TauCeti.planarPoissonIntegral φ 0 1 Z := by
  have hZ_not : Z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ
  rw [schwarzIntegral_eq_circleAverage_herglotzRieszKernel,
    re_circleAverage_herglotzRieszKernel_smul hφ hZ_not,
    ← poissonKernel_eq_re_herglotzRieszKernel, TauCeti.planarPoissonIntegral_def]

private theorem abs_poissonKernel_mul_sub_le_of_dist {φ : ℂ → ℝ} {Z y Z₀ : ℂ} {ε δ : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hZ : Z ∈ Metric.ball (0 : ℂ) 1)
    (hy : y ∈ Metric.sphere (0 : ℂ) 1) (hZZ₀ : dist Z Z₀ ≤ δ / 2)
    (hnear : dist y Z₀ < δ → |φ y - φ Z₀| < ε) :
    |poissonKernel 0 Z y * (φ y - φ Z₀)| ≤
      ε * poissonKernel 0 Z y + ((1 - ‖Z‖ ^ 2) / (δ / 2) ^ 2) * |φ y - φ Z₀| := by
  have hZ_norm : ‖Z‖ < 1 := mem_ball_zero_iff.1 hZ
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hK : 0 ≤ poissonKernel 0 Z y :=
    TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero]; linarith)
  have hB : 0 ≤ (1 - ‖Z‖ ^ 2) / (δ / 2) ^ 2 :=
    div_nonneg (by nlinarith [norm_nonneg Z]) (sq_nonneg _)
  rw [abs_mul, abs_of_nonneg hK]
  by_cases hyZ₀ : dist y Z₀ < δ
  · rw [mul_comm ε]
    exact (mul_le_mul_of_nonneg_left (hnear hyZ₀).le hK).trans
      (le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _)))
  · have hKle : poissonKernel 0 Z y ≤ (1 - ‖Z‖ ^ 2) / (δ / 2) ^ 2 := by
      have hdist : δ / 2 ≤ dist Z y := by
        linarith [not_lt.1 hyZ₀, dist_triangle y Z Z₀, dist_comm y Z]
      have hKle0 := TauCeti.poissonKernel_le_of_le_dist (half_pos hδ)
        (by rw [abs_one]; exact Metric.ball_subset_closedBall hZ)
        (by rw [abs_one]; exact hy) hdist
      rwa [one_pow, sub_zero] at hKle0
    exact (mul_le_mul_of_nonneg_right hKle (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hε hK))

/-- If `φ` is circle-integrable on the unit circle and continuous within the unit circle at `Z₀`,
then its planar Poisson integral converges to `φ Z₀` as `Z → Z₀` from within the open unit
disk. -/
theorem tendsto_planarPoissonIntegral_of_continuousWithinAt {φ : ℂ → ℝ} {Z₀ : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hcont : ContinuousWithinAt φ (Metric.sphere (0 : ℂ) 1) Z₀) :
    Tendsto (TauCeti.planarPoissonIntegral φ 0 1) (𝓝[Metric.ball 0 1] Z₀) (𝓝 (φ Z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_φ⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (half_pos hε)
  let M : ℝ := Real.circleAverage (fun y ↦ |φ y - φ Z₀|) 0 1
  let B : ℂ → ℝ := fun Z ↦ (1 - ‖Z‖ ^ 2) / (δ / 2) ^ 2
  have hBz₀ : B Z₀ = 0 := by
    have hnorm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hZ₀
    simp [B, hnorm]
  have hBlim : Tendsto (fun Z ↦ B Z * M) (𝓝[Metric.ball 0 1] Z₀) (𝓝 0) := by
    have hcontB : Continuous (fun Z ↦ B Z * M) := by
      dsimp [B]
      fun_prop
    simpa [hBz₀] using (hcontB.tendsto Z₀).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ Z in 𝓝[Metric.ball 0 1] Z₀, B Z * M < ε / 2 :=
    hBlim.eventually_lt_const (half_pos hε)
  have hnear : ∀ᶠ Z in 𝓝[Metric.ball 0 1] Z₀, dist Z Z₀ ≤ δ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.closedBall_mem_nhds Z₀ (half_pos hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall, hnear] with Z hZ hZsmall hZnear
  have hZ_abs : Z ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
  have hZ_not : Z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| :=
    Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ_abs
  have hK : ContinuousOn (poissonKernel 0 Z) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
    TauCeti.continuousOn_poissonKernel hZ_not
  have hdiff_int : CircleIntegrable (fun y ↦ φ y - φ Z₀) 0 1 :=
    hφ.sub (circleIntegrable_const _ _ _)
  have hprod_int : CircleIntegrable (fun y ↦ poissonKernel 0 Z y * (φ y - φ Z₀)) 0 1 :=
    hdiff_int.fun_continuousOn_mul hK
  have hK_int : CircleIntegrable (poissonKernel 0 Z) 0 1 := hK.circleIntegrable'
  have hK_eps_int : CircleIntegrable (fun y ↦ (ε / 2) * poissonKernel 0 Z y) 0 1 := by
    simpa only [smul_eq_mul] using hK_int.const_fun_smul (a := ε / 2)
  have hdiff_B_int : CircleIntegrable (fun y ↦ B Z * |φ y - φ Z₀|) 0 1 := by
    simpa only [smul_eq_mul] using hdiff_int.fun_abs.const_fun_smul (a := B Z)
  have hrhs_int :
      CircleIntegrable (fun y ↦ (ε / 2) * poissonKernel 0 Z y + B Z * |φ y - φ Z₀|) 0 1 :=
    hK_eps_int.fun_add hdiff_B_int
  rw [Real.dist_eq, TauCeti.planarPoissonIntegral_sub_const hφ hZ_abs (φ Z₀)]
  calc
    |Real.circleAverage (fun y ↦ poissonKernel 0 Z y * (φ y - φ Z₀)) 0 1|
        ≤ Real.circleAverage (fun y ↦ |poissonKernel 0 Z y * (φ y - φ Z₀)|) 0 1 :=
      Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ Real.circleAverage (fun y ↦ (ε / 2) * poissonKernel 0 Z y + B Z * |φ y - φ Z₀|) 0 1 := by
      refine Real.circleAverage_mono hprod_int.fun_abs hrhs_int fun y hy ↦ ?_
      rw [abs_one] at hy
      exact abs_poissonKernel_mul_sub_le_of_dist hδ (half_pos hε).le hZ hy hZnear
        (fun hyd ↦ by simpa [Real.dist_eq] using hδ_φ hy hyd)
    _ = ε / 2 + B Z * M := by
      have h1 : Real.circleAverage (fun y ↦ (ε / 2) * poissonKernel 0 Z y) 0 1 = ε / 2 := by
        have hsm := Real.circleAverage_fun_smul (a := ε / 2) (f := poissonKernel 0 Z)
          (c := (0 : ℂ)) (R := (1 : ℝ))
        simp only [smul_eq_mul, TauCeti.circleAverage_poissonKernel hZ_abs, mul_one] at hsm
        exact hsm
      have h2 : Real.circleAverage (fun y ↦ B Z * |φ y - φ Z₀|) 0 1 = B Z * M := by
        simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := B Z)
          (f := fun y ↦ |φ y - φ Z₀|) (c := (0 : ℂ)) (R := (1 : ℝ))
      rw [Real.circleAverage_fun_add hK_eps_int hdiff_B_int, h1, h2]
    _ < ε := by linarith

/-- If `φ` is circle-integrable on the unit circle and continuous within the unit circle at `Z₀`,
then the real part of its Schwarz integral converges to `φ Z₀` as `Z → Z₀` from within the open
unit disk. -/
theorem tendsto_re_schwarzIntegral_of_continuousWithinAt {φ : ℂ → ℝ} {Z₀ : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hcont : ContinuousWithinAt φ (Metric.sphere (0 : ℂ) 1) Z₀) :
    Tendsto (fun Z ↦ (schwarzIntegral φ Z).re) (𝓝[Metric.ball 0 1] Z₀) (𝓝 (φ Z₀)) := by
  refine (tendsto_planarPoissonIntegral_of_continuousWithinAt hφ hZ₀ hcont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Z hZ
  exact (re_schwarzIntegral_eq_planarPoissonIntegral hφ hZ).symm

/-- If `φ` is circle-integrable on the unit circle and continuous on `Metric.sphere 0 1 \ S` for
a finite (or closed) exceptional set `S`, then `TauCeti.planarPoissonIntegral φ 0 1` converges to
`φ Z₀` at every `Z₀ ∈ Metric.sphere 0 1 \ S` from within the open unit disk. -/
theorem tendsto_planarPoissonIntegral_of_continuousOn_sdiff {φ : ℂ → ℝ} {S : Set ℂ} {Z₀ : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hS : S.Finite)
    (hcont : ContinuousOn φ (Metric.sphere (0 : ℂ) 1 \ S))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1 \ S) :
    Tendsto (TauCeti.planarPoissonIntegral φ 0 1) (𝓝[Metric.ball 0 1] Z₀) (𝓝 (φ Z₀)) := by
  have hmem : Sᶜ ∈ 𝓝[Metric.sphere (0 : ℂ) 1] Z₀ :=
    mem_nhdsWithin_of_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds hZ₀.2)
  have hwa : ContinuousWithinAt φ (Metric.sphere (0 : ℂ) 1) Z₀ := by
    rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hmem, Set.inter_comm, ← Set.sdiff_eq]
    exact hcont Z₀ hZ₀
  exact tendsto_planarPoissonIntegral_of_continuousWithinAt hφ hZ₀.1 hwa

/-- If `φ` is circle-integrable on the unit circle and continuous on `Metric.sphere 0 1 \ S` for
a finite exceptional set `S`, then `(schwarzIntegral φ ·).re` converges to `φ Z₀` at every
`Z₀ ∈ Metric.sphere 0 1 \ S` from within the open unit disk. -/
theorem tendsto_re_schwarzIntegral_of_continuousOn_sdiff {φ : ℂ → ℝ} {S : Set ℂ} {Z₀ : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hS : S.Finite)
    (hcont : ContinuousOn φ (Metric.sphere (0 : ℂ) 1 \ S))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1 \ S) :
    Tendsto (fun Z ↦ (schwarzIntegral φ Z).re) (𝓝[Metric.ball 0 1] Z₀) (𝓝 (φ Z₀)) := by
  refine (tendsto_planarPoissonIntegral_of_continuousOn_sdiff hφ hS hcont hZ₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Z hZ
  exact (re_schwarzIntegral_eq_planarPoissonIntegral hφ hZ).symm

end SchwarzIntegral

/-! ### Section 2: FTC Cancellation Kernel -/

section CancellationKernel

/-- The complex cancellation kernel
`K(S, Z) = (\overline{Z} - 2 S⁻¹ + Z S⁻²) / (S - Z)²` on the unit circle. -/
noncomputable def cauchyUnitCircleK (S Z : ℂ) : ℂ :=
  (starRingEnd ℂ Z - 2 * S⁻¹ + Z * S⁻¹ ^ 2) / (S - Z) ^ 2

/-- Definitional unfolding for `cauchyUnitCircleK`. -/
theorem cauchyUnitCircleK_def (S Z : ℂ) :
    cauchyUnitCircleK S Z = (starRingEnd ℂ Z - 2 * S⁻¹ + Z * S⁻¹ ^ 2) / (S - Z) ^ 2 :=
  rfl

/-- An explicit complex antiderivative in `S` for `cauchyUnitCircleK S Z`. -/
noncomputable def cauchyUnitCircleKPrim (S Z : ℂ) : ℂ :=
  (S * (S - Z))⁻¹ - starRingEnd ℂ Z * (S - Z)⁻¹

/-- Definitional unfolding for `cauchyUnitCircleKPrim`. -/
theorem cauchyUnitCircleKPrim_def (S Z : ℂ) :
    cauchyUnitCircleKPrim S Z = (S * (S - Z))⁻¹ - starRingEnd ℂ Z * (S - Z)⁻¹ :=
  rfl

/-- Away from `0` and `Z`, `cauchyUnitCircleKPrim · Z` has complex derivative
`cauchyUnitCircleK S Z` at `S`. -/
theorem hasDerivAt_cauchyUnitCircleKPrim {S Z : ℂ} (hS0 : S ≠ 0) (hSZ : S ≠ Z) :
    HasDerivAt (fun w ↦ cauchyUnitCircleKPrim w Z) (cauchyUnitCircleK S Z) S := by
  have hsub : HasDerivAt (fun w ↦ w - Z) 1 S := (hasDerivAt_id S).sub_const Z
  have hmul : HasDerivAt (fun w ↦ w * (w - Z)) (1 * (S - Z) + S * 1) S :=
    (hasDerivAt_id S).mul hsub
  have hSZ_ne : S - Z ≠ 0 := sub_ne_zero.2 hSZ
  have hne : S * (S - Z) ≠ 0 := mul_ne_zero hS0 hSZ_ne
  have hinv1 : HasDerivAt (fun w ↦ (w * (w - Z))⁻¹)
      (-(1 * (S - Z) + S * 1) / (S * (S - Z)) ^ 2) S := hmul.inv hne
  have hinv2 : HasDerivAt (fun w ↦ starRingEnd ℂ Z * (w - Z)⁻¹)
      (starRingEnd ℂ Z * (-1 / (S - Z) ^ 2)) S :=
    (hsub.inv hSZ_ne).const_mul (starRingEnd ℂ Z)
  change HasDerivAt (fun w ↦ (w * (w - Z))⁻¹ - starRingEnd ℂ Z * (w - Z)⁻¹)
    (cauchyUnitCircleK S Z) S
  convert hinv1.sub hinv2 using 1
  rw [cauchyUnitCircleK_def]
  field_simp [hS0, hSZ_ne]
  ring

/-- For every `Z` in the open unit disk, the unit circle integral of `cauchyUnitCircleK · Z`
vanishes by the fundamental theorem of calculus. -/
theorem circleIntegral_cauchyUnitCircleK_eq_zero {Z : ℂ} (hZ : Z ∈ Metric.ball (0 : ℂ) 1) :
    (∮ S in C(0, 1), cauchyUnitCircleK S Z) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun w ↦ cauchyUnitCircleKPrim w Z) zero_le_one fun S hS ↦ ?_
  have hS_norm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.1 hS
  have hZ_norm : ‖Z‖ < 1 := mem_ball_zero_iff.1 hZ
  have hS0 : S ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hSZ : S ≠ Z := fun h ↦ by subst h; linarith
  exact (hasDerivAt_cauchyUnitCircleKPrim hS0 hSZ).hasDerivWithinAt

/-- When `S` and `Z₀` both lie on the unit circle with `S ≠ Z₀`, `cauchyUnitCircleK S Z₀`
simplifies to `(S ^ 2 * Z₀)⁻¹`. -/
theorem cauchyUnitCircleK_eq_of_mem_sphere {S Z₀ : ℂ}
    (hS : S ∈ Metric.sphere (0 : ℂ) 1) (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1) (hSZ : S ≠ Z₀) :
    cauchyUnitCircleK S Z₀ = (S ^ 2 * Z₀)⁻¹ := by
  have hS_norm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.1 hS
  have hZ₀_norm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hZ₀
  have hS0 : S ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hZ₀0 : Z₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hconj : starRingEnd ℂ Z₀ = Z₀⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ₀_norm]
    norm_num
  rw [cauchyUnitCircleK_def, hconj]
  field_simp [hS0, hZ₀0, sub_ne_zero.2 hSZ]
  ring

/-- For every `Z₀ : ℂ`, the unit circle integral of `(S ^ 2 * Z₀)⁻¹` vanishes. -/
theorem circleIntegral_sq_mul_inv_eq_zero (Z₀ : ℂ) :
    (∮ S in C(0, 1), (S ^ 2 * Z₀)⁻¹) = 0 := by
  have h_eq : (fun S : ℂ ↦ (S ^ 2 * Z₀)⁻¹) = fun S ↦ Z₀⁻¹ * (S - 0) ^ (-2 : ℤ) := by
    ext S
    rw [sub_zero, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, mul_inv, mul_comm]
  rw [h_eq, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 1, mul_zero]

/-- For `Z` off the unit circle, `cauchyUnitCircleK · Z` is continuous on the unit circle. -/
theorem continuousOn_cauchyUnitCircleK {Z : ℂ} (hZ : Z ∉ Metric.sphere (0 : ℂ) 1) :
    ContinuousOn (fun S ↦ cauchyUnitCircleK S Z) (Metric.sphere (0 : ℂ) 1) := by
  have hinv : ContinuousOn (fun S : ℂ ↦ S⁻¹) (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_inv₀.mono fun S hS h0 ↦ by simp [Set.mem_singleton_iff.1 h0] at hS
  simp only [cauchyUnitCircleK_def]
  exact ((continuousOn_const.sub (continuousOn_const.mul hinv)).add
    (continuousOn_const.mul (hinv.pow 2))).div ((continuousOn_id.sub continuousOn_const).pow 2)
    fun S hS ↦ pow_ne_zero 2 (sub_ne_zero.2 (ne_of_mem_of_not_mem hS hZ))

/-- For `Z` off the unit circle, `cauchyUnitCircleK · Z` is circle-integrable on the unit
circle. -/
theorem circleIntegrable_cauchyUnitCircleK {Z : ℂ} (hZ : Z ∉ Metric.sphere (0 : ℂ) 1) :
    CircleIntegrable (fun S ↦ cauchyUnitCircleK S Z) 0 1 :=
  (continuousOn_cauchyUnitCircleK hZ).circleIntegrable zero_le_one

/-- For `Z₀` on the unit circle, the unit circle integral of `cauchyUnitCircleK · Z₀` also
vanishes because it agrees with `(S ^ 2 * Z₀)⁻¹` outside the singleton `{Z₀}`. -/
theorem circleIntegral_cauchyUnitCircleK_eq_zero_of_mem_sphere {Z₀ : ℂ}
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    (∮ S in C(0, 1), cauchyUnitCircleK S Z₀) = 0 := by
  have hcount : (circleMap 0 1 ⁻¹' {Z₀}).Countable :=
    (Set.countable_singleton Z₀).preimage_circleMap 0 one_ne_zero
  have hcongr : (∮ S in C(0, 1), cauchyUnitCircleK S Z₀) =
      ∮ S in C(0, 1), (S ^ 2 * Z₀)⁻¹ := by
    refine intervalIntegral.integral_congr_ae ((hcount.ae_notMem volume).mono fun θ hθ ↦ ?_)
    exact Function.const _ (by
      change circleMap 0 1 θ ≠ Z₀ at hθ
      dsimp only
      rw [cauchyUnitCircleK_eq_of_mem_sphere (circleMap_mem_sphere 0 zero_le_one θ) hZ₀ hθ])
  rw [hcongr, circleIntegral_sq_mul_inv_eq_zero]

/-- For `S` on the unit circle and `Z` in the closed unit disk with `S ≠ Z`,
`‖cauchyUnitCircleK S Z‖ = 1 + poissonKernel 0 Z S`. -/
theorem norm_cauchyUnitCircleK_eq {S Z : ℂ}
    (hS : S ∈ Metric.sphere (0 : ℂ) 1) (hZ : Z ∈ Metric.closedBall (0 : ℂ) 1) (hSZ : S ≠ Z) :
    ‖cauchyUnitCircleK S Z‖ = 1 + poissonKernel 0 Z S := by
  have hS_norm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.1 hS
  have hZ_norm : ‖Z‖ ≤ 1 := mem_closedBall_zero_iff.1 hZ
  have hS0 : S ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hSZ_ne : S - Z ≠ 0 := sub_ne_zero.2 hSZ
  have hconj : S⁻¹ = starRingEnd ℂ S := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hS_norm]
    norm_num
  have hnum_real :
      S * starRingEnd ℂ Z - 2 + Z * S⁻¹ = ((-(‖S - Z‖ ^ 2 + (1 - ‖Z‖ ^ 2)) : ℝ) : ℂ) := by
    have hre : S * starRingEnd ℂ Z + Z * S⁻¹ = ((2 * (S * starRingEnd ℂ Z).re : ℝ) : ℂ) := by
      rw [hconj]
      have hconj_eq : Z * starRingEnd ℂ S = starRingEnd ℂ (S * starRingEnd ℂ Z) := by
        simp [map_mul, mul_comm]
      rw [hconj_eq, Complex.add_conj]
    have hnsq : ‖S - Z‖ ^ 2 = 1 + ‖Z‖ ^ 2 - 2 * (S * starRingEnd ℂ Z).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hS_norm, one_pow]
    calc
      S * starRingEnd ℂ Z - 2 + Z * S⁻¹ = (S * starRingEnd ℂ Z + Z * S⁻¹) - 2 := by ring
      _ = ((2 * (S * starRingEnd ℂ Z).re - 2 : ℝ) : ℂ) := by rw [hre]; push_cast; ring
      _ = ((-(‖S - Z‖ ^ 2 + (1 - ‖Z‖ ^ 2)) : ℝ) : ℂ) := by congr 1; linarith
  have hmul : S * cauchyUnitCircleK S Z =
      ((-(‖S - Z‖ ^ 2 + (1 - ‖Z‖ ^ 2)) : ℝ) : ℂ) / (S - Z) ^ 2 := by
    rw [← hnum_real, cauchyUnitCircleK_def]
    field_simp [hS0, hSZ_ne]
  have hnorm_lhs : ‖S * cauchyUnitCircleK S Z‖ = ‖cauchyUnitCircleK S Z‖ := by
    rw [norm_mul, hS_norm, one_mul]
  have hnonneg : 0 ≤ ‖S - Z‖ ^ 2 + (1 - ‖Z‖ ^ 2) := by
    have h1 : 0 ≤ 1 - ‖Z‖ ^ 2 := by nlinarith [norm_nonneg Z]
    positivity
  rw [← hnorm_lhs, hmul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hnonneg, norm_pow, poissonKernel_def, sub_zero, sub_zero, hS_norm, one_pow]
  have hSZ_norm : ‖S - Z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hSZ_ne)
  field_simp [hSZ_norm]

/-- For every `Z` in the open unit disk, the `L¹` integral of `‖cauchyUnitCircleK · Z‖` around
the unit circle equals `4π`. -/
theorem integral_norm_cauchyUnitCircleK_eq {Z : ℂ} (hZ : Z ∈ Metric.ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖cauchyUnitCircleK (circleMap 0 1 θ) Z‖ = 4 * Real.pi := by
  have hcongr :
      (fun θ : ℝ ↦ ‖cauchyUnitCircleK (circleMap 0 1 θ) Z‖) =
        fun θ : ℝ ↦ 1 + poissonKernel 0 Z (circleMap 0 1 θ) := by
    ext θ
    exact norm_cauchyUnitCircleK_eq (circleMap_mem_sphere 0 zero_le_one θ)
      (Metric.ball_subset_closedBall hZ) (circleMap_ne_mem_ball hZ θ)
  have hZ_abs : Z ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
  have hZ_not : Z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| :=
    Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ_abs
  have hK_int : CircleIntegrable (poissonKernel 0 Z) 0 1 :=
    (TauCeti.continuousOn_poissonKernel hZ_not).circleIntegrable'
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hK_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have havg := TauCeti.circleAverage_poissonKernel hZ_abs
  rw [Real.circleAverage_def, smul_eq_mul] at havg
  have hK_val : ∫ θ in (0 : ℝ)..2 * Real.pi, poissonKernel 0 Z (circleMap 0 1 θ) = 2 * Real.pi := by
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, poissonKernel 0 Z (circleMap 0 1 θ)
          = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, poissonKernel 0 Z (circleMap 0 1 θ)) := by
            field_simp [hpi]
      _ = 2 * Real.pi := by rw [havg, mul_one]
  rw [hK_val]
  ring

end CancellationKernel

end Papers.arxiv_2504_17351
