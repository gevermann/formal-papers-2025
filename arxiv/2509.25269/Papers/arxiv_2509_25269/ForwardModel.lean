module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Welker, Lorenz Kuger, Tim Roith,
   Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, "Position-Blind Ptychography:
   Viability of image reconstruction via data-driven variational inference", arXiv:2509.25269
   (v1), https://arxiv.org/abs/2509.25269v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Position-Blind Ptychography: Forward Model and Background

Formalization of the physical transmission model, scan position geometry, padding and cropping
operators, Fourier-domain subpixel shift operator, complex wavefront propagator, and intensity
forward operator in Lean under standard Lean axioms.

## Main declarations

* `refractiveIndex`, `transmissionVal`, `unitTransmissionVal`, `transmissionGrid`,
  `norm_transmissionVal`, `norm_unitTransmissionVal_eq_one_iff`,
  `norm_unitTransmissionVal_le_one_of_nonneg`, `norm_unitTransmissionVal_phaseOnly_sub_linear_le`:
  complex refractive index, object transmission function, exponential attenuation law,
  non-absorbing characterization, passive attenuation bound, and weak-phase linear error bound.
* `shiftDomain`, `convex_shiftDomain`, `isCompact_shiftDomain`, `defaultProbe`,
  `defaultProbe_nonconst`, `defaultNoiseStd`, `defaultNoiseStd_pos`: convex compact scan position
  domain, a concrete non-constant $8 \times 8$ complex benchmark probe, and the benchmark
  Gaussian noise standard deviation.
* `padImage`, `padImage_center`, `padImage_vacuum_of_lt_left`, `padImage_vacuum_of_le_right`,
  `padImage_affine`, `frobNormSq_padImage`, `cropImage`, `cropImage_linear`,
  `frobNormSq_cropImage_le`, `fourierShiftPhase`, `dft2D`, `idft2D`, `idft2D_dft2D`,
  `dft2D_idft2D`, `freqShiftSpec`, `shiftOp`, `shiftOp_add_period`, `shiftOp_int_eq`,
  `crop_shiftOp_int_captures_object_and_quarter_overlap`: vacuum padding, cropping, 2D unitary
  DFT/IDFT, Fourier phase-ramp shift operator, periodicity, exact integer-shift circular
  translation, and exact 25% overlap on double-sized probes.
* `wavefrontProp`, `forwardOp`, `fullForwardOp`, `sum_forwardOp_eq_sum_normSq_mul`,
  `forwardOp_add_period`, `contDiff_forwardOp_joint`, `contDiff_forwardOp_pos`,
  `contDiff_forwardOp_img`, `differentiableAt_forwardOp_of_wavefrontProp_zero`: complex exit-wave
  propagator, squared-modulus intensity forward operator, Parseval energy identity, unconditional
  periodicity for arbitrary positive dimensions, and global $C^\infty$ real differentiability in
  `(r, x)` verified on a non-constant $2 \times 2$ object and $4 \times 4$ probe.
* `roundPos`, `roundPos_mem_bounds`, `roundedForwardOp`,
  `crop_shiftOp_roundPos_captures_object_and_quarter_overlap`, `circularAperture`,
  `blockPhaseMask`, `blockMaskedAperture`, `probeFromAperture`, `sum_norm_sq_probeFromAperture`:
  nearest-integer scan-position rounding (`4experiments.tex` L19), centered circular aperture,
  blockwise aperture phase mask (`4experiments.tex` eq. (4.1)), and focal-plane probe propagation.

## Source correspondence

Formalizes Section 2 (`sections/2background.tex`) and Section 4.1 (`sections/4experiments.tex`)
of `arXiv:2509.25269v1`:
* Complex object transmission model: `refractiveIndex`,
  `transmissionVal`, `unitTransmissionVal`, `transmissionGrid`, and magnitude/weak-phase bounds.
* Scan position domain and standing assumptions
  (`\label{ass:knownprobe}`--`\label{ass:probe-centered-on-object}`): `shiftDomain`,
  `convex_shiftDomain`, `isCompact_shiftDomain`, `defaultProbe`, `defaultNoiseStd`.
* Padding, cropping, and Fourier shift operator:
  `padImage`, `cropImage`, `fourierShiftPhase`, `dft2D`, `idft2D`, `freqShiftSpec`, `shiftOp`,
  and periodicity/integer-shift/overlap theorems.
* Wavefront propagator and intensity forward model: `wavefrontProp`, `forwardOp`, `fullForwardOp`,
  Parseval identity, unconditional periodicity, and `ContDiff ℝ ⊤` regularity.
* Rounded forward evaluation and structured probes (`4experiments.tex`, L19, L22--28):
  `roundPos`, `roundedForwardOp`, `circularAperture`, `blockPhaseMask`, `blockMaskedAperture`,
  `probeFromAperture`.

## Formalization Notes

* `sections/2background.tex` (L114, L179) describes `forwardOp` as only sub-differentiable due to
  `|\cdot|`, whereas the squared-modulus intensity `|\mathcal{P}(r, x)|^2` eliminates the
  modulus singularity at zero and is globally `ContDiff ℝ ⊤` jointly in `(r, x)`
  (`contDiff_forwardOp_joint`, `contDiff_forwardOp_pos`, `contDiff_forwardOp_img`,
  `differentiableAt_forwardOp_of_wavefrontProp_zero`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2509_25269

/-! ### Complex Object Transmission Function -/

section Transmission

/-- Complex refractive index $n = 1 - \delta + \mathrm{i}\beta$ with phase decrement $\delta$
and absorption index $\beta$. -/
def refractiveIndex (δ β : ℝ) : ℂ := ⟨1 - δ, β⟩

theorem refractiveIndex_def (δ β : ℝ) : refractiveIndex δ β = ⟨1 - δ, β⟩ := by rfl

@[simp, grind =] theorem refractiveIndex_re (δ β : ℝ) :
    (refractiveIndex δ β).re = 1 - δ := by rfl

@[simp, grind =] theorem refractiveIndex_im (δ β : ℝ) :
    (refractiveIndex δ β).im = β := by rfl

/-- Complex object transmission value $\exp(\mathrm{i} k t (n - 1))$ at wavenumber $k$ and
sample thickness $t$. -/
noncomputable def transmissionVal (k t δ β : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k * t : ℝ) : ℂ) * (refractiveIndex δ β - 1))

theorem transmissionVal_def (k t δ β : ℝ) :
    transmissionVal k t δ β =
      Complex.exp (Complex.I * ((k * t : ℝ) : ℂ) * (refractiveIndex δ β - 1)) := by rfl

/-- Unit-wavenumber, unit-thickness ($k = 1, t = 1$) complex transmission value. -/
noncomputable def unitTransmissionVal (δ β : ℝ) : ℂ := transmissionVal 1 1 δ β

theorem unitTransmissionVal_def (δ β : ℝ) :
    unitTransmissionVal δ β = transmissionVal 1 1 δ β := by rfl

/-- Pixelwise 2D complex transmission grid generated by phase-shift grid $\delta$ and absorption
grid $\beta$ at wavenumber $k$ and thickness $t$. -/
noncomputable def transmissionGrid {H W : ℕ} (k t : ℝ)
    (δ β : Matrix (Fin H) (Fin W) ℝ) : Matrix (Fin H) (Fin W) ℂ :=
  Matrix.of fun h w ↦ transmissionVal k t (δ h w) (β h w)

theorem transmissionGrid_def {H W : ℕ} (k t : ℝ) (δ β : Matrix (Fin H) (Fin W) ℝ) :
    transmissionGrid k t δ β = Matrix.of fun h w ↦ transmissionVal k t (δ h w) (β h w) := by
  rfl

@[simp, grind =] theorem transmissionGrid_apply {H W : ℕ} (k t : ℝ)
    (δ β : Matrix (Fin H) (Fin W) ℝ) (h : Fin H) (w : Fin W) :
    transmissionGrid k t δ β h w = transmissionVal k t (δ h w) (β h w) := by rfl

/-- Exact polar magnitude of the complex transmission value:
$\|\exp(\mathrm{i}kt(-\delta + \mathrm{i}\beta))\| = \exp(-k t \beta)$. -/
theorem norm_transmissionVal (k t δ β : ℝ) :
    ‖transmissionVal k t δ β‖ = Real.exp (-k * t * β) := by
  rw [transmissionVal_def, Complex.norm_exp]
  congr 1
  simp [refractiveIndex]

/-- A unit-parameter object pixel is unimodular ($\|x\| = 1$, pure phase) if and only if
absorption vanishes ($\beta = 0$). -/
theorem norm_unitTransmissionVal_eq_one_iff (δ β : ℝ) :
    ‖unitTransmissionVal δ β‖ = 1 ↔ β = 0 := by
  rw [unitTransmissionVal_def, norm_transmissionVal, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- Passive medium attenuation bound: non-negative absorption ($\beta \ge 0$) ensures
$\|\exp(\mathrm{i}(-\delta + \mathrm{i}\beta))\| \le 1$. -/
theorem norm_unitTransmissionVal_le_one_of_nonneg (δ β : ℝ) (hβ : 0 ≤ β) :
    ‖unitTransmissionVal δ β‖ ≤ 1 := by
  rw [unitTransmissionVal_def, norm_transmissionVal, Real.exp_le_one_iff]
  linarith

private lemma phaseOnly_err_sq_le_nonneg (u : ℝ) (hu : 0 ≤ u) :
    (1 - Real.cos u) ^ 2 + (u - Real.sin u) ^ 2 ≤ (u ^ 2 / 2) ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ (s ^ 2 / 2) ^ 2 - ((1 - Real.cos s) ^ 2 + (s - Real.sin s) ^ 2)
  have hh_deriv : ∀ s : ℝ,
      HasDerivAt h (2 * s * (s ^ 2 / 2 - (1 - Real.cos s))) s := fun s ↦ by
    have h1 := ((hasDerivAt_pow 2 s).div_const 2).pow 2
    have h2 := ((Real.hasDerivAt_cos s).const_sub 1).pow 2
    have h3 := ((hasDerivAt_id s).fun_sub (Real.hasDerivAt_sin s)).pow 2
    refine (h1.fun_sub (h2.fun_add h3)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]
    ring
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        simp only [interior_Ici, Set.mem_Ioi] at hs
        have hcos : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos (x := s)
        rw [(hh_deriv s).deriv]
        exact mul_nonneg (by linarith) (by linarith))
  have hh0 : h 0 ≤ h u := hh_mono (by simp) hu hu
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.cos_zero, sub_self, Real.sin_zero, add_zero] at hh0
  linarith

/-- Weak-phase linear approximation error bound: for a non-absorbing ($\beta = 0$) object pixel,
$\|\exp(-\mathrm{i}\delta) - (1 - \mathrm{i}\delta)\| \le \delta^2 / 2$. -/
theorem norm_unitTransmissionVal_phaseOnly_sub_linear_le (δ : ℝ) :
    ‖unitTransmissionVal δ 0 - (1 - Complex.I * (δ : ℂ))‖ ≤ δ ^ 2 / 2 := by
  have hsub : refractiveIndex δ 0 - 1 = (-(δ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hexp : unitTransmissionVal δ 0 = Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
    rw [unitTransmissionVal_def, transmissionVal_def, hsub]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  set z : ℂ := (Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * Complex.I -
    (1 - Complex.I * (δ : ℂ))
  have hre : z.re = Real.cos δ - 1 := by
    simp only [z, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Real.cos_neg]
    ring
  have him : z.im = δ - Real.sin δ := by
    simp only [z, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Real.sin_neg]
    ring
  have hsq : ‖z‖ ^ 2 ≤ (δ ^ 2 / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcalc : (Real.cos δ - 1) * (Real.cos δ - 1) + (δ - Real.sin δ) * (δ - Real.sin δ) =
        (1 - Real.cos δ) ^ 2 + (δ - Real.sin δ) ^ 2 := by ring
    rw [hcalc]
    rcases le_total 0 δ with hδ | hδ
    · exact phaseOnly_err_sq_le_nonneg δ hδ
    · have h := phaseOnly_err_sq_le_nonneg (-δ) (neg_nonneg.mpr hδ)
      have hsym : (1 - Real.cos (-δ)) ^ 2 + (-δ - Real.sin (-δ)) ^ 2 =
          (1 - Real.cos δ) ^ 2 + (δ - Real.sin δ) ^ 2 := by
        rw [Real.cos_neg, Real.sin_neg]
        ring
      have h' : (1 - Real.cos δ) ^ 2 + (δ - Real.sin δ) ^ 2 ≤ ((-δ) ^ 2 / 2) ^ 2 :=
        hsym ▸ h
      simpa [neg_sq] using h'
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end Transmission

/-! ### Scan Position Domain and Benchmark Probe -/

section DomainAndProbe

/-- Admissible scan position rectangle $[0, H] \times [0, W] \subseteq \mathbb{R}^2$
ensuring the probe center lies on the object array. -/
def shiftDomain (H W : ℕ) : Set (ℝ × ℝ) :=
  { r | 0 ≤ r.1 ∧ r.1 ≤ (H : ℝ) ∧ 0 ≤ r.2 ∧ r.2 ≤ (W : ℝ) }

theorem shiftDomain_def (H W : ℕ) :
    shiftDomain H W = { r | 0 ≤ r.1 ∧ r.1 ≤ (H : ℝ) ∧ 0 ≤ r.2 ∧ r.2 ≤ (W : ℝ) } := by rfl

@[simp, grind =] theorem mem_shiftDomain_iff (H W : ℕ) (r : ℝ × ℝ) :
    r ∈ shiftDomain H W ↔ 0 ≤ r.1 ∧ r.1 ≤ (H : ℝ) ∧ 0 ≤ r.2 ∧ r.2 ≤ (W : ℝ) := by rfl

private lemma shiftDomain_eq_prod_Icc (H W : ℕ) :
    shiftDomain H W = Set.Icc (0 : ℝ) (H : ℝ) ×ˢ Set.Icc (0 : ℝ) (W : ℝ) := by
  ext r
  simp only [Set.mem_prod, Set.mem_Icc, mem_shiftDomain_iff]
  tauto

/-- The scan position domain `shiftDomain H W` is convex. -/
theorem convex_shiftDomain (H W : ℕ) : Convex ℝ (shiftDomain H W) := by
  rw [shiftDomain_eq_prod_Icc]
  exact (convex_Icc (0 : ℝ) (H : ℝ)).prod (convex_Icc (0 : ℝ) (W : ℝ))

/-- The scan position domain `shiftDomain H W` is compact. -/
theorem isCompact_shiftDomain (H W : ℕ) : IsCompact (shiftDomain H W) := by
  rw [shiftDomain_eq_prod_Icc]
  exact isCompact_Icc.prod isCompact_Icc

/-- Concrete non-constant complex benchmark probe of size $8 \times 8$ (for $4 \times 4$ objects),
modeling spatially varying complex illumination. -/
noncomputable def defaultProbe : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun h w ↦ ⟨((h.val : ℝ) + 1) / 8, ((w.val : ℝ) - 3) / 8⟩

theorem defaultProbe_def :
    defaultProbe = Matrix.of fun h w ↦ ⟨((h.val : ℝ) + 1) / 8, ((w.val : ℝ) - 3) / 8⟩ := by rfl

@[simp, grind =] theorem defaultProbe_apply (h w : Fin 8) :
    defaultProbe h w = ⟨((h.val : ℝ) + 1) / 8, ((w.val : ℝ) - 3) / 8⟩ := by rfl

/-- Witness that `defaultProbe` is spatially non-constant. -/
theorem defaultProbe_nonconst : defaultProbe 0 0 ≠ defaultProbe 1 2 := by
  intro h
  have him := congrArg Complex.im h
  norm_num [defaultProbe_apply] at him

/-- Default Gaussian noise standard deviation $\sigma_\varepsilon = 0.005 = 1/200$ from Section 5.
-/
noncomputable def defaultNoiseStd : ℝ := 1 / 200

theorem defaultNoiseStd_pos : 0 < defaultNoiseStd := by norm_num [defaultNoiseStd]

end DomainAndProbe

/-! ### Padding, Cropping, Fourier Phase Shift, and DFT Shift Operator -/

section ShiftOperator

/-- Centered vacuum padding of an $H \times W$ complex transmission image by margins $(h_p, w_p)$
to size $(H + 2 h_p) \times (W + 2 w_p)$, filling exterior pixels with free-space transmission
$1 + 0\mathrm{i}$. -/
def padImage {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ) :
    Matrix (Fin (H + 2 * hp)) (Fin (W + 2 * wp)) ℂ :=
  Matrix.of fun i j ↦
    if h : hp ≤ i.val ∧ i.val < H + hp ∧ wp ≤ j.val ∧ j.val < W + wp then
      x ⟨i.val - hp, by omega⟩ ⟨j.val - wp, by omega⟩
    else 1

theorem padImage_def {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ) :
    padImage hp wp x = Matrix.of fun i j ↦
      if h : hp ≤ i.val ∧ i.val < H + hp ∧ wp ≤ j.val ∧ j.val < W + wp then
        x ⟨i.val - hp, by omega⟩ ⟨j.val - wp, by omega⟩
      else 1 := by rfl

@[simp, grind =] theorem padImage_apply {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ)
    (i : Fin (H + 2 * hp)) (j : Fin (W + 2 * wp)) :
    padImage hp wp x i j =
      if h : hp ≤ i.val ∧ i.val < H + hp ∧ wp ≤ j.val ∧ j.val < W + wp then
        x ⟨i.val - hp, by omega⟩ ⟨j.val - wp, by omega⟩
      else 1 := by rfl

/-- Interior pixels of `padImage hp wp x` recover the unpadded object `x`. -/
theorem padImage_center {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ)
    (h : Fin H) (w : Fin W) :
    padImage hp wp x ⟨hp + h.val, by omega⟩ ⟨wp + w.val, by omega⟩ = x h w := by
  rw [padImage_apply]
  split_ifs with hcond
  · congr 1 <;> ext <;> dsimp only <;> omega
  · dsimp only at hcond
    omega

/-- Left/top margin pixels of `padImage hp wp x` take the free-space value $1$. -/
theorem padImage_vacuum_of_lt_left {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ)
    {i : Fin (H + 2 * hp)} {j : Fin (W + 2 * wp)} (hlt : i.val < hp ∨ j.val < wp) :
    padImage hp wp x i j = 1 := by
  rw [padImage_apply]
  split_ifs with hcond
  · omega
  · rfl

/-- Right/bottom margin pixels of `padImage hp wp x` take the free-space value $1$. -/
theorem padImage_vacuum_of_le_right {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ)
    {i : Fin (H + 2 * hp)} {j : Fin (W + 2 * wp)} (hle : H + hp ≤ i.val ∨ W + wp ≤ j.val) :
    padImage hp wp x i j = 1 := by
  rw [padImage_apply]
  split_ifs with hcond
  · omega
  · rfl

/-- Vacuum padding preserves real affine combinations because $(1 - t) \cdot 1 + t \cdot 1 = 1$. -/
theorem padImage_affine {H W : ℕ} (hp wp : ℕ) (t : ℝ) (x y : Matrix (Fin H) (Fin W) ℂ) :
    padImage hp wp ((1 - t) • x + t • y) =
      (1 - t) • padImage hp wp x + t • padImage hp wp y := by
  ext i j
  simp only [padImage_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  split_ifs
  · rfl
  · push_cast
    ring

private lemma card_rect_filter (Nr Nc r₀ c₀ H W : ℕ) (hR : r₀ + H ≤ Nr) (hC : c₀ + W ≤ Nc) :
    (Finset.univ.filter fun p : Fin Nr × Fin Nc ↦
      r₀ ≤ p.1.val ∧ p.1.val < r₀ + H ∧ c₀ ≤ p.2.val ∧ p.2.val < c₀ + W).card = H * W := by
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin H × Fin W)))
    (fun p hp ↦
      (⟨p.1.val - r₀, by
        obtain ⟨hr₁, hr₂, _, _⟩ := (Finset.mem_filter.mp hp).2
        omega⟩,
      ⟨p.2.val - c₀, by
        obtain ⟨_, _, hc₁, hc₂⟩ := (Finset.mem_filter.mp hp).2
        omega⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      obtain ⟨h1a, _, h1c, _⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨h2a, _, h2c, _⟩ := (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> omega)
    (fun q _ ↦ ⟨(⟨r₀ + q.1.val, by have := q.1.isLt; omega⟩,
        ⟨c₀ + q.2.val, by have := q.2.isLt; omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only
        have hq1 := q.1.isLt
        have hq2 := q.2.isLt
        exact ⟨Nat.le_add_right _ _, by omega, Nat.le_add_right _ _, by omega⟩⟩,
      by ext <;> exact Nat.add_sub_cancel_left _ _⟩)).trans (by simp)

/-- Frobenius norm-square identity for `padImage`: object energy plus unit-norm vacuum border
pixel count. -/
theorem frobNormSq_padImage {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ) :
    ∑ i : Fin (H + 2 * hp), ∑ j : Fin (W + 2 * wp), ‖padImage hp wp x i j‖ ^ 2 =
      (∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2) +
        (((H + 2 * hp) * (W + 2 * wp) - H * W : ℕ) : ℝ) := by
  classical
  let P := Fin (H + 2 * hp) × Fin (W + 2 * wp)
  let inBox : P → Prop := fun p ↦
    hp ≤ p.1.val ∧ p.1.val < H + hp ∧ wp ≤ p.2.val ∧ p.2.val < W + wp
  let S : Finset P := Finset.univ.filter inBox
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_add_sum_compl S]
  have hS_sum : ∑ p ∈ S, ‖padImage hp wp x p.1 p.2‖ ^ 2 =
      ∑ q : Fin H × Fin W, ‖x q.1 q.2‖ ^ 2 := by
    refine Finset.sum_bij
      (fun p hp_mem ↦
        (⟨p.1.val - hp, by
          have hmem := (Finset.mem_filter.mp hp_mem).2
          dsimp only [inBox] at hmem
          omega⟩,
         ⟨p.2.val - wp, by
          have hmem := (Finset.mem_filter.mp hp_mem).2
          dsimp only [inBox] at hmem
          omega⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        dsimp only [inBox] at h1 h2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        ext <;> omega)
      (fun q _ ↦ ⟨(⟨hp + q.1.val, by have := q.1.isLt; omega⟩,
          ⟨wp + q.2.val, by have := q.2.isLt; omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [inBox]
          exact ⟨Nat.le_add_right _ _, by omega, Nat.le_add_right _ _, by omega⟩⟩,
        by ext <;> dsimp only <;> omega⟩)
      (fun p hp_mem ↦ by
        have hbox : inBox p := (Finset.mem_filter.mp hp_mem).2
        dsimp only [inBox] at hbox
        have hp_eq : p = (⟨hp + (p.1.val - hp), by omega⟩, ⟨wp + (p.2.val - wp), by omega⟩) := by
          ext <;> dsimp only <;> omega
        have hpad : padImage hp wp x p.1 p.2 =
            x ⟨p.1.val - hp, by omega⟩ ⟨p.2.val - wp, by omega⟩ := by
          conv_lhs => rw [hp_eq]
          exact padImage_center hp wp x ⟨p.1.val - hp, by omega⟩ ⟨p.2.val - wp, by omega⟩
        rw [hpad])
  have hS_card : S.card = H * W := by
    have hfilt : S = Finset.univ.filter fun p : Fin (H + 2 * hp) × Fin (W + 2 * wp) ↦
        hp ≤ p.1.val ∧ p.1.val < hp + H ∧ wp ≤ p.2.val ∧ p.2.val < wp + W :=
      Finset.filter_congr fun p _ ↦ by dsimp only [inBox]; omega
    rw [hfilt]
    exact card_rect_filter (H + 2 * hp) (W + 2 * wp) hp wp H W (by omega) (by omega)
  have hSc_sum : ∑ p ∈ Sᶜ, ‖padImage hp wp x p.1 p.2‖ ^ 2 =
      (((H + 2 * hp) * (W + 2 * wp) - H * W : ℕ) : ℝ) := by
    have hterm : ∀ p ∈ Sᶜ, ‖padImage hp wp x p.1 p.2‖ ^ 2 = (1 : ℝ) := fun p hp_mem ↦ by
      have hnot : ¬ inBox p := by simpa [S] using hp_mem
      rw [padImage_apply]
      split_ifs with hcond
      · exact absurd hcond hnot
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot : S.card + Sᶜ.card = (H + 2 * hp) * (W + 2 * wp) := by
      simp [P, Fintype.card_prod, Fintype.card_fin]
    congr 1
    omega
  rw [hS_sum, hSc_sum]

/-- Top-left cropping operator extracting the $H_p \times W_p$ probe window from an
$(H + H_p) \times (W + W_p)$ complex grid. -/
def cropImage {H W Hp Wp : ℕ} (z : Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ) :
    Matrix (Fin Hp) (Fin Wp) ℂ :=
  Matrix.of fun h w ↦
    z (Fin.castLE (Nat.le_add_left Hp H) h) (Fin.castLE (Nat.le_add_left Wp W) w)

theorem cropImage_def {H W Hp Wp : ℕ} (z : Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ) :
    cropImage z = Matrix.of fun h w ↦
      z (Fin.castLE (Nat.le_add_left Hp H) h) (Fin.castLE (Nat.le_add_left Wp W) w) := by rfl

@[simp, grind =] theorem cropImage_apply {H W Hp Wp : ℕ}
    (z : Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ) (h : Fin Hp) (w : Fin Wp) :
    cropImage z h w =
      z (Fin.castLE (Nat.le_add_left Hp H) h) (Fin.castLE (Nat.le_add_left Wp W) w) := by rfl

/-- `cropImage` bundled as a $\mathbb{C}$-linear map. -/
def cropImage_linear (H W Hp Wp : ℕ) :
    Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ →ₗ[ℂ] Matrix (Fin Hp) (Fin Wp) ℂ where
  toFun := cropImage
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cropping does not increase the squared Frobenius norm. -/
theorem frobNormSq_cropImage_le {H W Hp Wp : ℕ}
    (z : Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ) :
    ∑ h : Fin Hp, ∑ w : Fin Wp, ‖cropImage z h w‖ ^ 2 ≤
      ∑ i : Fin (H + Hp), ∑ j : Fin (W + Wp), ‖z i j‖ ^ 2 := by
  classical
  let P := Fin (H + Hp) × Fin (W + Wp)
  let S : Finset P := Finset.univ.filter fun p ↦ p.1.val < Hp ∧ p.2.val < Wp
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hS : ∑ q : Fin Hp × Fin Wp, ‖cropImage z q.1 q.2‖ ^ 2 = ∑ p ∈ S, ‖z p.1 p.2‖ ^ 2 := by
    refine Finset.sum_bij
      (fun (q : Fin Hp × Fin Wp) (_ : q ∈ Finset.univ) ↦
        (Fin.castLE (Nat.le_add_left Hp H) q.1, Fin.castLE (Nat.le_add_left Wp W) q.2))
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.isLt, q.2.isLt⟩)
      (fun q₁ _ q₂ _ h ↦ by
        have h1 := congrArg (fun p ↦ p.1.val) h
        have h2 := congrArg (fun p ↦ p.2.val) h
        ext <;> assumption)
      (fun p hp_mem ↦ ?_)
      (fun q _ ↦ rfl)
    have hlt := (Finset.mem_filter.mp hp_mem).2
    refine ⟨(⟨p.1.val, hlt.1⟩, ⟨p.2.val, hlt.2⟩), Finset.mem_univ _, ?_⟩
    ext <;> rfl
  rw [hS]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Fourier-space phase ramp
$\Upsilon(r, h, w) = r_1 (2\pi h / N_h - \pi) + r_2 (2\pi w / N_w - \pi)$
for continuous real-space scan position $r = (r_1, r_2) \in \mathbb{R}^2$. -/
noncomputable def fourierShiftPhase (Nh Nw : ℕ) (r : ℝ × ℝ) (h : Fin Nh) (w : Fin Nw) : ℝ :=
  r.1 * (2 * Real.pi * (h.val : ℝ) / (Nh : ℝ) - Real.pi) +
    r.2 * (2 * Real.pi * (w.val : ℝ) / (Nw : ℝ) - Real.pi)

theorem fourierShiftPhase_def (Nh Nw : ℕ) (r : ℝ × ℝ) (h : Fin Nh) (w : Fin Nw) :
    fourierShiftPhase Nh Nw r h w =
      r.1 * (2 * Real.pi * (h.val : ℝ) / (Nh : ℝ) - Real.pi) +
        r.2 * (2 * Real.pi * (w.val : ℝ) / (Nw : ℝ) - Real.pi) := by rfl

/-- 2D unitary Discrete Fourier Transform on $N_h \times N_w$ complex matrices via
`Matrix.unitaryDFT2D`. -/
noncomputable def dft2D {Nh Nw : ℕ} (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    Matrix (Fin Nh) (Fin Nw) ℂ :=
  Matrix.of fun k₁ k₂ ↦ (Matrix.unitaryDFT2D Nh Nw *ᵥ Function.uncurry z) (k₁, k₂)

theorem dft2D_def {Nh Nw : ℕ} (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    dft2D z = Matrix.of fun k₁ k₂ ↦
      (Matrix.unitaryDFT2D Nh Nw *ᵥ Function.uncurry z) (k₁, k₂) := by rfl

/-- 2D inverse unitary Discrete Fourier Transform on $N_h \times N_w$ complex spectra via
`(Matrix.unitaryDFT2D Nh Nw)ᴴ`. -/
noncomputable def idft2D {Nh Nw : ℕ} (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    Matrix (Fin Nh) (Fin Nw) ℂ :=
  Matrix.of fun h₁ h₂ ↦ ((Matrix.unitaryDFT2D Nh Nw)ᴴ *ᵥ Function.uncurry spec) (h₁, h₂)

theorem idft2D_def {Nh Nw : ℕ} (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    idft2D spec = Matrix.of fun h₁ h₂ ↦
      ((Matrix.unitaryDFT2D Nh Nw)ᴴ *ᵥ Function.uncurry spec) (h₁, h₂) := by rfl

private lemma uncurry_dft2D {Nh Nw : ℕ} (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    Function.uncurry (dft2D z) = Matrix.unitaryDFT2D Nh Nw *ᵥ Function.uncurry z := by
  ext ⟨k₁, k₂⟩
  rfl

private lemma uncurry_idft2D {Nh Nw : ℕ} (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    Function.uncurry (idft2D spec) = (Matrix.unitaryDFT2D Nh Nw)ᴴ *ᵥ Function.uncurry spec := by
  ext ⟨h₁, h₂⟩
  rfl

/-- Left inversion: `idft2D (dft2D z) = z` for positive grid dimensions. -/
theorem idft2D_dft2D {Nh Nw : ℕ} (hNh : 0 < Nh) (hNw : 0 < Nw)
    (z : Matrix (Fin Nh) (Fin Nw) ℂ) : idft2D (dft2D z) = z := by
  have : NeZero Nh := ⟨hNh.ne'⟩
  have : NeZero Nw := ⟨hNw.ne'⟩
  ext h₁ h₂
  change Function.uncurry (idft2D (dft2D z)) (h₁, h₂) = Function.uncurry z (h₁, h₂)
  rw [uncurry_idft2D, uncurry_dft2D, Matrix.unitaryDFT2D_conjTranspose_mulVec_self]

/-- Right inversion: `dft2D (idft2D spec) = spec` for positive grid dimensions. -/
theorem dft2D_idft2D {Nh Nw : ℕ} (hNh : 0 < Nh) (hNw : 0 < Nw)
    (spec : Matrix (Fin Nh) (Fin Nw) ℂ) : dft2D (idft2D spec) = spec := by
  have : NeZero Nh := ⟨hNh.ne'⟩
  have : NeZero Nw := ⟨hNw.ne'⟩
  ext k₁ k₂
  change Function.uncurry (dft2D (idft2D spec)) (k₁, k₂) = Function.uncurry spec (k₁, k₂)
  rw [uncurry_dft2D, uncurry_idft2D, Matrix.unitaryDFT2D_mulVec_conjTranspose_self]

/-- Plancherel/Parseval energy conservation for `dft2D`. -/
theorem sum_norm_sq_dft2D {Nh Nw : ℕ} (hNh : 0 < Nh) (hNw : 0 < Nw)
    (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    ∑ k₁ : Fin Nh, ∑ k₂ : Fin Nw, ‖dft2D z k₁ k₂‖ ^ 2 =
      ∑ h₁ : Fin Nh, ∑ h₂ : Fin Nw, ‖z h₁ h₂‖ ^ 2 := by
  have : NeZero Nh := ⟨hNh.ne'⟩
  have : NeZero Nw := ⟨hNw.ne'⟩
  calc
    ∑ k₁ : Fin Nh, ∑ k₂ : Fin Nw, ‖dft2D z k₁ k₂‖ ^ 2
      = ∑ p : Fin Nh × Fin Nw, ‖(Matrix.unitaryDFT2D Nh Nw *ᵥ Function.uncurry z) p‖ ^ 2 := by
        rw [← Fintype.sum_prod_type']
        exact Finset.sum_congr rfl fun p _ ↦ by rw [dft2D_def, Matrix.of_apply]
    _ = ∑ p : Fin Nh × Fin Nw, ‖Function.uncurry z p‖ ^ 2 :=
        Matrix.sum_norm_sq_unitaryDFT2D_mulVec Nh Nw (Function.uncurry z)
    _ = ∑ h₁ : Fin Nh, ∑ h₂ : Fin Nw, ‖z h₁ h₂‖ ^ 2 :=
        Fintype.sum_prod_type' (fun h₁ h₂ ↦ ‖z h₁ h₂‖ ^ 2)

theorem dft2D_apply {Nh Nw : ℕ} (z : Matrix (Fin Nh) (Fin Nw) ℂ)
    (k₁ : Fin Nh) (k₂ : Fin Nw) :
    dft2D z k₁ k₂ = ∑ j₁ : Fin Nh, ∑ j₂ : Fin Nw,
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
          2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) * z j₁ j₂ := by
  rw [dft2D_def, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
  have hsqrt : (Real.sqrt Nh : ℂ)⁻¹ * (Real.sqrt Nw : ℂ)⁻¹ =
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Nh), Complex.ofReal_mul, mul_inv, mul_comm]
  have hexp : Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑j₁.val / ↑Nh)) *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑j₂.val / ↑Nw)) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑j₁.val / ↑Nh) -
        2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑j₂.val / ↑Nw) := by
    rw [← Complex.exp_add]
    congr 1
  change ((Real.sqrt Nh : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑j₁.val / ↑Nh))) *
    ((Real.sqrt Nw : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑j₂.val / ↑Nw))) * z j₁ j₂ = _
  rw [← hsqrt, ← hexp]
  ring

theorem idft2D_apply {Nh Nw : ℕ} (spec : Matrix (Fin Nh) (Fin Nw) ℂ)
    (h₁ : Fin Nh) (h₂ : Fin Nw) :
    idft2D spec h₁ h₂ = ∑ k₁ : Fin Nh, ∑ k₂ : Fin Nw,
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
          2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) * spec k₁ k₂ := by
  rw [idft2D_def, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply,
    Matrix.unitaryDFT1D_apply]
  have hsqrt : star ((Real.sqrt Nh : ℂ)⁻¹) * star ((Real.sqrt Nw : ℂ)⁻¹) =
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ := by
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Nh), Complex.ofReal_mul, mul_inv, mul_comm]
  have hexp : star (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑h₁.val / ↑Nh))) *
      star (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑h₂.val / ↑Nw))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑h₁.val / ↑Nh +
        2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑h₂.val / ↑Nw) := by
    simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_neg, map_div₀,
      map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    congr 1
    ring
  change star (((Real.sqrt Nh : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₁.val * ↑h₁.val / ↑Nh))) *
    ((Real.sqrt Nw : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k₂.val * ↑h₂.val / ↑Nw)))) * spec k₁ k₂ = _
  simp only [star_mul']
  rw [← hsqrt, ← hexp]
  ring

/-- Fourier-domain phase multiplication $\tilde{S}(r, \hat{z})[h, w] =
\hat{z}[h, w] \cdot \exp(\mathrm{i}\Upsilon(r, h, w))$. -/
noncomputable def freqShiftSpec (Nh Nw : ℕ) (r : ℝ × ℝ)
    (spec : Matrix (Fin Nh) (Fin Nw) ℂ) : Matrix (Fin Nh) (Fin Nw) ℂ :=
  Matrix.of fun h w ↦
    spec h w * Complex.exp (Complex.I * (fourierShiftPhase Nh Nw r h w : ℂ))

theorem freqShiftSpec_def (Nh Nw : ℕ) (r : ℝ × ℝ) (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    freqShiftSpec Nh Nw r spec = Matrix.of fun h w ↦
      spec h w * Complex.exp (Complex.I * (fourierShiftPhase Nh Nw r h w : ℂ)) := by rfl

@[simp, grind =] theorem freqShiftSpec_apply (Nh Nw : ℕ) (r : ℝ × ℝ)
    (spec : Matrix (Fin Nh) (Fin Nw) ℂ) (h : Fin Nh) (w : Fin Nw) :
    freqShiftSpec Nh Nw r spec h w =
      spec h w * Complex.exp (Complex.I * (fourierShiftPhase Nh Nw r h w : ℂ)) := by rfl

/-- Fourier-domain subpixel shift operator on an arbitrary $N_h \times N_w$ complex grid. -/
noncomputable def shiftGrid (Nh Nw : ℕ) (r : ℝ × ℝ)
    (z : Matrix (Fin Nh) (Fin Nw) ℂ) : Matrix (Fin Nh) (Fin Nw) ℂ :=
  idft2D (freqShiftSpec Nh Nw r (dft2D z))

/-- Fourier-domain subpixel shift operator $S(r, x) = \mathrm{DFT}^{-1}(\tilde{S}(r,
\mathrm{DFT}(\textsc{Pad}(x))))$ on padded complex images of size
$(H + 2 h_p) \times (W + 2 w_p)$. -/
noncomputable def shiftOp {H W : ℕ} (hp wp : ℕ) (r : ℝ × ℝ)
    (x : Matrix (Fin H) (Fin W) ℂ) : Matrix (Fin (H + 2 * hp)) (Fin (W + 2 * wp)) ℂ :=
  shiftGrid (H + 2 * hp) (W + 2 * wp) r (padImage hp wp x)

theorem shiftOp_def {H W : ℕ} (hp wp : ℕ) (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    shiftOp hp wp r x =
      idft2D (freqShiftSpec (H + 2 * hp) (W + 2 * wp) r (dft2D (padImage hp wp x))) := by rfl

private lemma dft2D_smul {Nh Nw : ℕ} (c : ℂ) (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    dft2D (c • z) = c • dft2D z := by
  ext k₁ k₂
  simp only [dft2D_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

private lemma idft2D_smul {Nh Nw : ℕ} (c : ℂ) (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    idft2D (c • spec) = c • idft2D spec := by
  ext h₁ h₂
  simp only [idft2D_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  ring

private lemma freqShiftSpec_add_period_phase {Nh Nw : ℕ} (hNh : 0 < Nh) (hNw : 0 < Nw)
    (r : ℝ × ℝ) (a b : ℤ) (spec : Matrix (Fin Nh) (Fin Nw) ℂ) :
    freqShiftSpec Nh Nw (r.1 + a * (Nh : ℝ), r.2 + b * (Nw : ℝ)) spec =
      Complex.exp (-(Real.pi * ((a * (Nh : ℤ) + b * (Nw : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I) •
        freqShiftSpec Nh Nw r spec := by
  have hNh0 : (Nh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNh.ne'
  have hNw0 : (Nw : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNw.ne'
  ext h w
  simp only [freqShiftSpec_apply, Matrix.smul_apply, smul_eq_mul]
  have harg : Complex.I *
      (fourierShiftPhase Nh Nw (r.1 + a * (Nh : ℝ), r.2 + b * (Nw : ℝ)) h w : ℂ) =
      Complex.I * (fourierShiftPhase Nh Nw r h w : ℂ) +
        ((a * (h.val : ℤ) + b * (w.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        (-(Real.pi * ((a * (Nh : ℤ) + b * (Nw : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I) := by
    simp only [fourierShiftPhase_def]
    push_cast
    field_simp [hNh0, hNw0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

private lemma shiftGrid_add_period_phase {Nh Nw : ℕ} (hNh : 0 < Nh) (hNw : 0 < Nw)
    (r : ℝ × ℝ) (a b : ℤ) (z : Matrix (Fin Nh) (Fin Nw) ℂ) :
    shiftGrid Nh Nw (r.1 + a * (Nh : ℝ), r.2 + b * (Nw : ℝ)) z =
      Complex.exp (-(Real.pi * ((a * (Nh : ℤ) + b * (Nw : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I) •
        shiftGrid Nh Nw r z := by
  rw [shiftGrid, freqShiftSpec_add_period_phase hNh hNw, idft2D_smul, ← shiftGrid]

/-- Periodicity of `shiftOp` under integer-multiple grid shifts when the padded dimensions
$H + 2 h_p$ and $W + 2 w_p$ are both even. -/
theorem shiftOp_add_period {H W : ℕ} (hp wp : ℕ)
    (hH : Even (H + 2 * hp)) (hW : Even (W + 2 * wp))
    (r : ℝ × ℝ) (a b : ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    shiftOp hp wp (r.1 + a * (H + 2 * hp : ℕ), r.2 + b * (W + 2 * wp : ℕ)) x =
      shiftOp hp wp r x := by
  by_cases hHz : H + 2 * hp = 0
  · ext ⟨i, hi⟩; omega
  · by_cases hWz : W + 2 * wp = 0
    · ext _ ⟨j, hj⟩; omega
    · have h1 : 0 < H + 2 * hp := Nat.pos_of_ne_zero hHz
      have h2 : 0 < W + 2 * wp := Nat.pos_of_ne_zero hWz
      rw [shiftOp, shiftGrid_add_period_phase h1 h2]
      obtain ⟨m, hm⟩ := hH
      obtain ⟨n, hn⟩ := hW
      have hexp : Complex.exp (-(Real.pi * ((a * ((H + 2 * hp : ℕ) : ℤ) +
          b * ((W + 2 * wp : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I) = 1 := by
        have hmZ : ((H + 2 * hp : ℕ) : ℤ) = 2 * (m : ℤ) := by
          exact_mod_cast (by omega : H + 2 * hp = 2 * m)
        have hnZ : ((W + 2 * wp : ℕ) : ℤ) = 2 * (n : ℤ) := by
          exact_mod_cast (by omega : W + 2 * wp = 2 * n)
        have harg : -(Real.pi * ((a * ((H + 2 * hp : ℕ) : ℤ) +
            b * ((W + 2 * wp : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I =
            ((-(a * (m : ℤ) + b * (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hmZ, hnZ]
          push_cast
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp, one_smul]
      rfl

private lemma sum_fourier_basis_eq (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow : ∀ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) / (N : ℂ)) = ζ ^ k.val := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * ((N * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      set r : ℤ := m % (N : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
      have hrN : r < (N : ℤ) := Int.emod_lt_of_pos m (by omega)
      have hr_ne : r ≠ 0 := fun h0 ↦ hdvd (Int.dvd_iff_emod_eq_zero.mpr h0)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_lt : (r : ℝ) < (N : ℝ) := by exact_mod_cast hrN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      set θ : ℝ := 2 * Real.pi * (r : ℝ) / (N : ℝ)
      have hθ_pos : 0 < θ := div_pos (mul_pos (by positivity) hr_pos) hN_pos
      have hθ_lt : θ < 2 * Real.pi := by
        rw [div_lt_iff₀ hN_pos]
        exact mul_lt_mul_of_pos_left hr_lt (by positivity)
      have hζ_eq : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp [ζ, θ]
        conv_lhs => rw [← Int.mul_ediv_add_emod m (N : ℤ)]
        have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * (m / (N : ℤ)) + r : ℤ) : ℂ) /
            (N : ℂ) = ((m / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            ((2 * Real.pi * (r : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          field_simp [hN0]
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      have hcos : Real.cos θ = 1 := by
        simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (hζ_eq.symm.trans hζ1)
      have hθ0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθ_lt).mp hcos
      linarith
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζN, sub_self, zero_div]

private lemma exp_neg_pi_mul_int_mul_I (a : ℤ) :
    Complex.exp (-(Real.pi * (a : ℂ) * Complex.I)) = (-1 : ℂ) ^ a := by
  have harg : -(Real.pi * (a : ℂ) * Complex.I) = (a : ℂ) * (-(Real.pi * Complex.I)) := by ring
  rw [harg, Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]

private lemma dvd_add_sub_iff_eq_natMod (N : ℕ) (hN : 0 < N) (h : Fin N) (a : ℤ) (j : Fin N) :
    (N : ℤ) ∣ ((h.val : ℤ) + a - (j.val : ℤ)) ↔
      j = ⟨Int.natMod ((h.val : ℤ) + a) N, Int.natMod_lt hN.ne'⟩ := by
  set j₀ : Fin N := ⟨Int.natMod ((h.val : ℤ) + a) N, Int.natMod_lt hN.ne'⟩
  have hj₀_val : (j₀.val : ℤ) = ((h.val : ℤ) + a) % (N : ℤ) := by
    dsimp [j₀, Int.natMod]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hj_mod : (j.val : ℤ) % (N : ℤ) = (j.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← hj₀_val, hj_mod]
  constructor
  · intro heq
    exact Fin.ext (by exact_mod_cast heq.symm)
  · intro heq
    subst heq
    rfl

private lemma shiftGrid_int_eq (Nh Nw : ℕ) (hNh : 0 < Nh) (hNw : 0 < Nw)
    (a b : ℤ) (z : Matrix (Fin Nh) (Fin Nw) ℂ) (h₁ : Fin Nh) (h₂ : Fin Nw) :
    shiftGrid Nh Nw (a, b) z h₁ h₂ = (-1 : ℂ) ^ (a + b) *
      z ⟨Int.natMod ((h₁.val : ℤ) + a) Nh, Int.natMod_lt hNh.ne'⟩
        ⟨Int.natMod ((h₂.val : ℤ) + b) Nw, Int.natMod_lt hNw.ne'⟩ := by
  have hNh0 : (Nh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNh.ne'
  have hNw0 : (Nw : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNw.ne'
  have hsqrt : (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ = (Nh : ℂ)⁻¹ * (Nw : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Nat.cast_mul, Complex.ofReal_mul, mul_inv]
    simp only [Complex.ofReal_natCast]
  rw [shiftGrid, idft2D_apply]
  simp_rw [freqShiftSpec_apply, dft2D_apply, fourierShiftPhase_def]
  have hterm : ∀ k₁ : Fin Nh, ∀ k₂ : Fin Nw,
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
          2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) *
        ((∑ j₁ : Fin Nh, ∑ j₂ : Fin Nw,
          (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
              2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) * z j₁ j₂) *
          Complex.exp (Complex.I * ((a : ℝ) * (2 * Real.pi * (k₁.val : ℝ) / (Nh : ℝ) - Real.pi) +
            (b : ℝ) * (2 * Real.pi * (k₂.val : ℝ) / (Nw : ℝ) - Real.pi) : ℝ))) =
      ∑ j₁ : Fin Nh, ∑ j₂ : Fin Nw,
        (Nh : ℂ)⁻¹ * (Nw : ℂ)⁻¹ * (-1 : ℂ) ^ (a + b) * z j₁ j₂ *
          (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) *
              (((h₁.val : ℤ) + a - (j₁.val : ℤ) : ℤ) : ℂ) / (Nh : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₂.val : ℂ) *
              (((h₂.val : ℤ) + b - (j₂.val : ℤ) : ℤ) : ℂ) / (Nw : ℂ))) := by
    intro k₁ k₂
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hsign : Complex.exp (-(Real.pi * (a : ℂ) * Complex.I)) *
        Complex.exp (-(Real.pi * (b : ℂ) * Complex.I)) = (-1 : ℂ) ^ (a + b) := by
      rw [exp_neg_pi_mul_int_mul_I, exp_neg_pi_mul_int_mul_I, ← zpow_add₀ (by norm_num)]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
          2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
          2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) *
        Complex.exp (Complex.I * ((a : ℝ) * (2 * Real.pi * (k₁.val : ℝ) / (Nh : ℝ) - Real.pi) +
          (b : ℝ) * (2 * Real.pi * (k₂.val : ℝ) / (Nw : ℝ) - Real.pi) : ℝ)) =
        (Complex.exp (-(Real.pi * (a : ℂ) * Complex.I)) *
          Complex.exp (-(Real.pi * (b : ℂ) * Complex.I))) *
        (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) *
            (((h₁.val : ℤ) + a - (j₁.val : ℤ) : ℤ) : ℂ) / (Nh : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k₂.val : ℂ) *
            (((h₂.val : ℤ) + b - (j₂.val : ℤ) : ℤ) : ℂ) / (Nw : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmul : (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
        (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ * z j₁ j₂ *
        (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
            2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
            2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) *
          Complex.exp (Complex.I * ((a : ℝ) * (2 * Real.pi * (k₁.val : ℝ) / (Nh : ℝ) - Real.pi) +
            (b : ℝ) * (2 * Real.pi * (k₂.val : ℝ) / (Nw : ℝ) - Real.pi) : ℝ))) =
        (Nh : ℂ)⁻¹ * (Nw : ℂ)⁻¹ * (-1 : ℂ) ^ (a + b) * z j₁ j₂ *
          (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) *
              (((h₁.val : ℤ) + a - (j₁.val : ℤ) : ℤ) : ℂ) / (Nh : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₂.val : ℂ) *
              (((h₂.val : ℤ) + b - (j₂.val : ℤ) : ℤ) : ℂ) / (Nw : ℂ))) := by
      rw [hsqrt, hexp, hsign]
      ring
    calc
      (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
            2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) *
          ((Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
              2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) * z j₁ j₂ *
            Complex.exp (Complex.I * ((a : ℝ) * (2 * Real.pi * (k₁.val : ℝ) / (Nh : ℝ) - Real.pi) +
              (b : ℝ) * (2 * Real.pi * (k₂.val : ℝ) / (Nw : ℝ) - Real.pi) : ℝ)))
        = (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ *
            (Real.sqrt ((Nh * Nw : ℕ) : ℝ) : ℂ)⁻¹ * z j₁ j₂ *
            (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (h₁.val : ℂ) / (Nh : ℂ) +
                2 * Real.pi * Complex.I * (k₂.val : ℂ) * (h₂.val : ℂ) / (Nw : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k₁.val : ℂ) * (j₁.val : ℂ) / (Nh : ℂ)) -
                2 * Real.pi * Complex.I * (k₂.val : ℂ) * (j₂.val : ℂ) / (Nw : ℂ)) *
              Complex.exp (Complex.I * ((a : ℝ) *
                (2 * Real.pi * (k₁.val : ℝ) / (Nh : ℝ) - Real.pi) +
                (b : ℝ) * (2 * Real.pi * (k₂.val : ℝ) / (Nw : ℝ) - Real.pi) : ℝ))) := by ring
      _ = _ := hmul
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm]
  set j₁star : Fin Nh := ⟨Int.natMod ((h₁.val : ℤ) + a) Nh, Int.natMod_lt hNh.ne'⟩
  set j₂star : Fin Nw := ⟨Int.natMod ((h₂.val : ℤ) + b) Nw, Int.natMod_lt hNw.ne'⟩
  have hinner : ∀ j₁ : Fin Nh, ∀ j₂ : Fin Nw,
      (∑ k₁ : Fin Nh, ∑ k₂ : Fin Nw,
        (Nh : ℂ)⁻¹ * (Nw : ℂ)⁻¹ * (-1 : ℂ) ^ (a + b) * z j₁ j₂ *
          (Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) *
              (((h₁.val : ℤ) + a - (j₁.val : ℤ) : ℤ) : ℂ) / (Nh : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₂.val : ℂ) *
              (((h₂.val : ℤ) + b - (j₂.val : ℤ) : ℤ) : ℂ) / (Nw : ℂ)))) =
      (if j₁ = j₁star then (1 : ℂ) else 0) * (if j₂ = j₂star then (1 : ℂ) else 0) *
        ((-1 : ℂ) ^ (a + b) * z j₁ j₂) := by
    intro j₁ j₂
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [sum_fourier_basis_eq Nh hNh ((h₁.val : ℤ) + a - (j₁.val : ℤ)),
      sum_fourier_basis_eq Nw hNw ((h₂.val : ℤ) + b - (j₂.val : ℤ)),
      dvd_add_sub_iff_eq_natMod Nh hNh h₁ a j₁, dvd_add_sub_iff_eq_natMod Nw hNw h₂ b j₂]
    split_ifs
    · field_simp [hNh0, hNw0]
    all_goals simp
  simp_rw [hinner]
  simp [j₁star, j₂star]

/-- Exact circular translation formula for `shiftOp` at integer shifts $(a, b) \in \mathbb{Z}^2$,
including the global alternating phase factor $(-1)^{a + b}$. -/
theorem shiftOp_int_eq {H W : ℕ} (hp wp : ℕ)
    (hH : 0 < H + 2 * hp) (hW : 0 < W + 2 * wp)
    (a b : ℤ) (x : Matrix (Fin H) (Fin W) ℂ)
    (h : Fin (H + 2 * hp)) (w : Fin (W + 2 * wp)) :
    shiftOp hp wp (a, b) x h w = (-1 : ℂ) ^ (a + b) *
      padImage hp wp x
        ⟨Int.natMod ((h.val : ℤ) + a) (H + 2 * hp), Int.natMod_lt hH.ne'⟩
        ⟨Int.natMod ((w.val : ℤ) + b) (W + 2 * wp), Int.natMod_lt hW.ne'⟩ :=
  shiftGrid_int_eq (H + 2 * hp) (W + 2 * wp) hH hW a b (padImage hp wp x) h w

private lemma fin_natMod_add_eq {H : ℕ} (hH : 0 < H) (a : ℤ)
    (ha0 : 0 ≤ a) (haH : a ≤ H) (h : Fin H) :
    (⟨Int.natMod (((Fin.castLE (Nat.le_add_left (2 * H) H)
        ⟨H - a.natAbs + h.val, by have := h.isLt; omega⟩).val : ℤ) + a) (H + 2 * H),
        Int.natMod_lt (by omega)⟩ : Fin (H + 2 * H)) =
      ⟨H + h.val, by have := h.isLt; omega⟩ := by
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0
  have ha_le : a.natAbs ≤ H := by omega
  ext
  dsimp only [Int.natMod, Fin.val_castLE]
  have hsum : (((H - a.natAbs + h.val : ℕ) : ℤ) + a) = ((H + h.val : ℕ) : ℤ) := by omega
  rw [hsum, Int.emod_eq_of_lt (by positivity) (by have := h.isLt; omega), Int.toNat_natCast]

/-- Exact object capture and 25% overlap theorem for double-sized probes ($H_p = 2H, W_p = 2W$):
for every integer shift $(a, b) \in [0, H] \times [0, W]$, every object pixel $(h, w)$ appears at
$(H - a + h, W - b + w)$ inside the $H_p \times W_p$ crop window up to $(-1)^{a + b}$, and the
captured object region contains $H \cdot W$ pixels ($4 \cdot (H \cdot W) = H_p \cdot W_p$). -/
theorem crop_shiftOp_int_captures_object_and_quarter_overlap {H W : ℕ}
    (hH : 0 < H) (hW : 0 < W) (a b : ℤ)
    (ha0 : 0 ≤ a) (haH : a ≤ H) (hb0 : 0 ≤ b) (hbW : b ≤ W)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    (∀ (h : Fin H) (w : Fin W),
      cropImage (Hp := 2 * H) (Wp := 2 * W) (shiftOp H W (a, b) x)
        ⟨H - a.natAbs + h.val, by have := h.isLt; omega⟩
        ⟨W - b.natAbs + w.val, by have := w.isLt; omega⟩ =
          (-1 : ℂ) ^ (a + b) * x h w) ∧
    (Finset.univ.filter fun p : Fin (2 * H) × Fin (2 * W) ↦
      (H - a.natAbs ≤ p.1.val ∧ p.1.val < 2 * H - a.natAbs) ∧
      (W - b.natAbs ≤ p.2.val ∧ p.2.val < 2 * W - b.natAbs)).card = H * W ∧
    4 * (H * W) = (2 * H) * (2 * W) := by
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0
  have hb_eq : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb0
  have ha_le : a.natAbs ≤ H := by omega
  have hb_le : b.natAbs ≤ W := by omega
  refine ⟨?_, ?_, by ring⟩
  · intro h w
    rw [cropImage_apply, shiftOp_int_eq (H := H) (W := W) H W (by omega) (by omega),
      fin_natMod_add_eq hH a ha0 haH h, fin_natMod_add_eq hW b hb0 hbW w, padImage_center]
  · have hfilt : (Finset.univ.filter fun p : Fin (2 * H) × Fin (2 * W) ↦
        (H - a.natAbs ≤ p.1.val ∧ p.1.val < 2 * H - a.natAbs) ∧
        (W - b.natAbs ≤ p.2.val ∧ p.2.val < 2 * W - b.natAbs)) =
        Finset.univ.filter fun p : Fin (2 * H) × Fin (2 * W) ↦
          H - a.natAbs ≤ p.1.val ∧ p.1.val < (H - a.natAbs) + H ∧
          W - b.natAbs ≤ p.2.val ∧ p.2.val < (W - b.natAbs) + W := by
      refine Finset.filter_congr fun p _ ↦ by omega
    rw [hfilt]
    exact card_rect_filter (2 * H) (2 * W) (H - a.natAbs) (W - b.natAbs) H W (by omega) (by omega)

end ShiftOperator

/-! ### Complex Wavefront Propagator and Intensity Forward Operator -/

section ForwardOperator

/-- Centered vacuum padding of an $H \times W$ complex object to size $(H + H_p) \times (W + W_p)$
with left margins $(\lfloor H_p / 2 \rfloor, \lfloor W_p / 2 \rfloor)$, coinciding with
`padImage hp wp` whenever $H_p = 2 h_p$ and $W_p = 2 w_p$. -/
def padCenter {H W : ℕ} (Hp Wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ) :
    Matrix (Fin (H + Hp)) (Fin (W + Wp)) ℂ :=
  Matrix.of fun i j ↦
    if h : Hp / 2 ≤ i.val ∧ i.val < H + Hp / 2 ∧ Wp / 2 ≤ j.val ∧ j.val < W + Wp / 2 then
      x ⟨i.val - Hp / 2, by omega⟩ ⟨j.val - Wp / 2, by omega⟩
    else 1

theorem padCenter_two_mul {H W : ℕ} (hp wp : ℕ) (x : Matrix (Fin H) (Fin W) ℂ) :
    padCenter (2 * hp) (2 * wp) x = padImage hp wp x := by
  ext i j
  simp only [padCenter, padImage, Matrix.of_apply, Nat.mul_div_right _ (by omega : 0 < 2)]

/-- Complex far-field wavefront propagator
$\mathcal{P}(r, x) = \mathcal{F}(p \odot \textsc{Crop}(S(r, x)))$. -/
noncomputable def wavefrontProp {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : Matrix (Fin Hp) (Fin Wp) ℂ :=
  dft2D (Matrix.of fun h w ↦
    probe h w * cropImage (shiftGrid (H + Hp) (W + Wp) r (padCenter Hp Wp x)) h w)

theorem wavefrontProp_def {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    wavefrontProp probe r x = dft2D (Matrix.of fun h w ↦
      probe h w * cropImage (shiftGrid (H + Hp) (W + Wp) r (padCenter Hp Wp x)) h w) := by
  rfl

/-- For even probe dimensions $H_p = 2 h_p$ and $W_p = 2 w_p$, `wavefrontProp` reduces
directly to `cropImage (shiftOp hp wp r x)`. -/
theorem wavefrontProp_eq_of_even {H W hp wp : ℕ}
    (probe : Matrix (Fin (2 * hp)) (Fin (2 * wp)) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    wavefrontProp probe r x = dft2D (Matrix.of fun h w ↦
      probe h w * cropImage (Hp := 2 * hp) (Wp := 2 * wp) (shiftOp hp wp r x) h w) := by
  rw [wavefrontProp_def, padCenter_two_mul, ← shiftOp]

/-- Single-measurement intensity forward operator
$\mathcal{A}_k(x) = |\mathcal{P}(r_k, x)|^2 \in \mathbb{R}^{H_p \times W_p}$. -/
noncomputable def forwardOp {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : Matrix (Fin Hp) (Fin Wp) ℝ :=
  Matrix.of fun h w ↦ ‖wavefrontProp probe r x h w‖ ^ 2

theorem forwardOp_def {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    forwardOp probe r x = Matrix.of fun h w ↦ ‖wavefrontProp probe r x h w‖ ^ 2 := by rfl

@[simp, grind =] theorem forwardOp_apply {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin Hp) (w : Fin Wp) :
    forwardOp probe r x h w = ‖wavefrontProp probe r x h w‖ ^ 2 := by rfl

/-- Full $K$-measurement forward operator
$\mathcal{A}(x) = (\mathcal{A}_1(x), \dots, \mathcal{A}_K(x))$. -/
noncomputable def fullForwardOp {H W Hp Wp K : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    Fin K → Matrix (Fin Hp) (Fin Wp) ℝ :=
  fun k ↦ forwardOp probe (rs k) x

theorem fullForwardOp_def {H W Hp Wp K : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    fullForwardOp probe rs x = fun k ↦ forwardOp probe (rs k) x := by rfl

@[simp, grind =] theorem fullForwardOp_apply {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) (k : Fin K) :
    fullForwardOp probe rs x k = forwardOp probe (rs k) x := by rfl

/-- Parseval/Plancherel energy conservation for `forwardOp`: total detector intensity equals
total exit-wave energy $\sum_{h, w} \|p[h, w]\|^2 \|\textsc{Crop}(S(r, x))[h, w]\|^2$. -/
theorem sum_forwardOp_eq_sum_normSq_mul {H W Hp Wp : ℕ} (hHp : 0 < Hp) (hWp : 0 < Wp)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    ∑ h : Fin Hp, ∑ w : Fin Wp, forwardOp probe r x h w =
      ∑ h : Fin Hp, ∑ w : Fin Wp,
        ‖probe h w‖ ^ 2 *
          ‖cropImage (shiftGrid (H + Hp) (W + Wp) r (padCenter Hp Wp x)) h w‖ ^ 2 := by
  simp_rw [forwardOp_apply, wavefrontProp_def]
  rw [sum_norm_sq_dft2D hHp hWp]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.of_apply, norm_mul, mul_pow]

/-- Parseval/Plancherel energy conservation for `forwardOp` with even probe dimensions
$H_p = 2 h_p, W_p = 2 w_p$ expressed directly via `shiftOp hp wp r x`. -/
theorem sum_forwardOp_eq_sum_normSq_mul_even {H W hp wp : ℕ}
    (hhp : 0 < hp) (hwp : 0 < wp)
    (probe : Matrix (Fin (2 * hp)) (Fin (2 * wp)) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    ∑ h : Fin (2 * hp), ∑ w : Fin (2 * wp), forwardOp probe r x h w =
      ∑ h : Fin (2 * hp), ∑ w : Fin (2 * wp),
        ‖probe h w‖ ^ 2 *
          ‖cropImage (Hp := 2 * hp) (Wp := 2 * wp) (shiftOp hp wp r x) h w‖ ^ 2 := by
  rw [sum_forwardOp_eq_sum_normSq_mul (by omega) (by omega), padCenter_two_mul, ← shiftOp]

/-- Unconditional periodicity of `forwardOp` in scan position for arbitrary positive dimensions
(including odd $H + H_p$ or $W + W_p$): shifting $r$ by $(a(H + H_p), b(W + W_p))$ multiplies
$\mathcal{P}(r, x)$ by a unit-modulus global phase, leaving $|\mathcal{P}(r, x)|^2$ invariant. -/
theorem forwardOp_add_period {H W Hp Wp : ℕ} (hH : 0 < H + Hp) (hW : 0 < W + Wp)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (a b : ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    forwardOp probe (r.1 + a * (H + Hp : ℕ), r.2 + b * (W + Wp : ℕ)) x =
      forwardOp probe r x := by
  set c : ℂ := Complex.exp (-(Real.pi * ((a * ((H + Hp : ℕ) : ℤ) +
    b * ((W + Wp : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hcrop_smul : (Matrix.of fun h w ↦
      probe h w * cropImage
        (shiftGrid (H + Hp) (W + Wp) (r.1 + a * (H + Hp : ℕ), r.2 + b * (W + Wp : ℕ))
          (padCenter Hp Wp x)) h w) =
      c • (Matrix.of fun h w ↦
        probe h w * cropImage (shiftGrid (H + Hp) (W + Wp) r (padCenter Hp Wp x)) h w) := by
    rw [shiftGrid_add_period_phase hH hW]
    ext h w
    simp only [Matrix.of_apply, cropImage_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hprop : wavefrontProp probe (r.1 + a * (H + Hp : ℕ), r.2 + b * (W + Wp : ℕ)) x =
      c • wavefrontProp probe r x := by
    rw [wavefrontProp_def, hcrop_smul, dft2D_smul, ← wavefrontProp_def]
  ext h w
  simp only [forwardOp_apply, hprop, Matrix.smul_apply, smul_eq_mul, norm_mul, hc_norm, one_mul]

section JointAndSliceSmoothness

open scoped Matrix.Norms.Frobenius

private def matrixCoordCLM (H W : ℕ) (i : Fin H) (j : Fin W) :
    Matrix (Fin H) (Fin W) ℂ →L[ℝ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := AddMonoidHomClass.continuous_of_bound
    ({ toFun := fun A : Matrix (Fin H) (Fin W) ℂ ↦ A i j
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : Matrix (Fin H) (Fin W) ℂ →+ ℂ)
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa using Matrix.norm_apply_le_frobenius_norm A i j)

private lemma contDiff_normSq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun u ↦ ‖f u‖ ^ 2) := by
  have hre : ContDiff ℝ ⊤ (fun u ↦ (f u).re) := Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ ⊤ (fun u ↦ (f u).im) := Complex.imCLM.contDiff.comp hf
  refine contDiffOn_univ.mp ((contDiffOn_univ.mpr ((hre.mul hre).add (him.mul him))).congr
    fun u _ ↦ ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma contDiff_dft2D_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nh Nw : ℕ} {F : E → Matrix (Fin Nh) (Fin Nw) ℂ}
    (hF : ∀ j₁ j₂, ContDiff ℝ ⊤ (fun u ↦ F u j₁ j₂)) (k₁ : Fin Nh) (k₂ : Fin Nw) :
    ContDiff ℝ ⊤ (fun u ↦ dft2D (F u) k₁ k₂) := by
  simp_rw [dft2D_apply]
  refine ContDiff.sum fun j₁ _ ↦ ContDiff.sum fun j₂ _ ↦ ?_
  exact contDiff_const.mul (hF j₁ j₂)

private lemma contDiff_idft2D_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nh Nw : ℕ} {F : E → Matrix (Fin Nh) (Fin Nw) ℂ}
    (hF : ∀ k₁ k₂, ContDiff ℝ ⊤ (fun u ↦ F u k₁ k₂)) (h₁ : Fin Nh) (h₂ : Fin Nw) :
    ContDiff ℝ ⊤ (fun u ↦ idft2D (F u) h₁ h₂) := by
  simp_rw [idft2D_apply]
  refine ContDiff.sum fun k₁ _ ↦ ContDiff.sum fun k₂ _ ↦ ?_
  exact contDiff_const.mul (hF k₁ k₂)

/-- Joint global real smoothness ($C^\infty$) of `forwardOp` in scan position and complex image
$(r, x) \in \mathbb{R}^2 \times \mathbb{C}^{H \times W}$. -/
theorem contDiff_forwardOp_joint {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (h : Fin Hp) (w : Fin Wp) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
      forwardOp probe p.1 p.2 h w) := by
  simp_rw [forwardOp_apply]
  refine contDiff_normSq_comp ?_
  simp_rw [wavefrontProp_def]
  refine contDiff_dft2D_entry (fun h' w' ↦ ?_) h w
  simp_rw [Matrix.of_apply, cropImage_apply, shiftGrid]
  refine contDiff_const.mul (contDiff_idft2D_entry (fun k₁ k₂ ↦ ?_) _ _)
  simp_rw [freqShiftSpec_apply]
  refine ContDiff.mul ?_ ?_
  · refine contDiff_dft2D_entry (fun i j ↦ ?_) k₁ k₂
    simp_rw [padCenter, Matrix.of_apply]
    split_ifs
    · exact (matrixCoordCLM H W _ _).contDiff.comp contDiff_snd
    · exact contDiff_const
  · have hphase : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ fourierShiftPhase (H + Hp) (W + Wp) r k₁ k₂) := by
      simp_rw [fourierShiftPhase_def]
      exact (contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const)
    have harg : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦
        Complex.I * (fourierShiftPhase (H + Hp) (W + Wp) r k₁ k₂ : ℂ)) :=
      (contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ × ℝ ↦ (Complex.I : ℂ)).mul
        (Complex.ofRealCLM.contDiff.comp hphase)
    exact (((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp
      harg).comp contDiff_fst

/-- Global real smoothness ($C^\infty$) of `forwardOp` with respect to scan position
$r \in \mathbb{R}^2$ everywhere on $\mathbb{R}^2$. -/
theorem contDiff_forwardOp_pos {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin Hp) (w : Fin Wp) :
    ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ forwardOp probe r x h w) := by
  have hg : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ (r, x)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def] using
    (contDiff_forwardOp_joint (H := H) (W := W) probe h w).comp hg

/-- Global real smoothness ($C^\infty$) of `forwardOp` with respect to the complex object image
$x \in \mathbb{C}^{H \times W}$. -/
theorem contDiff_forwardOp_img {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (h : Fin Hp) (w : Fin Wp) :
    ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ forwardOp probe r x h w) := by
  have hg : ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ (r, x)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using
    (contDiff_forwardOp_joint (H := H) (W := W) probe h w).comp hg

/-- Witness refuting the claim in `sections/2background.tex` (L179) that $\mathcal{A}_k$ fails
differentiability due to $|\cdot|$: on an even-dimensional ($2 \times 2$) non-constant object and
non-constant even-dimensional ($4 \times 4$) probe satisfying the standing even-dimension assumption
(`sections/2background.tex`, L155) where a wavefront mode $\mathcal{P}(r, x)_{0,0} = 0$ hits the
modulus singularity at zero, `forwardOp` remains globally real-differentiable in position, image,
and jointly in `(r, y)`. -/
theorem differentiableAt_forwardOp_of_wavefrontProp_zero :
    let probe : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun h w ↦
      if h.val = 2 ∧ w.val = 2 then 2 else if h.val = 2 ∧ w.val = 3 then -1 else 0
    let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    probe ≠ 0 ∧ probe 2 2 ≠ probe 2 3 ∧ x 0 0 ≠ x 0 1 ∧
      wavefrontProp probe (0, 0) x 0 0 = 0 ∧
      DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ forwardOp probe r x 0 0) (0, 0) ∧
      DifferentiableAt ℝ (fun y : Matrix (Fin 2) (Fin 2) ℂ ↦ forwardOp probe (0, 0) y 0 0) x ∧
      DifferentiableAt ℝ (fun p : (ℝ × ℝ) × Matrix (Fin 2) (Fin 2) ℂ ↦
        forwardOp probe p.1 p.2 0 0) ((0, 0), x) := by
  intro probe x
  refine ⟨?_, ?_, ?_, ?_,
    (contDiff_forwardOp_pos probe x 0 0).differentiable (by simp) (0, 0),
    (contDiff_forwardOp_img probe (0, 0) 0 0).differentiable (by simp) x,
    (contDiff_forwardOp_joint probe 0 0).differentiable (by simp) ((0, 0), x)⟩
  · intro hp
    have h22 := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℂ ↦ m 2 2) hp
    norm_num [probe] at h22
  · norm_num [probe]
  · norm_num [x]
  · rw [wavefrontProp_def, dft2D_apply]
    have hmod (i : Fin (2 + 4)) :
        (⟨Int.natMod (i.val : ℤ) ((2 + 4 : ℕ) : ℤ), Int.natMod_lt (by decide)⟩ :
          Fin (2 + 4)) = i := by
      ext
      dsimp [Int.natMod]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt),
        Int.toNat_natCast]
    have hshift : shiftGrid (2 + 4) (2 + 4) (0, 0) (padCenter 4 4 x) = padCenter 4 4 x := by
      ext i j
      have heq := shiftGrid_int_eq (2 + 4) (2 + 4) (by decide) (by decide) 0 0
        (padCenter 4 4 x) i j
      simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at heq
      rw [hmod i, hmod j] at heq
      exact heq
    have hcrop (h w : Fin 4) :
        cropImage (shiftGrid (2 + 4) (2 + 4) (0, 0) (padCenter 4 4 x)) h w =
          if 2 ≤ h.val ∧ 2 ≤ w.val then
            x ⟨h.val - 2, by omega⟩ ⟨w.val - 2, by omega⟩
          else 1 := by
      rw [cropImage_apply, hshift, padCenter, Matrix.of_apply]
      simp only [Fin.val_castLE]
      split_ifs with hc1 hc2 hc2
      · rfl
      · exfalso; exact hc2 ⟨hc1.1, hc1.2.2.1⟩
      · exfalso; exact hc1 ⟨hc2.1, by omega, hc2.2, by omega⟩
      · rfl
    simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      neg_zero, sub_zero, Complex.exp_zero, mul_one, hcrop]
    simp_rw [← Finset.mul_sum]
    suffices hsum : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        probe j₁ j₂ * (if 2 ≤ j₁.val ∧ 2 ≤ j₂.val then
          x ⟨j₁.val - 2, by omega⟩ ⟨j₂.val - 2, by omega⟩ else 1) = 0 by
      rw [hsum, mul_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4).val) = 3 from rfl, probe, x, Matrix.of_apply]
    norm_num

end JointAndSliceSmoothness

end ForwardOperator

/-! ### Rounded Forward Operator and Structured Aperture Probes (Section 4.1) -/

section ExperimentsForwardAndProbe

/-- Nearest-integer rounding $\lfloor r + 1/2 \rfloor$ (`sections/4experiments.tex`, L19) used to
avoid interpolation ringing when evaluating the forward model at fractional scan positions. -/
@[expose] noncomputable def roundPos (r : ℝ × ℝ) : ℤ × ℤ := (⌊r.1 + 1 / 2⌋, ⌊r.2 + 1 / 2⌋)

theorem roundPos_def (r : ℝ × ℝ) : roundPos r = (⌊r.1 + 1 / 2⌋, ⌊r.2 + 1 / 2⌋) := rfl

theorem roundPos_int (a b : ℤ) : roundPos (a, b) = (a, b) := by
  ext <;> simp only [roundPos, Int.floor_eq_iff] <;> constructor <;>
    linarith [show ((a : ℤ) : ℝ) = (a : ℝ) by rfl]

theorem roundPos_mem_bounds {H W : ℕ} {r : ℝ × ℝ} (hr : r ∈ shiftDomain H W) :
    0 ≤ (roundPos r).1 ∧ (roundPos r).1 ≤ H ∧ 0 ≤ (roundPos r).2 ∧ (roundPos r).2 ≤ W := by
  rw [mem_shiftDomain_iff] at hr
  have h1a : (0 : ℤ) ≤ ⌊r.1 + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith [hr.1])
  have h1b : ⌊r.1 + 1 / 2⌋ ≤ (H : ℤ) :=
    Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hr.2.1]))
  have h2a : (0 : ℤ) ≤ ⌊r.2 + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith [hr.2.2.1])
  have h2b : ⌊r.2 + 1 / 2⌋ ≤ (W : ℤ) :=
    Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hr.2.2.2]))
  exact ⟨h1a, h1b, h2a, h2b⟩

/-- Rounded-position intensity forward operator (`sections/4experiments.tex`, L19). -/
@[expose] noncomputable def roundedForwardOp {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : Matrix (Fin Hp) (Fin Wp) ℝ :=
  forwardOp probe ((roundPos r).1, (roundPos r).2) x

theorem roundedForwardOp_def {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (r : ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    roundedForwardOp probe r x = forwardOp probe ((roundPos r).1, (roundPos r).2) x := rfl

theorem roundedForwardOp_eq_of_int {H W Hp Wp : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (a b : ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    roundedForwardOp probe (a, b) x = forwardOp probe (a, b) x := by
  simp [roundedForwardOp, roundPos_int]

/-- Every rounded scan position `roundPos r` for `r ∈ shiftDomain H W` achieves exact object
capture and $\ge 25\%$ probe overlap on double-sized probes ($H_p = 2H, W_p = 2W$). -/
theorem crop_shiftOp_roundPos_captures_object_and_quarter_overlap {H W : ℕ}
    (hH : 0 < H) (hW : 0 < W) {r : ℝ × ℝ} (hr : r ∈ shiftDomain H W)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    let rp := roundPos r
    (∀ (h : Fin H) (w : Fin W),
      cropImage (Hp := 2 * H) (Wp := 2 * W) (shiftOp H W (rp.1, rp.2) x)
        ⟨H - rp.1.natAbs + h.val, by have := h.isLt; have := roundPos_mem_bounds hr; omega⟩
        ⟨W - rp.2.natAbs + w.val, by have := w.isLt; have := roundPos_mem_bounds hr; omega⟩ =
          (-1 : ℂ) ^ (rp.1 + rp.2) * x h w) ∧
    (Finset.univ.filter fun p : Fin (2 * H) × Fin (2 * W) ↦
      (H - rp.1.natAbs ≤ p.1.val ∧ p.1.val < 2 * H - rp.1.natAbs) ∧
      (W - rp.2.natAbs ≤ p.2.val ∧ p.2.val < 2 * W - rp.2.natAbs)).card = H * W ∧
    4 * (H * W) = (2 * H) * (2 * W) := by
  have hb := roundPos_mem_bounds hr
  exact crop_shiftOp_int_captures_object_and_quarter_overlap hH hW (roundPos r).1 (roundPos r).2
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 x

/-- Centered circular aperture wavefront `a[h, w]` with fractional diameter `d` and phase profile
`phase` (`sections/4experiments.tex`, L22--28). -/
@[expose] noncomputable def circularAperture {Hp Wp : ℕ} (d : ℝ) (phase : Fin Hp → Fin Wp → ℝ) :
    Matrix (Fin Hp) (Fin Wp) ℂ :=
  Matrix.of fun h w ↦
    if ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
        ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (d * min (Hp : ℝ) (Wp : ℝ) / 2) ^ 2 then
      Complex.exp (Complex.I * (phase h w : ℂ))
    else 0

theorem circularAperture_def {Hp Wp : ℕ} (d : ℝ) (phase : Fin Hp → Fin Wp → ℝ) :
    circularAperture d phase = Matrix.of fun h w ↦
      if ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
          ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (d * min (Hp : ℝ) (Wp : ℝ) / 2) ^ 2 then
        Complex.exp (Complex.I * (phase h w : ℂ))
      else 0 := rfl

theorem norm_circularAperture_eq_one_of_mem {Hp Wp : ℕ} (d : ℝ) (phase : Fin Hp → Fin Wp → ℝ)
    {h : Fin Hp} {w : Fin Wp}
    (hmem : ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
      ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (d * min (Hp : ℝ) (Wp : ℝ) / 2) ^ 2) :
    ‖circularAperture d phase h w‖ = 1 := by
  simp [circularAperture, hmem, Complex.norm_exp_I_mul_ofReal]

theorem norm_circularAperture_eq_zero_of_not_mem {Hp Wp : ℕ} (d : ℝ)
    (phase : Fin Hp → Fin Wp → ℝ) {h : Fin Hp} {w : Fin Wp}
    (hnmem : ¬ (((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
      ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (d * min (Hp : ℝ) (Wp : ℝ) / 2) ^ 2)) :
    ‖circularAperture d phase h w‖ = 0 := by
  simp [circularAperture, hnmem]

theorem norm_circularAperture_le_one {Hp Wp : ℕ} (d : ℝ) (phase : Fin Hp → Fin Wp → ℝ)
    (h : Fin Hp) (w : Fin Wp) : ‖circularAperture d phase h w‖ ≤ 1 := by
  by_cases hm : ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
      ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (d * min (Hp : ℝ) (Wp : ℝ) / 2) ^ 2
  · rw [norm_circularAperture_eq_one_of_mem d phase hm]
  · rw [norm_circularAperture_eq_zero_of_not_mem d phase hm]; exact zero_le_one

/-- Blockwise aperture phase mask $\Phi_{\mathrm{mask}}[h, w] = M[\lfloor h / b \rfloor,
\lfloor w / b \rfloor]$ for block size $b > 0$ (`sections/4experiments.tex`, eq. (4.1), L24--26). -/
@[expose] def blockPhaseMask {Hp Wp : ℕ} (b : ℕ) (M : ℕ → ℕ → ℝ) (h : Fin Hp) (w : Fin Wp) : ℝ :=
  if 0 < b then M (h.val / b) (w.val / b) else 0

theorem blockPhaseMask_apply {Hp Wp : ℕ} {b : ℕ} (hb : 0 < b) (M : ℕ → ℕ → ℝ)
    (h : Fin Hp) (w : Fin Wp) :
    blockPhaseMask b M h w = M (h.val / b) (w.val / b) := by
  rw [blockPhaseMask, ite_eq_left_iff]
  exact fun hn ↦ absurd hb hn

/-- Aperture array multiplied elementwise by the blockwise random phase mask
$a_{\mathrm{masked}} = a \odot e^{\mathrm{i}\Phi_{\mathrm{mask}}}$
(`sections/4experiments.tex`, eq. (4.1)). -/
@[expose] noncomputable def blockMaskedAperture {Hp Wp : ℕ} (b : ℕ)
    (aperture : Matrix (Fin Hp) (Fin Wp) ℂ) (M : ℕ → ℕ → ℝ) :
    Matrix (Fin Hp) (Fin Wp) ℂ :=
  Matrix.of fun h w ↦ aperture h w * Complex.exp (Complex.I * (blockPhaseMask b M h w : ℂ))

theorem blockMaskedAperture_def {Hp Wp : ℕ} (b : ℕ) (aperture : Matrix (Fin Hp) (Fin Wp) ℂ)
    (M : ℕ → ℕ → ℝ) :
    blockMaskedAperture b aperture M =
      Matrix.of fun h w ↦ aperture h w * Complex.exp (Complex.I * (blockPhaseMask b M h w : ℂ)) :=
  rfl

theorem norm_blockMaskedAperture {Hp Wp : ℕ} (b : ℕ) (aperture : Matrix (Fin Hp) (Fin Wp) ℂ)
    (M : ℕ → ℕ → ℝ) (h : Fin Hp) (w : Fin Wp) :
    ‖blockMaskedAperture b aperture M h w‖ = ‖aperture h w‖ := by
  simp [blockMaskedAperture, Complex.norm_exp_I_mul_ofReal]

/-- Focal-plane ptychographic probe obtained by propagating an aperture array via `dft2D`
(`sections/4experiments.tex`, L22). -/
@[expose] noncomputable def probeFromAperture {Hp Wp : ℕ}
    (aperture : Matrix (Fin Hp) (Fin Wp) ℂ) : Matrix (Fin Hp) (Fin Wp) ℂ :=
  dft2D aperture

theorem probeFromAperture_def {Hp Wp : ℕ} (aperture : Matrix (Fin Hp) (Fin Wp) ℂ) :
    probeFromAperture aperture = dft2D aperture := rfl

/-- Energy conservation from aperture plane to focal plane for `probeFromAperture`. -/
theorem sum_norm_sq_probeFromAperture {Hp Wp : ℕ} (hHp : 0 < Hp) (hWp : 0 < Wp)
    (aperture : Matrix (Fin Hp) (Fin Wp) ℂ) :
    ∑ h : Fin Hp, ∑ w : Fin Wp, ‖probeFromAperture aperture h w‖ ^ 2 =
      ∑ h : Fin Hp, ∑ w : Fin Wp, ‖aperture h w‖ ^ 2 :=
  sum_norm_sq_dft2D hHp hWp aperture

end ExperimentsForwardAndProbe

end Papers.arxiv_2509_25269
