module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleTransfer
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Analysis of the Triangle Tiling Transfer Matrix

This module formalizes Section 3 (Part 2a, lines 214–255, equations `(7)`–`(8)`) of
Irina L. Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase space*
(`arXiv:2501.00182v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_00182.fourierKernelTri4`,
  `Papers.arxiv_2501_00182.fourierMatrixTri4`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_eq_sum`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_zero_one_eq`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_one_one_eq`:
  The `2 × 2` Fourier-transformed transfer matrix `Ẽ(λ)` for `Λ = 4`, its finite-sum
  evaluation over the `10` upward and `6` downward shifts, and its vertical reflection
  identities `Ẽ₁₂(λ₁, λ₂) = Ẽ₂₁(λ₁, -λ₂)` and `Ẽ₂₂(λ₁, λ₂) = Ẽ₁₁(λ₁, -λ₂)`.
- `Papers.arxiv_2501_00182.fourierKernelTri4_zero_zero_taylor`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_one_one_taylor`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_zero_one_taylor`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_one_zero_taylor`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_zero_zero_taylor_third`,
  `Papers.arxiv_2501_00182.fourierKernelTri4_one_zero_taylor_third`,
  `Papers.arxiv_2501_00182.not_fourierKernelTri4_zero_zero_taylor_quartic`:
  Small-frequency Taylor expansions of `Ẽ_{kj}(λ)` around `λ = 0`, showing both the `O(‖λ‖³)`
  remainder relative to the quadratic principal part `(5/8) - (15/16)‖λ‖²` (diagonal) and
  `(3/8) - (5/16)‖λ‖²` (off-diagonal), and the exact third-order imaginary skewness giving an
  `O(‖λ‖⁴)` remainder (and disproving the `O(‖λ‖⁴)` bound without the cubic term).
- `Papers.arxiv_2501_00182.triPrincipalMatrix`, `Papers.arxiv_2501_00182.triUnitaryU`,
  `Papers.arxiv_2501_00182.triUnitaryU_mul_conjTranspose`,
  `Papers.arxiv_2501_00182.triUnitaryU_conjTranspose_mul`,
  `Papers.arxiv_2501_00182.triUnitaryU_conj_triPrincipalMatrix`:
  Unitary diagonalization `U Ẽ_0 U⁻¹ = diag(1 - (5/4)‖λ‖², 1/4 - (5/8)‖λ‖²)`.

## Source correspondence

- Section 3 (`Nizheq:6`, `Nizheq:7`, lines 214–235): `fourierKernelTri4`, `fourierMatrixTri4`,
  `fourierKernelTri4_eq_sum`, `fourierKernelTri4_zero_one_eq`, `fourierKernelTri4_one_one_eq`.
- Section 3 (lines 236–246): `fourierKernelTri4_zero_zero_taylor`,
  `fourierKernelTri4_one_one_taylor`, `fourierKernelTri4_zero_one_taylor`,
  `fourierKernelTri4_one_zero_taylor`, `triPrincipalMatrix`.
- Section 3 (lines 247–255): `triUnitaryU`, `triUnitaryU_mul_conjTranspose`,
  `triUnitaryU_conjTranspose_mul`, `triUnitaryU_conj_triPrincipalMatrix`.

## Formalization Notes

- Section 3 (lines 238–239 of `arXiv:2501.00182v1`): the source writes `+ O(λ⁴)` after the
  quadratic principal parts `(5/8) - (15/16)λ²` and `(3/8) - (5/16)λ²`. Because vertical
  reflection exchanges upward and downward triangles rather than fixing `E₁₁` and `E₂₁`, the
  third-order vertical moments do not vanish, giving a nonzero imaginary cubic term proportional
  to `λ₂(3λ₁² - λ₂²)` (`(9 h / 16) λ₂(3λ₁² - λ₂²)` for `Ẽ₁₁` and `(7 h / 48) λ₂(3λ₁² - λ₂²)`
  for `Ẽ₂₁`, where `h = √3 / 3`), so the remainder relative to the quadratic principal part is
  `O(‖λ‖³)` rather than `O(‖λ‖⁴)`. This does not affect the `n`-step limit proved in
  `TriangleDiffusion.lean` since `n ‖λ / √n‖³ = ‖λ‖³ / √n → 0`. See
  `not_fourierKernelTri4_zero_zero_taylor_quartic` and `fourierKernelTri4_zero_zero_taylor_third`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### 1. Two-Dimensional Fourier Transform of the Transfer Matrix (`Nizheq:7`) -/

/-- Entry `(k, j)` of the 2D Fourier transform `Ẽ_{kj}(λ) = ∫_{ℝ²} e^{i λ · x} E_{kj}(dx)`
of the triangle transfer matrix (`Nizheq:7`, lines 233–235). -/
def fourierKernelTri4 (k j : Fin 2) (lam : ℝ × ℝ) : ℂ :=
  ∫ x : ℝ × ℝ,
    Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))
      ∂diracKernelTri k j

theorem fourierKernelTri4_def (k j : Fin 2) (lam : ℝ × ℝ) :
    fourierKernelTri4 k j lam =
      ∫ x : ℝ × ℝ,
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))
          ∂diracKernelTri k j := by
  dsimp [fourierKernelTri4]

/-- The `2 × 2` Fourier-transformed transfer matrix `Ẽ(λ)` (`Nizheq:6`, `Nizheq:7`). -/
def fourierMatrixTri4 (lam : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun k j ↦ fourierKernelTri4 k j lam

@[simp]
theorem fourierMatrixTri4_apply (lam : ℝ × ℝ) (k j : Fin 2) :
    fourierMatrixTri4 lam k j = fourierKernelTri4 k j lam := by
  dsimp [fourierMatrixTri4]

/-- Explicit finite-sum formula for `Ẽ_{kj}(λ)` over the shift list `triShifts k j`
(`Nizheq:7`). -/
theorem fourierKernelTri4_eq_sum (k j : Fin 2) (lam : ℝ × ℝ) :
    fourierKernelTri4 k j lam =
      (1 / 16 : ℂ) *
        ((triShifts k j).map fun s ↦
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (s.1 : ℂ) +
              (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)))).sum := by
  rw [fourierKernelTri4_def, integral_diracKernelTri]
  simp only [shiftVec_fst, shiftVec_snd, Complex.ofReal_intCast, Complex.ofReal_mul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
  congr 1
  ring

/-- Vertical reflection identity `Ẽ₁₂(λ₁, λ₂) = Ẽ₂₁(λ₁, -λ₂)` (line 213). -/
theorem fourierKernelTri4_zero_one_eq (lam : ℝ × ℝ) :
    fourierKernelTri4 0 1 lam = fourierKernelTri4 1 0 (lam.1, -lam.2) := by
  rw [fourierKernelTri4_eq_sum, fourierKernelTri4_eq_sum, triShifts_zero_one_eq, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
  dsimp [Function.comp_def]
  congr 1
  push_cast
  ring

/-- Vertical reflection identity `Ẽ₂₂(λ₁, λ₂) = Ẽ₁₁(λ₁, -λ₂)` (line 213). -/
theorem fourierKernelTri4_one_one_eq (lam : ℝ × ℝ) :
    fourierKernelTri4 1 1 lam = fourierKernelTri4 0 0 (lam.1, -lam.2) := by
  rw [fourierKernelTri4_eq_sum, fourierKernelTri4_eq_sum, triShifts_one_one_eq, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
  dsimp [Function.comp_def]
  congr 1
  push_cast
  ring

/-! ### 2. Small-Frequency Taylor Expansions -/

private lemma nonneg_of_deriv_nonneg (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf0 : 0 ≤ f 0) (hf' : ∀ t ≥ 0, 0 ≤ deriv f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
      hf.differentiableOn fun u hu ↦ hf' u (le_of_lt (by rwa [interior_Ici] at hu))
  exact hf0.trans (hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht)

private lemma real_trig_taylor_bounds (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ |t| ^ 4 / 24 ∧
      |Real.sin t - (t - t ^ 3 / 6)| ≤ |t| ^ 5 / 120 := by
  suffices h : ∀ θ : ℝ, 0 ≤ θ →
      |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 / 24 ∧
        |Real.sin θ - (θ - θ ^ 3 / 6)| ≤ θ ^ 5 / 120 by
    rcases le_total 0 t with ht | ht
    · simpa [abs_of_nonneg ht] using h t ht
    · obtain ⟨hc, hs⟩ := h (-t) (neg_nonneg.mpr ht)
      have hneg4 : (-t) ^ 4 = t ^ 4 := by ring
      have hneg5 : (-t) ^ 5 = -t ^ 5 := by ring
      rw [abs_of_nonpos ht]
      refine ⟨by simpa [Real.cos_neg, hneg4] using hc, ?_⟩
      have hsin_eq : Real.sin (-t) - (-t - (-t) ^ 3 / 6) = -(Real.sin t - (t - t ^ 3 / 6)) := by
        rw [Real.sin_neg]
        ring
      rw [hsin_eq, abs_neg] at hs
      exact hs
  intro θ hθ
  have h1 : ∀ u ≥ 0, 0 ≤ u - Real.sin u := fun u hu ↦
    nonneg_of_deriv_nonneg (fun w ↦ w - Real.sin w)
      (differentiable_id.sub Real.differentiable_sin) (by simp)
      (fun v _ ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ w - Real.sin w) (1 - Real.cos v) v :=
          (hasDerivAt_id v).sub (Real.hasDerivAt_sin v)
        rw [hd.deriv, sub_nonneg]
        exact Real.cos_le_one v) hu
  have h2 : ∀ u ≥ 0, 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ Real.cos w - (1 - w ^ 2 / 2))
      (Real.differentiable_cos.sub
        ((differentiable_const (1 : ℝ)).sub ((differentiable_pow 2).div_const 2)))
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ Real.cos w - (1 - w ^ 2 / 2))
            (-Real.sin v - (0 - 2 * v ^ 1 / 2)) v :=
          (Real.hasDerivAt_cos v).sub
            ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2))
        rw [hd.deriv]
        have := h1 v hv
        linarith [pow_one v]) hu
  have h3 : ∀ u ≥ 0, 0 ≤ Real.sin u - (u - u ^ 3 / 6) := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ Real.sin w - (w - w ^ 3 / 6))
      (Real.differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6)))
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ Real.sin w - (w - w ^ 3 / 6))
            (Real.cos v - (1 - 3 * v ^ 2 / 6)) v :=
          (Real.hasDerivAt_sin v).sub
            ((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6))
        rw [hd.deriv]
        have := h2 v hv
        linarith) hu
  have h4 : ∀ u ≥ 0, 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ (1 - w ^ 2 / 2 + w ^ 4 / 24) - Real.cos w)
      ((((differentiable_const (1 : ℝ)).sub ((differentiable_pow 2).div_const 2)).add
        ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos)
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ (1 - w ^ 2 / 2 + w ^ 4 / 24) - Real.cos w)
            ((0 - 2 * v ^ 1 / 2 + 4 * v ^ 3 / 24) - (-Real.sin v)) v :=
          (((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2)).add
            ((hasDerivAt_pow 4 v).div_const 24)).sub (Real.hasDerivAt_cos v)
        rw [hd.deriv]
        have := h3 v hv
        linarith [pow_one v]) hu
  have h5 : ∀ u ≥ 0, 0 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ (w - w ^ 3 / 6 + w ^ 5 / 120) - Real.sin w)
      ((((differentiable_id.sub ((differentiable_pow 3).div_const 6)).add
        ((differentiable_pow 5).div_const 120))).sub Real.differentiable_sin)
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ (w - w ^ 3 / 6 + w ^ 5 / 120) - Real.sin w)
            ((1 - 3 * v ^ 2 / 6 + 5 * v ^ 4 / 120) - Real.cos v) v :=
          (((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6)).add
            ((hasDerivAt_pow 5 v).div_const 120)).sub (Real.hasDerivAt_sin v)
        rw [hd.deriv]
        have := h4 v hv
        linarith) hu
  have hc2 := h2 θ hθ
  have hc4 := h4 θ hθ
  have hs3 := h3 θ hθ
  have hs5 := h5 θ hθ
  have ht4 : 0 ≤ θ ^ 4 / 24 := by positivity
  have ht5 : 0 ≤ θ ^ 5 / 120 := by positivity
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma complex_exp_I_cubic_bound (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) -
      (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)‖ ≤
      |θ| ^ 4 / 24 + |θ| ^ 5 / 120 := by
  set z : ℂ :=
    Complex.exp (Complex.I * (θ : ℂ)) -
      (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hp2 : ((θ : ℂ) ^ 2) = ((θ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hp3 : ((θ : ℂ) ^ 3) = ((θ ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  have hre : z.re = Real.cos θ - (1 - θ ^ 2 / 2) := by
    dsimp [z]
    rw [hexp, hp2, hp3]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.div_ofNat_re]
    ring
  have him : z.im = Real.sin θ - (θ - θ ^ 3 / 6) := by
    dsimp [z]
    rw [hexp, hp2, hp3]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.div_ofNat_im]
    ring
  obtain ⟨hc, hs⟩ := real_trig_taylor_bounds θ
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ = |Real.cos θ - (1 - θ ^ 2 / 2)| + |Real.sin θ - (θ - θ ^ 3 / 6)| := by rw [hre, him]
    _ ≤ |θ| ^ 4 / 24 + |θ| ^ 5 / 120 := add_le_add hc hs

private lemma shift_phase_bound (s : ℤ × ℤ) (lam : ℝ × ℝ) :
    |lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight| ≤
      (|(s.1 : ℝ)| + |(s.2 : ℝ)| * triThirdHeight) * ‖lam‖ := by
  have hh : 0 ≤ triThirdHeight := le_of_lt triThirdHeight_pos
  have h1 : |lam.1| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_fst_le lam
  have h2 : |lam.2| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_snd_le lam
  calc |lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight|
      ≤ |lam.1 * (s.1 : ℝ)| + |lam.2 * (s.2 : ℝ) * triThirdHeight| := abs_add_le _ _
    _ = |lam.1| * |(s.1 : ℝ)| + |lam.2| * |(s.2 : ℝ)| * triThirdHeight := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh]
    _ ≤ ‖lam‖ * |(s.1 : ℝ)| + ‖lam‖ * |(s.2 : ℝ)| * triThirdHeight := by gcongr
    _ = (|(s.1 : ℝ)| + |(s.2 : ℝ)| * triThirdHeight) * ‖lam‖ := by ring

private lemma shift_exp_remainder_bound (s : ℤ × ℤ) {lam : ℝ × ℝ} (hlam : ‖lam‖ ≤ 1) :
    let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
    let M : ℝ := |(s.1 : ℝ)| + |(s.2 : ℝ)| * triThirdHeight
    ‖Complex.exp (Complex.I * (θ : ℂ)) -
      (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)‖ ≤
      (M ^ 4 / 24 + M ^ 5 / 120) * ‖lam‖ ^ 4 := by
  intro θ M
  have hM : 0 ≤ M := by
    have : 0 ≤ triThirdHeight := le_of_lt triThirdHeight_pos
    dsimp [M]; positivity
  have hθ : |θ| ≤ M * ‖lam‖ := shift_phase_bound s lam
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) -
        (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)‖
      ≤ |θ| ^ 4 / 24 + |θ| ^ 5 / 120 := complex_exp_I_cubic_bound θ
    _ ≤ (M * ‖lam‖) ^ 4 / 24 + (M * ‖lam‖) ^ 5 / 120 := by gcongr
    _ = (M ^ 4 / 24 + (M ^ 5 / 120) * ‖lam‖) * ‖lam‖ ^ 4 := by ring
    _ ≤ (M ^ 4 / 24 + M ^ 5 / 120) * ‖lam‖ ^ 4 := by
        have h1 : (M ^ 5 / 120) * ‖lam‖ ≤ (M ^ 5 / 120) * 1 := by gcongr
        have h2 : 0 ≤ ‖lam‖ ^ 4 := by positivity
        nlinarith

private lemma sum_shift_remainder_bound_uniform (L : List (ℤ × ℤ)) :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖(L.map fun s ↦
          let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
          Complex.exp (Complex.I * (θ : ℂ)) -
            (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)).sum‖ ≤
        C * ‖lam‖ ^ 4 := by
  let coeff : ℤ × ℤ → ℝ := fun s ↦
    let M : ℝ := |(s.1 : ℝ)| + |(s.2 : ℝ)| * triThirdHeight
    M ^ 4 / 24 + M ^ 5 / 120
  refine ⟨(L.map coeff).sum + 1, ?_, fun lam hlam ↦ ?_⟩
  · have hnonneg : 0 ≤ (L.map coeff).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      have : 0 ≤ triThirdHeight := le_of_lt triThirdHeight_pos
      dsimp [coeff]; positivity
    linarith
  · have hsum :
        ‖(L.map fun s ↦
            let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
            Complex.exp (Complex.I * (θ : ℂ)) -
              (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)).sum‖ ≤
          (L.map coeff).sum * ‖lam‖ ^ 4 := by
      induction L with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ coeff s * ‖lam‖ ^ 4 + (ss.map coeff).sum * ‖lam‖ ^ 4 :=
              add_le_add (shift_exp_remainder_bound s hlam) ih
          _ = (coeff s + (ss.map coeff).sum) * ‖lam‖ ^ 4 := by ring
    have hnonneg4 : 0 ≤ ‖lam‖ ^ 4 := by positivity
    nlinarith

private lemma sum_cubic_poly_shifts11 (lam : ℝ × ℝ) :
    (1 / 16 : ℂ) *
      ((shifts11.map fun s ↦
        let θ : ℂ := (lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)
        1 + Complex.I * θ - θ ^ 2 / 2 - Complex.I * θ ^ 3 / 6).sum) =
      (5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
        Complex.I * ((9 * triThirdHeight / 16 : ℝ) : ℂ) *
          (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2) := by
  have hh2 : (triThirdHeight : ℂ) ^ 2 = (1 / 3 : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq
    simpa using h
  have hh3 : (triThirdHeight : ℂ) ^ 3 = (triThirdHeight : ℂ) / 3 := by
    calc (triThirdHeight : ℂ) ^ 3 = (triThirdHeight : ℂ) ^ 2 * (triThirdHeight : ℂ) := by ring
      _ = (1 / 3 : ℂ) * (triThirdHeight : ℂ) := by rw [hh2]
      _ = (triThirdHeight : ℂ) / 3 := by ring
  rw [shifts11_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination
    (-(45 / 16 : ℂ) * (lam.2 : ℂ) ^ 2) * hh2 -
      ((27 / 16 : ℂ) * Complex.I * (lam.2 : ℂ) ^ 3) * hh3

private lemma sum_cubic_poly_shifts21 (lam : ℝ × ℝ) :
    (1 / 16 : ℂ) *
      ((shifts21.map fun s ↦
        let θ : ℂ := (lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)
        1 + Complex.I * θ - θ ^ 2 / 2 - Complex.I * θ ^ 3 / 6).sum) =
      (3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
        Complex.I * ((7 * triThirdHeight / 48 : ℝ) : ℂ) *
          (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2) := by
  have hh2 : (triThirdHeight : ℂ) ^ 2 = (1 / 3 : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq
    simpa using h
  have hh3 : (triThirdHeight : ℂ) ^ 3 = (triThirdHeight : ℂ) / 3 := by
    calc (triThirdHeight : ℂ) ^ 3 = (triThirdHeight : ℂ) ^ 2 * (triThirdHeight : ℂ) := by ring
      _ = (1 / 3 : ℂ) * (triThirdHeight : ℂ) := by rw [hh2]
      _ = (triThirdHeight : ℂ) / 3 := by ring
  rw [shifts21_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination
    (-(15 / 16 : ℂ) * (lam.2 : ℂ) ^ 2) * hh2 -
      ((7 / 16 : ℂ) * Complex.I * (lam.2 : ℂ) ^ 3) * hh3

private lemma list_exp_sub_cubic_sum (L : List (ℤ × ℤ)) (lam : ℝ × ℝ) :
    (L.map fun s ↦
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (s.1 : ℂ) +
          (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)))).sum -
      (L.map fun s ↦
        let θ : ℂ := (lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)
        1 + Complex.I * θ - θ ^ 2 / 2 - Complex.I * θ ^ 3 / 6).sum =
      (L.map fun s ↦
        let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
        Complex.exp (Complex.I * (θ : ℂ)) -
          (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)).sum := by
  induction L with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    have hhead :
        (Complex.exp (Complex.I * ((lam.1 : ℂ) * (s.1 : ℂ) +
            (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) -
          (1 + Complex.I * ((lam.1 : ℂ) * (s.1 : ℂ) +
              (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)) -
            ((lam.1 : ℂ) * (s.1 : ℂ) +
              (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)) ^ 2 / 2 -
            Complex.I * ((lam.1 : ℂ) * (s.1 : ℂ) +
              (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)) ^ 3 / 6)) =
          (let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
          Complex.exp (Complex.I * (θ : ℂ)) -
            (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination hhead + ih

/-- Sharp third-order Taylor expansion of `Ẽ₁₁(λ)` with `O(‖λ‖⁴)` remainder. -/
theorem fourierKernelTri4_zero_zero_taylor_third :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 0 0 lam -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
          Complex.I * ((9 * triThirdHeight / 16 : ℝ) : ℂ) *
            (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 4 := by
  obtain ⟨C₀, hC₀, hrem⟩ := sum_shift_remainder_bound_uniform shifts11
  refine ⟨C₀ / 16, by positivity, fun lam hlam ↦ ?_⟩
  have hdiff :
      fourierKernelTri4 0 0 lam -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
          Complex.I * ((9 * triThirdHeight / 16 : ℝ) : ℂ) *
            (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)) =
      (1 / 16 : ℂ) *
        ((shifts11.map fun s ↦
          let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
          Complex.exp (Complex.I * (θ : ℂ)) -
            (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)).sum) := by
    rw [fourierKernelTri4_eq_sum, triShifts_zero_zero, ← sum_cubic_poly_shifts11, ← mul_sub,
      list_exp_sub_cubic_sum]
  rw [hdiff, norm_mul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  have := hrem lam hlam
  linarith

/-- Sharp third-order Taylor expansion of `Ẽ₂₁(λ)` with `O(‖λ‖⁴)` remainder. -/
theorem fourierKernelTri4_one_zero_taylor_third :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 1 0 lam -
        ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
          Complex.I * ((7 * triThirdHeight / 48 : ℝ) : ℂ) *
            (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 4 := by
  obtain ⟨C₀, hC₀, hrem⟩ := sum_shift_remainder_bound_uniform shifts21
  refine ⟨C₀ / 16, by positivity, fun lam hlam ↦ ?_⟩
  have hdiff :
      fourierKernelTri4 1 0 lam -
        ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
          Complex.I * ((7 * triThirdHeight / 48 : ℝ) : ℂ) *
            (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)) =
      (1 / 16 : ℂ) *
        ((shifts21.map fun s ↦
          let θ : ℝ := lam.1 * (s.1 : ℝ) + lam.2 * (s.2 : ℝ) * triThirdHeight
          Complex.exp (Complex.I * (θ : ℂ)) -
            (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) ^ 3 / 6)).sum) := by
    rw [fourierKernelTri4_eq_sum, triShifts_one_zero, ← sum_cubic_poly_shifts21, ← mul_sub,
      list_exp_sub_cubic_sum]
  rw [hdiff, norm_mul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  have := hrem lam hlam
  linarith

/-- Second-order Taylor expansion of `Ẽ₁₁(λ)` around `λ = 0` with `O(‖λ‖³)` remainder. -/
theorem fourierKernelTri4_zero_zero_taylor :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 0 0 lam -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 3 := by
  obtain ⟨C₀, hC₀, h3⟩ := fourierKernelTri4_zero_zero_taylor_third
  let c₃ : ℝ := 9 * triThirdHeight / 16
  have hc₃ : 0 < c₃ := by dsimp [c₃]; have := triThirdHeight_pos; positivity
  refine ⟨C₀ + 4 * c₃, by positivity, fun lam hlam ↦ ?_⟩
  have h1 : |lam.1| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_fst_le lam
  have h2 : |lam.2| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_snd_le lam
  have hnorm0 : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hcub : ‖Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ ≤
      4 * c₃ * ‖lam‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc₃), Complex.norm_real, Real.norm_eq_abs]
    have hq : ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖ ≤ 4 * ‖lam‖ ^ 2 := by
      calc ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖
          ≤ ‖3 * (lam.1 : ℂ) ^ 2‖ + ‖(lam.2 : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = 3 * |lam.1| ^ 2 + |lam.2| ^ 2 := by
            simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 * ‖lam‖ ^ 2 + ‖lam‖ ^ 2 := by gcongr
        _ = 4 * ‖lam‖ ^ 2 := by ring
    calc c₃ * |lam.2| * ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖
        ≤ c₃ * ‖lam‖ * (4 * ‖lam‖ ^ 2) := by gcongr
      _ = 4 * c₃ * ‖lam‖ ^ 3 := by ring
  have h43 : ‖lam‖ ^ 4 ≤ ‖lam‖ ^ 3 := by
    calc ‖lam‖ ^ 4 = ‖lam‖ ^ 3 * ‖lam‖ := by ring
      _ ≤ ‖lam‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hlam (by positivity)
      _ = ‖lam‖ ^ 3 := mul_one _
  calc ‖fourierKernelTri4 0 0 lam -
          ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖
      = ‖(fourierKernelTri4 0 0 lam -
            ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
              Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))) +
          Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ := by
        congr 1; ring
    _ ≤ ‖fourierKernelTri4 0 0 lam -
            ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
              Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))‖ +
          ‖Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) * (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ ≤ C₀ * ‖lam‖ ^ 4 + 4 * c₃ * ‖lam‖ ^ 3 := add_le_add (h3 lam hlam) hcub
    _ ≤ (C₀ + 4 * c₃) * ‖lam‖ ^ 3 := by nlinarith

/-- Second-order Taylor expansion of `Ẽ₂₂(λ)` around `λ = 0` with `O(‖λ‖³)` remainder. -/
theorem fourierKernelTri4_one_one_taylor :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 1 1 lam -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 3 := by
  obtain ⟨C, hC, h00⟩ := fourierKernelTri4_zero_zero_taylor
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  rw [fourierKernelTri4_one_one_eq]
  have hnorm : ‖(lam.1, -lam.2)‖ = ‖lam‖ := by simp [Prod.norm_def]
  have hpoly : ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) =
      ((5 / 8 : ℂ) - (15 / 16 : ℂ) * (((lam.1, -lam.2).1 : ℂ) ^ 2 +
        ((lam.1, -lam.2).2 : ℂ) ^ 2)) := by
    simp
  rw [hpoly, ← hnorm]
  exact h00 (lam.1, -lam.2) (by rw [hnorm]; exact hlam)

/-- Second-order Taylor expansion of `Ẽ₂₁(λ)` around `λ = 0` with `O(‖λ‖³)` remainder. -/
theorem fourierKernelTri4_one_zero_taylor :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 1 0 lam -
        ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 3 := by
  obtain ⟨C₀, hC₀, h3⟩ := fourierKernelTri4_one_zero_taylor_third
  let c₃ : ℝ := 7 * triThirdHeight / 48
  have hc₃ : 0 < c₃ := by dsimp [c₃]; have := triThirdHeight_pos; positivity
  refine ⟨C₀ + 4 * c₃, by positivity, fun lam hlam ↦ ?_⟩
  have h1 : |lam.1| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_fst_le lam
  have h2 : |lam.2| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_snd_le lam
  have hnorm0 : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hcub : ‖Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) *
      (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ ≤ 4 * c₃ * ‖lam‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hc₃.le,
      Complex.norm_real, Real.norm_eq_abs]
    have hq : ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖ ≤ 4 * ‖lam‖ ^ 2 := by
      calc ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖
          ≤ ‖3 * (lam.1 : ℂ) ^ 2‖ + ‖(lam.2 : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = 3 * |lam.1| ^ 2 + |lam.2| ^ 2 := by
            simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 * ‖lam‖ ^ 2 + ‖lam‖ ^ 2 := by gcongr
        _ = 4 * ‖lam‖ ^ 2 := by ring
    calc c₃ * |lam.2| * ‖3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2‖
        ≤ c₃ * ‖lam‖ * (4 * ‖lam‖ ^ 2) := by gcongr
      _ = 4 * c₃ * ‖lam‖ ^ 3 := by ring
  have h43 : ‖lam‖ ^ 4 ≤ ‖lam‖ ^ 3 := by
    calc ‖lam‖ ^ 4 = ‖lam‖ ^ 3 * ‖lam‖ := by ring
      _ ≤ ‖lam‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hlam (by positivity)
      _ = ‖lam‖ ^ 3 := mul_one _
  calc ‖fourierKernelTri4 1 0 lam -
          ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖
      = ‖(fourierKernelTri4 1 0 lam -
            ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
              Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) *
                (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))) +
          Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) *
            (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ := by
        congr 1; ring
    _ ≤ ‖fourierKernelTri4 1 0 lam -
            ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) +
              Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) *
                (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2))‖ +
          ‖Complex.I * (c₃ : ℂ) * (lam.2 : ℂ) *
            (3 * (lam.1 : ℂ) ^ 2 - (lam.2 : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ ≤ C₀ * ‖lam‖ ^ 4 + 4 * c₃ * ‖lam‖ ^ 3 := add_le_add (h3 lam hlam) hcub
    _ ≤ (C₀ + 4 * c₃) * ‖lam‖ ^ 3 := by nlinarith

/-- Second-order Taylor expansion of `Ẽ₁₂(λ)` around `λ = 0` with `O(‖λ‖³)` remainder. -/
theorem fourierKernelTri4_zero_one_taylor :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 0 1 lam -
        ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 3 := by
  obtain ⟨C, hC, h10⟩ := fourierKernelTri4_one_zero_taylor
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  rw [fourierKernelTri4_zero_one_eq]
  have hnorm : ‖(lam.1, -lam.2)‖ = ‖lam‖ := by simp [Prod.norm_def]
  have hpoly : ((3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) =
      ((3 / 8 : ℂ) - (5 / 16 : ℂ) * (((lam.1, -lam.2).1 : ℂ) ^ 2 +
        ((lam.1, -lam.2).2 : ℂ) ^ 2)) := by
    simp
  rw [hpoly, ← hnorm]
  exact h10 (lam.1, -lam.2) (by rw [hnorm]; exact hlam)

/-- Counterexample showing that `Ẽ₁₁(λ) - ((5/8) - (15/16)‖λ‖²)` is `Θ(‖λ‖³)` rather than
`O(‖λ‖⁴)` along the vertical axis `λ = (0, t)`, due to the nonzero cubic imaginary term. -/
theorem not_fourierKernelTri4_zero_zero_taylor_quartic :
    ¬ ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖fourierKernelTri4 0 0 lam -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤
        C * ‖lam‖ ^ 4 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨C₀, hC₀, h3⟩ := fourierKernelTri4_zero_zero_taylor_third
  let c₃ : ℝ := 9 * triThirdHeight / 16
  have hc₃ : 0 < c₃ := by dsimp [c₃]; have := triThirdHeight_pos; positivity
  let t : ℝ := min (1 / 2) (c₃ / (2 * (C + C₀)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : ‖((0 : ℝ), t)‖ ≤ 1 := by
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact max_le zero_le_one (le_trans (min_le_left _ _) (by norm_num))
  have hnorm_t : ‖((0 : ℝ), t)‖ = t := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ht_pos, ht_pos.le]
  have hrem := h3 ((0 : ℝ), t) ht_le1
  have hbad := hbound ((0 : ℝ), t) ht_le1
  rw [hnorm_t] at hrem hbad
  have hcub : ‖Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2)‖ = c₃ * t ^ 3 := by
    have hrew : Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2) =
        Complex.I * ((-c₃ * t ^ 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrew, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show -c₃ * t ^ 3 = -(c₃ * t ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
  have htri : c₃ * t ^ 3 ≤ (C + C₀) * t ^ 4 := by
    have hsplit : Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2) =
        (fourierKernelTri4 0 0 ((0 : ℝ), t) -
          ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2))) -
        (fourierKernelTri4 0 0 ((0 : ℝ), t) -
          ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2) +
            Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2))) := by ring
    have hsub := norm_sub_le
      (fourierKernelTri4 0 0 ((0 : ℝ), t) -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2)))
      (fourierKernelTri4 0 0 ((0 : ℝ), t) -
        ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2) +
          Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2)))
    rw [← hsplit, hcub] at hsub
    calc c₃ * t ^ 3
        ≤ ‖fourierKernelTri4 0 0 ((0 : ℝ), t) -
            ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2))‖ +
          ‖fourierKernelTri4 0 0 ((0 : ℝ), t) -
            ((5 / 8 : ℂ) - (15 / 16 : ℂ) * ((0 : ℂ) ^ 2 + (t : ℂ) ^ 2) +
              Complex.I * (c₃ : ℂ) * (t : ℂ) * (3 * (0 : ℂ) ^ 2 - (t : ℂ) ^ 2))‖ := hsub
      _ ≤ C * t ^ 4 + C₀ * t ^ 4 := add_le_add hbad hrem
      _ = (C + C₀) * t ^ 4 := by ring
  have ht_small : (C + C₀) * t ≤ c₃ / 2 := by
    have : t ≤ c₃ / (2 * (C + C₀)) := min_le_right _ _
    have hpos : 0 < 2 * (C + C₀) := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have ht3_pos : 0 < t ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right ht_small (le_of_lt ht3_pos)]

/-! ### 3. Principal-Part Matrix and Unitary Diagonalization (`Nizheq:8`) -/

/-- Quadratic principal-part matrix of `Ẽ(λ)` (`Nizheq:7`, lines 241–246). -/
def triPrincipalMatrix (lam : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun k j ↦
    if k = j then
      (5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
    else
      (3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)

@[simp]
theorem triPrincipalMatrix_apply (lam : ℝ × ℝ) (k j : Fin 2) :
    triPrincipalMatrix lam k j =
      if k = j then
        (5 / 8 : ℂ) - (15 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
      else
        (3 / 8 : ℂ) - (5 / 16 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
  dsimp [triPrincipalMatrix]

/-- Unitary `2 × 2` change-of-basis matrix `U = (1 / √2) [[1, 1], [-1, 1]]` (lines 252–255). -/
def triUnitaryU : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (1 / (Real.sqrt 2 : ℂ)) * if i = 1 ∧ j = 0 then -1 else 1

@[simp]
theorem triUnitaryU_apply (i j : Fin 2) :
    triUnitaryU i j = (1 / (Real.sqrt 2 : ℂ)) * if i = 1 ∧ j = 0 then -1 else 1 := by
  dsimp [triUnitaryU]

private lemma ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma ofReal_sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)

/-- Right-unitarity `U U* = I` (line 255). -/
theorem triUnitaryU_mul_conjTranspose :
    triUnitaryU * triUnitaryU.conjTranspose = 1 := by
  have hne := ofReal_sqrt_two_ne_zero
  have hsq := ofReal_sqrt_two_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    field_simp [hne] <;>
    rw [hsq] ;
    norm_num

/-- Left-unitarity `U* U = I` (line 255). -/
theorem triUnitaryU_conjTranspose_mul :
    triUnitaryU.conjTranspose * triUnitaryU = 1 := by
  have hne := ofReal_sqrt_two_ne_zero
  have hsq := ofReal_sqrt_two_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    field_simp [hne] <;>
    rw [hsq] ;
    norm_num

/-- Unitary diagonalization `A = U Ẽ_0 U* = diag(1 - (5/4)‖λ‖², 1/4 - (5/8)‖λ‖²)`
(lines 247–251). -/
theorem triUnitaryU_conj_triPrincipalMatrix (lam : ℝ × ℝ) :
    triUnitaryU * triPrincipalMatrix lam * triUnitaryU.conjTranspose =
      Matrix.diagonal
        ![1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2),
          (1 / 4 : ℂ) - (5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)] := by
  have hne := ofReal_sqrt_two_ne_zero
  have hsq := ofReal_sqrt_two_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal] <;>
    field_simp [hne] <;>
    rw [hsq] <;>
    ring

end Papers.arxiv_2501_00182
