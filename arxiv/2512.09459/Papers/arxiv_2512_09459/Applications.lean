module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ComplexArctan
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Papers.arxiv_2512_09459.FourierSymbol

import PaperLib.Analysis.SpecialFunctions.ShiBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2512_09459.ComplexProperties
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Complex-Step Integral Transform: Dispersion, Instantaneous Frequency, and Stieltjes Inversion

This module formalizes Sections 3.4.3, 3.5, and 4.1 of Abreu, Durand, Kamm, Thomas, and Pandey,
*The Complex-Step Integral Transform* (`arXiv:2512.09459v1`):

* **Advection dispersion (Section 3.4.3)**: pseudospectral (`psDispersion`), centered
  finite-difference (`fdDispersion`), symmetric CSIT (`csitDispersion`), and single-step CSIT
  (`csitSingleDispersion`) dispersion frequencies, plane-wave PDE residual identities, small-step
  convergence $\omega_{\mathrm{CSIT}}(k) \to \omega_{\mathrm{PS}}(k)$, and high-wavenumber growth
  of $\mathrm{Shi}(Z k) / (Z k)$.
* **Regularized instantaneous frequency and chirp test (Section 3.5)**: classical (`instFreq`) and
  damped (`dampedInstFreq`) instantaneous frequency formulas, zero-damping limit, arctangent phase
  derivative identity, complex-step arctangent log-modulus identity on `Complex.arctanSlitPlane`,
  and exact evaluation on the linear chirp signal.
* **Stieltjes transform and inversion (Section 4.1)**: stated directly on Mathlib's canonical
  `MeasureTheory.resolventTransform`, proving the kernel integral representation, off-axis
  integrability, Poisson imaginary-part representation, Stieltjes–Perron inversion with endpoint
  atoms, and both the imaginary-part and complex symmetric-difference formulas at continuity
  endpoints.

## Main declarations

* `Papers.arxiv_2512_09459.psDispersion`, `Papers.arxiv_2512_09459.fdDispersion`,
  `Papers.arxiv_2512_09459.csitDispersion`, `Papers.arxiv_2512_09459.csitSingleDispersion`,
  `Papers.arxiv_2512_09459.ofReal_mul_csitSymbol`,
  `Papers.arxiv_2512_09459.advection_fd_plane_wave`,
  `Papers.arxiv_2512_09459.advection_csit_plane_wave`,
  `Papers.arxiv_2512_09459.tendsto_fdDispersion`,
  `Papers.arxiv_2512_09459.csitDispersion_tendsto`,
  `Papers.arxiv_2512_09459.csitSingleDispersion_amplifies`,
  `Papers.arxiv_2512_09459.le_csitSingleDispersion_div_psDispersion`,
  `Papers.arxiv_2512_09459.tendsto_shi_div_atTop`,
  `Papers.arxiv_2512_09459.tendsto_csitSingleDispersion_div_atTop`.
* `Papers.arxiv_2512_09459.instFreq`, `Papers.arxiv_2512_09459.dampedInstFreq`,
  `Papers.arxiv_2512_09459.tendsto_dampedInstFreq`,
  `Papers.arxiv_2512_09459.instFreq_eq_deriv_arctan_div_two_pi`,
  `Papers.arxiv_2512_09459.im_arctan_div_eq_half_log_norm_ratio`,
  `Papers.arxiv_2512_09459.chirpRe`, `Papers.arxiv_2512_09459.chirpIm`,
  `Papers.arxiv_2512_09459.chirpRe_eq_cos`, `Papers.arxiv_2512_09459.chirpIm_eq_sin`,
  `Papers.arxiv_2512_09459.instFreq_chirp`.
* `Papers.arxiv_2512_09459.resolventTransform_eq_stieltjes_integral`,
  `Papers.arxiv_2512_09459.integrable_stieltjesKernel`,
  `Papers.arxiv_2512_09459.im_resolventTransform_eq_poisson`,
  `Papers.arxiv_2512_09459.im_resolventTransform_nonneg_of_im_nonneg`,
  `Papers.arxiv_2512_09459.tendsto_stieltjesInversion`,
  `Papers.arxiv_2512_09459.tendsto_stieltjesInversion_im_of_no_atoms`,
  `Papers.arxiv_2512_09459.tendsto_stieltjesInversion_symm_of_no_atoms`,
  `Papers.arxiv_2512_09459.tendsto_stieltjesInversion_of_no_atoms`.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 3.4.3 (Dispersion Analysis): `Papers.arxiv_2512_09459.psDispersion`,
    `Papers.arxiv_2512_09459.fdDispersion`, `Papers.arxiv_2512_09459.csitDispersion`,
    `Papers.arxiv_2512_09459.csitSingleDispersion`,
    `Papers.arxiv_2512_09459.advection_fd_plane_wave`,
    `Papers.arxiv_2512_09459.advection_csit_plane_wave`.
  - Section 3.5:
    `Papers.arxiv_2512_09459.instFreq`, `Papers.arxiv_2512_09459.dampedInstFreq`,
    `Papers.arxiv_2512_09459.im_arctan_div_eq_half_log_norm_ratio`,
    `Papers.arxiv_2512_09459.instFreq_chirp`.
  - Section 4.1 (Definitions 4.1–4.2):
    `Papers.arxiv_2512_09459.resolventTransform_eq_stieltjes_integral`,
    `Papers.arxiv_2512_09459.integrable_stieltjesKernel`,
    `Papers.arxiv_2512_09459.tendsto_stieltjesInversion`,
    `Papers.arxiv_2512_09459.tendsto_stieltjesInversion_of_no_atoms`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on the $Z^{-1}$ factor in
$\omega_{\mathrm{CSIT}}(k)$, the growth of $\mathrm{Shi}(Z k) / (Z k)$ as $k \to \infty$, and the
modulus in the real logarithm of `\label{eq.CS_Instantaneous_Frequency}`.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real

/-! ### Advection dispersion relations and plane-wave identities -/

/-- Pseudospectral advection dispersion frequency $\omega_{\mathrm{PS}}(k) = c k$. -/
def psDispersion (c k : ℝ) : ℝ := c * k

/-- Definitional unfolding of `psDispersion`. -/
theorem psDispersion_def (c k : ℝ) : psDispersion c k = c * k :=
  by rfl

/-- Centered finite-difference advection dispersion frequency
$\omega_{\mathrm{FD}}(k) = \frac{c}{\Delta x}\sin(k\,\Delta x)$. -/
noncomputable def fdDispersion (c dx k : ℝ) : ℝ := (c / dx) * Real.sin (k * dx)

/-- Definitional unfolding of `fdDispersion`. -/
theorem fdDispersion_def (c dx k : ℝ) : fdDispersion c dx k = (c / dx) * Real.sin (k * dx) :=
  by rfl

/-- Small-grid consistency of the centered finite-difference dispersion frequency:
as `dx → 0` (`dx ≠ 0`), `fdDispersion c dx k → psDispersion c k`. -/
theorem tendsto_fdDispersion (c k : ℝ) :
    Tendsto (fun dx : ℝ ↦ fdDispersion c dx k) (𝓝[≠] 0) (𝓝 (psDispersion c k)) := by
  have hc : Continuous (fun dx : ℝ ↦ c * k * Real.sinc (k * dx)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hlim : Tendsto (fun dx : ℝ ↦ c * k * Real.sinc (k * dx)) (𝓝[≠] 0)
      (𝓝 (psDispersion c k)) := by
    have h0 := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    simpa [psDispersion_def] using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx hdx
  rw [Set.mem_compl_singleton_iff] at hdx
  by_cases hk : k = 0
  · subst hk; simp [fdDispersion_def]
  · rw [fdDispersion_def, Real.sinc_of_ne_zero (mul_ne_zero hk hdx)]
    field_simp [hdx, hk]

/-- Symmetric CSIT advection dispersion frequency (with $Z^{-1}$ normalization):
for `Z ≠ 0`, `csitDispersion c H Z k = c * (Shi(Z * k) / Z) * sinc(k * H)`, continuously extended
to `Z = 0` by `c * k * sinc(k * H)`. -/
noncomputable def csitDispersion (c H Z k : ℝ) : ℝ :=
  if Z = 0 then c * k * Real.sinc (k * H)
  else c * (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H)

/-- Definitional unfolding of `csitDispersion`. -/
theorem csitDispersion_def (c H Z k : ℝ) :
    csitDispersion c H Z k =
      if Z = 0 then c * k * Real.sinc (k * H)
      else c * (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H) :=
  by rfl

/-- Evaluation of `csitDispersion` for `Z ≠ 0`. -/
@[simp, grind =]
theorem csitDispersion_of_ne_zero {Z : ℝ} (hZ : Z ≠ 0) (c H k : ℝ) :
    csitDispersion c H Z k =
      c * (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H) := by
  simp [csitDispersion_def, hZ]

/-- Single-step (`H = 0`) CSIT advection dispersion frequency:
`csitSingleDispersion c Z k = csitDispersion c 0 Z k`. -/
noncomputable def csitSingleDispersion (c Z k : ℝ) : ℝ :=
  csitDispersion c 0 Z k

/-- Definitional unfolding of `csitSingleDispersion`. -/
theorem csitSingleDispersion_def (c Z k : ℝ) :
    csitSingleDispersion c Z k = csitDispersion c 0 Z k :=
  by rfl

/-- Evaluation of `csitSingleDispersion` for `Z ≠ 0`:
`csitSingleDispersion c Z k = c * (Shi(Z * k) / Z)`. -/
@[simp, grind =]
theorem csitSingleDispersion_of_ne_zero {Z : ℝ} (hZ : Z ≠ 0) (c k : ℝ) :
    csitSingleDispersion c Z k = c * (Real.hyperbolicSineIntegral (Z * k) / Z) := by
  simp [csitSingleDispersion_def, hZ]

/-- Bridge between the CSIT Fourier symbol `csitSymbol` and the advection dispersion relation:
`(c : ℂ) * csitSymbol H Z k = I * csitDispersion c H Z k`. -/
theorem ofReal_mul_csitSymbol (c H Z k : ℝ) :
    (c : ℂ) * csitSymbol H Z k = Complex.I * (csitDispersion c H Z k : ℂ) := by
  by_cases hZ : Z = 0 <;>
    · simp [csitSymbol_def, csitDispersion_def, hZ]; ring

/-- Centered finite-difference semi-discrete advection residual on a harmonic plane wave
$u(x, t) = e^{i(k x - \omega t)}$ for grid spacing $\Delta x \neq 0$:
$\partial_t u(x, t) + c\,\frac{u(x + \Delta x, t) - u(x - \Delta x, t)}{2\,\Delta x} =
i\,\bigl(\omega_{\mathrm{FD}}(k) - \omega\bigr)\,u(x, t)$. -/
theorem advection_fd_plane_wave {c dx k ω : ℝ} (hdx : dx ≠ 0) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (s : ℂ))))
        (-Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))) t ∧
      (-Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) +
        (c : ℂ) *
          ((Complex.exp (Complex.I * ((k : ℂ) * ((x + dx : ℝ) : ℂ) - (ω : ℂ) * (t : ℂ))) -
            Complex.exp (Complex.I * ((k : ℂ) * ((x - dx : ℝ) : ℂ) - (ω : ℂ) * (t : ℂ)))) /
            (2 * (dx : ℂ))) =
        Complex.I * ((fdDispersion c dx k - ω : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))) := by
  refine ⟨?_, ?_⟩
  · have hs : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * (x : ℂ) - (ω : ℂ) * (s : ℂ)) (-(ω : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (ω : ℂ)).const_sub
        ((k : ℂ) * (x : ℂ))
    have hlin : HasDerivAt
        (fun s : ℝ ↦ Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (s : ℂ)))
        (-Complex.I * (ω : ℂ)) t := by
      simpa [mul_neg] using hs.const_mul Complex.I
    simpa [mul_comm] using hlin.cexp
  · set E : ℂ := Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))
    have hp : Complex.exp (Complex.I * ((k : ℂ) * ((x + dx : ℝ) : ℂ) - (ω : ℂ) * (t : ℂ))) =
        E * Complex.exp (((k * dx : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp (Complex.I * ((k : ℂ) * ((x - dx : ℝ) : ℂ) - (ω : ℂ) * (t : ℂ))) =
        E * Complex.exp (((-(k * dx) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsin : Complex.exp (((k * dx : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(k * dx) : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin (k * dx) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have hdxc : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
    rw [hp, hm, ← mul_sub, hsin, fdDispersion_def]
    push_cast; field_simp [hdxc]; ring

/-- Semi-discrete CSIT advection residual on a harmonic plane wave
$u(x, t) = e^{i(k x - \omega t)}$ for $H > 0$ and $Z > 0$:
$\partial_t u(x, t) + c\,\mathcal{C}^{\mathbb{C}}_{H,Z}[u(\cdot, t)](x) =
i\,\bigl(\omega_{\mathrm{CSIT}}(k) - \omega\bigr)\,u(x, t)$. -/
theorem advection_csit_plane_wave {c H Z k ω : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (s : ℂ))))
        (-Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))) t ∧
      (-Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) +
        (c : ℂ) * csitComplex H Z
          (fun z : ℂ ↦ Complex.exp (Complex.I * ((k : ℂ) * z - (ω : ℂ) * (t : ℂ)))) x =
        Complex.I * ((csitDispersion c H Z k - ω : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))) := by
  refine ⟨(advection_fd_plane_wave (c := c) one_ne_zero x t).1, ?_⟩
  have hfactor :
      (fun z : ℂ ↦ Complex.exp (Complex.I * ((k : ℂ) * z - (ω : ℂ) * (t : ℂ)))) =
        fun z : ℂ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * z) := by
    ext z; rw [← Complex.exp_add]; congr 1; ring
  rw [hfactor, csitComplex_const_mul_of_tendsto _ (tendsto_csitComplexTrunc_exp_I_mul hH hZ k x),
    csitComplex_exp_I_mul hH hZ k x]
  have hexp :
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (csitSymbol H Z k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        csitSymbol H Z k *
          Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [hexp, ← mul_assoc, ofReal_mul_csitSymbol]
  push_cast; ring

/-- Small-step convergence of the symmetric CSIT dispersion frequency to the exact pseudospectral
dispersion frequency: $\lim_{(H, Z) \to (0^+, 0^+)} \omega_{\mathrm{CSIT}}(k) = c k$. -/
theorem csitDispersion_tendsto (c k : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csitDispersion c p.1 p.2 k)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (psDispersion c k)) := by
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ ((c : ℂ) * csitSymbol p.1 p.2 k).im)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (((c : ℂ) * (Complex.I * (k : ℂ))).im)) :=
    Complex.continuous_im.continuousAt.tendsto.comp ((tendsto_csitSymbol k).const_mul (c : ℂ))
  have him_target : ((c : ℂ) * (Complex.I * (k : ℂ))).im = psDispersion c k := by
    simp [psDispersion_def, Complex.mul_im]
  rw [him_target] at hlim
  refine hlim.congr fun p ↦ ?_
  rw [ofReal_mul_csitSymbol]; simp

/-- Quadratic lower bound on the single-step (`H = 0`) vertical amplification factor:
for `Z > 0` and `k ≠ 0`, `1 + (Z * k) ^ 2 / 18 ≤ Shi(Z * k) / (Z * k)`. -/
theorem csitSingleDispersion_amplifies {Z k : ℝ} (hZ : 0 < Z) (hk : k ≠ 0) :
    1 + (Z * k) ^ 2 / 18 ≤ Real.hyperbolicSineIntegral (Z * k) / (Z * k) :=
  Real.one_add_sq_div_eighteen_le_hyperbolicSineIntegral_div (mul_ne_zero hZ.ne' hk)

/-- Ratio lower bound comparing `csitSingleDispersion` against `psDispersion`:
for `c ≠ 0`, `Z > 0`, and `k ≠ 0`,
`1 + (Z * k) ^ 2 / 18 ≤ csitSingleDispersion c Z k / psDispersion c k`. -/
theorem le_csitSingleDispersion_div_psDispersion {c Z k : ℝ} (hc : c ≠ 0) (hZ : 0 < Z)
    (hk : k ≠ 0) :
    1 + (Z * k) ^ 2 / 18 ≤ csitSingleDispersion c Z k / psDispersion c k := by
  have hratio : csitSingleDispersion c Z k / psDispersion c k =
      Real.hyperbolicSineIntegral (Z * k) / (Z * k) := by
    rw [csitSingleDispersion_of_ne_zero hZ.ne', psDispersion_def]
    field_simp [hc, hZ.ne', hk]
  rw [hratio]
  exact csitSingleDispersion_amplifies hZ hk

/-- Unbounded high-wavenumber growth of the single-step vertical factor:
for fixed `Z > 0`, `Shi(Z * k) / (Z * k) → +∞` as `k → +∞`. -/
theorem tendsto_shi_div_atTop {Z : ℝ} (hZ : 0 < Z) :
    Tendsto (fun k : ℝ ↦ Real.hyperbolicSineIntegral (Z * k) / (Z * k)) atTop atTop :=
  Real.tendsto_hyperbolicSineIntegral_div_atTop.comp (tendsto_id.const_mul_atTop hZ)

/-- Unbounded high-wavenumber amplification of the single-step (`H = 0`) CSIT dispersion ratio:
for `c ≠ 0` and `Z > 0`, `csitSingleDispersion c Z k / psDispersion c k → +∞` as `k → +∞`. -/
theorem tendsto_csitSingleDispersion_div_atTop {c Z : ℝ} (hc : c ≠ 0) (hZ : 0 < Z) :
    Tendsto (fun k : ℝ ↦ csitSingleDispersion c Z k / psDispersion c k) atTop atTop := by
  refine (tendsto_shi_div_atTop hZ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [csitSingleDispersion_of_ne_zero hZ.ne', psDispersion_def]
  field_simp [hc, hZ.ne', hk.ne']

/-! ### Regularized instantaneous frequency and analytical chirp test -/

/-- Classical Hilbert-pair instantaneous frequency
$f^{\mathrm{inst}}(t) = \frac{1}{2\pi} \frac{x(t) y'(t) - y(t) x'(t)}{x(t)^2 + y(t)^2}$. -/
noncomputable def instFreq (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2))

/-- Definitional unfolding of `instFreq`. -/
theorem instFreq_def (x y : ℝ → ℝ) (t : ℝ) :
    instFreq x y t =
      (1 / (2 * Real.pi)) * ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2)) :=
  by rfl

/-- Damped instantaneous frequency with regularization parameter `ε : ℝ`:
$f_\varepsilon^{\mathrm{inst}}(t) = \frac{1}{2\pi}
\frac{x(t) y'(t) - y(t) x'(t)}{x(t)^2 + y(t)^2 + \varepsilon^2}$. -/
noncomputable def dampedInstFreq (ε : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2 + ε ^ 2))

/-- Definitional unfolding of `dampedInstFreq`. -/
theorem dampedInstFreq_def (ε : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    dampedInstFreq ε x y t =
      (1 / (2 * Real.pi)) *
        ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2 + ε ^ 2)) :=
  by rfl

/-- Zero-damping consistency: whenever the analytic-signal amplitude is nonvanishing
(`x t ^ 2 + y t ^ 2 ≠ 0`), `dampedInstFreq ε x y t → instFreq x y t` as `ε → 0`. -/
theorem tendsto_dampedInstFreq {x y : ℝ → ℝ} {t : ℝ} (hxy : x t ^ 2 + y t ^ 2 ≠ 0) :
    Tendsto (fun ε : ℝ ↦ dampedInstFreq ε x y t) (𝓝 0) (𝓝 (instFreq x y t)) := by
  have hcont : ContinuousAt
      (fun ε : ℝ ↦
        (1 / (2 * Real.pi)) *
          ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2 + ε ^ 2))) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const ?_ ?_)
    · fun_prop
    · simpa using hxy
  simpa [dampedInstFreq_def, instFreq_def] using hcont.tendsto

/-- Equivalence between `instFreq` and the normalized phase derivative
$(2\pi)^{-1} \frac{d}{dt} \arctan(y(t) / x(t))$ whenever `x` and `y` are differentiable at `t`
and `x t ≠ 0`. -/
theorem instFreq_eq_deriv_arctan_div_two_pi {x y : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) (hx0 : x t ≠ 0) :
    instFreq x y t = (1 / (2 * Real.pi)) * deriv (fun s : ℝ ↦ Real.arctan (y s / x s)) t := by
  have hd_quo : HasDerivAt (fun s : ℝ ↦ y s / x s)
      ((deriv y t * x t - y t * deriv x t) / x t ^ 2) t :=
    hy.hasDerivAt.div hx.hasDerivAt hx0
  have hd_arc := hd_quo.arctan
  rw [instFreq_def, hd_arc.deriv]
  have hsum : x t ^ 2 + y t ^ 2 ≠ 0 := by positivity
  field_simp [hx0, hsum]

/-- Complex-step arctangent log-modulus identity: for `A B : ℂ` with `A ≠ 0` and
`B / A ∈ Complex.arctanSlitPlane` and any nonzero step `v ≠ 0`,
`Im(arctan(B / A)) / v = (1 / (2 * v)) * log(‖A - I * B‖ / ‖A + I * B‖)`. -/
theorem im_arctan_div_eq_half_log_norm_ratio {A B : ℂ} {v : ℝ} (hA : A ≠ 0)
    (hmem : B / A ∈ Complex.arctanSlitPlane) (hv : v ≠ 0) :
    (Complex.arctan (B / A)).im / v =
      (1 / (2 * v)) * Real.log (‖A - Complex.I * B‖ / ‖A + Complex.I * B‖) := by
  have h1 : 1 + (B / A) * Complex.I ≠ 0 :=
    Complex.one_add_mul_I_ne_zero_of_mem_arctanSlitPlane hmem
  have h2 : 1 - (B / A) * Complex.I ≠ 0 :=
    Complex.one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane hmem
  have hnum : A + Complex.I * B ≠ 0 := by
    intro h; apply h1
    have hdiv := congr_arg (fun w : ℂ ↦ w / A) h
    rw [zero_div, add_div, div_self hA, mul_comm Complex.I B, mul_div_right_comm] at hdiv
    exact hdiv
  have hden : A - Complex.I * B ≠ 0 := by
    intro h; apply h2
    have hdiv := congr_arg (fun w : ℂ ↦ w / A) h
    rw [zero_div, sub_div, div_self hA, mul_comm Complex.I B, mul_div_right_comm] at hdiv
    exact hdiv
  have hq : (1 + (B / A) * Complex.I) / (1 - (B / A) * Complex.I) =
      (A + Complex.I * B) / (A - Complex.I * B) := by
    field_simp [hA, hden]
  have him : (Complex.arctan (B / A)).im =
      -(1 / 2) * Real.log (‖A + Complex.I * B‖ / ‖A - Complex.I * B‖) := by
    rw [Complex.arctan, hq, Complex.log, norm_div]
    simp [neg_div, Complex.mul_im]
  have hlog : Real.log (‖A + Complex.I * B‖ / ‖A - Complex.I * B‖) =
      -Real.log (‖A - Complex.I * B‖ / ‖A + Complex.I * B‖) := by
    rw [Real.log_div (norm_ne_zero_iff.mpr hnum) (norm_ne_zero_iff.mpr hden),
      Real.log_div (norm_ne_zero_iff.mpr hden) (norm_ne_zero_iff.mpr hnum)]
    ring
  rw [div_eq_iff hv, him, hlog]
  field_simp [hv]

/-- Real part of the unit-amplitude linear chirp analytic signal:
`chirpRe f₀ k_c t = Re(exp(2π i (f₀ t + (1/2) k_c t²)))`. -/
noncomputable def chirpRe (f₀ k_c t : ℝ) : ℝ :=
  (Complex.exp (2 * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ))).re

/-- Definitional unfolding of `chirpRe`. -/
theorem chirpRe_def (f₀ k_c t : ℝ) :
    chirpRe f₀ k_c t =
      (Complex.exp (2 * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ))).re :=
  by rfl

/-- Imaginary (quadrature) part of the unit-amplitude linear chirp analytic signal:
`chirpIm f₀ k_c t = Im(exp(2π i (f₀ t + (1/2) k_c t²)))`. -/
noncomputable def chirpIm (f₀ k_c t : ℝ) : ℝ :=
  (Complex.exp (2 * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ))).im

/-- Definitional unfolding of `chirpIm`. -/
theorem chirpIm_def (f₀ k_c t : ℝ) :
    chirpIm f₀ k_c t =
      (Complex.exp (2 * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ))).im :=
  by rfl

/-- Trigonometric evaluation `chirpRe f₀ k_c t = cos(2π (f₀ t + (1/2) k_c t²))`. -/
@[simp]
theorem chirpRe_eq_cos (f₀ k_c t : ℝ) :
    chirpRe f₀ k_c t = Real.cos (2 * Real.pi * (f₀ * t + (1 / 2) * k_c * t ^ 2)) := by
  rw [chirpRe_def]
  set θ : ℝ := 2 * Real.pi * (f₀ * t + (1 / 2) * k_c * t ^ 2)
  have hθ : (2 : ℂ) * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]

/-- Trigonometric evaluation `chirpIm f₀ k_c t = sin(2π (f₀ t + (1/2) k_c t²))`. -/
@[simp]
theorem chirpIm_eq_sin (f₀ k_c t : ℝ) :
    chirpIm f₀ k_c t = Real.sin (2 * Real.pi * (f₀ * t + (1 / 2) * k_c * t ^ 2)) := by
  rw [chirpIm_def]
  set θ : ℝ := 2 * Real.pi * (f₀ * t + (1 / 2) * k_c * t ^ 2)
  have hθ : (2 : ℂ) * Real.pi * Complex.I * ((f₀ * t + (1 / 2) * k_c * t ^ 2 : ℝ) : ℂ) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

/-- Exact instantaneous frequency of the linear chirp signal:
`instFreq (chirpRe f₀ k_c) (chirpIm f₀ k_c) t = f₀ + k_c * t`. -/
theorem instFreq_chirp (f₀ k_c t : ℝ) :
    instFreq (chirpRe f₀ k_c) (chirpIm f₀ k_c) t = f₀ + k_c * t := by
  have hx_eq : chirpRe f₀ k_c =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * (f₀ * s + (1 / 2) * k_c * s ^ 2)) :=
    funext (chirpRe_eq_cos f₀ k_c)
  have hy_eq : chirpIm f₀ k_c =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * (f₀ * s + (1 / 2) * k_c * s ^ 2)) :=
    funext (chirpIm_eq_sin f₀ k_c)
  let θ : ℝ → ℝ := fun s ↦ 2 * Real.pi * (f₀ * s + (1 / 2) * k_c * s ^ 2)
  have hθ_deriv : HasDerivAt θ (2 * Real.pi * (f₀ + k_c * t)) t := by
    have h1 := ((hasDerivAt_id t).const_mul f₀).add
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * k_c))
    simpa [θ] using (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
  have hx_deriv : HasDerivAt (chirpRe f₀ k_c)
      (-Real.sin (θ t) * (2 * Real.pi * (f₀ + k_c * t))) t := by
    rw [hx_eq]; exact hθ_deriv.cos
  have hy_deriv : HasDerivAt (chirpIm f₀ k_c)
      (Real.cos (θ t) * (2 * Real.pi * (f₀ + k_c * t))) t := by
    rw [hy_eq]; exact hθ_deriv.sin
  rw [instFreq_def, chirpRe_eq_cos, chirpIm_eq_sin, hx_deriv.deriv, hy_deriv.deriv]
  change (1 / (2 * Real.pi)) *
      ((Real.cos (θ t) * (Real.cos (θ t) * (2 * Real.pi * (f₀ + k_c * t))) -
        Real.sin (θ t) * (-Real.sin (θ t) * (2 * Real.pi * (f₀ + k_c * t)))) /
        (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2)) = f₀ + k_c * t
  rw [Real.cos_sq_add_sin_sq, div_one]
  have htrig : Real.cos (θ t) * (Real.cos (θ t) * (2 * Real.pi * (f₀ + k_c * t))) -
      Real.sin (θ t) * (-Real.sin (θ t) * (2 * Real.pi * (f₀ + k_c * t))) =
      (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * (2 * Real.pi * (f₀ + k_c * t)) := by ring
  rw [htrig, Real.cos_sq_add_sin_sq, one_mul]
  field_simp [Real.pi_ne_zero]

/-! ### Stieltjes transform and Stieltjes inversion formula -/

/-- Explicit Stieltjes integral form of Mathlib's `MeasureTheory.resolventTransform` for a
measure `μ` on `ℝ`: `resolventTransform μ z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ`. -/
theorem resolventTransform_eq_stieltjes_integral (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ := by
  rw [resolventTransform_apply]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv']

/-- Off the real axis (`z.im ≠ 0`), the Stieltjes kernel `t ↦ ((t : ℂ) - z)⁻¹` is integrable with
respect to every finite measure `μ` on `ℝ`. -/
theorem integrable_stieltjesKernel (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) μ := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) = resolvent (R := ℝ) z := by
    ext t; simp [resolvent, Ring.inverse_eq_inv']
  rw [heq]
  exact integrable_resolvent_of_im_ne_zero hz

/-- Poisson-kernel representation for the imaginary part of `MeasureTheory.resolventTransform`:
`Im(resolventTransform μ z) = ∫ t : ℝ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ`. -/
theorem im_resolventTransform_eq_poisson (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℂ) :
    (resolventTransform μ z).im =
      ∫ t : ℝ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ :=
  im_resolventTransform

/-- In the closed upper half-plane (`0 ≤ z.im`), `Im(resolventTransform μ z) ≥ 0` for any finite
measure `μ` on `ℝ`. -/
theorem im_resolventTransform_nonneg_of_im_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : 0 ≤ z.im) :
    0 ≤ (resolventTransform μ z).im := by
  rw [im_resolventTransform_eq_poisson]
  exact integral_nonneg fun t ↦ div_nonneg hz (by positivity)

/-- Stieltjes–Perron inversion formula for a finite measure `μ` on `ℝ` and `a < b`:
`(1 / π) * ∫ x in a..b, Im(resolventTransform μ (x + ε * I)) →
μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun ε : ℝ ↦
        (1 / Real.pi) * ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
  simpa only [one_div] using tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab

/-- Real imaginary-part Stieltjes inversion at continuity endpoints (`μ {a} = 0`, `μ {b} = 0`):
`(1 / π) * ∫ x in a..b, Im(resolventTransform μ (x + ε * I)) → μ.real (Ioc a b)` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion_im_of_no_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun ε : ℝ ↦
        (1 / Real.pi) * ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b))) := by
  have hbase := tendsto_stieltjesInversion μ hab
  have hareal : μ.real {a} = 0 := by simp [measureReal_def, ha]
  have hbreal : μ.real {b} = 0 := by simp [measureReal_def, hb]
  have hIoc : μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 = μ.real (Ioc a b) := by
    rw [hareal, hbreal, zero_add, zero_div, add_zero, ← Ioo_union_right hab,
      measureReal_union (by simp) (measurableSet_singleton b), hbreal, add_zero]
  rwa [hIoc] at hbase

/-- Complex symmetric-difference Stieltjes inversion at continuity endpoints
(`μ {a} = 0`, `μ {b} = 0`):
`(1 / π) * ∫ x in a..b, (S_μ(x + i ε) - S_μ(x - i ε)) / (2 i) → (μ.real (Ioc a b) : ℂ)`
in `ℂ` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion_symm_of_no_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun ε : ℝ ↦
        ((1 / Real.pi : ℝ) : ℂ) * ∫ x in a..b,
          (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
            resolventTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)) / (2 * Complex.I))
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b) : ℂ)) := by
  have him := tendsto_stieltjesInversion_im_of_no_atoms μ hab ha hb
  have hcplx : Tendsto
      (fun ε : ℝ ↦
        (((1 / Real.pi) *
          ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp him
  refine hcplx.congr fun ε ↦ ?_
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hconj : resolventTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I) =
      starRingEnd ℂ (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
    rw [← Measure.resolventTransform_conj]
    congr 1
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [hconj, Complex.sub_conj]
  push_cast
  field_simp [Complex.I_ne_zero]

/-- Combined Stieltjes inversion formula at continuity endpoints (`μ {a} = 0`, `μ {b} = 0`),
giving both the real imaginary-part limit to `μ.real (Ioc a b)` and the complex
symmetric-difference limit to `(μ.real (Ioc a b) : ℂ)`. -/
theorem tendsto_stieltjesInversion_of_no_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
        (fun ε : ℝ ↦
          (1 / Real.pi) *
            ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (μ.real (Ioc a b))) ∧
      Tendsto
        (fun ε : ℝ ↦
          ((1 / Real.pi : ℝ) : ℂ) * ∫ x in a..b,
            (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
              resolventTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)) / (2 * Complex.I))
        (𝓝[>] 0) (𝓝 (μ.real (Ioc a b) : ℂ)) :=
  ⟨tendsto_stieltjesInversion_im_of_no_atoms μ hab ha hb,
    tendsto_stieltjesInversion_symm_of_no_atoms μ hab ha hb⟩

end Papers.arxiv_2512_09459
