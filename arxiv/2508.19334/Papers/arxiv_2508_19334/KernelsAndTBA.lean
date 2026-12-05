module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Papers.arxiv_2508_19334.BetheStrings

/-!
# TBA Kernels, Fourier Transforms, Takahashi Identities, and Telescoping Shifts

Formalizes the Cauchy/Lorentzian kernels $K_n(\mu)$, the hyperbolic secant convolution kernel
$g_G(\mu) = \frac{1}{2\cosh(\pi\mu)}$, the fusion kernels $A_{nm}$ and $Y_{m,n}$, the
semigroup convolution identity $K_n * K_l = K_{n+l}$, the Fourier transforms of $K_n$ and
$g_G$, Takahashi's operator inversion identities, the equivalence between the integral and
tridiagonal Thermodynamic Bethe Ansatz (TBA) equations, the large-$n$ TBA asymptotic limit,
and the complex imaginary-shift telescoping decomposition for $K_n(\lambda \pm i\gamma)$.

## Main declarations

* `Papers.arxiv_2508_19334.cauchyKernel`, `Papers.arxiv_2508_19334.cauchyKernelComplex`,
  `Papers.arxiv_2508_19334.sechKernel`: TBA Cauchy kernels $K_n(\mu)$ and hyperbolic secant
  kernel $g_G(\mu) = 1 / (2\cosh(\pi\mu))$.
* `Papers.arxiv_2508_19334.hasDerivAt_phaseTheta_div_two_pi`,
  `Papers.arxiv_2508_19334.integral_cauchyKernel`,
  `Papers.arxiv_2508_19334.integral_cauchyKernel_mul_cauchyKernel`: derivative relation
  $K_n = (2\pi)^{-1} \Theta_n'$, unit normalization, and semigroup convolution
  $K_n * K_l = K_{n+l}$.
* `Papers.arxiv_2508_19334.fourier_exp_neg_pi_abs`,
  `Papers.arxiv_2508_19334.fourier_cauchyKernel_one`,
  `Papers.arxiv_2508_19334.fourier_cauchyKernel`: unitary Fourier transforms of
  $e^{-\pi|\mu|}$ and $K_n(\mu)$.
* `Papers.arxiv_2508_19334.kernelY`, `Papers.arxiv_2508_19334.kernelY_one_left`,
  `Papers.arxiv_2508_19334.takahashiTBArhs`, `Papers.arxiv_2508_19334.cauchyConv`,
  `Papers.arxiv_2508_19334.kernelAOp`, `Papers.arxiv_2508_19334.cauchyConv_kernelAOp_diff`,
  `Papers.arxiv_2508_19334.tba_large_n_asymptotic_diff`: fusion kernels $Y_{m,n}$ and $A_{nm}$,
  tridiagonal TBA operator RHS, convolution operator $[n]$, and large-$n$ magnetic-field TBA limit.
* `Papers.arxiv_2508_19334.cauchyKernelComplex_shift_half`,
  `Papers.arxiv_2508_19334.cauchyKernelComplex_imag_shift_telescope`: imaginary-shift identity
  and telescoping decomposition of $K_n(\lambda + i\gamma) + K_n(\lambda - i\gamma)$.

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eqs. (496), (502), (507), (546): `cauchyKernel`, `cauchyConv`, `kernelAOp`, `sechKernel`,
    `kernelY`.
  - Eqs. `\eqref{pre TBA}`, `\eqref{TBA}`, `\eqref{TBA limit}` (lines 542–568):
    `takahashiTBArhs`, `cauchyConv_kernelAOp_diff`, `tba_large_n_asymptotic_diff`.
  - Eqs. `\eqref{trick}`, (581), (583), and lines 639–648: `kernelY_one_left` and
    `cauchyKernelComplex_imag_shift_telescope`.

## References

* A. Zhakenov, P. Kattel, N. Andrei, *Thermodynamics in a split Hilbert space: Quantum impurity
  at the edge of the Heisenberg chain*, `arXiv:2508.19334v1` (2025).
-/

public section

open Filter MeasureTheory Set Topology
open scoped FourierTransform BigOperators Convolution

namespace Papers.arxiv_2508_19334

/-! ### Cauchy Kernels $K_n(\mu)$ and Hyperbolic Secant Kernel $g_G(\mu)$ -/

/-- Cauchy/Lorentzian string kernel $K_n(\mu) = \frac{1}{\pi} \frac{n/2}{(n/2)^2 + \mu^2}$,
defined for $n \ge 1$ (Eq. (502)); at $n = 0$ the rational formula vanishes away from $\mu = 0$,
whereas the convolution operator $[0]$ in Eq. (496) is the Dirac delta identity. -/
noncomputable def cauchyKernel (n : ℕ) (x : ℝ) : ℝ :=
  1 / Real.pi * ((n : ℝ) / 2) / (((n : ℝ) / 2) ^ 2 + x ^ 2)

theorem cauchyKernel_def (n : ℕ) (x : ℝ) :
    cauchyKernel n x = 1 / Real.pi * ((n : ℝ) / 2) / (((n : ℝ) / 2) ^ 2 + x ^ 2) := by
  unfold cauchyKernel; exact (zero_add _).symm.trans (zero_add _)

/-- Complex analytic continuation $K_n^{\mathbb{C}}(z) = \frac{1}{\pi} \frac{n/2}{(n/2)^2 + z^2}$
of the Cauchy kernel. -/
noncomputable def cauchyKernelComplex (n : ℕ) (z : ℂ) : ℂ :=
  1 / (Real.pi : ℂ) * ((n : ℂ) / 2) / (((n : ℂ) / 2) ^ 2 + z ^ 2)

theorem cauchyKernelComplex_def (n : ℕ) (z : ℂ) :
    cauchyKernelComplex n z = 1 / (Real.pi : ℂ) * ((n : ℂ) / 2) / (((n : ℂ) / 2) ^ 2 + z ^ 2) := by
  unfold cauchyKernelComplex; exact (zero_add _).symm.trans (zero_add _)

/-- Hyperbolic secant convolution kernel $g_G(\mu) = \frac{1}{2\cosh(\pi\mu)}$ defining the
Takahashi integral operator $(G f)(\lambda) = \int_{-\infty}^\infty g_G(\lambda - \mu) f(\mu)\,d\mu$
(Eqs. (337), (546)). -/
noncomputable def sechKernel (x : ℝ) : ℝ :=
  1 / (2 * Real.cosh (Real.pi * x))

theorem sechKernel_def (x : ℝ) :
    sechKernel x = 1 / (2 * Real.cosh (Real.pi * x)) := by
  unfold sechKernel; exact (zero_add _).symm.trans (zero_add _)

theorem cauchyKernel_zero (x : ℝ) (hx : x ≠ 0) : cauchyKernel 0 x = 0 := by
  unfold cauchyKernel
  have hden : ((0 : ℝ) / 2) ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [Nat.cast_zero, div_eq_iff hden]; ring

theorem cauchyKernelComplex_zero (z : ℂ) (hz : z ≠ 0) : cauchyKernelComplex 0 z = 0 := by
  unfold cauchyKernelComplex
  have hden : ((0 : ℂ) / 2) ^ 2 + z ^ 2 ≠ 0 := by
    simpa only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] using
      pow_ne_zero 2 hz
  rw [Nat.cast_zero, div_eq_iff hden]; ring

theorem cauchyKernelComplex_ofReal (n : ℕ) (x : ℝ) :
    cauchyKernelComplex n (x : ℂ) = (cauchyKernel n x : ℂ) := by
  unfold cauchyKernelComplex cauchyKernel
  push_cast
  ring

theorem cauchyKernel_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < cauchyKernel n x := by
  unfold cauchyKernel
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < ((n : ℝ) / 2) ^ 2 + x ^ 2 := by positivity
  positivity

theorem cauchyKernel_neg (n : ℕ) (x : ℝ) : cauchyKernel n (-x) = cauchyKernel n x := by
  unfold cauchyKernel
  ring

theorem sechKernel_pos (x : ℝ) : 0 < sechKernel x := by
  unfold sechKernel
  have hc : 0 < Real.cosh (Real.pi * x) := Real.cosh_pos _
  positivity

theorem sechKernel_neg (x : ℝ) : sechKernel (-x) = sechKernel x := by
  unfold sechKernel
  rw [mul_neg, Real.cosh_neg]

/-- Derivative relation $K_n(\mu) = \frac{1}{2\pi} \frac{d}{d\mu} \Theta_n(\mu)$ for $n \ge 1$
(Eq. (502)). -/
theorem hasDerivAt_phaseTheta_div_two_pi {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t ↦ (2 * Real.pi)⁻¹ * phaseTheta n t) (cauchyKernel n x) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : (n : ℝ) / 2 ≠ 0 := div_ne_zero hn0 two_ne_zero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd := (Real.hasDerivAt_arctan_div hr x).const_mul (1 / Real.pi)
  have hfun : (fun t ↦ (2 * Real.pi)⁻¹ * phaseTheta n t) =
      fun t ↦ (1 / Real.pi) * Real.arctan (t / ((n : ℝ) / 2)) := by
    ext t
    rw [phaseTheta_def]
    have harg : 2 * t / (n : ℝ) = t / ((n : ℝ) / 2) := by ring
    rw [harg]
    ring
  rw [hfun]
  convert hd using 1
  unfold cauchyKernel
  have hden : ((n : ℝ) / 2) ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden]
  ring

private lemma univ_eq_Iio_union_zero_Ioi : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
  ext x; simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem integrable_cauchyKernel {n : ℕ} (hn : 1 ≤ n) : Integrable (cauchyKernel n) := by
  have hr : 0 < (n : ℝ) / 2 := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let g : ℝ → ℝ := fun x ↦ 1 / (x ^ 2 + ((n : ℝ) / 2) ^ 2)
  have hpos : IntegrableOn g (Ioi 0) := Real.integrableOn_Ioi_one_div_sq_add_sq hr 0
  have hneg : IntegrableOn g (Iio 0) := by
    have hcomp := hpos.comp_neg; simp only [Set.neg_Ioi, neg_zero] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by dsimp only [g]; simp) measurableSet_Iio
  have h1 : Integrable g := by
    rw [← integrableOn_univ, ← univ_eq_Iio_union_zero_Ioi]
    exact (hneg.union (integrableOn_singleton (hx := by simp))).union hpos
  rw [show cauchyKernel n = fun x : ℝ ↦ (1 / Real.pi * ((n : ℝ) / 2)) * g x by
    ext x; unfold cauchyKernel; dsimp only [g]; ring]
  exact h1.const_mul _

/-- Unit normalization $\int_{-\infty}^\infty K_n(\mu)\,d\mu = 1$ for every $n \ge 1$. -/
theorem integral_cauchyKernel {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, cauchyKernel n x) = 1 := by
  have hr : 0 < (n : ℝ) / 2 := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let g : ℝ → ℝ := fun x ↦ 1 / (x ^ 2 + ((n : ℝ) / 2) ^ 2)
  have hpos_int : IntegrableOn g (Ioi 0) := Real.integrableOn_Ioi_one_div_sq_add_sq hr 0
  have hneg_int : IntegrableOn g (Iio 0) := by
    have hcomp := hpos_int.comp_neg; simp only [Set.neg_Ioi, neg_zero] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by dsimp only [g]; simp) measurableSet_Iio
  have hpos : (∫ x in Ioi (0 : ℝ), g x) = Real.pi / (2 * ((n : ℝ) / 2)) := by
    have hint := Real.setIntegral_Ioi_one_div_sq_add_sq hr 0
    simp only [zero_div, Real.arctan_zero, sub_zero] at hint
    dsimp only [g]; rw [hint]; ring
  have hdisj1 : Disjoint (Iio (0 : ℝ)) {0} := Set.disjoint_singleton_right.mpr (lt_irrefl 0)
  have hneg : (∫ x in Iio (0 : ℝ), g x) = Real.pi / (2 * ((n : ℝ) / 2)) := by
    have hic_val : (∫ x in Iic (0 : ℝ), g x) = ∫ x in Iio (0 : ℝ), g x := by
      rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq],
        setIntegral_union hdisj1 (measurableSet_singleton 0) hneg_int
          (integrableOn_singleton (hx := by simp)),
        setIntegral_measure_zero _ (measure_singleton 0), add_zero]
    rw [← hic_val, ← neg_zero, ← integral_comp_neg_Ioi]
    convert hpos using 2 with x; dsimp only [g]; simp
  have hdisj2 : Disjoint (Iio (0 : ℝ) ∪ {0}) (Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi] at hx1 hx2
      rcases hx1 with hlt | rfl <;> linarith
  have hfull : (∫ x : ℝ, g x) = Real.pi / ((n : ℝ) / 2) := by
    rw [← setIntegral_univ, ← univ_eq_Iio_union_zero_Ioi,
      setIntegral_union hdisj2 measurableSet_Ioi
        (hneg_int.union (integrableOn_singleton (hx := by simp))) hpos_int,
      setIntegral_union hdisj1 (measurableSet_singleton 0) hneg_int
        (integrableOn_singleton (hx := by simp)),
      setIntegral_measure_zero _ (measure_singleton 0), add_zero, hneg, hpos]; ring
  rw [show cauchyKernel n = fun x : ℝ ↦ (1 / Real.pi * ((n : ℝ) / 2)) * g x by
    ext x; unfold cauchyKernel; dsimp only [g]; ring, integral_const_mul, hfull]
  field_simp [Real.pi_ne_zero, hr.ne']

/-- Complex partial-fraction representation
$K_n^{\mathbb{C}}(z) = \frac{1}{2\pi i}\left(\frac{1}{z - i n/2} - \frac{1}{z + i n/2}\right)$. -/
theorem cauchyKernelComplex_eq_partialFraction (n : ℕ) (z : ℂ)
    (hm : z - Complex.I * ((n : ℂ) / 2) ≠ 0)
    (hp : z + Complex.I * ((n : ℂ) / 2) ≠ 0) :
    cauchyKernelComplex n z =
      1 / (2 * (Real.pi : ℂ) * Complex.I) *
        ((z - Complex.I * ((n : ℂ) / 2))⁻¹ - (z + Complex.I * ((n : ℂ) / 2))⁻¹) := by
  unfold cauchyKernelComplex
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden : ((n : ℂ) / 2) ^ 2 + z ^ 2 ≠ 0 := by
    have hfac : ((n : ℂ) / 2) ^ 2 + z ^ 2 =
        (z - Complex.I * ((n : ℂ) / 2)) * (z + Complex.I * ((n : ℂ) / 2)) := by
      calc ((n : ℂ) / 2) ^ 2 + z ^ 2
        _ = z ^ 2 - (-1) * ((n : ℂ) / 2) ^ 2 := by ring
        _ = z ^ 2 - Complex.I ^ 2 * ((n : ℂ) / 2) ^ 2 := by rw [Complex.I_sq]
        _ = (z - Complex.I * ((n : ℂ) / 2)) * (z + Complex.I * ((n : ℂ) / 2)) := by ring
    rw [hfac]
    exact mul_ne_zero hm hp
  have hm2 : 2 * z - (n : ℂ) * Complex.I ≠ 0 := by
    intro h; apply hm; linear_combination (1 / 2 : ℂ) * h
  have hp2 : 2 * z + (n : ℂ) * Complex.I ≠ 0 := by
    intro h; apply hp; linear_combination (1 / 2 : ℂ) * h
  have hden2 : (n : ℂ) ^ 2 + 2 ^ 2 * z ^ 2 ≠ 0 := by
    intro h; apply hden; linear_combination (1 / 4 : ℂ) * h
  have hprod : (2 * z - (n : ℂ) * Complex.I) * (2 * z + (n : ℂ) * Complex.I) =
      (n : ℂ) ^ 2 + 2 ^ 2 * z ^ 2 := by
    linear_combination -((n : ℂ) ^ 2) * Complex.I_sq
  field_simp [hpi, hI, hm, hp, hden, hm2, hp2, hden2]
  rw [mul_assoc _ (2 * z - (n : ℂ) * Complex.I) _, hprod]
  ring

/-! ### Semigroup Convolution Identity $K_n * K_l = K_{n+l}$ (Eq. (557)) -/

private lemma hasDerivAt_log_cauchy_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ x : ℝ) :
    HasDerivAt
      (fun t ↦ (1 / 2) * Real.log ((b ^ 2 + t ^ 2) / (a ^ 2 + (μ - t) ^ 2)))
      ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2)) x := by
  have h1 : 0 < a ^ 2 + (μ - x) ^ 2 := by positivity
  have h2 : 0 < b ^ 2 + x ^ 2 := by positivity
  have hd1 : HasDerivAt (fun t ↦ a ^ 2 + (μ - t) ^ 2) (-2 * (μ - x)) x := by
    convert (((hasDerivAt_id' x).const_sub μ).pow 2).const_add (a ^ 2) using 1
    ring
  have hd2 : HasDerivAt (fun t ↦ b ^ 2 + t ^ 2) (2 * x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_add (b ^ 2)) using 1
    ring
  have hdiv : HasDerivAt (fun t ↦ (b ^ 2 + t ^ 2) / (a ^ 2 + (μ - t) ^ 2))
      ((2 * x * (a ^ 2 + (μ - x) ^ 2) - (b ^ 2 + x ^ 2) * (-2 * (μ - x))) /
        (a ^ 2 + (μ - x) ^ 2) ^ 2) x :=
    hd2.div hd1 h1.ne'
  have hlog := (hdiv.log (div_pos h2 h1).ne').const_mul (1 / 2)
  refine hlog.congr_deriv ?_
  have hdiv_val : (b ^ 2 + x ^ 2) / (a ^ 2 + (μ - x) ^ 2) ≠ 0 := (div_pos h2 h1).ne'
  field_simp [h1.ne', h2.ne', hdiv_val]
  ring

private lemma tendsto_log_cauchy_ratio_atTop {a b : ℝ} (μ : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / 2) * Real.log ((b ^ 2 + t ^ 2) / (a ^ 2 + (μ - t) ^ 2)))
      atTop (𝓝 0) := by
  rw [← mul_zero (1 / 2 : ℝ), ← Real.log_one]
  have hlim : Tendsto (fun x : ℝ ↦ (b ^ 2 / x ^ 2 + 1) / (a ^ 2 / x ^ 2 + (μ / x - 1) ^ 2))
      atTop (𝓝 ((0 + 1) / (0 + (0 - 1) ^ 2))) :=
    Tendsto.div
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).add
        tendsto_const_nhds)
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).add
        (((tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds).pow 2))
      (by norm_num)
  rw [show ((0 + 1) / (0 + (0 - 1) ^ 2) : ℝ) = 1 by norm_num] at hlim
  have hlog : Tendsto (fun x : ℝ ↦
      (1 / 2) * Real.log ((b ^ 2 / x ^ 2 + 1) / (a ^ 2 / x ^ 2 + (μ / x - 1) ^ 2)))
      atTop (𝓝 ((1 / 2) * Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).const_mul (1 / 2)
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  congr 1
  field_simp [hx.ne']

private lemma tendsto_log_cauchy_ratio_atBot {a b : ℝ} (μ : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / 2) * Real.log ((b ^ 2 + t ^ 2) / (a ^ 2 + (μ - t) ^ 2)))
      atBot (𝓝 0) := by
  rw [← mul_zero (1 / 2 : ℝ), ← Real.log_one]
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
    have h := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Filter.tendsto_abs_atBot_atTop (G := ℝ))
    simpa [Function.comp_def, sq_abs] using h
  have hlim : Tendsto (fun x : ℝ ↦ (b ^ 2 / x ^ 2 + 1) / (a ^ 2 / x ^ 2 + (μ / x - 1) ^ 2))
      atBot (𝓝 ((0 + 1) / (0 + (0 - 1) ^ 2))) :=
    Tendsto.div
      ((tendsto_const_nhds.div_atTop hsq).add tendsto_const_nhds)
      ((tendsto_const_nhds.div_atTop hsq).add
        (((tendsto_const_nhds.div_atBot tendsto_id).sub tendsto_const_nhds).pow 2))
      (by norm_num)
  rw [show ((0 + 1) / (0 + (0 - 1) ^ 2) : ℝ) = 1 by norm_num] at hlim
  have hlog : Tendsto (fun x : ℝ ↦
      (1 / 2) * Real.log ((b ^ 2 / x ^ 2 + 1) / (a ^ 2 / x ^ 2 + (μ / x - 1) ^ 2)))
      atBot (𝓝 ((1 / 2) * Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).const_mul (1 / 2)
  refine hlog.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  congr 1
  field_simp [hx.ne]

private lemma integrable_one_div_sq_add_one : Integrable (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) := by
  have hk := (integrable_cauchyKernel (n := 2) (by omega)).const_mul Real.pi
  refine hk.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  unfold cauchyKernel
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma integrable_shift_cauchy_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2))) := by
  have hcont : Continuous
      (fun x : ℝ ↦ ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2))) := by
    refine Continuous.add ((continuous_const.sub continuous_id).div
        (continuous_const.add ((continuous_const.sub continuous_id).pow 2)) fun _ ↦ by positivity)
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity)
  set R : ℝ := 2 * |μ| + 1
  set c : ℝ := min (a ^ 2) (min (b ^ 2) 1)
  have hc : 0 < c := lt_min (sq_pos_of_pos ha) (lt_min (sq_pos_of_pos hb) zero_lt_one)
  have htail : IntegrableOn
      (fun x : ℝ ↦ ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2)))
      (Iic (-R) ∪ Ioi R) := by
    set C : ℝ := (|μ| * b ^ 2 + |a ^ 2 - b ^ 2 + μ ^ 2| + |μ|) / (c ^ 2 / 4)
    refine (integrable_one_div_sq_add_one.const_mul C).integrableOn.mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Iic.union measurableSet_Ioi)] with x hx
    have hxR : R ≤ |x| := by
      rcases hx with hx1 | hx2
      · have hx_le : x ≤ -R := Set.mem_Iic.mp hx1
        rw [abs_of_nonpos (by linarith [show 0 < R by unfold R; positivity])]; linarith
      · have hx_gt : R < x := Set.mem_Ioi.mp hx2
        rw [abs_of_pos (by linarith [show 0 < R by unfold R; positivity])]; exact hx_gt.le
    have hmu_le : |μ| ≤ |x| / 2 := by linarith [abs_nonneg μ]
    have h1 : a ^ 2 + (μ - x) ^ 2 ≠ 0 := by positivity
    have h2 : b ^ 2 + x ^ 2 ≠ 0 := by positivity
    have hident : (μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2) =
        (μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x - μ * x ^ 2) /
          ((a ^ 2 + (μ - x) ^ 2) * (b ^ 2 + x ^ 2)) := by field_simp [h1, h2]; ring
    have hden_pos : 0 < (a ^ 2 + (μ - x) ^ 2) * (b ^ 2 + x ^ 2) :=
      mul_pos (by positivity) (by positivity)
    rw [Real.norm_eq_abs, hident, abs_div, abs_of_pos hden_pos]
    have hnum_le : |μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x - μ * x ^ 2| ≤
        (|μ| * b ^ 2 + |a ^ 2 - b ^ 2 + μ ^ 2| + |μ|) * (x ^ 2 + 1) := by
      have h_1 : |μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x - μ * x ^ 2| ≤
          |μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x| + |μ * x ^ 2| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (G := ℝ) (μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x) 0 (μ * x ^ 2)
      have h_2 := abs_add_le (μ * b ^ 2) ((a ^ 2 - b ^ 2 + μ ^ 2) * x)
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)] at h_1
      rw [abs_mul, abs_of_nonneg (sq_nonneg b), abs_mul] at h_2
      have hx_le_sq : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      have hmul := mul_le_mul_of_nonneg_left hx_le_sq (abs_nonneg (a ^ 2 - b ^ 2 + μ ^ 2))
      nlinarith [abs_nonneg μ, mul_nonneg (abs_nonneg μ) (sq_nonneg b), sq_nonneg x]
    have hden_ge : (c ^ 2 / 4) * (x ^ 2 + 1) ^ 2 ≤ (a ^ 2 + (μ - x) ^ 2) * (b ^ 2 + x ^ 2) := by
      have hmx_ge : (1 / 4 : ℝ) * x ^ 2 ≤ (μ - x) ^ 2 := by
        have habs_mx : |x| / 2 ≤ |μ - x| := by
          have := abs_sub_abs_le_abs_sub x μ; rw [abs_sub_comm] at this; linarith
        have hsq_mx := sq_le_sq' (by linarith [abs_nonneg x, abs_nonneg (μ - x)]) habs_mx
        rw [div_pow, sq_abs, sq_abs] at hsq_mx; linarith
      have hc_a : c ≤ a ^ 2 := min_le_left _ _
      have hc_b : c ≤ b ^ 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hc_1 : c ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hleft : (c / 4) * (x ^ 2 + 1) ≤ a ^ 2 + (μ - x) ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg x]
      have hright : c * (x ^ 2 + 1) ≤ b ^ 2 + x ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith [mul_le_mul hleft hright (by positivity) (by positivity)]
    calc |μ * b ^ 2 + (a ^ 2 - b ^ 2 + μ ^ 2) * x - μ * x ^ 2| /
          ((a ^ 2 + (μ - x) ^ 2) * (b ^ 2 + x ^ 2))
      _ ≤ ((|μ| * b ^ 2 + |a ^ 2 - b ^ 2 + μ ^ 2| + |μ|) * (x ^ 2 + 1)) /
          ((c ^ 2 / 4) * (x ^ 2 + 1) ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C * (1 / (x ^ 2 + 1)) := by
          unfold C; field_simp [show x ^ 2 + 1 ≠ 0 by positivity, show c ^ 2 / 4 ≠ 0 by positivity]
  have huniv : (Iic (-R) ∪ Ioi R) ∪ Ioc (-R) R = univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Ioi, mem_Ioc, mem_univ, iff_true]
    by_cases h1 : x ≤ -R
    · exact Or.inl (Or.inl h1)
    · push Not at h1
      by_cases h2 : x ≤ R
      · exact Or.inr ⟨h1, h2⟩
      · push Not at h2; exact Or.inl (Or.inr h2)
  rw [← integrableOn_univ, ← huniv]; exact htail.union hcont.integrableOn_Ioc

private lemma integral_shift_cauchy_sub_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    (∫ x : ℝ, ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2))) = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_log_cauchy_ratio ha hb μ)
    (integrable_shift_cauchy_sub ha hb μ)
    (tendsto_log_cauchy_ratio_atBot μ) (tendsto_log_cauchy_ratio_atTop μ)

private lemma hasDerivAt_cauchy_self_antideriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (a ^ 2 + t ^ 2)) ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_add (a ^ 2) using 1
    ring
  have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_id' x).div hd hden).congr_deriv ?_
  field_simp [hden]
  ring

private lemma tendsto_cauchy_self_antideriv_atTop (a : ℝ) :
    Tendsto (fun t : ℝ ↦ t / (a ^ 2 + t ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 / x) / (a ^ 2 / x ^ 2 + 1)) atTop (𝓝 (0 / (0 + 1))) :=
    Tendsto.div (tendsto_const_nhds.div_atTop tendsto_id)
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).add
        tendsto_const_nhds)
      (by norm_num)
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

private lemma tendsto_cauchy_self_antideriv_atBot (a : ℝ) :
    Tendsto (fun t : ℝ ↦ t / (a ^ 2 + t ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
    have h := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Filter.tendsto_abs_atBot_atTop (G := ℝ))
    simpa [Function.comp_def, sq_abs] using h
  have hlim : Tendsto (fun x : ℝ ↦ (1 / x) / (a ^ 2 / x ^ 2 + 1)) atBot (𝓝 (0 / (0 + 1))) :=
    Tendsto.div (tendsto_const_nhds.div_atBot tendsto_id)
      ((tendsto_const_nhds.div_atTop hsq).add tendsto_const_nhds)
      (by norm_num)
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  field_simp [hx.ne]

private lemma integrable_cauchy_self_antideriv {n : ℕ} (hn : 1 ≤ n) :
    let a : ℝ := (n : ℝ) / 2
    Integrable (fun x : ℝ ↦ (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := by
  intro a
  have ha : 0 < a := by unfold a; have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hcont : Continuous (fun x : ℝ ↦ (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) :=
    (continuous_const.sub (continuous_pow 2)).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun x ↦ by positivity
  refine ((integrable_cauchyKernel hn).const_mul (Real.pi / a)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hden2_pos : 0 < (a ^ 2 + x ^ 2) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden2_pos]
  have hnum : |a ^ 2 - x ^ 2| ≤ a ^ 2 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg x]
  have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc |a ^ 2 - x ^ 2| / (a ^ 2 + x ^ 2) ^ 2
    _ ≤ (a ^ 2 + x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum hden2_pos.le
    _ = Real.pi / a * cauchyKernel n x := by
        unfold cauchyKernel
        change (a ^ 2 + x ^ 2) / (a ^ 2 + x ^ 2) ^ 2 =
          Real.pi / a * (1 / Real.pi * a / (a ^ 2 + x ^ 2))
        field_simp [hden, hpi, ha.ne']

private lemma integral_cauchyKernel_sq {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, cauchyKernel n (-x) * cauchyKernel n x) = cauchyKernel (n + n) 0 := by
  set a : ℝ := (n : ℝ) / 2
  have ha : 0 < a := by unfold a; have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_diff := integrable_cauchy_self_antideriv hn
  have hzero_diff : (∫ x : ℝ, (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_cauchy_self_antideriv ha)
      hint_diff (tendsto_cauchy_self_antideriv_atBot a) (tendsto_cauchy_self_antideriv_atTop a)
  have hdecomp : ∀ x : ℝ, cauchyKernel n (-x) * cauchyKernel n x =
      (1 / (2 * Real.pi * a)) * cauchyKernel n x +
        (1 / (2 * Real.pi ^ 2)) * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2) := fun x ↦ by
    unfold cauchyKernel
    change (1 / Real.pi * a / (a ^ 2 + (-x) ^ 2)) * (1 / Real.pi * a / (a ^ 2 + x ^ 2)) =
      (1 / (2 * Real.pi * a)) * (1 / Real.pi * a / (a ^ 2 + x ^ 2)) +
        (1 / (2 * Real.pi ^ 2)) * ((a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) ^ 2)
    field_simp [hpi, pow_ne_zero 2 hpi, ha.ne', show a ^ 2 + x ^ 2 ≠ 0 by positivity,
      show a ^ 2 + (-x) ^ 2 ≠ 0 by positivity]; ring
  simp_rw [hdecomp]
  rw [integral_add ((integrable_cauchyKernel hn).const_mul _) (hint_diff.const_mul _),
    integral_const_mul, integral_const_mul, integral_cauchyKernel hn, hzero_diff]
  simp only [mul_one, mul_zero, add_zero]
  unfold cauchyKernel
  rw [show (((n + n : ℕ) : ℝ) / 2) = 2 * a by unfold a; push_cast; ring]
  field_simp [hpi, ha.ne']; ring

/-- **Semigroup convolution identity** $K_n * K_l = K_{n + l}$ for all $n, l \ge 1$
(Eq. (557)). -/
theorem integral_cauchyKernel_mul_cauchyKernel {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (μ : ℝ) :
    (∫ x : ℝ, cauchyKernel n (μ - x) * cauchyKernel l x) = cauchyKernel (n + l) μ := by
  by_cases hdeg : μ = 0 ∧ n = l
  · obtain ⟨rfl, rfl⟩ := hdeg; simpa only [zero_sub] using integral_cauchyKernel_sq hn
  set a : ℝ := (n : ℝ) / 2; set b : ℝ := (l : ℝ) / 2
  have ha : 0 < a := by unfold a; have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hb : 0 < b := by unfold b; have : 0 < (l : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hd_amb_pos : 0 < (a - b) ^ 2 + μ ^ 2 := by
    by_cases hmu : μ = 0
    · have hab : a ≠ b := fun h ↦
        hdeg ⟨hmu, Nat.cast_injective (show (n : ℝ) = (l : ℝ) by unfold a b at h; linarith)⟩
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab), sq_nonneg μ]
    · linarith [sq_pos_of_ne_zero hmu, sq_nonneg (a - b)]
  set D : ℝ := ((a + b) ^ 2 + μ ^ 2) * ((a - b) ^ 2 + μ ^ 2)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdecomp : ∀ x : ℝ, cauchyKernel n (μ - x) * cauchyKernel l x =
      (b * (b ^ 2 - a ^ 2 + μ ^ 2) / (Real.pi * D)) * cauchyKernel n (μ - x) +
      (a * (a ^ 2 - b ^ 2 + μ ^ 2) / (Real.pi * D)) * cauchyKernel l x +
      (2 * a * b * μ / (Real.pi ^ 2 * D)) *
        ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2)) := fun x ↦ by
    unfold cauchyKernel
    change (1 / Real.pi * a / (a ^ 2 + (μ - x) ^ 2)) * (1 / Real.pi * b / (b ^ 2 + x ^ 2)) =
      (b * (b ^ 2 - a ^ 2 + μ ^ 2) / (Real.pi * D)) * (1 / Real.pi * a / (a ^ 2 + (μ - x) ^ 2)) +
      (a * (a ^ 2 - b ^ 2 + μ ^ 2) / (Real.pi * D)) * (1 / Real.pi * b / (b ^ 2 + x ^ 2)) +
      (2 * a * b * μ / (Real.pi ^ 2 * D)) *
        ((μ - x) / (a ^ 2 + (μ - x) ^ 2) + x / (b ^ 2 + x ^ 2))
    dsimp only [D]
    field_simp [hpi, pow_ne_zero 2 hpi, show a ^ 2 + (μ - x) ^ 2 ≠ 0 by positivity,
      show b ^ 2 + x ^ 2 ≠ 0 by positivity, show (a + b) ^ 2 + μ ^ 2 ≠ 0 by positivity,
      hd_amb_pos.ne']; ring
  simp_rw [hdecomp]
  have hint1 := ((integrable_cauchyKernel hn).comp_sub_left μ).const_mul
    (b * (b ^ 2 - a ^ 2 + μ ^ 2) / (Real.pi * D))
  have hint2 := (integrable_cauchyKernel hl).const_mul
    (a * (a ^ 2 - b ^ 2 + μ ^ 2) / (Real.pi * D))
  have hint12 : Integrable (fun x : ℝ ↦
      (b * (b ^ 2 - a ^ 2 + μ ^ 2) / (Real.pi * D)) * cauchyKernel n (μ - x) +
      (a * (a ^ 2 - b ^ 2 + μ ^ 2) / (Real.pi * D)) * cauchyKernel l x) := hint1.add hint2
  have hint3 := (integrable_shift_cauchy_sub ha hb μ).const_mul (2 * a * b * μ / (Real.pi ^ 2 * D))
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    MeasureTheory.integral_sub_left_eq_self (cauchyKernel n) volume μ, integral_cauchyKernel hn,
    integral_cauchyKernel hl, integral_shift_cauchy_sub_eq_zero ha hb μ]
  simp only [mul_one, mul_zero, add_zero]
  unfold cauchyKernel
  rw [show (((n + l : ℕ) : ℝ) / 2) = a + b by unfold a b; push_cast; ring]
  dsimp only [D]
  field_simp [hpi, show (a + b) ^ 2 + μ ^ 2 ≠ 0 by positivity, hd_amb_pos.ne']; ring

/-! ### Fourier Transforms of $K_n$ and $g_G$, and Takahashi Operator Inversion -/

theorem integrable_sechKernel : Integrable sechKernel := by
  have hcont : Continuous sechKernel :=
    continuous_const.div
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
      fun _ ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'
  have h1 : IntegrableOn sechKernel (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0).mono'
      hcont.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_of_nonneg (sechKernel_pos x).le]; unfold sechKernel
        have hexp : Real.exp (Real.pi * x) ≤ 2 * Real.cosh (Real.pi * x) := by
          rw [Real.cosh_eq, ← neg_mul]; linarith [Real.exp_pos (-Real.pi * x)]
        calc 1 / (2 * Real.cosh (Real.pi * x))
          _ ≤ 1 / Real.exp (Real.pi * x) := one_div_le_one_div_of_le (Real.exp_pos _) hexp
          _ = Real.exp (-Real.pi * x) := by rw [one_div, ← Real.exp_neg, neg_mul])
  have h2 : IntegrableOn sechKernel (Iio 0) := by
    have hcomp := h1.comp_neg; simp only [Set.neg_Ioi, neg_zero] at hcomp
    exact hcomp.congr_fun (fun _ _ ↦ by simp [sechKernel_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← univ_eq_Iio_union_zero_Ioi]
  exact (h2.union (integrableOn_singleton (hx := by simp))).union h1

/-- Integral normalization $\int_{-\infty}^\infty \frac{1}{2\cosh(\pi x)}\,dx = \frac{1}{2}$. -/
theorem integral_sechKernel : (∫ x : ℝ, sechKernel x) = 1 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun t ↦ (1 / Real.pi) * Real.arctan (Real.exp (Real.pi * t))) (sechKernel x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (Real.pi * t)) (Real.exp (Real.pi * x) * Real.pi) x := by
      simpa using ((hasDerivAt_id' x).const_mul Real.pi).exp
    have h2 := ((Real.hasDerivAt_arctan (Real.exp (Real.pi * x))).comp x h1).const_mul (1 / Real.pi)
    refine h2.congr_deriv ?_
    unfold sechKernel; rw [Real.cosh_eq, Real.exp_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp : Real.exp (Real.pi * x) ≠ 0 := Real.exp_ne_zero _
    have hden : 1 + Real.exp (Real.pi * x) ^ 2 ≠ 0 := by positivity
    have hcosh : 2 * ((Real.exp (Real.pi * x) + (Real.exp (Real.pi * x))⁻¹) / 2) ≠ 0 := by
      have : 0 < Real.exp (Real.pi * x) + (Real.exp (Real.pi * x))⁻¹ := by positivity
      linarith
    field_simp; ring
  have ht_pos : Tendsto (fun t ↦ (1 / Real.pi) * Real.arctan (Real.exp (Real.pi * t)))
      atTop (𝓝 ((1 / Real.pi) * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos))).const_mul _
  have ht_neg : Tendsto (fun t ↦ (1 / Real.pi) * Real.arctan (Real.exp (Real.pi * t)))
      atBot (𝓝 ((1 / Real.pi) * 0)) := by
    have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
    have h2 := ((Real.continuous_arctan.tendsto 0).comp h1).const_mul (1 / Real.pi)
    simpa [Function.comp_def] using h2
  rw [integral_of_hasDerivAt_of_tendsto hd integrable_sechKernel ht_neg ht_pos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma integrable_exp_neg_pi_abs : Integrable (fun x : ℝ ↦ Real.exp (-Real.pi * |x|)) := by
  have hp := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0
  have hn := integrableOn_exp_mul_Iic Real.pi_pos 0
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact (hn.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic).union
    (hp.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi)

/-- Fourier transform of the exponentially decaying symmetric kernel $x \mapsto e^{-\pi |x|}$
is $K_1(\xi) = \frac{2/\pi}{1 + 4\xi^2}$. -/
theorem fourier_exp_neg_pi_abs (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-Real.pi * |x|) : ℂ)) ξ = (cauchyKernel 1 ξ : ℂ) := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Real.fourier_eq]
  have hint : Integrable (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • (Real.exp (-Real.pi * |x|) : ℂ)) :=
    (Real.fourierIntegral_convergent_iff ξ).2 integrable_exp_neg_pi_abs.ofReal
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hpos_int : (∫ x in Ioi (0 : ℝ), 𝐞 (-inner ℝ x ξ) • (Real.exp (-Real.pi * |x|) : ℂ)) =
      1 / ((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • (Real.exp (-Real.pi * |x|) : ℂ))
        (fun x : ℝ ↦ Complex.exp ((-((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))) * x))
        (Ioi 0) := fun x hx ↦ by
      dsimp only; rw [abs_of_pos hx]
      change (𝐞 (-inner ℝ x ξ) : ℂ) * (Real.exp (-Real.pi * x) : ℂ) = _
      rw [Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi (by simp [Real.pi_pos])]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hd : -((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [Real.pi_ne_zero] at hre
    field_simp [hd]
  have hneg_int : (∫ x in Iic (0 : ℝ), 𝐞 (-inner ℝ x ξ) • (Real.exp (-Real.pi * |x|) : ℂ)) =
      1 / ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • (Real.exp (-Real.pi * |x|) : ℂ))
        (fun x : ℝ ↦ Complex.exp (((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * x))
        (Iic 0) := fun x hx ↦ by
      dsimp only; rw [abs_of_nonpos hx]
      change (𝐞 (-inner ℝ x ξ) : ℂ) * (Real.exp (-Real.pi * -x) : ℂ) = _
      rw [Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_exp_mul_complex_Iic (by simp [Real.pi_pos])]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [hneg_int, hpos_int]; unfold cauchyKernel; push_cast
  have hd1 : (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [Real.pi_ne_zero] at hre
  have hd2 : (Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [Real.pi_ne_zero] at hre
  have hd3 : ((1 : ℂ) / 2) ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have hcast : ((1 : ℂ) / 2) ^ 2 + (ξ : ℂ) ^ 2 = (((1 / 2 : ℝ) ^ 2 + ξ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_eq_zero] at h; nlinarith [sq_nonneg ξ]
  have hd1' : 1 - Complex.I * (ξ : ℂ) * 2 ≠ 0 :=
    fun h ↦ hd1 (by linear_combination (Real.pi : ℂ) * h)
  have hd2' : 1 + Complex.I * (ξ : ℂ) * 2 ≠ 0 :=
    fun h ↦ hd2 (by linear_combination (Real.pi : ℂ) * h)
  have hd1'' : 1 - 2 * Complex.I * (ξ : ℂ) ≠ 0 := fun h ↦ hd1' (by linear_combination h)
  have hd2'' : 1 + 2 * Complex.I * (ξ : ℂ) ≠ 0 := fun h ↦ hd2' (by linear_combination h)
  have hd3' : 1 + (ξ : ℂ) ^ 2 * 4 ≠ 0 := fun h ↦ hd3 (by linear_combination (1 / 4 : ℂ) * h)
  have hd3'' : 1 + 2 ^ 2 * (ξ : ℂ) ^ 2 ≠ 0 := fun h ↦ hd3' (by linear_combination h)
  have hprod : (1 - 2 * Complex.I * (ξ : ℂ)) * (1 + 2 * Complex.I * (ξ : ℂ)) =
      1 + 2 ^ 2 * (ξ : ℂ) ^ 2 := by linear_combination -(4 * (ξ : ℂ) ^ 2) * Complex.I_sq
  field_simp [hpi_c, hd1, hd2, hd3, hd1', hd2', hd1'', hd2'', hd3', hd3'']
  rw [mul_assoc 2 (1 - 2 * Complex.I * (ξ : ℂ)) _, hprod]; ring

/-- Fourier transform of $K_1$ is $\mathcal{F}(K_1)(\xi) = e^{-\pi |\xi|}$. -/
theorem fourier_cauchyKernel_one (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) ξ = (Real.exp (-Real.pi * |ξ|) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-Real.pi * |x|) : ℂ)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hFf : 𝓕 f = fun x : ℝ ↦ (cauchyKernel 1 x : ℂ) := funext fourier_exp_neg_pi_abs
  have hinv := hf_cont.fourierInv_fourier_eq integrable_exp_neg_pi_abs.ofReal
    (hFf ▸ (integrable_cauchyKernel le_rfl).ofReal)
  rw [← hFf, show 𝓕 (𝓕 f) ξ = 𝓕⁻ (𝓕 f) (-ξ) by rw [Real.fourierInv_eq_fourier_neg, neg_neg],
    congrFun hinv (-ξ)]
  simp [f]

/-- Fourier transform of $K_n$ ($n \ge 1$) is $\mathcal{F}(K_n)(\xi) = e^{-\pi n |\xi|}$. -/
theorem fourier_cauchyKernel :
    ∀ (n : ℕ), 1 ≤ n → ∀ (ξ : ℝ),
      𝓕 (fun x : ℝ ↦ (cauchyKernel n x : ℂ)) ξ =
        (Real.exp (-Real.pi * (n : ℝ) * |ξ|) : ℂ)
  | 0, h1, _ => by omega
  | 1, _, ξ => by simpa using fourier_cauchyKernel_one ξ
  | n + 2, _, ξ => by
    have hconv : (fun x : ℝ ↦ (cauchyKernel (n + 2) x : ℂ)) =
        (fun x : ℝ ↦ (cauchyKernel (n + 1) x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) := by
      ext x; rw [MeasureTheory.convolution_eq_swap]
      simp only [ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
      rw [← integral_cauchyKernel_mul_cauchyKernel (by omega) le_rfl x]
      exact integral_ofReal.symm
    have hFconv :
        𝓕 ((fun x : ℝ ↦ (cauchyKernel (n + 1) x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ))) ξ =
        𝓕 (fun x : ℝ ↦ (cauchyKernel (n + 1) x : ℂ)) ξ *
          𝓕 (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) ξ :=
      Real.fourier_mul_convolution_eq ((integrable_cauchyKernel (by omega)).ofReal)
        ((integrable_cauchyKernel le_rfl).ofReal) ξ
    rw [hconv, hFconv, fourier_cauchyKernel (n + 1) (by omega) ξ, fourier_cauchyKernel_one ξ,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; push_cast; ring

/-! ### Fusion Kernels $A_{nm}$ and $Y_{m,n}$, TBA Asymptotics, and Telescoping Shifts -/

/-- Fusion kernel $Y_{m, n}(x) = \sum_{l=1}^{\min(m, n)} K_{m + n + 1 - 2l}(x)$
(Eq. (581)). -/
noncomputable def kernelY (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (min m n), cauchyKernel (m + n + 1 - 2 * l) x

theorem kernelY_def (m n : ℕ) (x : ℝ) :
    kernelY m n x = ∑ l ∈ Finset.Icc 1 (min m n), cauchyKernel (m + n + 1 - 2 * l) x := by
  unfold kernelY; exact (zero_add _).symm.trans (zero_add _)

/-- Complex continuation $Y_{m, n}^{\mathbb{C}}(z) =
\sum_{l=1}^{\min(m, n)} K_{m + n + 1 - 2l}^{\mathbb{C}}(z)$ of the fusion kernel. -/
noncomputable def kernelYComplex (m n : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 (min m n), cauchyKernelComplex (m + n + 1 - 2 * l) z

theorem kernelYComplex_def (m n : ℕ) (z : ℂ) :
    kernelYComplex m n z =
      ∑ l ∈ Finset.Icc 1 (min m n), cauchyKernelComplex (m + n + 1 - 2 * l) z := by
  unfold kernelYComplex; exact (zero_add _).symm.trans (zero_add _)

@[simp]
theorem kernelY_zero_left (n : ℕ) (x : ℝ) : kernelY 0 n x = 0 := by
  simp [kernelY]

@[simp]
theorem kernelY_zero_right (m : ℕ) (x : ℝ) : kernelY m 0 x = 0 := by
  simp [kernelY]

@[simp]
theorem kernelYComplex_zero_left (n : ℕ) (z : ℂ) : kernelYComplex 0 n z = 0 := by
  simp [kernelYComplex]

@[simp]
theorem kernelYComplex_zero_right (m : ℕ) (z : ℂ) : kernelYComplex m 0 z = 0 := by
  simp [kernelYComplex]

theorem kernelY_symm (m n : ℕ) (x : ℝ) : kernelY m n x = kernelY n m x := by
  unfold kernelY
  rw [min_comm m n, add_comm m n]

/-- First-row fusion kernel identity $Y_{1, n}(x) = K_n(x)$ for $n \ge 1$ (Eq. (583)). -/
theorem kernelY_one_left {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    kernelY 1 n x = cauchyKernel n x := by
  unfold kernelY
  have hmin : min 1 n = 1 := min_eq_left hn
  rw [hmin, Finset.Icc_self, Finset.sum_singleton]
  congr 1
  omega

/-- First-column fusion kernel identity $Y_{n, 1}(x) = K_n(x)$ for $n \ge 1$. -/
theorem kernelY_one_right {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    kernelY n 1 x = cauchyKernel n x := by
  rw [kernelY_symm, kernelY_one_left hn]

/-- Tridiagonal Takahashi TBA operator acting on a sequence of string functions
$\eta : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ (with $\eta_0 = 0$) at level $n \ge 1$:
$(T_{\mathrm{TBA}} \eta)_n(\lambda) = -\frac{2\pi}{T}\frac{\delta_{n, 1}}{\cosh(\pi\lambda)} +
(G \ln(1 + \eta_{n+1}))(\lambda) + (G \ln(1 + \eta_{n-1}))(\lambda)$ (Eq. `\eqref{TBA}`). -/
noncomputable def takahashiTBArhs (T : ℝ) (η : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  (if n = 1 then -(2 * Real.pi / T) * (1 / Real.cosh (Real.pi * lam)) else 0) +
    (∫ μ : ℝ, sechKernel (lam - μ) * Real.log (1 + η (n + 1) μ)) +
    (if n = 1 then 0 else ∫ μ : ℝ, sechKernel (lam - μ) * Real.log (1 + η (n - 1) μ))

theorem takahashiTBArhs_def (T : ℝ) (η : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    takahashiTBArhs T η n lam =
      (if n = 1 then -(2 * Real.pi / T) * (1 / Real.cosh (Real.pi * lam)) else 0) +
        (∫ μ : ℝ, sechKernel (lam - μ) * Real.log (1 + η (n + 1) μ)) +
        (if n = 1 then 0 else ∫ μ : ℝ, sechKernel (lam - μ) * Real.log (1 + η (n - 1) μ)) := by
  unfold takahashiTBArhs; exact (zero_add _).symm.trans (zero_add _)

/-- Cauchy convolution operator $[n] g(\mu) = (K_n * g)(\mu)$ (Eqs. (496), (507)):
for $n = 0$, $[0]$ is the Dirac delta identity $[0] g(\mu) = g(\mu)$; for $n \ge 1$,
$[n] g(\mu) = \int_{-\infty}^\infty K_n(\mu - \lambda) g(\lambda)\,d\lambda$. -/
noncomputable def cauchyConv (n : ℕ) (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  if n = 0 then g μ else ∫ lam : ℝ, cauchyKernel n (μ - lam) * g lam

theorem cauchyConv_def (n : ℕ) (g : ℝ → ℝ) (μ : ℝ) :
    cauchyConv n g μ = if n = 0 then g μ else ∫ lam : ℝ, cauchyKernel n (μ - lam) * g lam := by
  unfold cauchyConv; exact (zero_add _).symm.trans (zero_add _)

@[simp]
theorem cauchyConv_zero (g : ℝ → ℝ) (μ : ℝ) : cauchyConv 0 g μ = g μ := by
  simp [cauchyConv]

/-- Scattering convolution operator $A_{nm} = [|n - m|] + 2[|n - m| + 2] + \dots +
2[n + m - 2] + [n + m]$ acting on a rapidity function $g$ (Eq. (496)). -/
noncomputable def kernelAOp (n m : ℕ) (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (min n m),
    (cauchyConv (n + m - 2 * l) g μ + cauchyConv (n + m + 2 - 2 * l) g μ)

theorem kernelAOp_def (n m : ℕ) (g : ℝ → ℝ) (μ : ℝ) :
    kernelAOp n m g μ =
      ∑ l ∈ Finset.Icc 1 (min n m),
        (cauchyConv (n + m - 2 * l) g μ + cauchyConv (n + m + 2 - 2 * l) g μ) := by
  unfold kernelAOp; exact (zero_add _).symm.trans (zero_add _)

private lemma continuous_cauchyKernel {n : ℕ} (hn : 1 ≤ n) : Continuous (cauchyKernel n) := by
  refine Continuous.div continuous_const (continuous_const.add (continuous_id.pow 2)) fun x ↦ ?_
  have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

private lemma integrable_cauchyKernel_mul {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {C : ℝ}
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ x, |g x| ≤ C) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ cauchyKernel n (μ - x) * g x) :=
  (((integrable_cauchyKernel hn).comp_sub_left μ).bdd_mul hg_m
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_b x)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma abs_cauchyConv_le (n : ℕ) {g : ℝ → ℝ} {C : ℝ}
    (hg_b : ∀ x, |g x| ≤ C) (μ : ℝ) : |cauchyConv n g μ| ≤ C := by
  unfold cauchyConv; split_ifs with h0
  · exact hg_b μ
  · have hn : 1 ≤ n := by omega
    calc |∫ x : ℝ, cauchyKernel n (μ - x) * g x|
      _ ≤ ∫ x : ℝ, |cauchyKernel n (μ - x) * g x| := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun x ↦ cauchyKernel n (μ - x) * g x)
      _ ≤ ∫ x : ℝ, cauchyKernel n (μ - x) * C :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((integrable_cauchyKernel hn).comp_sub_left μ).mul_const C)
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [abs_mul, abs_of_pos (cauchyKernel_pos hn _)]
            exact mul_le_mul_of_nonneg_left (hg_b x) (cauchyKernel_pos hn _).le)
      _ = C := by
        rw [MeasureTheory.integral_mul_const,
          MeasureTheory.integral_sub_left_eq_self (cauchyKernel n) volume μ,
          integral_cauchyKernel hn, one_mul]

private lemma cauchyConv_of_pos {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (μ : ℝ) :
    cauchyConv n g μ = ∫ lam : ℝ, cauchyKernel n (μ - lam) * g lam := by
  unfold cauchyConv; exact ite_eq_right_iff.mpr (fun h ↦ by omega)

private lemma cauchyConv_comp (a b : ℕ) {g : ℝ → ℝ} {C : ℝ}
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ x, |g x| ≤ C) (μ : ℝ) :
    cauchyConv a (cauchyConv b g) μ = cauchyConv (a + b) g μ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha; · simp [cauchyConv]
  rcases Nat.eq_zero_or_pos b with rfl | hb; · simp [cauchyConv]
  have h1 : cauchyConv a (cauchyConv b g) μ =
      ∫ y : ℝ, ∫ x : ℝ, cauchyKernel a (μ - y) * (cauchyKernel b (y - x) * g x) := by
    rw [cauchyConv_of_pos ha]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [cauchyConv_of_pos hb, MeasureTheory.integral_const_mul])
  have hma : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cauchyKernel a (μ - p.1))
      (volume.prod volume) :=
    ((continuous_cauchyKernel ha).comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
  have hmb : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cauchyKernel b (p.1 - p.2))
      (volume.prod volume) :=
    ((continuous_cauchyKernel hb).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ cauchyKernel a (μ - p.1) * (cauchyKernel b (p.1 - p.2) * g p.2))
      (volume.prod volume) :=
    hma.mul (hmb.mul hg_m.comp_snd)
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ cauchyKernel a (μ - p.1) * (cauchyKernel b (p.1 - p.2) * g p.2))
      (volume.prod volume) :=
    (MeasureTheory.integrable_prod_iff hmeas).2
      ⟨Filter.Eventually.of_forall fun y ↦ by
          dsimp only; exact (integrable_cauchyKernel_mul hb hg_m hg_b y).const_mul _,
        (((integrable_cauchyKernel ha).comp_sub_left μ).mul_const C).mono'
          hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
            calc ∫ x : ℝ, ‖cauchyKernel a (μ - y) * (cauchyKernel b (y - x) * g x)‖
              _ ≤ ∫ x : ℝ, cauchyKernel a (μ - y) * (cauchyKernel b (y - x) * C) :=
                MeasureTheory.integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  ((((integrable_cauchyKernel hb).comp_sub_left y).mul_const C).const_mul _)
                  (Filter.Eventually.of_forall fun x ↦ by
                    dsimp only
                    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyKernel_pos ha _),
                      abs_of_pos (cauchyKernel_pos hb _)]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hg_b x) (cauchyKernel_pos hb _).le)
                      (cauchyKernel_pos ha _).le)
              _ = cauchyKernel a (μ - y) * C := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
                  MeasureTheory.integral_sub_left_eq_self (cauchyKernel b) volume y,
                  integral_cauchyKernel hb, one_mul])⟩
  rw [h1, MeasureTheory.integral_integral_swap hprod_int, cauchyConv_of_pos (by omega)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [show (fun y : ℝ ↦ cauchyKernel a (μ - y) * (cauchyKernel b (y - x) * g x)) =
      fun y : ℝ ↦ (cauchyKernel a ((μ - x) - (y - x)) * cauchyKernel b (y - x)) * g x by
        ext y; rw [sub_sub_sub_cancel_right, mul_assoc],
    MeasureTheory.integral_mul_const,
    MeasureTheory.integral_sub_right_eq_self
      (fun u ↦ cauchyKernel a ((μ - x) - u) * cauchyKernel b u) x,
    integral_cauchyKernel_mul_cauchyKernel ha hb (μ - x)]

private lemma aestronglyMeasurable_cauchyConv (k : ℕ) {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g volume) : AEStronglyMeasurable (cauchyConv k g) volume := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : cauchyConv 0 g = g := funext (cauchyConv_zero g)
    rwa [h0]
  · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cauchyKernel k (p.1 - p.2))
        (volume.prod volume) :=
      ((continuous_cauchyKernel hk).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [show cauchyConv k g = fun x ↦ ∫ y : ℝ, cauchyKernel k (x - y) * g y from
      funext (cauchyConv_of_pos hk g)]
    exact (hm.mul hg_m.comp_snd).integral_prod_right'

/-- Exact operator-fusion difference for the scattering kernel $A_{nm}$ (Eqs. (496), (557)–(567)):
for $n, m \ge 1$ and bounded measurable $g$, $([n+1] A_{n,m} - [n] A_{n+1,m}) g$ vanishes
identically for $m \le n$ and equals $-([m-1] + [m+1]) g$ for $m > n$. -/
theorem cauchyConv_kernelAOp_diff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {g : ℝ → ℝ} {C : ℝ} (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ x, |g x| ≤ C) (μ : ℝ) :
    cauchyConv (n + 1) (kernelAOp n m g) μ - cauchyConv n (kernelAOp (n + 1) m g) μ =
      if m ≤ n then 0 else -(cauchyConv (m - 1) g μ + cauchyConv (m + 1) g μ) := by
  have hlin : ∀ (a p q : ℕ), 1 ≤ a →
      cauchyConv a (kernelAOp p q g) μ = ∑ l ∈ Finset.Icc 1 (min p q),
        (cauchyConv (a + (p + q - 2 * l)) g μ + cauchyConv (a + (p + q + 2 - 2 * l)) g μ) := by
    intro a p q ha
    rw [cauchyConv_of_pos ha]
    have hi : ∀ k, Integrable (fun x : ℝ ↦ cauchyKernel a (μ - x) * cauchyConv k g x) := fun k ↦
      integrable_cauchyKernel_mul ha (aestronglyMeasurable_cauchyConv k hg_m)
        (abs_cauchyConv_le k hg_b) μ
    have hi_add : ∀ l ∈ Finset.Icc 1 (min p q), Integrable (fun x : ℝ ↦
        cauchyKernel a (μ - x) * cauchyConv (p + q - 2 * l) g x +
          cauchyKernel a (μ - x) * cauchyConv (p + q + 2 - 2 * l) g x) :=
      fun _ _ ↦ (hi _).add (hi _)
    have hsum_eq : (fun x : ℝ ↦ cauchyKernel a (μ - x) * kernelAOp p q g x) =
        fun x : ℝ ↦ ∑ l ∈ Finset.Icc 1 (min p q),
          (cauchyKernel a (μ - x) * cauchyConv (p + q - 2 * l) g x +
            cauchyKernel a (μ - x) * cauchyConv (p + q + 2 - 2 * l) g x) := by
      ext x; unfold kernelAOp; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
    rw [hsum_eq, MeasureTheory.integral_finsetSum _ hi_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [MeasureTheory.integral_add (hi _) (hi _),
      ← cauchyConv_of_pos ha, ← cauchyConv_of_pos ha,
      cauchyConv_comp a _ hg_m hg_b μ, cauchyConv_comp a _ hg_m hg_b μ]
  rw [hlin (n + 1) n m (by omega), hlin n (n + 1) m hn]
  split_ifs with hmn
  · rw [Nat.min_eq_right hmn, Nat.min_eq_right (by omega), sub_eq_zero]
    exact Finset.sum_congr rfl fun l hl ↦ by
      simp only [Finset.mem_Icc] at hl; congr 1 <;> congr 1 <;> omega
  · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), hIcc, Finset.sum_insert (by simp)]
    have hsame :
        (∑ l ∈ Finset.Icc 1 n, (cauchyConv (n + 1 + (n + m - 2 * l)) g μ +
            cauchyConv (n + 1 + (n + m + 2 - 2 * l)) g μ)) =
        ∑ l ∈ Finset.Icc 1 n, (cauchyConv (n + (n + 1 + m - 2 * l)) g μ +
            cauchyConv (n + (n + 1 + m + 2 - 2 * l)) g μ) :=
      Finset.sum_congr rfl fun l hl ↦ by
        simp only [Finset.mem_Icc] at hl; congr 1 <;> congr 1 <;> omega
    rw [hsame, show n + (n + 1 + m - 2 * (n + 1)) = m - 1 by omega,
      show n + (n + 1 + m + 2 - 2 * (n + 1)) = m + 1 by omega]; ring

private lemma cauchyKernel_le_two_div_pi {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |cauchyKernel n x| ≤ 2 / Real.pi := by
  rw [abs_of_pos (cauchyKernel_pos hn x)]; unfold cauchyKernel
  have hpi := Real.pi_pos; have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc 1 / Real.pi * ((n : ℝ) / 2) / (((n : ℝ) / 2) ^ 2 + x ^ 2)
    _ ≤ 1 / Real.pi * ((n : ℝ) / 2) / ((n : ℝ) / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg x))
    _ = 2 / (Real.pi * (n : ℝ)) := by field_simp [hpi.ne', (by linarith : (n : ℝ) ≠ 0)]
    _ ≤ 2 / (Real.pi * 1) := by gcongr
    _ = 2 / Real.pi := by ring

/-- **Large-$n$ magnetic-field asymptotic limit of the TBA functions** (Eq. `\eqref{TBA limit}`,
lines 557–568): for any solution $\eta : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of the
pre-TBA integral equation `\eqref{pre TBA}` (line 542) with $\ln(1 + \eta_m^{-1})$ measurable and
uniformly bounded by a summable sequence $M : \mathbb{N} \to \mathbb{R}$,
$$\lim_{n \to \infty} \left\{ ([n + 1]\ln(1 + \eta_n))(\mu) -
([n]\ln(1 + \eta_{n + 1}))(\mu) \right\} = -\frac{H}{T}.$$ -/
theorem tba_large_n_asymptotic_diff (H T : ℝ) (hT : T ≠ 0) (η : ℕ → ℝ → ℝ) (M : ℕ → ℝ)
    (hM_sum : Summable M)
    (hη_meas : ∀ m ≥ 1, AEStronglyMeasurable (fun x ↦ Real.log (1 + (η m x)⁻¹)) volume)
    (hη_bdd : ∀ m ≥ 1, ∀ x, |Real.log (1 + (η m x)⁻¹)| ≤ M m)
    (hpreTBA : ∀ n ≥ 1, ∀ lam,
      Real.log (1 + η n lam) = ((n : ℝ) * H - 4 * Real.pi * cauchyKernel n lam) / T +
        ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (fun x ↦ Real.log (1 + (η m x)⁻¹)) lam)
    (μ : ℝ) :
    Tendsto (fun n : ℕ ↦
      cauchyConv (n + 1) (fun x ↦ Real.log (1 + η n x)) μ -
        cauchyConv n (fun x ↦ Real.log (1 + η (n + 1) x)) μ)
      atTop (𝓝 (-H / T)) := by
  let g : ℕ → ℝ → ℝ := fun m x ↦ Real.log (1 + (η m x)⁻¹)
  let M' : ℕ → ℝ := fun m ↦ if m = 0 then 0 else M m
  have hM_nn : ∀ m, 0 ≤ M' m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [M']
    · simpa [M', hm.ne'] using (abs_nonneg _).trans (hη_bdd m hm 0)
  have hM'_sum : Summable M' :=
    hM_sum.congr_cofinite (Filter.eventually_cofinite.2
      ((Set.finite_singleton 0).subset fun m hm ↦ by
        simp only [Set.mem_singleton_iff]
        by_contra h0; exact hm (by simp [M', h0])))
  have hA_meas : ∀ n m, 1 ≤ m → AEStronglyMeasurable (kernelAOp n m (g m)) volume := fun _ m hm ↦
    Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
      (aestronglyMeasurable_cauchyConv _ (hη_meas m hm)).add
        (aestronglyMeasurable_cauchyConv _ (hη_meas m hm))
  have hA_bdd : ∀ n ≥ 1, ∀ m ≥ 1, ∀ x, |kernelAOp n m (g m) x| ≤ 2 * (n : ℝ) * M' m := by
    intro n _ m hm x
    have hMm : M' m = M m := ite_eq_right_iff.mpr (fun h ↦ by omega)
    rw [hMm]
    calc |∑ l ∈ Finset.Icc 1 (min n m),
          (cauchyConv (n + m - 2 * l) (g m) x + cauchyConv (n + m + 2 - 2 * l) (g m) x)|
      _ ≤ ∑ _l ∈ Finset.Icc 1 (min n m), (M m + M m) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (abs_add_le _ _).trans (add_le_add (abs_cauchyConv_le _ (hη_bdd m hm) x)
            (abs_cauchyConv_le _ (hη_bdd m hm) x)))
      _ = ((min n m : ℕ) : ℝ) * (2 * M m) := by rw [Finset.sum_const, Nat.card_Icc]; simp; ring
      _ ≤ (n : ℝ) * (2 * M m) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left n m))
          (by linarith [hMm ▸ hM_nn m])
      _ = 2 * (n : ℝ) * M m := by ring
  have hconv_step : ∀ {a n : ℕ}, 1 ≤ a → 1 ≤ n →
      cauchyConv a (fun x ↦ Real.log (1 + η n x)) μ =
        ((n : ℝ) * H - 4 * Real.pi * cauchyKernel (a + n) μ) / T +
          ∑' m : ℕ, if m = 0 then 0 else cauchyConv a (kernelAOp n m (g m)) μ := by
    intro a n ha hn
    have hfun : (fun x ↦ Real.log (1 + η n x)) =
        fun x ↦ ((n : ℝ) * H / T - (4 * Real.pi / T) * cauchyKernel n x) +
          ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x := by
      ext x; rw [hpreTBA n hn x]; ring
    have hF_int : ∀ m : ℕ, Integrable
        (fun x ↦ cauchyKernel a (μ - x) * if m = 0 then 0 else kernelAOp n m (g m) x) := fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
      simpa [hm.ne'] using integrable_cauchyKernel_mul ha (hA_meas n m hm) (hA_bdd n hn m hm) μ
    have hF_sum : Summable (fun m : ℕ ↦
        ∫ x : ℝ, ‖cauchyKernel a (μ - x) * if m = 0 then 0 else kernelAOp n m (g m) x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ by
          rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
          simp only [hm.ne', ↓reduceIte]
          calc ∫ x : ℝ, ‖cauchyKernel a (μ - x) * kernelAOp n m (g m) x‖
            _ ≤ ∫ x : ℝ, cauchyKernel a (μ - x) * (2 * (n : ℝ) * M' m) :=
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (((integrable_cauchyKernel ha).comp_sub_left μ).mul_const _)
                (Filter.Eventually.of_forall fun x ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyKernel_pos ha _)]
                  exact mul_le_mul_of_nonneg_left (hA_bdd n hn m hm x) (cauchyKernel_pos ha _).le)
            _ = 2 * (n : ℝ) * M' m := by
              rw [MeasureTheory.integral_mul_const,
                MeasureTheory.integral_sub_left_eq_self (cauchyKernel a) volume μ,
                integral_cauchyKernel ha, one_mul])
        (hM'_sum.mul_left (2 * (n : ℝ)))
    have htsum_eq : (∫ x : ℝ, cauchyKernel a (μ - x) *
          ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x) =
        ∑' m : ℕ, if m = 0 then 0 else cauchyConv a (kernelAOp n m (g m)) μ := by
      rw [show (fun x : ℝ ↦ cauchyKernel a (μ - x) *
            ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x) =
          fun x : ℝ ↦ ∑' m : ℕ, cauchyKernel a (μ - x) *
            (if m = 0 then 0 else kernelAOp n m (g m) x) by ext x; rw [← tsum_mul_left],
        ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      refine tsum_congr fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp only [hm.ne', ↓reduceIte, cauchyConv_of_pos ha]
    have hS_sum : ∀ x, Summable (fun m : ℕ ↦
        ‖if m = 0 then (0 : ℝ) else kernelAOp n m (g m) x‖) := fun x ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
        simpa [hm.ne', Real.norm_eq_abs] using hA_bdd n hn m hm x)
        (hM'_sum.mul_left (2 * (n : ℝ)))
    have htsum_int : Integrable (fun x : ℝ ↦ cauchyKernel a (μ - x) *
        ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x) := by
      have hS_meas : AEStronglyMeasurable
          (fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x) volume :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun m _ ↦ by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [aestronglyMeasurable_const]
            · simpa [hm.ne'] using hA_meas n m hm)
          (Filter.Eventually.of_forall fun x ↦ (hS_sum x).of_norm.hasSum.tendsto_sum_nat)
      refine integrable_cauchyKernel_mul ha hS_meas (fun x ↦
        (norm_tsum_le_tsum_norm (hS_sum x)).trans ((hS_sum x).tsum_le_tsum (fun m ↦ by
          rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
          simpa [hm.ne', Real.norm_eq_abs] using hA_bdd n hn m hm x)
          (hM'_sum.mul_left (2 * (n : ℝ))))) μ
    have hi1 := ((integrable_cauchyKernel ha).comp_sub_left μ).mul_const ((n : ℝ) * H / T)
    have hi2 := (integrable_cauchyKernel_mul ha (continuous_cauchyKernel hn).aestronglyMeasurable
      (cauchyKernel_le_two_div_pi hn) μ).const_mul (4 * Real.pi / T)
    have hdrv_eq : (fun x : ℝ ↦ cauchyKernel a (μ - x) *
          ((n : ℝ) * H / T - (4 * Real.pi / T) * cauchyKernel n x)) =
        fun x : ℝ ↦ cauchyKernel a (μ - x) * ((n : ℝ) * H / T) -
          (4 * Real.pi / T) * (cauchyKernel a (μ - x) * cauchyKernel n x) := by ext x; ring
    rw [hfun, cauchyConv_of_pos ha, show (fun x : ℝ ↦ cauchyKernel a (μ - x) *
          (((n : ℝ) * H / T - (4 * Real.pi / T) * cauchyKernel n x) +
            ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x)) =
        fun x : ℝ ↦ cauchyKernel a (μ - x) *
            ((n : ℝ) * H / T - (4 * Real.pi / T) * cauchyKernel n x) +
          cauchyKernel a (μ - x) *
            ∑' m : ℕ, if m = 0 then 0 else kernelAOp n m (g m) x by ext x; ring,
      MeasureTheory.integral_add (hdrv_eq ▸ hi1.sub hi2) htsum_int, htsum_eq, hdrv_eq,
      MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_mul_const,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_left_eq_self (cauchyKernel a) volume μ,
      integral_cauchyKernel ha, integral_cauchyKernel_mul_cauchyKernel ha hn μ]
    congr 1; field_simp [hT]
  have htail : Tendsto (fun n : ℕ ↦ ∑' m : ℕ,
      if m = 0 then (0 : ℝ) else if m ≤ n then 0 else
        -(cauchyConv (m - 1) (g m) μ + cauchyConv (m + 1) (g m) μ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ∑' m : ℕ,
        if m = 0 then (0 : ℝ) else if m ≤ n then 0 else
          -(cauchyConv (m - 1) (g m) μ + cauchyConv (m + 1) (g m) μ))
        atTop (𝓝 (∑' _m : ℕ, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence (hM'_sum.mul_left 2) (fun m ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with n hn; split_ifs <;> rfl))
        (Filter.Eventually.of_forall fun n m ↦ by
          rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
          simp only [hm.ne', ↓reduceIte, M']
          split_ifs
          · simp; linarith [show 0 ≤ M m by simpa [M', hm.ne'] using hM_nn m]
          · rw [Real.norm_eq_abs, abs_neg]
            exact (abs_add_le _ _).trans (by
              linarith [abs_cauchyConv_le (m - 1) (hη_bdd m hm) μ,
                abs_cauchyConv_le (m + 1) (hη_bdd m hm) μ]))
    simpa only [tsum_zero] using h0
  refine (show Tendsto (fun n : ℕ ↦ -H / T + ∑' m : ℕ,
      if m = 0 then (0 : ℝ) else if m ≤ n then 0 else
        -(cauchyConv (m - 1) (g m) μ + cauchyConv (m + 1) (g m) μ))
      atTop (𝓝 (-H / T)) by simpa only [add_zero] using tendsto_const_nhds.add htail).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hconv_step (by omega) hn, hconv_step hn (by omega)]
  have hsum1 : Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℝ) else cauchyConv (n + 1) (kernelAOp n m (g m)) μ) :=
    Summable.of_norm_bounded (hM'_sum.mul_left (2 * (n : ℝ))) fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
      simpa [hm.ne', Real.norm_eq_abs] using abs_cauchyConv_le (n + 1) (hA_bdd n hn m hm) μ
  have hsum2 : Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℝ) else cauchyConv n (kernelAOp (n + 1) m (g m)) μ) :=
    Summable.of_norm_bounded (hM'_sum.mul_left (2 * ((n + 1 : ℕ) : ℝ))) fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [M']
      simpa [hm.ne', Real.norm_eq_abs] using
        abs_cauchyConv_le n (hA_bdd (n + 1) (by omega) m hm) μ
  have hdiff_tsum : (∑' m : ℕ, if m = 0 then (0 : ℝ) else
        cauchyConv (n + 1) (kernelAOp n m (g m)) μ) -
      (∑' m : ℕ, if m = 0 then (0 : ℝ) else
        cauchyConv n (kernelAOp (n + 1) m (g m)) μ) =
      ∑' m : ℕ, if m = 0 then (0 : ℝ) else if m ≤ n then 0 else
        -(cauchyConv (m - 1) (g m) μ + cauchyConv (m + 1) (g m) μ) := by
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    simp only [hm.ne', ↓reduceIte]
    exact cauchyConv_kernelAOp_diff hn hm (hη_meas m hm) (hη_bdd m hm) μ
  have hdrv_diff : ((n : ℝ) * H - 4 * Real.pi * cauchyKernel (n + 1 + n) μ) / T -
      (((n + 1 : ℕ) : ℝ) * H - 4 * Real.pi * cauchyKernel (n + (n + 1)) μ) / T = -H / T := by
    rw [show cauchyKernel (n + 1 + n) μ = cauchyKernel (n + (n + 1)) μ by congr 1; omega]
    push_cast; field_simp [hT]; ring
  linarith [hdiff_tsum, hdrv_diff]

/-- Complex imaginary half-step recurrence for $n \ge 1$:
$K_n^{\mathbb{C}}(z + i/2) + K_n^{\mathbb{C}}(z - i/2) =
K_{n+1}^{\mathbb{C}}(z) + K_{n-1}^{\mathbb{C}}(z)$ (where $K_0^{\mathbb{C}}(z) = 0$
for $z \ne 0$). -/
theorem cauchyKernelComplex_shift_half {n : ℕ} (hn : 1 ≤ n) (z : ℂ)
    (hm1 : z + Complex.I / 2 - Complex.I * ((n : ℂ) / 2) ≠ 0)
    (hp1 : z + Complex.I / 2 + Complex.I * ((n : ℂ) / 2) ≠ 0)
    (hm2 : z - Complex.I / 2 - Complex.I * ((n : ℂ) / 2) ≠ 0)
    (hp2 : z - Complex.I / 2 + Complex.I * ((n : ℂ) / 2) ≠ 0) :
    cauchyKernelComplex n (z + Complex.I / 2) + cauchyKernelComplex n (z - Complex.I / 2) =
      cauchyKernelComplex (n + 1) z + cauchyKernelComplex (n - 1) z := by
  have e1 : z + Complex.I / 2 - Complex.I * ((n : ℂ) / 2) =
      z - Complex.I * (((n - 1 : ℕ) : ℂ) / 2) := by rw [Nat.cast_sub hn]; push_cast; ring
  have e2 : z + Complex.I / 2 + Complex.I * ((n : ℂ) / 2) =
      z + Complex.I * (((n + 1 : ℕ) : ℂ) / 2) := by push_cast; ring
  have e3 : z - Complex.I / 2 - Complex.I * ((n : ℂ) / 2) =
      z - Complex.I * (((n + 1 : ℕ) : ℂ) / 2) := by push_cast; ring
  have e4 : z - Complex.I / 2 + Complex.I * ((n : ℂ) / 2) =
      z + Complex.I * (((n - 1 : ℕ) : ℂ) / 2) := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [cauchyKernelComplex_eq_partialFraction n (z + Complex.I / 2) hm1 hp1,
    cauchyKernelComplex_eq_partialFraction n (z - Complex.I / 2) hm2 hp2,
    cauchyKernelComplex_eq_partialFraction (n + 1) z (e3 ▸ hm2) (e2 ▸ hp1)]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hz : z ≠ 0 := by
      simpa only [Nat.cast_one, show z + Complex.I / 2 - Complex.I * ((1 : ℂ) / 2) = z by ring]
        using hm1
    simp only [Nat.sub_self, cauchyKernelComplex_zero z hz, add_zero]
    rw [e1, e2, e3, e4]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, sub_zero, add_zero]; ring
  · rw [cauchyKernelComplex_eq_partialFraction (n - 1) z (e1 ▸ hm1) (e4 ▸ hp2), e1, e2, e3, e4]
    ring

private noncomputable def polePair (lam : ℝ) (x : ℂ) : ℂ :=
  ((lam : ℂ) - Complex.I * x)⁻¹ - ((lam : ℂ) + Complex.I * x)⁻¹

private lemma polePair_neg (lam : ℝ) (x : ℂ) : polePair lam (-x) = -polePair lam x := by
  unfold polePair; simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

private lemma cauchyKernelComplex_pair_eq_polePair (r : ℕ) (lam y : ℝ)
    (hm1 : (lam : ℂ) + Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2) ≠ 0)
    (hp1 : (lam : ℂ) + Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2) ≠ 0)
    (hm2 : (lam : ℂ) - Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2) ≠ 0)
    (hp2 : (lam : ℂ) - Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2) ≠ 0) :
    cauchyKernelComplex r ((lam : ℂ) + Complex.I * (y : ℂ)) +
      cauchyKernelComplex r ((lam : ℂ) - Complex.I * (y : ℂ)) =
    1 / (2 * (Real.pi : ℂ) * Complex.I) *
      (polePair lam ((r : ℂ) / 2 - (y : ℂ)) + polePair lam ((r : ℂ) / 2 + (y : ℂ))) := by
  rw [cauchyKernelComplex_eq_partialFraction r ((lam : ℂ) + Complex.I * (y : ℂ)) hm1 hp1,
    cauchyKernelComplex_eq_partialFraction r ((lam : ℂ) - Complex.I * (y : ℂ)) hm2 hp2]
  unfold polePair
  rw [show (lam : ℂ) + Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2) =
      (lam : ℂ) - Complex.I * ((r : ℂ) / 2 - (y : ℂ)) by ring,
    show (lam : ℂ) + Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2) =
      (lam : ℂ) + Complex.I * ((r : ℂ) / 2 + (y : ℂ)) by ring,
    show (lam : ℂ) - Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2) =
      (lam : ℂ) - Complex.I * ((r : ℂ) / 2 + (y : ℂ)) by ring,
    show (lam : ℂ) - Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2) =
      (lam : ℂ) + Complex.I * ((r : ℂ) / 2 - (y : ℂ)) by ring]
  ring

private lemma polePair_telescope_sum (n : ℕ) (lam delta : ℝ) :
    ∀ (M : ℕ),
      (∑ l ∈ Finset.Icc 1 (M + 1),
        (polePair lam (((n + M + 2 - 2 * l : ℤ) : ℂ) / 2 - (delta : ℂ)) +
          polePair lam (((n + M + 2 - 2 * l : ℤ) : ℂ) / 2 + (delta : ℂ)))) -
      (∑ l ∈ Finset.Icc 1 M,
        (polePair lam (((n + M + 1 - 2 * l : ℤ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
          polePair lam (((n + M + 1 - 2 * l : ℤ) : ℂ) / 2 + ((1 / 2 - delta : ℝ) : ℂ)))) =
      polePair lam (((n : ℂ) - (M : ℂ)) / 2 - (delta : ℂ)) +
        polePair lam (((n : ℂ) + (M : ℂ)) / 2 + (delta : ℂ))
  | 0 => by
    rw [Finset.Icc_self 1, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_singleton,
      Finset.sum_empty, sub_zero]
    push_cast; ring_nf
  | M + 1 => by
    have hIccA : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIccB : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshiftA :
        (∑ x ∈ Finset.Icc 1 (M + 1),
          (polePair lam (((n + ↑(M + 1) + 2 - 2 * x : ℤ) : ℂ) / 2 - (delta : ℂ)) +
            polePair lam (((n + ↑(M + 1) + 2 - 2 * x : ℤ) : ℂ) / 2 + (delta : ℂ)))) =
        ∑ l ∈ Finset.Icc 1 (M + 1),
          (polePair lam (((n + 1 + M + 2 - 2 * l : ℤ) : ℂ) / 2 - (delta : ℂ)) +
            polePair lam (((n + 1 + M + 2 - 2 * l : ℤ) : ℂ) / 2 + (delta : ℂ))) :=
      Finset.sum_congr rfl fun _ _ ↦ by congr 1 <;> (congr 1; push_cast; ring)
    have hshiftB :
        (∑ x ∈ Finset.Icc 1 M,
          (polePair lam (((n + ↑(M + 1) + 1 - 2 * x : ℤ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
            polePair lam (((n + ↑(M + 1) + 1 - 2 * x : ℤ) : ℂ) / 2 +
              ((1 / 2 - delta : ℝ) : ℂ)))) =
        ∑ l ∈ Finset.Icc 1 M,
          (polePair lam (((n + 1 + M + 1 - 2 * l : ℤ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
            polePair lam (((n + 1 + M + 1 - 2 * l : ℤ) : ℂ) / 2 +
              ((1 / 2 - delta : ℝ) : ℂ))) :=
      Finset.sum_congr rfl fun _ _ ↦ by congr 1 <;> (congr 1; push_cast; ring)
    have hnotmemA : (M + 2) ∉ Finset.Icc 1 (M + 1) := by simp only [Finset.mem_Icc]; omega
    have hnotmemB : (M + 1) ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
    rw [hIccA, Finset.sum_insert hnotmemA, hshiftA, hIccB]
    simp only [Finset.sum_insert hnotmemB]; rw [hshiftB]
    have ih := polePair_telescope_sum (n + 1) lam delta M
    have hbotA :
        polePair lam (((n + (M + 1) + 2 - 2 * (M + 2) : ℤ) : ℂ) / 2 - (delta : ℂ)) +
          polePair lam (((n + (M + 1) + 2 - 2 * (M + 2) : ℤ) : ℂ) / 2 + (delta : ℂ)) =
        polePair lam (((n : ℂ) - ((M + 1 : ℕ) : ℂ)) / 2 - (delta : ℂ)) +
          polePair lam (((n : ℂ) - ((M + 1 : ℕ) : ℂ)) / 2 + (delta : ℂ)) := by
      congr 1 <;> (congr 1; push_cast; ring)
    have hbotB :
        polePair lam (((n + (M + 1) + 1 - 2 * (M + 1) : ℤ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
          polePair lam (((n + (M + 1) + 1 - 2 * (M + 1) : ℤ) : ℂ) / 2 +
            ((1 / 2 - delta : ℝ) : ℂ)) =
        polePair lam (((n : ℂ) - ((M + 1 : ℕ) : ℂ)) / 2 + (delta : ℂ)) +
          polePair lam (((n + 1 : ℕ) - (M : ℂ)) / 2 - (delta : ℂ)) := by
      congr 1 <;> (congr 1; push_cast; ring)
    rw [show (((n + 1 : ℕ) : ℂ) + (M : ℂ)) / 2 + (delta : ℂ) =
        (((n : ℂ) + ((M + 1 : ℕ) : ℂ)) / 2 + (delta : ℂ)) by push_cast; ring, hIccB] at ih
    simp only [Finset.sum_insert hnotmemB] at ih
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hbotA hbotB ih ⊢
    rw [← sub_add_sub_comm, hbotA, hbotB, ih]; ring

private lemma kernelYComplex_pair_eq_polePair_sum (n M : ℕ) (lam y : ℝ)
    (hne : ∀ r : ℕ, r ≤ n + M →
      ((lam : ℂ) + Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) + Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * (y : ℂ) - Complex.I * ((r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * (y : ℂ) + Complex.I * ((r : ℂ) / 2)) ≠ 0) :
    kernelYComplex n M ((lam : ℂ) + Complex.I * (y : ℂ)) +
      kernelYComplex n M ((lam : ℂ) - Complex.I * (y : ℂ)) =
    1 / (2 * (Real.pi : ℂ) * Complex.I) *
      ∑ l ∈ Finset.Icc 1 (min n M),
        (polePair lam (((n + M + 1 - 2 * l : ℕ) : ℂ) / 2 - (y : ℂ)) +
          polePair lam (((n + M + 1 - 2 * l : ℕ) : ℂ) / 2 + (y : ℂ))) := by
  unfold kernelYComplex; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_Icc] at hl
  obtain ⟨a1, a2, a3, a4⟩ := hne (n + M + 1 - 2 * l) (by omega)
  exact cauchyKernelComplex_pair_eq_polePair (n + M + 1 - 2 * l) lam y a1 a2 a3 a4

private lemma sum_Icc_polePair_antisymm (lam : ℝ) (a b N : ℕ) (y : ℂ)
    (hc : ∀ l ∈ Finset.Icc a b, a ≤ N - l ∧ N - l ≤ b ∧ l ≤ N) :
    ∑ l ∈ Finset.Icc a b,
      (polePair lam (((N - 2 * (l : ℤ)) : ℂ) / 2 - y) +
        polePair lam (((N - 2 * (l : ℤ)) : ℂ) / 2 + y)) = 0 := by
  set S := Finset.Icc a b
  set f : ℕ → ℂ := fun l ↦
    polePair lam ((((N : ℤ) - 2 * (l : ℤ)) : ℂ) / 2 - y) +
      polePair lam ((((N : ℤ) - 2 * (l : ℤ)) : ℂ) / 2 + y)
  have hbij : ∑ l ∈ S, f (N - l) = ∑ l ∈ S, f l :=
    Finset.sum_nbij' (fun l ↦ N - l) (fun l ↦ N - l)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨(hc l hl).1, (hc l hl).2.1⟩)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨(hc l hl).1, (hc l hl).2.1⟩)
      (fun l hl ↦ by have := (hc l hl).2.2; omega)
      (fun l hl ↦ by have := (hc l hl).2.2; omega) (fun _ _ ↦ rfl)
  have hpair : ∑ l ∈ S, (f l + f (N - l)) = 0 := Finset.sum_eq_zero fun l hl ↦ by
    have hsub : ((N - l : ℕ) : ℂ) = (N : ℂ) - (l : ℂ) := by
      have : ((N - l : ℕ) : ℤ) = (N : ℤ) - (l : ℤ) := Int.ofNat_sub (hc l hl).2.2
      exact_mod_cast this
    dsimp only [f]; push_cast; rw [hsub]
    rw [show ((N : ℂ) - 2 * ((N : ℂ) - (l : ℂ))) / 2 - y =
        -(((N : ℂ) - 2 * (l : ℂ)) / 2 + y) by ring,
      show ((N : ℂ) - 2 * ((N : ℂ) - (l : ℂ))) / 2 + y =
        -(((N : ℂ) - 2 * (l : ℂ)) / 2 - y) by ring, polePair_neg, polePair_neg]; ring
  rw [Finset.sum_add_distrib, hbij] at hpair
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ l ∈ S, f l = 0 by linear_combination hpair)).resolve_left
    two_ne_zero

private lemma polePair_tail_sum_zero (lam : ℝ) (n m0 : ℕ) (y : ℂ) :
    ∑ l ∈ Finset.Icc (n + 1) (m0 + 1),
      (polePair lam (((n + m0 + 2 - 2 * l : ℤ) : ℂ) / 2 - y) +
        polePair lam (((n + m0 + 2 - 2 * l : ℤ) : ℂ) / 2 + y)) = 0 := by
  rw [← sum_Icc_polePair_antisymm lam (n + 1) (m0 + 1) (n + m0 + 2) y fun l hl ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; exact ⟨by omega, by omega, by omega⟩]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1 <;> (congr 1; push_cast; ring)

private lemma polePair_tail_sum_zero' (lam : ℝ) (n m0 : ℕ) (y : ℂ) :
    ∑ l ∈ Finset.Icc (n + 1) m0,
      (polePair lam (((n + m0 + 1 - 2 * l : ℤ) : ℂ) / 2 - y) +
        polePair lam (((n + m0 + 1 - 2 * l : ℤ) : ℂ) / 2 + y)) = 0 := by
  rw [← sum_Icc_polePair_antisymm lam (n + 1) m0 (n + m0 + 1) y fun l hl ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; exact ⟨by omega, by omega, by omega⟩]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1 <;> (congr 1; push_cast; ring)

private lemma polePair_sum_nat_eq_int (lam : ℝ) (y : ℂ) (A B : ℕ) (hAB : 2 * B ≤ A) :
    (∑ l ∈ Finset.Icc 1 B,
      (polePair lam (((A - 2 * l : ℕ) : ℂ) / 2 - y) +
        polePair lam (((A - 2 * l : ℕ) : ℂ) / 2 + y))) =
    ∑ l ∈ Finset.Icc 1 B,
      (polePair lam ((((A : ℤ) - 2 * (l : ℤ)) : ℂ) / 2 - y) +
        polePair lam ((((A : ℤ) - 2 * (l : ℤ)) : ℂ) / 2 + y)) :=
  Finset.sum_congr rfl fun l hl ↦ by
    simp only [Finset.mem_Icc] at hl
    have hc : ((A - 2 * l : ℕ) : ℂ) = (((A : ℤ) - 2 * (l : ℤ)) : ℂ) := by
      have : ((A - 2 * l : ℕ) : ℤ) = (A : ℤ) - 2 * (l : ℤ) := by omega
      exact_mod_cast this
    rw [hc]

/-- **Telescoping kernel decomposition** (Eq. (647), lines 639–648):
writing $\gamma = \frac{m_0}{2} + \delta$ with $m_0 = \lfloor 2\gamma \rfloor \in \mathbb{N}$
and $\delta \in [0, 1/2)$, for every $n \in \mathbb{N}$ and $\lambda \in \mathbb{R}$,
$$K_n^{\mathbb{C}}(\lambda + i\gamma) + K_n^{\mathbb{C}}(\lambda - i\gamma) =
\sum_{v \in \{1, -1\}} Y_{n, m_0 + 1}^{\mathbb{C}}(\lambda + i v \delta) -
\sum_{v \in \{1, -1\}} Y_{n, m_0}^{\mathbb{C}}(\lambda + i v (1/2 - \delta)),$$
provided none of the shifted denominators vanish. -/
theorem cauchyKernelComplex_imag_shift_telescope (m0 n : ℕ) (lam delta : ℝ)
    (hne : ∀ r : ℕ, r ≤ n + m0 + 2 →
      ((lam : ℂ) + Complex.I * (delta - (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) + Complex.I * (delta + (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * (delta - (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * (delta + (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) + Complex.I * ((1 / 2 : ℂ) - delta - (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) + Complex.I * ((1 / 2 : ℂ) - delta + (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * ((1 / 2 : ℂ) - delta - (r : ℂ) / 2)) ≠ 0 ∧
      ((lam : ℂ) - Complex.I * ((1 / 2 : ℂ) - delta + (r : ℂ) / 2)) ≠ 0) :
    cauchyKernelComplex n ((lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ))) +
      cauchyKernelComplex n ((lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ))) =
    (kernelYComplex n (m0 + 1) ((lam : ℂ) + Complex.I * (delta : ℂ)) +
      kernelYComplex n (m0 + 1) ((lam : ℂ) - Complex.I * (delta : ℂ))) -
    (kernelYComplex n m0 ((lam : ℂ) + Complex.I * ((1 / 2 : ℂ) - (delta : ℂ))) +
      kernelYComplex n m0 ((lam : ℂ) - Complex.I * ((1 / 2 : ℂ) - (delta : ℂ)))) := by
  have hY1 := kernelYComplex_pair_eq_polePair_sum n (m0 + 1) lam delta fun r hr ↦ by
    obtain ⟨a1, a2, a3, a4, _⟩ := hne r (by omega)
    exact ⟨by convert a1 using 1; ring, by convert a2 using 1; ring,
      by convert a4 using 1; ring, by convert a3 using 1; ring⟩
  have hY0 := kernelYComplex_pair_eq_polePair_sum n m0 lam (1 / 2 - delta) fun r hr ↦ by
    obtain ⟨_, _, _, _, b1, b2, b3, b4⟩ := hne r (by omega)
    exact ⟨by convert b1 using 1; push_cast; ring, by convert b2 using 1; push_cast; ring,
      by convert b4 using 1; push_cast; ring, by convert b3 using 1; push_cast; ring⟩
  have hY0' :
      kernelYComplex n m0 ((lam : ℂ) + Complex.I * ((1 / 2 : ℂ) - (delta : ℂ))) +
        kernelYComplex n m0 ((lam : ℂ) - Complex.I * ((1 / 2 : ℂ) - (delta : ℂ))) =
      1 / (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ l ∈ Finset.Icc 1 (min n m0),
          (polePair lam (((n + m0 + 1 - 2 * l : ℕ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
            polePair lam (((n + m0 + 1 - 2 * l : ℕ) : ℂ) / 2 + ((1 / 2 - delta : ℝ) : ℂ))) := by
    rw [show (lam : ℂ) + Complex.I * ((1 / 2 : ℂ) - (delta : ℂ)) =
        (lam : ℂ) + Complex.I * ((1 / 2 - delta : ℝ) : ℂ) by push_cast; ring,
      show (lam : ℂ) - Complex.I * ((1 / 2 : ℂ) - (delta : ℂ)) =
        (lam : ℂ) - Complex.I * ((1 / 2 - delta : ℝ) : ℂ) by push_cast; ring]
    exact hY0
  have hL :
      cauchyKernelComplex n ((lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ))) +
        cauchyKernelComplex n ((lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ))) =
      1 / (2 * (Real.pi : ℂ) * Complex.I) *
        (polePair lam (((n : ℂ) - (m0 : ℂ)) / 2 - (delta : ℂ)) +
          polePair lam (((n : ℂ) + (m0 : ℂ)) / 2 + (delta : ℂ))) := by
    have hcond :
        ((lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) - Complex.I * ((n : ℂ) / 2) ≠ 0) ∧
        ((lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) + Complex.I * ((n : ℂ) / 2) ≠ 0) ∧
        ((lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) - Complex.I * ((n : ℂ) / 2) ≠ 0) ∧
        ((lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) + Complex.I * ((n : ℂ) / 2) ≠
          0) := by
      rcases le_or_gt m0 n with hm | hm
      · have hz : ((n - m0 : ℕ) : ℂ) = (n : ℂ) - (m0 : ℂ) := by
          have : ((n - m0 : ℕ) : ℤ) = (n : ℤ) - (m0 : ℤ) := by omega
          exact_mod_cast this
        exact ⟨by convert (hne (n - m0) (by omega)).1 using 1; rw [hz]; ring,
          by convert (hne (n + m0) (by omega)).2.1 using 1; push_cast; ring,
          by convert (hne (n + m0) (by omega)).2.2.2.1 using 1; push_cast; ring,
          by convert (hne (n - m0) (by omega)).2.2.1 using 1; rw [hz]; ring⟩
      · have hz : ((m0 - n : ℕ) : ℂ) = (m0 : ℂ) - (n : ℂ) := by
          have : ((m0 - n : ℕ) : ℤ) = (m0 : ℤ) - (n : ℤ) := by omega
          exact_mod_cast this
        exact ⟨by convert (hne (m0 - n) (by omega)).2.1 using 1; rw [hz]; ring,
          by convert (hne (n + m0) (by omega)).2.1 using 1; push_cast; ring,
          by convert (hne (n + m0) (by omega)).2.2.2.1 using 1; push_cast; ring,
          by convert (hne (m0 - n) (by omega)).2.2.2.1 using 1; rw [hz]; ring⟩
    rw [cauchyKernelComplex_eq_partialFraction n _ hcond.1 hcond.2.1,
      cauchyKernelComplex_eq_partialFraction n _ hcond.2.2.1 hcond.2.2.2]
    unfold polePair
    rw [show (lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) - Complex.I * ((n : ℂ) / 2) =
        (lam : ℂ) - Complex.I * (((n : ℂ) - (m0 : ℂ)) / 2 - (delta : ℂ)) by ring,
      show (lam : ℂ) + Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) + Complex.I * ((n : ℂ) / 2) =
        (lam : ℂ) + Complex.I * (((n : ℂ) + (m0 : ℂ)) / 2 + (delta : ℂ)) by ring,
      show (lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) - Complex.I * ((n : ℂ) / 2) =
        (lam : ℂ) - Complex.I * (((n : ℂ) + (m0 : ℂ)) / 2 + (delta : ℂ)) by ring,
      show (lam : ℂ) - Complex.I * (((m0 : ℂ) / 2) + (delta : ℂ)) + Complex.I * ((n : ℂ) / 2) =
        (lam : ℂ) + Complex.I * (((n : ℂ) - (m0 : ℂ)) / 2 - (delta : ℂ)) by ring]
    ring
  rw [hL, hY1, hY0', ← mul_sub]; congr 1
  have htel := polePair_telescope_sum n lam delta m0
  have hcast1 : ∀ B, 2 * B ≤ n + m0 + 2 →
      (∑ l ∈ Finset.Icc 1 B,
        (polePair lam (((n + (m0 + 1) + 1 - 2 * l : ℕ) : ℂ) / 2 - (delta : ℂ)) +
          polePair lam (((n + (m0 + 1) + 1 - 2 * l : ℕ) : ℂ) / 2 + (delta : ℂ)))) =
      ∑ l ∈ Finset.Icc 1 B,
        (polePair lam (((n + m0 + 2 - 2 * l : ℤ) : ℂ) / 2 - (delta : ℂ)) +
          polePair lam (((n + m0 + 2 - 2 * l : ℤ) : ℂ) / 2 + (delta : ℂ))) := fun B hB ↦ by
    simpa [Nat.add_assoc, Int.natCast_add, add_assoc] using
      polePair_sum_nat_eq_int lam (delta : ℂ) (n + m0 + 2) B hB
  have hcast0 : ∀ B, 2 * B ≤ n + m0 + 1 →
      (∑ l ∈ Finset.Icc 1 B,
        (polePair lam (((n + m0 + 1 - 2 * l : ℕ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
          polePair lam (((n + m0 + 1 - 2 * l : ℕ) : ℂ) / 2 + ((1 / 2 - delta : ℝ) : ℂ)))) =
      ∑ l ∈ Finset.Icc 1 B,
        (polePair lam (((n + m0 + 1 - 2 * l : ℤ) : ℂ) / 2 - ((1 / 2 - delta : ℝ) : ℂ)) +
          polePair lam (((n + m0 + 1 - 2 * l : ℤ) : ℂ) / 2 + ((1 / 2 - delta : ℝ) : ℂ))) :=
    fun B hB ↦ by
    simpa [Nat.add_assoc, Int.natCast_add, add_assoc] using
      polePair_sum_nat_eq_int lam ((1 / 2 - delta : ℝ) : ℂ) (n + m0 + 1) B hB
  rcases le_or_gt (m0 + 1) n with hle | hgt
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (by omega), hcast1 _ (by omega), hcast0 _ (by omega)]
    exact htel.symm
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    have hsplit : ∀ k, n ≤ k → Finset.Icc 1 k = Finset.Icc 1 n ∪ Finset.Icc (n + 1) k :=
      fun k hk ↦ by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : ∀ k, Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) k) := fun _ ↦
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit (m0 + 1) (by omega), Finset.sum_union (hdisj _),
      hsplit m0 (by omega), Finset.sum_union (hdisj _),
      polePair_tail_sum_zero, add_zero, polePair_tail_sum_zero', add_zero] at htel
    rw [hcast1 _ (by omega), hcast0 _ (by omega)]; exact htel.symm

end Papers.arxiv_2508_19334
