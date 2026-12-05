module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.Mehler

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Foundations of Harmonic Error Functions and the Al-Shaqsi–Darus Operator

This module formalizes the foundational objects and function classes from Section 1 of
Altınkaya and Yalçın, *On the inclusion properties for harmonic error functions*
(`arXiv:2510.20710`):

* The normalized analytic error function
  $E_r \mathfrak{f}(z) = \frac{\sqrt{\pi z}}{2} \mathrm{erf}(\sqrt{z})
  = z + \sum_{n=2}^{\infty} \frac{(-1)^{n-1}}{(2n-1)(n-1)!} z^n$,
  its entireness on $\mathbb{C}$, membership in $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`),
  and Hadamard product representation
  `(f * E_r \mathfrak{f})(z) = Complex.hadamardProd f normErrorFunc z`.
* The harmonic function class $\mathcal{H}$ (`IsInClassH`) on the open unit disk
  $\mathbb{U} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$, its univalent sense-preserving
  subclasses $\mathcal{SH}$ (`IsInClassSH`) and $\mathcal{SH}^0$ (`IsInClassSH0`), canonical
  analytic and co-analytic Taylor coefficients `harmonicCoeffA` and `harmonicCoeffB`, and the
  inclusion chain $\mathcal{S} \subset \mathcal{SH}^0 \subset \mathcal{SH} \subset \mathcal{H}$.
* The Al-Shaqsi–Darus derivative operator $C_\lambda^k$ (`alShaqsiDarusAnalytic`,
  `alShaqsiDarusOp`) and its error-function composite $C_\lambda^k \mathcal{ERF}$
  (`alShaqsiDarusErAnalytic`, `alShaqsiDarusErF`), together with analyticity and term-by-term
  differentiation on $\mathbb{U}$.
* The harmonic starlike error-function classes $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$
  (`IsInClassESH`) and $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
  (`IsInClassESHBar`).

## Main declarations

* `Papers.arxiv_2510_20710.normErrorFunc`: the normalized analytic error function
  $E_r \mathfrak{f}$.
* `Papers.arxiv_2510_20710.IsInClassH`, `Papers.arxiv_2510_20710.IsInClassSH`,
  `Papers.arxiv_2510_20710.IsInClassSH0`: normalized harmonic function classes on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.harmonicCoeffA`, `Papers.arxiv_2510_20710.harmonicCoeffB`:
  canonical Maclaurin coefficients of the analytic and co-analytic parts on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.alShaqsiDarusOp`, `Papers.arxiv_2510_20710.alShaqsiDarusErF`:
  the Al-Shaqsi–Darus operator $C_\lambda^k$ and harmonic error operator
  $C_\lambda^k \mathcal{ERF}$.
* `Papers.arxiv_2510_20710.IsInClassESH`, `Papers.arxiv_2510_20710.HasAlternatingForm`,
  `Papers.arxiv_2510_20710.IsInClassESHBar`: the classes
  $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ and
  $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.

## Source correspondence

Corresponds to Section 1 of
`SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`).

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for
discrepancies in Section 2 of the source preprint.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### Normalized analytic error function and Hadamard convolution -/

section ErrorFunction

/-- Maclaurin coefficient of $E_r \mathfrak{f}(z) = \sum_{n=1}^{\infty} c_n z^n$:
`0` at `n = 0`, and $\frac{(-1)^{n-1}}{(2n-1)(n-1)!}$ for $n \ge 1$. -/
def normErrorCoeff (n : ℕ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 => (-1 : ℂ) ^ m / (((2 * m + 1 : ℕ) : ℂ) * (m.factorial : ℂ))

/-- Unfolding definition of `normErrorCoeff`. -/
theorem normErrorCoeff_def (n : ℕ) :
    normErrorCoeff n =
      match n with
      | 0 => 0
      | m + 1 => (-1 : ℂ) ^ m / (((2 * m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) := rfl

/-- `normErrorCoeff 0 = 0`. -/
@[simp, grind =]
theorem normErrorCoeff_zero : normErrorCoeff 0 = 0 := rfl

/-- Evaluation of `normErrorCoeff` at `m + 1`. -/
@[simp, grind =]
theorem normErrorCoeff_succ (m : ℕ) :
    normErrorCoeff (m + 1) = (-1 : ℂ) ^ m / (((2 * m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) := rfl

/-- `normErrorCoeff 1 = 1`. -/
theorem normErrorCoeff_one : normErrorCoeff 1 = 1 := by simp

/-- The normalized analytic error function
$E_r \mathfrak{f}(z) = z + \sum_{n=2}^{\infty} \frac{(-1)^{n-1}}{(2n-1)(n-1)!} z^n$. -/
def normErrorFunc (z : ℂ) : ℂ :=
  ∑' n : ℕ, normErrorCoeff n * z ^ n

/-- Unfolding definition of `normErrorFunc`. -/
theorem normErrorFunc_def :
    normErrorFunc = fun z : ℂ ↦ ∑' n : ℕ, normErrorCoeff n * z ^ n := rfl

/-- Pointwise evaluation of `normErrorFunc`. -/
theorem normErrorFunc_apply (z : ℂ) :
    normErrorFunc z = ∑' n : ℕ, normErrorCoeff n * z ^ n := rfl

/-- Absolute summability of the Maclaurin series of `normErrorFunc` at every `z : ℂ`. -/
theorem summable_norm_normErrorFunc (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖normErrorCoeff n * z ^ n‖) := by
  have hshift : Summable (fun m : ℕ ↦ ‖normErrorCoeff (m + 1) * z ^ (m + 1)‖) := by
    have hdom : Summable (fun m : ℕ ↦ ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ‖z‖).mul_left ‖z‖
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [normErrorCoeff_succ, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, Complex.norm_natCast, Complex.norm_natCast, norm_pow, pow_succ]
    have h2m1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
    calc
      1 / (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (‖z‖ ^ m * ‖z‖)
          = ‖z‖ * (‖z‖ ^ m / (((2 * m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by ring
      _ ≤ ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := by
          gcongr
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) h2m1
  exact (summable_nat_add_iff 1).mp hshift

/-- `HasSum` representation of `normErrorFunc z` for every `z : ℂ`. -/
theorem hasSum_normErrorFunc (z : ℂ) :
    HasSum (fun n : ℕ ↦ normErrorCoeff n * z ^ n) (normErrorFunc z) :=
  (summable_norm_normErrorFunc z).of_norm.hasSum

/-- `normErrorFunc` vanishes at `0`. -/
@[simp, grind =]
theorem normErrorFunc_zero : normErrorFunc 0 = 0 := by
  rw [normErrorFunc_apply, tsum_eq_single 0]
  · simp
  · intro b hb
    simp [zero_pow hb]

/-- Exact identity relating `normErrorFunc z` to `Complex.erf` for any square root `w` with
`w ^ 2 = z`: `((Real.sqrt Real.pi : ℂ) * w / 2) * Complex.erf w = normErrorFunc z`. -/
theorem sqrt_pi_mul_erf_eq_normErrorFunc {w z : ℂ} (hw : w ^ 2 = z) :
    ((Real.sqrt Real.pi : ℂ) * w / 2) * Complex.erf w = normErrorFunc z := by
  have herf := (Complex.hasSum_erf w).mul_left ((Real.sqrt Real.pi : ℂ) * w / 2)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hterm : (fun n : ℕ ↦ ((Real.sqrt Real.pi : ℂ) * w / 2) *
      ((2 / Real.sqrt Real.pi : ℂ) *
        ((-1 : ℂ) ^ n * w ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ))))) =
      fun n : ℕ ↦ normErrorCoeff (n + 1) * z ^ (n + 1) := by
    ext n
    have hw_pow : w * w ^ (2 * n + 1) = z ^ (n + 1) := by
      calc
        w * w ^ (2 * n + 1) = w ^ (2 * (n + 1)) := by
          rw [← pow_succ', show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
        _ = (w ^ 2) ^ (n + 1) := pow_mul w 2 (n + 1)
        _ = z ^ (n + 1) := by rw [hw]
    rw [normErrorCoeff_succ]
    have hcast : (((2 * n + 1 : ℕ) : ℂ) * (n ! : ℂ)) = (n ! : ℂ) * (2 * (n : ℂ) + 1) := by
      push_cast; ring
    have hpi_cancel : ((Real.sqrt Real.pi : ℂ) / 2) * (2 / Real.sqrt Real.pi : ℂ) = 1 := by
      field_simp [hpi]
    rw [hcast]
    calc
      ((Real.sqrt Real.pi : ℂ) * w / 2) *
          ((2 / Real.sqrt Real.pi : ℂ) *
            ((-1 : ℂ) ^ n * w ^ (2 * n + 1) / ((n ! : ℂ) * (2 * (n : ℂ) + 1))))
          = (((Real.sqrt Real.pi : ℂ) / 2) * (2 / Real.sqrt Real.pi : ℂ)) *
              ((-1 : ℂ) ^ n * (w * w ^ (2 * n + 1)) / ((n ! : ℂ) * (2 * (n : ℂ) + 1))) := by
            ring
      _ = 1 * ((-1 : ℂ) ^ n * z ^ (n + 1) / ((n ! : ℂ) * (2 * (n : ℂ) + 1))) := by
          rw [hpi_cancel, hw_pow]
      _ = (-1 : ℂ) ^ n / ((n ! : ℂ) * (2 * (n : ℂ) + 1)) * z ^ (n + 1) := by ring
  rw [hterm] at herf
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ normErrorCoeff n * z ^ n) 1).mpr
    (hasSum_normErrorFunc z)
  rw [Finset.sum_range_one, normErrorCoeff_zero, zero_mul, sub_zero] at hshift
  exact herf.unique hshift

/-- Principal square-root formula: for every `z : ℂ`,
`((Real.sqrt Real.pi : ℂ) * z ^ (1 / 2 : ℂ) / 2) * Complex.erf (z ^ (1 / 2 : ℂ))
  = normErrorFunc z`. -/
theorem sqrt_pi_mul_cpow_half_erf_eq_normErrorFunc (z : ℂ) :
    ((Real.sqrt Real.pi : ℂ) * z ^ (1 / 2 : ℂ) / 2) * Complex.erf (z ^ (1 / 2 : ℂ)) =
      normErrorFunc z := by
  refine sqrt_pi_mul_erf_eq_normErrorFunc ?_
  by_cases hz : z = 0
  · subst hz; simp
  · rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · have harg := Complex.neg_pi_lt_arg z
      have harg_le := Complex.arg_le_pi z
      have him : (Complex.log z * (1 / 2 : ℂ)).im = (Complex.log z).im * (1 / 2) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [him, Complex.log_im]
      linarith [Real.pi_pos]
    · have harg := Complex.neg_pi_lt_arg z
      have harg_le := Complex.arg_le_pi z
      have him : (Complex.log z * (1 / 2 : ℂ)).im = (Complex.log z).im * (1 / 2) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [him, Complex.log_im]
      linarith [Real.pi_pos]

/-- Global formal power series of `normErrorFunc` on all of `ℂ`. -/
theorem hasFPowerSeriesOnBall_normErrorFunc_top :
    HasFPowerSeriesOnBall normErrorFunc
      (FormalMultilinearSeries.ofScalars ℂ normErrorCoeff) 0 ⊤ := by
  have hrad : (FormalMultilinearSeries.ofScalars ℂ normErrorCoeff).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hsum := summable_norm_normErrorFunc (r : ℂ)
    have hlim : Tendsto (fun n : ℕ ↦ ‖normErrorCoeff n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
      refine hsum.tendsto_atTop_zero.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hmem := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n))] using hmem
  refine (((FormalMultilinearSeries.ofScalars ℂ normErrorCoeff).hasFPowerSeriesOnBall
    (ENNReal.zero_lt_top.trans_le hrad.ge)).mono ENNReal.zero_lt_top hrad.ge).congr
    fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) normErrorCoeff z = normErrorFunc z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, normErrorFunc_apply]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul]

/-- `normErrorFunc` is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_normErrorFunc (z : ℂ) : AnalyticAt ℂ normErrorFunc z := by
  have h := hasFPowerSeriesOnBall_normErrorFunc_top.analyticOnNhd
  exact h z (Metric.mem_eball.mpr (edist_lt_top z 0))

/-- `normErrorFunc` is entire (`AnalyticOnNhd ℂ normErrorFunc Set.univ`). -/
theorem analyticOnNhd_normErrorFunc : AnalyticOnNhd ℂ normErrorFunc Set.univ :=
  fun z _ ↦ analyticAt_normErrorFunc z

/-- `normErrorFunc` is complex differentiable on all of `ℂ`. -/
theorem differentiable_normErrorFunc : Differentiable ℂ normErrorFunc :=
  fun z ↦ (analyticAt_normErrorFunc z).differentiableAt

/-- Maclaurin coefficients of `normErrorFunc` at `0` equal `normErrorCoeff`. -/
@[simp]
theorem taylorCoeffZero_normErrorFunc (n : ℕ) :
    Complex.taylorCoeffZero normErrorFunc n = normErrorCoeff n := by
  rw [Complex.taylorCoeffZero_def,
    hasFPowerSeriesOnBall_normErrorFunc_top.iteratedDeriv_eq_tsum_descFactorial_mul_pow
      (by simp) n,
    tsum_eq_single n]
  · simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact mul_div_cancel_left₀ (normErrorCoeff n)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · intro k hk
    by_cases hkn : k < n
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkn]
    · have hgt : 0 < k - n := Nat.sub_pos_of_lt (lt_of_le_of_ne (not_lt.mp hkn) hk.symm)
      simp [zero_pow hgt.ne']

/-- `deriv normErrorFunc 0 = 1`. -/
@[simp]
theorem deriv_normErrorFunc_zero : deriv normErrorFunc 0 = 1 := by
  simpa using taylorCoeffZero_normErrorFunc 1

/-- `normErrorFunc` belongs to the normalized analytic class $\mathcal{A}$
(`Complex.IsNormalizedAnalytic`). -/
theorem isNormalizedAnalytic_normErrorFunc : Complex.IsNormalizedAnalytic normErrorFunc :=
  Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiable_normErrorFunc.differentiableOn, normErrorFunc_zero, deriv_normErrorFunc_zero⟩

/-- Hadamard convolution `(f * E_r \mathfrak{f})(z)` equals
`Complex.hadamardProd f normErrorFunc z`, whose series is $\sum_{n=0}^{\infty} a_n c_n z^n$. -/
theorem hadamardProd_normErrorFunc_apply (f : ℂ → ℂ) (z : ℂ) :
    Complex.hadamardProd f normErrorFunc z =
      ∑' n : ℕ, Complex.taylorCoeffZero f n * normErrorCoeff n * z ^ n := by
  simp [Complex.hadamardProd_apply]

end ErrorFunction

/-! ### Harmonic classes $\mathcal{H}$, $\mathcal{SH}$, and $\mathcal{SH}^0$ on $\mathbb{U}$ -/

section HarmonicClasses

/-- The normalized analytic class $\mathcal{A}$ on
$\mathbb{U} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$. -/
def IsInClassA (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f

/-- Unfolding definition of `IsInClassA`. -/
theorem isInClassA_def (f : ℂ → ℂ) :
    IsInClassA f = Complex.IsNormalizedAnalytic f := rfl

/-- Characterization of `IsInClassA`. -/
@[simp, grind =]
theorem isInClassA_iff {f : ℂ → ℂ} :
    IsInClassA f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 :=
  Complex.isNormalizedAnalytic_iff

/-- The univalent normalized analytic class $\mathcal{S} \subset \mathcal{A}$ on $\mathbb{U}$. -/
def IsInClassS (f : ℂ → ℂ) : Prop :=
  IsInClassA f ∧ Set.InjOn f (Metric.ball 0 1)

/-- Unfolding definition of `IsInClassS`. -/
theorem isInClassS_def (f : ℂ → ℂ) :
    IsInClassS f = (IsInClassA f ∧ Set.InjOn f (Metric.ball 0 1)) := rfl

/-- Characterization of `IsInClassS`. -/
@[simp, grind =]
theorem isInClassS_iff {f : ℂ → ℂ} :
    IsInClassS f ↔ IsInClassA f ∧ Set.InjOn f (Metric.ball 0 1) := Iff.rfl

/-- The class $\mathcal{H}$ of normalized harmonic mappings $f = h + \overline{g}$ on
$\mathbb{U} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$ with $h \in \mathcal{A}$, $g$ analytic on
$\mathbb{U}$, and $g(0) = 0$. -/
def IsInClassH (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    Complex.IsNormalizedAnalytic h ∧
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    g 0 = 0 ∧
    Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)

/-- Unfolding definition of `IsInClassH`. -/
theorem isInClassH_def (f : ℂ → ℂ) :
    IsInClassH f =
      (∃ h g : ℂ → ℂ,
        Complex.IsNormalizedAnalytic h ∧
        DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) := rfl

/-- Characterization of `IsInClassH`. -/
@[simp, grind =]
theorem isInClassH_iff {f : ℂ → ℂ} :
    IsInClassH f ↔
      ∃ h g : ℂ → ℂ,
        Complex.IsNormalizedAnalytic h ∧
        DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) := Iff.rfl

/-- Constructor for `IsInClassH` from an analytic-plus-conjugate-analytic decomposition. -/
theorem isInClassH_of_add_conj {h g : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) :
    IsInClassH (fun z ↦ h z + starRingEnd ℂ (g z)) :=
  ⟨h, g, hh, hg, hg0, fun _ _ ↦ rfl⟩

/-- Every function in `IsInClassH` is harmonic (`InnerProductSpace.HarmonicOnNhd`) on
$\mathbb{U} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$. -/
theorem IsInClassH.harmonicOnNhd {f : ℂ → ℂ} (hf : IsInClassH f) :
    InnerProductSpace.HarmonicOnNhd f (Metric.ball 0 1) := by
  obtain ⟨h, g, hh, hg, _, heq⟩ := hf
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + starRingEnd ℂ (g z))
      (Metric.ball 0 1) :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)
  intro z hz
  have hev : (fun w ↦ h w + starRingEnd ℂ (g w)) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (heq hw).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).mp (hharm z hz)

/-- Canonical analytic part $h$ of $f \in \mathcal{H}$ on $\mathbb{U}$ (and `0` outside
$\mathcal{H}$). -/
noncomputable def analyticPart (f : ℂ → ℂ) : ℂ → ℂ :=
  by classical exact if hf : IsInClassH f then Classical.choose hf else 0

/-- Canonical co-analytic part $g$ of $f \in \mathcal{H}$ on $\mathbb{U}$ (and `0` outside
$\mathcal{H}$). -/
noncomputable def coanalyticPart (f : ℂ → ℂ) : ℂ → ℂ :=
  by classical exact if hf : IsInClassH f then Classical.choose (Classical.choose_spec hf) else 0

/-- The canonical analytic part of $f \in \mathcal{H}$ belongs to $\mathcal{A}$. -/
theorem IsInClassH.isNormalizedAnalytic_analyticPart {f : ℂ → ℂ} (hf : IsInClassH f) :
    Complex.IsNormalizedAnalytic (analyticPart f) := by
  classical
  unfold analyticPart
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec hf)).1

/-- The canonical co-analytic part of $f \in \mathcal{H}$ is complex differentiable on
$\mathbb{U}$. -/
theorem IsInClassH.differentiableOn_coanalyticPart {f : ℂ → ℂ} (hf : IsInClassH f) :
    DifferentiableOn ℂ (coanalyticPart f) (Metric.ball 0 1) := by
  classical
  unfold coanalyticPart
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec hf)).2.1

/-- The canonical co-analytic part of $f \in \mathcal{H}$ vanishes at `0`. -/
theorem IsInClassH.coanalyticPart_zero {f : ℂ → ℂ} (hf : IsInClassH f) :
    coanalyticPart f 0 = 0 := by
  classical
  unfold coanalyticPart
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec hf)).2.2.1

/-- Decomposition $f(z) = h(z) + \overline{g(z)}$ on $\mathbb{U}$ via `analyticPart` and
`coanalyticPart`. -/
theorem IsInClassH.eqOn_analyticPart_add_conj {f : ℂ → ℂ} (hf : IsInClassH f) :
    Set.EqOn f (fun z ↦ analyticPart f z + starRingEnd ℂ (coanalyticPart f z))
      (Metric.ball 0 1) := by
  classical
  unfold analyticPart coanalyticPart
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec hf)).2.2.2

/-- Uniqueness of the analytic part on $\mathbb{U}$. -/
theorem IsInClassH.analyticPart_eqOn {f h g : ℂ → ℂ} (hf : IsInClassH f)
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    Set.EqOn (analyticPart f) h (Metric.ball 0 1) := by
  refine (Complex.eqOn_of_add_conj_eqOn_ball zero_lt_one
    (hf.isNormalizedAnalytic_analyticPart.differentiableOn.analyticOnNhd isOpen_ball)
    (hf.differentiableOn_coanalyticPart.analyticOnNhd isOpen_ball)
    (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)
    (hf.coanalyticPart_zero.trans hg0.symm) ?_).1
  intro z hz
  exact (hf.eqOn_analyticPart_add_conj hz).symm.trans (heq hz)

/-- Uniqueness of the co-analytic part on $\mathbb{U}$. -/
theorem IsInClassH.coanalyticPart_eqOn {f h g : ℂ → ℂ} (hf : IsInClassH f)
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    Set.EqOn (coanalyticPart f) g (Metric.ball 0 1) := by
  refine (Complex.eqOn_of_add_conj_eqOn_ball zero_lt_one
    (hf.isNormalizedAnalytic_analyticPart.differentiableOn.analyticOnNhd isOpen_ball)
    (hf.differentiableOn_coanalyticPart.analyticOnNhd isOpen_ball)
    (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)
    (hf.coanalyticPart_zero.trans hg0.symm) ?_).2
  intro z hz
  exact (hf.eqOn_analyticPart_add_conj hz).symm.trans (heq hz)

/-- Canonical `n`-th Taylor coefficient $a_n$ of the analytic part $h$ of $f \in \mathcal{H}$. -/
noncomputable def harmonicCoeffA (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffZero (analyticPart f) n

/-- Unfolding definition of `harmonicCoeffA`. -/
theorem harmonicCoeffA_def (f : ℂ → ℂ) (n : ℕ) :
    harmonicCoeffA f n = Complex.taylorCoeffZero (analyticPart f) n := rfl

/-- Canonical `n`-th Taylor coefficient $b_n$ of the co-analytic part $g$ of $f \in \mathcal{H}$. -/
noncomputable def harmonicCoeffB (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffZero (coanalyticPart f) n

/-- Unfolding definition of `harmonicCoeffB`. -/
theorem harmonicCoeffB_def (f : ℂ → ℂ) (n : ℕ) :
    harmonicCoeffB f n = Complex.taylorCoeffZero (coanalyticPart f) n := rfl

/-- Agreement of `harmonicCoeffA` with `Complex.taylorCoeffZero h` under `f = h + conj g` on
$\mathbb{U}$. -/
theorem harmonicCoeffA_eq_of_eqOn {f h g : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (n : ℕ) :
    harmonicCoeffA f n = Complex.taylorCoeffZero h n := by
  have hf : IsInClassH f := ⟨h, g, hh, hg, hg0, heq⟩
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := analyticPart f)
    (a := Complex.taylorCoeffZero h) (fun z hz ↦ ?_) n
  have hs := Complex.hasSum_taylorCoeffZero_mul_pow hh.differentiableOn hz
  rw [← hf.analyticPart_eqOn hh hg hg0 heq hz] at hs
  exact hs

/-- Agreement of `harmonicCoeffB` with `Complex.taylorCoeffZero g` under `f = h + conj g` on
$\mathbb{U}$. -/
theorem harmonicCoeffB_eq_of_eqOn {f h g : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (n : ℕ) :
    harmonicCoeffB f n = Complex.taylorCoeffZero g n := by
  have hf : IsInClassH f := ⟨h, g, hh, hg, hg0, heq⟩
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := coanalyticPart f)
    (a := Complex.taylorCoeffZero g) (fun z hz ↦ ?_) n
  have hs := Complex.hasSum_taylorCoeffZero_mul_pow hg hz
  rw [← hf.coanalyticPart_eqOn hh hg hg0 heq hz] at hs
  exact hs

/-- `harmonicCoeffA f 0 = 0` for every `f ∈ IsInClassH`. -/
theorem IsInClassH.harmonicCoeffA_zero {f : ℂ → ℂ} (hf : IsInClassH f) :
    harmonicCoeffA f 0 = 0 := by
  rw [harmonicCoeffA_def, Complex.taylorCoeffZero_zero,
    hf.isNormalizedAnalytic_analyticPart.map_zero]

/-- `harmonicCoeffA f 1 = 1` for every `f ∈ IsInClassH`. -/
theorem IsInClassH.harmonicCoeffA_one {f : ℂ → ℂ} (hf : IsInClassH f) :
    harmonicCoeffA f 1 = 1 := by
  rw [harmonicCoeffA_def, Complex.taylorCoeffZero_one,
    hf.isNormalizedAnalytic_analyticPart.deriv_zero]

/-- `harmonicCoeffB f 0 = 0` for every `f ∈ IsInClassH`. -/
theorem IsInClassH.harmonicCoeffB_zero {f : ℂ → ℂ} (hf : IsInClassH f) :
    harmonicCoeffB f 0 = 0 := by
  rw [harmonicCoeffB_def, Complex.taylorCoeffZero_zero, hf.coanalyticPart_zero]

/-- Maclaurin series of `analyticPart f` on $\mathbb{U}$. -/
theorem IsInClassH.hasSum_harmonicCoeffA {f : ℂ → ℂ} (hf : IsInClassH f)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ harmonicCoeffA f n * z ^ n) (analyticPart f z) :=
  Complex.hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic_analyticPart.differentiableOn hz

/-- Maclaurin series of `coanalyticPart f` on $\mathbb{U}$. -/
theorem IsInClassH.hasSum_harmonicCoeffB {f : ℂ → ℂ} (hf : IsInClassH f)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ harmonicCoeffB f n * z ^ n) (coanalyticPart f z) :=
  Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_coanalyticPart hz

/-- The harmonic univalent sense-preserving class $\mathcal{SH}$ on $\mathbb{U}$. -/
def IsInClassSH (f : ℂ → ℂ) : Prop :=
  IsInClassH f ∧ Set.InjOn f (Metric.ball 0 1) ∧ Complex.IsSensePreservingOn f (Metric.ball 0 1)

/-- Unfolding definition of `IsInClassSH`. -/
theorem isInClassSH_def (f : ℂ → ℂ) :
    IsInClassSH f =
      (IsInClassH f ∧ Set.InjOn f (Metric.ball 0 1) ∧
        Complex.IsSensePreservingOn f (Metric.ball 0 1)) := rfl

/-- Characterization of `IsInClassSH`. -/
@[simp, grind =]
theorem isInClassSH_iff {f : ℂ → ℂ} :
    IsInClassSH f ↔
      IsInClassH f ∧ Set.InjOn f (Metric.ball 0 1) ∧
        Complex.IsSensePreservingOn f (Metric.ball 0 1) := Iff.rfl

/-- Every function in $\mathcal{SH}$ satisfies $|b_1| < 1$. -/
theorem IsInClassSH.norm_harmonicCoeffB_one_lt_one {f : ℂ → ℂ} (hf : IsInClassSH f) :
    ‖harmonicCoeffB f 1‖ < 1 := by
  obtain ⟨hfH, _, hfsp⟩ := hf
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have heq : (fun z ↦ analyticPart f z + starRingEnd ℂ (coanalyticPart f z)) =ᶠ[𝓝 (0 : ℂ)] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw ↦
      (hfH.eqOn_analyticPart_add_conj hw).symm
  have hd_h : DifferentiableAt ℂ (analyticPart f) 0 :=
    hfH.isNormalizedAnalytic_analyticPart.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds h0)
  have hd_g : DifferentiableAt ℂ (coanalyticPart f) 0 :=
    hfH.differentiableOn_coanalyticPart.differentiableAt (isOpen_ball.mem_nhds h0)
  have hw1 : Complex.planarWirtingerDeriv f 0 = deriv (analyticPart f) 0 := by
    have hcongr :
        Complex.planarWirtingerDeriv
          (fun z ↦ analyticPart f z + starRingEnd ℂ (coanalyticPart f z)) 0 =
        Complex.planarWirtingerDeriv f 0 := by
      rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
        heq.fderiv_eq]
    rw [← hcongr, Complex.planarWirtingerDeriv_add_conj hd_h hd_g]
  have hw2 : Complex.planarWirtingerDerivBar f 0 =
      starRingEnd ℂ (deriv (coanalyticPart f) 0) := by
    have hcongr :
        Complex.planarWirtingerDerivBar
          (fun z ↦ analyticPart f z + starRingEnd ℂ (coanalyticPart f z)) 0 =
        Complex.planarWirtingerDerivBar f 0 := by
      rw [Complex.planarWirtingerDerivBar_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv,
        heq.fderiv_eq]
    rw [← hcongr, Complex.planarWirtingerDerivBar_add_conj hd_h hd_g]
  have hlt := hfsp 0 h0
  rw [hw1, hw2, Complex.norm_conj, hfH.isNormalizedAnalytic_analyticPart.deriv_zero,
    norm_one] at hlt
  simpa [harmonicCoeffB_def, Complex.taylorCoeffZero_one] using hlt

/-- The subclass $\mathcal{SH}^0 = \{f \in \mathcal{SH} : b_1 = 0\}$. -/
def IsInClassSH0 (f : ℂ → ℂ) : Prop :=
  IsInClassSH f ∧ harmonicCoeffB f 1 = 0

/-- Unfolding definition of `IsInClassSH0`. -/
theorem isInClassSH0_def (f : ℂ → ℂ) :
    IsInClassSH0 f = (IsInClassSH f ∧ harmonicCoeffB f 1 = 0) := rfl

/-- Characterization of `IsInClassSH0`. -/
@[simp, grind =]
theorem isInClassSH0_iff {f : ℂ → ℂ} :
    IsInClassSH0 f ↔ IsInClassSH f ∧ harmonicCoeffB f 1 = 0 := Iff.rfl

/-- Inclusion $\mathcal{S} \subset \mathcal{SH}^0$. -/
theorem IsInClassS.isInClassSH0 {f : ℂ → ℂ} (hf : IsInClassS f) : IsInClassSH0 f := by
  have hfH : IsInClassH f := ⟨f, 0, hf.1, differentiableOn_const 0, rfl, fun z _ ↦ by simp⟩
  have hsp : Complex.IsSensePreservingOn f (Metric.ball 0 1) := by
    rw [Complex.isSensePreservingOn_iff]
    intro z hz
    have hd : DifferentiableAt ℂ f z :=
      hf.1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hne : deriv f z ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hf.1.differentiableOn isOpen_ball hf.2 hz
    have hw1 : Complex.planarWirtingerDeriv f z = deriv f z := by
      simpa using Complex.planarWirtingerDeriv_add_conj hd (differentiableAt_const (0 : ℂ))
    have hw2 : Complex.planarWirtingerDerivBar f z = 0 := by
      simpa using Complex.planarWirtingerDerivBar_add_conj hd (differentiableAt_const (0 : ℂ))
    rw [hw1, hw2, norm_zero, norm_pos_iff]
    exact hne
  refine ⟨⟨hfH, hf.2, hsp⟩, ?_⟩
  rw [harmonicCoeffB_eq_of_eqOn hf.1 (differentiableOn_const 0) rfl (fun z _ ↦ by simp) 1]
  simp [Complex.taylorCoeffZero_def]

/-- Inclusion $\mathcal{SH}^0 \subset \mathcal{SH}$. -/
theorem IsInClassSH0.isInClassSH {f : ℂ → ℂ} (hf : IsInClassSH0 f) : IsInClassSH f := hf.1

/-- Inclusion $\mathcal{SH} \subset \mathcal{H}$. -/
theorem IsInClassSH.isInClassH {f : ℂ → ℂ} (hf : IsInClassSH f) : IsInClassH f := hf.1

end HarmonicClasses

/-! ### Al-Shaqsi–Darus operator $C_\lambda^k$ and harmonic error operator
$C_\lambda^k \mathcal{ERF}$ -/

section AlShaqsiDarus

/-- Multiplier $\binom{n + \lambda - 1}{\lambda} n^k$ for $n \ge 1$ (and `0` at `n = 0`). -/
def alShaqsiDarusFactor (k lam n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Nat.choose (n - 1 + lam) lam : ℕ) : ℂ) * (n : ℂ) ^ k

/-- Unfolding definition of `alShaqsiDarusFactor`. -/
theorem alShaqsiDarusFactor_def (k lam n : ℕ) :
    alShaqsiDarusFactor k lam n =
      if n = 0 then 0 else ((Nat.choose (n - 1 + lam) lam : ℕ) : ℂ) * (n : ℂ) ^ k := rfl

/-- `alShaqsiDarusFactor k lam 0 = 0`. -/
@[simp, grind =]
theorem alShaqsiDarusFactor_zero (k lam : ℕ) : alShaqsiDarusFactor k lam 0 = 0 := rfl

/-- Evaluation of `alShaqsiDarusFactor` at `m + 1`. -/
@[simp, grind =]
theorem alShaqsiDarusFactor_succ (k lam m : ℕ) :
    alShaqsiDarusFactor k lam (m + 1) =
      ((Nat.choose (m + lam) lam : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ k := by
  simp [alShaqsiDarusFactor]

/-- `alShaqsiDarusFactor k lam 1 = 1`. -/
theorem alShaqsiDarusFactor_one (k lam : ℕ) : alShaqsiDarusFactor k lam 1 = 1 := by
  simp

private lemma choose_add_le_pow (m lam : ℕ) :
    Nat.choose (m + lam) lam ≤ (m + 1) ^ lam := by
  induction lam with
  | zero => simp
  | succ l ih =>
    have hmul :
        (l + 1) * Nat.choose (m + l + 1) (l + 1) = (m + l + 1) * Nat.choose (m + l) l := by
      have h1 := Nat.add_one_mul_choose_eq (m + l) l
      linarith
    have hstep : Nat.choose (m + (l + 1)) (l + 1) ≤ (m + 1) * Nat.choose (m + l) l := by
      have hle :
          (m + l + 1) * Nat.choose (m + l) l ≤ (l + 1) * ((m + 1) * Nat.choose (m + l) l) := by
        have hlin : m + l + 1 ≤ (l + 1) * (m + 1) := by nlinarith
        calc
          (m + l + 1) * Nat.choose (m + l) l
              ≤ ((l + 1) * (m + 1)) * Nat.choose (m + l) l := Nat.mul_le_mul_right _ hlin
          _ = (l + 1) * ((m + 1) * Nat.choose (m + l) l) := Nat.mul_assoc _ _ _
      have hre : m + (l + 1) = m + l + 1 := by omega
      rw [hre]
      exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) (Nat.succ_pos l)
    calc
      Nat.choose (m + (l + 1)) (l + 1)
          ≤ (m + 1) * Nat.choose (m + l) l := hstep
      _ ≤ (m + 1) * (m + 1) ^ l := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (l + 1) := (pow_succ' (m + 1) l).symm

/-- Analytic Al-Shaqsi–Darus operator
$C_\lambda^k h(z) = \sum_{n=0}^{\infty} \binom{n+\lambda-1}{\lambda} n^k a_n z^n$. -/
def alShaqsiDarusAnalytic (k lam : ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n * z ^ n

/-- Unfolding definition of `alShaqsiDarusAnalytic`. -/
theorem alShaqsiDarusAnalytic_def (k lam : ℕ) (h : ℂ → ℂ) :
    alShaqsiDarusAnalytic k lam h = fun z : ℂ ↦
      ∑' n : ℕ, alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n * z ^ n := rfl

/-- Pointwise evaluation of `alShaqsiDarusAnalytic`. -/
theorem alShaqsiDarusAnalytic_apply (k lam : ℕ) (h : ℂ → ℂ) (z : ℂ) :
    alShaqsiDarusAnalytic k lam h z =
      ∑' n : ℕ, alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n * z ^ n := rfl

/-- Absolute summability of the series defining `alShaqsiDarusAnalytic k lam h z` on
$\mathbb{U}$. -/
theorem summable_norm_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Summable (fun n : ℕ ↦ ‖alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n * z ^ n‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hz_le_r : ‖z‖ ≤ r := by dsimp only [r]; linarith
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp only [ρ]; linarith
  let r₀ : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hr₀_lt : (r₀ : ℝ≥0∞) < 1 := by exact_mod_cast hρ_lt
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (Complex.taylorCoeffZero h)).norm_mul_pow_le_of_lt_radius
      (hr₀_lt.trans_le (Complex.hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le)
  have hC_nonneg : 0 ≤ C :=
    (mul_nonneg (norm_nonneg _) (pow_nonneg r₀.coe_nonneg 0)).trans (hC 0)
  have hq_nonneg : 0 ≤ r / ρ := div_nonneg hr_pos.le hρ_pos.le
  have hq_lt : r / ρ < 1 := (div_lt_one hρ_pos).mpr hr_lt_ρ
  have hpoly : Summable (fun n : ℕ ↦ (n : ℝ) ^ (lam + k) * (r / ρ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (lam + k)
      (by simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt)
  refine (hpoly.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases n with _ | m
  · simp only [alShaqsiDarusFactor_zero, zero_mul, norm_zero, Nat.cast_zero, pow_zero, mul_one]
    exact mul_nonneg hC_nonneg (pow_nonneg (le_refl 0) (lam + k))
  · have hcoeff := hC (m + 1)
    rw [FormalMultilinearSeries.ofScalars_norm] at hcoeff
    have hcoeff' : ‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ (m + 1) ≤ C := hcoeff
    have hchoose : ((Nat.choose (m + lam) lam : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ lam := by
      exact_mod_cast choose_add_le_pow m lam
    have hfac : ‖alShaqsiDarusFactor k lam (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (lam + k) := by
      rw [alShaqsiDarusFactor_succ, norm_mul, Complex.norm_natCast, norm_pow,
        Complex.norm_natCast, pow_add]
      exact mul_le_mul_of_nonneg_right hchoose (by positivity)
    have hpow_z : ‖z‖ ^ (m + 1) ≤ r ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hz_le_r (m + 1)
    have hdiv_eq : r ^ (m + 1) = ρ ^ (m + 1) * (r / ρ) ^ (m + 1) := by
      calc
        r ^ (m + 1) = (ρ * (r / ρ)) ^ (m + 1) := by rw [mul_div_cancel₀ _ hρ_pos.ne']
        _ = ρ ^ (m + 1) * (r / ρ) ^ (m + 1) := mul_pow _ _ _
    calc
      ‖alShaqsiDarusFactor k lam (m + 1) * Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1)‖
          = ‖alShaqsiDarusFactor k lam (m + 1)‖ *
              (‖Complex.taylorCoeffZero h (m + 1)‖ * ‖z‖ ^ (m + 1)) := by
            rw [norm_mul, norm_mul, norm_pow]; ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (lam + k) * (‖Complex.taylorCoeffZero h (m + 1)‖ * r ^ (m + 1)) := by
            gcongr
      _ = ((m + 1 : ℕ) : ℝ) ^ (lam + k) *
            (‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ (m + 1)) * (r / ρ) ^ (m + 1) := by
            rw [hdiv_eq]; ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (lam + k) * C * (r / ρ) ^ (m + 1) := by
            gcongr
      _ = C * (((m + 1 : ℕ) : ℝ) ^ (lam + k) * (r / ρ) ^ (m + 1)) := by ring

/-- Formal power series of `alShaqsiDarusAnalytic k lam h` on $\mathbb{U}$. -/
theorem hasFPowerSeriesOnBall_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall (alShaqsiDarusAnalytic k lam h)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n)) 0 1 := by
  let c : ℕ → ℂ := fun n ↦ alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
      refine (summable_norm_alShaqsiDarusAnalytic k lam hh hmem).tendsto_atTop_zero.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hmemC := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))] using hmemC
  refine (((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z = alShaqsiDarusAnalytic k lam h z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, alShaqsiDarusAnalytic_apply]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul]

/-- `alShaqsiDarusAnalytic k lam h` is complex analytic on $\mathbb{U}$. -/
theorem analyticOnNhd_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (alShaqsiDarusAnalytic k lam h) (Metric.ball 0 1) := by
  have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  rw [← hball]
  exact (hasFPowerSeriesOnBall_alShaqsiDarusAnalytic k lam hh).analyticOnNhd

/-- `alShaqsiDarusAnalytic k lam h` is complex differentiable on $\mathbb{U}$. -/
theorem differentiableOn_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (alShaqsiDarusAnalytic k lam h) (Metric.ball 0 1) :=
  (analyticOnNhd_alShaqsiDarusAnalytic k lam hh).differentiableOn

/-- `alShaqsiDarusAnalytic k lam h 0 = 0`. -/
@[simp]
theorem alShaqsiDarusAnalytic_zero (k lam : ℕ) (h : ℂ → ℂ) :
    alShaqsiDarusAnalytic k lam h 0 = 0 := by
  rw [alShaqsiDarusAnalytic_apply, tsum_eq_single 0]
  · simp
  · intro b hb
    simp [zero_pow hb]

/-- Taylor coefficients of `alShaqsiDarusAnalytic k lam h` at `0`. -/
@[simp]
theorem taylorCoeffZero_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (alShaqsiDarusAnalytic k lam h) n =
      alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero h n := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := alShaqsiDarusAnalytic k lam h)
    (a := fun m ↦ alShaqsiDarusFactor k lam m * Complex.taylorCoeffZero h m) (fun z hz ↦ ?_) n
  exact (summable_norm_alShaqsiDarusAnalytic k lam hh hz).of_norm.hasSum

/-- `alShaqsiDarusAnalytic k lam` preserves $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`). -/
theorem isNormalizedAnalytic_alShaqsiDarusAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) :
    Complex.IsNormalizedAnalytic (alShaqsiDarusAnalytic k lam h) := by
  refine Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_alShaqsiDarusAnalytic k lam hh.differentiableOn,
      alShaqsiDarusAnalytic_zero k lam h, ?_⟩
  have h1 := taylorCoeffZero_alShaqsiDarusAnalytic k lam hh.differentiableOn 1
  simpa [Complex.taylorCoeffZero_one, hh.deriv_zero] using h1

/-- The Al-Shaqsi–Darus harmonic operator
$C_\lambda^k f(z) = C_\lambda^k h(z) + \overline{C_\lambda^k g(z)}$. -/
def alShaqsiDarusOp (k lam : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  alShaqsiDarusAnalytic k lam (analyticPart f) z +
    starRingEnd ℂ (alShaqsiDarusAnalytic k lam (coanalyticPart f) z)

/-- Unfolding definition of `alShaqsiDarusOp`. -/
theorem alShaqsiDarusOp_def (k lam : ℕ) (f : ℂ → ℂ) :
    alShaqsiDarusOp k lam f = fun z : ℂ ↦
      alShaqsiDarusAnalytic k lam (analyticPart f) z +
        starRingEnd ℂ (alShaqsiDarusAnalytic k lam (coanalyticPart f) z) := rfl

/-- Pointwise evaluation of `alShaqsiDarusOp`. -/
@[simp, grind =]
theorem alShaqsiDarusOp_apply (k lam : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    alShaqsiDarusOp k lam f z =
      alShaqsiDarusAnalytic k lam (analyticPart f) z +
        starRingEnd ℂ (alShaqsiDarusAnalytic k lam (coanalyticPart f) z) := rfl

/-- Analytic error-function composite
$C_\lambda^k \mathcal{ERH}(z) = C_\lambda^k (h * E_r \mathfrak{f})(z)$. -/
def alShaqsiDarusErAnalytic (k lam : ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  alShaqsiDarusAnalytic k lam (Complex.hadamardProd h normErrorFunc) z

/-- Unfolding definition of `alShaqsiDarusErAnalytic`. -/
theorem alShaqsiDarusErAnalytic_def (k lam : ℕ) (h : ℂ → ℂ) :
    alShaqsiDarusErAnalytic k lam h =
      fun z : ℂ ↦ alShaqsiDarusAnalytic k lam (Complex.hadamardProd h normErrorFunc) z := rfl

/-- Pointwise evaluation of `alShaqsiDarusErAnalytic`. -/
theorem alShaqsiDarusErAnalytic_apply (k lam : ℕ) (h : ℂ → ℂ) (z : ℂ) :
    alShaqsiDarusErAnalytic k lam h z =
      alShaqsiDarusAnalytic k lam (Complex.hadamardProd h normErrorFunc) z := rfl

/-- `alShaqsiDarusErAnalytic k lam h` is complex analytic on $\mathbb{U}$. -/
theorem analyticOnNhd_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (alShaqsiDarusErAnalytic k lam h) (Metric.ball 0 1) :=
  analyticOnNhd_alShaqsiDarusAnalytic k lam
    (Complex.differentiableOn_hadamardProd hh differentiable_normErrorFunc.differentiableOn)

/-- `alShaqsiDarusErAnalytic k lam h` is complex differentiable on $\mathbb{U}$. -/
theorem differentiableOn_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (alShaqsiDarusErAnalytic k lam h) (Metric.ball 0 1) :=
  (analyticOnNhd_alShaqsiDarusErAnalytic k lam hh).differentiableOn

/-- `alShaqsiDarusErAnalytic k lam h 0 = 0`. -/
@[simp]
theorem alShaqsiDarusErAnalytic_zero (k lam : ℕ) (h : ℂ → ℂ) :
    alShaqsiDarusErAnalytic k lam h 0 = 0 :=
  alShaqsiDarusAnalytic_zero k lam _

/-- Series representation of `alShaqsiDarusErAnalytic k lam h z` on $\mathbb{U}$. -/
theorem hasSum_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum
      (fun m : ℕ ↦ alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
        Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1))
      (alShaqsiDarusErAnalytic k lam h z) := by
  have hprod :=
    Complex.differentiableOn_hadamardProd hh differentiable_normErrorFunc.differentiableOn
  let fn : ℕ → ℂ := fun n ↦
    alShaqsiDarusFactor k lam n * Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) n *
      z ^ n
  have hs : HasSum fn (alShaqsiDarusErAnalytic k lam h z) :=
    (summable_norm_alShaqsiDarusAnalytic k lam hprod hz).of_norm.hasSum
  have hshift := (hasSum_nat_add_iff' (f := fn) 1).mpr hs
  rw [Finset.sum_range_one] at hshift
  simp only [fn, alShaqsiDarusFactor_zero, zero_mul, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  rw [Complex.taylorCoeffZero_hadamardProd hh differentiable_normErrorFunc.differentiableOn (m + 1),
    taylorCoeffZero_normErrorFunc (m + 1)]
  ring

/-- Formal power series of `alShaqsiDarusErAnalytic k lam h` on $\mathbb{U}$ with explicit
coefficients. -/
theorem hasFPowerSeriesOnBall_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall (alShaqsiDarusErAnalytic k lam h)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ alShaqsiDarusFactor k lam n * normErrorCoeff n * Complex.taylorCoeffZero h n))
      0 1 := by
  have hprod :=
    Complex.differentiableOn_hadamardProd hh differentiable_normErrorFunc.differentiableOn
  have heq :
      (fun n ↦ alShaqsiDarusFactor k lam n *
        Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) n) =
      (fun n ↦ alShaqsiDarusFactor k lam n * normErrorCoeff n * Complex.taylorCoeffZero h n) := by
    ext n
    rw [Complex.taylorCoeffZero_hadamardProd hh differentiable_normErrorFunc.differentiableOn n,
      taylorCoeffZero_normErrorFunc n]
    ring
  simpa only [alShaqsiDarusErAnalytic_def, heq] using
    hasFPowerSeriesOnBall_alShaqsiDarusAnalytic k lam hprod

/-- Termwise derivative series for `deriv (alShaqsiDarusErAnalytic k lam h) z` on $\mathbb{U}$. -/
theorem hasSum_deriv_alShaqsiDarusErAnalytic (k lam : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum
      (fun m : ℕ ↦ alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
        Complex.taylorCoeffZero h (m + 1) * ((m + 1 : ℕ) : ℂ) * z ^ m)
      (deriv (alShaqsiDarusErAnalytic k lam h) z) := by
  let c : ℕ → ℂ := fun n ↦
    alShaqsiDarusFactor k lam n * normErrorCoeff n * Complex.taylorCoeffZero h n
  have hfps : HasFPowerSeriesOnBall (alShaqsiDarusErAnalytic k lam h)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    hasFPowerSeriesOnBall_alShaqsiDarusErAnalytic k lam hh
  have hz_e : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)
  have hder : deriv (alShaqsiDarusErAnalytic k lam h) z =
      ∑' n : ℕ, (n.descFactorial 1 : ℂ) * c n * z ^ (n - 1) := by
    rw [← iteratedDeriv_one]
    exact hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_e 1
  let gn : ℕ → ℂ := fun n ↦ (n.descFactorial 1 : ℂ) * c n * z ^ (n - 1)
  have hsumm : Summable gn := by
    have hprod :=
      Complex.differentiableOn_hadamardProd hh differentiable_normErrorFunc.differentiableOn
    have hinj : Function.Injective (fun m : ℕ ↦ m + 1) := add_left_injective 1
    refine (hinj.summable_iff fun n hn ↦ ?_).mp ?_
    · rcases n with _ | m
      · simp [gn]
      · exact False.elim (hn ⟨m, rfl⟩)
    · by_cases hz0 : z = 0
      · subst hz0
        refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
        have hm0 : m ≠ 0 := Finset.notMem_singleton.mp hm
        simp [gn, zero_pow hm0]
      · have hnorm0 := summable_norm_alShaqsiDarusAnalytic (k + 1) lam hprod hz
        have hnorm : Summable (fun m : ℕ ↦
            ‖alShaqsiDarusFactor (k + 1) lam (m + 1) *
              Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) *
              z ^ (m + 1)‖) :=
          hnorm0.comp_injective (add_left_injective 1)
        have hnorm_le : Summable (fun m : ℕ ↦ ‖(gn ∘ fun m : ℕ ↦ m + 1) m‖) := by
          refine (hnorm.mul_left ‖z‖⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
          have hcoeff_eq :
              Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) =
                Complex.taylorCoeffZero h (m + 1) * normErrorCoeff (m + 1) := by
            rw [Complex.taylorCoeffZero_hadamardProd hh
              differentiable_normErrorFunc.differentiableOn (m + 1), taylorCoeffZero_normErrorFunc]
          have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
          have hnorm_eq :
              ‖(gn ∘ fun m : ℕ ↦ m + 1) m‖ =
                ‖z‖⁻¹ * ‖alShaqsiDarusFactor (k + 1) lam (m + 1) *
                  Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) *
                  z ^ (m + 1)‖ := by
            simp only [Function.comp_apply, gn, c, Nat.add_sub_cancel, Nat.descFactorial_one,
              alShaqsiDarusFactor_succ, hcoeff_eq, pow_succ]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
              norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
              Complex.norm_natCast]
            field_simp [hzn]
          exact hnorm_eq.le
        exact hnorm_le.of_norm
  have hsum : HasSum gn (deriv (alShaqsiDarusErAnalytic k lam h) z) := by
    rw [hder]
    exact hsumm.hasSum
  have hshift := (hasSum_nat_add_iff' (f := gn) 1).mpr hsum
  rw [Finset.sum_range_one] at hshift
  simp only [gn, c, alShaqsiDarusFactor_zero, zero_mul, mul_zero, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  simp only [Nat.add_sub_cancel, Nat.descFactorial_one]
  ring

/-- The harmonic error-function operator
$C_\lambda^k \mathcal{ERF}(z)
  = C_\lambda^k \mathcal{ERH}(z) + \overline{C_\lambda^k \mathcal{ERG}(z)}$. -/
def alShaqsiDarusErF (k lam : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  alShaqsiDarusErAnalytic k lam (analyticPart f) z +
    starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z)

/-- Unfolding definition of `alShaqsiDarusErF`. -/
theorem alShaqsiDarusErF_def (k lam : ℕ) (f : ℂ → ℂ) :
    alShaqsiDarusErF k lam f = fun z : ℂ ↦
      alShaqsiDarusErAnalytic k lam (analyticPart f) z +
        starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z) := rfl

/-- Pointwise evaluation of `alShaqsiDarusErF`. -/
@[simp, grind =]
theorem alShaqsiDarusErF_apply (k lam : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    alShaqsiDarusErF k lam f z =
      alShaqsiDarusErAnalytic k lam (analyticPart f) z +
        starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z) := rfl

/-- `alShaqsiDarusErF k lam f` is harmonic on $\mathbb{U}$ for every `f ∈ IsInClassH`. -/
theorem IsInClassH.harmonicOnNhd_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ} (hf : IsInClassH f) :
    InnerProductSpace.HarmonicOnNhd (alShaqsiDarusErF k lam f) (Metric.ball 0 1) :=
  Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_alShaqsiDarusErAnalytic k lam
      hf.isNormalizedAnalytic_analyticPart.differentiableOn)
    (analyticOnNhd_alShaqsiDarusErAnalytic k lam hf.differentiableOn_coanalyticPart)

/-- Wirtinger derivative of `alShaqsiDarusErF k lam f` on $\mathbb{U}$. -/
theorem IsInClassH.planarWirtingerDeriv_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ}
    (hf : IsInClassH f) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Complex.planarWirtingerDeriv (alShaqsiDarusErF k lam f) z =
      deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z := by
  have hd1 := (differentiableOn_alShaqsiDarusErAnalytic k lam
    hf.isNormalizedAnalytic_analyticPart.differentiableOn).differentiableAt
    (isOpen_ball.mem_nhds hz)
  have hd2 := (differentiableOn_alShaqsiDarusErAnalytic k lam
    hf.differentiableOn_coanalyticPart).differentiableAt (isOpen_ball.mem_nhds hz)
  exact Complex.planarWirtingerDeriv_add_conj hd1 hd2

/-- Conjugate Wirtinger derivative of `alShaqsiDarusErF k lam f` on $\mathbb{U}$. -/
theorem IsInClassH.planarWirtingerDerivBar_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ}
    (hf : IsInClassH f) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Complex.planarWirtingerDerivBar (alShaqsiDarusErF k lam f) z =
      starRingEnd ℂ (deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z) := by
  have hd1 := (differentiableOn_alShaqsiDarusErAnalytic k lam
    hf.isNormalizedAnalytic_analyticPart.differentiableOn).differentiableAt
    (isOpen_ball.mem_nhds hz)
  have hd2 := (differentiableOn_alShaqsiDarusErAnalytic k lam
    hf.differentiableOn_coanalyticPart).differentiableAt (isOpen_ball.mem_nhds hz)
  exact Complex.planarWirtingerDerivBar_add_conj hd1 hd2

end AlShaqsiDarus

/-! ### Harmonic starlike error-function classes $\mathcal{E}S_{\mathcal{H}}$ and
$\mathcal{E}S_{\overline{\mathcal{H}}}$ -/

section StarlikeErrorClasses

/-- The angular-derivative quotient $\frac{z F_z(z) - \overline{z} F_{\overline{z}}(z)}{F(z)}$
used to define harmonic starlikeness. -/
def harmonicStarlikeRatio (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z * Complex.planarWirtingerDeriv F z -
    starRingEnd ℂ z * Complex.planarWirtingerDerivBar F z) / F z

/-- Unfolding definition of `harmonicStarlikeRatio`. -/
theorem harmonicStarlikeRatio_def (F : ℂ → ℂ) (z : ℂ) :
    harmonicStarlikeRatio F z =
      (z * Complex.planarWirtingerDeriv F z -
        starRingEnd ℂ z * Complex.planarWirtingerDerivBar F z) / F z := rfl

/-- Evaluation of `harmonicStarlikeRatio` on `alShaqsiDarusErF k lam f` for
`z ∈ Metric.ball 0 1`. -/
theorem IsInClassH.harmonicStarlikeRatio_alShaqsiDarusErF (k lam : ℕ) {f : ℂ → ℂ}
    (hf : IsInClassH f) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z =
      (z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z -
        starRingEnd ℂ (z * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z)) /
        (alShaqsiDarusErAnalytic k lam (analyticPart f) z +
          starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z)) := by
  rw [harmonicStarlikeRatio_def, hf.planarWirtingerDeriv_alShaqsiDarusErF k lam hz,
    hf.planarWirtingerDerivBar_alShaqsiDarusErF k lam hz, map_mul, alShaqsiDarusErF_apply]

/-- The class $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ of harmonic error functions
$f \in \mathcal{H}$ whose operator image $F = C_\lambda^k \mathcal{ERF}$ satisfies
$\Re\left\{\frac{z F_z(z) - \overline{z} F_{\overline{z}}(z)}{F(z)}\right\} \ge \gamma$
at every $z \in \mathbb{U}$ where $F(z) \neq 0$. -/
def IsInClassESH (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsInClassH f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      alShaqsiDarusErF k lam f z ≠ 0 →
        γ ≤ (harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z).re

/-- Unfolding definition of `IsInClassESH`. -/
theorem isInClassESH_def (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) :
    IsInClassESH k lam γ f =
      (IsInClassH f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          alShaqsiDarusErF k lam f z ≠ 0 →
            γ ≤ (harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z).re) := rfl

/-- Characterization of `IsInClassESH`. -/
@[simp, grind =]
theorem isInClassESH_iff {k lam : ℕ} {γ : ℝ} {f : ℂ → ℂ} :
    IsInClassESH k lam γ f ↔
      IsInClassH f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          alShaqsiDarusErF k lam f z ≠ 0 →
            γ ≤ (harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z).re := Iff.rfl

/-- Alternating-sign coefficient condition `(x)`:
$h(z) = z + \sum_{n=2}^{\infty} (-1)^n |a_n| z^n$ and
$g(z) = \sum_{n=1}^{\infty} (-1)^{n-1} |b_n| z^n$. -/
def HasAlternatingForm (f : ℂ → ℂ) : Prop :=
  IsInClassH f ∧
    (∀ m : ℕ, harmonicCoeffA f (m + 2) =
      (((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ : ℝ) : ℂ)) ∧
    (∀ m : ℕ, harmonicCoeffB f (m + 1) =
      (((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖ : ℝ) : ℂ))

/-- Unfolding definition of `HasAlternatingForm`. -/
theorem hasAlternatingForm_def (f : ℂ → ℂ) :
    HasAlternatingForm f =
      (IsInClassH f ∧
        (∀ m : ℕ, harmonicCoeffA f (m + 2) =
          (((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ : ℝ) : ℂ)) ∧
        (∀ m : ℕ, harmonicCoeffB f (m + 1) =
          (((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖ : ℝ) : ℂ))) := rfl

/-- Characterization of `HasAlternatingForm`. -/
@[simp, grind =]
theorem hasAlternatingForm_iff {f : ℂ → ℂ} :
    HasAlternatingForm f ↔
      IsInClassH f ∧
        (∀ m : ℕ, harmonicCoeffA f (m + 2) =
          (((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ : ℝ) : ℂ)) ∧
        (∀ m : ℕ, harmonicCoeffB f (m + 1) =
          (((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖ : ℝ) : ℂ)) := Iff.rfl

/-- Constructor for `HasAlternatingForm` from nonnegative real coefficient sequences `a, b : ℕ → ℝ`
representing $h(z) = z + \sum_{n=2}^{\infty} (-1)^n a_n z^n$ and
$g(z) = \sum_{n=1}^{\infty} (-1)^{n-1} b_n z^n$. -/
theorem hasAlternatingForm_of_nonneg_coeffs {f h g : ℂ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ m : ℕ, 0 ≤ a (m + 2)) (hb : ∀ m : ℕ, 0 ≤ b (m + 1))
    (hh : Complex.IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (heq : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hcoeffA : ∀ m : ℕ,
      Complex.taylorCoeffZero h (m + 2) = (((-1 : ℝ) ^ (m + 2) * a (m + 2) : ℝ) : ℂ))
    (hcoeffB : ∀ m : ℕ,
      Complex.taylorCoeffZero g (m + 1) = (((-1 : ℝ) ^ m * b (m + 1) : ℝ) : ℂ)) :
    HasAlternatingForm f := by
  refine ⟨⟨h, g, hh, hg, hg0, heq⟩, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hA := harmonicCoeffA_eq_of_eqOn hh hg hg0 heq (m + 2)
    rw [hA, hcoeffA m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (ha m)]
  · have hB := harmonicCoeffB_eq_of_eqOn hh hg hg0 heq (m + 1)
    rw [hB, hcoeffB m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (hb m)]

/-- The subfamily $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ of functions in
$\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ having the alternating form `(x)`. -/
def IsInClassESHBar (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) : Prop :=
  HasAlternatingForm f ∧ IsInClassESH k lam γ f

/-- Unfolding definition of `IsInClassESHBar`. -/
theorem isInClassESHBar_def (k lam : ℕ) (γ : ℝ) (f : ℂ → ℂ) :
    IsInClassESHBar k lam γ f = (HasAlternatingForm f ∧ IsInClassESH k lam γ f) := rfl

/-- Characterization of `IsInClassESHBar`. -/
@[simp, grind =]
theorem isInClassESHBar_iff {k lam : ℕ} {γ : ℝ} {f : ℂ → ℂ} :
    IsInClassESHBar k lam γ f ↔ HasAlternatingForm f ∧ IsInClassESH k lam γ f := Iff.rfl

end StarlikeErrorClasses

end Papers.arxiv_2510_20710
