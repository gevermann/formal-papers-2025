module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20824.ProductFourierDecay
public import Papers.arxiv_2511_20824.WavePotentialSplit

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Truncated-Kernel History Coefficient Spectral Decay

This module formalizes the super-bandlimit spectral decay theorem (Theorem 1) for the
truncated-kernel history Fourier coefficients $\alpha(k, t)$ in the TK-WFP algorithm, proved in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20824.angularFourier_eq_forwardFourier1D`: bridge equating `angularFourier`
  with `forwardFourier1D` on $L^1(\mathbb{R})$.
* `Papers.arxiv_2511_20824.windowProduct`, `Papers.arxiv_2511_20824.windowProduct_eq_sub`,
  `Papers.arxiv_2511_20824.kbWindowProduct_eq_sub`,
  `Papers.arxiv_2511_20824.counterexample_windowProduct_large_delta`: product window
  $\psi(\tau) = \phi(\tau)\phi(A - \tau)$, shifted-difference identity for $\delta \le 2\sqrt{3}$,
  and counterexample for $\delta > 2\sqrt{3}$.
* `Papers.arxiv_2511_20824.kbRampDiff`,
  `Papers.arxiv_2511_20824.angularFourier_kbRampDiff`,
  `Papers.arxiv_2511_20824.norm_angularFourier_kbRampDiff_le`,
  `Papers.arxiv_2511_20824.norm_angularFourier_kbRampDiff_lt_weak`: shifted Kaiser–Bessel
  difference ramp, exact Fourier transform, and quadratic decay bounds.
* `Papers.arxiv_2511_20824.historyFourierCoeff_eq_cexp_angularFourier`,
  `Papers.arxiv_2511_20824.kbBandlimit`, `Papers.arxiv_2511_20824.totalBandlimit`,
  `Papers.arxiv_2511_20824.alphaDecayConst`,
  `Papers.arxiv_2511_20824.alphaDecayConstSharp`,
  `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_weak`,
  `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_lt_weak`,
  `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_sharp`,
  `Papers.arxiv_2511_20824.norm_kbHistoryFourierCoeff_le_general_delta`: Theorem 1 spectral decay
  bounds for $\alpha(k, t)$ in both the weak $\varepsilon$-independent and sharp
  $(1 - \varepsilon^2)^{-1}$ forms, plus unrestricted $\delta > 0$.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - Section 3.2,
    Appendix B: `windowProduct`, `windowProduct_eq_sub`,
    `kbRampDiff`, `alphaDecayConst`, `norm_kbHistoryFourierCoeff_le_weak`,
    `norm_kbHistoryFourierCoeff_lt_weak`, `norm_kbHistoryFourierCoeff_le_sharp`,
    `norm_kbHistoryFourierCoeff_le_general_delta`.

## Formalization Notes

* In `arXiv:2511.20824v1`, Appendix B equation (B.11) writes
  $\psi(\tau) = \phi(\tau)\phi(A - \tau) = \phi(\tau) - \phi(\tau - A + \delta)$, which holds
  when $\delta \le A - \delta$ (i.e. $\delta \le 2\sqrt{3}$ for $A = 2\sqrt{3} + \delta$, the
  standing regime of line 720), and fails when $\delta > 2\sqrt{3}$
  (`counterexample_windowProduct_large_delta`). For general $\delta > 0$, the product
  representation $\psi(\tau) = (\phi(\tau) - \phi(\tau - A - \delta))
  (\phi(A - \tau) - \phi((A - \tau) - A - \delta))$ still yields $O(M\varepsilon\|k\|^{-3})$ decay
  (`norm_kbHistoryFourierCoeff_le_general_delta`).
* In Appendix B equation (B.14), combining $|\hat{\psi}(\omega)| \le 2|\widehat{\phi'}(\omega)| /
  |\omega|$ with the $4b\theta/(\delta(1 - \varepsilon^2)) \cdot \varepsilon/|\omega|$ decay of
  $\widehat{\phi'}(\omega)$ yields factor $8b\theta/(\delta(1 - \varepsilon^2))$ rather than
  $4b\theta/\delta$ (`norm_angularFourier_kbRampDiff_le`, `norm_angularFourier_kbRampDiff_lt_weak`),
  carried into `alphaDecayConstSharp` and `alphaDecayConst`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2511_20824

/-! ### 1. Bridge between `angularFourier` and `forwardFourier1D` -/

/-- For any $L^1(\mathbb{R})$ function $f : \mathbb{R} \to \mathbb{C}$, `angularFourier f ω` equals
`forwardFourier1D f ω`. -/
theorem angularFourier_eq_forwardFourier1D {f : ℝ → ℂ} (hf : Integrable f volume) (ω : ℝ) :
    angularFourier f ω = forwardFourier1D f ω := by
  rw [angularFourier_of_integrable hf, forwardFourier1D_def]

/-! ### 2. Product window and shifted Kaiser–Bessel difference ramp -/

/-- The history product window $\psi(\tau) = \phi(\tau)\,\phi(A - \tau)$. -/
def windowProduct (φ : ℝ → ℝ) (A τ : ℝ) : ℝ := φ τ * φ (A - τ)

/-- Definitional unfolding of `windowProduct`. -/
@[simp, grind =]
theorem windowProduct_def (φ : ℝ → ℝ) (A τ : ℝ) :
    windowProduct φ A τ = φ τ * φ (A - τ) := rfl

/-- Exact shifted-difference identity (B.11) for `windowProduct`: when $\phi$ is causal,
saturates to $1$ above $\delta$, satisfies $\phi(\delta - s) = 1 - \phi(s)$, and
$\delta \le A - \delta$, we have $\phi(\tau)\phi(A - \tau) = \phi(\tau) - \phi(\tau - A + \delta)$
for every $\tau \in \mathbb{R}$. -/
theorem windowProduct_eq_sub {φ : ℝ → ℝ} {δ A : ℝ}
    (hφ0 : ∀ s ≤ 0, φ s = 0) (hφ1 : ∀ s, δ ≤ s → φ s = 1)
    (hφsym : ∀ s, φ (δ - s) = 1 - φ s) (hδ0 : 0 ≤ δ) (hδA : δ ≤ A - δ) (τ : ℝ) :
    windowProduct φ A τ = φ τ - φ (τ - A + δ) := by
  rw [windowProduct_def]
  rcases le_or_gt τ 0 with hτ0 | hτ0
  · have hsub : τ - A + δ ≤ 0 := by linarith
    rw [hφ0 τ hτ0, hφ0 (τ - A + δ) hsub, zero_mul, sub_zero]
  · rcases lt_or_ge τ δ with hτδ | hτδ
    · have hAτ : δ ≤ A - τ := by linarith
      have hsub : τ - A + δ ≤ 0 := by linarith
      rw [hφ1 (A - τ) hAτ, hφ0 (τ - A + δ) hsub, mul_one, sub_zero]
    · have hτ_one : φ τ = 1 := hφ1 τ hτδ
      have hsym : φ (A - τ) = 1 - φ (τ - A + δ) := by
        simpa [show δ - (τ - A + δ) = A - τ by ring] using hφsym (τ - A + δ)
      rw [hτ_one, one_mul, hsym]

/-- Kaiser–Bessel specialization of `windowProduct_eq_sub` on `truncationHorizon δ = 2√3 + δ`
whenever $0 < \delta \le 2\sqrt{3}$ and $b \ne 0$. -/
theorem kbWindowProduct_eq_sub {b δ : ℝ} (hb : b ≠ 0) (hδ0 : 0 < δ)
    (hδle : δ ≤ 2 * Real.sqrt 3) (τ : ℝ) :
    windowProduct (kbWindow b δ) (truncationHorizon δ) τ =
      kbWindow b δ τ - kbWindow b δ (τ - 2 * Real.sqrt 3) := by
  have hδA : δ ≤ truncationHorizon δ - δ := by rw [truncationHorizon_sub_self]; exact hδle
  have heq := windowProduct_eq_sub (fun _ hs ↦ kbWindow_of_nonpos hs)
    (fun _ hs ↦ kbWindow_of_ge hδ0 hb hs) (fun s ↦ kbWindow_sub_self hδ0 hb s) hδ0.le hδA τ
  rw [heq, truncationHorizon_def]
  congr 2; ring

/-- Counterexample showing that for $\delta = 4 > 2\sqrt{3}$ (so $\delta > A - \delta$),
equation (B.11) $\phi(\tau)\phi(A - \tau) = \phi(\tau) - \phi(\tau - A + \delta)$ fails at
$\tau = 7/2$ and $b = 1$. -/
theorem counterexample_windowProduct_large_delta :
    windowProduct (kbWindow 1 4) (truncationHorizon 4) (7 / 2) ≠
      kbWindow 1 4 (7 / 2) - kbWindow 1 4 (7 / 2 - 2 * Real.sqrt 3) := by
  have hsq : (2 * Real.sqrt 3) ^ 2 < (7 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2s3_lt : 2 * Real.sqrt 3 < 7 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hq_pos : 0 < kbWindow 1 4 (7 / 2 - 2 * Real.sqrt 3) := by
    have hmem : 7 / 2 - 2 * Real.sqrt 3 ∈ Set.Icc (0 : ℝ) 4 :=
      ⟨by linarith, by linarith [Real.sqrt_nonneg 3]⟩
    have hlt := strictMonoOn_kbWindow one_pos (by norm_num : (0 : ℝ) < 4)
      ⟨le_rfl, by norm_num⟩ hmem (by linarith)
    simpa [kbWindow_of_nonpos le_rfl] using hlt
  have hp_lt_one : kbWindow 1 4 (7 / 2) < 1 := by
    have hlt := strictMonoOn_kbWindow one_pos (by norm_num : (0 : ℝ) < 4)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (7 / 2 : ℝ) < 4)
    simpa [kbWindow_of_ge (by norm_num : (0 : ℝ) < 4) one_ne_zero le_rfl] using hlt
  have hsym : kbWindow 1 4 (truncationHorizon 4 - 7 / 2) =
      1 - kbWindow 1 4 (7 / 2 - 2 * Real.sqrt 3) := by
    have hrew : truncationHorizon 4 - 7 / 2 = 4 - (7 / 2 - 2 * Real.sqrt 3) := by
      rw [truncationHorizon_def]; ring
    rw [hrew, kbWindow_sub_self (by norm_num : (0 : ℝ) < 4) one_ne_zero]
  rw [windowProduct_def, hsym]
  intro heq
  have hprod : (1 - kbWindow 1 4 (7 / 2)) * kbWindow 1 4 (7 / 2 - 2 * Real.sqrt 3) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith

/-- Shifted Kaiser–Bessel difference ramp $\psi_L(\tau) = \phi(\tau) - \phi(\tau - L)$. -/
def kbRampDiff (b δ L τ : ℝ) : ℝ := kbWindow b δ τ - kbWindow b δ (τ - L)

/-- Definitional unfolding of `kbRampDiff`. -/
@[simp, grind =]
theorem kbRampDiff_def (b δ L τ : ℝ) :
    kbRampDiff b δ L τ = kbWindow b δ τ - kbWindow b δ (τ - L) := rfl

/-- Integral representation $\psi_L(\tau) = \int_{\tau - L}^\tau \phi'(s)\,ds$. -/
theorem kbRampDiff_eq_intervalIntegral (b δ L τ : ℝ) :
    kbRampDiff b δ L τ = ∫ s in (τ - L)..τ, kbWindowDeriv b δ s := by
  rw [kbRampDiff_def, kbWindow_def, kbWindow_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kbWindowDeriv b δ 0 (τ - L))
      (intervalIntegrable_kbWindowDeriv b δ (τ - L) τ)]
  ring

/-- Continuity of `kbRampDiff b δ L`. -/
theorem continuous_kbRampDiff (b δ L : ℝ) : Continuous (kbRampDiff b δ L) :=
  (continuous_kbWindow b δ).sub
    ((continuous_kbWindow b δ).comp (continuous_id.sub continuous_const))

/-- Nonnegativity of `kbRampDiff b δ L` for $b > 0$, $\delta > 0$, and $L \ge 0$. -/
theorem kbRampDiff_nonneg {b δ L : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hL : 0 ≤ L) (τ : ℝ) :
    0 ≤ kbRampDiff b δ L τ := by
  rw [kbRampDiff_def]
  linarith [monotone_kbWindow hb hδ (show τ - L ≤ τ by linarith)]

/-- Upper bound `kbRampDiff b δ L τ ≤ 1` for $b > 0$, $\delta > 0$, and $L \ge 0$. -/
theorem kbRampDiff_le_one {b δ L : ℝ} (hb : 0 < b) (hδ : 0 < δ) (τ : ℝ) :
    kbRampDiff b δ L τ ≤ 1 := by
  rw [kbRampDiff_def]
  linarith [kbWindow_le_one hb hδ τ, kbWindow_nonneg hb hδ (τ - L)]

/-- `kbRampDiff b δ L τ` vanishes outside $[0, L + \delta]$ when $b \ne 0$, $\delta > 0$,
and $0 \le L$. -/
theorem kbRampDiff_eq_zero_of_notMem_Icc {b δ L τ : ℝ} (hb : b ≠ 0) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hτ : τ ∉ Set.Icc 0 (L + δ)) : kbRampDiff b δ L τ = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
  rw [kbRampDiff_def]
  rcases hτ with hlt | hgt
  · rw [kbWindow_of_nonpos hlt.le, kbWindow_of_nonpos (by linarith), sub_zero]
  · rw [kbWindow_of_ge hδ hb (by linarith), kbWindow_of_ge hδ hb (by linarith), sub_self]

/-- Compact support of `kbRampDiff b δ L` contained in $[0, L + \delta]$. -/
theorem hasCompactSupport_kbRampDiff {b δ L : ℝ} (hb : b ≠ 0) (hδ : 0 < δ) (hL : 0 ≤ L) :
    HasCompactSupport (kbRampDiff b δ L) :=
  HasCompactSupport.of_support_subset_isCompact (K := Set.Icc 0 (L + δ)) isCompact_Icc
    fun _ hτ ↦ by
      rw [Function.mem_support] at hτ
      by_contra hnot
      exact hτ (kbRampDiff_eq_zero_of_notMem_Icc hb hδ hL hnot)

/-- $L^1(\mathbb{R})$ integrability of the complexified shifted difference ramp `kbRampDiff`. -/
theorem integrable_kbRampDiff_ofReal {b δ L : ℝ} (hb : b ≠ 0) (hδ : 0 < δ) (hL : 0 ≤ L) :
    Integrable (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_kbRampDiff b δ L)).integrable_of_hasCompactSupport
    ((hasCompactSupport_kbRampDiff hb hδ hL).comp_left Complex.ofReal_zero)

/-- $L^2(\mathbb{R})$ membership of the complexified shifted difference ramp `kbRampDiff`. -/
theorem memLp_two_kbRampDiff_ofReal {b δ L : ℝ} (hb : b ≠ 0) (hδ : 0 < δ) (hL : 0 ≤ L) :
    MemLp (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp (continuous_kbRampDiff b δ L)).memLp_of_hasCompactSupport
    ((hasCompactSupport_kbRampDiff hb hδ hL).comp_left Complex.ofReal_zero)

/-- Exact $L^1$ norm $\int_{\mathbb{R}} |\psi_L(\tau)|\,d\tau = L$ for $b > 0$, $\delta > 0$, and
$L \ge 0$. -/
theorem integral_abs_kbRampDiff {b δ L : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hL : 0 ≤ L) :
    ∫ τ : ℝ, |kbRampDiff b δ L τ| = L := by
  have hpos_eq : (fun τ : ℝ ↦ |kbRampDiff b δ L τ|) = kbRampDiff b δ L :=
    funext fun τ ↦ abs_of_nonneg (kbRampDiff_nonneg hb hδ hL τ)
  rw [hpos_eq]
  have hIcc : ∫ τ : ℝ, kbRampDiff b δ L τ = ∫ τ in (0 : ℝ)..(L + δ), kbRampDiff b δ L τ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun τ hτ ↦ kbRampDiff_eq_zero_of_notMem_Icc hb.ne' hδ hL hτ).symm
  rw [hIcc]
  have hsub : (∫ τ in (0 : ℝ)..(L + δ), kbRampDiff b δ L τ) =
      (∫ τ in (0 : ℝ)..(L + δ), kbWindow b δ τ) -
        ∫ τ in (0 : ℝ)..(L + δ), kbWindow b δ (τ - L) :=
    intervalIntegral.integral_sub
      ((continuous_kbWindow b δ).intervalIntegrable _ _)
      (((continuous_kbWindow b δ).comp (continuous_id.sub continuous_const)).intervalIntegrable
        _ _)
  have hshift : (∫ τ in (0 : ℝ)..(L + δ), kbWindow b δ (τ - L)) =
      ∫ u in (-L : ℝ)..δ, kbWindow b δ u := by
    simpa only [zero_sub, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_right (kbWindow b δ) L (a := 0) (b := L + δ)
  rw [hsub, hshift]
  have hadj_top := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_kbWindow b δ).intervalIntegrable (μ := volume) 0 δ)
    ((continuous_kbWindow b δ).intervalIntegrable (μ := volume) δ (L + δ))
  have hadj_bot := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_kbWindow b δ).intervalIntegrable (μ := volume) (-L) 0)
    ((continuous_kbWindow b δ).intervalIntegrable (μ := volume) 0 δ)
  have hzero : ∫ τ in (-L : ℝ)..0, kbWindow b δ τ = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
      kbWindow_of_nonpos hτ.2
  have hone : ∫ τ in δ..(L + δ), kbWindow b δ τ = ∫ _ in δ..(L + δ), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact kbWindow_of_ge hδ hb.ne' hτ.1
  rw [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    show L + δ - δ = L by ring] at hadj_top
  rw [hzero, zero_add] at hadj_bot
  rw [← hadj_top, ← hadj_bot]
  ring

/-- Exact 1D angular Fourier transform (B.12) of the shifted Kaiser–Bessel difference ramp: for
$b \ne 0$, $\delta > 0$, $L \ge 0$, and $\omega \ne 0$,
$\widehat{\psi_L}(\omega) = \frac{\widehat{\phi'}(\omega)}{i\omega}(e^{i\omega L} - 1)$. -/
theorem angularFourier_kbRampDiff {b δ L : ℝ} (hb : b ≠ 0) (hδ : 0 < δ) (hL : 0 ≤ L)
    {ω : ℝ} (hω : ω ≠ 0) :
    angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) ω =
      forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv b δ s : ℂ)) ω / (Complex.I * (ω : ℂ)) *
        (Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1) := by
  have hint_diff : Integrable (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) volume :=
    integrable_kbRampDiff_ofReal hb hδ hL
  rw [angularFourier_of_integrable hint_diff]
  have hIcc : (∫ τ : ℝ, (kbRampDiff b δ L τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      ∫ τ in (0 : ℝ)..(L + δ), (kbRampDiff b δ L τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
      rw [kbRampDiff_eq_zero_of_notMem_Icc hb hδ hL hτ, Complex.ofReal_zero, zero_mul]).symm
  rw [hIcc]
  have hcexp_cont : Continuous (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal))
  have hsub_int : (∫ τ in (0 : ℝ)..(L + δ), (kbRampDiff b δ L τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (∫ τ in (0 : ℝ)..(L + δ), (kbWindow b δ τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) -
      ∫ τ in (0 : ℝ)..(L + δ), (kbWindow b δ (τ - L) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (kbWindow b δ τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) volume 0 (L + δ) :=
      ((Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).mul hcexp_cont).intervalIntegrable
        _ _
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (kbWindow b δ (τ - L) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) volume 0 (L + δ) :=
      ((Complex.continuous_ofReal.comp ((continuous_kbWindow b δ).comp
        (continuous_id.sub continuous_const))).mul hcexp_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [kbRampDiff_def, sub_mul]
  have hshift_term : (∫ τ in (0 : ℝ)..(L + δ), (kbWindow b δ (τ - L) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) *
        ∫ u in (0 : ℝ)..δ, (kbWindow b δ u : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) := by
    have hcexpL : Continuous (fun u : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((u + L : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)))
    have hcov : (∫ τ in (0 : ℝ)..(L + δ), (kbWindow b δ (τ - L) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
        ∫ u in (-L : ℝ)..δ, (kbWindow b δ u : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((u + L : ℝ) : ℂ)) := by
      simpa only [zero_sub, add_sub_cancel_left, sub_add_cancel] using
        intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ (kbWindow b δ u : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((u + L : ℝ) : ℂ))) L (a := 0) (b := L + δ)
    rw [hcov]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (((Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).mul hcexpL).intervalIntegrable
        (μ := volume) (-L) 0)
      (((Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).mul hcexpL).intervalIntegrable
        (μ := volume) 0 δ)
    dsimp only [Function.comp_apply, Pi.mul_apply] at hadj
    have hzero : (∫ u in (-L : ℝ)..0, (kbWindow b δ u : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((u + L : ℝ) : ℂ))) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [kbWindow_of_nonpos hu.2]
    rw [hzero, zero_add] at hadj
    rw [← hadj, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : Complex.I * (ω : ℂ) * ((u + L : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * (L : ℂ) + Complex.I * (ω : ℂ) * (u : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  have hfirst_term : (∫ τ in (0 : ℝ)..(L + δ), (kbWindow b δ τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (∫ τ in (0 : ℝ)..δ, (kbWindow b δ τ : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) +
      ∫ τ in δ..(L + δ), Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (((Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).mul
        hcexp_cont).intervalIntegrable (μ := volume) 0 δ)
      (((Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).mul
        hcexp_cont).intervalIntegrable (μ := volume) δ (L + δ))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hadj
    rw [← hadj]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hτ
    rw [kbWindow_of_ge hδ hb hτ.1, Complex.ofReal_one, one_mul]
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have htail_int : (∫ τ in δ..(L + δ), Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (Complex.exp (Complex.I * (ω : ℂ) * ((L + δ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (ω : ℂ) * (δ : ℂ))) / (Complex.I * (ω : ℂ)) := by
    have hderiv : ∀ τ ∈ Set.uIcc δ (L + δ), HasDerivAt
        (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) / (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) τ := fun τ _ ↦ by
      have hid : HasDerivAt (fun x : ℝ ↦ Complex.I * (ω : ℂ) * (x : ℂ))
          (Complex.I * (ω : ℂ)) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * (ω : ℂ))
      have hexp := (Complex.hasDerivAt_exp (Complex.I * (ω : ℂ) * (τ : ℂ))).comp τ hid
      exact (hexp.div_const (Complex.I * (ω : ℂ))).congr_deriv
        (mul_div_cancel_right₀ _ hIω)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcexp_cont.intervalIntegrable _ _)]
    ring
  have hibp_base : (∫ u in (0 : ℝ)..δ, (kbWindow b δ u : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))) =
      (Complex.exp (Complex.I * (ω : ℂ) * (δ : ℂ)) -
        forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv b δ s : ℂ)) ω) /
        (Complex.I * (ω : ℂ)) := by
    let uFn : ℝ → ℂ := fun t ↦ (kbWindow b δ t : ℂ)
    let uFn' : ℝ → ℂ := fun t ↦ (kbWindowSmoothCore b δ t : ℂ)
    let vFn : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))
    let vFn' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    have hcongr_lhs : (∫ u in (0 : ℝ)..δ, (kbWindow b δ u : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))) =
        ∫ u in (0 : ℝ)..δ, uFn u * vFn' u := rfl
    have hu_cont : ContinuousOn uFn (Set.uIcc 0 δ) :=
      (Complex.continuous_ofReal.comp (continuous_kbWindow b δ)).continuousOn
    have hu_deriv : ∀ t ∈ Set.Ioo (min 0 δ) (max 0 δ), HasDerivAt uFn (uFn' t) t := by
      rw [min_eq_left hδ.le, max_eq_right hδ.le]
      intro t ht
      have hd := (hasDerivAt_kbWindow_on_Ioo (b := b) ht).ofReal_comp
      rw [kbWindowDeriv_eq_smoothCore_on_Icc hδ ⟨ht.1.le, ht.2.le⟩] at hd
      exact hd
    have hv_cont : ContinuousOn vFn (Set.uIcc 0 δ) :=
      (hcexp_cont.div_const _).continuousOn
    have hv_deriv : ∀ t ∈ Set.Ioo (min 0 δ) (max 0 δ), HasDerivAt vFn (vFn' t) t := fun t _ ↦ by
      have hid : HasDerivAt (fun x : ℝ ↦ Complex.I * (ω : ℂ) * (x : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
      have hexp := (Complex.hasDerivAt_exp (Complex.I * (ω : ℂ) * (t : ℂ))).comp t hid
      exact (hexp.div_const (Complex.I * (ω : ℂ))).congr_deriv
        (mul_div_cancel_right₀ _ hIω)
    have hu'_int : IntervalIntegrable uFn' volume 0 δ :=
      (Complex.continuous_ofReal.comp
        (contDiff_kbWindowSmoothCore b δ).continuous).intervalIntegrable _ _
    have hv'_int : IntervalIntegrable vFn' volume 0 δ := hcexp_cont.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hft_supp : forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv b δ s : ℂ)) ω =
        ∫ s in (0 : ℝ)..δ, uFn' s * vFn' s := by
      rw [forwardFourier1D_def, intervalIntegral.integral_of_le hδ.le,
        ← integral_Icc_eq_integral_Ioc]
      refine Eq.trans (b := ∫ t in Set.Icc 0 δ,
          (kbWindowDeriv b δ t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) ?_
        (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      · symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
        have h0 : kbWindowDeriv b δ s = 0 := by
          rw [kbWindowDeriv_def]; split_ifs with h
          · exact absurd h hs
          · rfl
        rw [h0, Complex.ofReal_zero, zero_mul]
      · dsimp only [uFn', vFn']
        rw [kbWindowDeriv_eq_smoothCore_on_Icc hδ hs]
    have hprod_int : (∫ t in (0 : ℝ)..δ, uFn' t * vFn t) =
        forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv b δ s : ℂ)) ω / (Complex.I * (ω : ℂ)) := by
      rw [hft_supp, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [uFn', vFn, vFn']; ring
    rw [hcongr_lhs, hibp, hprod_int]
    simp only [uFn, vFn, kbWindow_of_nonpos le_rfl, kbWindow_of_ge hδ hb le_rfl,
      Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, sub_zero]
    ring
  rw [hsub_int, hshift_term, hfirst_term, htail_int, hibp_base]
  have hexp_add : Complex.exp (Complex.I * (ω : ℂ) * ((L + δ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (δ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_add]
  field_simp [hIω]
  ring

/-- Sharp $(1 - \varepsilon^2)^{-1}$ quadratic Fourier decay bound (B.14) for `kbRampDiff`
whenever $b = \ln(1/\varepsilon)$, $\delta > 0$, $0 < \varepsilon < 1$, $\theta > 1$, $L \ge 0$,
and $|\omega| \ge \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$. -/
theorem norm_angularFourier_kbRampDiff_le {δ ε θ L ω : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hθ : 1 < θ) (hL : 0 ≤ L)
    (hω : 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff (kbShape ε) δ L τ : ℂ)) ω‖ ≤
      (8 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * ε / ω ^ 2 := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hθ2_gt : 1 < θ ^ 2 := one_lt_pow₀ hθ two_ne_zero
  have hsub_pos : 0 < 1 - 1 / θ ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hθ2_gt)
  have hden1 : 0 < 1 - ε ^ 2 := by nlinarith
  have hK1_pos : 0 < 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) := by positivity
  have hω_pos : 0 < |ω| := hK1_pos.trans_le hω
  have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  rw [angularFourier_kbRampDiff hb.ne' hδ hL hω_ne, norm_mul, norm_div]
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_le : ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hexp1 : ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ))‖ = 1 := by
      rw [show Complex.I * (ω : ℂ) * (L : ℂ) = ((ω * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, norm_one]; norm_num
  have hft_le := norm_forwardFourier1D_kbWindowDeriv_le hδ hε0 hε1 hθ hω
  rw [hden]
  calc
    ‖forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv (kbShape ε) δ s : ℂ)) ω‖ / |ω| *
        ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1‖
        ≤ ((4 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * (ε / |ω|)) / |ω| * 2 := by
          gcongr
    _ = (8 * kbShape ε * θ / (δ * (1 - ε ^ 2))) * ε / ω ^ 2 := by
          rw [← sq_abs ω]; ring

/-- Strict $\varepsilon$-independent-prefactor quadratic Fourier decay bound for `kbRampDiff`
whenever $b = \ln(1/\varepsilon)$, $\delta > 0$, $0 < \varepsilon < 1$, $\theta > 1$, $L \ge 0$,
and $|\omega| \ge \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$. -/
theorem norm_angularFourier_kbRampDiff_lt_weak {δ ε θ L ω : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hθ : 1 < θ) (hL : 0 ≤ L)
    (hω : 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) ≤ |ω|) :
    ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff (kbShape ε) δ L τ : ℂ)) ω‖ <
      (4 * (2 * kbShape ε + 1) * θ / δ) * ε / ω ^ 2 := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hθ2_gt : 1 < θ ^ 2 := one_lt_pow₀ hθ two_ne_zero
  have hsub_pos : 0 < 1 - 1 / θ ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hθ2_gt)
  have hK1_pos : 0 < 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) := by positivity
  have hω_pos : 0 < |ω| := hK1_pos.trans_le hω
  have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  rw [angularFourier_kbRampDiff hb.ne' hδ hL hω_ne, norm_mul, norm_div]
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_le : ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hexp1 : ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ))‖ = 1 := by
      rw [show Complex.I * (ω : ℂ) * (L : ℂ) = ((ω * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, norm_one]; norm_num
  have hft_lt := norm_forwardFourier1D_kbWindowDeriv_lt_weak hδ hε0 hε1 hθ hω
  rw [hden]
  calc
    ‖forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv (kbShape ε) δ s : ℂ)) ω‖ / |ω| *
        ‖Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1‖
        < ((2 * (2 * kbShape ε + 1) * θ / δ) * (ε / |ω|)) / |ω| * 2 := by
          have h1 : ‖forwardFourier1D (fun s : ℝ ↦ (kbWindowDeriv (kbShape ε) δ s : ℂ)) ω‖ / |ω| <
              ((2 * (2 * kbShape ε + 1) * θ / δ) * (ε / |ω|)) / |ω| :=
            div_lt_div_of_pos_right hft_lt hω_pos
          rcases eq_or_lt_of_le (norm_nonneg
              (Complex.exp (Complex.I * (ω : ℂ) * (L : ℂ)) - 1)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact lt_of_le_of_lt
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (mul_lt_mul_of_pos_right h1 two_pos)
    _ = (4 * (2 * kbShape ε + 1) * θ / δ) * ε / ω ^ 2 := by
          rw [← sq_abs ω]; ring

/-! ### 3. Theorem 1: super-bandlimit decay of $\alpha(k, t)$ -/

/-- Complex-exponential decomposition of `historyFourierCoeff` via `angularFourier` assuming only
$\sigma_j \in L^1(\mathbb{R})$ (without continuity of $\sigma_j$). -/
theorem historyFourierCoeff_eq_cexp_angularFourier {φ : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Integrable (σ j) volume)
    {k : Space3} (hk : k ≠ 0) (t : ℝ) :
    let χ : ℝ → ℂ := fun τ ↦
      sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)
    historyFourierCoeff φ A M y σ k t =
      (Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) * angularFourier χ (-‖k‖) -
        Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) * angularFourier χ ‖k‖) /
        (2 * Complex.I * (‖k‖ : ℂ)) := by
  intro χ
  have hκ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hS_int : Integrable (sourceSpatialFT M y σ k) volume := integrable_sourceSpatialFT y hσ k
  have hcont_w : Continuous (fun τ : ℝ ↦ (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_const.sub continuous_id))).mul
      (Complex.continuous_ofReal.comp
        (hφ_cont.comp ((continuous_const.sub continuous_const).add continuous_id)))
  have hφ_bdd : ∃ C : ℝ, ∀ τ : ℝ, ‖(φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
      (hcont_w.norm.continuousOn : ContinuousOn
        (fun τ : ℝ ↦ ‖(φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)‖) (Set.Icc (t - A) t))
    refine ⟨max C 0, fun τ ↦ ?_⟩
    by_cases hτ : τ ∈ Set.Icc (t - A) t
    · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left C 0)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
      have h0 : ‖(φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)‖ = 0 := by
        rcases hτ with hlt | hgt
        · simp [hφ0 (A - t + τ) (by linarith)]
        · simp [hφ0 (t - τ) (by linarith)]
      rw [h0]; exact le_max_right C 0
  obtain ⟨C, hC⟩ := hφ_bdd
  have hχ_int : Integrable χ volume := by
    refine (hS_int.bdd_mul hcont_w.aestronglyMeasurable (.of_forall hC)).congr
      (.of_forall fun τ ↦ ?_)
    dsimp only [χ]; ring
  have hint_neg : Integrable (fun τ : ℝ ↦
      Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
        (χ τ * Complex.exp (Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ)))) volume := by
    have hce : Continuous (fun τ : ℝ ↦ Complex.exp (Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine ((hχ_int.bdd_mul hce.aestronglyMeasurable (.of_forall fun τ ↦ by
      rw [show Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ) =
          ((-‖k‖ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).congr (.of_forall fun τ ↦ mul_comm _ _)).const_mul _
  have hint_pos : Integrable (fun τ : ℝ ↦
      Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
        (χ τ * Complex.exp (Complex.I * (‖k‖ : ℂ) * (τ : ℂ)))) volume := by
    have hce : Continuous (fun τ : ℝ ↦ Complex.exp (Complex.I * (‖k‖ : ℂ) * (τ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine ((hχ_int.bdd_mul hce.aestronglyMeasurable (.of_forall fun τ ↦ by
      rw [show Complex.I * (‖k‖ : ℂ) * (τ : ℂ) =
          ((‖k‖ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).congr (.of_forall fun τ ↦ mul_comm _ _)).const_mul _
  rw [historyFourierCoeff_eq_integral_univ hA hφ0 M y σ k t]
  have hrew : (fun τ : ℝ ↦
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) =
      fun τ : ℝ ↦
        (Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
            (χ τ * Complex.exp (Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ))) -
          Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
            (χ τ * Complex.exp (Complex.I * (‖k‖ : ℂ) * (τ : ℂ)))) /
          (2 * Complex.I * (‖k‖ : ℂ)) := by
    ext τ; rw [waveSinKernel_ofReal_eq_cexp hκ (t - τ)]
    have he1 : Complex.I * (‖k‖ : ℂ) * ((t - τ : ℝ) : ℂ) =
        Complex.I * (‖k‖ : ℂ) * (t : ℂ) + Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast; ring
    have he2 : -Complex.I * (‖k‖ : ℂ) * ((t - τ : ℝ) : ℂ) =
        -Complex.I * (‖k‖ : ℂ) * (t : ℂ) + Complex.I * (‖k‖ : ℂ) * (τ : ℂ) := by
      push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add]; dsimp only [χ]; ring
  rw [hrew, integral_div, integral_sub hint_neg hint_pos, integral_const_mul, integral_const_mul,
    angularFourier_of_integrable hχ_int (-‖k‖), angularFourier_of_integrable hχ_int ‖k‖]

/-- Kaiser–Bessel $\varepsilon$-bandlimit $K_1 = \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$ with
$b = \ln(1/\varepsilon)$. -/
def kbBandlimit (ε δ θ : ℝ) : ℝ :=
  2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2))

/-- Definitional unfolding of `kbBandlimit`. -/
@[simp, grind =]
theorem kbBandlimit_def (ε δ θ : ℝ) :
    kbBandlimit ε δ θ = 2 * kbShape ε / (δ * Real.sqrt (1 - 1 / θ ^ 2)) := rfl

/-- Total spectral bandlimit $K = K_0 + \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$ in Theorem 1. -/
def totalBandlimit (K₀ ε δ θ : ℝ) : ℝ := K₀ + kbBandlimit ε δ θ

/-- Definitional unfolding of `totalBandlimit`. -/
@[simp, grind =]
theorem totalBandlimit_def (K₀ ε δ θ : ℝ) :
    totalBandlimit K₀ ε δ θ = K₀ + kbBandlimit ε δ θ := rfl

/-- Abstract prefactor matching (B.18)–(B.20) for a product bound
$|\hat{\chi}(k, t; \omega)| \le C_1 \varepsilon / \omega^2$ with window tail factor $C_2$. -/
def alphaDecayConstCore (K₀ P K₁ C₂ Lw : ℝ) : ℝ :=
  let K := K₀ + K₁
  (1 / (2 * Real.pi)) *
    (C₂ * (2 * K₀ * P + 2 / K₀) * (K / K₁) ^ 2 +
      (2 * K₁ * Lw + 2 * C₂ / K₁) * (K / K₀) ^ 2 +
      8 * C₂ * (K / (K₀ * K₁)))

/-- Definitional unfolding of `alphaDecayConstCore`. -/
theorem alphaDecayConstCore_def (K₀ P K₁ C₂ Lw : ℝ) :
    alphaDecayConstCore K₀ P K₁ C₂ Lw =
      (1 / (2 * Real.pi)) *
        (C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 +
          (2 * K₁ * Lw + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 +
          8 * C₂ * ((K₀ + K₁) / (K₀ * K₁))) := rfl

/-- Explicit $\varepsilon$-independent Theorem 1 decay constant $C(K_0, P, b, \delta, A, \theta)$
using the weak-growth window prefactor $C_2 = 4(2b + 1)\theta / \delta$. -/
def alphaDecayConst (K₀ P b δ A θ : ℝ) : ℝ :=
  let K₁ := 2 * b / (δ * Real.sqrt (1 - 1 / θ ^ 2))
  let C₂ := 4 * (2 * b + 1) * θ / δ
  alphaDecayConstCore K₀ P K₁ C₂ A

/-- Definitional unfolding of `alphaDecayConst`. -/
theorem alphaDecayConst_def (K₀ P b δ A θ : ℝ) :
    alphaDecayConst K₀ P b δ A θ =
      alphaDecayConstCore K₀ P (2 * b / (δ * Real.sqrt (1 - 1 / θ ^ 2)))
        (4 * (2 * b + 1) * θ / δ) A := rfl

/-- Sharp $(1 - \varepsilon^2)^{-1}$ Theorem 1 decay constant $C_{\mathrm{sharp}}(K_0, P, b,
\delta, A, \theta, \varepsilon)$ using the exact factor $C_2 = \frac{8b\theta}{\delta(1 -
\varepsilon^2)}$ from (B.14). -/
def alphaDecayConstSharp (K₀ P b δ A θ ε : ℝ) : ℝ :=
  let K₁ := 2 * b / (δ * Real.sqrt (1 - 1 / θ ^ 2))
  let C₂ := 8 * b * θ / (δ * (1 - ε ^ 2))
  alphaDecayConstCore K₀ P K₁ C₂ A

/-- Definitional unfolding of `alphaDecayConstSharp`. -/
theorem alphaDecayConstSharp_def (K₀ P b δ A θ ε : ℝ) :
    alphaDecayConstSharp K₀ P b δ A θ ε =
      alphaDecayConstCore K₀ P (2 * b / (δ * Real.sqrt (1 - 1 / θ ^ 2)))
        (8 * b * θ / (δ * (1 - ε ^ 2))) A := rfl

private lemma sourceSpatialFT_decay {M : ℕ} {K₀ ε : ℝ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    (k : Space3) {ω : ℝ} (hω : K₀ < |ω|) :
    ‖angularFourier (sourceSpatialFT M y σ k) ω‖ ≤ (M : ℝ) * ε / ω ^ 2 := by
  have hS_int : Integrable (sourceSpatialFT M y σ k) volume := integrable_sourceSpatialFT y hσ_l1 k
  rw [angularFourier_eq_forwardFourier1D hS_int]
  refine (norm_forwardFourier1D_sourceSpatialFT_le y hσ_l1 k ω).trans ?_
  calc
    ∑ j : Fin M, ‖forwardFourier1D (fun s : ℝ ↦ (σ j s : ℂ)) ω‖
        = ∑ j : Fin M, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ω‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hj_int : Integrable (fun s : ℝ ↦ (σ j s : ℂ)) volume := (hσ_l1 j).ofReal
            rw [← angularFourier_eq_forwardFourier1D hj_int ω]
    _ ≤ ∑ _ : Fin M, ε / ω ^ 2 := Finset.sum_le_sum fun j _ ↦ hσ_decay j ω hω
    _ = (M : ℝ) * ε / ω ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma integral_norm_angularFourier_sourceSpatialFT_le {M : ℕ} {K₀ P ε : ℝ}
    (hK₀ : 0 < K₀) (hε0 : 0 < ε) (hε1 : ε < 1) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    (k : Space3) :
    (∫ ξ : ℝ, ‖angularFourier (sourceSpatialFT M y σ k) ξ‖) ≤
      (M : ℝ) * (2 * K₀ * P + 2 / K₀) := by
  have hS_int : Integrable (sourceSpatialFT M y σ k) volume := integrable_sourceSpatialFT y hσ_l1 k
  have hS_decay : ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (sourceSpatialFT M y σ k) ω‖ ≤ (M : ℝ) * ε / ω ^ 2 :=
    fun ω hω ↦ sourceSpatialFT_decay y σ hσ_l1 hσ_decay k hω
  have htri : ∀ ξ : ℝ, ‖angularFourier (sourceSpatialFT M y σ k) ξ‖ ≤
      ∑ j : Fin M, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖ := fun ξ ↦ by
    rw [angularFourier_eq_forwardFourier1D hS_int]
    refine (norm_forwardFourier1D_sourceSpatialFT_le y hσ_l1 k ξ).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hj_int : Integrable (fun s : ℝ ↦ (σ j s : ℂ)) volume := (hσ_l1 j).ofReal
      rw [← angularFourier_eq_forwardFourier1D hj_int ξ]
  have hσ_ft_int : ∀ j : Fin M, Integrable (angularFourier (fun s : ℝ ↦ (σ j s : ℂ))) volume :=
    fun j ↦ integrable_angularFourier_of_integrable (hσ_l1 j).ofReal hK₀ hε0.le (hσ_decay j)
  have hS_ft_int : Integrable (angularFourier (sourceSpatialFT M y σ k)) volume :=
    integrable_angularFourier_of_integrable hS_int hK₀ (mul_nonneg (Nat.cast_nonneg M) hε0.le)
      hS_decay
  have hsum_int_aux : ∀ s : Finset (Fin M),
      Integrable (fun ξ : ℝ ↦ ∑ j ∈ s, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖) volume := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [show (fun ξ : ℝ ↦ ∑ j ∈ insert a s, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖) =
        (fun ξ : ℝ ↦ ‖angularFourier (fun s : ℝ ↦ (σ a s : ℂ)) ξ‖) +
          fun ξ : ℝ ↦ ∑ j ∈ s, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖ from
        funext fun _ ↦ Finset.sum_insert ha]
      exact (hσ_ft_int a).norm.add ih
  have hint_sum_eq : ∀ s : Finset (Fin M),
      (∫ ξ : ℝ, ∑ j ∈ s, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖) =
        ∑ j ∈ s, ∫ ξ : ℝ, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hσ_ft_int a).norm (hsum_int_aux s), ih]
  calc
    (∫ ξ : ℝ, ‖angularFourier (sourceSpatialFT M y σ k) ξ‖)
        ≤ ∫ ξ : ℝ, ∑ j : Fin M, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖ :=
          integral_mono hS_ft_int.norm (hsum_int_aux Finset.univ) htri
    _ = ∑ j : Fin M, ∫ ξ : ℝ, ‖angularFourier (fun s : ℝ ↦ (σ j s : ℂ)) ξ‖ :=
          hint_sum_eq Finset.univ
    _ ≤ ∑ j : Fin M, (2 * K₀ * (∫ s : ℝ, ‖(σ j s : ℂ)‖) + 2 * ε / K₀) :=
          Finset.sum_le_sum fun j _ ↦
            integral_norm_angularFourier_le_of_integrable (hσ_l1 j).ofReal hK₀ hε0.le (hσ_decay j)
    _ ≤ ∑ _ : Fin M, (2 * K₀ * P + 2 / K₀) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnorm_j : (∫ s : ℝ, ‖(σ j s : ℂ)‖) ≤ P := by
            simpa [Complex.norm_real, Real.norm_eq_abs] using hσ_norm j
          have hε_le : 2 * ε / K₀ ≤ 2 / K₀ :=
            div_le_div_of_nonneg_right (by linarith) hK₀.le
          have hprod_le : 2 * K₀ * (∫ s : ℝ, ‖(σ j s : ℂ)‖) ≤ 2 * K₀ * P :=
            mul_le_mul_of_nonneg_left hnorm_j (by positivity)
          linarith
    _ = (M : ℝ) * (2 * K₀ * P + 2 / K₀) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma productFourierDecayConst_le_alphaDecayConstCore {M : ℕ} {K₀ P K₁ C₂ A : ℝ}
    (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (hC₂ : 0 ≤ C₂)
    {f g : ℝ → ℂ}
    (hf : (∫ ξ : ℝ, ‖angularFourier f ξ‖) ≤ (M : ℝ) * (2 * K₀ * P + 2 / K₀))
    (hg : (∫ ξ : ℝ, ‖angularFourier g ξ‖) ≤ 2 * K₁ * A + 2 * C₂ / K₁) :
    productFourierDecayConst f g (M : ℝ) K₀ C₂ K₁ ≤
      alphaDecayConstCore K₀ P K₁ C₂ A * (M : ℝ) := by
  rw [productFourierDecayConst_def, alphaDecayConstCore_def]
  have h1pi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hadd1 : 1 + K₀ / K₁ = (K₀ + K₁) / K₁ := by field_simp [hK₁.ne']; ring
  have hadd2 : 1 + K₁ / K₀ = (K₀ + K₁) / K₀ := by field_simp [hK₀.ne']
  have hinv : 1 / K₀ + 1 / K₁ = (K₀ + K₁) / (K₀ * K₁) := by field_simp [hK₀.ne', hK₁.ne']; ring
  rw [hadd1, hadd2, hinv]
  have ht1 : C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * ((K₀ + K₁) / K₁) ^ 2 ≤
      C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 * (M : ℝ) := by
    calc C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * ((K₀ + K₁) / K₁) ^ 2
        ≤ C₂ * ((M : ℝ) * (2 * K₀ * P + 2 / K₀)) * ((K₀ + K₁) / K₁) ^ 2 := by gcongr
      _ = C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 * (M : ℝ) := by ring
  have ht2 : (M : ℝ) * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * ((K₀ + K₁) / K₀) ^ 2 ≤
      (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 * (M : ℝ) := by
    calc (M : ℝ) * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * ((K₀ + K₁) / K₀) ^ 2
        ≤ (M : ℝ) * (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 := by gcongr
      _ = (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 * (M : ℝ) := by ring
  have hsum : C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * ((K₀ + K₁) / K₁) ^ 2 +
        (M : ℝ) * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * ((K₀ + K₁) / K₀) ^ 2 +
        8 * (M : ℝ) * C₂ * ((K₀ + K₁) / (K₀ * K₁)) ≤
      (C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 +
        (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 +
        8 * C₂ * ((K₀ + K₁) / (K₀ * K₁))) * (M : ℝ) := by
    linarith
  calc
    1 / (2 * Real.pi) *
        (C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * ((K₀ + K₁) / K₁) ^ 2 +
          (M : ℝ) * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * ((K₀ + K₁) / K₀) ^ 2 +
          8 * (M : ℝ) * C₂ * ((K₀ + K₁) / (K₀ * K₁)))
        ≤ 1 / (2 * Real.pi) *
            ((C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 +
              (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 +
              8 * C₂ * ((K₀ + K₁) / (K₀ * K₁))) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum h1pi
    _ = 1 / (2 * Real.pi) *
          (C₂ * (2 * K₀ * P + 2 / K₀) * ((K₀ + K₁) / K₁) ^ 2 +
            (2 * K₁ * A + 2 * C₂ / K₁) * ((K₀ + K₁) / K₀) ^ 2 +
            8 * C₂ * ((K₀ + K₁) / (K₀ * K₁))) * (M : ℝ) := by ring

private lemma abs_cexp_coeff_norm_le {χ : ℝ → ℂ} {κ t B : ℝ} (hκ : 0 < κ)
    (hpos : ‖angularFourier χ κ‖ ≤ B) (hneg : ‖angularFourier χ (-κ)‖ ≤ B) :
    ‖(Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ) /
        (2 * Complex.I * (κ : ℂ))‖ ≤ B / κ := by
  rw [norm_div]
  have hnum_le : ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ‖ ≤
      ‖angularFourier χ (-κ)‖ + ‖angularFourier χ κ‖ := by
    refine (norm_sub_le _ _).trans ?_
    have he1 : ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (κ : ℂ) * (t : ℂ) = ((κ * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (κ : ℂ) * (t : ℂ) = ((-κ * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]
  have hden_eq : ‖2 * Complex.I * (κ : ℂ)‖ = 2 * κ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hκ.le]
  rw [hden_eq]
  calc
    ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ‖ / (2 * κ)
        ≤ (‖angularFourier χ (-κ)‖ + ‖angularFourier χ κ‖) / (2 * κ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (2 * B) / (2 * κ) := by gcongr; linarith
    _ = B / κ := by field_simp [hκ.ne']

private lemma abs_cexp_coeff_norm_lt {χ : ℝ → ℂ} {κ t B : ℝ} (hκ : 0 < κ)
    (hpos : ‖angularFourier χ κ‖ < B) (hneg : ‖angularFourier χ (-κ)‖ < B) :
    ‖(Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ) /
        (2 * Complex.I * (κ : ℂ))‖ < B / κ := by
  rw [norm_div]
  have hnum_le : ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ‖ ≤
      ‖angularFourier χ (-κ)‖ + ‖angularFourier χ κ‖ := by
    refine (norm_sub_le _ _).trans ?_
    have he1 : ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (κ : ℂ) * (t : ℂ) = ((κ * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (κ : ℂ) * (t : ℂ) = ((-κ * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]
  have hden_eq : ‖2 * Complex.I * (κ : ℂ)‖ = 2 * κ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hκ.le]
  rw [hden_eq]
  calc
    ‖Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ (-κ) -
        Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * angularFourier χ κ‖ / (2 * κ)
        ≤ (‖angularFourier χ (-κ)‖ + ‖angularFourier χ κ‖) / (2 * κ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
    _ < (2 * B) / (2 * κ) := by gcongr; linarith
    _ = B / κ := by field_simp [hκ.ne']

private lemma kbBandlimit_pos_aux {ε δ θ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hθ : 1 < θ) :
    0 < kbBandlimit ε δ θ := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hθ2_gt : 1 < θ ^ 2 := one_lt_pow₀ hθ two_ne_zero
  have hsub_pos : 0 < 1 - 1 / θ ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hθ2_gt)
  simp only [kbBandlimit_def]
  positivity

private lemma alphaDecay_from_window_bound {K₀ P ε δ θ C₂ : ℝ}
    (hK₀ : 0 < K₀) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hδle : δ ≤ 2 * Real.sqrt 3) (hθ : 1 < θ) (hC₂ : 0 < C₂)
    (hwin : ∀ ω : ℝ, kbBandlimit ε δ θ ≤ |ω| →
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff (kbShape ε) δ (2 * Real.sqrt 3) τ : ℂ)) ω‖ ≤
        C₂ * ε / ω ^ 2)
    {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l2 : ∀ j : Fin M, MemLp (σ j) 2 volume)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    {k : Space3} (hk : totalBandlimit K₀ ε δ θ < ‖k‖) (t : ℝ) :
    ‖historyFourierCoeff (kbWindow (kbShape ε) δ) (truncationHorizon δ) M y σ k t‖ ≤
      alphaDecayConstCore K₀ P (kbBandlimit ε δ θ) C₂ (truncationHorizon δ) *
        (M : ℝ) * ε / ‖k‖ ^ 3 := by
  set b := kbShape ε
  set A := truncationHorizon δ
  set L := 2 * Real.sqrt 3
  set K₁ := kbBandlimit ε δ θ
  have hb : 0 < b := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hK₁ : 0 < K₁ := kbBandlimit_pos_aux hε0 hε1 hδ hθ
  have hL : 0 ≤ L := by simp only [L]; positivity
  have hA : 0 < A := truncationHorizon_pos hδ.le
  have hk_gt_sum : K₀ + K₁ < ‖k‖ := by rwa [totalBandlimit_def] at hk
  have hκ : 0 < ‖k‖ := by linarith
  have hk_ne : k ≠ 0 := norm_pos_iff.mp hκ
  set χ : ℝ → ℂ := fun τ ↦
    sourceSpatialFT M y σ k τ * (kbWindow b δ (t - τ) : ℂ) * (kbWindow b δ (A - t + τ) : ℂ)
  have hcoeff := historyFourierCoeff_eq_cexp_angularFourier hA.le (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs) y hσ_l1 hk_ne t
  change ‖historyFourierCoeff (kbWindow b δ) A M y σ k t‖ ≤ _
  rw [hcoeff]
  have hχ_eq : χ = fun τ ↦
      sourceSpatialFT M y σ k τ * (kbRampDiff b δ L (t - τ) : ℂ) := by
    ext τ
    have hwp := kbWindowProduct_eq_sub hb.ne' hδ hδle (t - τ)
    have harg2 : A - (t - τ) = A - t + τ := by ring
    have hwp2 : (kbWindow b δ (t - τ) : ℂ) * (kbWindow b δ (A - t + τ) : ℂ) =
        ((kbWindow b δ (t - τ) - kbWindow b δ ((t - τ) - L) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← harg2]
      exact congrArg Complex.ofReal hwp
    dsimp only [χ]; rw [mul_assoc, hwp2]; rfl
  have hS_l2 : MemLp (sourceSpatialFT M y σ k) 2 volume := memLp_two_sourceSpatialFT y hσ_l2 k
  have hψ_l2 : MemLp (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) 2 volume :=
    (memLp_two_kbRampDiff_ofReal hb.ne' hδ hL).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume t)
  have hψ0_int : Integrable (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) volume :=
    integrable_kbRampDiff_ofReal hb.ne' hδ hL
  have hS_decay : ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (sourceSpatialFT M y σ k) ω‖ ≤ (M : ℝ) * ε / ω ^ 2 :=
    fun ω hω ↦ sourceSpatialFT_decay y σ hσ_l1 hσ_decay k hω
  have hψ_decay : ∀ ω : ℝ, K₁ < |ω| →
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) ω‖ ≤ C₂ * ε / ω ^ 2 := by
    intro ω hω
    rw [norm_angularFourier_sub_arg hψ0_int t ω]
    have h := hwin (-ω) (by rw [abs_neg]; exact hω.le)
    rwa [neg_sq] at h
  have hS_oneNorm :=
    integral_norm_angularFourier_sourceSpatialFT_le hK₀ hε0 hε1 y σ hσ_l1 hσ_norm hσ_decay k
  have hψ_oneNorm : (∫ ξ : ℝ,
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) ξ‖) ≤
      2 * K₁ * A + 2 * C₂ / K₁ := by
    rw [integral_norm_angularFourier_sub_arg hψ0_int t]
    have hbase := integral_norm_angularFourier_le_of_integrable hψ0_int hK₁
      (mul_nonneg hC₂.le hε0.le) (fun ω hω ↦ hwin ω hω.le)
    have hL1 : (∫ τ : ℝ, ‖(kbRampDiff b δ L τ : ℂ)‖) = L := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact integral_abs_kbRampDiff hb hδ hL
    have hL_le_A : L ≤ A := by simp only [L, A, truncationHorizon_def]; linarith
    have hε_le : 2 * (C₂ * ε) / K₁ ≤ 2 * C₂ / K₁ :=
      div_le_div_of_nonneg_right (by nlinarith) hK₁.le
    rw [hL1] at hbase
    nlinarith
  have hconst_le := productFourierDecayConst_le_alphaDecayConstCore hK₀ hK₁ hC₂.le
    hS_oneNorm hψ_oneNorm
  have hχ_pos : ‖angularFourier χ ‖k‖‖ ≤
      alphaDecayConstCore K₀ P K₁ C₂ A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_le_of_forall hS_l2 hψ_l2 (Nat.cast_nonneg M) hC₂.le
      hK₀ hK₁ hε0 hε1.le hS_decay hψ_decay (by rw [abs_of_pos hκ]; exact hk_gt_sum.le)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  have hχ_neg : ‖angularFourier χ (-‖k‖)‖ ≤
      alphaDecayConstCore K₀ P K₁ C₂ A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_le_of_forall hS_l2 hψ_l2 (Nat.cast_nonneg M) hC₂.le
      hK₀ hK₁ hε0 hε1.le hS_decay hψ_decay
      (by rw [abs_neg, abs_of_pos hκ]; exact hk_gt_sum.le)).trans ?_
    rw [neg_sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  refine (abs_cexp_coeff_norm_le hκ hχ_pos hχ_neg).trans_eq ?_
  field_simp [hκ.ne']

/-- **Theorem 1, $\varepsilon$-independent weak-growth form.**
For $0 < \delta \le 2\sqrt{3}$, tolerance $0 < \varepsilon < 1$, signal bandlimit $K_0 > 0$,
$L^1$ bound $P \ge 0$, $\theta > 1$, point sources $y_1, \dots, y_M \in \mathbb{R}^3$, and
source signatures $\sigma_j \in L^2(\mathbb{R}) \cap L^1(\mathbb{R})$ with $\|\sigma_j\|_1 \le P$
and $|\widehat{\sigma}_j(\omega)| \le \varepsilon \omega^{-2}$ for all $|\omega| > K_0$,
the history Fourier coefficients satisfy
$|\alpha(k, t)| \le C(K_0, P, b, \delta, A, \theta)\,M \varepsilon / \|k\|^3$
for all $\|k\| > K_0 + \frac{2b}{\delta\sqrt{1 - 1/\theta^2}}$ and all $t \in \mathbb{R}$. -/
theorem norm_kbHistoryFourierCoeff_le_weak {δ ε K₀ P θ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 0 < K₀) (_hP : 0 ≤ P) (hθ : 1 < θ)
    {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l2 : ∀ j : Fin M, MemLp (σ j) 2 volume)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    {k : Space3} (hk : totalBandlimit K₀ ε δ θ < ‖k‖) (t : ℝ) :
    ‖historyFourierCoeff (kbWindow (kbShape ε) δ) (truncationHorizon δ) M y σ k t‖ ≤
      alphaDecayConst K₀ P (kbShape ε) δ (truncationHorizon δ) θ * (M : ℝ) * ε / ‖k‖ ^ 3 := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hC₂ : 0 < 4 * (2 * kbShape ε + 1) * θ / δ := by positivity
  rw [alphaDecayConst_def]
  exact alphaDecay_from_window_bound hK₀ hε0 hε1 hδ hδle hθ hC₂
    (fun ω hω ↦ (norm_angularFourier_kbRampDiff_lt_weak hδ hε0 hε1 hθ (by positivity) hω).le)
    y σ hσ_l2 hσ_l1 hσ_norm hσ_decay hk t

/-- **Theorem 1, strict $\varepsilon$-independent form** for $M > 0$. -/
theorem norm_kbHistoryFourierCoeff_lt_weak {δ ε K₀ P θ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 0 < K₀) (_hP : 0 ≤ P) (hθ : 1 < θ)
    {M : ℕ} (hM : 0 < M) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l2 : ∀ j : Fin M, MemLp (σ j) 2 volume)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    {k : Space3} (hk : totalBandlimit K₀ ε δ θ < ‖k‖) (t : ℝ) :
    ‖historyFourierCoeff (kbWindow (kbShape ε) δ) (truncationHorizon δ) M y σ k t‖ <
      alphaDecayConst K₀ P (kbShape ε) δ (truncationHorizon δ) θ * (M : ℝ) * ε / ‖k‖ ^ 3 := by
  set b := kbShape ε
  set A := truncationHorizon δ
  set L := 2 * Real.sqrt 3
  set K₁ := kbBandlimit ε δ θ
  set C₂ := 4 * (2 * b + 1) * θ / δ
  have hb : 0 < b := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hK₁ : 0 < K₁ := kbBandlimit_pos_aux hε0 hε1 hδ hθ
  have hC₂ : 0 < C₂ := by positivity
  have hL : 0 ≤ L := by simp only [L]; positivity
  have hA : 0 < A := truncationHorizon_pos hδ.le
  have hk_gt_sum : K₀ + K₁ < ‖k‖ := by rwa [totalBandlimit_def] at hk
  have hκ : 0 < ‖k‖ := by linarith
  have hk_ne : k ≠ 0 := norm_pos_iff.mp hκ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set χ : ℝ → ℂ := fun τ ↦
    sourceSpatialFT M y σ k τ * (kbWindow b δ (t - τ) : ℂ) * (kbWindow b δ (A - t + τ) : ℂ)
  have hcoeff := historyFourierCoeff_eq_cexp_angularFourier hA.le (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs) y hσ_l1 hk_ne t
  change ‖historyFourierCoeff (kbWindow b δ) A M y σ k t‖ < _
  rw [hcoeff]
  have hχ_eq : χ = fun τ ↦
      sourceSpatialFT M y σ k τ * (kbRampDiff b δ L (t - τ) : ℂ) := by
    ext τ
    have hwp := kbWindowProduct_eq_sub hb.ne' hδ hδle (t - τ)
    have harg2 : A - (t - τ) = A - t + τ := by ring
    have hwp2 : (kbWindow b δ (t - τ) : ℂ) * (kbWindow b δ (A - t + τ) : ℂ) =
        ((kbWindow b δ (t - τ) - kbWindow b δ ((t - τ) - L) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← harg2]
      exact congrArg Complex.ofReal hwp
    dsimp only [χ]; rw [mul_assoc, hwp2]; rfl
  have hS_l2 : MemLp (sourceSpatialFT M y σ k) 2 volume := memLp_two_sourceSpatialFT y hσ_l2 k
  have hψ_l2 : MemLp (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) 2 volume :=
    (memLp_two_kbRampDiff_ofReal hb.ne' hδ hL).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume t)
  have hψ0_int : Integrable (fun τ : ℝ ↦ (kbRampDiff b δ L τ : ℂ)) volume :=
    integrable_kbRampDiff_ofReal hb.ne' hδ hL
  have hS_decay : ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (sourceSpatialFT M y σ k) ω‖ ≤ (M : ℝ) * ε / ω ^ 2 :=
    fun ω hω ↦ sourceSpatialFT_decay y σ hσ_l1 hσ_decay k hω
  have hψ_decay : ∀ ω : ℝ, K₁ < |ω| →
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) ω‖ ≤ C₂ * ε / ω ^ 2 := by
    intro ω hω
    rw [norm_angularFourier_sub_arg hψ0_int t ω]
    have h := norm_angularFourier_kbRampDiff_lt_weak hδ hε0 hε1 hθ hL
      (by rw [abs_neg]; exact hω.le)
    rw [neg_sq] at h
    exact h.le
  have hS_oneNorm :=
    integral_norm_angularFourier_sourceSpatialFT_le hK₀ hε0 hε1 y σ hσ_l1 hσ_norm hσ_decay k
  have hψ_oneNorm : (∫ ξ : ℝ,
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ L (t - τ) : ℂ)) ξ‖) ≤
      2 * K₁ * A + 2 * C₂ / K₁ := by
    rw [integral_norm_angularFourier_sub_arg hψ0_int t]
    have hbase := integral_norm_angularFourier_le_of_integrable hψ0_int hK₁
      (mul_nonneg hC₂.le hε0.le) (fun ω hω ↦
        (norm_angularFourier_kbRampDiff_lt_weak hδ hε0 hε1 hθ hL hω.le).le)
    have hL1 : (∫ τ : ℝ, ‖(kbRampDiff b δ L τ : ℂ)‖) = L := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact integral_abs_kbRampDiff hb hδ hL
    have hL_le_A : L ≤ A := by simp only [L, A, truncationHorizon_def]; linarith
    have hε_le : 2 * (C₂ * ε) / K₁ ≤ 2 * C₂ / K₁ :=
      div_le_div_of_nonneg_right (by nlinarith) hK₁.le
    rw [hL1] at hbase
    nlinarith
  have hconst_le := productFourierDecayConst_le_alphaDecayConstCore hK₀ hK₁ hC₂.le
    hS_oneNorm hψ_oneNorm
  rw [alphaDecayConst_def]
  have hχ_pos : ‖angularFourier χ ‖k‖‖ <
      alphaDecayConstCore K₀ P K₁ C₂ A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_lt_of_forall hS_l2 hψ_l2 hM_pos hC₂
      hK₀ hK₁ hε0 hε1 hS_decay hψ_decay (by rw [abs_of_pos hκ]; exact hk_gt_sum.le)).trans_le ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  have hχ_neg : ‖angularFourier χ (-‖k‖)‖ <
      alphaDecayConstCore K₀ P K₁ C₂ A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_lt_of_forall hS_l2 hψ_l2 hM_pos hC₂
      hK₀ hK₁ hε0 hε1 hS_decay hψ_decay
      (by rw [abs_neg, abs_of_pos hκ]; exact hk_gt_sum.le)).trans_le ?_
    rw [neg_sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  refine (abs_cexp_coeff_norm_lt hκ hχ_pos hχ_neg).trans_eq ?_
  have hC₂_eq : C₂ = θ * 4 * (2 * b + 1) / δ := by simp only [C₂]; ring
  have hK₁_eq : K₁ = 2 * b / (δ * Real.sqrt ((θ ^ 2 - 1) / θ ^ 2)) := by
    simp only [K₁, kbBandlimit_def]
    have hsub : 1 - 1 / θ ^ 2 = (θ ^ 2 - 1) / θ ^ 2 := by field_simp [hθ_pos.ne']
    rw [hsub]
  rw [hC₂_eq, hK₁_eq]
  clear_value K₁ C₂
  field_simp [hκ.ne']

/-- **Theorem 1, sharp $(1 - \varepsilon^2)^{-1}$ form.**
Uses the exact (B.14) prefactor $C_2 = \frac{8b\theta}{\delta(1 - \varepsilon^2)}$. -/
theorem norm_kbHistoryFourierCoeff_le_sharp {δ ε K₀ P θ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 0 < K₀) (_hP : 0 ≤ P) (hθ : 1 < θ)
    {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l2 : ∀ j : Fin M, MemLp (σ j) 2 volume)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    {k : Space3} (hk : totalBandlimit K₀ ε δ θ < ‖k‖) (t : ℝ) :
    ‖historyFourierCoeff (kbWindow (kbShape ε) δ) (truncationHorizon δ) M y σ k t‖ ≤
      alphaDecayConstSharp K₀ P (kbShape ε) δ (truncationHorizon δ) θ ε *
        (M : ℝ) * ε / ‖k‖ ^ 3 := by
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hden : 0 < 1 - ε ^ 2 := by nlinarith
  have hC₂ : 0 < 8 * kbShape ε * θ / (δ * (1 - ε ^ 2)) := by positivity
  rw [alphaDecayConstSharp_def]
  exact alphaDecay_from_window_bound hK₀ hε0 hε1 hδ hδle hθ hC₂
    (fun ω hω ↦ norm_angularFourier_kbRampDiff_le hδ hε0 hε1 hθ (by positivity) hω)
    y σ hσ_l2 hσ_l1 hσ_norm hσ_decay hk t

/-- **Unrestricted-$\delta$ Theorem 1**: for arbitrary $\delta > 0$ (even $\delta > 2\sqrt{3}$
where (B.11) fails), using $\psi(\tau) = \psi_{A+\delta}(\tau)\,\psi_{A+\delta}(A - \tau)$ with
$A = 2\sqrt{3} + \delta$ proves $O(M\varepsilon\|k\|^{-3})$ decay for all
$\|k\| > K_0 + 2 K_1$. -/
theorem norm_kbHistoryFourierCoeff_le_general_delta {δ ε K₀ P θ : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hK₀ : 0 < K₀) (_hP : 0 ≤ P) (hθ : 1 < θ)
    {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (hσ_l2 : ∀ j : Fin M, MemLp (σ j) 2 volume)
    (hσ_l1 : ∀ j : Fin M, Integrable (σ j) volume)
    (hσ_norm : ∀ j : Fin M, (∫ t : ℝ, |σ j t|) ≤ P)
    (hσ_decay : ∀ j : Fin M, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2)
    {k : Space3} (hk : K₀ + 2 * kbBandlimit ε δ θ < ‖k‖) (t : ℝ) :
    let b := kbShape ε
    let A := truncationHorizon δ
    let K₁ := kbBandlimit ε δ θ
    let C₂ := 4 * (2 * b + 1) * θ / δ
    let Cw := productFourierDecayConst
      (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) τ : ℂ))
      (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) C₂ K₁ C₂ K₁
    ‖historyFourierCoeff (kbWindow b δ) A M y σ k t‖ ≤
      alphaDecayConstCore K₀ P (2 * K₁) Cw A * (M : ℝ) * ε / ‖k‖ ^ 3 := by
  intro b A K₁ C₂ Cw
  have hb : 0 < b := kbShape_pos hε0 hε1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hK₁ : 0 < K₁ := kbBandlimit_pos_aux hε0 hε1 hδ hθ
  have hC₂ : 0 < C₂ := by positivity
  have hA : 0 < A := truncationHorizon_pos hδ.le
  have hL : 0 ≤ A + δ := by positivity
  have hκ : 0 < ‖k‖ := by linarith
  have hk_ne : k ≠ 0 := norm_pos_iff.mp hκ
  have hwp_eq (τ : ℝ) : windowProduct (kbWindow b δ) A τ =
      kbRampDiff b δ (A + δ) τ * kbRampDiff b δ (A + δ) (A - τ) := by
    rw [windowProduct_def, kbRampDiff_def, kbRampDiff_def]
    rcases lt_or_ge τ 0 with hτ0 | hτ0
    · have h1 : kbWindow b δ τ = 0 := kbWindow_of_nonpos hτ0.le
      have h2 : kbWindow b δ (τ - (A + δ)) = 0 := kbWindow_of_nonpos (by linarith)
      rw [h1, h2, sub_self, zero_mul, zero_mul]
    · rcases le_or_gt τ A with hτA | hτA
      · have h1 : kbWindow b δ (τ - (A + δ)) = 0 := kbWindow_of_nonpos (by linarith)
        have h2 : kbWindow b δ ((A - τ) - (A + δ)) = 0 := kbWindow_of_nonpos (by linarith)
        rw [h1, h2, sub_zero, sub_zero]
      · have h1 : kbWindow b δ (A - τ) = 0 := kbWindow_of_nonpos (by linarith)
        have h2 : kbWindow b δ ((A - τ) - (A + δ)) = 0 := kbWindow_of_nonpos (by linarith)
        rw [h1, h2, sub_zero, mul_zero, mul_zero]
  set ψ₀ : ℝ → ℂ := fun τ ↦ (windowProduct (kbWindow b δ) A τ : ℂ)
  have hψ₀_eq : ψ₀ = fun τ ↦
      (kbRampDiff b δ (A + δ) τ : ℂ) * (kbRampDiff b δ (A + δ) (A - τ) : ℂ) := by
    ext τ; dsimp only [ψ₀]; rw [hwp_eq τ, Complex.ofReal_mul]
  have hf_l2 : MemLp (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) τ : ℂ)) 2 volume :=
    memLp_two_kbRampDiff_ofReal hb.ne' hδ hL
  have hg_l2 : MemLp (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) 2 volume :=
    hf_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume A)
  have hf_int : Integrable (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) τ : ℂ)) volume :=
    integrable_kbRampDiff_ofReal hb.ne' hδ hL
  have hψ₀_l2 : MemLp ψ₀ 2 volume := by
    rw [hψ₀_eq]
    have hcont : Continuous (fun τ : ℝ ↦
        (kbRampDiff b δ (A + δ) τ : ℂ) * (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_kbRampDiff b δ (A + δ))).mul
        (Complex.continuous_ofReal.comp ((continuous_kbRampDiff b δ (A + δ)).comp
          (continuous_const.sub continuous_id)))
    have hsupp : HasCompactSupport (fun τ : ℝ ↦
        (kbRampDiff b δ (A + δ) τ : ℂ) * (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) :=
      ((hasCompactSupport_kbRampDiff hb.ne' hδ hL).comp_left Complex.ofReal_zero).mul_right
    exact hcont.memLp_of_hasCompactSupport hsupp
  have hψ₀_int : Integrable ψ₀ volume := by
    rw [hψ₀_eq]; exact integrable_mul_of_memLp_two hf_l2 hg_l2
  have hf_decay : ∀ ω : ℝ, K₁ < |ω| →
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) τ : ℂ)) ω‖ ≤ C₂ * ε / ω ^ 2 :=
    fun ω hω ↦ (norm_angularFourier_kbRampDiff_lt_weak hδ hε0 hε1 hθ hL hω.le).le
  have hg_decay : ∀ ω : ℝ, K₁ < |ω| →
      ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) ω‖ ≤
        C₂ * ε / ω ^ 2 := by
    intro ω hω
    rw [norm_angularFourier_sub_arg hf_int A ω]
    have h := norm_angularFourier_kbRampDiff_lt_weak hδ hε0 hε1 hθ hL
      (by rw [abs_neg]; exact hω.le)
    rw [neg_sq] at h
    exact h.le
  have hψ₀_decay : ∀ ω : ℝ, 2 * K₁ ≤ |ω| → ‖angularFourier ψ₀ ω‖ ≤ Cw * ε / ω ^ 2 := by
    intro ω hω
    rw [hψ₀_eq]
    exact norm_angularFourier_mul_le_of_forall hf_l2 hg_l2 hC₂.le hC₂.le hK₁ hK₁ hε0 hε1.le
      hf_decay hg_decay (by linarith [show K₁ + K₁ = 2 * K₁ by ring])
  have hCw_pos : 0 < Cw := by
    have h1 : 0 ≤ ∫ ξ : ℝ, ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) τ : ℂ)) ξ‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ ξ : ℝ,
        ‖angularFourier (fun τ : ℝ ↦ (kbRampDiff b δ (A + δ) (A - τ) : ℂ)) ξ‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    dsimp only [Cw]; rw [productFourierDecayConst_def]
    exact mul_pos hpi (by positivity)
  have hψ₀_l1 : (∫ τ : ℝ, ‖ψ₀ τ‖) ≤ A := by
    have hnonneg : ∀ τ : ℝ, 0 ≤ windowProduct (kbWindow b δ) A τ := fun τ ↦
      mul_nonneg (kbWindow_nonneg hb hδ τ) (kbWindow_nonneg hb hδ (A - τ))
    have hle1 : ∀ τ : ℝ, windowProduct (kbWindow b δ) A τ ≤ 1 := fun τ ↦
      (mul_le_mul_of_nonneg_right (kbWindow_le_one hb hδ τ)
        (kbWindow_nonneg hb hδ (A - τ))).trans (by simpa using kbWindow_le_one hb hδ (A - τ))
    have hsupp : ∀ τ ∉ Set.Icc 0 A, windowProduct (kbWindow b δ) A τ = 0 := fun τ hτ ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
      rcases hτ with hlt | hgt
      · rw [windowProduct_def, kbWindow_of_nonpos hlt.le, zero_mul]
      · rw [windowProduct_def, kbWindow_of_nonpos (sub_nonpos.mpr hgt.le), mul_zero]
    have hIcc : (∫ τ : ℝ, ‖ψ₀ τ‖) = ∫ τ in (0 : ℝ)..A, windowProduct (kbWindow b δ) A τ := by
      have hnorm_eq : (fun τ : ℝ ↦ ‖ψ₀ τ‖) = windowProduct (kbWindow b δ) A := funext fun τ ↦ by
        dsimp only [ψ₀]; rw [Complex.norm_real, Real.norm_of_nonneg (hnonneg τ)]
      rw [hnorm_eq, intervalIntegral.integral_of_le hA.le, ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    rw [hIcc]
    calc
      ∫ τ in (0 : ℝ)..A, windowProduct (kbWindow b δ) A τ
          ≤ ∫ _ in (0 : ℝ)..A, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hA.le ?_ intervalIntegrable_const
              fun τ _ ↦ hle1 τ
            exact ((continuous_kbWindow b δ).mul ((continuous_kbWindow b δ).comp
              (continuous_const.sub continuous_id))).intervalIntegrable 0 A
      _ = A := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  set χ : ℝ → ℂ := fun τ ↦
    sourceSpatialFT M y σ k τ * (kbWindow b δ (t - τ) : ℂ) * (kbWindow b δ (A - t + τ) : ℂ)
  have hcoeff := historyFourierCoeff_eq_cexp_angularFourier hA.le (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs) y hσ_l1 hk_ne t
  change ‖historyFourierCoeff (kbWindow b δ) A M y σ k t‖ ≤ _
  rw [hcoeff]
  have hχ_eq : χ = fun τ ↦ sourceSpatialFT M y σ k τ * ψ₀ (t - τ) := by
    ext τ; dsimp only [χ, ψ₀]
    rw [windowProduct_def, show A - (t - τ) = A - t + τ by ring, Complex.ofReal_mul, mul_assoc]
  have hS_l2 : MemLp (sourceSpatialFT M y σ k) 2 volume := memLp_two_sourceSpatialFT y hσ_l2 k
  have hψ_shift_l2 : MemLp (fun τ : ℝ ↦ ψ₀ (t - τ)) 2 volume :=
    hψ₀_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  have hS_decay : ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (sourceSpatialFT M y σ k) ω‖ ≤ (M : ℝ) * ε / ω ^ 2 :=
    fun ω hω ↦ sourceSpatialFT_decay y σ hσ_l1 hσ_decay k hω
  have hψ_shift_decay : ∀ ω : ℝ, 2 * K₁ < |ω| →
      ‖angularFourier (fun τ : ℝ ↦ ψ₀ (t - τ)) ω‖ ≤ Cw * ε / ω ^ 2 := by
    intro ω hω
    rw [norm_angularFourier_sub_arg hψ₀_int t ω]
    have h := hψ₀_decay (-ω) (by simpa [abs_neg] using hω.le)
    rwa [neg_sq] at h
  have hS_oneNorm :=
    integral_norm_angularFourier_sourceSpatialFT_le hK₀ hε0 hε1 y σ hσ_l1 hσ_norm hσ_decay k
  have hψ_oneNorm : (∫ ξ : ℝ, ‖angularFourier (fun τ : ℝ ↦ ψ₀ (t - τ)) ξ‖) ≤
      2 * (2 * K₁) * A + 2 * Cw / (2 * K₁) := by
    rw [integral_norm_angularFourier_sub_arg hψ₀_int t]
    have hbase := integral_norm_angularFourier_le_of_integrable hψ₀_int (by positivity : 0 < 2 * K₁)
      (mul_nonneg hCw_pos.le hε0.le) (fun ω hω ↦ hψ₀_decay ω hω.le)
    have hε_le : 2 * (Cw * ε) / (2 * K₁) ≤ 2 * Cw / (2 * K₁) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hmul_le : 2 * (2 * K₁) * ∫ τ : ℝ, ‖ψ₀ τ‖ ≤ 2 * (2 * K₁) * A :=
      mul_le_mul_of_nonneg_left hψ₀_l1 (by positivity)
    linarith
  have hconst_le := productFourierDecayConst_le_alphaDecayConstCore hK₀
    (by positivity : 0 < 2 * K₁) hCw_pos.le hS_oneNorm hψ_oneNorm
  have hχ_pos : ‖angularFourier χ ‖k‖‖ ≤
      alphaDecayConstCore K₀ P (2 * K₁) Cw A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_le_of_forall hS_l2 hψ_shift_l2 (Nat.cast_nonneg M)
      hCw_pos.le hK₀ (by positivity) hε0 hε1.le hS_decay hψ_shift_decay
      (by rw [abs_of_pos hκ]; exact hk.le)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  have hχ_neg : ‖angularFourier χ (-‖k‖)‖ ≤
      alphaDecayConstCore K₀ P (2 * K₁) Cw A * (M : ℝ) * ε / ‖k‖ ^ 2 := by
    rw [hχ_eq]
    refine (norm_angularFourier_mul_le_of_forall hS_l2 hψ_shift_l2 (Nat.cast_nonneg M)
      hCw_pos.le hK₀ (by positivity) hε0 hε1.le hS_decay hψ_shift_decay
      (by rw [abs_neg, abs_of_pos hκ]; exact hk.le)).trans ?_
    rw [neg_sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hε0.le) (sq_nonneg _)
  refine (abs_cexp_coeff_norm_le hκ hχ_pos hχ_neg).trans_eq ?_
  field_simp [hκ.ne']

end Papers.arxiv_2511_20824
