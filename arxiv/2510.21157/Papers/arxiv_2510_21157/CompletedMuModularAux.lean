module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.CompletedMu
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.Sqrt

/-!
# Analytical Auxiliary Results for the Modularity of $\widetilde{\mu}(u, v; \tau)$

Auxiliary real-analytic and Cauchy–Riemann lemmas used in the proof of the modular
$S$-transformation of Zwegers' completed Appell–Lerch function $\widetilde{\mu}(u, v; \tau)$
(Section 2, `propo:mutwidprops` (b) of Frank Garvan and Avi Mukhopadhyay, *Transformation of third
order mock theta functions and new $q$-series identities*, `arXiv:2510.21157`):

- Derivative $E'(z) = 2 e^{-\pi z^2}$ of Zwegers' rescaled error function $E(z)$.
- Real Fréchet derivative of $z \mapsto R(z; \tau)$ and its anti-holomorphic defect in terms of
  $\overline{\vartheta(z; \tau)}$.
- Entirety of the $S$-transformation combination
  $F_R(z; \tau) = R(z/\tau; -1/\tau) + \sqrt{-i\tau}\, e^{-\pi i z^2/\tau}\, R(z; \tau)$.

## Main declarations

* `Papers.arxiv_2510_21157.hasDerivAt_zwegersErf`: $E'(z) = 2 e^{-\pi z^2}$.
* `Papers.arxiv_2510_21157.differentiable_zwegersFR`: entirety of
  $z \mapsto R(z/\tau; -1/\tau) + \sqrt{-i\tau}\, e^{-\pi i z^2/\tau}\, R(z; \tau)$.

## Source correspondence

Auxiliary analytical infrastructure for Section 2 (`propo:mutwidprops` (b)) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Cauchy–Riemann Helpers and Derivative of $E(z)$ -/

/-- Complex scalar multiplication by $c$ viewed as an $\mathbb{R}$-linear continuous map
$\mathbb{C} \to_{L[\mathbb{R}]} \mathbb{C}$. -/
private noncomputable def mulCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)

private lemma mulCLM_apply (c w : ℂ) : mulCLM c w = w * c := rfl

/-- Cauchy–Riemann criterion: if an $\mathbb{R}$-Fréchet derivative
$L : \mathbb{C} \to_{L[\mathbb{R}]} \mathbb{C}$ satisfies $L(i) = i \cdot L(1)$, then $f$ is
$\mathbb{C}$-differentiable at $z$ with complex derivative $L(1)$. -/
private lemma hasDerivAt_of_hasFDerivAt_real {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) (hCR : L I = I * L 1) :
    HasDerivAt f (L 1) z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hL : L = mulCLM (L 1) := by
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      simp [Complex.real_smul, Complex.re_add_im]
    calc L w = L (w.re • (1 : ℂ) + w.im • I) := congrArg L hw
      _ = w.re • L 1 + w.im • L I := by rw [map_add, map_smul, map_smul]
      _ = (↑w.re + ↑w.im * I) * L 1 := by rw [hCR]; simp only [Complex.real_smul]; ring
      _ = w * L 1 := by rw [Complex.re_add_im]
      _ = mulCLM (L 1) w := rfl
  have hF_real : HasFDerivAt f (mulCLM (L 1)) z := hL ▸ hf
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO] at hF_real ⊢
  exact hF_real

/-- If $f$ is $\mathbb{C}$-differentiable at $z$, its $\mathbb{R}$-Fréchet derivative is
multiplication by $f'$. -/
private lemma hasFDerivAt_real_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    HasFDerivAt f (mulCLM f') z := by
  rw [hasDerivAt_iff_hasFDerivAt, HasFDerivAt, hasFDerivAtFilter_iff_isLittleO] at hf
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO]
  exact hf

/-- Anti-holomorphic defect under linear scaling $z \mapsto \alpha z$. -/
private lemma crDefect_comp_mul {L : ℂ →L[ℝ] ℂ} (α : ℂ) :
    (L.comp (mulCLM α)) I - I * (L.comp (mulCLM α)) 1 = star α * (L I - I * L 1) := by
  have hLα : L α = α.re • L 1 + α.im • L I := by
    conv_lhs => rw [show α = α.re • (1 : ℂ) + α.im • I by simp [Complex.real_smul, re_add_im]]
    rw [map_add, map_smul, map_smul]
  have hLIα : L (I * α) = (-α.im) • L 1 + α.re • L I := by
    have hIα : I * α = (-α.im) • (1 : ℂ) + α.re • I := by
      calc I * α = I * (α.re + α.im * I) := by rw [Complex.re_add_im]
        _ = -(α.im : ℂ) + (α.re : ℂ) * I := by ring_nf; rw [I_sq]; ring
        _ = (-α.im) • (1 : ℂ) + α.re • I := by simp [Complex.real_smul]
    rw [hIα, map_add, map_smul, map_smul]
  have hconj : star α = (α.re : ℂ) - (α.im : ℂ) * I := by
    apply Complex.ext <;> simp
  change L (I * α) - I * L (1 * α) = star α * (L I - I * L 1)
  rw [one_mul, hLIα, hLα, hconj]
  simp only [Complex.real_smul, ofReal_neg]
  linear_combination (-(α.im : ℂ) * L 1) * I_sq

/-- Complex derivative of Zwegers' rescaled error function:
$E'(z) = 2 e^{-\pi z^2}$ for all $z \in \mathbb{C}$. -/
theorem hasDerivAt_zwegersErf (z : ℂ) :
    HasDerivAt zwegersErf (2 * Complex.exp (-π * z ^ 2)) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  let g : ℕ → ℂ → ℂ := fun n w ↦
    (-π : ℂ) ^ n * w ^ (2 * n + 1) / ((n.factorial : ℂ) * ((n : ℂ) + 1 / 2))
  let g' : ℕ → ℂ → ℂ := fun n w ↦ 2 * ((-π * w ^ 2) ^ n / (n.factorial : ℂ))
  have hg_deriv : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt (g n) (g' n w) w := by
    intro n w _
    dsimp only [g, g']
    have hpow : HasDerivAt (fun u : ℂ ↦ u ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℂ) * w ^ (2 * n)) w := by
      simpa using hasDerivAt_pow (2 * n + 1) w
    have hmul := (hpow.const_mul ((-π : ℂ) ^ n)).div_const
      ((n.factorial : ℂ) * ((n : ℂ) + 1 / 2))
    refine hmul.congr_deriv ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnhalf : (n : ℂ) + 1 / 2 ≠ 0 := by
      intro hzero
      have hre : ((n : ℂ) + 1 / 2).re = 0 := by rw [hzero, zero_re]
      simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2n1 : (2 * (n : ℂ) + 1) / ((n : ℂ) + 1 / 2) = 2 := by
      rw [div_eq_iff hnhalf]
      ring
    push_cast
    calc (-π : ℂ) ^ n * ((2 * (n : ℂ) + 1) * w ^ (2 * n)) /
          ((n.factorial : ℂ) * ((n : ℂ) + 1 / 2))
        = ((2 * (n : ℂ) + 1) / ((n : ℂ) + 1 / 2)) *
            ((-π : ℂ) ^ n * (w ^ 2) ^ n / (n.factorial : ℂ)) := by
          rw [← pow_mul]; field_simp [hfac, hnhalf]
      _ = 2 * ((-π * w ^ 2) ^ n / (n.factorial : ℂ)) := by rw [h2n1, mul_pow]
  have hg'_bd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖g' n w‖ ≤ 2 * ((π * R ^ 2) ^ n / (n.factorial : ℝ)) := by
    intro n w hw
    have hw_le : ‖w‖ ≤ R := by
      simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
    dsimp only [g']
    rw [norm_mul, Complex.norm_ofNat, norm_div, norm_pow, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_natCast]
    gcongr
  have hu_sum : Summable fun n : ℕ ↦ 2 * ((π * R ^ 2) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (π * R ^ 2)).mul_left 2
  have hg0_sum : Summable fun n : ℕ ↦ g n 0 := by
    refine summable_zero.congr fun n ↦ ?_
    dsimp only [g]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg'_bd (Metric.mem_ball_self hR)
    hg0_sum hz_mem
  have hfn : (fun w : ℂ ↦ ∑' n : ℕ, g n w) = zwegersErf :=
    funext fun w ↦ (zwegersErf_def w).symm
  rw [hfn] at htsum
  refine htsum.congr_deriv ?_
  dsimp only [g']
  rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-! ### 2. Real Fréchet Derivative of $R(z; \tau)$ and Entirety of $F_R(z)$ -/

private noncomputable def zwegersRCoef (τ : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (if 0 ≤ m then (1 : ℂ) else -1) -
    zwegersErf (((m : ℝ) + 1 / 2 + z.im / τ.im) * Real.sqrt (2 * τ.im))

private noncomputable def zwegersRExp (τ : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ m *
    Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z)

private noncomputable def zwegersRSummand (τ : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  zwegersRCoef τ m z * zwegersRExp τ m z

private noncomputable def zwegersRSummandFDeriv (τ : ℂ) (m : ℤ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let c' : ℂ := -2 * (Real.sqrt (2 / τ.im) : ℂ) *
    Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ))
  let g' : ℂ := (-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z
  ContinuousLinearMap.smulRight Complex.imCLM (c' * zwegersRExp τ m z) +
    mulCLM (zwegersRCoef τ m z * g')

private lemma zwegersR_eq_tsum_summand (z τ : ℂ) :
    zwegersR z τ = ∑' m : ℤ, zwegersRSummand τ m z := by
  rw [zwegersR_def]
  refine tsum_congr fun m ↦ ?_
  dsimp only [zwegersRSummand, zwegersRCoef, zwegersRExp]
  push_cast
  ring

private lemma norm_zwegersRCoef_le {τ : ℂ} (hτ : 0 < τ.im) (m : ℤ) (z : ℂ) :
    ‖zwegersRCoef τ m z‖ ≤
      (2 * Real.exp (2 * π * (|z.im / τ.im| + 1) ^ 2 * τ.im) + 1) *
        Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / τ.im) ^ 2 * τ.im) := by
  let y : ℝ := τ.im
  let a : ℝ := z.im / y
  have hy2 : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := (m : ℝ) + 1 / 2 + a
  let x : ℝ := r * Real.sqrt (2 * y)
  have hx_sq : x ^ 2 = 2 * r ^ 2 * y := by
    dsimp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hbeta : ‖(zwegersBeta (x ^ 2) : ℂ)‖ ≤ Real.exp (-2 * π * r ^ 2 * y) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zwegersBeta_nonneg (sq_nonneg x))]
    refine (zwegersBeta_le_exp_neg_pi_mul (sq_nonneg x)).trans_eq ?_
    rw [hx_sq]; ring_nf
  let sgnX : ℂ := if 0 < x then 1 else if x < 0 then -1 else 0
  have hsgn_bd : ‖sgnX‖ ≤ 1 := by dsimp only [sgnX]; split_ifs <;> norm_num
  have hcast_x : (((m : ℝ) + 1 / 2 + z.im / τ.im) * Real.sqrt (2 * τ.im) : ℂ) = (x : ℂ) := by
    dsimp only [x, r, a, y]; push_cast; rfl
  dsimp only [zwegersRCoef]
  rw [hcast_x, zwegersErf_real]
  change ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnX * (1 - zwegersBeta (x ^ 2))‖ ≤ _
  by_cases hbig : |a| + 1 < |r|
  · have hsgn_eq : (if 0 ≤ m then (1 : ℂ) else -1) = sgnX := by
      dsimp only [sgnX]
      rcases lt_or_ge m 0 with hm | hm
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
        have hr_neg : r < 0 := by
          by_contra hge; push Not at hge
          rw [abs_of_nonneg hge] at hbig; dsimp only [r] at hbig; linarith [le_abs_self a]
        have hx_neg : x < 0 := mul_neg_of_neg_of_pos hr_neg hy2
        rw [ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hm h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hx_neg.le h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hx_neg).elim)]
      · have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
        have hr_pos : 0 < r := by
          by_contra hle; push Not at hle
          rw [abs_of_nonpos hle] at hbig; dsimp only [r] at hbig; linarith [neg_le_abs a]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (mul_pos hr_pos hy2)).elim)]
    rw [hsgn_eq, show sgnX - sgnX * (1 - zwegersBeta (x ^ 2)) =
      sgnX * zwegersBeta (x ^ 2) by ring, norm_mul]
    calc ‖sgnX‖ * ‖(zwegersBeta (x ^ 2) : ℂ)‖
        ≤ 1 * Real.exp (-2 * π * r ^ 2 * y) := by gcongr
      _ ≤ (2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-2 * π * r ^ 2 * y) := by
        have : 1 ≤ 2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1 := by
          linarith [Real.exp_pos (2 * π * (|a| + 1) ^ 2 * y)]
        gcongr
  · push Not at hbig
    rw [show (if 0 ≤ m then (1 : ℂ) else -1) - sgnX * (1 - zwegersBeta (x ^ 2)) =
      ((if 0 ≤ m then (1 : ℂ) else -1) - sgnX) + sgnX * zwegersBeta (x ^ 2) by ring]
    have hdiff_bd : ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnX‖ ≤ 2 := by
      have : ‖(if 0 ≤ m then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> norm_num
      exact (norm_sub_le _ _).trans (by linarith)
    have hexp1 : (1 : ℝ) ≤
        Real.exp (2 * π * (|a| + 1) ^ 2 * y) * Real.exp (-2 * π * r ^ 2 * y) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hr2 : r ^ 2 ≤ (|a| + 1) ^ 2 := by
        rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hbig 2
      nlinarith [mul_pos Real.pi_pos hτ]
    calc ‖((if 0 ≤ m then (1 : ℂ) else -1) - sgnX) + sgnX * zwegersBeta (x ^ 2)‖
        ≤ ‖(if 0 ≤ m then (1 : ℂ) else -1) - sgnX‖ * 1 +
            ‖sgnX‖ * ‖(zwegersBeta (x ^ 2) : ℂ)‖ := by
          rw [mul_one, ← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (Real.exp (2 * π * (|a| + 1) ^ 2 * y) * Real.exp (-2 * π * r ^ 2 * y)) +
            1 * Real.exp (-2 * π * r ^ 2 * y) := by gcongr
      _ = _ := by dsimp only [r, a, y]; ring

private lemma hasFDerivAt_zwegersRSummand {τ : ℂ} (hτ : 0 < τ.im) (m : ℤ) (z : ℂ) :
    HasFDerivAt (zwegersRSummand τ m) (zwegersRSummandFDeriv τ m z) z := by
  let k : ℝ := Real.sqrt (2 * τ.im) / τ.im
  let argFn : ℂ → ℂ := fun w ↦
    (((m : ℝ) + 1 / 2) * Real.sqrt (2 * τ.im) : ℝ) + (k : ℂ) * (w.im : ℂ)
  have harg_eq : ∀ w : ℂ,
      (((m : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im) : ℂ) = argFn w := fun w ↦ by
    dsimp only [argFn, k]
    push_cast
    ring
  have him_fderiv : HasFDerivAt (fun w : ℂ ↦ (w.im : ℂ))
      (Complex.ofRealCLM.comp Complex.imCLM) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  have harg_fderiv : HasFDerivAt argFn
      (ContinuousLinearMap.smulRight Complex.imCLM (k : ℂ)) z := by
    have hm := (him_fderiv.const_mul (k : ℂ)).const_add
      ((((m : ℝ) + 1 / 2) * Real.sqrt (2 * τ.im) : ℝ) : ℂ)
    refine hm.congr_fderiv ?_
    ext w
    simp [Complex.real_smul, mul_comm]
  have herf_comp : HasFDerivAt (fun w : ℂ ↦ zwegersErf (argFn w))
      ((mulCLM (2 * Complex.exp (-π * (argFn z) ^ 2))).comp
        (ContinuousLinearMap.smulRight Complex.imCLM (k : ℂ))) z :=
    (hasFDerivAt_real_of_hasDerivAt (hasDerivAt_zwegersErf (argFn z))).comp z harg_fderiv
  have hcoef_fderiv : HasFDerivAt (zwegersRCoef τ m)
      (ContinuousLinearMap.smulRight Complex.imCLM
        (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
          Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ))))
      z := by
    have hsub : HasFDerivAt (zwegersRCoef τ m)
        (-((mulCLM (2 * Complex.exp (-π * (argFn z) ^ 2))).comp
          (ContinuousLinearMap.smulRight Complex.imCLM (k : ℂ)))) z := by
      have hfn : zwegersRCoef τ m = fun w ↦
          (if 0 ≤ m then (1 : ℂ) else -1) + -(zwegersErf (argFn w)) := by
        ext w; dsimp only [zwegersRCoef]; rw [← harg_eq w, sub_eq_add_neg]
      rw [hfn]
      exact herf_comp.neg.const_add (if 0 ≤ m then (1 : ℂ) else -1)
    refine hsub.congr_fderiv ?_
    have hk_eq : k = Real.sqrt (2 / τ.im) := by
      dsimp only [k]
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
      have hsq : Real.sqrt τ.im * Real.sqrt τ.im = τ.im := Real.mul_self_sqrt hτ.le
      field_simp [hτ.ne', (Real.sqrt_pos.mpr hτ).ne']
      linarith
    have hsq_arg : -π * (argFn z) ^ 2 =
        -2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ) := by
      rw [← harg_eq z]
      have hsq2 : ((Real.sqrt (2 * τ.im) : ℝ) : ℂ) ^ 2 = 2 * (τ.im : ℂ) := by
        rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
      rw [mul_pow, hsq2]
      push_cast
      ring
    ext w
    change -(mulCLM (2 * Complex.exp (-π * (argFn z) ^ 2)) (Complex.imCLM w • (k : ℂ))) = _
    rw [mulCLM_apply, ContinuousLinearMap.smulRight_apply, hk_eq, hsq_arg]
    simp only [Complex.real_smul]
    ring
  have hexp_deriv : HasDerivAt (zwegersRExp τ m)
      ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z) z := by
    dsimp only [zwegersRExp]
    have hlin : HasDerivAt
        (fun w : ℂ ↦ -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * w)
        (-2 * π * I * ((m : ℂ) + 1 / 2)) z :=
      (((hasDerivAt_id z).const_mul (2 * π * I * ((m : ℂ) + 1 / 2))).const_sub
        (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ)).congr_deriv (by ring)
    exact ((hlin.cexp).const_mul ((-1 : ℂ) ^ m)).congr_deriv (by ring)
  have hprod := hcoef_fderiv.mul (hasFDerivAt_real_of_hasDerivAt hexp_deriv)
  refine hprod.congr_fderiv ?_
  ext w
  dsimp only [zwegersRSummandFDeriv]
  change (zwegersRCoef τ m z *
      mulCLM ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z) w +
      zwegersRExp τ m z *
        (Complex.imCLM w • (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
          Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ))))) =
    Complex.imCLM w • (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
      Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
      zwegersRExp τ m z) +
      mulCLM (zwegersRCoef τ m z * ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z)) w
  rw [mulCLM_apply, mulCLM_apply]
  simp only [Complex.real_smul]
  ring

private lemma summable_zwegersR_fderiv_bound {τ : ℂ} (hτ : 0 < τ.im) (R : ℝ) (hR : 0 < R) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ m : ℤ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖zwegersRSummandFDeriv τ m z‖ ≤ u m := by
  let y : ℝ := τ.im
  have hy : 0 < y := hτ
  have hy_ne : y ≠ 0 := hτ.ne'
  let A : ℝ := R / y + 1
  let K₁ : ℝ := 2 * Real.sqrt (2 / y) * Real.exp (π * R ^ 2 / y)
  let K₂ : ℝ := 2 * π * (2 * Real.exp (2 * π * A ^ 2 * y) + 1) * Real.exp (π * R ^ 2 / y)
  let B : ℝ := 2 * π * R
  have hsum_pos : ∀ s : ℝ, Summable fun m : ℤ ↦
      (|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + s * ((m : ℝ) + 1 / 2)) := by
    intro s
    have hc : 0 < π * y := mul_pos Real.pi_pos hy
    let α : ℝ := 1 / 2 - s / (2 * π * y)
    have ha_sum := summable_abs_mul_exp_neg_mul_int_add_sq hc α
    have hb_sum := summable_exp_neg_mul_int_add_sq hc α
    have hcomb := (ha_sum.add (hb_sum.mul_left (|s / (2 * π * y)| + 1))).mul_left
      (Real.exp (s ^ 2 / (4 * π * y)))
    refine hcomb.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
    have hexp_eq : Real.exp (s ^ 2 / (4 * π * y)) *
        Real.exp (-(π * y) * ((m : ℝ) + α) ^ 2) =
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + s * ((m : ℝ) + 1 / 2)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]
      field_simp [Real.pi_ne_zero, hy_ne]; ring
    have habs_le : |(m : ℝ) + 1 / 2| + 1 ≤
        |(m : ℝ) + α| + (|s / (2 * π * y)| + 1) := by
      have htri := abs_add_le ((m : ℝ) + α) (s / (2 * π * y))
      rw [show (m : ℝ) + α + s / (2 * π * y) = (m : ℝ) + 1 / 2 by dsimp only [α]; ring] at htri
      linarith
    calc (|(m : ℝ) + 1 / 2| + 1) *
            Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + s * ((m : ℝ) + 1 / 2))
        = (|(m : ℝ) + 1 / 2| + 1) *
            (Real.exp (s ^ 2 / (4 * π * y)) * Real.exp (-(π * y) * ((m : ℝ) + α) ^ 2)) := by
          rw [hexp_eq]
      _ ≤ (|(m : ℝ) + α| + (|s / (2 * π * y)| + 1)) *
            (Real.exp (s ^ 2 / (4 * π * y)) * Real.exp (-(π * y) * ((m : ℝ) + α) ^ 2)) := by
          gcongr
      _ = _ := by ring
  let u : ℤ → ℝ := fun m ↦ (K₁ + K₂) *
    ((|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * ((m : ℝ) + 1 / 2)) +
      (|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + (-B) * ((m : ℝ) + 1 / 2)))
  refine ⟨u, ((hsum_pos B).add (hsum_pos (-B))).mul_left (K₁ + K₂), fun m z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ R := by
    simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le
  have hzim_abs : |z.im| ≤ R := (abs_im_le_norm z).trans hz_norm
  have hay_abs : |z.im / y| + 1 ≤ A := by
    dsimp only [A]; rw [abs_div, abs_of_pos hy]; gcongr
  have hexp_g_norm : ‖zwegersRExp τ m z‖ =
      Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * z.im) := by
    dsimp only [zwegersRExp]
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    congr 1
    rw [show -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z =
      -π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 * τ -
        2 * π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * z by push_cast; ring]
    simp only [sub_re, mul_re, neg_re, mul_im, neg_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat, I_re, I_im, sq]
    dsimp only [y]; ring
  have hgauss_prod :
      Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) * ‖zwegersRExp τ m z‖ ≤
        Real.exp (π * R ^ 2 / y) *
          Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) := by
    rw [hexp_g_norm, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hid : -2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y +
        (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * z.im) =
        -(π * y) * ((m : ℝ) + 1 / 2) ^ 2 - 2 * π * ((m : ℝ) + 1 / 2) * z.im -
          2 * π * z.im ^ 2 / y := by
      field_simp [hy_ne]; ring
    rw [hid]
    have ha_nn : 0 ≤ 2 * π * z.im ^ 2 / y := by positivity
    have hb_nn : 0 ≤ π * R ^ 2 / y := by positivity
    have hlin_bd : -2 * π * ((m : ℝ) + 1 / 2) * z.im ≤ B * |(m : ℝ) + 1 / 2| := by
      dsimp only [B]
      have hprod : -(((m : ℝ) + 1 / 2) * z.im) ≤ R * |(m : ℝ) + 1 / 2| := by
        calc -(((m : ℝ) + 1 / 2) * z.im) ≤ |((m : ℝ) + 1 / 2) * z.im| := neg_le_abs _
          _ = |(m : ℝ) + 1 / 2| * |z.im| := abs_mul _ _
          _ ≤ |(m : ℝ) + 1 / 2| * R := mul_le_mul_of_nonneg_left hzim_abs (abs_nonneg _)
          _ = R * |(m : ℝ) + 1 / 2| := mul_comm _ _
      nlinarith [Real.pi_pos]
    linarith
  have habs_exp_le :
      (|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) ≤
      (|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * ((m : ℝ) + 1 / 2)) +
      (|(m : ℝ) + 1 / 2| + 1) *
        Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + (-B) * ((m : ℝ) + 1 / 2)) := by
    rcases le_or_gt 0 ((m : ℝ) + 1 / 2) with hnn | hnn
    · rw [abs_of_nonneg hnn]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_neg hnn, show B * -((m : ℝ) + 1 / 2) = (-B) * ((m : ℝ) + 1 / 2) by ring]
      exact le_add_of_nonneg_left (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hK1_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK2_nn : 0 ≤ K₂ := by
    have hexp_nn : 0 ≤ Real.exp (2 * π * A ^ 2 * y) := (Real.exp_pos _).le
    have hexp2_nn : 0 ≤ Real.exp (π * R ^ 2 / y) := (Real.exp_pos _).le
    dsimp only [K₂]
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (by linarith)) hexp2_nn
  have hu_nn : 0 ≤ u m := by
    have hK_nn : 0 ≤ K₁ + K₂ := add_nonneg hK1_nn hK2_nn
    dsimp only [u]
    exact mul_nonneg hK_nn (add_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine ContinuousLinearMap.opNorm_le_bound _ hu_nn fun w ↦ ?_
  change ‖Complex.imCLM w • (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
      Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
      zwegersRExp τ m z) +
    mulCLM (zwegersRCoef τ m z * ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z)) w‖ ≤ _
  rw [mulCLM_apply]
  have hterm1 : ‖Complex.imCLM w • (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
      Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
      zwegersRExp τ m z)‖ ≤
      K₁ * Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ := by
    have himw : |Complex.imCLM w| ≤ ‖w‖ := abs_im_le_norm w
    have hexp_re : ‖Complex.exp (-2 * π *
        ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ))‖ =
        Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) := by
      have harg_r : -2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ) =
          ((-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y : ℝ) : ℂ) := by
        dsimp only [y]; push_cast; ring
      rw [harg_r, Complex.norm_exp, ofReal_re]
    have hnorm_pre : ‖(-2 : ℂ) * (Real.sqrt (2 / τ.im) : ℂ)‖ = 2 * Real.sqrt (2 / τ.im) := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_mul, hnorm_pre, hexp_re]
    calc |Complex.imCLM w| * (2 * Real.sqrt (2 / τ.im) *
            Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) * ‖zwegersRExp τ m z‖)
        ≤ ‖w‖ * (2 * Real.sqrt (2 / y) *
            (Real.exp (π * R ^ 2 / y) *
              Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|))) := by
          refine mul_le_mul himw ?_ (by positivity) (norm_nonneg w)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hgauss_prod (by positivity)
      _ = K₁ * Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ := by
        dsimp only [K₁]; ring
  have hterm2 :
      ‖w * (zwegersRCoef τ m z * ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z))‖ ≤
        K₂ * (|(m : ℝ) + 1 / 2| + 1) *
          Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ := by
    have hcoef_le : ‖zwegersRCoef τ m z‖ ≤
        (2 * Real.exp (2 * π * A ^ 2 * y) + 1) *
          Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) := by
      refine (norm_zwegersRCoef_le hτ m z).trans ?_
      dsimp only [y]
      have hsq_le : (|z.im / τ.im| + 1) ^ 2 ≤ A ^ 2 :=
        pow_le_pow_left₀ (by positivity) hay_abs 2
      gcongr
    have hm_norm : ‖(m : ℂ) + 1 / 2‖ ≤ |(m : ℝ) + 1 / 2| + 1 := by
      rw [show (m : ℂ) + 1 / 2 = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hnorm_2piI : ‖(-2 : ℂ) * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_2piI]
    calc ‖w‖ * (‖zwegersRCoef τ m z‖ * (2 * π * ‖(m : ℂ) + 1 / 2‖ * ‖zwegersRExp τ m z‖))
        = ‖w‖ * (2 * π * ‖(m : ℂ) + 1 / 2‖ * (‖zwegersRCoef τ m z‖ * ‖zwegersRExp τ m z‖)) := by
          ring
      _ ≤ ‖w‖ * (2 * π * (|(m : ℝ) + 1 / 2| + 1) *
            ((2 * Real.exp (2 * π * A ^ 2 * y) + 1) *
              (Real.exp (π * R ^ 2 / y) *
                Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
          refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
          calc ‖zwegersRCoef τ m z‖ * ‖zwegersRExp τ m z‖
              ≤ (2 * Real.exp (2 * π * A ^ 2 * y) + 1) *
                  Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) *
                  ‖zwegersRExp τ m z‖ :=
                mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
            _ = (2 * Real.exp (2 * π * A ^ 2 * y) + 1) *
                  (Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + z.im / y) ^ 2 * y) *
                    ‖zwegersRExp τ m z‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hgauss_prod (by positivity)
      _ = K₂ * (|(m : ℝ) + 1 / 2| + 1) *
            Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ := by
          dsimp only [K₂]; ring
  calc ‖Complex.imCLM w • (-2 * (Real.sqrt (2 / τ.im) : ℂ) *
          Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
          zwegersRExp τ m z) +
        w * (zwegersRCoef τ m z * ((-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z))‖
      ≤ K₁ * Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ +
          K₂ * (|(m : ℝ) + 1 / 2| + 1) *
            Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ ≤ K₁ * (|(m : ℝ) + 1 / 2| + 1) *
          Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ +
          K₂ * (|(m : ℝ) + 1 / 2| + 1) *
            Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) * ‖w‖ := by
        have h1le : 1 ≤ |(m : ℝ) + 1 / 2| + 1 := le_add_of_nonneg_left (abs_nonneg _)
        have hexp_nn : 0 ≤ Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|) :=
          (Real.exp_pos _).le
        nlinarith [norm_nonneg w,
          mul_le_mul_of_nonneg_right h1le (mul_nonneg hexp_nn (norm_nonneg w))]
    _ = (K₁ + K₂) * ((|(m : ℝ) + 1 / 2| + 1) *
          Real.exp (-(π * y) * ((m : ℝ) + 1 / 2) ^ 2 + B * |(m : ℝ) + 1 / 2|)) * ‖w‖ := by ring
    _ ≤ u m * ‖w‖ := by
        dsimp only [u]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs_exp_le (add_nonneg hK1_nn hK2_nn))
          (norm_nonneg w)

private lemma summable_zwegersRSummand {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun m : ℤ ↦ zwegersRSummand τ m z := by
  let y : ℝ := τ.im
  let a : ℝ := z.im / y
  refine ((summable_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ) (1 / 2 + a)).mul_left
    ((2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-π * a ^ 2 * y))).of_norm_bounded
    fun m ↦ ?_
  dsimp only [zwegersRSummand]
  rw [norm_mul]
  have hexp_norm : ‖zwegersRExp τ m z‖ =
      Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y)) := by
    dsimp only [zwegersRExp]
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
      show -π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z =
        -π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 * τ -
          2 * π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * z by push_cast; ring]
    have hzim : z.im = a * y := (div_mul_cancel₀ z.im hτ.ne').symm
    simp only [sub_re, mul_re, neg_re, mul_im, neg_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat, I_re, I_im, sq]
    rw [hzim]; dsimp only [y]; ring
  rw [hexp_norm]
  have hcomb :
      Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + a) ^ 2 * y) *
        Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y)) =
      Real.exp (-π * a ^ 2 * y) * Real.exp (-(π * y) * ((m : ℝ) + (1 / 2 + a)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ‖zwegersRCoef τ m z‖ *
        Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y))
      ≤ ((2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) *
            Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + a) ^ 2 * y)) *
          Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y)) :=
        mul_le_mul_of_nonneg_right (norm_zwegersRCoef_le hτ m z) (Real.exp_pos _).le
    _ = (2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) *
          (Real.exp (-2 * π * ((m : ℝ) + 1 / 2 + a) ^ 2 * y) *
            Real.exp (π * ((m : ℝ) + 1 / 2) ^ 2 * y + 2 * π * ((m : ℝ) + 1 / 2) * (a * y))) := by
        ring
    _ = ((2 * Real.exp (2 * π * (|a| + 1) ^ 2 * y) + 1) * Real.exp (-π * a ^ 2 * y)) *
          Real.exp (-(π * y) * ((m : ℝ) + (1 / 2 + a)) ^ 2) := by
        rw [hcomb]; ring

private lemma hasFDerivAt_zwegersR {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ zwegersR w τ) (∑' m : ℤ, zwegersRSummandFDeriv τ m z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]; linarith
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_zwegersR_fderiv_bound hτ R hR
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun m w _ ↦ hasFDerivAt_zwegersRSummand hτ m w) hu_bd
    (Metric.mem_ball_self hR) (summable_zwegersRSummand hτ 0) hz_mem
  have hfn : (fun w : ℂ ↦ ∑' m : ℤ, zwegersRSummand τ m w) = (fun w : ℂ ↦ zwegersR w τ) :=
    funext fun w ↦ (zwegersR_eq_tsum_summand w τ).symm
  rwa [hfn] at htsum

private lemma zwegersRSummandFDeriv_crDefect {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (m : ℤ) :
    zwegersRSummandFDeriv τ m z I - I * zwegersRSummandFDeriv τ m z 1 =
      (-2 * I * (Real.sqrt (2 / τ.im) : ℂ) *
        Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ))) *
        (starRingEnd ℂ) (Complex.exp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2))) := by
  let c' : ℂ := -2 * (Real.sqrt (2 / τ.im) : ℂ) *
    Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ))
  let g' : ℂ := (-2 * π * I * ((m : ℂ) + 1 / 2)) * zwegersRExp τ m z
  have hI : zwegersRSummandFDeriv τ m z I =
      c' * zwegersRExp τ m z + I * (zwegersRCoef τ m z * g') := by
    change Complex.imCLM I • (c' * zwegersRExp τ m z) +
      mulCLM (zwegersRCoef τ m z * g') I = _
    rw [mulCLM_apply, show Complex.imCLM I = 1 from I_im, one_smul]
  have hEval1 : zwegersRSummandFDeriv τ m z 1 = zwegersRCoef τ m z * g' := by
    change Complex.imCLM (1 : ℂ) • (c' * zwegersRExp τ m z) +
      mulCLM (zwegersRCoef τ m z * g') 1 = _
    rw [mulCLM_apply, show Complex.imCLM (1 : ℂ) = 0 from one_im, zero_smul, zero_add, one_mul]
  rw [hI, hEval1, show c' * zwegersRExp τ m z + I * (zwegersRCoef τ m z * g') -
    I * (zwegersRCoef τ m z * g') = c' * zwegersRExp τ m z by ring]
  have hsign_exp : (-1 : ℂ) ^ m = I * Complex.exp (-π * I * ((m : ℂ) + 1 / 2)) := by
    have hexp : -π * I * ((m : ℂ) + 1 / 2) = -(m : ℂ) * (π * I) - π * I / 2 := by ring
    have hpi2 : Complex.exp (-π * I / 2) = -I := by
      rw [show -π * I / 2 = -(((π / 2 : ℝ) : ℂ) * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_mul_I]
      simp
    rw [hexp, sub_eq_add_neg, Complex.exp_add, show -(m : ℂ) = ((-m : ℤ) : ℂ) by push_cast; rfl,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one,
      show -(π * I / 2) = -π * I / 2 by ring, hpi2]
    linear_combination ((-1 : ℂ) ^ m) * I_sq
  have hconj_exp :
      (starRingEnd ℂ) (Complex.exp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2))) =
      Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * (starRingEnd ℂ) τ -
        2 * π * I * ((m : ℂ) + 1 / 2) * ((starRingEnd ℂ) z + 1 / 2)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, map_pow, map_div₀, map_intCast, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have htau' : (starRingEnd ℂ) τ = τ - 2 * I * (τ.im : ℂ) := by
    have hsub := Complex.sub_conj τ; push_cast at hsub; linear_combination -hsub
  have hz' : (starRingEnd ℂ) z = z - 2 * I * (z.im : ℂ) := by
    have hsub := Complex.sub_conj z; push_cast at hsub; linear_combination -hsub
  have hexp_combine :
      (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) +
        (-π * I * ((m : ℂ) + 1 / 2)) +
        (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z) =
      (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ)) +
        (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * (starRingEnd ℂ) τ -
          2 * π * I * ((m : ℂ) + 1 / 2) * ((starRingEnd ℂ) z + 1 / 2)) := by
    have hy_ne : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    rw [htau', hz']
    field_simp [hy_ne]
    ring_nf
    rw [I_sq]
    ring
  dsimp only [c', zwegersRExp]
  rw [hconj_exp, hsign_exp]
  calc -2 * (Real.sqrt (2 / τ.im) : ℂ) *
        Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
        (I * Complex.exp (-π * I * ((m : ℂ) + 1 / 2)) *
          Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z))
      = (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) *
          (Complex.exp (-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) *
            Complex.exp (-π * I * ((m : ℂ) + 1 / 2)) *
            Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ -
              2 * π * I * ((m : ℂ) + 1 / 2) * z)) := by ring
    _ = (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) *
          Complex.exp ((-2 * π * ((m : ℂ) + 1 / 2 + (z.im : ℂ) / (τ.im : ℂ)) ^ 2 * (τ.im : ℂ)) +
            (-π * I * ((m : ℂ) + 1 / 2)) +
            (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * z)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
    _ = (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) *
          (Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ)) *
            Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * (starRingEnd ℂ) τ -
              2 * π * I * ((m : ℂ) + 1 / 2) * ((starRingEnd ℂ) z + 1 / 2))) := by
        rw [hexp_combine, Complex.exp_add]
    _ = (-2 * I * (Real.sqrt (2 / τ.im) : ℂ) *
          Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ))) *
          Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * (starRingEnd ℂ) τ -
            2 * π * I * ((m : ℂ) + 1 / 2) * ((starRingEnd ℂ) z + 1 / 2)) := by ring

private lemma zwegersR_crDefect {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    let L : ℂ →L[ℝ] ℂ := ∑' m : ℤ, zwegersRSummandFDeriv τ m z
    L I - I * L 1 =
      -2 * I * (Real.sqrt (2 / τ.im) : ℂ) *
        Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ)) *
        star (jacobiThetaZwegers z τ) := by
  intro L
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]; linarith
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_zwegersR_fderiv_bound hτ R hR
  have hsum_L : Summable fun m : ℤ ↦ zwegersRSummandFDeriv τ m z :=
    Summable.of_norm_bounded hu_sum fun m ↦ hu_bd m z hz_mem
  let evI : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ I
  let ev1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)
  have hLI : L I = ∑' m : ℤ, zwegersRSummandFDeriv τ m z I :=
    evI.map_tsum hsum_L
  have hL1 : L 1 = ∑' m : ℤ, zwegersRSummandFDeriv τ m z 1 :=
    ev1.map_tsum hsum_L
  have hsum_I : Summable fun m : ℤ ↦ zwegersRSummandFDeriv τ m z I :=
    (evI.hasSum hsum_L.hasSum).summable
  have hsum_1 : Summable fun m : ℤ ↦ zwegersRSummandFDeriv τ m z 1 :=
    (ev1.hasSum hsum_L.hasSum).summable
  rw [hLI, hL1, ← tsum_mul_left, ← hsum_I.tsum_sub (hsum_1.mul_left I)]
  simp_rw [zwegersRSummandFDeriv_crDefect hτ z]
  rw [tsum_mul_left, ← Complex.conj_tsum, ← Complex.star_def, ← jacobiThetaZwegers_def]

private lemma zwegersFR_prefactor_cancel {τ : ℂ} (hτ : 0 < τ.im) :
    star τ⁻¹ * (-2 * I * (Real.sqrt (2 / (-1 / τ).im) : ℂ)) *
        (I * star (Complex.sqrt (-I * τ))) =
      -Complex.sqrt (-I * τ) * (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have him_inv : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
    rw [show (-1 : ℂ) / τ = -(τ⁻¹) by ring, neg_im, Complex.inv_im, neg_div, neg_neg,
      Complex.normSq_eq_norm_sq]
  have hnorm_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ₀
  have hsqrt_im : Real.sqrt (2 / (-1 / τ).im) = ‖τ‖ * Real.sqrt (2 / τ.im) := by
    rw [him_inv, div_div_eq_mul_div, mul_comm 2 (‖τ‖ ^ 2), mul_div_assoc,
      Real.sqrt_mul (sq_nonneg ‖τ‖), Real.sqrt_sq hnorm_pos.le]
  have hsqrt_conj : star (Complex.sqrt (-I * τ)) * Complex.sqrt (-I * τ) = (‖τ‖ : ℂ) := by
    have hsq_norm : ‖Complex.sqrt (-I * τ)‖ ^ 2 = ‖τ‖ := by
      have hnorm_sq : ‖Complex.sqrt (-I * τ) ^ 2‖ = ‖-I * τ‖ :=
        congrArg norm (Complex.sq_sqrt (-I * τ))
      rwa [norm_pow, norm_mul, norm_neg, norm_I, one_mul] at hnorm_sq
    have hnorm_sqrt : ‖Complex.sqrt (-I * τ)‖ = Real.sqrt ‖τ‖ := by
      rw [← hsq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [Complex.star_def, Complex.conj_mul', hnorm_sqrt, ← ofReal_pow, Real.sq_sqrt hnorm_pos.le]
  have hcsqrt_ne : Complex.sqrt (-I * τ) ≠ 0 := fun hzero ↦ by
    have hsq := Complex.sq_sqrt (-I * τ)
    rw [hzero, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀ hsq.symm
  have hstar_tau_mul : star τ * τ = (‖τ‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  have hstar_tau_ne : star τ ≠ 0 := by
    rw [Complex.star_def]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hτ₀
  rw [star_inv₀, hsqrt_im]
  push_cast
  apply mul_right_cancel₀ (mul_ne_zero hstar_tau_ne hcsqrt_ne)
  have hstar_mul : star τ * (star τ)⁻¹ = 1 := mul_inv_cancel₀ hstar_tau_ne
  calc (star τ)⁻¹ * (-2 * I * ((‖τ‖ : ℂ) * Real.sqrt (2 / τ.im))) *
          (I * star (Complex.sqrt (-I * τ))) * (star τ * Complex.sqrt (-I * τ))
      = (star τ * (star τ)⁻¹) * (-2 * I * I) * (‖τ‖ : ℂ) * Real.sqrt (2 / τ.im) *
          (star (Complex.sqrt (-I * τ)) * Complex.sqrt (-I * τ)) := by ring
    _ = (-2 * I * I) * ((‖τ‖ : ℂ) ^ 2) * Real.sqrt (2 / τ.im) := by
        rw [hstar_mul, hsqrt_conj]; ring
    _ = (-2 * I * I) * (star τ * τ) * Real.sqrt (2 / τ.im) := by rw [← hstar_tau_mul]
    _ = (-I * τ) * (2 * I * Real.sqrt (2 / τ.im) * star τ) := by ring
    _ = Complex.sqrt (-I * τ) ^ 2 * (2 * I * Real.sqrt (2 / τ.im) * star τ) := by
        rw [Complex.sq_sqrt]
    _ = -Complex.sqrt (-I * τ) * (-2 * I * Real.sqrt (2 / τ.im)) *
          (star τ * Complex.sqrt (-I * τ)) := by ring

private lemma zwegersFR_exp_cancel {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    -2 * π * ((z / τ).im : ℂ) ^ 2 / ((-1 / τ).im : ℂ) +
        (-π * I * (star z) ^ 2 / star τ) =
      (-π * I * z ^ 2 / τ) + (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ)) := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have him_inv : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
    rw [show (-1 : ℂ) / τ = -(τ⁻¹) by ring, neg_im, Complex.inv_im, neg_div, neg_neg,
      Complex.normSq_eq_norm_sq]
  have hstar_tau_mul : star τ * τ = (‖τ‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  have hstar_tau_ne : star τ ≠ 0 := by
    rw [Complex.star_def]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hτ₀
  rw [him_inv]
  push_cast
  rw [← hstar_tau_mul]
  have hy_eq : (τ.im : ℂ) = (τ - star τ) / (2 * I) := by
    rw [Complex.im_eq_sub_conj, ← Complex.star_def]
  have hzim_eq : (z.im : ℂ) = (z - star z) / (2 * I) := by
    rw [Complex.im_eq_sub_conj, ← Complex.star_def]
  have hzdiv_im : ((z / τ).im : ℂ) = (z / τ - star z / star τ) / (2 * I) := by
    rw [Complex.im_eq_sub_conj, ← Complex.star_def, star_div₀]
  have hy_ne : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have h2I_ne : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hts_ne : τ - star τ ≠ 0 := fun hzero ↦ hy_ne (by rw [hy_eq, hzero, zero_div])
  rw [hzdiv_im, hzim_eq, hy_eq]
  field_simp [hτ₀, hstar_tau_ne, h2I_ne, hts_ne]
  ring_nf
  rw [I_sq]
  ring

/-- Zwegers' $S$-transformation combination for $R$:
$F_R(z; \tau) = R(z/\tau; -1/\tau) + \sqrt{-i\tau}\, e^{-\pi i z^2/\tau}\, R(z; \tau)$. -/
noncomputable def zwegersFR (τ z : ℂ) : ℂ :=
  zwegersR (z / τ) (-1 / τ) +
    Complex.sqrt (-I * τ) * Complex.exp (-π * I * z ^ 2 / τ) * zwegersR z τ

lemma zwegersFR_def (τ z : ℂ) :
    zwegersFR τ z =
      zwegersR (z / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * z ^ 2 / τ) * zwegersR z τ := by rfl

/-- $F_R(z; \tau)$ is an entire holomorphic function of $z \in \mathbb{C}$ for $\tau \in \mathbb{H}$
because the anti-holomorphic shadows of $R(z/\tau; -1/\tau)$ and
$\sqrt{-i\tau}\, e^{-\pi i z^2/\tau}\, R(z; \tau)$ cancel identically via
`jacobiThetaZwegers_neg_one_div`. -/
theorem differentiable_zwegersFR {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (zwegersFR τ) := by
  intro z
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  let L₁_raw : ℂ →L[ℝ] ℂ := ∑' m : ℤ, zwegersRSummandFDeriv (-1 / τ) m (z / τ)
  let L₂_raw : ℂ →L[ℝ] ℂ := ∑' m : ℤ, zwegersRSummandFDeriv τ m z
  have hdiv_deriv : HasDerivAt (fun w : ℂ ↦ w / τ) τ⁻¹ z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const τ⁻¹
  have hf₁ : HasFDerivAt (fun w : ℂ ↦ zwegersR (w / τ) (-1 / τ))
      (L₁_raw.comp (mulCLM τ⁻¹)) z :=
    HasFDerivAt.comp (f := fun w : ℂ ↦ w / τ) (g := fun w : ℂ ↦ zwegersR w (-1 / τ)) z
      (hasFDerivAt_zwegersR hinv (z / τ)) (hasFDerivAt_real_of_hasDerivAt hdiv_deriv)
  let φ : ℂ → ℂ := fun w ↦ Complex.sqrt (-I * τ) * Complex.exp (-π * I * w ^ 2 / τ)
  let φ' : ℂ := Complex.sqrt (-I * τ) *
    ((-2 * π * I * z / τ) * Complex.exp (-π * I * z ^ 2 / τ))
  have hφ_deriv : HasDerivAt φ φ' z := by
    dsimp only [φ, φ']
    have hq : HasDerivAt (fun w : ℂ ↦ -π * I * w ^ 2 / τ) (-2 * π * I * z / τ) z := by
      have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact ((hp.const_mul (-π * I)).div_const τ).congr_deriv (by ring)
    exact ((hq.cexp).const_mul (Complex.sqrt (-I * τ))).congr_deriv (by ring)
  have hf₂ := (hasFDerivAt_real_of_hasDerivAt hφ_deriv).mul (hasFDerivAt_zwegersR hτ z)
  have hf_sum : HasFDerivAt (zwegersFR τ) _ z := hf₁.add hf₂
  refine (hasDerivAt_of_hasFDerivAt_real hf_sum ?_).differentiableAt
  rw [← sub_eq_zero]
  let M₁ : ℂ →L[ℝ] ℂ := L₁_raw.comp (mulCLM τ⁻¹)
  let M₂ : ℂ →L[ℝ] ℂ := φ z • L₂_raw + zwegersR z τ • mulCLM φ'
  have hM₁_def : M₁ I - I * M₁ 1 = star τ⁻¹ * (L₁_raw I - I * L₁_raw 1) :=
    crDefect_comp_mul τ⁻¹
  have hM₂_def : M₂ I - I * M₂ 1 = φ z * (L₂_raw I - I * L₂_raw 1) := by
    change (φ z * L₂_raw I + zwegersR z τ * mulCLM φ' I) -
      I * (φ z * L₂_raw 1 + zwegersR z τ * mulCLM φ' 1) = _
    rw [mulCLM_apply, mulCLM_apply]
    ring
  change (M₁ I + M₂ I) - I * (M₁ 1 + M₂ 1) = 0
  rw [show (M₁ I + M₂ I) - I * (M₁ 1 + M₂ 1) = (M₁ I - I * M₁ 1) + (M₂ I - I * M₂ 1) by ring,
    hM₁_def, hM₂_def]
  have hd₁ := zwegersR_crDefect hinv (z / τ)
  have hd₂ := zwegersR_crDefect hτ z
  dsimp only [L₁_raw, L₂_raw] at hd₁ hd₂ ⊢
  rw [hd₁, hd₂]
  have hθ_S : star (jacobiThetaZwegers (z / τ) (-1 / τ)) =
      I * star (Complex.sqrt (-I * τ)) *
        Complex.exp (-π * I * (star z) ^ 2 / star τ) *
        star (jacobiThetaZwegers z τ) := by
    rw [jacobiThetaZwegers_neg_one_div z hτ]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, ← Complex.exp_conj,
      map_div₀, map_pow, Complex.conj_ofReal]
    ring
  rw [hθ_S]
  dsimp only [φ]
  calc star τ⁻¹ * (-2 * I * (Real.sqrt (2 / (-1 / τ).im) : ℂ) *
          Complex.exp (-2 * π * ((z / τ).im : ℂ) ^ 2 / ((-1 / τ).im : ℂ)) *
          (I * star (Complex.sqrt (-I * τ)) *
            Complex.exp (-π * I * (star z) ^ 2 / star τ) * star (jacobiThetaZwegers z τ))) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * z ^ 2 / τ) *
          (-2 * I * (Real.sqrt (2 / τ.im) : ℂ) *
            Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ)) * star (jacobiThetaZwegers z τ))
      = (star τ⁻¹ * (-2 * I * (Real.sqrt (2 / (-1 / τ).im) : ℂ)) *
            (I * star (Complex.sqrt (-I * τ)))) *
          (Complex.exp (-2 * π * ((z / τ).im : ℂ) ^ 2 / ((-1 / τ).im : ℂ)) *
            Complex.exp (-π * I * (star z) ^ 2 / star τ)) *
          star (jacobiThetaZwegers z τ) +
        Complex.sqrt (-I * τ) * (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) *
          (Complex.exp (-π * I * z ^ 2 / τ) *
            Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ))) *
          star (jacobiThetaZwegers z τ) := by ring
    _ = (-Complex.sqrt (-I * τ) * (-2 * I * (Real.sqrt (2 / τ.im) : ℂ))) *
          (Complex.exp (-π * I * z ^ 2 / τ) *
            Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ))) *
          star (jacobiThetaZwegers z τ) +
        Complex.sqrt (-I * τ) * (-2 * I * (Real.sqrt (2 / τ.im) : ℂ)) *
          (Complex.exp (-π * I * z ^ 2 / τ) *
            Complex.exp (-2 * π * (z.im : ℂ) ^ 2 / (τ.im : ℂ))) *
          star (jacobiThetaZwegers z τ) := by
        rw [zwegersFR_prefactor_cancel hτ, ← Complex.exp_add, zwegersFR_exp_cancel hτ z,
          Complex.exp_add]
    _ = 0 := by ring

end Papers.arxiv_2510_21157
