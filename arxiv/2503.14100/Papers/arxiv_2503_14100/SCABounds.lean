module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_14100.SystemModel

/-!
# Two-Sided Successive Convex Approximation Bounds for Logarithmic SINR

This module formalizes Lemma 1 (Eqs. (10a)–(10b)) of Section III-A of `arXiv:2503.14100v1`:
the two-sided first-order successive convex approximation (SCA) bounds
$f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2) \le
\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right) \le
f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$,
together with their tangent tightness at $(\mathbf{g}_1^{(t)}, \mathbf{g}_2^{(t)})$, concavity of
$f_1^{(t)}$, convexity of $f_2^{(t)}$, and convexity of the beamfocusing Frobenius norm ball
$\mathcal{C}_1 : \|\mathbf{W}\|_{\mathrm{F}}^2 \le K$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_14100.logSINR`, `Papers.arxiv_2503_14100.scaLowerBoundF1`,
  `Papers.arxiv_2503_14100.scaUpperBoundF2`: logarithmic SINR function and its concave lower
  bound $f_1^{(t)}$ and convex upper bound $f_2^{(t)}$.
* `Papers.arxiv_2503_14100.scaLowerBoundF1_self`,
  `Papers.arxiv_2503_14100.scaUpperBoundF2_self`: tangent tightness at the expansion point.
* `Papers.arxiv_2503_14100.scaLowerBoundF1_le_logSINR`,
  `Papers.arxiv_2503_14100.logSINR_le_scaUpperBoundF2`,
  `Papers.arxiv_2503_14100.scaLowerBoundF1_le_logSINR_and_le_scaUpperBoundF2`: global
  two-sided bounding inequalities of Lemma 1.
* `Papers.arxiv_2503_14100.concaveOn_scaLowerBoundF1`,
  `Papers.arxiv_2503_14100.convexOn_scaUpperBoundF2`,
  `Papers.arxiv_2503_14100.convex_isFeasibleBeamfocusing`: canonical Mathlib `ConcaveOn`,
  `ConvexOn`, and `Convex` theorems for $f_1^{(t)}$, $f_2^{(t)}$, and $\mathcal{C}_1$.

## Source correspondence

* Two-sided logarithmic SINR bounds $f_1^{(t)}$ and $f_2^{(t)}$: Section III-A, Lemma 1,
  Eqs. (10a)–(10b), `journal.tex`, lines 295–313.

## Formalization Notes

None in the declarations of this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open scoped Matrix ComplexConjugate

/-! ### SCA Lower and Upper Bounds on the Logarithmic SINR -/

/-- Logarithmic signal-to-interference-plus-noise ratio
$\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right)$
for complex row vectors $\mathbf{g}_1 \in \mathbb{C}^{1 \times N_1}$ and
$\mathbf{g}_2 \in \mathbb{C}^{1 \times N_2}$ and noise variance $\sigma^2$. -/
noncomputable def logSINR {N1 N2 : ℕ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) (sigmaSq : ℝ) : ℝ :=
  Real.log (1 + vecNormSq g1 / (vecNormSq g2 + sigmaSq))

/-- First-order SCA concave lower bound $f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$ on
$\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right)$ expanded around the
iterate $(\mathbf{g}_1^{(t)}, \mathbf{g}_2^{(t)})$. -/
noncomputable def scaLowerBoundF1 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) (sigmaSq : ℝ)
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) : ℝ :=
  Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
    - (vecNormSq g1t + sigmaSq) / (vecNormSq g2t + sigmaSq)
    + sigmaSq / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
    + 2 * (channelInner g1t g1).re / (vecNormSq g2t + sigmaSq)
    - vecNormSq g1t * (vecNormSq g1 + vecNormSq g2) /
        ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq))

/-- First-order SCA convex upper bound $f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$ on
$\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right)$ expanded around the
iterate $(\mathbf{g}_1^{(t)}, \mathbf{g}_2^{(t)})$. -/
noncomputable def scaUpperBoundF2 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) (sigmaSq : ℝ)
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) : ℝ :=
  Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
    + vecNormSq g2t / sigmaSq
    - vecNormSq g1t * sigmaSq /
        ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq))
    + (vecNormSq g1 + vecNormSq g2) / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
    - 2 * (channelInner g2t g2).re / sigmaSq
    + vecNormSq g2t * vecNormSq g2 / ((vecNormSq g2t + sigmaSq) * sigmaSq)

theorem logSINR_def {N1 N2 : ℕ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) (sigmaSq : ℝ) :
    logSINR g1 g2 sigmaSq = Real.log (1 + vecNormSq g1 / (vecNormSq g2 + sigmaSq)) := rfl

theorem scaLowerBoundF1_def {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) (sigmaSq : ℝ)
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) :
    scaLowerBoundF1 g1t g2t sigmaSq g1 g2 =
      Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
        - (vecNormSq g1t + sigmaSq) / (vecNormSq g2t + sigmaSq)
        + sigmaSq / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
        + 2 * (channelInner g1t g1).re / (vecNormSq g2t + sigmaSq)
        - vecNormSq g1t * (vecNormSq g1 + vecNormSq g2) /
            ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq)) := rfl

theorem scaUpperBoundF2_def {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) (sigmaSq : ℝ)
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) :
    scaUpperBoundF2 g1t g2t sigmaSq g1 g2 =
      Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
        + vecNormSq g2t / sigmaSq
        - vecNormSq g1t * sigmaSq /
            ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq))
        + (vecNormSq g1 + vecNormSq g2) / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
        - 2 * (channelInner g2t g2).re / sigmaSq
        + vecNormSq g2t * vecNormSq g2 / ((vecNormSq g2t + sigmaSq) * sigmaSq) := rfl

theorem logSINR_nonneg {N1 N2 : ℕ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    0 ≤ logSINR g1 g2 sigmaSq := by
  unfold logSINR
  apply Real.log_nonneg
  have hdenom : 0 < vecNormSq g2 + sigmaSq :=
    add_pos_of_nonneg_of_pos (vecNormSq_nonneg g2) hsigma
  have hfrac : 0 ≤ vecNormSq g1 / (vecNormSq g2 + sigmaSq) :=
    div_nonneg (vecNormSq_nonneg g1) (le_of_lt hdenom)
  linarith

/-- At the expansion point $(\mathbf{g}_1, \mathbf{g}_2) = (\mathbf{g}_1^{(t)},
\mathbf{g}_2^{(t)})$, the SCA lower bound $f_1^{(t)}$ is tangent to and equals `logSINR`. -/
theorem scaLowerBoundF1_self {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    scaLowerBoundF1 g1t g2t sigmaSq g1t g2t = logSINR g1t g2t sigmaSq := by
  unfold scaLowerBoundF1 logSINR
  rw [channelInner_self_re]
  have ha1 : 0 ≤ vecNormSq g1t := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ vecNormSq g2t := vecNormSq_nonneg g2t
  have hd1 : vecNormSq g2t + sigmaSq ≠ 0 := ne_of_gt (by linarith)
  have hd2 : vecNormSq g1t + vecNormSq g2t + sigmaSq ≠ 0 := ne_of_gt (by linarith)
  set L := Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
  suffices h :
      L - (vecNormSq g1t + sigmaSq) / (vecNormSq g2t + sigmaSq)
        + sigmaSq / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
        + 2 * vecNormSq g1t / (vecNormSq g2t + sigmaSq)
        - vecNormSq g1t * (vecNormSq g1t + vecNormSq g2t) /
            ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq)) - L = 0 by
    linarith
  field_simp [hd1, hd2]
  ring

/-- At the expansion point $(\mathbf{g}_1, \mathbf{g}_2) = (\mathbf{g}_1^{(t)},
\mathbf{g}_2^{(t)})$, the SCA upper bound $f_2^{(t)}$ is tangent to and equals `logSINR`. -/
theorem scaUpperBoundF2_self {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    scaUpperBoundF2 g1t g2t sigmaSq g1t g2t = logSINR g1t g2t sigmaSq := by
  unfold scaUpperBoundF2 logSINR
  rw [channelInner_self_re]
  have ha1 : 0 ≤ vecNormSq g1t := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ vecNormSq g2t := vecNormSq_nonneg g2t
  have hs : sigmaSq ≠ 0 := ne_of_gt hsigma
  have hd1 : vecNormSq g2t + sigmaSq ≠ 0 := ne_of_gt (by linarith)
  have hd2 : vecNormSq g1t + vecNormSq g2t + sigmaSq ≠ 0 := ne_of_gt (by linarith)
  set L := Real.log (1 + vecNormSq g1t / (vecNormSq g2t + sigmaSq))
  suffices h :
      L + vecNormSq g2t / sigmaSq
        - vecNormSq g1t * sigmaSq /
            ((vecNormSq g1t + vecNormSq g2t + sigmaSq) * (vecNormSq g2t + sigmaSq))
        + (vecNormSq g1t + vecNormSq g2t) / (vecNormSq g1t + vecNormSq g2t + sigmaSq)
        - 2 * vecNormSq g2t / sigmaSq
        + vecNormSq g2t * vecNormSq g2t / ((vecNormSq g2t + sigmaSq) * sigmaSq) - L = 0 by
    linarith
  field_simp [hs, hd1, hd2]
  ring

private theorem two_mul_star_mul_re_le (c1 c2 : ℝ) (u v : ℂ) :
    2 * c1 * c2 * (star u * v).re ≤ c1 ^ 2 * ‖v‖ ^ 2 + c2 ^ 2 * ‖u‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have huv : (star u * v).re = u.re * v.re + u.im * v.im := by
    simp [Complex.mul_re]
  rw [hu, hv, huv]
  nlinarith [sq_nonneg (c1 * v.re - c2 * u.re), sq_nonneg (c1 * v.im - c2 * u.im)]

/-- Weighted quadratic Cauchy-Schwarz inequality for `channelInner` and `vecNormSq`:
$2 c_1 c_2 \mathrm{Re}(\mathbf{u}^{\mathrm{H}}\mathbf{v}) \le
c_1^2 \|\mathbf{v}\|^2 + c_2^2 \|\mathbf{u}\|^2$. -/
theorem two_mul_channelInner_re_le {N : ℕ} (c1 c2 : ℝ) (u v : Fin N → ℂ) :
    2 * c1 * c2 * (channelInner u v).re ≤ c1 ^ 2 * vecNormSq v + c2 ^ 2 * vecNormSq u := by
  rw [channelInner_def, vecNormSq_def, vecNormSq_def,
    Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ two_mul_star_mul_re_le c1 c2 (u i) (v i)

/-- Global lower-bound inequality: for all complex vectors $\mathbf{g}_1, \mathbf{g}_1^{(t)} \in
\mathbb{C}^{1 \times N_1}$, $\mathbf{g}_2, \mathbf{g}_2^{(t)} \in \mathbb{C}^{1 \times N_2}$, and
$\sigma^2 > 0$,
$f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2) \le
\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right)$. -/
theorem scaLowerBoundF1_le_logSINR {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) (hsigma : 0 < sigmaSq) :
    scaLowerBoundF1 g1t g2t sigmaSq g1 g2 ≤ logSINR g1 g2 sigmaSq := by
  unfold scaLowerBoundF1 logSINR
  set x1 := vecNormSq g1
  set x2 := vecNormSq g2
  set a1 := vecNormSq g1t
  set a2 := vecNormSq g2t
  set s := sigmaSq
  have hx1 : 0 ≤ x1 := vecNormSq_nonneg g1
  have hx2 : 0 ≤ x2 := vecNormSq_nonneg g2
  have ha1 : 0 ≤ a1 := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ a2 := vecNormSq_nonneg g2t
  set d := x2 + s
  set d0 := a2 + s
  set y := x1 + x2 + s
  set y0 := a1 + a2 + s
  have hd : 0 < d := by positivity
  have hd0 : 0 < d0 := by positivity
  have hy : 0 < y := by positivity
  have hy0 : 0 < y0 := by positivity
  have hcs : 2 * y0 * y * (channelInner g1t g1).re ≤ y0 ^ 2 * x1 + y ^ 2 * a1 :=
    two_mul_channelInner_re_le y0 y g1t g1
  have hquad :
      2 * (channelInner g1t g1).re / d0 - a1 * (x1 + x2) / (y0 * d0)
        - (a1 + s) / d0 + s / y0 ≤
      1 - y0 * d / (y * d0) := by
    rw [div_sub_div _ _ (ne_of_gt hd0) (ne_of_gt (mul_pos hy0 hd0)),
      div_sub_div _ _ (ne_of_gt (mul_pos hd0 (mul_pos hy0 hd0))) (ne_of_gt hd0),
      div_add_div _ _ (ne_of_gt (mul_pos (mul_pos hd0 (mul_pos hy0 hd0)) hd0)) (ne_of_gt hy0),
      le_sub_iff_add_le,
      div_add_div _ _
        (ne_of_gt (mul_pos (mul_pos (mul_pos hd0 (mul_pos hy0 hd0)) hd0) hy0))
        (ne_of_gt (mul_pos hy hd0)),
      div_le_iff₀
        (mul_pos (mul_pos (mul_pos (mul_pos hd0 (mul_pos hy0 hd0)) hd0) hy0) (mul_pos hy hd0))]
    have hdiff :
        0 ≤ (y0 ^ 2 * x1 + y ^ 2 * a1 - 2 * y0 * y * (channelInner g1t g1).re) *
          (d0 ^ 3 * y0) :=
      mul_nonneg (sub_nonneg.mpr hcs) (by positivity)
    dsimp [d, d0, y, y0] at hdiff ⊢
    linarith
  have h1p0 : 1 + a1 / d0 = y0 / d0 := by
    rw [one_add_div (ne_of_gt hd0)]
    dsimp [y0, d0]; ring
  have h1p : 1 + x1 / d = y / d := by
    rw [one_add_div (ne_of_gt hd)]
    dsimp [y, d]; ring
  have hz_pos : 0 < y0 * d / (y * d0) := by positivity
  have hlog_ineq : Real.log (y0 * d / (y * d0)) ≤ y0 * d / (y * d0) - 1 :=
    Real.log_le_sub_one_of_pos hz_pos
  have hlog_split :
      Real.log (y0 * d / (y * d0)) = Real.log (y0 / d0) - Real.log (y / d) := by
    have hratio : y0 * d / (y * d0) = (y0 / d0) / (y / d) := by
      field_simp [ne_of_gt hd, ne_of_gt hd0, ne_of_gt hy, ne_of_gt hy0]
    rw [hratio, Real.log_div (ne_of_gt (div_pos hy0 hd0)) (ne_of_gt (div_pos hy hd))]
  rw [h1p0, h1p]
  linarith

/-- Global upper-bound inequality: for all complex vectors $\mathbf{g}_1, \mathbf{g}_1^{(t)} \in
\mathbb{C}^{1 \times N_1}$, $\mathbf{g}_2, \mathbf{g}_2^{(t)} \in \mathbb{C}^{1 \times N_2}$, and
$\sigma^2 > 0$,
$\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right) \le
f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem logSINR_le_scaUpperBoundF2 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) (hsigma : 0 < sigmaSq) :
    logSINR g1 g2 sigmaSq ≤ scaUpperBoundF2 g1t g2t sigmaSq g1 g2 := by
  have hlow := scaLowerBoundF1_le_logSINR g2t (0 : Fin 0 → ℂ) g2 (0 : Fin 0 → ℂ) hsigma
  have hzero : vecNormSq (0 : Fin 0 → ℂ) = 0 := vecNormSq_zero 0
  unfold scaLowerBoundF1 logSINR at hlow
  rw [hzero, zero_add, add_zero, add_zero] at hlow
  unfold logSINR scaUpperBoundF2
  set x1 := vecNormSq g1
  set x2 := vecNormSq g2
  set a1 := vecNormSq g1t
  set a2 := vecNormSq g2t
  set s := sigmaSq
  have hx1 : 0 ≤ x1 := vecNormSq_nonneg g1
  have hx2 : 0 ≤ x2 := vecNormSq_nonneg g2
  have ha1 : 0 ≤ a1 := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ a2 := vecNormSq_nonneg g2t
  set d := x2 + s
  set d0 := a2 + s
  set y := x1 + x2 + s
  set y0 := a1 + a2 + s
  have hs : 0 < s := hsigma
  have hd : 0 < d := by positivity
  have hd0 : 0 < d0 := by positivity
  have hy : 0 < y := by positivity
  have hy0 : 0 < y0 := by positivity
  have hlog_y : Real.log (y / y0) ≤ y / y0 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hy0)
  have hlog_y_split : Real.log (y / y0) = Real.log y - Real.log y0 :=
    Real.log_div (ne_of_gt hy) (ne_of_gt hy0)
  have hlog_sinr : Real.log (1 + x1 / d) = Real.log y - Real.log (1 + x2 / s) - Real.log s := by
    have h1 : 1 + x1 / d = y / d := by
      rw [one_add_div (ne_of_gt hd)]; dsimp [y, d]; ring
    have h2 : 1 + x2 / s = d / s := by
      rw [one_add_div (ne_of_gt hs)]; dsimp [d]; ring
    rw [h1, h2, Real.log_div (ne_of_gt hy) (ne_of_gt hd),
      Real.log_div (ne_of_gt hd) (ne_of_gt hs)]
    ring
  have hlog_sinr0 :
      Real.log (1 + a1 / d0) = Real.log y0 - Real.log (1 + a2 / s) - Real.log s := by
    have h1 : 1 + a1 / d0 = y0 / d0 := by
      rw [one_add_div (ne_of_gt hd0)]; dsimp [y0, d0]; ring
    have h2 : 1 + a2 / s = d0 / s := by
      rw [one_add_div (ne_of_gt hs)]; dsimp [d0]; ring
    rw [h1, h2, Real.log_div (ne_of_gt hy0) (ne_of_gt hd0),
      Real.log_div (ne_of_gt hd0) (ne_of_gt hs)]
    ring
  have halg :
      (y / y0 - 1) + (d0 / s - s / d0 - 2 * (channelInner g2t g2).re / s +
        a2 * x2 / (d0 * s)) =
      a2 / s - a1 * s / (y0 * d0) + (x1 + x2) / y0 - 2 * (channelInner g2t g2).re / s +
        a2 * x2 / (d0 * s) := by
    suffices hdiff :
        (y / y0 - 1) + (d0 / s - s / d0) -
          (a2 / s - a1 * s / (y0 * d0) + (x1 + x2) / y0) = 0 by
      linarith
    dsimp [y, y0, d0]
    field_simp [ne_of_gt hs, ne_of_gt hd0, ne_of_gt hy0]
    ring
  linarith

/-- Two-sided SCA bounding theorem for the logarithmic SINR:
$f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2) \le
\ln\left(1 + \frac{\|\mathbf{g}_1\|^2}{\|\mathbf{g}_2\|^2 + \sigma^2}\right) \le
f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem scaLowerBoundF1_le_logSINR_and_le_scaUpperBoundF2 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ}
    (g1 : Fin N1 → ℂ) (g2 : Fin N2 → ℂ) (hsigma : 0 < sigmaSq) :
    scaLowerBoundF1 g1t g2t sigmaSq g1 g2 ≤ logSINR g1 g2 sigmaSq ∧
      logSINR g1 g2 sigmaSq ≤ scaUpperBoundF2 g1t g2t sigmaSq g1 g2 :=
  ⟨scaLowerBoundF1_le_logSINR g1t g2t g1 g2 hsigma,
    logSINR_le_scaUpperBoundF2 g1t g2t g1 g2 hsigma⟩

/-! ### Convexity and Concavity of the SCA Bounds and Beamfocusing Feasible Set -/

private theorem norm_sq_convex_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℂ) :
    ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have huv : ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 =
      (a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  rw [hu, hv, huv]
  have hdiff :
      a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2) -
        ((a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2) =
      a * b * ((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) := by
    calc
      a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2) -
          ((a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2)
        = a * (a + b) * (u.re ^ 2 + u.im ^ 2) + b * (a + b) * (v.re ^ 2 + v.im ^ 2) -
            ((a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2) := by
          rw [hab, mul_one, mul_one]
      _ = a * b * ((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) := by ring
  have hnonneg : 0 ≤ a * b * ((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- Convexity of the squared Euclidean vector norm `vecNormSq` under real convex combinations. -/
theorem vecNormSq_convex_comb_le {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : Fin N → ℂ) :
    vecNormSq (fun i ↦ (a : ℂ) * u i + (b : ℂ) * v i) ≤
      a * vecNormSq u + b * vecNormSq v := by
  rw [vecNormSq_def, vecNormSq_def, vecNormSq_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_sq_convex_comb_le ha hb hab (u i) (v i)

/-- Real linearity of `(channelInner w ·).re` in its second argument. -/
theorem channelInner_re_linear_comb {N : ℕ} (a b : ℝ) (w u v : Fin N → ℂ) :
    (channelInner w (fun i ↦ (a : ℂ) * u i + (b : ℂ) * v i)).re =
      a * (channelInner w u).re + b * (channelInner w v).re := by
  rw [channelInner_def, channelInner_def, channelInner_def,
    Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_re]
  ring

/-- Concavity of the SCA lower bound $f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$ in
$(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem scaLowerBoundF1_concave_comb {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (g1 h1 : Fin N1 → ℂ) (g2 h2 : Fin N2 → ℂ) :
    a * scaLowerBoundF1 g1t g2t sigmaSq g1 g2 +
      b * scaLowerBoundF1 g1t g2t sigmaSq h1 h2 ≤
    scaLowerBoundF1 g1t g2t sigmaSq
      (fun i ↦ (a : ℂ) * g1 i + (b : ℂ) * h1 i)
      (fun j ↦ (a : ℂ) * g2 j + (b : ℂ) * h2 j) := by
  unfold scaLowerBoundF1
  rw [channelInner_re_linear_comb]
  have hv1 := vecNormSq_convex_comb_le ha hb hab g1 h1
  have hv2 := vecNormSq_convex_comb_le ha hb hab g2 h2
  have ha1 : 0 ≤ vecNormSq g1t := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ vecNormSq g2t := vecNormSq_nonneg g2t
  set d0 := vecNormSq g2t + sigmaSq
  set y0 := vecNormSq g1t + vecNormSq g2t + sigmaSq
  have hd0 : 0 < d0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have hmul :
      vecNormSq g1t *
        (vecNormSq (fun i ↦ (a : ℂ) * g1 i + (b : ℂ) * h1 i) +
          vecNormSq (fun j ↦ (a : ℂ) * g2 j + (b : ℂ) * h2 j)) / (y0 * d0) ≤
      vecNormSq g1t *
        (a * (vecNormSq g1 + vecNormSq g2) +
          b * (vecNormSq h1 + vecNormSq h2)) / (y0 * d0) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hy0 hd0))
    exact mul_le_mul_of_nonneg_left (by linarith) ha1
  set c := Real.log (1 + vecNormSq g1t / d0) - (vecNormSq g1t + sigmaSq) / d0 + sigmaSq / y0
  have hlin :
      a * (c + 2 * (channelInner g1t g1).re / d0 -
          vecNormSq g1t * (vecNormSq g1 + vecNormSq g2) / (y0 * d0)) +
        b * (c + 2 * (channelInner g1t h1).re / d0 -
          vecNormSq g1t * (vecNormSq h1 + vecNormSq h2) / (y0 * d0)) =
      (a + b) * c +
        2 * (a * (channelInner g1t g1).re + b * (channelInner g1t h1).re) / d0 -
        vecNormSq g1t *
          (a * (vecNormSq g1 + vecNormSq g2) +
            b * (vecNormSq h1 + vecNormSq h2)) / (y0 * d0) := by ring
  rw [hab, one_mul] at hlin
  linarith

/-- Convexity of the SCA upper bound $f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$ in
$(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem scaUpperBoundF2_convex_comb {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (g1 h1 : Fin N1 → ℂ) (g2 h2 : Fin N2 → ℂ) :
    scaUpperBoundF2 g1t g2t sigmaSq
      (fun i ↦ (a : ℂ) * g1 i + (b : ℂ) * h1 i)
      (fun j ↦ (a : ℂ) * g2 j + (b : ℂ) * h2 j) ≤
    a * scaUpperBoundF2 g1t g2t sigmaSq g1 g2 +
      b * scaUpperBoundF2 g1t g2t sigmaSq h1 h2 := by
  unfold scaUpperBoundF2
  rw [channelInner_re_linear_comb]
  have hv1 := vecNormSq_convex_comb_le ha hb hab g1 h1
  have hv2 := vecNormSq_convex_comb_le ha hb hab g2 h2
  have ha1 : 0 ≤ vecNormSq g1t := vecNormSq_nonneg g1t
  have ha2 : 0 ≤ vecNormSq g2t := vecNormSq_nonneg g2t
  set d0 := vecNormSq g2t + sigmaSq
  set y0 := vecNormSq g1t + vecNormSq g2t + sigmaSq
  have hd0 : 0 < d0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have hdiv1 :
      (vecNormSq (fun i ↦ (a : ℂ) * g1 i + (b : ℂ) * h1 i) +
        vecNormSq (fun j ↦ (a : ℂ) * g2 j + (b : ℂ) * h2 j)) / y0 ≤
      (a * (vecNormSq g1 + vecNormSq g2) +
        b * (vecNormSq h1 + vecNormSq h2)) / y0 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0)
  have hdiv2 :
      vecNormSq g2t * vecNormSq (fun j ↦ (a : ℂ) * g2 j + (b : ℂ) * h2 j) /
        (d0 * sigmaSq) ≤
      vecNormSq g2t * (a * vecNormSq g2 + b * vecNormSq h2) / (d0 * sigmaSq) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hd0 hsigma))
    exact mul_le_mul_of_nonneg_left hv2 ha2
  set c := Real.log (1 + vecNormSq g1t / d0) + vecNormSq g2t / sigmaSq -
    vecNormSq g1t * sigmaSq / (y0 * d0)
  have hlin :
      a * (c + (vecNormSq g1 + vecNormSq g2) / y0 -
          2 * (channelInner g2t g2).re / sigmaSq +
          vecNormSq g2t * vecNormSq g2 / (d0 * sigmaSq)) +
        b * (c + (vecNormSq h1 + vecNormSq h2) / y0 -
          2 * (channelInner g2t h2).re / sigmaSq +
          vecNormSq g2t * vecNormSq h2 / (d0 * sigmaSq)) =
      (a + b) * c +
        (a * (vecNormSq g1 + vecNormSq g2) +
          b * (vecNormSq h1 + vecNormSq h2)) / y0 -
        2 * (a * (channelInner g2t g2).re + b * (channelInner g2t h2).re) / sigmaSq +
        vecNormSq g2t * (a * vecNormSq g2 + b * vecNormSq h2) / (d0 * sigmaSq) := by ring
  rw [hab, one_mul] at hlin
  linarith

/-- Canonical Mathlib `ConcaveOn` statement for the SCA lower bound
$f_1^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem concaveOn_scaLowerBoundF1 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    ConcaveOn ℝ Set.univ
      (fun p : (Fin N1 → ℂ) × (Fin N2 → ℂ) ↦ scaLowerBoundF1 g1t g2t sigmaSq p.1 p.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : a • x.1 + b • y.1 = fun i ↦ (a : ℂ) * x.1 i + (b : ℂ) * y.1 i := by
    ext i; simp [Complex.real_smul]
  have h2 : a • x.2 + b • y.2 = fun j ↦ (a : ℂ) * x.2 j + (b : ℂ) * y.2 j := by
    ext j; simp [Complex.real_smul]
  change a * scaLowerBoundF1 g1t g2t sigmaSq x.1 x.2 +
      b * scaLowerBoundF1 g1t g2t sigmaSq y.1 y.2 ≤
    scaLowerBoundF1 g1t g2t sigmaSq (a • x.1 + b • y.1) (a • x.2 + b • y.2)
  rw [h1, h2]
  exact scaLowerBoundF1_concave_comb g1t g2t hsigma ha hb hab x.1 y.1 x.2 y.2

/-- Canonical Mathlib `ConvexOn` statement for the SCA upper bound
$f_2^{(t)}(\mathbf{g}_1, \mathbf{g}_2)$. -/
theorem convexOn_scaUpperBoundF2 {N1 N2 : ℕ}
    (g1t : Fin N1 → ℂ) (g2t : Fin N2 → ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin N1 → ℂ) × (Fin N2 → ℂ) ↦ scaUpperBoundF2 g1t g2t sigmaSq p.1 p.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : a • x.1 + b • y.1 = fun i ↦ (a : ℂ) * x.1 i + (b : ℂ) * y.1 i := by
    ext i; simp [Complex.real_smul]
  have h2 : a • x.2 + b • y.2 = fun j ↦ (a : ℂ) * x.2 j + (b : ℂ) * y.2 j := by
    ext j; simp [Complex.real_smul]
  change scaUpperBoundF2 g1t g2t sigmaSq (a • x.1 + b • y.1) (a • x.2 + b • y.2) ≤
    a * scaUpperBoundF2 g1t g2t sigmaSq x.1 x.2 +
      b * scaUpperBoundF2 g1t g2t sigmaSq y.1 y.2
  rw [h1, h2]
  exact scaUpperBoundF2_convex_comb g1t g2t hsigma ha hb hab x.1 y.1 x.2 y.2

/-- Convexity of the squared Frobenius matrix norm `frobeniusNormSq` under real convex
combinations. -/
theorem frobeniusNormSq_convex_comb_le {m n : Type*} [Fintype m] [Fintype n]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (A B : Matrix m n ℂ) :
    frobeniusNormSq ((a : ℂ) • A + (b : ℂ) • B) ≤
      a * frobeniusNormSq A + b * frobeniusNormSq B := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [Matrix.add_apply, Matrix.smul_apply] using
    norm_sq_convex_comb_le ha hb hab (A i j) (B i j)

/-- The beamfocusing feasible set $\mathcal{C}_1 : \|\mathbf{W}\|_{\mathrm{F}}^2 \le K$ is
closed under convex combinations. -/
theorem IsFeasibleBeamfocusing.convex_comb {Nb K : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {W1 W2 : Matrix (Fin Nb) (Fin K) ℂ}
    (hW1 : IsFeasibleBeamfocusing W1) (hW2 : IsFeasibleBeamfocusing W2) :
    IsFeasibleBeamfocusing ((a : ℂ) • W1 + (b : ℂ) • W2) := by
  rw [isFeasibleBeamfocusing_iff] at hW1 hW2 ⊢
  calc
    frobeniusNormSq ((a : ℂ) • W1 + (b : ℂ) • W2)
    _ ≤ a * frobeniusNormSq W1 + b * frobeniusNormSq W2 :=
      frobeniusNormSq_convex_comb_le ha hb hab W1 W2
    _ ≤ a * (K : ℝ) + b * (K : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hW1 ha) (mul_le_mul_of_nonneg_left hW2 hb)
    _ = (K : ℝ) := by rw [← add_mul, hab, one_mul]

/-- Canonical Mathlib `Convex ℝ` statement for the beamfocusing feasible set $\mathcal{C}_1$. -/
theorem convex_isFeasibleBeamfocusing (Nb K : ℕ) :
    Convex ℝ {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W} := by
  intro W1 hW1 W2 hW2 a b ha hb hab
  have hsmul : a • W1 + b • W2 = (a : ℂ) • W1 + (b : ℂ) • W2 := by
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  rw [Set.mem_ofPred_eq, hsmul]
  exact hW1.convex_comb ha hb hab hW2

end Papers.arxiv_2503_14100
