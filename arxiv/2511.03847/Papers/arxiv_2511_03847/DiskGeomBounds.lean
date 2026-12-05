module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_03847.TaoInequality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Geometric Series Bounds on the Stern Disk

Section 4.3 of David Altizio, *Zeros of Stern polynomials in the complex plane*
(`arXiv:2511.03847v1`), establishing lower bounds for finite geometric sums $(z)_n$ along the
boundary arc $w_{n,t}$ and throughout the closed disk $\mathcal{B} = \overline{B}_1[2]$.

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.sternBoundaryArc`: boundary parametrization
  $w_{n,t} = (2 - \cos(t/n)) + i\sin(t/n) = \overline{2 - e^{it/n}}$ on $\partial \mathcal{B}$,
  together with `sternBoundaryArc_re`, `sternBoundaryArc_im`, `sternBoundaryArc_eq_conj`,
  `sternBoundaryArc_mem_sphere`, `sternBoundaryArc_mem_sternDisk`, `norm_sq_sternBoundaryArc`,
  `norm_sternBoundaryArc_sub_one`, and `exists_sternBoundaryArc_of_mem_sphere`.
* `Papers.arxiv_2511_03847.mul_one_sub_div_two_pi_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.mul_one_sub_div_two_pi_le_norm_div_arc`: linear near-zero boundary
  bound $|(w_{n,t})_n| \ge n(1 - t/(2\pi))$.
* `Papers.arxiv_2511_03847.two_mul_sin_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.two_mul_sin_le_norm_div_arc`: trigonometric boundary bound
  $|(w_{n,t})_n| \ge 2n\sin(t/(2n))$ for $n \ge 4$.
* `Papers.arxiv_2511_03847.fifth_order_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.fifth_order_le_norm_div_arc`: fifth-order Taylor boundary bound on
  $[0, 2\pi]$.
* `Papers.arxiv_2511_03847.min_le_norm_sternGeom_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.GeomSeriesTwoPiConjecture`: uniform disk lower bound
  $|(z)_n| \ge \min(n, 11/2)$ on $\mathcal{B}$ and the stronger $2\pi$ conjecture.
* `Papers.arxiv_2511_03847.five_mul_norm_le_norm_sternGeom_five`,
  `Papers.arxiv_2511_03847.six_mul_norm_le_norm_sternGeom_six`: special disk bounds
  $|(z)_5| \ge 5|z|$ and $|(z)_6| \ge 6|z|$ on $\mathcal{B}$.

## Source correspondence

* `\label{prop:linear-near-zero}`:
  `Papers.arxiv_2511_03847.mul_one_sub_div_two_pi_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.mul_one_sub_div_two_pi_le_norm_div_arc`.
* `\label{prop:simple-ineq}`: `Papers.arxiv_2511_03847.two_mul_sin_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.two_mul_sin_le_norm_div_arc`.
* `\label{prop:tighter-ineq}`, `\label{eqn:lower-bound-large-t}`:
  `Papers.arxiv_2511_03847.fifth_order_le_norm_sternGeom_arc`,
  `Papers.arxiv_2511_03847.fifth_order_le_norm_div_arc`.
* `\label{thm:min-geom-series}` and Remark 3(2):
  `Papers.arxiv_2511_03847.min_le_norm_sternGeom_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.GeomSeriesTwoPiConjecture`.
* `\label{prop:ineq-smallcases}`, `\label{eqn:min-6}`:
  `Papers.arxiv_2511_03847.five_mul_norm_le_norm_sternGeom_five`,
  `Papers.arxiv_2511_03847.six_mul_norm_le_norm_sternGeom_six`.

## Formalization Notes

* Section 4.3 (`arXiv:2511.03847v1`, Proposition 7, lines 741–742): the final equality in the
  proof claims $t - \frac{t^3}{24n^2} + \frac{(n-2)t^3}{2n^2}(1 - \frac{t^2}{8n^2}) =
  t + t^3(\frac{1}{2n} - \frac{25}{24n^2}) - t^5(\frac{1}{8n^3} - \frac{1}{16n^4})$, whereas
  the exact expansion has $t^5(\frac{1}{16n^3} - \frac{1}{8n^4})$. Since
  $\frac{1}{16n^3} - \frac{1}{8n^4} < \frac{1}{8n^3} - \frac{1}{16n^4}$ for every $n \ge 1$, the
  displayed lower bound of Proposition 7 still holds unconditionally (proved in
  `Papers.arxiv_2511_03847.fifth_order_le_norm_sternGeom_arc`).
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

private lemma mem_sternDisk_iff_closedBall {z : ℂ} :
    z ∈ sternDisk ↔ z ∈ Metric.closedBall (2 : ℂ) 1 := by
  rw [mem_sternDisk_iff, Metric.mem_closedBall, dist_eq_norm]

/-! ### 1. Boundary arc parametrization of $\partial\mathcal{B}$ -/

section BoundaryArc

/-- Boundary parametrization $w_{n,t} = (2 - \cos(t / n)) + i\sin(t / n)$ on the boundary of
the Stern disk $\mathcal{B} = \overline{B}_1[2]$. -/
noncomputable def sternBoundaryArc (n : ℕ) (t : ℝ) : ℂ :=
  ((2 - Real.cos (t / n) : ℝ) : ℂ) + (Real.sin (t / n) : ℝ) * Complex.I

theorem sternBoundaryArc_def (n : ℕ) (t : ℝ) :
    sternBoundaryArc n t =
      ((2 - Real.cos (t / n) : ℝ) : ℂ) + (Real.sin (t / n) : ℝ) * Complex.I := rfl

@[simp, grind =]
theorem sternBoundaryArc_re (n : ℕ) (t : ℝ) :
    (sternBoundaryArc n t).re = 2 - Real.cos (t / n) := by
  simp only [sternBoundaryArc_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

@[simp, grind =]
theorem sternBoundaryArc_im (n : ℕ) (t : ℝ) :
    (sternBoundaryArc n t).im = Real.sin (t / n) := by
  simp only [sternBoundaryArc_def, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]

/-- Conjugate exponential representation $w_{n,t} = \overline{2 - e^{it/n}}$. -/
theorem sternBoundaryArc_eq_conj (n : ℕ) (t : ℝ) :
    sternBoundaryArc n t = starRingEnd ℂ (2 - Complex.exp ((t : ℂ) * Complex.I / n)) := by
  have harg : (t : ℂ) * Complex.I / n = ((t / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, sternBoundaryArc_def]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.conj_re,
      Complex.sub_re, Complex.re_ofNat]
  · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.conj_im,
      Complex.sub_im, Complex.im_ofNat]
    ring

/-- Every boundary point $w_{n,t}$ lies on the unit circle centered at $2$. -/
theorem sternBoundaryArc_mem_sphere (n : ℕ) (t : ℝ) :
    sternBoundaryArc n t ∈ Metric.sphere (2 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_eq_norm]
  have hsq : ‖sternBoundaryArc n t - 2‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, sternBoundaryArc_re, Complex.re_ofNat, Complex.sub_im,
      sternBoundaryArc_im, Complex.im_ofNat, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq (t / n)
    nlinarith
  have hnn : 0 ≤ ‖sternBoundaryArc n t - 2‖ := norm_nonneg _
  nlinarith

/-- Every boundary point $w_{n,t}$ lies in the closed disk $\mathcal{B} = \overline{B}_1[2]$. -/
theorem sternBoundaryArc_mem_sternDisk (n : ℕ) (t : ℝ) : sternBoundaryArc n t ∈ sternDisk :=
  mem_sternDisk_iff_closedBall.mpr (Metric.mem_sphere.mp (sternBoundaryArc_mem_sphere n t)).le

/-- Exact squared modulus $|w_{n,t}|^2 = 1 + 8\sin^2(t / (2n))$. -/
theorem norm_sq_sternBoundaryArc (n : ℕ) (t : ℝ) :
    ‖sternBoundaryArc n t‖ ^ 2 = 1 + 8 * Real.sin (t / (2 * n)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sternBoundaryArc_re, sternBoundaryArc_im]
  have hcos : Real.cos (t / n) = 1 - 2 * Real.sin (t / (2 * n)) ^ 2 := by
    have h2 : t / (n : ℝ) = 2 * (t / (2 * (n : ℝ))) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (t / (2 * n))]
  have hsc := Real.sin_sq_add_cos_sq (t / n)
  nlinarith

/-- Exact distance from $1$: $|w_{n,t} - 1| = 2|\sin(t / (2n))|$. -/
theorem norm_sternBoundaryArc_sub_one (n : ℕ) (t : ℝ) :
    ‖sternBoundaryArc n t - 1‖ = 2 * |Real.sin (t / (2 * n))| := by
  have hsq : ‖sternBoundaryArc n t - 1‖ ^ 2 = (2 * |Real.sin (t / (2 * n))|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, sternBoundaryArc_re,
      Complex.one_re, Complex.sub_im, sternBoundaryArc_im, Complex.one_im, sub_zero, mul_pow,
      sq_abs]
    have hcos : Real.cos (t / n) = 1 - 2 * Real.sin (t / (2 * n)) ^ 2 := by
      have h2 : t / (n : ℝ) = 2 * (t / (2 * (n : ℝ))) := by ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (t / (2 * n))]
    have hsc := Real.sin_sq_add_cos_sq (t / n)
    nlinarith
  have h1 : 0 ≤ ‖sternBoundaryArc n t - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (t / (2 * n))| := by positivity
  nlinarith

/-- Every point $z$ in the upper semicircle of $\partial\mathcal{B}$ has the form $w_{n,t}$ for
some $t \in [0, n\pi]$. -/
theorem exists_sternBoundaryArc_of_mem_sphere {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.sphere (2 : ℂ) 1) (him : 0 ≤ z.im) :
    ∃ t ∈ Set.Icc (0 : ℝ) (n * Real.pi), z = sternBoundaryArc n t := by
  let u : ℂ := starRingEnd ℂ (2 - z)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_conj, norm_sub_rev]
    simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
  have hu_im : 0 ≤ u.im := by simp [u, him]
  let θ : ℝ := Complex.arg u
  have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr hu_im
  have hθpi : θ ≤ Real.pi := Complex.arg_le_pi u
  have hpolar : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu_norm, Complex.ofReal_one, one_mul] at h
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ⟨n * θ, ⟨mul_nonneg hn_pos.le hθ0, mul_le_mul_of_nonneg_left hθpi hn_pos.le⟩, ?_⟩
  rw [sternBoundaryArc_eq_conj]
  have hdiv : ((n * θ : ℝ) : ℂ) * Complex.I / n = (θ : ℂ) * Complex.I := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  rw [hdiv, hpolar]
  dsimp [u]
  rw [map_sub, Complex.conj_conj, map_ofNat]
  ring

end BoundaryArc

/-! ### 2. Boundary arc lower bounds -/

section ArcBounds

/-- Linear near-zero bound along $\partial\mathcal{B}$: for $n \ge 1$ and $t \ge 0$,
$\|(w_{n,t})_n\| \ge n(1 - t/(2\pi))$. -/
theorem mul_one_sub_div_two_pi_le_norm_sternGeom_arc {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) * (1 - t / (2 * Real.pi)) ≤ ‖sternGeom ℂ (sternBoundaryArc n t) n‖ := by
  rcases le_or_gt (2 * Real.pi) t with hpi | hpi
  · have hle : 1 - t / (2 * Real.pi) ≤ 0 := by
      have : 1 ≤ t / (2 * Real.pi) := (one_le_div (by positivity)).mpr hpi
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle).trans (norm_nonneg _)
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, one_mul, sternGeom_one, norm_one]
      have hdiv : 0 ≤ t / (2 * Real.pi) := by positivity
      linarith
    · rcases eq_or_lt_of_le ht with rfl | ht0
      · simp [sternBoundaryArc_def]; norm_num
      · have hn_pos : (0 : ℝ) < n := by positivity
        have htn_pos : 0 < t / n := div_pos ht0 hn_pos
        have htn_lt : t / n < Real.pi := by
          rw [div_lt_iff₀ hn_pos]
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          nlinarith
        have hsin_pos : 0 < Real.sin (t / n) := Real.sin_pos_of_pos_of_lt_pi htn_pos htn_lt
        have hre : 1 ≤ (sternBoundaryArc n t).re := by
          rw [sternBoundaryArc_re]
          linarith [Real.cos_le_one (t / n)]
        have hpush := norm_sternGeom_one_add_im_le hn hre
        rw [sternBoundaryArc_im] at hpush
        have hne1 : (1 : ℂ) + (Real.sin (t / n) : ℂ) * Complex.I ≠ 1 := by
          intro h
          have him := congrArg Complex.im h
          simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
          exact hsin_pos.ne' him
        rw [sternGeom_eq_div hne1, norm_div] at hpush
        have hden : ‖(1 : ℂ) + (Real.sin (t / n) : ℂ) * Complex.I - 1‖ = Real.sin (t / n) := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_of_pos hsin_pos]
        rw [hden] at hpush
        let u : ℝ := (n : ℝ) * Real.sin (t / n)
        have hu_pos : 0 < u := mul_pos hn_pos hsin_pos
        have hu_le : u ≤ t := by
          dsimp [u]
          have hsin_le := Real.sin_le htn_pos.le
          have := mul_le_mul_of_nonneg_left hsin_le hn_pos.le
          rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
        have hu_lt : u / 2 < Real.pi := by linarith
        have htao := two_mul_sin_div_two_le_norm_one_add_div_pow_sub_one u hn
        have heq_arg : (1 + (u : ℂ) * Complex.I / n) ^ n - 1 =
            (1 + (Real.sin (t / n) : ℂ) * Complex.I) ^ n - 1 := by
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp [u]
          push_cast
          congr 2
          field_simp
        rw [heq_arg] at htao
        have hsinc := one_sub_div_pi_le_sin_div (x := u / 2) (by positivity)
        have h1 : (n : ℝ) * (1 - t / (2 * Real.pi)) ≤ (n : ℝ) * (1 - u / 2 / Real.pi) := by
          have hsub : 1 - t / (2 * Real.pi) ≤ 1 - u / 2 / Real.pi := by
            have : u / 2 / Real.pi ≤ t / (2 * Real.pi) := by
              rw [div_div, mul_comm 2 Real.pi]
              exact div_le_div_of_nonneg_right hu_le (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left hsub hn_pos.le
        have h2 : (n : ℝ) * (1 - u / 2 / Real.pi) ≤ (n : ℝ) * (Real.sin (u / 2) / (u / 2)) :=
          mul_le_mul_of_nonneg_left hsinc hn_pos.le
        have h3 : (n : ℝ) * (Real.sin (u / 2) / (u / 2)) =
            2 * Real.sin (u / 2) / Real.sin (t / n) := by
          dsimp [u]
          have := hsin_pos.ne'
          have := hn_pos.ne'
          field_simp
        have h4 : 2 * Real.sin (u / 2) / Real.sin (t / n) ≤
            ‖(1 + (Real.sin (t / n) : ℂ) * Complex.I) ^ n - 1‖ / Real.sin (t / n) :=
          div_le_div_of_nonneg_right htao hsin_pos.le
        exact h1.trans (h2.trans (h3.trans_le (h4.trans hpush)))

/-- Guarded quotient form of `mul_one_sub_div_two_pi_le_norm_sternGeom_arc`. -/
theorem mul_one_sub_div_two_pi_le_norm_div_arc {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (hw : sternBoundaryArc n t ≠ 1) :
    (n : ℝ) * (1 - t / (2 * Real.pi)) ≤
      ‖(sternBoundaryArc n t ^ n - 1) / (sternBoundaryArc n t - 1)‖ := by
  rw [← sternGeom_eq_div hw]
  exact mul_one_sub_div_two_pi_le_norm_sternGeom_arc hn ht

private lemma norm_pow_sub_one_ge_of_arc (n : ℕ) (t : ℝ) :
    (1 + 8 * Real.sin (t / (2 * n)) ^ 2) ^ ((n : ℝ) / 2) - 1 ≤
      ‖sternBoundaryArc n t ^ n - 1‖ := by
  have hpos : 0 ≤ 1 + 8 * Real.sin (t / (2 * n)) ^ 2 := by positivity
  have hpow : ‖sternBoundaryArc n t‖ ^ n =
      (1 + 8 * Real.sin (t / (2 * n)) ^ 2) ^ ((n : ℝ) / 2) := by
    have hsq := norm_sq_sternBoundaryArc n t
    have hsqrt : ‖sternBoundaryArc n t‖ = Real.sqrt (1 + 8 * Real.sin (t / (2 * n)) ^ 2) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    congr 1; ring
  have htri : ‖sternBoundaryArc n t‖ ^ n - 1 ≤ ‖sternBoundaryArc n t ^ n - 1‖ := by
    have h := norm_sub_norm_le (sternBoundaryArc n t ^ n) (1 : ℂ)
    rw [norm_pow, norm_one] at h
    exact h
  linarith

/-- Trigonometric boundary bound: for $n \ge 4$ and $t \ge 0$,
$\|(w_{n,t})_n\| \ge 2n\sin(t / (2n))$. -/
theorem two_mul_sin_le_norm_sternGeom_arc {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    2 * (n : ℝ) * Real.sin (t / (2 * n)) ≤ ‖sternGeom ℂ (sternBoundaryArc n t) n‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [norm_nonneg]
  rcases le_or_gt (Real.sin (t / (2 * n))) 0 with hsin | hsin
  · have hle : 2 * (n : ℝ) * Real.sin (t / (2 * n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin
    exact hle.trans (norm_nonneg _)
  · have hne1 : sternBoundaryArc n t ≠ 1 := by
      intro h
      have hnorm : ‖sternBoundaryArc n t - 1‖ = 0 := by rw [h, sub_self, norm_zero]
      rw [norm_sternBoundaryArc_sub_one, abs_of_pos hsin] at hnorm
      linarith
    rw [sternGeom_eq_div hne1, norm_div, norm_sternBoundaryArc_sub_one, abs_of_pos hsin]
    have hs : -1 ≤ 8 * Real.sin (t / (2 * n)) ^ 2 := by
      have : 0 ≤ 8 * Real.sin (t / (2 * n)) ^ 2 := by positivity
      linarith
    have hp : 1 ≤ (n : ℝ) / 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hbern := one_add_mul_self_le_rpow_one_add hs hp
    have hnum := norm_pow_sub_one_ge_of_arc n t
    have hge : 4 * (n : ℝ) * Real.sin (t / (2 * n)) ^ 2 ≤ ‖sternBoundaryArc n t ^ n - 1‖ := by
      have hid : (n : ℝ) / 2 * (8 * Real.sin (t / (2 * n)) ^ 2) =
          4 * (n : ℝ) * Real.sin (t / (2 * n)) ^ 2 := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hge
      (mul_nonneg zero_lt_two.le (by have := ht0; exact hsin.le))
    have hid2 : 4 * (n : ℝ) * Real.sin (t / (2 * n)) ^ 2 / (2 * Real.sin (t / (2 * n))) =
        2 * (n : ℝ) * Real.sin (t / (2 * n)) := by
      have := hsin.ne'
      field_simp; ring
    linarith

/-- Guarded quotient form of `two_mul_sin_le_norm_sternGeom_arc`. -/
theorem two_mul_sin_le_norm_div_arc {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (hw : sternBoundaryArc n t ≠ 1) :
    2 * (n : ℝ) * Real.sin (t / (2 * n)) ≤
      ‖(sternBoundaryArc n t ^ n - 1) / (sternBoundaryArc n t - 1)‖ := by
  rw [← sternGeom_eq_div hw]
  exact two_mul_sin_le_norm_sternGeom_arc hn ht

private lemma fifth_order_case_three {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    t + t ^ 3 * (1 / (2 * (3 : ℝ)) - 25 / (24 * (3 : ℝ) ^ 2)) -
        t ^ 5 * (1 / (8 * (3 : ℝ) ^ 3) - 1 / (16 * (3 : ℝ) ^ 4)) ≤
      ‖sternGeom ℂ (sternBoundaryArc 3 t) 3‖ := by
  have hcoef : t + t ^ 3 * (1 / (2 * (3 : ℝ)) - 25 / (24 * (3 : ℝ) ^ 2)) -
      t ^ 5 * (1 / (8 * (3 : ℝ) ^ 3) - 1 / (16 * (3 : ℝ) ^ 4)) =
      t + 11 / 216 * t ^ 3 - 5 / 1296 * t ^ 5 := by ring
  rw [hcoef]
  have hge3 : (3 : ℝ) ≤ ‖sternGeom ℂ (sternBoundaryArc 3 t) 3‖ := by
    have hre : 1 ≤ (sternBoundaryArc 3 t).re := by
      rw [sternBoundaryArc_re]; linarith [Real.cos_le_one (t / 3)]
    have h1 := min_le_norm_sternGeom_one_add_im (n := 3) (by omega) (by omega)
      (sternBoundaryArc 3 t).im
    rw [min_eq_left (by norm_num)] at h1
    exact h1.trans (norm_sternGeom_one_add_im_le (by omega) hre)
  rcases le_or_gt t 2.3 with ht1 | ht1
  · have ht3 : t ^ 3 ≤ (2.3 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht1 3
    have ht5 : 0 ≤ 5 / 1296 * t ^ 5 := mul_nonneg (by norm_num) (pow_nonneg ht.1 5)
    linarith
  · have hbound : t + 11 / 216 * t ^ 3 - 5 / 1296 * t ^ 5 ≤ 3.7 := by
      let q : ℝ → ℝ := fun u ↦ 5 * u ^ 3 + 349 / 10 * u ^ 2 + 233403 / 2000 * u +
        19474549 / 50000
      have hq_pos : 0 ≤ q t := by dsimp [q]; positivity
      have hid : 4795 - (1296 * t + 66 * t ^ 3 - 5 * t ^ 5) =
          (t - 349 / 100) ^ 2 * q t + (4844401 / 4000000 * t + 25480457251 / 500000000) := by
        dsimp [q]; ring
      have hr : 0 ≤ (t - 349 / 100) ^ 2 * q t +
          (4844401 / 4000000 * t + 25480457251 / 500000000) := by
        have h1 : 0 ≤ (t - 349 / 100) ^ 2 * q t := mul_nonneg (sq_nonneg _) hq_pos
        have h2 : 0 ≤ 4844401 / 4000000 * t + 25480457251 / 500000000 := by linarith [ht.1]
        linarith
      linarith
    have hnorm3_sq : ‖sternGeom ℂ (sternBoundaryArc 3 t) 3‖ ^ 2 =
        9 + 24 * (1 - Real.cos (t / 3)) + 28 * (1 - Real.cos (t / 3)) ^ 2 := by
      have heval : sternGeom ℂ (sternBoundaryArc 3 t) 3 =
          1 + sternBoundaryArc 3 t + sternBoundaryArc 3 t ^ 2 := by
        rw [sternGeom_succ, sternGeom_succ, sternGeom_one]
        ring
      rw [heval, Complex.sq_norm, Complex.normSq_apply]
      set c := Real.cos (t / 3)
      set s := Real.sin (t / 3)
      have hre_arc : (sternBoundaryArc 3 t).re = 2 - c := by
        rw [sternBoundaryArc_re]; norm_num; rfl
      have him_arc : (sternBoundaryArc 3 t).im = s := by
        rw [sternBoundaryArc_im]; norm_num; rfl
      have hre : (1 + sternBoundaryArc 3 t + sternBoundaryArc 3 t ^ 2).re =
          6 - 5 * c + 2 * c ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (t / 3)
        simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, hre_arc, him_arc]
        nlinarith
      have him : (1 + sternBoundaryArc 3 t + sternBoundaryArc 3 t ^ 2).im = (5 - 2 * c) * s := by
        simp only [Complex.add_im, Complex.one_im, zero_add, sq, Complex.mul_im, hre_arc, him_arc]
        ring
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq (t / 3)
      have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
      calc (6 - 5 * c + 2 * c ^ 2) * (6 - 5 * c + 2 * c ^ 2) +
            ((5 - 2 * c) * s) * ((5 - 2 * c) * s)
          = (6 - 5 * c + 2 * c ^ 2) ^ 2 + (5 - 2 * c) ^ 2 * s ^ 2 := by ring
        _ = (6 - 5 * c + 2 * c ^ 2) ^ 2 + (5 - 2 * c) ^ 2 * (1 - c ^ 2) := by rw [hs2]
        _ = 9 + 24 * (1 - c) + 28 * (1 - c) ^ 2 := by ring
    have hcos_sub : 2 * Real.sin (t / 6) ^ 2 = 1 - Real.cos (t / 3) := by
      have h2 : t / 3 = 2 * (t / 6) := by ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (t / 6)]
    have hsin_lb : 0.37 ≤ Real.sin (t / 6) := by
      have hmono : Real.sin (2.3 / 6) ≤ Real.sin (t / 6) := by
        apply Real.strictMonoOn_sin.monotoneOn
        · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        · exact ⟨by linarith [Real.pi_pos], by linarith [ht.2]⟩
        · linarith
      have hcube := Real.sin_ge_sub_cube (x := 2.3 / 6) (by norm_num)
      linarith
    have hsq_ge : (3.7 : ℝ) ^ 2 ≤ ‖sternGeom ℂ (sternBoundaryArc 3 t) 3‖ ^ 2 := by
      rw [hnorm3_sq, ← hcos_sub]
      have h1 : (0.37 : ℝ) ^ 2 ≤ Real.sin (t / 6) ^ 2 := pow_le_pow_left₀ (by norm_num) hsin_lb 2
      have h2 : 0 ≤ 28 * (2 * Real.sin (t / 6) ^ 2) ^ 2 := by positivity
      linarith
    exact hbound.trans (le_of_sq_le_sq hsq_ge (norm_nonneg _))

/-- Fifth-order Taylor boundary bound along $\partial\mathcal{B}$: for all $n \ge 1$ and
$t \in [0, 2\pi]$,
$\|(w_{n,t})_n\| \ge t + t^3(\frac{1}{2n} - \frac{25}{24n^2}) -
t^5(\frac{1}{8n^3} - \frac{1}{16n^4})$. -/
theorem fifth_order_le_norm_sternGeom_arc {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    t + t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
        t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) ≤
      ‖sternGeom ℂ (sternBoundaryArc n t) n‖ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [norm_nonneg]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, mul_one, one_pow, sternGeom_one, norm_one]
    have h5 : 0 ≤ t ^ 5 * (1 / 8 - 1 / 16 : ℝ) := mul_nonneg (pow_nonneg ht.1 5) (by norm_num)
    have hpoly : 13 * t ^ 3 - 24 * t + 24 =
        13 * t * (t - 1) ^ 2 + (26 * t ^ 2 - 37 * t + 24) := by ring
    have hq : 0 ≤ 26 * t ^ 2 - 37 * t + 24 := by
      have hsq : 0 ≤ (52 * t - 37) ^ 2 := sq_nonneg _
      nlinarith
    have h13 : 0 ≤ 13 * t ^ 3 - 24 * t + 24 := by nlinarith [sq_nonneg (t - 1)]
    linarith
  · by_cases hn3 : n = 3
    · subst hn3
      exact fifth_order_case_three ht
    · have hn_ge : n = 2 ∨ 4 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn2_le : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      set u : ℝ := t / (2 * n)
      have hu_pos : 0 < u := div_pos ht_pos (by positivity)
      have hu_le : u ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [ht.2, Real.pi_pos]
      have hu_lt : u < Real.pi := by linarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt
      have hne1 : sternBoundaryArc n t ≠ 1 := by
        intro h
        have hnorm : ‖sternBoundaryArc n t - 1‖ = 0 := by rw [h, sub_self, norm_zero]
        rw [norm_sternBoundaryArc_sub_one, abs_of_pos hsin_pos] at hnorm
        linarith
      rw [sternGeom_eq_div hne1, norm_div, norm_sternBoundaryArc_sub_one, abs_of_pos hsin_pos]
      have hnum := norm_pow_sub_one_ge_of_arc n t
      have hrpow : 1 + 4 * (n : ℝ) * Real.sin u ^ 2 +
          8 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 4 ≤
          (1 + 8 * Real.sin u ^ 2) ^ ((n : ℝ) / 2) := by
        rcases hn_ge with rfl | hn4
        · norm_num
        · have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
          have hbern := one_add_mul_add_quadratic_le_rpow
            (x := 8 * Real.sin u ^ 2) (r := (n : ℝ) / 2) (by positivity) (by linarith)
          have hid1 : 1 + (n : ℝ) / 2 * (8 * Real.sin u ^ 2) +
              (n : ℝ) / 2 * ((n : ℝ) / 2 - 1) / 2 * (8 * Real.sin u ^ 2) ^ 2 =
              1 + 4 * (n : ℝ) * Real.sin u ^ 2 +
                8 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 4 := by ring
          linarith
      have hdiv_step : 2 * (n : ℝ) * Real.sin u +
          4 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 3 ≤
          ‖sternBoundaryArc n t ^ n - 1‖ / (2 * Real.sin u) := by
        have h1 : 4 * (n : ℝ) * Real.sin u ^ 2 +
            8 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 4 ≤ ‖sternBoundaryArc n t ^ n - 1‖ := by
          linarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.sin u)
        have hid : (4 * (n : ℝ) * Real.sin u ^ 2 +
            8 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 4) / (2 * Real.sin u) =
            2 * (n : ℝ) * Real.sin u + 4 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 3 := by
          have := hsin_pos.ne'
          field_simp; ring
        linarith
      have hsin_cube := Real.sin_ge_sub_cube hu_pos.le
      have hu_lb_nn : 0 ≤ u - u ^ 3 / 6 := by
        have hu_le2 : u ^ 2 ≤ 6 := by
          have hu_2 : u ≤ 2 := hu_le.trans (by linarith [Real.pi_lt_four])
          nlinarith
        nlinarith
      have hterm1 : 2 * (n : ℝ) * (u - u ^ 3 / 6) ≤ 2 * (n : ℝ) * Real.sin u :=
        mul_le_mul_of_nonneg_left hsin_cube (by positivity)
      have hterm2 : 4 * (n : ℝ) * ((n : ℝ) - 2) * (u - u ^ 3 / 6) ^ 3 ≤
          4 * (n : ℝ) * ((n : ℝ) - 2) * Real.sin u ^ 3 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_lb_nn hsin_cube 3) ?_
        have : 0 ≤ (n : ℝ) - 2 := by linarith
        positivity
      have hbern3 : 1 - t ^ 2 / (8 * (n : ℝ) ^ 2) ≤ (1 - t ^ 2 / (24 * (n : ℝ) ^ 2)) ^ 3 := by
        have ha : -2 ≤ -(t ^ 2 / (24 * (n : ℝ) ^ 2)) := by
          have ht_sq : t ^ 2 ≤ 8 ^ 2 :=
            pow_le_pow_left₀ ht.1 (ht.2.trans (by linarith [Real.pi_lt_four])) 2
          have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
          nlinarith
        have hb := one_add_mul_le_pow ha 3
        have hid1 : 1 + (3 : ℕ) * -(t ^ 2 / (24 * (n : ℝ) ^ 2)) =
            1 - t ^ 2 / (8 * (n : ℝ) ^ 2) := by norm_num; ring
        have hid2 : 1 + -(t ^ 2 / (24 * (n : ℝ) ^ 2)) = 1 - t ^ 2 / (24 * (n : ℝ) ^ 2) := by ring
        rwa [hid1, hid2] at hb
      have hpoly1 : 2 * (n : ℝ) * (u - u ^ 3 / 6) +
          4 * (n : ℝ) * ((n : ℝ) - 2) * (u - u ^ 3 / 6) ^ 3 =
          t - t ^ 3 / (24 * (n : ℝ) ^ 2) +
            ((n : ℝ) - 2) * t ^ 3 / (2 * (n : ℝ) ^ 2) * (1 - t ^ 2 / (24 * (n : ℝ) ^ 2)) ^ 3 := by
        dsimp [u]
        have := hn_pos.ne'
        field_simp; ring
      have hpoly2 :
          t + t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
              t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) ≤
            t - t ^ 3 / (24 * (n : ℝ) ^ 2) +
              ((n : ℝ) - 2) * t ^ 3 / (2 * (n : ℝ) ^ 2) * (1 - t ^ 2 / (8 * (n : ℝ) ^ 2)) := by
        have hid :
            t - t ^ 3 / (24 * (n : ℝ) ^ 2) +
                ((n : ℝ) - 2) * t ^ 3 / (2 * (n : ℝ) ^ 2) * (1 - t ^ 2 / (8 * (n : ℝ) ^ 2)) -
              (t + t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
                t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4))) =
              t ^ 5 * (1 / (16 * (n : ℝ) ^ 3) + 1 / (16 * (n : ℝ) ^ 4)) := by
          have := hn_pos.ne'
          field_simp; ring
        have hnn : 0 ≤ t ^ 5 * (1 / (16 * (n : ℝ) ^ 3) + 1 / (16 * (n : ℝ) ^ 4)) := by positivity
        linarith
      have hmul_nn : 0 ≤ ((n : ℝ) - 2) * t ^ 3 / (2 * (n : ℝ) ^ 2) := by
        have : 0 ≤ (n : ℝ) - 2 := by linarith
        positivity
      have hlast : t - t ^ 3 / (24 * (n : ℝ) ^ 2) +
          ((n : ℝ) - 2) * t ^ 3 / (2 * (n : ℝ) ^ 2) * (1 - t ^ 2 / (8 * (n : ℝ) ^ 2)) ≤
          2 * (n : ℝ) * (u - u ^ 3 / 6) +
            4 * (n : ℝ) * ((n : ℝ) - 2) * (u - u ^ 3 / 6) ^ 3 := by
        rw [hpoly1]
        have := mul_le_mul_of_nonneg_left hbern3 hmul_nn
        linarith
      linarith

/-- Guarded quotient form of `fifth_order_le_norm_sternGeom_arc`. -/
theorem fifth_order_le_norm_div_arc {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hw : sternBoundaryArc n t ≠ 1) :
    t + t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
        t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) ≤
      ‖(sternBoundaryArc n t ^ n - 1) / (sternBoundaryArc n t - 1)‖ := by
  rw [← sternGeom_eq_div hw]
  exact fifth_order_le_norm_sternGeom_arc hn ht

end ArcBounds

/-! ### 3. Minimum of $|(z)_n|$ on $\mathcal{B}$ and the $2\pi$ conjecture -/

section MinGeomSeries

private lemma sternPolyP_ge_of_mem_Icc {x a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / 15)
    (hxa : a ≤ x) (hxb : x ≤ b)
    (hlb : 11 / 2 ≤ 3.14 * (2 - 11 * b) + 3.14 ^ 3 * (2 - 11 * b) ^ 3 * (a / 2 - 11 / 8 * a ^ 2)) :
    11 / 2 ≤ Real.pi * (2 - 11 * x) +
      Real.pi ^ 3 * (2 - 11 * x) ^ 3 * (x / 2 - 11 / 8 * x ^ 2) := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have h2_11b : 0 ≤ 2 - 11 * b := by linarith
  have h2_11x : 2 - 11 * b ≤ 2 - 11 * x := by linarith
  have ha_sq : a / 2 - 11 / 8 * a ^ 2 ≤ x / 2 - 11 / 8 * x ^ 2 := by
    have hid : (x / 2 - 11 / 8 * x ^ 2) - (a / 2 - 11 / 8 * a ^ 2) =
        (x - a) * (4 - 11 * (x + a)) / 8 := by ring
    have hx_le : x + a ≤ 2 / 15 := by linarith
    have hprod : 0 ≤ (x - a) * (4 - 11 * (x + a)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have ha_nn : 0 ≤ a / 2 - 11 / 8 * a ^ 2 := by
    have : 11 / 8 * a ≤ 1 / 2 := by linarith
    nlinarith
  have h1 : 3.14 * (2 - 11 * b) ≤ Real.pi * (2 - 11 * x) := by nlinarith
  have hpow3 : (2 - 11 * b) ^ 3 ≤ (2 - 11 * x) ^ 3 := pow_le_pow_left₀ h2_11b h2_11x 3
  have hpi3 : (3.14 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) hpi.le 3
  have h2_11x_nn : 0 ≤ 2 - 11 * x := h2_11b.trans h2_11x
  have h2 : 3.14 ^ 3 * (2 - 11 * b) ^ 3 * (a / 2 - 11 / 8 * a ^ 2) ≤
      Real.pi ^ 3 * (2 - 11 * x) ^ 3 * (x / 2 - 11 / 8 * x ^ 2) := by
    have hmul1 : (3.14 : ℝ) ^ 3 * (2 - 11 * b) ^ 3 ≤ Real.pi ^ 3 * (2 - 11 * x) ^ 3 :=
      mul_le_mul hpi3 hpow3 (by positivity) (by positivity)
    exact mul_le_mul hmul1 ha_sq ha_nn
      (mul_nonneg (pow_nonneg Real.pi_pos.le 3) (pow_nonneg h2_11x_nn 3))
  linarith

private lemma eleven_halves_le_norm_sternGeom_arc {n : ℕ} (hn : 15 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (n * Real.pi)) :
    11 / 2 ≤ ‖sternGeom ℂ (sternBoundaryArc n t) n‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt (2 * Real.pi) t with hpi2 | hpi2
  · have hprop6 := two_mul_sin_le_norm_sternGeom_arc (n := n) (by omega) ht.1
    have hmono : Real.sin (Real.pi / n) ≤ Real.sin (t / (2 * n)) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / n by positivity], ?_⟩
        rw [div_le_div_iff₀ hn_pos zero_lt_two]
        nlinarith [Real.pi_pos]
      · refine ⟨by linarith [Real.pi_pos, div_nonneg ht.1 (by positivity : (0 : ℝ) ≤ 2 * n)], ?_⟩
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [ht.2]
      · rw [div_le_div_iff₀ hn_pos (by positivity)]
        nlinarith
    have hsin_cube := Real.sin_ge_sub_cube (x := Real.pi / n) (by positivity)
    have h1 : 2 * (n : ℝ) * (Real.pi / n - (Real.pi / n) ^ 3 / 6) ≤
        2 * (n : ℝ) * Real.sin (t / (2 * n)) := by
      gcongr
      exact hsin_cube.trans hmono
    have hid : 2 * (n : ℝ) * (Real.pi / n - (Real.pi / n) ^ 3 / 6) =
        2 * Real.pi - Real.pi ^ 3 / (3 * (n : ℝ) ^ 2) := by
      have := hn_pos.ne'
      field_simp; ring
    have hpi3 : Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3
    have hn2 : (15 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hdiv : Real.pi ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 4 ^ 3 / (3 * 15 ^ 2) :=
      div_le_div₀ (by positivity) hpi3 (by positivity) (by linarith)
    have hgt : 11 / 2 ≤ 2 * Real.pi - Real.pi ^ 3 / (3 * (n : ℝ) ^ 2) := by
      linarith [Real.pi_gt_three]
    linarith
  · set M : ℝ := Real.pi * (2 - 11 / (n : ℝ))
    have hM_pos : 0 < M := mul_pos Real.pi_pos (by
      have : 11 / (n : ℝ) < 2 := by rw [div_lt_iff₀ hn_pos]; linarith
      linarith)
    rcases le_or_gt t M with htM | htM
    · have hprop5 := mul_one_sub_div_two_pi_le_norm_sternGeom_arc (n := n) (by omega) ht.1
      have h1 : (11 / 2 : ℝ) ≤ (n : ℝ) * (1 - t / (2 * Real.pi)) := by
        have ht_div : t / (2 * Real.pi) ≤ M / (2 * Real.pi) :=
          div_le_div_of_nonneg_right htM (by positivity)
        have hM_div : 1 - M / (2 * Real.pi) = 11 / (2 * (n : ℝ)) := by
          dsimp [M]
          have := Real.pi_ne_zero
          have := hn_pos.ne'
          field_simp; ring
        have hmul := mul_le_mul_of_nonneg_left (show 1 - M / (2 * Real.pi) ≤ 1 - t / (2 * Real.pi)
          by linarith) hn_pos.le
        have hid : (n : ℝ) * (1 - M / (2 * Real.pi)) = 11 / 2 := by
          rw [hM_div]
          have := hn_pos.ne'
          field_simp
        linarith
      exact h1.trans hprop5
    · have hprop7 := fifth_order_le_norm_sternGeom_arc (n := n) (by omega) ⟨ht.1, hpi2.le⟩
      have ht5_ub : t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) ≤
          t ^ 3 / (3 * (n : ℝ) ^ 2) := by
        have hid : t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) =
            t ^ 3 / (n : ℝ) ^ 2 * (t ^ 2 * (1 / (8 * (n : ℝ)) - 1 / (16 * (n : ℝ) ^ 2))) := by
          have := hn_pos.ne'
          field_simp
        rw [hid]
        have hpi_sq : t ^ 2 ≤ (2 * 3.15) ^ 2 :=
          pow_le_pow_left₀ ht.1 (hpi2.le.trans (by linarith [Real.pi_lt_d2])) 2
        have hcoef : 1 / (8 * (n : ℝ)) - 1 / (16 * (n : ℝ) ^ 2) ≤ 1 / (8 * 15) := by
          have h1 : 1 / (8 * (n : ℝ)) ≤ 1 / (8 * 15 : ℝ) := by gcongr
          have h2 : 0 ≤ 1 / (16 * (n : ℝ) ^ 2) := by positivity
          linarith
        have hcoef_nn : 0 ≤ 1 / (8 * (n : ℝ)) - 1 / (16 * (n : ℝ) ^ 2) := by
          rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hprod : t ^ 2 * (1 / (8 * (n : ℝ)) - 1 / (16 * (n : ℝ) ^ 2)) ≤ 1 / 3 := by
          have := mul_le_mul hpi_sq hcoef hcoef_nn (by positivity)
          linarith
        have ht3_nn : 0 ≤ t ^ 3 / (n : ℝ) ^ 2 := div_nonneg (pow_nonneg ht.1 3) (sq_nonneg _)
        have hres := mul_le_mul_of_nonneg_left hprod ht3_nn
        linarith [show t ^ 3 / (n : ℝ) ^ 2 * (1 / 3 : ℝ) = t ^ 3 / (3 * (n : ℝ) ^ 2) by ring]
      have h13 : t + t ^ 3 * (1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2)) ≤
          t + t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
            t ^ 5 * (1 / (8 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)) := by
        have hid : t ^ 3 * (1 / (2 * (n : ℝ)) - 25 / (24 * (n : ℝ) ^ 2)) -
            t ^ 3 / (3 * (n : ℝ) ^ 2) =
            t ^ 3 * (1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2)) := by
          have := hn_pos.ne'
          field_simp; ring
        linarith
      have hcoef3_pos : 0 ≤ 1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hM3 : M + M ^ 3 * (1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2)) ≤
          t + t ^ 3 * (1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2)) := by
        have hpow : M ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hM_pos.le htM.le 3
        nlinarith
      set x : ℝ := 1 / (n : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx15 : x ≤ 1 / 15 := by
        dsimp [x]
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
      have hP : Real.pi * (2 - 11 * x) +
          Real.pi ^ 3 * (2 - 11 * x) ^ 3 * (x / 2 - 11 / 8 * x ^ 2) =
          M + M ^ 3 * (1 / (2 * (n : ℝ)) - 11 / (8 * (n : ℝ) ^ 2)) := by
        dsimp [M, x]
        have := hn_pos.ne'
        field_simp
      have hP_ge : 11 / 2 ≤ Real.pi * (2 - 11 * x) +
          Real.pi ^ 3 * (2 - 11 * x) ^ 3 * (x / 2 - 11 / 8 * x ^ 2) := by
        rcases le_or_gt x (1 / 50) with h1 | h1
        · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) hx0 h1 (by norm_num)
        · rcases le_or_gt x (1 / 28) with h2 | h2
          · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) h1.le h2 (by norm_num)
          · rcases le_or_gt x (1 / 19) with h3 | h3
            · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) h2.le h3 (by norm_num)
            · rcases le_or_gt x (1 / 17) with h4 | h4
              · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) h3.le h4 (by norm_num)
              · rcases le_or_gt x (1 / 16) with h5 | h5
                · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) h4.le h5 (by norm_num)
                · exact sternPolyP_ge_of_mem_Icc (by norm_num) (by norm_num) h5.le hx15
                    (by norm_num)
      linarith

/-- Uniform lower bound on the Stern disk $\mathcal{B} = \overline{B}_1[2]$: for every $n \ge 1$
and $z \in \mathcal{B}$, $\|(z)_n\| \ge \min(n, 11/2)$. -/
theorem min_le_norm_sternGeom_of_mem_sternDisk {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ sternDisk) : min (n : ℝ) (11 / 2) ≤ ‖sternGeom ℂ z n‖ := by
  rcases le_or_gt n 14 with hn14 | hn15
  · have hre : 1 ≤ z.re := one_le_re_of_mem_sternDisk hz
    exact (min_le_norm_sternGeom_one_add_im hn hn14 z.im).trans
      (norm_sternGeom_one_add_im_le hn hre)
  · have hn15' : (15 : ℝ) ≤ n := by exact_mod_cast hn15
    rw [min_eq_right (by linarith)]
    have hz_cl : z ∈ closure (Metric.ball (2 : ℂ) 1) := by
      rw [closure_ball (2 : ℂ) one_ne_zero]
      exact mem_sternDisk_iff_closedBall.mp hz
    have hdiff : DiffContOnCl ℂ (fun w : ℂ ↦ (sternGeom ℂ w n)⁻¹) (Metric.ball (2 : ℂ) 1) := by
      have hg : Differentiable ℂ (fun w : ℂ ↦ sternGeom ℂ w n) := by
        have heq : (fun w : ℂ ↦ sternGeom ℂ w n) =
            fun w : ℂ ↦ Polynomial.eval w (sternGeomPoly ℂ n) := by
          ext w; exact (eval_sternGeomPoly w n).symm
        rw [heq]
        exact (sternGeomPoly ℂ n).differentiable
      refine hg.diffContOnCl.inv fun w hw ↦ ?_
      rw [closure_ball (2 : ℂ) one_ne_zero] at hw
      exact sternGeom_ne_zero_of_one_le_re
        (one_le_re_of_mem_sternDisk (mem_sternDisk_iff_closedBall.mpr hw)) hn
    have hfrontier : ∀ w ∈ frontier (Metric.ball (2 : ℂ) 1),
        ‖(sternGeom ℂ w n)⁻¹‖ ≤ 2 / 11 := by
      intro w hw
      rw [frontier_ball (2 : ℂ) one_ne_zero] at hw
      have hnorm : 11 / 2 ≤ ‖sternGeom ℂ w n‖ := by
        wlog him : 0 ≤ w.im generalizing w
        · have hconj : starRingEnd ℂ w ∈ Metric.sphere (2 : ℂ) 1 := by
            rw [Metric.mem_sphere, dist_eq_norm] at hw ⊢
            have hmap : starRingEnd ℂ w - 2 = starRingEnd ℂ (w - 2) := by
              rw [map_sub, map_ofNat]
            rwa [hmap, Complex.norm_conj]
          have h := this (starRingEnd ℂ w) hconj (by simpa using le_of_not_ge him)
          rw [← star_sternGeom] at h
          simpa only [Complex.norm_conj] using h
        obtain ⟨t, ht, rfl⟩ := exists_sternBoundaryArc_of_mem_sphere hn hw him
        exact eleven_halves_le_norm_sternGeom_arc hn15 ht
      rw [norm_inv]
      have hpos : (0 : ℝ) < ‖sternGeom ℂ w n‖ := by linarith
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff hfrontier hz_cl
    rw [norm_inv] at hmax
    have hpos : 0 < ‖sternGeom ℂ z n‖ :=
      norm_pos_iff.mpr (sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hz) hn)
    rw [inv_le_iff_one_le_mul₀ hpos] at hmax
    linarith

/-- Conjecture strengthening the lower bound on the Stern disk $\mathcal{B}$ from $11/2$ to
$2\pi$: for all $n \ge 1$ and $z \in \mathcal{B}$, $\|(z)_n\| \ge \min(n, 2\pi)$. -/
def GeomSeriesTwoPiConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ z ∈ sternDisk, min (n : ℝ) (2 * Real.pi) ≤ ‖sternGeom ℂ z n‖

theorem geomSeriesTwoPiConjecture_def :
    GeomSeriesTwoPiConjecture =
      ∀ n : ℕ, 1 ≤ n → ∀ z ∈ sternDisk, min (n : ℝ) (2 * Real.pi) ≤ ‖sternGeom ℂ z n‖ := rfl

@[simp]
theorem geomSeriesTwoPiConjecture_iff :
    GeomSeriesTwoPiConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∀ z ∈ sternDisk, min (n : ℝ) (2 * Real.pi) ≤ ‖sternGeom ℂ z n‖ := Iff.rfl

end MinGeomSeries

/-! ### 4. Small-index disk bounds for $n = 5$ and $n = 6$ -/

section SmallCases

private lemma div_sternGeom_diffContOnCl (n : ℕ) (hn : 1 ≤ n) :
    DiffContOnCl ℂ (fun w : ℂ ↦ w / sternGeom ℂ w n) (Metric.ball (2 : ℂ) 1) := by
  have hg : Differentiable ℂ (fun w : ℂ ↦ sternGeom ℂ w n) := by
    have heq : (fun w : ℂ ↦ sternGeom ℂ w n) =
        fun w : ℂ ↦ Polynomial.eval w (sternGeomPoly ℂ n) := by
      ext w; exact (eval_sternGeomPoly w n).symm
    rw [heq]
    exact (sternGeomPoly ℂ n).differentiable
  have hinv : DiffContOnCl ℂ (fun w : ℂ ↦ (sternGeom ℂ w n)⁻¹) (Metric.ball (2 : ℂ) 1) := by
    refine hg.diffContOnCl.inv fun w hw ↦ ?_
    rw [closure_ball (2 : ℂ) one_ne_zero] at hw
    exact sternGeom_ne_zero_of_one_le_re
      (one_le_re_of_mem_sternDisk (mem_sternDisk_iff_closedBall.mpr hw)) hn
  simpa [div_eq_mul_inv] using differentiable_id.diffContOnCl.smul hinv

private lemma re_pow_five (w : ℂ) :
    (w ^ 5).re = w.re ^ 5 - 10 * w.re ^ 3 * w.im ^ 2 + 5 * w.re * w.im ^ 4 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring

private lemma re_pow_six (w : ℂ) :
    (w ^ 6).re =
      w.re ^ 6 - 15 * w.re ^ 4 * w.im ^ 2 + 15 * w.re ^ 2 * w.im ^ 4 - w.im ^ 6 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring

/-- Lower bound for $n = 5$ on the Stern disk: $5\|z\| \le \|(z)_5\|$ for every
$z \in \mathcal{B}$. -/
theorem five_mul_norm_le_norm_sternGeom_five {z : ℂ} (hz : z ∈ sternDisk) :
    5 * ‖z‖ ≤ ‖sternGeom ℂ z 5‖ := by
  have hz_cl : z ∈ closure (Metric.ball (2 : ℂ) 1) := by
    rw [closure_ball (2 : ℂ) one_ne_zero]
    exact mem_sternDisk_iff_closedBall.mp hz
  have hfrontier : ∀ w ∈ frontier (Metric.ball (2 : ℂ) 1),
      ‖w / sternGeom ℂ w 5‖ ≤ 1 / 5 := by
    intro w hw
    rw [frontier_ball (2 : ℂ) one_ne_zero] at hw
    have hw_disk : w ∈ sternDisk :=
      mem_sternDisk_iff_closedBall.mpr (Metric.mem_sphere.mp hw).le
    by_cases hw1 : w = 1
    · subst hw1; norm_num
    · rw [sternGeom_eq_div hw1, div_div_eq_mul_div, norm_div]
      have hne0 : w ^ 5 - 1 ≠ 0 := by
        intro h
        have h0 : sternGeom ℂ w 5 = 0 := by rw [sternGeom_eq_div hw1, h, zero_div]
        exact sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hw_disk) (by omega) h0
      have hden_pos : 0 < ‖w ^ 5 - 1‖ := norm_pos_iff.mpr hne0
      rw [div_le_iff₀ hden_pos]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_mul, mul_pow, mul_pow]
      set a : ℝ := w.re
      set b : ℝ := w.im
      set r2 : ℝ := a ^ 2 + b ^ 2
      have hw_norm2 : ‖w‖ ^ 2 = r2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [a, b, r2]; ring
      have hr2_ge1 : 1 ≤ r2 := by
        rw [← hw_norm2]; exact one_le_pow₀ (one_le_norm_of_mem_sternDisk hw_disk)
      have ha_eq : 4 * a = r2 + 3 := by
        have hs := Metric.mem_sphere.mp hw
        rw [dist_eq_norm] at hs
        have hsq : ‖w - 2‖ ^ 2 = 1 := by rw [hs]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat,
          sub_zero] at hsq
        dsimp [a, b, r2] at *; nlinarith
      have hb2_eq : b ^ 2 = r2 - a ^ 2 := by dsimp [r2]; ring
      have hw5_re : (w ^ 5).re = 16 * a ^ 5 - 20 * a ^ 3 * r2 + 5 * a * r2 ^ 2 := by
        rw [re_pow_five w]; change a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 = _
        rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2_eq]; ring
      have hnorm5 :
          ‖w ^ 5 - 1‖ ^ 2 = r2 ^ 5 - 2 * (16 * a ^ 5 - 20 * a ^ 3 * r2 + 5 * a * r2 ^ 2) + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hsq5 : (w ^ 5).re ^ 2 + (w ^ 5).im ^ 2 = r2 ^ 5 := by
          have h := Complex.sq_norm (w ^ 5)
          rw [Complex.normSq_apply, norm_pow, ← pow_mul, mul_comm 5 2, pow_mul, hw_norm2] at h
          linarith [show (w ^ 5).re * (w ^ 5).re + (w ^ 5).im * (w ^ 5).im =
            (w ^ 5).re ^ 2 + (w ^ 5).im ^ 2 by ring]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      have hnorm_sub : ‖w - 1‖ ^ 2 = r2 - 2 * a + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        dsimp [a, b, r2]; nlinarith
      have hid : ‖w ^ 5 - 1‖ ^ 2 - 25 * (‖w‖ ^ 2 * ‖w - 1‖ ^ 2) =
          ((r2 - 1) ^ 3 * (31 * r2 ^ 2 + 98 * r2 + 211)) / 32 := by
        rw [hw_norm2, hnorm_sub, hnorm5, show a = (r2 + 3) / 4 by linarith]; ring
      have hnonneg : 0 ≤ ((r2 - 1) ^ 3 * (31 * r2 ^ 2 + 98 * r2 + 211)) / 32 :=
        div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr2_ge1) 3) (by positivity))
          (by norm_num)
      linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball (div_sternGeom_diffContOnCl 5 (by omega)) hfrontier hz_cl
  rw [norm_div] at hmax
  have hpos : 0 < ‖sternGeom ℂ z 5‖ :=
    norm_pos_iff.mpr (sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hz) (by omega))
  rw [div_le_iff₀ hpos] at hmax
  linarith

/-- Lower bound for $n = 6$ on the Stern disk: $6\|z\| \le \|(z)_6\|$ for every
$z \in \mathcal{B}$. -/
theorem six_mul_norm_le_norm_sternGeom_six {z : ℂ} (hz : z ∈ sternDisk) :
    6 * ‖z‖ ≤ ‖sternGeom ℂ z 6‖ := by
  have hz_cl : z ∈ closure (Metric.ball (2 : ℂ) 1) := by
    rw [closure_ball (2 : ℂ) one_ne_zero]
    exact mem_sternDisk_iff_closedBall.mp hz
  have hfrontier : ∀ w ∈ frontier (Metric.ball (2 : ℂ) 1),
      ‖w / sternGeom ℂ w 6‖ ≤ 1 / 6 := by
    intro w hw
    rw [frontier_ball (2 : ℂ) one_ne_zero] at hw
    have hw_disk : w ∈ sternDisk :=
      mem_sternDisk_iff_closedBall.mpr (Metric.mem_sphere.mp hw).le
    by_cases hw1 : w = 1
    · subst hw1; norm_num
    · rw [sternGeom_eq_div hw1, div_div_eq_mul_div, norm_div]
      have hne0 : w ^ 6 - 1 ≠ 0 := by
        intro h
        have h0 : sternGeom ℂ w 6 = 0 := by rw [sternGeom_eq_div hw1, h, zero_div]
        exact sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hw_disk) (by omega) h0
      have hden_pos : 0 < ‖w ^ 6 - 1‖ := norm_pos_iff.mpr hne0
      rw [div_le_iff₀ hden_pos]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_mul, mul_pow, mul_pow]
      set a : ℝ := w.re
      set b : ℝ := w.im
      set r2 : ℝ := a ^ 2 + b ^ 2
      have hw_norm2 : ‖w‖ ^ 2 = r2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [a, b, r2]; ring
      have hr2_ge1 : 1 ≤ r2 := by
        rw [← hw_norm2]; exact one_le_pow₀ (one_le_norm_of_mem_sternDisk hw_disk)
      have ha_eq : 4 * a = r2 + 3 := by
        have hs := Metric.mem_sphere.mp hw
        rw [dist_eq_norm] at hs
        have hsq : ‖w - 2‖ ^ 2 = 1 := by rw [hs]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat,
          sub_zero] at hsq
        dsimp [a, b, r2] at *; nlinarith
      have hb2_eq : b ^ 2 = r2 - a ^ 2 := by dsimp [r2]; ring
      have hw6_re : (w ^ 6).re = 32 * a ^ 6 - 48 * a ^ 4 * r2 + 18 * a ^ 2 * r2 ^ 2 - r2 ^ 3 := by
        rw [re_pow_six w]
        change a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6 = _
        rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, show b ^ 6 = (b ^ 2) ^ 3 by ring, hb2_eq]; ring
      have hnorm6 : ‖w ^ 6 - 1‖ ^ 2 =
          r2 ^ 6 - 2 * (32 * a ^ 6 - 48 * a ^ 4 * r2 + 18 * a ^ 2 * r2 ^ 2 - r2 ^ 3) + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hsq6 : (w ^ 6).re ^ 2 + (w ^ 6).im ^ 2 = r2 ^ 6 := by
          have h := Complex.sq_norm (w ^ 6)
          rw [Complex.normSq_apply, norm_pow, ← pow_mul, mul_comm 6 2, pow_mul, hw_norm2] at h
          linarith [show (w ^ 6).re * (w ^ 6).re + (w ^ 6).im * (w ^ 6).im =
            (w ^ 6).re ^ 2 + (w ^ 6).im ^ 2 by ring]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      have hnorm_sub : ‖w - 1‖ ^ 2 = r2 - 2 * a + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        dsimp [a, b, r2]; nlinarith
      have hid : ‖w ^ 6 - 1‖ ^ 2 - 36 * (‖w‖ ^ 2 * ‖w - 1‖ ^ 2) =
          ((r2 - 1) ^ 2 * (63 * r2 ^ 4 + 132 * r2 ^ 3 + 210 * r2 ^ 2 + 308 * r2 - 665)) / 64 := by
        rw [hw_norm2, hnorm_sub, hnorm6, show a = (r2 + 3) / 4 by linarith]; ring
      have hpoly_nonneg : 0 ≤ 63 * r2 ^ 4 + 132 * r2 ^ 3 + 210 * r2 ^ 2 + 308 * r2 - 665 := by
        have hr2_sq : 1 ≤ r2 ^ 2 := one_le_pow₀ hr2_ge1
        have hr2_cube : 1 ≤ r2 ^ 3 := one_le_pow₀ hr2_ge1
        have hr2_4 : 1 ≤ r2 ^ 4 := one_le_pow₀ hr2_ge1
        linarith
      have hnonneg :
          0 ≤ ((r2 - 1) ^ 2 * (63 * r2 ^ 4 + 132 * r2 ^ 3 + 210 * r2 ^ 2 + 308 * r2 - 665)) /
            64 :=
        div_nonneg (mul_nonneg (sq_nonneg _) hpoly_nonneg) (by norm_num)
      linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball (div_sternGeom_diffContOnCl 6 (by omega)) hfrontier hz_cl
  rw [norm_div] at hmax
  have hpos : 0 < ‖sternGeom ℂ z 6‖ :=
    norm_pos_iff.mpr (sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hz) (by omega))
  rw [div_le_iff₀ hpos] at hmax
  linarith

end SmallCases

end Papers.arxiv_2511_03847
