module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2507_11879.SphericalSegmentAsymptotics

/-!
# Complete Integration-by-Parts Proof of Lemma 1 (`\label{lemma:a(t)}`)

This module completes the formal proof of Lemma 1 (`\label{lemma:a(t)}`, `RGGHD.tex`,
lines 316–506) from Section 3.1 of Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii
in Random Geometric Graphs over Higher-dimensional Regions* (`arXiv:2507.11879v1`):

- `poissonTailSum k x`: the incomplete Gamma / Poisson tail sum
  $e^{-x} \sum_{i=0}^k \frac{x^i}{i!}$ appearing in the integration-by-parts antiderivative
  (`RGGHD.tex`, lines 383–385).
- `integral_sphericalSegment_ibp`: the integration-by-parts decomposition (`RGGHD.tex`,
  lines 381–386)
  $$n \int_0^{r/2} \frac{f(t)^k e^{-f(t)}}{k!} \, \mathrm{d}t =
    -\left.\frac{1}{a'(t)} e^{-f(t)} \sum_{i=0}^k \frac{f(t)^i}{i!}\right|_0^{r/2}
    - \int_0^{r/2} \frac{a''(t)}{(a'(t))^2} e^{-f(t)}
      \sum_{i=0}^k \frac{f(t)^i}{i!} \, \mathrm{d}t.$$
- `tendsto_firstTermFull_atTop`, `tendsto_secondTermFull_atTop`, and
  `tendsto_thirdTermIntegral_atTop`: the asymptotic evaluations of items (i), (ii), and (iii) in
  the proof of Lemma 1 (`RGGHD.tex`, lines 389–500).
- `lemma_a_t`: the complete statement and proof of Lemma 1 (`\label{lemma:a(t)}`, `RGGHD.tex`,
  lines 316–322, 503–505), proving that for $r_n = \mathrm{criticalRadiusSeq}(d, k, \xi, n)$,
  $$\lim_{n \to \infty} n \int_0^{r_n / 2}
    \frac{(n \, a(r_n, t))^k e^{-n \, a(r_n, t)}}{k!} \, \mathrm{d}t =
    \frac{\left(\frac{d-1}{d}\right)^k
      \left(\frac{d}{2(d-1)} V_d(1)\right)^{\frac{d-1}{d}}}{e^{\frac{d-1}{d}\xi} V_{d-1}(1) k!}.$$
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real intervalIntegral
open scoped ENNReal NNReal Nat Topology

/-- The Poisson tail sum $e^{-x} \sum_{i=0}^k \frac{x^i}{i!}$ whose negative is the antiderivative
of $\frac{x^k e^{-x}}{k!}$ (`RGGHD.tex`, lines 383–385). -/
noncomputable def poissonTailSum (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ)

theorem poissonTailSum_def (k : ℕ) (x : ℝ) :
    poissonTailSum k x =
      Real.exp (-x) * ∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ) := by
  rfl

theorem poissonTailSum_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ poissonTailSum k x := by
  rw [poissonTailSum_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ ↦ ?_)
  exact div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)

theorem poissonTailSum_mono_index {x : ℝ} (hx : 0 ≤ x) {i k : ℕ} (hik : i ≤ k) :
    poissonTailSum i x ≤ poissonTailSum k x := by
  rw [poissonTailSum_def, poissonTailSum_def]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ ↦ ?_)
  exact div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _)

/-- Fundamental antiderivative identity (`RGGHD.tex`, line 383):
$$\frac{\mathrm{d}}{\mathrm{d}x}\left(-e^{-x} \sum_{i=0}^k \frac{x^i}{i!}\right) =
  \frac{x^k e^{-x}}{k!}.$$ -/
theorem hasDerivAt_neg_poissonTailSum (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -poissonTailSum k u) (x ^ k * Real.exp (-x) / (k ! : ℝ)) x := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
    convert (hasDerivAt_neg x).exp using 1
    ring
  induction k with
  | zero =>
    have hfn : (fun u : ℝ ↦ -poissonTailSum 0 u) = fun u : ℝ ↦ -Real.exp (-u) := by
      ext u
      simp [poissonTailSum]
    rw [hfn]
    convert hexp.neg using 1
    ring
  | succ k ih =>
    have hfn :
        (fun u : ℝ ↦ -poissonTailSum (k + 1) u) =
          fun u : ℝ ↦ -poissonTailSum k u - Real.exp (-u) * (u ^ (k + 1) / ((k + 1)! : ℝ)) := by
      ext u
      rw [poissonTailSum_def (k + 1) u, Finset.sum_range_succ, mul_add, ← poissonTailSum_def k u]
      ring
    rw [hfn]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1)! : ℝ))
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1)! : ℝ)) x := by
      simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) x).div_const ((k + 1)! : ℝ)
    have hterm := hexp.mul hpow
    have hsub := ih.sub hterm
    refine hsub.congr_deriv ?_
    have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hkp1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel :
        ((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1)! : ℝ) = x ^ k / (k ! : ℝ) := by
      rw [hfac, mul_div_mul_left _ _ hkp1_ne]
    rw [hcancel]
    ring

theorem continuous_poissonTailSum (k : ℕ) : Continuous (poissonTailSum k) := by
  have hneg : Continuous fun u : ℝ ↦ -poissonTailSum k u :=
    Differentiable.continuous fun x ↦ (hasDerivAt_neg_poissonTailSum k x).differentiableAt
  simpa using hneg.neg

/-- Strict positivity of $a'(r, t)$ for $r > 0$ and $|t| < r$ (`RGGHD.tex`, line 330). -/
theorem sphericalSegmentDeriv_pos {d : ℕ} {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    0 < sphericalSegmentDeriv d r t := by
  rw [sphericalSegmentDeriv_def]
  have ht2 : t ^ 2 < r ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hr] using ht)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : t ^ 2 / r ^ 2 < 1 := (div_lt_one hr2).mpr ht2
  exact mul_pos (mul_pos (unitBallVolume_pos (d - 1)) (pow_pos hr _))
    (Real.rpow_pos_of_pos (by linarith) _)

/-- Derivative of $a'(r, t)$ with respect to $t$ on $(-r, r)$ (`RGGHD.tex`, lines 333–335):
for $d \ge 1$, $r > 0$, and $|t| < r$, $\frac{\mathrm{d}}{\mathrm{d}t} a'(r, t) = a''(r, t)$. -/
theorem hasDerivAt_sphericalSegmentDeriv {d : ℕ} (hd : 1 ≤ d) {r t : ℝ}
    (hr : 0 < r) (ht : |t| < r) :
    HasDerivAt (sphericalSegmentDeriv d r) (sphericalSegmentSecondDeriv d r t) t := by
  have hfn :
      sphericalSegmentDeriv d r =
        fun s : ℝ ↦ unitBallVolume (d - 1) * r ^ (d - 1) *
          (1 - s ^ 2 / r ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    ext s
    exact sphericalSegmentDeriv_def d r s
  rw [hfn]
  have ht2 : t ^ 2 < r ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hr] using ht)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : t ^ 2 / r ^ 2 < 1 := (div_lt_one hr2).mpr ht2
  have hu_pos : 0 < 1 - t ^ 2 / r ^ 2 := by linarith
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / r ^ 2) (-(2 * t / r ^ 2)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / r ^ 2) (2 * t / r ^ 2) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (r ^ 2))
    simpa using hsq.const_sub 1
  have hrpow := HasDerivAt.rpow_const (p := ((d : ℝ) - 1) / 2) hinner (Or.inl hu_pos.ne')
  have hmul := hrpow.const_mul (unitBallVolume (d - 1) * r ^ (d - 1))
  refine hmul.congr_deriv ?_
  rw [sphericalSegmentSecondDeriv_def]
  have hexp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
  rw [hexp]
  have hr_pow : (r ^ (d - 1) : ℝ) / r ^ 2 = r ^ ((d : ℝ) - 3) := by
    rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring_nf
  calc
    unitBallVolume (d - 1) * r ^ (d - 1) *
        (-(2 * t / r ^ 2) * (((d : ℝ) - 1) / 2) *
          (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2))
      = -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * ((r ^ (d - 1) : ℝ) / r ^ 2) *
          (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2) := by ring
    _ = -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * r ^ ((d : ℝ) - 3) *
          (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2) := by rw [hr_pow]

/-- Continuity of $a'(r, \cdot)$ on $\mathbb{R}$. -/
theorem continuous_sphericalSegmentDeriv {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    Continuous (sphericalSegmentDeriv d r) := by
  have hfn :
      sphericalSegmentDeriv d r =
        fun s : ℝ ↦ unitBallVolume (d - 1) * r ^ (d - 1) *
          (1 - s ^ 2 / r ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    ext s
    exact sphericalSegmentDeriv_def d r s
  rw [hfn]
  have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact continuous_const.mul
    (Continuous.rpow_const
      (continuous_const.sub ((continuous_id.pow 2).div_const _)) (fun _ ↦ Or.inr hd1))

/-- Continuity of $a(r, \cdot)$ on $\mathbb{R}$ for $d \ge 1$ and $r > 0$. -/
theorem continuous_sphericalSegmentVolume {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    Continuous (sphericalSegmentVolume d r) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_sphericalSegmentVolume hd hr t).differentiableAt

/-- Continuity of $a''(r, \cdot)$ on $[0, r / 2]$ for $r > 0$. -/
theorem continuousOn_sphericalSegmentSecondDeriv {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ContinuousOn (sphericalSegmentSecondDeriv d r) (Set.uIcc 0 (r / 2)) := by
  have hfn :
      sphericalSegmentSecondDeriv d r =
        fun s : ℝ ↦ -((d : ℝ) - 1) * unitBallVolume (d - 1) * s * r ^ ((d : ℝ) - 3) *
          (1 - s ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    ext s
    exact sphericalSegmentSecondDeriv_def d r s
  rw [hfn]
  have h1 : ContinuousOn (fun t : ℝ ↦ -((d : ℝ) - 1) * unitBallVolume (d - 1) * t *
      r ^ ((d : ℝ) - 3)) (Set.uIcc 0 (r / 2)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  refine h1.mul ?_
  refine ContinuousOn.rpow_const
    (continuous_const.sub ((continuous_id.pow 2).div_const _)).continuousOn (fun t ht ↦ ?_)
  rw [Set.uIcc_of_le (by linarith)] at ht
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht2 : t ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [ht.1, ht.2]
  have hdiv : t ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ hr2]
    nlinarith
  exact Or.inl (by linarith)

/-- Integration-by-parts decomposition in Lemma 1 (`RGGHD.tex`, lines 381–386):
for $d \ge 1$, $r > 0$, and $f(t) = n \, a(r, t)$,
$$n \int_0^{r/2} \frac{f(t)^k e^{-f(t)}}{k!} \, \mathrm{d}t =
  \frac{1}{a'(0)} e^{-f(0)} \sum_{i=0}^k \frac{f(0)^i}{i!}
  - \frac{1}{a'(r/2)} e^{-f(r/2)} \sum_{i=0}^k \frac{f(r/2)^i}{i!}
  - \int_0^{r/2} \frac{a''(t)}{(a'(t))^2} e^{-f(t)} \sum_{i=0}^k \frac{f(t)^i}{i!} \, \mathrm{d}t.$$
-/
theorem integral_sphericalSegment_ibp {d : ℕ} (hd : 1 ≤ d) (k n : ℕ) {r : ℝ} (hr : 0 < r) :
    (n : ℝ) *
        (∫ t in (0 : ℝ)..(r / 2),
          ((n : ℝ) * sphericalSegmentVolume d r t) ^ k *
            Real.exp (-((n : ℝ) * sphericalSegmentVolume d r t)) / (k ! : ℝ)) =
      poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r 0) /
          sphericalSegmentDeriv d r 0 -
        poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r (r / 2)) /
          sphericalSegmentDeriv d r (r / 2) -
        ∫ t in (0 : ℝ)..(r / 2),
          sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
            poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r t) := by
  let f : ℝ → ℝ := fun t ↦ (n : ℝ) * sphericalSegmentVolume d r t
  let g : ℝ → ℝ := fun t ↦ (f t) ^ k * Real.exp (-f t) / (k ! : ℝ)
  let h : ℝ → ℝ := fun t ↦
    sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
      poissonTailSum k (f t)
  let F : ℝ → ℝ := fun t ↦ -poissonTailSum k (f t) / sphericalSegmentDeriv d r t
  have hcont_f : Continuous f := continuous_const.mul (continuous_sphericalSegmentVolume hd hr)
  have hcont_g : Continuous g :=
    (((hcont_f.pow k).mul (Real.continuous_exp.comp hcont_f.neg)).div_const _)
  have hcontOn_h : ContinuousOn h (Set.uIcc 0 (r / 2)) := by
    refine ((continuousOn_sphericalSegmentSecondDeriv hr).div
      ((continuous_sphericalSegmentDeriv hd r).pow 2).continuousOn (fun t ht ↦ ?_)).mul
      ((continuous_poissonTailSum k).comp hcont_f).continuousOn
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hlt : |t| < r := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    exact pow_ne_zero 2 (sphericalSegmentDeriv_pos hr hlt).ne'
  have hderiv :
      ∀ t ∈ Set.uIcc 0 (r / 2), HasDerivAt F ((n : ℝ) * g t + h t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hlt : |t| < r := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    have hdf : HasDerivAt f ((n : ℝ) * sphericalSegmentDeriv d r t) t :=
      (hasDerivAt_sphericalSegmentVolume hd hr t).const_mul (n : ℝ)
    have hdU : HasDerivAt (fun s ↦ -poissonTailSum k (f s))
        (g t * ((n : ℝ) * sphericalSegmentDeriv d r t)) t :=
      (hasDerivAt_neg_poissonTailSum k (f t)).comp t hdf
    have hdV : HasDerivAt (sphericalSegmentDeriv d r)
        (sphericalSegmentSecondDeriv d r t) t :=
      hasDerivAt_sphericalSegmentDeriv hd hr hlt
    have hV_ne : sphericalSegmentDeriv d r t ≠ 0 := (sphericalSegmentDeriv_pos hr hlt).ne'
    have hdiv := hdU.div hdV hV_ne
    refine hdiv.congr_deriv ?_
    dsimp [g, h]
    field_simp [hV_ne]
    ring
  have hint_g : IntervalIntegrable g volume 0 (r / 2) := hcont_g.intervalIntegrable _ _
  have hint_ng : IntervalIntegrable (fun t ↦ (n : ℝ) * g t) volume 0 (r / 2) :=
    hint_g.const_mul (n : ℝ)
  have hint_h : IntervalIntegrable h volume 0 (r / 2) :=
    hcontOn_h.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_ng.add hint_h)
  rw [intervalIntegral.integral_add hint_ng hint_h,
    intervalIntegral.integral_const_mul] at hftc
  dsimp [F, f, g, h] at hftc ⊢
  rw [neg_div, neg_div] at hftc
  linarith

/-- Nonnegativity of $a(r, t)$ for $r > 0$ and $-r \le t \le r$. -/
theorem sphericalSegmentVolume_nonneg {d : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht1 : -r ≤ t) (ht2 : t ≤ r) :
    0 ≤ sphericalSegmentVolume d r t := by
  rw [sphericalSegmentVolume_def]
  refine mul_nonneg (mul_nonneg (unitBallVolume_pos (d - 1)).le (pow_nonneg hr.le d)) ?_
  have htr1 : -1 ≤ t / r := by
    rw [le_div_iff₀ hr]
    linarith
  have htr2 : t / r ≤ 1 := (div_le_one hr).mpr ht2
  refine intervalIntegral.integral_nonneg htr1 fun u hu ↦ ?_
  exact sphericalSegmentKernel_nonneg hu.1 (hu.2.trans htr2) d

/-- Antiderivative of the Poisson tail sum (`RGGHD.tex`, line 475):
$$\frac{\mathrm{d}}{\mathrm{d}x}\left(-\sum_{i=0}^k \mathrm{poissonTailSum}_i(x)\right) =
  \mathrm{poissonTailSum}_k(x).$$ -/
theorem hasDerivAt_sum_neg_poissonTailSum (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ Finset.range (k + 1), -poissonTailSum i u)
      (poissonTailSum k x) x := by
  have hsum :
      HasDerivAt (fun u : ℝ ↦ ∑ i ∈ Finset.range (k + 1), -poissonTailSum i u)
        (∑ i ∈ Finset.range (k + 1), x ^ i * Real.exp (-x) / (i ! : ℝ)) x := by
    convert HasDerivAt.sum (u := Finset.range (k + 1))
      (A := fun i (u : ℝ) ↦ -poissonTailSum i u)
      (fun i _ ↦ hasDerivAt_neg_poissonTailSum i x) using 1
    ext u
    simp
  refine hsum.congr_deriv ?_
  rw [poissonTailSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact integral of $\mathrm{poissonTailSum}_k(n \, a(r, t)) \cdot n \, a'(r, t)$ over
$t \in [0, r / 2]$ (`RGGHD.tex`, lines 473–476). -/
theorem integral_poissonTailSum_mul_sphericalSegmentDeriv_le {d : ℕ} (hd : 1 ≤ d)
    (k n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..(r / 2),
        poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r t) *
          ((n : ℝ) * sphericalSegmentDeriv d r t)) ≤
      ((k : ℝ) + 1) * poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r 0) := by
  let f : ℝ → ℝ := fun t ↦ (n : ℝ) * sphericalSegmentVolume d r t
  let G : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range (k + 1), -poissonTailSum i (f t)
  have hcont_f : Continuous f := continuous_const.mul (continuous_sphericalSegmentVolume hd hr)
  have hcont_int :
      Continuous fun t : ℝ ↦
        poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t) :=
    ((continuous_poissonTailSum k).comp hcont_f).mul
      (continuous_const.mul (continuous_sphericalSegmentDeriv hd r))
  have hderiv :
      ∀ t ∈ Set.uIcc 0 (r / 2),
        HasDerivAt G (poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t)) t := by
    intro t _
    have hdf : HasDerivAt f ((n : ℝ) * sphericalSegmentDeriv d r t) t :=
      (hasDerivAt_sphericalSegmentVolume hd hr t).const_mul (n : ℝ)
    exact (hasDerivAt_sum_neg_poissonTailSum k (f t)).comp t hdf
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_int.intervalIntegrable _ _)
  rw [hftc]
  dsimp [G, f]
  rw [← Finset.sum_sub_distrib]
  have hf0 : 0 ≤ (n : ℝ) * sphericalSegmentVolume d r 0 :=
    mul_nonneg (Nat.cast_nonneg n) (sphericalSegmentVolume_nonneg hr (by linarith) hr.le)
  have hfr : 0 ≤ (n : ℝ) * sphericalSegmentVolume d r (r / 2) :=
    mul_nonneg (Nat.cast_nonneg n) (sphericalSegmentVolume_nonneg hr (by linarith) (by linarith))
  have hbound :
      (∑ i ∈ Finset.range (k + 1),
          (-poissonTailSum i ((n : ℝ) * sphericalSegmentVolume d r (r / 2)) -
            -poissonTailSum i ((n : ℝ) * sphericalSegmentVolume d r 0))) ≤
        ∑ _i ∈ Finset.range (k + 1),
          poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r 0) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := poissonTailSum_mono_index hf0 hik
    have h2 := poissonTailSum_nonneg hfr i
    linarith
  refine hbound.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Non-asymptotic upper bound on the third-term remainder integral in Lemma 1
(`RGGHD.tex`, lines 470–477): for $d \ge 2$, $r > 0$, and $n \ge 1$,
$$\left|\int_0^{r/2} \frac{a''(t)}{(a'(t))^2} e^{-f(t)}
  \sum_{i=0}^k \frac{f(t)^i}{i!} \, \mathrm{d}t\right| \le
  \frac{4^d (d - 1) (k + 1)}{2 \cdot 3^d V_{d-1}(1)^2 n r^{2d - 1}}
    e^{-f(0)} \sum_{i=0}^k \frac{f(0)^i}{i!}.$$ -/
theorem abs_thirdTermIntegral_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) :
    |∫ t in (0 : ℝ)..(r / 2),
        sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
          poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r t)| ≤
      4 ^ d * ((d : ℝ) - 1) * ((k : ℝ) + 1) /
        (2 * 3 ^ d * (unitBallVolume (d - 1)) ^ 2 * (n : ℝ) * r ^ (2 * d - 1)) *
        poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d r 0) := by
  have hd1 : 1 ≤ d := by omega
  let f : ℝ → ℝ := fun t ↦ (n : ℝ) * sphericalSegmentVolume d r t
  let h : ℝ → ℝ := fun t ↦
    sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
      poissonTailSum k (f t)
  let C : ℝ :=
    4 ^ d * ((d : ℝ) - 1) /
      (2 * 3 ^ d * (unitBallVolume (d - 1)) ^ 2 * (n : ℝ) * r ^ (2 * d - 1))
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    refine div_nonneg (mul_nonneg (pow_nonneg (by norm_num) d) (by linarith)) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (by norm_num) d)) (sq_nonneg _)) (Nat.cast_nonneg n)) (pow_nonneg hr.le _)
  have hcont_f : Continuous f := continuous_const.mul (continuous_sphericalSegmentVolume hd1 hr)
  have hcontOn_h : ContinuousOn h (Set.uIcc 0 (r / 2)) := by
    refine ((continuousOn_sphericalSegmentSecondDeriv hr).div
      ((continuous_sphericalSegmentDeriv hd1 r).pow 2).continuousOn (fun t ht ↦ ?_)).mul
      ((continuous_poissonTailSum k).comp hcont_f).continuousOn
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hlt : |t| < r := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    exact pow_ne_zero 2 (sphericalSegmentDeriv_pos hr hlt).ne'
  have hcont_maj :
      Continuous fun t : ℝ ↦
        C * (poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t)) :=
    continuous_const.mul (((continuous_poissonTailSum k).comp hcont_f).mul
      (continuous_const.mul (continuous_sphericalSegmentDeriv hd1 r)))
  have habs_int :
      |∫ t in (0 : ℝ)..(r / 2), h t| ≤ ∫ t in (0 : ℝ)..(r / 2), |h t| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hmono :
      (∫ t in (0 : ℝ)..(r / 2), |h t|) ≤
        ∫ t in (0 : ℝ)..(r / 2),
          C * (poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t)) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      hcontOn_h.norm.intervalIntegrable (hcont_maj.intervalIntegrable _ _) (fun t ht ↦ ?_)
    dsimp [h]
    have hft_nonneg : 0 ≤ f t :=
      mul_nonneg (Nat.cast_nonneg n)
        (sphericalSegmentVolume_nonneg hr (by linarith [ht.1]) (by linarith [ht.2]))
    have hlt : |t| < r := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    have ha'_pos : 0 < sphericalSegmentDeriv d r t := sphericalSegmentDeriv_pos hr hlt
    have htail_nonneg : 0 ≤ poissonTailSum k (f t) := poissonTailSum_nonneg hft_nonneg k
    have hsplit :
        |sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
            poissonTailSum k (f t)| =
          |sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 3| *
            (poissonTailSum k (f t) * sphericalSegmentDeriv d r t) := by
      have ha'_ne : sphericalSegmentDeriv d r t ≠ 0 := ha'_pos.ne'
      have h1 :
          sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 2 *
              poissonTailSum k (f t) =
            (sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 3) *
              (poissonTailSum k (f t) * sphericalSegmentDeriv d r t) := by
        field_simp [ha'_ne]
      rw [h1, abs_mul, abs_of_nonneg (mul_nonneg htail_nonneg ha'_pos.le)]
    rw [hsplit]
    have hcube := abs_sphericalSegmentSecondDeriv_div_cube_le hd hr ht.1 ht.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hC_eq :
        4 ^ d * ((d : ℝ) - 1) /
            (2 * 3 ^ d * (unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d - 1)) *
            (poissonTailSum k (f t) * sphericalSegmentDeriv d r t) =
          C * (poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t)) := by
      dsimp [C]
      field_simp [hn_ne]
    rw [← hC_eq]
    exact mul_le_mul_of_nonneg_right hcube (mul_nonneg htail_nonneg ha'_pos.le)
  have hstep1 :
      |∫ t in (0 : ℝ)..(r / 2), h t| ≤
        C * ∫ t in (0 : ℝ)..(r / 2),
          poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact habs_int.trans hmono
  have hstep2 :
      C * (∫ t in (0 : ℝ)..(r / 2),
          poissonTailSum k (f t) * ((n : ℝ) * sphericalSegmentDeriv d r t)) ≤
        C * (((k : ℝ) + 1) * poissonTailSum k (f 0)) :=
    mul_le_mul_of_nonneg_left
      (integral_poissonTailSum_mul_sphericalSegmentDeriv_le hd1 k n hr) hC_nonneg
  refine (hstep1.trans hstep2).trans_eq ?_
  dsimp [C, f]
  ring

/-- The logarithmic numerator $L_n = \log n + C_k \log \log n + \xi$ diverges to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_criticalRadiusLogNum_atTop (d k : ℕ) (ξ : ℝ) :
    Tendsto (criticalRadiusLogNum d k ξ) atTop atTop := by
  have hratio := tendsto_criticalRadiusLogNum_div_log d k ξ
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < criticalRadiusLogNum d k ξ n / Real.log (n : ℝ) :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf_log : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hlog
  refine tendsto_atTop_mono' atTop ?_ hhalf_log
  filter_upwards [eventually_gt_atTop 1, hev] with n hn hq
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  exact ((lt_div_iff₀ hlog_pos).mp hq).le

/-- Positivity of $r_n$ when $L_n > 0$ and $n \ge 1$. -/
theorem criticalRadiusSeq_pos {d k : ℕ} {ξ : ℝ} {n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hL : 0 < criticalRadiusLogNum d k ξ n) :
    0 < criticalRadiusSeq d k ξ n := by
  rw [criticalRadiusSeq_def, ← criticalRadiusLogNum_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact Real.rpow_pos_of_pos
    (div_pos hL (mul_pos (criticalRadiusDenomCoeff_pos hd) hn_pos)) _

/-- Identity $r_n^d = \frac{L_n}{c_d n}$ when $L_n > 0$ and $n \ge 1$. -/
theorem criticalRadiusSeq_pow_d {d k : ℕ} {ξ : ℝ} {n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hL : 0 < criticalRadiusLogNum d k ξ n) :
    (criticalRadiusSeq d k ξ n) ^ d =
      criticalRadiusLogNum d k ξ n / (criticalRadiusDenomCoeff d * (n : ℝ)) := by
  rw [criticalRadiusSeq_def, ← criticalRadiusLogNum_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hquot_pos :
      0 < criticalRadiusLogNum d k ξ n / (criticalRadiusDenomCoeff d * (n : ℝ)) :=
    div_pos hL (mul_pos (criticalRadiusDenomCoeff_pos hd) hn_pos)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hquot_pos.le, one_div_mul_cancel hd0, Real.rpow_one]

/-- Evaluation $f_n(0) = n \, a(r_n, 0) = B L_n$ (`RGGHD.tex`, lines 340–342). -/
theorem mul_sphericalSegmentVolume_zero_eq {d k : ℕ} {ξ : ℝ} {n : ℕ} (hd : 2 ≤ d)
    (hn : 0 < n) (hL : 0 < criticalRadiusLogNum d k ξ n) :
    (n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) 0 =
      constB d * criticalRadiusLogNum d k ξ n := by
  rw [sphericalSegmentVolume_def, zero_div, criticalRadiusSeq_pow_d hd hn hL, constB_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcd_ne : criticalRadiusDenomCoeff d ≠ 0 := (criticalRadiusDenomCoeff_pos hd).ne'
  field_simp [hn_ne, hcd_ne]

/-- Evaluation $f_n(r_n / 2) = n \, a(r_n, r_n / 2) = A L_n$ (`RGGHD.tex`, lines 343–346). -/
theorem mul_sphericalSegmentVolume_half_eq {d k : ℕ} {ξ : ℝ} {n : ℕ} (hd : 2 ≤ d)
    (hn : 0 < n) (hL : 0 < criticalRadiusLogNum d k ξ n) :
    (n : ℝ) *
        sphericalSegmentVolume d (criticalRadiusSeq d k ξ n)
          (criticalRadiusSeq d k ξ n / 2) =
      constA d * criticalRadiusLogNum d k ξ n := by
  have hr : 0 < criticalRadiusSeq d k ξ n := criticalRadiusSeq_pos hd hn hL
  have hdiv : criticalRadiusSeq d k ξ n / 2 / criticalRadiusSeq d k ξ n = 1 / 2 := by
    field_simp [hr.ne']
  rw [sphericalSegmentVolume_def, hdiv, criticalRadiusSeq_pow_d hd hn hL, constA_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcd_ne : criticalRadiusDenomCoeff d ≠ 0 := (criticalRadiusDenomCoeff_pos hd).ne'
  field_simp [hn_ne, hcd_ne]

/-- Evaluation $a'(r, 0) = V_{d-1}(1) r^{d-1}$ (`RGGHD.tex`, lines 347–348). -/
theorem sphericalSegmentDeriv_zero_eq (d : ℕ) (r : ℝ) :
    sphericalSegmentDeriv d r 0 = unitBallVolume (d - 1) * r ^ (d - 1) := by
  rw [sphericalSegmentDeriv_def]
  simp

/-- Evaluation $a'(r, r / 2) = (3 / 4)^{(d-1)/2} a'(r, 0)$ (`RGGHD.tex`, lines 351–352). -/
theorem sphericalSegmentDeriv_half_eq (d : ℕ) {r : ℝ} (hr : 0 < r) :
    sphericalSegmentDeriv d r (r / 2) =
      (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) * sphericalSegmentDeriv d r 0 := by
  rw [sphericalSegmentDeriv_def, sphericalSegmentDeriv_zero_eq]
  have hdiv : (r / 2) ^ 2 / r ^ 2 = (1 / 4 : ℝ) := by
    field_simp [hr.ne']
    ring
  rw [hdiv]
  have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hsub]
  ring

/-- Exact equality between the highest-degree term at $t = 0$ and `secondTermLeading`
(`RGGHD.tex`, lines 431–435). -/
theorem leadingTerm_zero_eq_secondTermLeading {d k : ℕ} {ξ : ℝ} {n : ℕ} (hd : 2 ≤ d)
    (hn : 1 < n) (hL : 0 < criticalRadiusLogNum d k ξ n) :
    ((constB d * criticalRadiusLogNum d k ξ n) ^ k *
        Real.exp (-(constB d * criticalRadiusLogNum d k ξ n)) / (k ! : ℝ)) /
        sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0 =
      secondTermLeading d k ξ n := by
  set L : ℝ := criticalRadiusLogNum d k ξ n
  set B : ℝ := constB d
  set c_d : ℝ := criticalRadiusDenomCoeff d
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hcd_pos : 0 < c_d := criticalRadiusDenomCoeff_pos hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hexp_L :
      Real.exp (-(B * L)) =
        ((n : ℝ) ^ B * (Real.log (n : ℝ)) ^ (B * criticalRadiusLogCoeff d k) *
          Real.exp (B * ξ))⁻¹ := by
    have hsplit :
        -(B * L) =
          -(Real.log (n : ℝ) * B +
            Real.log (Real.log (n : ℝ)) * (B * criticalRadiusLogCoeff d k) +
            B * ξ) := by
      dsimp [L]
      rw [criticalRadiusLogNum_def]
      ring
    rw [hsplit, Real.exp_neg, Real.exp_add, Real.exp_add,
      ← Real.rpow_def_of_pos hn_pos, ← Real.rpow_def_of_pos hlog_pos]
  have ha'_zero :
      sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0 =
        constD d * L ^ (1 - 1 / (d : ℝ)) / (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [sphericalSegmentDeriv_zero_eq, criticalRadiusSeq_def, ← criticalRadiusLogNum_def]
    change unitBallVolume (d - 1) * ((L / (c_d * (n : ℝ))) ^ (1 / (d : ℝ))) ^ (d - 1) = _
    have hquot_pos : 0 < L / (c_d * (n : ℝ)) := div_pos hL (mul_pos hcd_pos hn_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hquot_pos.le]
    have hexp_d : 1 / (d : ℝ) * ((d - 1 : ℕ) : ℝ) = 1 - 1 / (d : ℝ) := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
      field_simp [hd0]
    rw [hexp_d, Real.div_rpow hL.le (mul_pos hcd_pos hn_pos).le,
      Real.mul_rpow hcd_pos.le hn_pos.le, constD_def]
    change unitBallVolume (d - 1) *
        (L ^ (1 - 1 / (d : ℝ)) /
          (c_d ^ (1 - 1 / (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ)))) =
      unitBallVolume (d - 1) / c_d ^ (1 - 1 / (d : ℝ)) * L ^ (1 - 1 / (d : ℝ)) /
        (n : ℝ) ^ (1 - 1 / (d : ℝ))
    ring
  rw [hexp_L, ha'_zero, secondTermLeading_def, mul_pow]
  change (B ^ k * L ^ k *
      ((n : ℝ) ^ B * (Real.log (n : ℝ)) ^ (B * criticalRadiusLogCoeff d k) *
        Real.exp (B * ξ))⁻¹ / (k ! : ℝ)) /
      (constD d * L ^ (1 - 1 / (d : ℝ)) / (n : ℝ) ^ (1 - 1 / (d : ℝ))) =
    B ^ k / (Real.exp (B * ξ) * constD d * (k ! : ℝ)) *
      (L ^ k /
        ((n : ℝ) ^ (B + 1 / (d : ℝ) - 1) *
          (Real.log (n : ℝ)) ^ (B * criticalRadiusLogCoeff d k) *
          L ^ (1 - 1 / (d : ℝ))))
  have hn_rpow :
      (n : ℝ) ^ (B + 1 / (d : ℝ) - 1) = (n : ℝ) ^ B / (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hsub : B + 1 / (d : ℝ) - 1 = B - (1 - 1 / (d : ℝ)) := by ring
    rw [hsub, Real.rpow_sub hn_pos]
  rw [hn_rpow]
  have h1 : (n : ℝ) ^ B ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have h2 : (n : ℝ) ^ (1 - 1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have h3 : (Real.log (n : ℝ)) ^ (B * criticalRadiusLogCoeff d k) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_pos _).ne'
  have h4 : Real.exp (B * ξ) ≠ 0 := (Real.exp_pos _).ne'
  have h5 : constD d ≠ 0 := (constD_pos hd).ne'
  have h6 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h7 : L ^ (1 - 1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  field_simp [h1, h2, h3, h4, h5, h6, h7]

/-- Factorization of `poissonTailSum k x` relative to its highest-degree term $e^{-x} x^k / k!$
(`RGGHD.tex`, lines 405, 427, 482). -/
theorem poissonTailSum_eq_leading_mul {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    poissonTailSum k x =
      (x ^ k * Real.exp (-x) / (k ! : ℝ)) *
        ((∑ i ∈ Finset.range k, ((k ! : ℝ) / (i ! : ℝ)) / x ^ (k - i)) + 1) := by
  rw [poissonTailSum_def, Finset.sum_range_succ, mul_add]
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum_eq :
      Real.exp (-x) * (∑ i ∈ Finset.range k, x ^ i / (i ! : ℝ)) =
        (x ^ k * Real.exp (-x) / (k ! : ℝ)) *
          ∑ i ∈ Finset.range k, ((k ! : ℝ) / (i ! : ℝ)) / x ^ (k - i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hpow : x ^ k = x ^ i * x ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hik]
    have hx_pow : x ^ (k - i) ≠ 0 := pow_ne_zero _ hx
    rw [hpow]
    field_simp [hfac_ne, hx_pow]
  rw [hsum_eq]
  ring

/-- **Lemma 1, Item (ii)** (`RGGHD.tex`, lines 424–444):
As $n \to \infty$, the full boundary term at $t = 0$,
$$\frac{1}{a'(r_n, 0)} e^{-f_n(0)} \sum_{i=0}^k \frac{f_n(0)^i}{i!},$$
converges to $\mathrm{asymptoticBoundaryFactor}(d, k, \xi)$. -/
theorem tendsto_secondTermFull_atTop {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      poissonTailSum k ((n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) 0) /
        sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0)
      atTop (𝓝 (asymptoticBoundaryFactor d k ξ)) := by
  have hB_pos : 0 < constB d := by
    rw [constB_eq hd]
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_pos (by linarith) (by linarith)
  have hBL_top : Tendsto (fun n : ℕ ↦ constB d * criticalRadiusLogNum d k ξ n) atTop atTop :=
    Tendsto.const_mul_atTop hB_pos (tendsto_criticalRadiusLogNum_atTop d k ξ)
  have hsub_zero :
      Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range k,
          ((k ! : ℝ) / (i ! : ℝ)) /
            (constB d * criticalRadiusLogNum d k ξ n) ^ (k - i)) + 1)
        atTop (𝓝 1) := by
    have hsum0 :
        Tendsto (fun n : ℕ ↦
          ∑ i ∈ Finset.range k,
            ((k ! : ℝ) / (i ! : ℝ)) /
              (constB d * criticalRadiusLogNum d k ξ n) ^ (k - i))
          atTop (𝓝 0) := by
      have hterm :
          ∀ i ∈ Finset.range k,
            Tendsto (fun n : ℕ ↦
              ((k ! : ℝ) / (i ! : ℝ)) /
                (constB d * criticalRadiusLogNum d k ξ n) ^ (k - i))
              atTop (𝓝 0) := by
        intro i hi
        have hik : k - i ≠ 0 := by
          have := Finset.mem_range.mp hi
          omega
        exact tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop hik).comp hBL_top)
      have hsum_gen :
          ∀ s : Finset ℕ,
            (∀ i ∈ s, Tendsto (fun n : ℕ ↦
              (k ! : ℝ) / (i ! : ℝ) / (constB d * criticalRadiusLogNum d k ξ n) ^ (k - i))
              atTop (𝓝 0)) →
            Tendsto (fun n : ℕ ↦
              ∑ i ∈ s, (k ! : ℝ) / (i ! : ℝ) /
                (constB d * criticalRadiusLogNum d k ξ n) ^ (k - i)) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          simp only [Finset.sum_insert ha]
          simpa using
            (hs a (Finset.mem_insert_self a s)).add
              (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
      exact hsum_gen (Finset.range k) hterm
    simpa using hsum0.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hprod := (tendsto_secondTermLeading_atTop hd k ξ).mul hsub_zero
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  have hL_pos : ∀ᶠ n : ℕ in atTop, 0 < criticalRadiusLogNum d k ξ n :=
    (tendsto_criticalRadiusLogNum_atTop d k ξ).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 1, hL_pos] with n hn hL
  have hn0 : 0 < n := by omega
  have hBL_ne : constB d * criticalRadiusLogNum d k ξ n ≠ 0 :=
    (mul_pos hB_pos hL).ne'
  rw [mul_sphericalSegmentVolume_zero_eq hd hn0 hL,
    poissonTailSum_eq_leading_mul hBL_ne, mul_div_right_comm,
    leadingTerm_zero_eq_secondTermLeading hd hn hL]

/-- **Lemma 1, Item (i)** (`RGGHD.tex`, lines 389–422):
As $n \to \infty$, the boundary term at $t = r_n / 2$,
$$\frac{1}{a'(r_n, r_n / 2)} e^{-f_n(r_n / 2)} \sum_{i=0}^k \frac{f_n(r_n / 2)^i}{i!},$$
converges to $0$. -/
theorem tendsto_firstTermFull_atTop {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      poissonTailSum k
        ((n : ℝ) *
          sphericalSegmentVolume d (criticalRadiusSeq d k ξ n)
            (criticalRadiusSeq d k ξ n / 2)) /
        sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n)
          (criticalRadiusSeq d k ξ n / 2))
      atTop (𝓝 0) := by
  have hB_pos : 0 < constB d := by
    rw [constB_eq hd]
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_pos (by linarith) (by linarith)
  have hAB : 0 < constA d - constB d := sub_pos.mpr (constB_lt_constA hd)
  have hA_pos : 0 < constA d := hB_pos.trans (constB_lt_constA hd)
  have hL_top := tendsto_criticalRadiusLogNum_atTop d k ξ
  have hexp_zero :
      Tendsto (fun n : ℕ ↦ Real.exp (-((constA d - constB d) * criticalRadiusLogNum d k ξ n)))
        atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hAB hL_top)
  let M : ℝ :=
    ((3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2))⁻¹ *
      (((k : ℝ) + 1) * (k ! : ℝ) * (constA d / constB d) ^ k)
  have hupper_zero :
      Tendsto (fun n : ℕ ↦
        M * Real.exp (-((constA d - constB d) * criticalRadiusLogNum d k ξ n)) *
          secondTermLeading d k ξ n)
        atTop (𝓝 0) := by
    have h1 := (hexp_zero.const_mul M).mul (tendsto_secondTermLeading_atTop hd k ξ)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 1, hL_top.eventually (eventually_gt_atTop 0)] with n hn hL
    have hn0 : 0 < n := by omega
    have hr : 0 < criticalRadiusSeq d k ξ n := criticalRadiusSeq_pos hd hn0 hL
    have hfr : 0 ≤ (n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n)
        (criticalRadiusSeq d k ξ n / 2) :=
      mul_nonneg (Nat.cast_nonneg n) (sphericalSegmentVolume_nonneg hr (by linarith) (by linarith))
    have hlt : |criticalRadiusSeq d k ξ n / 2| < criticalRadiusSeq d k ξ n := by
      rw [abs_of_pos (by linarith)]
      linarith
    exact div_nonneg (poissonTailSum_nonneg hfr k) (sphericalSegmentDeriv_pos hr hlt).le
  · have hAL_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ constA d * criticalRadiusLogNum d k ξ n :=
      (Tendsto.const_mul_atTop hA_pos hL_top).eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_gt_atTop 1,
      hL_top.eventually (eventually_gt_atTop 0), hAL_ge_one] with n hn hL hAL1
    have hn0 : 0 < n := by omega
    have hr : 0 < criticalRadiusSeq d k ξ n := criticalRadiusSeq_pos hd hn0 hL
    rw [mul_sphericalSegmentVolume_half_eq hd hn0 hL, sphericalSegmentDeriv_half_eq d hr,
      ← leadingTerm_zero_eq_secondTermLeading hd hn hL]
    set L : ℝ := criticalRadiusLogNum d k ξ n
    have hsum_le :
        (∑ i ∈ Finset.range (k + 1), (constA d * L) ^ i / (i ! : ℝ)) ≤
          ((k : ℝ) + 1) * (constA d * L) ^ k := by
      have h1 :
          (∑ i ∈ Finset.range (k + 1), (constA d * L) ^ i / (i ! : ℝ)) ≤
            ∑ _i ∈ Finset.range (k + 1), (constA d * L) ^ k := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hfac1 : (1 : ℝ) ≤ (i ! : ℝ) := by exact_mod_cast Nat.factorial_pos i
        have hdiv : (constA d * L) ^ i / (i ! : ℝ) ≤ (constA d * L) ^ i / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (by linarith) i) zero_lt_one hfac1
        rw [div_one] at hdiv
        exact hdiv.trans (pow_le_pow_right₀ hAL1 hik)
      refine h1.trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have htail_le :
        poissonTailSum k (constA d * L) ≤
          Real.exp (-(constA d * L)) * (((k : ℝ) + 1) * (constA d * L) ^ k) := by
      rw [poissonTailSum_def]
      exact mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    have ha'0_pos : 0 < sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0 := by
      rw [sphericalSegmentDeriv_zero_eq]
      exact mul_pos (unitBallVolume_pos (d - 1)) (pow_pos hr _)
    have h34_pos : 0 < (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hdiv_le :
        poissonTailSum k (constA d * L) /
            ((3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) *
              sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0) ≤
          (Real.exp (-(constA d * L)) * (((k : ℝ) + 1) * (constA d * L) ^ k)) /
            ((3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) *
              sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0) :=
      div_le_div_of_nonneg_right htail_le (mul_pos h34_pos ha'0_pos).le
    refine hdiv_le.trans_eq ?_
    dsimp [M]
    have hexp_split :
        Real.exp (-(constA d * L)) =
          Real.exp (-((constA d - constB d) * L)) * Real.exp (-(constB d * L)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpow_split :
        (constA d * L) ^ k = (constA d / constB d) ^ k * (constB d * L) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [hB_pos.ne']
    rw [hexp_split, hpow_split]
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h34_ne : (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) ≠ 0 := h34_pos.ne'
    have ha'0_ne : sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0 ≠ 0 := ha'0_pos.ne'
    field_simp [hfac_ne, h34_ne, ha'0_ne]

/-- **Lemma 1, Item (iii)** (`RGGHD.tex`, lines 447–500):
As $n \to \infty$, the third-term remainder integral
$$\int_0^{r_n / 2} \frac{a''(r_n, t)}{(a'(r_n, t))^2}
  e^{-f_n(t)} \sum_{i=0}^k \frac{f_n(t)^i}{i!} \, \mathrm{d}t$$
converges to $0$. -/
theorem tendsto_thirdTermIntegral_atTop {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ t in (0 : ℝ)..(criticalRadiusSeq d k ξ n / 2),
        sphericalSegmentSecondDeriv d (criticalRadiusSeq d k ξ n) t /
          (sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) t) ^ 2 *
          poissonTailSum k
            ((n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) t))
      atTop (𝓝 0) := by
  let K : ℝ :=
    4 ^ d * ((d : ℝ) - 1) * ((k : ℝ) + 1) * criticalRadiusDenomCoeff d /
      (2 * 3 ^ d * unitBallVolume (d - 1))
  have hL_top := tendsto_criticalRadiusLogNum_atTop d k ξ
  have hK_div_L :
      Tendsto (fun n : ℕ ↦ K / criticalRadiusLogNum d k ξ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL_top
  have hupper_zero :
      Tendsto (fun n : ℕ ↦
        (K / criticalRadiusLogNum d k ξ n) *
          (poissonTailSum k
            ((n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) 0) /
            sphericalSegmentDeriv d (criticalRadiusSeq d k ξ n) 0))
        atTop (𝓝 0) := by
    have h1 := hK_div_L.mul (tendsto_secondTermFull_atTop hd k ξ)
    simpa using h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1, hL_top.eventually (eventually_gt_atTop 0)] with n hn hL
  have hn0 : 0 < n := by omega
  have hr : 0 < criticalRadiusSeq d k ξ n := criticalRadiusSeq_pos hd hn0 hL
  rw [Real.norm_eq_abs]
  refine (abs_thirdTermIntegral_le hd k hn0 hr).trans_eq ?_
  rw [sphericalSegmentDeriv_zero_eq]
  have hr_split :
      (criticalRadiusSeq d k ξ n) ^ (2 * d - 1) =
        (criticalRadiusSeq d k ξ n) ^ d * (criticalRadiusSeq d k ξ n) ^ (d - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hr_split, criticalRadiusSeq_pow_d hd hn0 hL]
  dsimp [K]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hcd_ne : criticalRadiusDenomCoeff d ≠ 0 := (criticalRadiusDenomCoeff_pos hd).ne'
  have hv_ne : unitBallVolume (d - 1) ≠ 0 := unitBallVolume_ne_zero (d - 1)
  have hL_ne : criticalRadiusLogNum d k ξ n ≠ 0 := hL.ne'
  have hr_pow_ne : (criticalRadiusSeq d k ξ n) ^ (d - 1) ≠ 0 := (pow_pos hr _).ne'
  have h3_ne : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  field_simp [hn_ne, hcd_ne, hv_ne, hL_ne, hr_pow_ne, h3_ne]

/-- **Lemma 1** (`\label{lemma:a(t)}`, `RGGHD.tex`, lines 316–322, 503–505):
For $d \ge 2$, $k \ge 0$, $\xi \in \mathbb{R}$, and
$$r_n = \left( \frac{\log n + \frac{d k - d + 1}{d - 1} \log \log n + \xi}
  {\frac{d}{2(d - 1)} V_d(1) n} \right)^{1 / d},$$
the major spherical segment degree integral satisfies
$$\lim_{n \to \infty} n \int_0^{r_n / 2}
  \frac{(n \, a(r_n, t))^k e^{-n \, a(r_n, t)}}{k!} \, \mathrm{d}t =
  \frac{\left(\frac{d - 1}{d}\right)^k
    \left(\frac{d}{2(d - 1)} V_d(1)\right)^{\frac{d - 1}{d}}}
    {e^{\frac{d - 1}{d}\xi} V_{d - 1}(1) k!}.$$ -/
theorem lemma_a_t {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) *
        ∫ t in (0 : ℝ)..(criticalRadiusSeq d k ξ n / 2),
          ((n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) t) ^ k *
            Real.exp (-((n : ℝ) * sphericalSegmentVolume d (criticalRadiusSeq d k ξ n) t)) /
            (k ! : ℝ))
      atTop (𝓝 (asymptoticBoundaryFactor d k ξ)) := by
  have hd1 : 1 ≤ d := by omega
  have hdiff :=
    ((tendsto_secondTermFull_atTop hd k ξ).sub (tendsto_firstTermFull_atTop hd k ξ)).sub
      (tendsto_thirdTermIntegral_atTop hd k ξ)
  simp only [sub_zero] at hdiff
  refine hdiff.congr' ?_
  have hL_pos : ∀ᶠ n : ℕ in atTop, 0 < criticalRadiusLogNum d k ξ n :=
    (tendsto_criticalRadiusLogNum_atTop d k ξ).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 0, hL_pos] with n hn hL
  have hr : 0 < criticalRadiusSeq d k ξ n := criticalRadiusSeq_pos hd hn hL
  exact (integral_sphericalSegment_ibp hd1 k n hr).symm

end Papers.arxiv_2507_11879
