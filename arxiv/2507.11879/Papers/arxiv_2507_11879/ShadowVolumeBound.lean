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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_11879.Defs

/-!
# Semi-Hypersphere Shadow Volume Lower Bound (Lemma 3)

This module formalizes Lemma 3 (`\label{lem:shadow-low-bound}`, `RGGHD.tex`, lines 701–727) from
Section 4 of Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random Geometric
Graphs over Higher-dimensional Regions* (`arXiv:2507.11879v1`):

- `semiSphereShadowSlice d r L t`: the cross-sectional slice volume difference
  $V_{d-1}(1) \left[(r^2 - t^2)^{(d-1)/2} - (r^2 - (L - t)^2)^{(d-1)/2}\right]$.
- `semiSphereShadowVolume d r L`: the volume $V^*(L) = |B_{\mathrm{semi}}(x, r) \setminus B(y, r)|$
  expressed as the slice integral over $t \in [0, L / 2]$ (`RGGHD.tex`, line 710).
- `semiSphereQuarterBound d r L`: the explicit non-asymptotic lower bound obtained by restricting
  the integral to $[0, L / 4]$ (`RGGHD.tex`, lines 711–717).
- `semiSphereQuarterBound_le_semiSphereShadowVolume`: proof that
  $V^*(L) \ge \frac{L r^{d-1}}{4} V_{d-1}(1) \left[(1 - \frac{1}{16}(L/r)^2)^{(d-1)/2} -
  (1 - \frac{9}{16}(L/r)^2)^{(d-1)/2}\right]$ for $d \ge 1$ and $0 \le L \le r$.
- `lem_shadow_low_bound`: Lemma 3 (`\label{lem:shadow-low-bound}`, `RGGHD.tex`, lines 701–725),
  establishing the lower bound
  $$V^*(L) \ge \frac{(d-1) \pi^{(d-1)/2} L^d}{16 \Gamma((d+1)/2)} (1 + \eta(L / r))$$
  for $d \ge 3$ and $0 < L < r$, where the relative error $\eta(\tau)$ satisfies
  $\lim_{\tau \to 0} \eta(\tau) = 0$.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real intervalIntegral
open scoped ENNReal NNReal Nat Topology

/-- For $d \ge 1$, the unit $(d-1)$-ball volume satisfies
$V_{d-1}(1) = \frac{\pi^{(d-1)/2}}{\Gamma((d+1)/2)}$ (`RGGHD.tex`, line 310). -/
theorem unitBallVolume_pred_eq {d : ℕ} (hd : 1 ≤ d) :
    unitBallVolume (d - 1) =
      Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  rw [unitBallVolume_def, Nat.cast_sub hd, Nat.cast_one]
  have h1 : ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 := by ring
  rw [h1]

/-- The cross-sectional slice difference
$$\frac{\pi^{(d-1)/2}}{\Gamma((d+1)/2)} \left[ (r^2 - t^2)^{\frac{d-1}{2}} -
  (r^2 - (L - t)^2)^{\frac{d-1}{2}} \right]$$
in the Cavalieri integral for $V^*(L)$ (`RGGHD.tex`, line 710). -/
noncomputable def semiSphereShadowSlice (d : ℕ) (r L t : ℝ) : ℝ :=
  unitBallVolume (d - 1) *
    ((r ^ 2 - t ^ 2) ^ (((d : ℝ) - 1) / 2) -
      (r ^ 2 - (L - t) ^ 2) ^ (((d : ℝ) - 1) / 2))

theorem semiSphereShadowSlice_def (d : ℕ) (r L t : ℝ) :
    semiSphereShadowSlice d r L t =
      unitBallVolume (d - 1) *
        ((r ^ 2 - t ^ 2) ^ (((d : ℝ) - 1) / 2) -
          (r ^ 2 - (L - t) ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
  rfl

/-- The semi-hypersphere shadow volume $V^*(L) = |B_{\mathrm{semi}}(x, r) \setminus B(y, r)|$
defined by the slice integral over $t \in [0, L / 2]$ (`RGGHD.tex`, line 710). -/
noncomputable def semiSphereShadowVolume (d : ℕ) (r L : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(L / 2), semiSphereShadowSlice d r L t

theorem semiSphereShadowVolume_def (d : ℕ) (r L : ℝ) :
    semiSphereShadowVolume d r L =
      ∫ t in (0 : ℝ)..(L / 2), semiSphereShadowSlice d r L t := by
  rfl

/-- The explicit quarter-interval lower bound on $V^*(L)$ from `RGGHD.tex`, lines 714–717:
$$\frac{L r^{d-1}}{4} V_{d-1}(1) \left[ \left(1 - \frac{1}{16}\frac{L^2}{r^2}\right)^{\frac{d-1}{2}}
  - \left(1 - \frac{9}{16}\frac{L^2}{r^2}\right)^{\frac{d-1}{2}} \right].$$ -/
noncomputable def semiSphereQuarterBound (d : ℕ) (r L : ℝ) : ℝ :=
  L * r ^ (d - 1) / 4 * unitBallVolume (d - 1) *
    ((1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
      (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2))

theorem semiSphereQuarterBound_def (d : ℕ) (r L : ℝ) :
    semiSphereQuarterBound d r L =
      L * r ^ (d - 1) / 4 * unitBallVolume (d - 1) *
        ((1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
          (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
  rfl

/-- The leading asymptotic coefficient
$$\frac{(d - 1) \pi^{(d-1)/2} L^d}{16 \Gamma((d+1)/2)}$$
in Lemma 3 (`\label{lem:shadow-low-bound}`, `RGGHD.tex`, lines 704, 723–724). -/
noncomputable def semiSphereLeadingTerm (d : ℕ) (L : ℝ) : ℝ :=
  ((d : ℝ) - 1) * Real.pi ^ (((d : ℝ) - 1) / 2) * L ^ d /
    (16 * Real.Gamma (((d : ℝ) + 1) / 2))

theorem semiSphereLeadingTerm_def (d : ℕ) (L : ℝ) :
    semiSphereLeadingTerm d L =
      ((d : ℝ) - 1) * Real.pi ^ (((d : ℝ) - 1) / 2) * L ^ d /
        (16 * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  rfl

theorem semiSphereLeadingTerm_eq_unitBallVolume {d : ℕ} (hd : 1 ≤ d) (L : ℝ) :
    semiSphereLeadingTerm d L =
      ((d : ℝ) - 1) / 16 * unitBallVolume (d - 1) * L ^ d := by
  rw [semiSphereLeadingTerm_def, unitBallVolume_pred_eq hd]
  ring

/-- Pointwise nonnegativity of the slice integrand on $[0, L / 2]$ (`RGGHD.tex`, line 707):
for $d \ge 1$, $0 \le L \le r$, and $t \in [0, L / 2]$,
$(r^2 - t^2)^{(d-1)/2} - (r^2 - (L - t)^2)^{(d-1)/2} \ge 0$. -/
theorem semiSphereShadowSlice_nonneg {d : ℕ} (hd : 1 ≤ d) {r L t : ℝ}
    (hLr : L ≤ r) (ht0 : 0 ≤ t) (htL : t ≤ L / 2) :
    0 ≤ semiSphereShadowSlice d r L t := by
  rw [semiSphereShadowSlice_def]
  refine mul_nonneg (unitBallVolume_pos (d - 1)).le (sub_nonneg.mpr ?_)
  have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hLt : t ≤ L - t := by linarith
  have hLtr : L - t ≤ r := by linarith
  have hsq : t ^ 2 ≤ (L - t) ^ 2 := by nlinarith
  have hbase : 0 ≤ r ^ 2 - (L - t) ^ 2 := by nlinarith
  exact Real.rpow_le_rpow hbase (by linarith) hd1

/-- Monotonicity lower bound on $[0, L / 4]$ (`RGGHD.tex`, lines 712–713): for $t \in [0, L / 4]$,
the slice integrand at $t$ is at least its value at $t = L / 4$. -/
theorem semiSphereShadowSlice_quarter_le {d : ℕ} (hd : 1 ≤ d) {r L t : ℝ}
    (hLr : L ≤ r) (ht0 : 0 ≤ t) (htQ : t ≤ L / 4) :
    semiSphereShadowSlice d r L (L / 4) ≤ semiSphereShadowSlice d r L t := by
  rw [semiSphereShadowSlice_def, semiSphereShadowSlice_def]
  refine mul_le_mul_of_nonneg_left ?_ (unitBallVolume_pos (d - 1)).le
  have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hL0 : 0 ≤ L := by linarith
  have h1 : (r ^ 2 - (L / 4) ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
      (r ^ 2 - t ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    refine Real.rpow_le_rpow (by nlinarith) (by nlinarith) hd1
  have h2 : (r ^ 2 - (L - t) ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
      (r ^ 2 - (L - L / 4) ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    refine Real.rpow_le_rpow (by nlinarith) (by nlinarith) hd1
  linarith

private theorem continuous_semiSphereShadowSlice {d : ℕ} (hd : 1 ≤ d) (r L : ℝ) :
    Continuous (semiSphereShadowSlice d r L) := by
  unfold semiSphereShadowSlice
  have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : Continuous fun t : ℝ ↦ (r ^ 2 - t ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2)) (fun _ ↦ Or.inr hd1)
  have h2 : Continuous fun t : ℝ ↦ (r ^ 2 - (L - t) ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    Continuous.rpow_const
      (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)) (fun _ ↦ Or.inr hd1)
  exact continuous_const.mul (h1.sub h2)

/-- Factorization identity (`RGGHD.tex`, lines 714–717):
$(L / 4) \cdot \mathrm{slice}(L / 4) = \mathrm{semiSphereQuarterBound}(d, r, L)$ for
$0 \le L \le r$ and $r > 0$. -/
theorem quarter_mul_semiSphereShadowSlice_eq {d : ℕ} (hd : 1 ≤ d) {r L : ℝ} (hr : 0 < r)
    (hL0 : 0 ≤ L) (hLr : L ≤ r) :
    L / 4 * semiSphereShadowSlice d r L (L / 4) = semiSphereQuarterBound d r L := by
  rw [semiSphereShadowSlice_def, semiSphereQuarterBound_def]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr_ne : r ≠ 0 := hr.ne'
  have hLr1 : (L / r) ^ 2 ≤ 1 := by
    have hdiv : L / r ≤ 1 := (div_le_one hr).mpr hLr
    have hdiv0 : 0 ≤ L / r := div_nonneg hL0 hr.le
    nlinarith
  have hLr0 : 0 ≤ (L / r) ^ 2 := sq_nonneg _
  have hpow : (r ^ 2) ^ (((d : ℝ) - 1) / 2) = r ^ (d - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    have hmul : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]
      ring
    rw [hmul, Real.rpow_natCast]
  have hfac1 : r ^ 2 - (L / 4) ^ 2 = r ^ 2 * (1 - 1 / 16 * (L / r) ^ 2) := by
    field_simp [hr_ne]
    ring
  have hfac2 : r ^ 2 - (L - L / 4) ^ 2 = r ^ 2 * (1 - 9 / 16 * (L / r) ^ 2) := by
    field_simp [hr_ne]
    ring
  rw [hfac1, hfac2, Real.mul_rpow hr2 (by linarith), Real.mul_rpow hr2 (by linarith), hpow]
  ring

/-- Non-asymptotic integral inequality in Lemma 3 (`RGGHD.tex`, lines 710–717):
for $d \ge 1$ and $0 \le L \le r$ with $r > 0$,
$$V^*(L) \ge \frac{L r^{d-1}}{4} V_{d-1}(1)
  \left[ \left(1 - \frac{1}{16}\frac{L^2}{r^2}\right)^{\frac{d-1}{2}} -
    \left(1 - \frac{9}{16}\frac{L^2}{r^2}\right)^{\frac{d-1}{2}} \right].$$ -/
theorem semiSphereQuarterBound_le_semiSphereShadowVolume {d : ℕ} (hd : 1 ≤ d) {r L : ℝ}
    (hr : 0 < r) (hL0 : 0 ≤ L) (hLr : L ≤ r) :
    semiSphereQuarterBound d r L ≤ semiSphereShadowVolume d r L := by
  rw [← quarter_mul_semiSphereShadowSlice_eq hd hr hL0 hLr, semiSphereShadowVolume_def]
  have hcont := continuous_semiSphereShadowSlice hd r L
  have hint1 : IntervalIntegrable (semiSphereShadowSlice d r L) volume 0 (L / 4) :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (semiSphereShadowSlice d r L) volume (L / 4) (L / 2) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsecond_nonneg : 0 ≤ ∫ t in (L / 4)..(L / 2), semiSphereShadowSlice d r L t := by
    refine intervalIntegral.integral_nonneg (by linarith) (fun t ht ↦ ?_)
    exact semiSphereShadowSlice_nonneg hd hLr (by linarith [ht.1]) ht.2
  have hfirst_ge :
      L / 4 * semiSphereShadowSlice d r L (L / 4) ≤
        ∫ t in (0 : ℝ)..(L / 4), semiSphereShadowSlice d r L t := by
    have hconst :
        L / 4 * semiSphereShadowSlice d r L (L / 4) =
          ∫ _t in (0 : ℝ)..(L / 4), semiSphereShadowSlice d r L (L / 4) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) hint1 (fun t ht ↦ ?_)
    exact semiSphereShadowSlice_quarter_le hd hLr ht.1 ht.2
  linarith

/-- The normalized difference quotient
$$\eta(\tau) = \frac{4}{(d - 1) \tau^2}
  \left[ \left(1 - \frac{1}{16} \tau^2\right)^{\frac{d-1}{2}} -
    \left(1 - \frac{9}{16} \tau^2\right)^{\frac{d-1}{2}} \right] - 1$$
measuring the $o((L / r)^2)$ relative remainder in Lemma 3 (`RGGHD.tex`, lines 720–724). -/
noncomputable def semiSphereRelativeError (d : ℕ) (τ : ℝ) : ℝ :=
  if τ = 0 then 0
  else
    4 / (((d : ℝ) - 1) * τ ^ 2) *
      ((1 - 1 / 16 * τ ^ 2) ^ (((d : ℝ) - 1) / 2) -
        (1 - 9 / 16 * τ ^ 2) ^ (((d : ℝ) - 1) / 2)) - 1

/-- The relative error $\eta(\tau)$ in Lemma 3 converges to $0$ as $\tau = L / r \to 0$
(`RGGHD.tex`, lines 720–724). -/
theorem tendsto_semiSphereRelativeError_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (semiSphereRelativeError d) (𝓝 0) (𝓝 0) := by
  let p : ℝ := ((d : ℝ) - 1) / 2
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  let f : ℝ → ℝ := fun u ↦ (1 - 1 / 16 * u) ^ p - (1 - 9 / 16 * u) ^ p
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv1 : HasDerivAt (fun u : ℝ ↦ (1 - 1 / 16 * u) ^ p) (-(1 / 16) * p) 0 := by
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 - 1 / 16 * u) (-(1 / 16)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 16 : ℝ) |>.const_sub 1
    have hr := HasDerivAt.rpow_const (p := p) hinner (Or.inl (by norm_num))
    simpa [mul_comm] using hr
  have hderiv2 : HasDerivAt (fun u : ℝ ↦ (1 - 9 / 16 * u) ^ p) (-(9 / 16) * p) 0 := by
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 - 9 / 16 * u) (-(9 / 16)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (9 / 16 : ℝ) |>.const_sub 1
    have hr := HasDerivAt.rpow_const (p := p) hinner (Or.inl (by norm_num))
    simpa [mul_comm] using hr
  have hderivf : HasDerivAt f (((d : ℝ) - 1) / 4) 0 := by
    have hsub := hderiv1.sub hderiv2
    have hp : -(1 / 16) * p - -(9 / 16) * p = ((d : ℝ) - 1) / 4 := by
      dsimp [p]
      ring
    rwa [hp] at hsub
  have hslope : Tendsto (fun u : ℝ ↦ f u / u) (𝓝[≠] 0) (𝓝 (((d : ℝ) - 1) / 4)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderivf
    simpa [hf0, div_eq_inv_mul] using hs
  let ψ : ℝ → ℝ := fun u ↦ if u = 0 then 0 else 4 / ((d : ℝ) - 1) * (f u / u) - 1
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_nhdsNE : Tendsto ψ (𝓝[≠] 0) (𝓝 (ψ 0)) := by
    rw [hψ0]
    have hmul := (hslope.const_mul (4 / ((d : ℝ) - 1))).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hlim : 4 / ((d : ℝ) - 1) * (((d : ℝ) - 1) / 4) - 1 = 0 := by
      field_simp [hdm1_ne]
      ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    simp [ψ, hu0]
  have hψ_nhds : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have hca : ContinuousAt ψ 0 := continuousWithinAt_compl_self.mp hψ_nhdsNE
    simpa [ContinuousAt, hψ0] using hca
  have hsq : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun τ : ℝ ↦ τ ^ 2 := continuous_id.pow 2
    simpa using hc.tendsto 0
  have hcomp : Tendsto (fun τ : ℝ ↦ ψ (τ ^ 2)) (𝓝 0) (𝓝 0) := hψ_nhds.comp hsq
  refine hcomp.congr (fun τ ↦ ?_)
  by_cases hτ : τ = 0
  · simp [semiSphereRelativeError, ψ, hτ]
  · have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    dsimp [semiSphereRelativeError, ψ, f, p]
    simp only [hτ2, hτ, ↓reduceIte]
    rw [div_mul_eq_div_div]
    ring

/-- **Lemma 3** (`\label{lem:shadow-low-bound}`, `RGGHD.tex`, lines 701–725):
For $d \ge 3$, radius $r > 0$, and center distance $L$ with $0 < L < r$, the semi-hypersphere
shadow volume $V^*(L)$ satisfies
$$V^*(L) \ge \frac{(d-1) \pi^{(d-1)/2} L^d}{16 \Gamma((d+1)/2)}
  \left( 1 + \eta\left(\frac{L}{r}\right) \right),$$
where $\lim_{\tau \to 0} \eta(\tau) = 0$. -/
theorem lem_shadow_low_bound {d : ℕ} (hd : 3 ≤ d) {r L : ℝ} (hL0 : 0 < L) (hLr : L < r) :
    semiSphereLeadingTerm d L * (1 + semiSphereRelativeError d (L / r)) ≤
      semiSphereShadowVolume d r L := by
  have hr : 0 < r := hL0.trans hLr
  have hd1 : 1 ≤ d := by omega
  have hquarter := semiSphereQuarterBound_le_semiSphereShadowVolume hd1 hr hL0.le hLr.le
  refine le_trans ?_ hquarter
  rw [semiSphereLeadingTerm_eq_unitBallVolume hd1, semiSphereQuarterBound_def]
  have hτ : L / r ≠ 0 := div_ne_zero hL0.ne' hr.ne'
  have hd_sub : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have h1 :
      1 + semiSphereRelativeError d (L / r) =
        4 / (((d : ℝ) - 1) * (L / r) ^ 2) *
          ((1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
            (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
    dsimp [semiSphereRelativeError]
    simp only [hτ, ↓reduceIte]
    ring
  rw [h1]
  have hdiff_nonneg :
      0 ≤ (1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
        (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    rw [sub_nonneg]
    have hLr1 : (L / r) ^ 2 ≤ 1 := by
      have hdiv : L / r ≤ 1 := (div_le_one hr).mpr hLr.le
      have hdiv0 : 0 ≤ L / r := div_nonneg hL0.le hr.le
      nlinarith
    have hLr0 : 0 ≤ (L / r) ^ 2 := sq_nonneg _
    have hp : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
    exact Real.rpow_le_rpow (by linarith) (by linarith) hp
  have hpow_le : L ^ d ≤ L ^ 3 * r ^ (d - 3) := by
    have hsplit : d = 3 + (d - 3) := (Nat.add_sub_of_le hd).symm
    conv_lhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hLr.le (d - 3)) (pow_nonneg hL0.le 3)
  have hpow_id : L ^ 3 * r ^ (d - 3) = L * r ^ (d - 1) * (L / r) ^ 2 := by
    have hr_ne : r ≠ 0 := hr.ne'
    have hsplit1 : d - 1 = (d - 3) + 2 := by omega
    rw [hsplit1, pow_add, div_pow]
    field_simp [hr_ne]
  have hL_le : L ^ d ≤ L * r ^ (d - 1) * (L / r) ^ 2 := hpow_le.trans_eq hpow_id
  have halg :
      ((d : ℝ) - 1) / 16 * unitBallVolume (d - 1) * (L * r ^ (d - 1) * (L / r) ^ 2) *
          (4 / (((d : ℝ) - 1) * (L / r) ^ 2) *
            ((1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
              (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2))) =
        L * r ^ (d - 1) / 4 * unitBallVolume (d - 1) *
          ((1 - 1 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2) -
            (1 - 9 / 16 * (L / r) ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
    have hτ2 : (L / r) ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    field_simp [hdm1_ne, hτ2]
    ring
  rw [← halg]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · refine mul_le_mul_of_nonneg_left hL_le ?_
    exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) (unitBallVolume_pos (d - 1)).le
  · refine mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
      hdiff_nonneg

end Papers.arxiv_2507_11879
