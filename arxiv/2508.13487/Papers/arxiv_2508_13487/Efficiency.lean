module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Giovanni Giacomin, Enrico
   Valdinoci, "The Lévy flight foraging hypothesis: comparison between stationary distributions
   and anomalous diffusion", arXiv:2508.13487, https://arxiv.org/abs/2508.13487. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_13487.FractionalHeat

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Efficiency Functionals, Plancherel Identity, and Domain Scaling

This module defines the uniform prey/forager densities, domain dilation $\Omega_r = r \cdot \Omega$,
foraging efficiency functionals $\mathcal{J}^\Omega(s, T)$ and $\mathcal{J}(s, T; p)$, the
auxiliary profile functions $\sigma(x) = \frac{1 - e^{-x}}{x}$ and
$\theta(x) = -x\sigma'(x) = \frac{1 - e^{-x}(x+1)}{x}$, and proves the Plancherel
representation and dilation scaling formulas.

## Main declarations

* `Papers.arxiv_2508_13487.uniformDensity`, `Papers.arxiv_2508_13487.dilateSet`:
  normalized uniform density $\chi_\Omega / |\Omega|$ and dilated set $r \Omega$.
* `Papers.arxiv_2508_13487.efficiency`, `Papers.arxiv_2508_13487.stationaryEfficiency`,
  `Papers.arxiv_2508_13487.uniformDiffusiveEfficiency`,
  `Papers.arxiv_2508_13487.l2Efficiency`, `Papers.arxiv_2508_13487.renormEfficiency`:
  general, stationary, uniform-diffusive, $L^2$, and renormalized efficiency functionals.
* `Papers.arxiv_2508_13487.sigma`, `Papers.arxiv_2508_13487.sigmaDeriv`,
  `Papers.arxiv_2508_13487.theta`: auxiliary kernel profiles and their global calculus bounds.
* `Papers.arxiv_2508_13487.l2Efficiency_eq_plancherel`,
  `Papers.arxiv_2508_13487.l2Efficiency_eq_integral_sigma`,
  `Papers.arxiv_2508_13487.l2Efficiency_eq_integral_div`,
  `Papers.arxiv_2508_13487.l2Efficiency_eq_efficiency`:
  Plancherel representation and time-integrated forms of the efficiency functional.
* `Papers.arxiv_2508_13487.uniformDiffusiveEfficiency_dilate`,
  `Papers.arxiv_2508_13487.uniformDiffusiveEfficiency_dilate_eq_renormEfficiency`:
  dilation scaling of $\mathcal{J}^{\Omega_r}(s, T)$ and its relation to $g(s, r, T)$
  (preserving the $|\Omega|^{-2}$ normalization factor omitted in Appendix A of the source).

## Source correspondence

* `STATIONARY_REVISED.tex` (`arXiv:2508.13487`):
  * Equations `\eqref{EFFIFU9z123}`, `\eqref{16BIS-02ojf3egn}`, `\eqref{234dpG25ictudwf23re}`:
    efficiency functionals.
  * Theorem `0ojrt9-43hgoiuf6hb7v65yTHMSMD`, equation
    `\eqref{0ojrt9-43hgoiuf6hb7v65yc70bv65bvcnonyTDv8y4bv45ybv}`, `\eqref{OJSLndDERO}`,
    `\eqref{mo-23refvchguq00}`: Plancherel identity and $\sigma$.
  * Appendix A, `\eqref{gre-yner4=99}`, `\eqref{defthetacvgt}`, `\eqref{nhqwp01}` (repaired),
    `\eqref{gbre}`, `\eqref{inveiowr55p0987698}`: dilation scaling and $\theta$ bounds.

## Formalization Notes

* Equation `\eqref{fdscfre333}` and `\eqref{nhqwp01}` (lines 1062 and 1070) omit the factor
  $|\Omega|^{-2}$ when passing from $p_\Omega = \chi_\Omega / |\Omega|$ to
  $\widehat{\chi}_\Omega$; `uniformDiffusiveEfficiency_dilate_eq_renormEfficiency` records the
  exact identity $\mathcal{J}^{\Omega_r}(s, T) = r^{-n} |\Omega|^{-2} g(s, r, T)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

/-! ### Uniform Densities and Domain Dilations -/

section UniformAndDilation

variable {n : ℕ}

/-- Normalized uniform probability density $p_\Omega(x) = \chi_\Omega(x) / |\Omega|$ on
$\mathbb{R}^n$ (taking value $0$ when $|\Omega| = 0$ or $|\Omega| = \infty$). -/
def uniformDensity (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume.real Ω)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `uniformDensity`. -/
theorem uniformDensity_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    uniformDensity n Ω x = (volume.real Ω)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
  unfold uniformDensity; rfl

@[simp]
theorem uniformDensity_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    uniformDensity n Ω x = (volume.real Ω)⁻¹ := by
  simp [uniformDensity_def, hx]

@[simp]
theorem uniformDensity_of_notMem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω) :
    uniformDensity n Ω x = 0 := by
  simp [uniformDensity_def, hx]

theorem uniformDensity_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ uniformDensity n Ω x := by
  by_cases hx : x ∈ Ω <;> simp [hx, inv_nonneg.mpr measureReal_nonneg]

theorem uniformDensity_le_inv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : uniformDensity n Ω x ≤ (volume.real Ω)⁻¹ := by
  by_cases hx : x ∈ Ω <;> simp [hx, inv_nonneg.mpr measureReal_nonneg]

theorem integrable_uniformDensity {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩtop : volume Ω ≠ ⊤) : Integrable (uniformDensity n Ω) := by
  have heq : uniformDensity n Ω = fun x ↦ (volume.real Ω)⁻¹ • Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; rw [uniformDensity_def, smul_eq_mul]
  rw [heq]
  exact ((integrable_indicator_iff hΩ).mpr
    (integrableOn_const (C := (1 : ℝ)) hΩtop)).smul (volume.real Ω)⁻¹

theorem memLp_uniformDensity {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩtop : volume Ω ≠ ⊤) : MemLp (uniformDensity n Ω) 2 volume := by
  have heq : uniformDensity n Ω = fun x ↦ (volume.real Ω)⁻¹ • Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; rw [uniformDensity_def, smul_eq_mul]
  rw [heq]
  have h1 : MemLp (Ω.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hΩ.nullMeasurableSet (1 : ℝ) (Or.inr hΩtop)
  exact h1.const_smul (volume.real Ω)⁻¹

theorem integral_uniformDensity_eq_one {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩpos : 0 < volume Ω) (hΩtop : volume Ω ≠ ⊤) :
    ∫ x, uniformDensity n Ω x = 1 := by
  have hrpos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' hΩtop
  have heq : uniformDensity n Ω = fun x ↦ (volume.real Ω)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x :=
    funext (uniformDensity_def n Ω)
  have hind : (fun x ↦ Ω.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x) =
      Ω.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
  rw [heq, integral_const_mul, hind, integral_indicator_one hΩ, inv_mul_cancel₀ hrpos.ne']

/-- Dilation $\Omega_r = \{ r x : x \in \Omega \}$ of a set $\Omega \subset \mathbb{R}^n$ by
factor $r \in \mathbb{R}$. -/
def dilateSet {n : ℕ} (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  r • Ω

/-- Definitional unfolding of `dilateSet`. -/
theorem dilateSet_def (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    dilateSet r Ω = r • Ω := by
  unfold dilateSet; rfl

@[simp]
theorem mem_dilateSet_iff {r : ℝ} (hr : r ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ dilateSet r Ω ↔ r⁻¹ • y ∈ Ω := by
  rw [dilateSet_def]
  exact mem_smul_set_iff_inv_smul_mem₀ hr Ω y

theorem measurableSet_dilateSet {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (r : ℝ) : MeasurableSet (dilateSet r Ω) := by
  rw [dilateSet_def]
  exact hΩ.const_smul₀ r

theorem volume_dilateSet {r : ℝ} (hr : 0 ≤ r) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    volume (dilateSet r Ω) = ENNReal.ofReal (r ^ n) * volume Ω := by
  rw [dilateSet_def, Measure.addHaar_smul_of_nonneg volume hr Ω, finrank_euclideanSpace_fin]

theorem volume_real_dilateSet {r : ℝ} (hr : 0 ≤ r) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (dilateSet r Ω) = r ^ n * volume.real Ω := by
  simp only [Measure.real, volume_dilateSet hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr n)]

theorem uniformDensity_dilate {r : ℝ} (hr : 0 < r) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    uniformDensity n (dilateSet r Ω) x = (r ^ n)⁻¹ * uniformDensity n Ω (r⁻¹ • x) := by
  by_cases hx : x ∈ dilateSet r Ω
  · have hx' : r⁻¹ • x ∈ Ω := (mem_dilateSet_iff hr.ne' Ω x).mp hx
    simp only [uniformDensity_of_mem hx, uniformDensity_of_mem hx',
      volume_real_dilateSet hr.le, mul_inv]
  · have hx' : r⁻¹ • x ∉ Ω := by rwa [← mem_dilateSet_iff hr.ne' Ω x]
    simp [hx, hx']

theorem fourier_uniformDensity_dilate {r : ℝ} (hr : 0 < r) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ (uniformDensity n (dilateSet r Ω) x : ℂ)) ξ =
      𝓕 (fun x ↦ (uniformDensity n Ω x : ℂ)) (r • ξ) := by
  have heq : (fun x ↦ (uniformDensity n (dilateSet r Ω) x : ℂ)) =
      fun x ↦ (((r ^ n)⁻¹ : ℝ) : ℂ) • (uniformDensity n Ω (r⁻¹ • x) : ℂ) := by
    ext x
    rw [uniformDensity_dilate hr Ω x, Complex.ofReal_mul, smul_eq_mul]
  rw [heq]
  have hsmul : 𝓕 (fun x ↦ (((r ^ n)⁻¹ : ℝ) : ℂ) • (uniformDensity n Ω (r⁻¹ • x) : ℂ)) ξ =
      (((r ^ n)⁻¹ : ℝ) : ℂ) • 𝓕 (fun x ↦ (uniformDensity n Ω (r⁻¹ • x) : ℂ)) ξ := by
    simp_rw [Real.fourier_eq, smul_comm (𝐞 (-⟪_, ξ⟫_ℝ))]
    exact integral_smul _ _
  rw [hsmul, TauCeti.fourier_comp_smul (fun x ↦ (uniformDensity n Ω x : ℂ)) r⁻¹ ξ,
    finrank_euclideanSpace_fin, inv_inv]
  have habs : |(r⁻¹) ^ n|⁻¹ = r ^ n := by
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n), inv_pow, inv_inv]
  rw [habs, smul_eq_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_pos hr n).ne', Complex.ofReal_one, one_mul]

/-- If $1 \le n$, singletons have Lebesgue measure zero on $\mathbb{R}^n$. -/
theorem volume_singleton_eq_zero (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have h0 : volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 := by
    have hsmul : (2 : ℝ) • ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = {0} := by
      ext y; simp
    have hvol := Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
      zero_le_two {(0 : EuclideanSpace ℝ (Fin n))}
    rw [hsmul, finrank_euclideanSpace_fin] at hvol
    have hlt : volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one)))
    have hreal := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
    have hnn : 0 ≤ (volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)).toReal :=
      ENNReal.toReal_nonneg
    have hzero : (volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)).toReal = 0 := by nlinarith
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hlt
  have hpre : ({x} : Set (EuclideanSpace ℝ (Fin n))) = (fun y ↦ (-x) + y) ⁻¹' {0} := by
    ext y; simp [eq_comm]
  rw [hpre, MeasureTheory.measure_preimage_add]
  exact h0

end UniformAndDilation

/-! ### Auxiliary Profiles $\sigma$ and $\theta$ -/

section Profiles

/-- The time-integrated decay profile $\sigma(x) = \frac{1 - e^{-x}}{x}$ for $x \ne 0$,
continuously extended by $\sigma(0) = 1$. -/
def sigma (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.exp (-x)) / x

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (x : ℝ) : sigma x = if x = 0 then 1 else (1 - Real.exp (-x)) / x := by
  unfold sigma; rfl

@[simp]
theorem sigma_zero : sigma 0 = 1 := by
  simp [sigma_def]

theorem sigma_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sigma x = (1 - Real.exp (-x)) / x := by
  simp [sigma_def, hx]

theorem sigma_pos {x : ℝ} (hx : 0 ≤ x) : 0 < sigma x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [sigma_of_ne_zero hpos.ne']
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))) hpos

theorem sigma_le_one {x : ℝ} (hx : 0 ≤ x) : sigma x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [sigma_of_ne_zero hpos.ne', div_le_one hpos]
    linarith [Real.add_one_le_exp (-x)]

theorem continuousOn_sigma_Ici : ContinuousOn sigma (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
  · have hslope : Tendsto (slope (fun u : ℝ ↦ -Real.exp (-u)) 0) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp.fun_neg
      exact hasDerivAt_iff_tendsto_slope.mp hd
    have hev : ∀ᶠ y in 𝓝[≠] (0 : ℝ), sigma y = slope (fun u : ℝ ↦ -Real.exp (-u)) 0 y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_compl_iff, mem_singleton_iff] at hy
      rw [sigma_of_ne_zero hy, slope_def_field]
      simp only [neg_zero, Real.exp_zero, sub_zero]
      ring
    have ht0 : Tendsto sigma (𝓝[≠] 0) (𝓝 1) := hslope.congr' (hev.mono fun _ h ↦ h.symm)
    rw [ContinuousWithinAt,
      show Ici (0 : ℝ) = {(0 : ℝ)} ∪ Ioi 0 by ext; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_union]
    refine tendsto_sup.mpr ⟨by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds sigma 0, ?_⟩
    rw [sigma_zero]
    exact ht0.mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)
  · have hc : ContinuousAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) x := by
      have hexp : ContinuousAt (fun y : ℝ ↦ Real.exp (-y)) x :=
        (Real.continuous_exp.comp continuous_neg).continuousAt
      exact (continuousAt_const.fun_sub hexp).div continuousAt_id hpos.ne'
    have hev : (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) =ᶠ[𝓝 x] sigma := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact (sigma_of_ne_zero (ne_of_gt hy)).symm
    exact (hc.congr hev).continuousWithinAt

/-- Auxiliary derivative of `sigma`: $\sigma'(x) = \frac{e^{-x}(x + 1) - 1}{x^2}$ for $x \ne 0$
and $\sigma'(0) = -1/2$. -/
def sigmaDeriv (x : ℝ) : ℝ :=
  if x = 0 then -(1 / 2 : ℝ) else (Real.exp (-x) * (x + 1) - 1) / x ^ 2

/-- Definitional unfolding of `sigmaDeriv`. -/
theorem sigmaDeriv_def (x : ℝ) :
    sigmaDeriv x = if x = 0 then -(1 / 2 : ℝ) else (Real.exp (-x) * (x + 1) - 1) / x ^ 2 := by
  unfold sigmaDeriv; rfl

theorem sigmaDeriv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sigmaDeriv x = (Real.exp (-x) * (x + 1) - 1) / x ^ 2 := by
  simp [sigmaDeriv_def, hx]

theorem hasDerivAt_sigma_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sigma (sigmaDeriv x) x := by
  have hq : HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / y)
      ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x := by
    have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x).neg.exp
    exact hnum.div (hasDerivAt_id x) hx
  have hval : (Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2 = sigmaDeriv x := by
    rw [sigmaDeriv_of_ne_zero hx]; ring
  rw [hval] at hq
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds hx] with y hy
  exact sigma_of_ne_zero hy

private lemma one_sub_exp_neg_mul_add_one_nonneg (x : ℝ) :
    0 ≤ 1 - Real.exp (-x) * (x + 1) := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma one_sub_exp_neg_mul_add_one_lt {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.exp (-x) * (x + 1) := by
  have h1 : x + 1 < Real.exp x := by
    have hsm : StrictMonoOn (fun v : ℝ ↦ Real.exp v - v - 1) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu ↦ by
        rw [interior_Ici] at hu
        have hdu : HasDerivAt (fun v : ℝ ↦ Real.exp v - v - 1) (Real.exp u - 1) u := by
          simpa using
            ((hasDerivAt_id u).exp.fun_sub (hasDerivAt_id u)).fun_sub (hasDerivAt_const u (1 : ℝ))
        rw [hdu.deriv, sub_pos, Real.one_lt_exp_iff]
        exact mem_Ioi.mp hu
    have hlt := hsm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact hx.le) hx
    simp only [Real.exp_zero, sub_zero, sub_self] at hlt
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma one_sub_exp_neg_mul_add_one_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) * (x + 1) ≤ x ^ 2 / 2 := by
  have hanti : AntitoneOn (fun u : ℝ ↦ 1 - Real.exp (-u) * (u + 1) - u ^ 2 / 2) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hd : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-v) * (v + 1) - v ^ 2 / 2)
        (u * (Real.exp (-u) - 1)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v) * (v + 1))
          ((-Real.exp (-u)) * (u + 1) + Real.exp (-u) * 1) u := by
        simpa using
          (hasDerivAt_id u).neg.exp.fun_mul ((hasDerivAt_id u).fun_add (hasDerivAt_const u (1 : ℝ)))
      have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        simpa using ((hasDerivAt_pow 2 u).div_const 2)
      refine ((hasDerivAt_const u (1 : ℝ)).fun_sub h1 |>.fun_sub h2).congr_deriv ?_
      ring
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hu_pos.le
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)))
  have h0 := hanti (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact hx) hx
  simp only [neg_zero, Real.exp_zero, zero_add, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0
  linarith

private lemma one_add_sq_half_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hmono : MonotoneOn (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hd : HasDerivAt (fun v : ℝ ↦ Real.exp v - (1 + v + v ^ 2 / 2))
        (Real.exp u - (1 + u)) u := by
      have h2 : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2 / 2) (1 + u) u := by
        have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
          simpa using (hasDerivAt_pow 2 u).div_const 2
        simpa using ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).fun_add hpow
      simpa using (hasDerivAt_id u).exp.fun_sub h2
    rw [hd.deriv, sub_nonneg]
    linarith [Real.add_one_le_exp u]
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact hx) hx
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

theorem sigmaDeriv_nonpos {x : ℝ} (hx : 0 ≤ x) : sigmaDeriv x ≤ 0 := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [sigmaDeriv_def]; norm_num
  · rw [sigmaDeriv_of_ne_zero hpos.ne']
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [one_sub_exp_neg_mul_add_one_nonneg x]) (sq_nonneg x)

theorem sigmaDeriv_neg {x : ℝ} (hx : 0 < x) : sigmaDeriv x < 0 := by
  rw [sigmaDeriv_of_ne_zero hx.ne']
  exact div_neg_of_neg_of_pos (by linarith [one_sub_exp_neg_mul_add_one_lt hx]) (sq_pos_of_pos hx)

theorem abs_sigmaDeriv_le_half {x : ℝ} (hx : 0 ≤ x) : |sigmaDeriv x| ≤ 1 / 2 := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [sigmaDeriv_def]; norm_num
  · rw [abs_of_nonpos (sigmaDeriv_nonpos hpos.le), sigmaDeriv_of_ne_zero hpos.ne',
      ← neg_div, div_le_iff₀ (sq_pos_of_pos hpos)]
    linarith [one_sub_exp_neg_mul_add_one_le_half_sq hpos.le]

/-- The auxiliary function $\theta(x) = -x \sigma'(x) = \frac{1 - e^{-x}(x+1)}{x}$ for $x \ne 0$,
continuously extended by $\theta(0) = 0$. -/
def theta (x : ℝ) : ℝ :=
  if x = 0 then 0 else (1 - Real.exp (-x) * (x + 1)) / x

/-- Definitional unfolding of `theta`. -/
theorem theta_def (x : ℝ) :
    theta x = if x = 0 then 0 else (1 - Real.exp (-x) * (x + 1)) / x := by
  unfold theta; rfl

@[simp]
theorem theta_zero : theta 0 = 0 := by
  simp [theta_def]

theorem theta_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    theta x = (1 - Real.exp (-x) * (x + 1)) / x := by
  simp [theta_def, hx]

theorem theta_eq_neg_mul_sigmaDeriv (x : ℝ) : theta x = -x * sigmaDeriv x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [theta_of_ne_zero hx, sigmaDeriv_of_ne_zero hx]
    field_simp; ring

theorem theta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ theta x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [theta_of_ne_zero hpos.ne']
    exact div_nonneg (one_sub_exp_neg_mul_add_one_nonneg x) hpos.le

theorem theta_pos {x : ℝ} (hx : 0 < x) : 0 < theta x := by
  rw [theta_of_ne_zero hx.ne']
  exact div_pos (one_sub_exp_neg_mul_add_one_lt hx) hx

theorem theta_le_half_mul {x : ℝ} (hx : 0 ≤ x) : theta x ≤ x / 2 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [theta_of_ne_zero hpos.ne', div_le_iff₀ hpos]
    linarith [one_sub_exp_neg_mul_add_one_le_half_sq hpos.le]

theorem theta_le_inv {x : ℝ} (hx : 0 < x) : theta x ≤ x⁻¹ := by
  rw [theta_of_ne_zero hx.ne', ← one_div, div_le_div_iff_of_pos_right hx]
  have hnonneg : 0 ≤ Real.exp (-x) * (x + 1) := mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith

theorem theta_le_one {x : ℝ} (hx : 0 ≤ x) : theta x ≤ 1 := by
  by_cases hx2 : x ≤ 2
  · exact (theta_le_half_mul hx).trans (by linarith)
  · have hpos : 0 < x := by linarith
    refine (theta_le_inv hpos).trans ?_
    rw [inv_le_one_iff₀]; right; linarith

theorem half_inv_le_theta {x : ℝ} (hx : 3 ≤ x) : (2 * x)⁻¹ ≤ theta x := by
  have hpos : 0 < x := by linarith
  rw [theta_of_ne_zero hpos.ne', ← one_div, div_le_div_iff₀ (by linarith) hpos]
  have hexp := one_add_sq_half_le_exp (show 0 ≤ x by linarith)
  have hmul : (x + 1) * Real.exp (-x) ≤ (x + 1) / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hexp
  have hhalf : (x + 1) / (1 + x + x ^ 2 / 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hbound : 1 - Real.exp (-x) * (x + 1) ≥ 1 / 2 := by
    rw [mul_comm]; linarith [hmul.trans hhalf]
  nlinarith

theorem half_mul_exp_neg_le_theta {x : ℝ} (hx : 0 ≤ x) :
    x / 2 * Real.exp (-x) ≤ theta x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [theta_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    have hexp := one_add_sq_half_le_exp hpos.le
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    nlinarith [mul_comm (Real.exp (-x)) (x + 1)]

end Profiles

/-! ### Efficiency Functionals, Plancherel Representation, and Scaling -/

section EfficiencyDefs

variable {n : ℕ}

/-- General foraging efficiency functional $\frac{1}{T} \int_0^T \int_{\mathbb{R}^n}
u(t, x) p(t, x)\,dx\,dt$ (`\eqref{EFFIFU9z123}`). -/
def efficiency (n : ℕ) (u p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, u t x * p t x

/-- Definitional unfolding of `efficiency`. -/
theorem efficiency_def (n : ℕ) (u p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) :
    efficiency n u p T = T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, u t x * p t x := by
  unfold efficiency; rfl

/-- Efficiency of a stationary forager $u_0$ against a stationary prey $p$. -/
def stationaryEfficiency (n : ℕ) (u₀ p : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) : ℝ :=
  efficiency n (fun _ x ↦ u₀ x) (fun _ x ↦ p x) T

/-- Definitional unfolding of `stationaryEfficiency`. -/
theorem stationaryEfficiency_def (n : ℕ) (u₀ p : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) :
    stationaryEfficiency n u₀ p T = efficiency n (fun _ x ↦ u₀ x) (fun _ x ↦ p x) T := by
  unfold stationaryEfficiency; rfl

theorem stationaryEfficiency_eq_integral {u₀ p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    (hT : 0 < T) :
    stationaryEfficiency n u₀ p T = ∫ x, u₀ x * p x := by
  rw [stationaryEfficiency_def, efficiency_def, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

/-- Diffusive efficiency functional $\mathcal{J}^\Omega(s, T) = \frac{1}{T} \int_0^T
\int_{\mathbb{R}^n} u_{s,\Omega}(t, x) p_\Omega(x)\,dx\,dt$ (`\eqref{16BIS-02ojf3egn}`). -/
def uniformDiffusiveEfficiency (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s T : ℝ) : ℝ :=
  efficiency n (diffusiveForager n s (uniformDensity n Ω)) (fun _ x ↦ uniformDensity n Ω x) T

/-- Definitional unfolding of `uniformDiffusiveEfficiency`. -/
theorem uniformDiffusiveEfficiency_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s T : ℝ) :
    uniformDiffusiveEfficiency n Ω s T =
      efficiency n (diffusiveForager n s (uniformDensity n Ω))
        (fun _ x ↦ uniformDensity n Ω x) T := by
  unfold uniformDiffusiveEfficiency; rfl

/-- Unnormalized $L^2$ diffusive efficiency $\int_0^T \mathrm{Re}\langle p, u_p(t)\rangle_{L^2}\,dt$
(`\eqref{234dpG25ictudwf23re}`) for $p \in L^2(\mathbb{R}^n, \mathbb{C})$. -/
def l2Efficiency (n : ℕ) (s T : ℝ)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  ∫ t in (0 : ℝ)..T, (inner ℂ p (fractionalHeatEvolution n s t p)).re

/-- Definitional unfolding of `l2Efficiency`. -/
theorem l2Efficiency_def (n : ℕ) (s T : ℝ)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l2Efficiency n s T p =
      ∫ t in (0 : ℝ)..T, (inner ℂ p (fractionalHeatEvolution n s t p)).re := by
  unfold l2Efficiency; rfl

/-- Renormalized efficiency integral $g(s, r, T) = \int_{\mathbb{R}^n}
\sigma\bigl(T r^{-2s} (2\pi \|\xi\|)^{2s}\bigr) |\widehat{\chi}_\Omega(\xi)|^2\,d\xi$. -/
def renormEfficiency (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s r T : ℝ) : ℝ :=
  ∫ ξ, sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
    ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2

/-- Definitional unfolding of `renormEfficiency`. -/
theorem renormEfficiency_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (s r T : ℝ) :
    renormEfficiency n Ω s r T =
      ∫ ξ, sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
  unfold renormEfficiency; rfl

end EfficiencyDefs

section PlancherelAndScaling

variable {n : ℕ}

private lemma integrable_norm_sq_fourier
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) :=
  ((Lp.memLp (𝓕 p)).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
    (ae_of_all _ fun ξ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])

private lemma inner_fractionalHeatEvolution_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (inner ℂ p (fractionalHeatEvolution n s t p)).re =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) * t) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  rw [fractionalHeatEvolution_def, Lp.inner_fourierMultiplierCLM_apply]
  have hint_sym : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (fractionalHeatSymbolLTop n s t : _ → ℂ) ξ *
        inner ℂ ((𝓕 p : Lp ℂ 2 volume) ξ) ((𝓕 p : Lp ℂ 2 volume) ξ)) := by
    refine ((integrable_norm_sq_fourier p).const_mul 1).mono' ?_ ?_
    · exact ((Lp.aestronglyMeasurable (fractionalHeatSymbolLTop n s t)).mul
        ((Lp.aestronglyMeasurable (𝓕 p)).inner (Lp.aestronglyMeasurable (𝓕 p))))
    · filter_upwards [coeFn_fractionalHeatSymbolLTop (n := n) hs ht] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (FractionalEvolution.fractionalHeatSymbol_nonneg n s t ξ),
        RCLike.inner_apply, Complex.mul_conj', norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), one_mul]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (FractionalEvolution.fractionalHeatSymbol_le_one n s ht ξ)
  change Complex.reCLM (∫ ξ : EuclideanSpace ℝ (Fin n),
      (fractionalHeatSymbolLTop n s t : _ → ℂ) ξ *
        inner ℂ ((𝓕 p : Lp ℂ 2 volume) ξ) ((𝓕 p : Lp ℂ 2 volume) ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm hint_sym]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fractionalHeatSymbolLTop (n := n) hs ht] with ξ hξ
  rw [hξ, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re,
    FractionalEvolution.fractionalHeatSymbol_apply]
  congr 2; ring

/-- **Theorem 3.5 (Part 1)**: Plancherel representation of the $L^2$ diffusive efficiency
functional (`\eqref{0ojrt9-43hgoiuf6hb7v65yc70bv65bvcnonyTDv8y4bv45ybv}`):
for any $s \ge 0$, $T \ge 0$, and $p \in L^2(\mathbb{R}^n, \mathbb{C})$,
$$\int_0^T \mathrm{Re}\langle p, u_p(t)\rangle_{L^2}\,dt =
  \int_0^T \int_{\mathbb{R}^n} e^{-(2\pi|\xi|)^{2s} t} |\widehat{p}(\xi)|^2\,d\xi\,dt.$$ -/
theorem l2Efficiency_eq_plancherel {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l2Efficiency n s T p =
      ∫ t in (0 : ℝ)..T, ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) * t) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  rw [l2Efficiency_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  exact inner_fractionalHeatEvolution_eq hs ht.1 p

/-- Time integral of the decaying exponential $e^{-a t}$ on $[0, T]$ equals $T \sigma(T a)$ for
all $a \ge 0$ and $T \ge 0$. -/
theorem intervalIntegral_exp_neg_mul {a T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-a * t) = T * sigma (T * a) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hT0 : T = 0
    · subst hT0; simp
    · have hTa : T * a ≠ 0 := mul_ne_zero hT0 ha
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun τ ↦ -(a⁻¹) * Real.exp (-a * τ)) (Real.exp (-a * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun τ : ℝ ↦ -a * τ) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        refine (hlin.exp.const_mul (-(a⁻¹))).congr_deriv ?_
        field_simp [ha]
      have hint : IntervalIntegrable (fun τ ↦ Real.exp (-a * τ)) volume 0 T :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sigma_of_ne_zero hTa]
      simp only [mul_zero, Real.exp_zero]
      field_simp [ha, hT0]
      ring

/-- Time-integrated Plancherel form of `l2Efficiency` in terms of `sigma`:
$$\int_0^T \mathrm{Re}\langle p, u_p(t)\rangle_{L^2}\,dt =
  T \int_{\mathbb{R}^n} \sigma\bigl(T(2\pi|\xi|)^{2s}\bigr) |\widehat{p}(\xi)|^2\,d\xi.$$ -/
theorem l2Efficiency_eq_integral_sigma {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l2Efficiency n s T p =
      T * ∫ ξ : EuclideanSpace ℝ (Fin n),
        sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  rw [l2Efficiency_eq_plancherel hs hT p, intervalIntegral.integral_of_le hT]
  set F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    Real.exp (-(2 * Real.pi * ‖q.2‖) ^ (2 * s) * q.1) * ‖(𝓕 p : Lp ℂ 2 volume) q.2‖ ^ 2
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    have hcont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(2 * Real.pi * ‖q.2‖) ^ (2 * s) * q.1)) := by
      have ha : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (2 * Real.pi * ‖q.2‖) ^ (2 * s)) :=
        ((continuous_const.mul continuous_norm).comp continuous_snd).rpow_const
          fun _ ↦ Or.inr (by positivity)
      exact Real.continuous_exp.comp (ha.neg.mul continuous_fst)
    exact hcont.aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable (𝓕 p)).norm.pow 2).comp_snd)
  have hF_int : Integrable F
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod]
    · have hbd : ∀ t ∈ Ioc (0 : ℝ) T,
          (∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖F (t, ξ)‖ₑ) ≤
            ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2‖ₑ := fun t ht ↦ by
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
        have hpos : 0 ≤ F (t, ξ) :=
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (sq_nonneg _)]
        refine mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr ?_)
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.rpow_nonneg (by positivity) (2 * s))) ht.1.le
      have hfin_inner : (∫⁻ ξ : EuclideanSpace ℝ (Fin n),
          ‖‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2‖ₑ) < ⊤ := (integrable_norm_sq_fourier p).hasFiniteIntegral
      calc ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖F (t, ξ)‖ₑ
          ≤ ∫⁻ _ in Ioc (0 : ℝ) T,
              ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2‖ₑ :=
            setLIntegral_mono' measurableSet_Ioc hbd
        _ = (∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2‖ₑ) *
              volume (Ioc (0 : ℝ) T) := by rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top hfin_inner measure_Ioc_lt_top
    · exact hF_meas.eNorm
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (∫ t in Ioc (0 : ℝ) T,
        Real.exp (-(2 * Real.pi * ‖ξ‖) ^ (2 * s) * t) *
          ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) =
        (T * sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) *
          ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := fun ξ ↦ by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hT, intervalIntegral_exp_neg_mul hT]
  simp_rw [hinner, mul_assoc, integral_const_mul]

/-- Explicit quotient form `\eqref{OJSLndDERO}` of `l2Efficiency` for $1 \le n$, $s \ge 0$,
and $T \ge 0$. -/
theorem l2Efficiency_eq_integral_div (hn : 0 < n) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l2Efficiency n s T p = ∫ ξ : EuclideanSpace ℝ (Fin n),
      ((1 - Real.exp (-T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
        (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  rw [l2Efficiency_eq_integral_sigma hs hT p, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simpa [not_ne_iff, Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
  filter_upwards [hne] with ξ hξ
  have ha_pos : 0 < (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ)) _
  by_cases hT0 : T = 0
  · subst hT0; simp
  · rw [sigma_of_ne_zero (mul_ne_zero hT0 ha_pos.ne')]
    have hT_ne : T ≠ 0 := hT0
    have ha_ne : (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≠ 0 := ha_pos.ne'
    calc T * ((1 - Real.exp (-(T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))) /
            (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
        = (T * ((1 - Real.exp (-T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
            (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
          ring_nf
      _ = ((1 - Real.exp (-T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
            (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
          congr 1; field_simp

/-- Bridge between spatial `efficiency` (via `diffusiveForager`) and `l2Efficiency` for any
real-valued $p_0 \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, $s \in [0, 1]$, and $T > 0$. -/
theorem l2Efficiency_eq_efficiency {s T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hT : 0 < T)
    {p₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hp₁ : Integrable p₀) (hp₂ : MemLp p₀ 2 volume) :
    l2Efficiency n s T ((Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p₀)) =
      T * efficiency n (diffusiveForager n s p₀) (fun _ x ↦ p₀ x) T := by
  set pC : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p₀)
  rw [efficiency_def, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, l2Efficiency_def,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht_pos : 0 < t := ht.1
  rw [L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(pC : _ → ℂ) x,
      (fractionalHeatEvolution n s t pC : _ → ℂ) x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner pC (fractionalHeatEvolution n s t pC))]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.ofRealCLM.comp_memLp' hp₂).coeFn_toLp,
    coeFn_fractionalHeatEvolution_eq_diffusiveForager hs₀ hs₁ ht_pos hp₁ hp₂] with x hx1 hx2
  rw [hx1, hx2, Function.comp_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re, mul_comm]

theorem fourier_uniformDensity_eq (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ (uniformDensity n Ω x : ℂ)) ξ =
      ((volume.real Ω)⁻¹ : ℂ) * 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ := by
  have heq : (fun x ↦ (uniformDensity n Ω x : ℂ)) =
      fun x ↦ ((volume.real Ω)⁻¹ : ℂ) • Ω.indicator (fun _ ↦ (1 : ℂ)) x := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [heq]
  simp_rw [Real.fourier_eq, smul_comm (𝐞 (-⟪_, ξ⟫_ℝ))]
  exact integral_smul _ _

theorem uniformDiffusiveEfficiency_eq_renorm {s T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩtop : volume Ω ≠ ⊤) :
    uniformDiffusiveEfficiency n Ω s T =
      (volume.real Ω)⁻¹ ^ 2 * renormEfficiency n Ω s 1 T := by
  set p₀ := uniformDensity n Ω
  have hp₁ : Integrable p₀ := integrable_uniformDensity hΩ hΩtop
  have hp₂ : MemLp p₀ 2 volume := memLp_uniformDensity hΩ hΩtop
  set pC : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p₀)
  have h1 := l2Efficiency_eq_efficiency hs₀ hs₁ hT hp₁ hp₂
  have h2 := l2Efficiency_eq_integral_sigma hs₀ hT.le pC
  have hlhs : T * uniformDiffusiveEfficiency n Ω s T =
      T * ((volume.real Ω)⁻¹ ^ 2 * renormEfficiency n Ω s 1 T) := by
    rw [uniformDiffusiveEfficiency_def, ← h1, h2, renormEfficiency_def]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hpC₁ : Integrable (Complex.ofRealCLM ∘ p₀) := Complex.ofRealCLM.integrable_comp hp₁
    have hpC₂ : MemLp (Complex.ofRealCLM ∘ p₀) 2 volume := Complex.ofRealCLM.comp_memLp' hp₂
    filter_upwards [hpC₁.coeFn_fourier_toLp hpC₂] with ξ hξ
    rw [hξ, Function.comp_def]
    change _ * ‖𝓕 (fun x ↦ (uniformDensity n Ω x : ℂ)) ξ‖ ^ 2 = _
    rw [fourier_uniformDensity_eq, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), mul_pow]
    simp only [neg_mul, Real.one_rpow, mul_one]
    ring
  exact mul_left_cancel₀ hT.ne' hlhs

/-- Repaired dilation identity (`\eqref{nhqwp01}`):
$$\mathcal{J}^{\Omega_r}(s, T) = r^{-n} |\Omega|^{-2} g(s, r, T)$$
for all $s \in [0, 1]$, $r > 0$, $T > 0$, and measurable $\Omega$ of finite volume. -/
theorem uniformDiffusiveEfficiency_dilate_eq_renormEfficiency {s r T : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) (hr : 0 < r) (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤) :
    uniformDiffusiveEfficiency n (dilateSet r Ω) s T =
      (r ^ n)⁻¹ * (volume.real Ω)⁻¹ ^ 2 * renormEfficiency n Ω s r T := by
  have hΩr : MeasurableSet (dilateSet r Ω) := measurableSet_dilateSet hΩ r
  have hΩr_top : volume (dilateSet r Ω) ≠ ⊤ := by
    rw [volume_dilateSet hr.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩtop
  set p₀ := uniformDensity n (dilateSet r Ω)
  have hp₁ : Integrable p₀ := integrable_uniformDensity hΩr hΩr_top
  have hp₂ : MemLp p₀ 2 volume := memLp_uniformDensity hΩr hΩr_top
  set pC : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p₀)
  have h1 := l2Efficiency_eq_efficiency hs₀ hs₁ hT hp₁ hp₂
  have h2 := l2Efficiency_eq_integral_sigma hs₀ hT.le pC
  have hlhs : T * uniformDiffusiveEfficiency n (dilateSet r Ω) s T =
      T * ((r ^ n)⁻¹ * (volume.real Ω)⁻¹ ^ 2 * renormEfficiency n Ω s r T) := by
    rw [uniformDiffusiveEfficiency_def, ← h1, h2, renormEfficiency_def]
    congr 1
    have hpC₁ : Integrable (Complex.ofRealCLM ∘ p₀) := Complex.ofRealCLM.integrable_comp hp₁
    have hpC₂ : MemLp (Complex.ofRealCLM ∘ p₀) 2 volume := Complex.ofRealCLM.comp_memLp' hp₂
    have hint_eq : (∫ ξ : EuclideanSpace ℝ (Fin n),
        sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 pC : Lp ℂ 2 volume) ξ‖ ^ 2) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖r • ξ‖) ^ (2 * s)) *
            ‖𝓕 (fun x ↦ (uniformDensity n Ω x : ℂ)) (r • ξ)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hpC₁.coeFn_fourier_toLp hpC₂] with ξ hξ
      rw [hξ, Function.comp_def]
      change sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          ‖𝓕 (fun x ↦ (uniformDensity n (dilateSet r Ω) x : ℂ)) ξ‖ ^ 2 = _
      rw [fourier_uniformDensity_dilate hr Ω ξ]
      congr 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        show 2 * Real.pi * (r * ‖ξ‖) = r * (2 * Real.pi * ‖ξ‖) by ring,
        Real.mul_rpow hr.le (by positivity), ← mul_assoc (T * r ^ (-2 * s)),
        mul_assoc T (r ^ (-2 * s)) (r ^ (2 * s)), ← Real.rpow_add hr,
        show -2 * s + 2 * s = 0 by ring, Real.rpow_zero, mul_one]
    rw [hint_eq]
    have hcov := Measure.integral_comp_smul volume
      (fun η : EuclideanSpace ℝ (Fin n) ↦
        sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖η‖) ^ (2 * s)) *
          ‖𝓕 (fun x ↦ (uniformDensity n Ω x : ℂ)) η‖ ^ 2) r
    rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le n)),
      smul_eq_mul] at hcov
    rw [hcov, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [fourier_uniformDensity_eq, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), mul_pow]
    ring
  exact mul_left_cancel₀ hT.ne' hlhs

/-- Dilation scaling law `\eqref{gre-yner4=99}` for `uniformDiffusiveEfficiency`:
$$\mathcal{J}^{\Omega_r}(s, T) = r^{-n} \mathcal{J}^\Omega\left(s, \frac{T}{r^{2s}}\right)$$
for all $s \in [0, 1]$, $r > 0$, $T > 0$, and measurable $\Omega$ of finite volume. -/
theorem uniformDiffusiveEfficiency_dilate {s r T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hr : 0 < r) (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩtop : volume Ω ≠ ⊤) :
    uniformDiffusiveEfficiency n (dilateSet r Ω) s T =
      (r ^ n)⁻¹ * uniformDiffusiveEfficiency n Ω s (T / r ^ (2 * s)) := by
  have hT' : 0 < T / r ^ (2 * s) := div_pos hT (Real.rpow_pos_of_pos hr _)
  rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₀ hs₁ hr hT hΩ hΩtop,
    uniformDiffusiveEfficiency_eq_renorm hs₀ hs₁ hT' hΩ hΩtop, mul_assoc]
  congr 2
  rw [renormEfficiency_def, renormEfficiency_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [neg_mul, Real.one_rpow, mul_one, Real.rpow_neg hr.le, div_eq_mul_inv]

end PlancherelAndScaling

end Papers.arxiv_2508_13487
