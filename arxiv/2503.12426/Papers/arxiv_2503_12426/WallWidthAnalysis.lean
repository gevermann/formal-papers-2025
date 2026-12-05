module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Traveling antiferromagnetic domain walls in a magnetic field", arXiv:2503.12426 (v1),
   https://arxiv.org/abs/2503.12426v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12426.TravelingDomainWall
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Domain-Wall Width Velocity Dependence and Precession Length Scale

This module formalizes the domain-wall width analysis in Section II.A of Theodorou and Komineas
(`arXiv:2503.12426v1`, lines 221--231), contrasting the Lorentz-invariant zero-field limit
$\ell(v) = \sqrt{1 - v^2}$ with the field-dependent width
$\ell_w(h, v) = (1 - v^2)/\sqrt{1 - h^2 - v^2}$ for $h^2 + v^2 < 1$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_12426.lorentzWallWidth`, `wallWidth_zero_field`,
  `lorentzWallWidth_strictAntiOn`, `tendsto_lorentzWallWidth_one`: Zero-field Lorentz contraction
  $\ell(v) = \sqrt{1 - v^2}$, strictly decreasing on $[0, 1]$ and vanishing as $v \to 1^-$.
- `Papers.arxiv_2503_12426.tendsto_wallWidth_criticalVelocity`: Divergence
  $\ell_w(h, v) \to +\infty$ as $v \to v_c^-$ for nonzero fields $0 < |h| < 1$.
- `Papers.arxiv_2503_12426.deriv_wallWidth`: Derivative formula
  $\partial_v \ell_w(h, v) = v (v^2 + 2h^2 - 1) / (1 - h^2 - v^2)^{3/2}$.
- `Papers.arxiv_2503_12426.wallWidthOptimalVelocity`, `wallWidth_optimalVelocity`,
  `two_mul_abs_le_wallWidth`, `wallWidth_strictAntiOn_smallField`,
  `wallWidth_strictMonoOn_smallField`: Non-monotonic small-field regime $0 < |h| < 1/\sqrt{2}$,
  attaining global minimum $2|h|$ at $v_{\mathrm{opt}} = \sqrt{1 - 2h^2}$.
- `Papers.arxiv_2503_12426.wallWidth_strictMonoOn_strongField`,
  `wallWidth_zero_le_strongField`: Monotonic strong-field regime $1/\sqrt{2} \le |h| < 1$.
- `Papers.arxiv_2503_12426.inPlaneRotationLength`, `inPlaneRotationLength_lt_wallWidth_iff`,
  `erratum_inPlaneRotationLength_counterexample`: Comparison between the in-plane rotation
  scale $(1 - v^2)/|hv|$ and $\ell_w(h, v)$, including the counterexample $(h, v) = (1/2, 4/5)$
  correcting the reversed inequality sign printed at line 230 of `main.tex`.

## Source correspondence

- `main.tex` (`arXiv:2503.12426v1`), Section II.A, lines 221--231.

## Formalization Notes

- At `main.tex` line 230, the text prints
  $(1 - v^2)/(hv) > \ell_w \Rightarrow v^2 > (1 - h^2)/(1 + h^2)$ and describes a narrow velocity
  range where full in-plane rotation occurs within the domain-wall width (which requires the
  rotation length scale to be *smaller* than $\ell_w$). Algebraically,
  $(1 - v^2)/|hv| < \ell_w(h, v) \iff v^2 > (1 - h^2)/(1 + h^2)$, verified in
  `inPlaneRotationLength_lt_wallWidth_iff` and `erratum_inPlaneRotationLength_counterexample`.
-/

namespace Papers.arxiv_2503_12426

open Real Filter
open scoped Topology

public section

/-! ### 1. Lorentz-invariant zero-field limit (`h = 0`) -/

/-- Domain-wall width $\ell(v) = \sqrt{1 - v^2}$ in the Lorentz-invariant zero-field limit
($h = 0$), from Section II.A (`main.tex` line 222). -/
noncomputable def lorentzWallWidth (v : ℝ) : ℝ :=
  Real.sqrt (1 - v ^ 2)

lemma lorentzWallWidth_def (v : ℝ) :
    lorentzWallWidth v = Real.sqrt (1 - v ^ 2) := by
  unfold lorentzWallWidth; rfl

/-- At zero magnetic field ($h = 0$) and subluminal speed $v^2 < 1$, the general domain-wall
width $\ell_w(0, v)$ reduces to the Lorentz-contracted width $\ell(v) = \sqrt{1 - v^2}$. -/
theorem wallWidth_zero_field {v : ℝ} (hv : v ^ 2 < 1) :
    wallWidth 0 v = lorentzWallWidth v := by
  have hpos : 0 < 1 - v ^ 2 := by linarith
  rw [wallWidth_def, lorentzWallWidth_def]
  have hsub : 1 - (0 : ℝ) ^ 2 - v ^ 2 = 1 - v ^ 2 := by ring
  rw [hsub, Real.div_sqrt]

/-- The Lorentz-invariant wall width $\ell(v) = \sqrt{1 - v^2}$ strictly decreases on $[0, 1]$. -/
theorem lorentzWallWidth_strictAntiOn :
    StrictAntiOn lorentzWallWidth (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [lorentzWallWidth_def, lorentzWallWidth_def]
  apply Real.sqrt_lt_sqrt
  · nlinarith [hv₂.1, hv₂.2]
  · nlinarith [hv₁.1, hv₂.1]

/-- As $v \to 1^-$, the Lorentz-invariant domain-wall width $\ell(v) = \sqrt{1 - v^2}$
vanishes. -/
theorem tendsto_lorentzWallWidth_one :
    Tendsto lorentzWallWidth (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous lorentzWallWidth := by
    have hfn : lorentzWallWidth = fun v ↦ Real.sqrt (1 - v ^ 2) := funext lorentzWallWidth_def
    rw [hfn]
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have h1 : Tendsto lorentzWallWidth (𝓝 1) (𝓝 0) := by
    have hval : lorentzWallWidth 1 = 0 := by
      rw [lorentzWallWidth_def]
      norm_num
    simpa [hval] using hcont.tendsto 1
  exact h1.mono_left nhdsWithin_le_nhds

/-! ### 2. Divergence at the critical velocity (`v → v_c⁻`) -/

/-- For any nonzero field ($h \neq 0$, $h^2 < 1$), the domain-wall width $\ell_w(h, v)$
diverges to $+\infty$ as $v \to v_c^-$ where $v_c = \sqrt{1 - h^2}$ (`main.tex` line 224). -/
theorem tendsto_wallWidth_criticalVelocity {h : ℝ} (hh0 : h ≠ 0) (hh1 : h ^ 2 < 1) :
    Tendsto (wallWidth h) (𝓝[<] (criticalVelocity h)) atTop := by
  have hvc_pos : 0 < criticalVelocity h := criticalVelocity_pos hh1
  have hh_pos : 0 < h ^ 2 := sq_pos_iff.mpr hh0
  have hmem : Set.Ioo 0 (criticalVelocity h) ∈ 𝓝[<] (criticalVelocity h) :=
    Ioo_mem_nhdsLT hvc_pos
  have hdenom_tendsto :
      Tendsto (fun v ↦ Real.sqrt (1 - h ^ 2 - v ^ 2)) (𝓝[<] (criticalVelocity h)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun v ↦ Real.sqrt (1 - h ^ 2 - v ^ 2)) :=
        Real.continuous_sqrt.comp
          ((continuous_const.sub continuous_const).sub (continuous_id.pow 2))
      have hval : Real.sqrt (1 - h ^ 2 - criticalVelocity h ^ 2) = 0 := by
        rw [sq_criticalVelocity hh1.le]
        ring_nf
        exact Real.sqrt_zero
      simpa [hval] using (hcont.tendsto (criticalVelocity h)).mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with v hv
      rw [Set.mem_Ioi, Real.sqrt_pos]
      have hsq : v ^ 2 < criticalVelocity h ^ 2 := by nlinarith [hv.1, hv.2]
      rw [sq_criticalVelocity hh1.le] at hsq
      linarith
  have hinv :
      Tendsto (fun v ↦ h ^ 2 * (Real.sqrt (1 - h ^ 2 - v ^ 2))⁻¹)
        (𝓝[<] (criticalVelocity h)) atTop :=
    Filter.Tendsto.const_mul_atTop hh_pos hdenom_tendsto.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[<] (criticalVelocity h)) ?_ hinv
  filter_upwards [hmem] with v hv
  have hsq : v ^ 2 < criticalVelocity h ^ 2 := by nlinarith [hv.1, hv.2]
  rw [sq_criticalVelocity hh1.le] at hsq
  have hrad_pos : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [wallWidth_def, div_eq_mul_inv]
  gcongr
  linarith

/-! ### 3. Derivative of `wallWidth h` with respect to velocity -/

private lemma hasDerivAt_wallWidth {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    HasDerivAt (wallWidth h)
      (v * (v ^ 2 + 2 * h ^ 2 - 1) / (Real.sqrt (1 - h ^ 2 - v ^ 2)) ^ 3) v := by
  have hrad_pos : 0 < 1 - h ^ 2 - v ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hnum : HasDerivAt (fun s ↦ 1 - s ^ 2) (-2 * v) v := by
    simpa using ((hasDerivAt_id v).pow 2).const_sub (1 : ℝ)
  have hrad : HasDerivAt (fun s ↦ 1 - h ^ 2 - s ^ 2) (-2 * v) v := by
    simpa using ((hasDerivAt_id v).pow 2).const_sub (1 - h ^ 2)
  have hden : HasDerivAt (fun s ↦ Real.sqrt (1 - h ^ 2 - s ^ 2))
      ((-2 * v) / (2 * Real.sqrt (1 - h ^ 2 - v ^ 2))) v :=
    hrad.sqrt hrad_pos.ne'
  have hquot := (hnum.div hden hsqrt_pos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.div_apply]
      exact wallWidth_def h s)
  refine hquot.congr_deriv ?_
  set r := Real.sqrt (1 - h ^ 2 - v ^ 2)
  have hr2 : r ^ 2 = 1 - h ^ 2 - v ^ 2 := Real.sq_sqrt hrad_pos.le
  field_simp [hsqrt_pos.ne']
  linear_combination -2 * v * hr2

/-- Derivative of $\ell_w(h, v) = (1 - v^2)/\sqrt{1 - h^2 - v^2}$ with respect to $v$ on the
subcritical domain $h^2 + v^2 < 1$:
$$
  \frac{\partial \ell_w}{\partial v}(h, v)
  = \frac{v (v^2 + 2h^2 - 1)}{(1 - h^2 - v^2)^{3/2}}.
$$
-/
theorem deriv_wallWidth {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    deriv (wallWidth h) v =
      v * (v ^ 2 + 2 * h ^ 2 - 1) / (Real.sqrt (1 - h ^ 2 - v ^ 2)) ^ 3 :=
  (hasDerivAt_wallWidth hhv).deriv

private lemma continuousOn_wallWidth_of_subset {h : ℝ} {D : Set ℝ}
    (hD : ∀ v ∈ D, h ^ 2 + v ^ 2 < 1) :
    ContinuousOn (wallWidth h) D := fun v hv ↦
  (hasDerivAt_wallWidth (hD v hv)).differentiableAt.continuousAt.continuousWithinAt

/-! ### 4. Small-field non-monotonic regime (`0 < |h| < 1 / √2`) -/

/-- Optimal velocity $v_{\mathrm{opt}}(h) = \sqrt{1 - 2h^2}$ minimizing the domain-wall width
$\ell_w(h, v)$ in the small-field regime $0 < |h| < 1/\sqrt{2}$ (`main.tex` line 224). -/
noncomputable def wallWidthOptimalVelocity (h : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * h ^ 2)

lemma wallWidthOptimalVelocity_def (h : ℝ) :
    wallWidthOptimalVelocity h = Real.sqrt (1 - 2 * h ^ 2) := by
  unfold wallWidthOptimalVelocity; rfl

lemma sq_wallWidthOptimalVelocity {h : ℝ} (hh : h ^ 2 ≤ 1 / 2) :
    wallWidthOptimalVelocity h ^ 2 = 1 - 2 * h ^ 2 := by
  rw [wallWidthOptimalVelocity_def, Real.sq_sqrt (by linarith)]

/-- In the small-field regime $h^2 < 1/2$, the optimal velocity $v_{\mathrm{opt}}(h)$ is
strictly positive. -/
theorem wallWidthOptimalVelocity_pos {h : ℝ} (hh : h ^ 2 < 1 / 2) :
    0 < wallWidthOptimalVelocity h := by
  rw [wallWidthOptimalVelocity_def, Real.sqrt_pos]
  linarith

/-- For $0 < |h| < 1/\sqrt{2}$, the optimal velocity $v_{\mathrm{opt}}(h) = \sqrt{1 - 2h^2}$
lies strictly below the critical velocity $v_c(h) = \sqrt{1 - h^2}$. -/
theorem wallWidthOptimalVelocity_lt_criticalVelocity {h : ℝ} (hh0 : h ≠ 0) (hh : h ^ 2 < 1 / 2) :
    wallWidthOptimalVelocity h < criticalVelocity h := by
  have hh_pos : 0 < h ^ 2 := sq_pos_iff.mpr hh0
  rw [wallWidthOptimalVelocity_def, criticalVelocity_def]
  apply Real.sqrt_lt_sqrt <;> linarith

/-- At $v = \sqrt{1 - 2h^2}$ with $h^2 < 1/2$, the domain-wall width evaluates to $2|h|$. -/
theorem wallWidth_optimalVelocity {h : ℝ} (hh : h ^ 2 < 1 / 2) :
    wallWidth h (wallWidthOptimalVelocity h) = 2 * |h| := by
  have hv2 : wallWidthOptimalVelocity h ^ 2 = 1 - 2 * h ^ 2 :=
    sq_wallWidthOptimalVelocity hh.le
  rw [wallWidth_def, hv2]
  have hrad : 1 - h ^ 2 - (1 - 2 * h ^ 2) = h ^ 2 := by ring
  rw [hrad, Real.sqrt_sq_eq_abs]
  by_cases hh0 : h = 0
  · simp [hh0]
  · have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
    have hnum : 1 - (1 - 2 * h ^ 2) = 2 * |h| ^ 2 := by
      rw [sq_abs]
      ring
    rw [hnum]
    field_simp [habs]

/-- At $v = \sqrt{1 - 2h^2}$ with $0 \le h$ and $h^2 < 1/2$, the domain-wall width evaluates
to $2h$ (`main.tex` line 224). -/
theorem wallWidth_optimalVelocity_of_nonneg {h : ℝ} (hh0 : 0 ≤ h) (hh : h ^ 2 < 1 / 2) :
    wallWidth h (wallWidthOptimalVelocity h) = 2 * h := by
  rw [wallWidth_optimalVelocity hh, abs_of_nonneg hh0]

private lemma sq_wallWidth_sub_sq_two_mul_abs {h v : ℝ} (hhv : h ^ 2 + v ^ 2 < 1) :
    wallWidth h v ^ 2 - (2 * |h|) ^ 2 =
      (v ^ 2 - (1 - 2 * h ^ 2)) ^ 2 / (1 - h ^ 2 - v ^ 2) := by
  have hrad_pos : 0 < 1 - h ^ 2 - v ^ 2 := by linarith
  rw [sq_wallWidth hhv]
  have habs2 : (2 * |h|) ^ 2 = 4 * h ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [habs2]
  field_simp [hrad_pos.ne']
  ring

/-- Global minimum of $\ell_w(h, v)$ in the small-field regime $h^2 < 1/2$: for every subcritical
velocity ($h^2 + v^2 < 1$), $\ell_w(h, v) \ge 2|h|$, with equality if and only if
$v^2 = 1 - 2h^2$. -/
theorem two_mul_abs_le_wallWidth {h v : ℝ} (hh : h ^ 2 < 1 / 2) (hhv : h ^ 2 + v ^ 2 < 1) :
    2 * |h| ≤ wallWidth h v := by
  rw [← wallWidth_optimalVelocity hh]
  have hrad_pos : 0 < 1 - h ^ 2 - v ^ 2 := by linarith
  have hnonneg : 0 ≤ wallWidth h v ^ 2 - (2 * |h|) ^ 2 := by
    rw [sq_wallWidth_sub_sq_two_mul_abs hhv]
    positivity
  have hsq_le : wallWidth h (wallWidthOptimalVelocity h) ^ 2 ≤ wallWidth h v ^ 2 := by
    rw [wallWidth_optimalVelocity hh]
    linarith
  have hopt_nonneg : 0 ≤ wallWidth h (wallWidthOptimalVelocity h) := by
    rw [wallWidth_optimalVelocity hh]
    positivity
  nlinarith [wallWidth_pos hhv]

/-- Characterization of the minimum width: for $h^2 < 1/2$ and $h^2 + v^2 < 1$,
$\ell_w(h, v) = 2|h|$ if and only if $v^2 = 1 - 2h^2$. -/
theorem wallWidth_eq_two_mul_abs_iff {h v : ℝ} (hh : h ^ 2 < 1 / 2) (hhv : h ^ 2 + v ^ 2 < 1) :
    wallWidth h v = 2 * |h| ↔ v ^ 2 = 1 - 2 * h ^ 2 := by
  have hrad_pos : 0 < 1 - h ^ 2 - v ^ 2 := by linarith
  have hdiff := sq_wallWidth_sub_sq_two_mul_abs hhv
  constructor
  · intro heq
    have hzero : (v ^ 2 - (1 - 2 * h ^ 2)) ^ 2 / (1 - h ^ 2 - v ^ 2) = 0 := by
      rw [← hdiff, heq, sub_self]
    rw [div_eq_zero_iff] at hzero
    have hsq0 : (v ^ 2 - (1 - 2 * h ^ 2)) ^ 2 = 0 := hzero.resolve_right hrad_pos.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hv2
    rw [← wallWidth_optimalVelocity hh]
    have hsq_eq : wallWidth h v ^ 2 = wallWidth h (wallWidthOptimalVelocity h) ^ 2 := by
      rw [wallWidth_optimalVelocity hh]
      have hzero : wallWidth h v ^ 2 - (2 * |h|) ^ 2 = 0 := by
        rw [hdiff, hv2, sub_self, zero_pow two_ne_zero, zero_div]
      linarith
    have hopt_nonneg : 0 ≤ wallWidth h (wallWidthOptimalVelocity h) := by
      rw [wallWidth_optimalVelocity hh]
      positivity
    nlinarith [wallWidth_pos hhv]

/-- In the small-field regime $0 < |h| < 1/\sqrt{2}$, $\ell_w(h, v)$ strictly decreases on
$[0, \sqrt{1 - 2h^2}]$ (`main.tex` lines 223--224). -/
theorem wallWidth_strictAntiOn_smallField {h : ℝ} (hh0 : h ≠ 0) (hh : h ^ 2 < 1 / 2) :
    StrictAntiOn (wallWidth h) (Set.Icc 0 (wallWidthOptimalVelocity h)) := by
  have hvc_lt : wallWidthOptimalVelocity h < criticalVelocity h :=
    wallWidthOptimalVelocity_lt_criticalVelocity hh0 hh
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · refine continuousOn_wallWidth_of_subset fun v hv ↦ ?_
    rw [← abs_lt_criticalVelocity_iff, abs_of_nonneg hv.1]
    exact lt_of_le_of_lt hv.2 hvc_lt
  · intro v hv
    rw [interior_Icc] at hv
    have hv_lt_vc : v < criticalVelocity h := lt_trans hv.2 hvc_lt
    have hhv : h ^ 2 + v ^ 2 < 1 := by
      rw [← abs_lt_criticalVelocity_iff, abs_of_pos hv.1]
      exact hv_lt_vc
    rw [deriv_wallWidth hhv]
    have hv2 : v ^ 2 < 1 - 2 * h ^ 2 := by
      have hsq : v ^ 2 < wallWidthOptimalVelocity h ^ 2 := by nlinarith [hv.1, hv.2]
      rwa [sq_wallWidthOptimalVelocity hh.le] at hsq
    have hnum_neg : v * (v ^ 2 + 2 * h ^ 2 - 1) < 0 := by nlinarith [hv.1]
    have hden_pos : 0 < (Real.sqrt (1 - h ^ 2 - v ^ 2)) ^ 3 := by
      have : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
      positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- In the small-field regime $0 < |h| < 1/\sqrt{2}$, $\ell_w(h, v)$ strictly increases on
$[\sqrt{1 - 2h^2}, v_c)$ (`main.tex` line 224). -/
theorem wallWidth_strictMonoOn_smallField {h : ℝ} (hh0 : h ≠ 0) (hh : h ^ 2 < 1 / 2) :
    StrictMonoOn (wallWidth h) (Set.Ico (wallWidthOptimalVelocity h) (criticalVelocity h)) := by
  have hvopt_pos : 0 < wallWidthOptimalVelocity h := wallWidthOptimalVelocity_pos hh
  have hh_pos : 0 < h ^ 2 := sq_pos_iff.mpr hh0
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ ?_
  · refine continuousOn_wallWidth_of_subset fun v hv ↦ ?_
    rw [← abs_lt_criticalVelocity_iff, abs_of_pos (lt_of_lt_of_le hvopt_pos hv.1)]
    exact hv.2
  · intro v hv
    rw [interior_Ico] at hv
    have hv_pos : 0 < v := lt_trans hvopt_pos hv.1
    have hhv : h ^ 2 + v ^ 2 < 1 := by
      rw [← abs_lt_criticalVelocity_iff, abs_of_pos hv_pos]
      exact hv.2
    rw [deriv_wallWidth hhv]
    have hv2 : 1 - 2 * h ^ 2 < v ^ 2 := by
      have hsq : wallWidthOptimalVelocity h ^ 2 < v ^ 2 := by nlinarith [hvopt_pos, hv.1]
      rwa [sq_wallWidthOptimalVelocity hh.le] at hsq
    have hnum_pos : 0 < v * (v ^ 2 + 2 * h ^ 2 - 1) := by nlinarith [hh_pos]
    have hden_pos : 0 < (Real.sqrt (1 - h ^ 2 - v ^ 2)) ^ 3 := by
      have : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
      positivity
    exact div_pos hnum_pos hden_pos

/-! ### 5. Strong-field monotonic regime (`1 / √2 ≤ |h| < 1`) -/

/-- In the strong-field regime $1/\sqrt{2} \le |h| < 1$ ($1/2 \le h^2 < 1$), $\ell_w(h, v)$
strictly increases with velocity on $[0, v_c)$ (`main.tex` line 225). -/
theorem wallWidth_strictMonoOn_strongField {h : ℝ} (hh_low : 1 / 2 ≤ h ^ 2) (hh_high : h ^ 2 < 1) :
    StrictMonoOn (wallWidth h) (Set.Ico 0 (criticalVelocity h)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ ?_
  · refine continuousOn_wallWidth_of_subset fun v hv ↦ ?_
    have hsq : v ^ 2 < criticalVelocity h ^ 2 := by nlinarith [hv.1, hv.2]
    rw [sq_criticalVelocity hh_high.le] at hsq
    linarith
  · intro v hv
    rw [interior_Ico] at hv
    have hsq : v ^ 2 < criticalVelocity h ^ 2 := by nlinarith [hv.1, hv.2]
    rw [sq_criticalVelocity hh_high.le] at hsq
    have hhv : h ^ 2 + v ^ 2 < 1 := by linarith
    rw [deriv_wallWidth hhv]
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv.1
    have hnum_pos : 0 < v * (v ^ 2 + 2 * h ^ 2 - 1) := by nlinarith [hv.1]
    have hden_pos : 0 < (Real.sqrt (1 - h ^ 2 - v ^ 2)) ^ 3 := by
      have : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
      positivity
    exact div_pos hnum_pos hden_pos

/-- In the strong-field regime $1/2 \le h^2$, the static wall width $\ell_w(h, 0)$ is a global
minimum across all subcritical velocities $h^2 + v^2 < 1$. -/
theorem wallWidth_zero_le_strongField {h v : ℝ} (hh_low : 1 / 2 ≤ h ^ 2) (hhv : h ^ 2 + v ^ 2 < 1) :
    wallWidth h 0 ≤ wallWidth h v := by
  have hh_high : h ^ 2 < 1 := by nlinarith [sq_nonneg v]
  have habs_mem : |v| ∈ Set.Ico 0 (criticalVelocity h) :=
    ⟨abs_nonneg v, (abs_lt_criticalVelocity_iff h v).mpr hhv⟩
  have hzero_mem : (0 : ℝ) ∈ Set.Ico 0 (criticalVelocity h) :=
    ⟨le_rfl, criticalVelocity_pos hh_high⟩
  have hmono := (wallWidth_strictMonoOn_strongField hh_low hh_high).monotoneOn
  have habs_eq : wallWidth h |v| = wallWidth h v := by
    rw [wallWidth_def, wallWidth_def, sq_abs]
  rw [← habs_eq]
  exact hmono hzero_mem habs_mem (abs_nonneg v)

/-! ### 6. In-plane precession length scale vs domain-wall width -/

/-- Characteristic spatial scale $(1 - v^2) / |hv|$ of in-plane N\'eel vector precession (equal to
$1/|k|$ where $k = -hv/(1 - v^2)$ is the azimuthal wavenumber, so a full $2\pi$ rotation occurs
over distance $2\pi (1 - v^2)/|hv|$), from `main.tex` lines 228--230. -/
noncomputable def inPlaneRotationLength (h v : ℝ) : ℝ :=
  (1 - v ^ 2) / |h * v|

lemma inPlaneRotationLength_def (h v : ℝ) :
    inPlaneRotationLength h v = (1 - v ^ 2) / |h * v| := by
  unfold inPlaneRotationLength; rfl

/-- For nonzero $h, v$ with $h^2 + v^2 < 1$, the in-plane rotation length scale $(1 - v^2)/|hv|$
is smaller than the domain-wall width $\ell_w(h, v)$ if and only if
$v^2 > (1 - h^2)/(1 + h^2)$ (correcting the inequality direction printed at `main.tex` line 230). -/
theorem inPlaneRotationLength_lt_wallWidth_iff {h v : ℝ}
    (hh : h ≠ 0) (hv : v ≠ 0) (hhv : h ^ 2 + v ^ 2 < 1) :
    inPlaneRotationLength h v < wallWidth h v ↔ (1 - h ^ 2) / (1 + h ^ 2) < v ^ 2 := by
  have h1v2 : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_add_sq_lt_one hhv
  have hhv_abs : 0 < |h * v| := abs_pos.mpr (mul_ne_zero hh hv)
  have hrad_pos : 0 < 1 - h ^ 2 - v ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - h ^ 2 - v ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have h1h2 : 0 < 1 + h ^ 2 := by positivity
  rw [inPlaneRotationLength_def, wallWidth_def, div_lt_div_iff₀ hhv_abs hsqrt_pos,
    mul_lt_mul_iff_right₀ h1v2]
  constructor
  · intro hlt
    have hsq : Real.sqrt (1 - h ^ 2 - v ^ 2) ^ 2 < |h * v| ^ 2 := by
      nlinarith [hsqrt_pos, hhv_abs]
    rw [Real.sq_sqrt hrad_pos.le, sq_abs, mul_pow] at hsq
    rw [div_lt_iff₀ h1h2]
    linarith
  · intro hgt
    rw [div_lt_iff₀ h1h2] at hgt
    have hsq : Real.sqrt (1 - h ^ 2 - v ^ 2) ^ 2 < |h * v| ^ 2 := by
      rw [Real.sq_sqrt hrad_pos.le, sq_abs, mul_pow]
      linarith
    nlinarith [hsqrt_pos, hhv_abs]

/-- Counterexamples to the reversed inequality printed at `main.tex` line 230:
1. For $h = 1/2$ and $v = 1/2$, we have $h > 0$, $v > 0$, $h^2 + v^2 = 1/2 < 1$, and
   $(1 - v^2)/(hv) = 3 > 3\sqrt{2}/4 = \ell_w(h, v)$, while $v^2 = 1/4 \le 3/5$,
   directly falsifying $((1 - v^2)/(hv) > \ell_w(h, v)) \to (v^2 > (1 - h^2)/(1 + h^2))$.
2. Conversely, for $h = 1/2$ and $v = 4/5$, we have $v^2 = 16/25 > 3/5 = (1 - h^2)/(1 + h^2)$,
   while $(1 - v^2)/(hv) = 9/10 < \ell_w(h, v)$. -/
theorem erratum_inPlaneRotationLength_counterexample :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 < 1 ∧
      ¬ (((1 - (1 / 2 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) > wallWidth (1 / 2) (1 / 2)) →
        ((1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) < (1 / 2 : ℝ) ^ 2))) ∧
    (0 < (1 / 2 : ℝ) ∧ 0 < (4 / 5 : ℝ) ∧
      (1 / 2 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 < 1 ∧
      (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) < (4 / 5 : ℝ) ^ 2 ∧
      (1 - (4 / 5 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (4 / 5 : ℝ)) <
        wallWidth (1 / 2) (4 / 5)) := by
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhv₁ : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hnotQ₁ : ¬ ((1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) < (1 / 2 : ℝ) ^ 2) := by norm_num
  have hP₁ : (1 - (1 / 2 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) >
      wallWidth (1 / 2) (1 / 2) := by
    have hnot : ¬ (inPlaneRotationLength (1 / 2) (1 / 2) < wallWidth (1 / 2) (1 / 2)) := by
      rw [inPlaneRotationLength_lt_wallWidth_iff hh0.ne' hh0.ne' hhv₁]
      exact hnotQ₁
    have hgt : wallWidth (1 / 2) (1 / 2) ≤ inPlaneRotationLength (1 / 2) (1 / 2) :=
      not_lt.mp hnot
    have habs₁ : |(1 / 2 : ℝ) * (1 / 2 : ℝ)| = (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
      abs_of_pos (mul_pos hh0 hh0)
    rw [inPlaneRotationLength_def, habs₁] at hgt
    have hne : wallWidth (1 / 2) (1 / 2) ≠ (1 - (1 / 2 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
      intro heq
      have hsq : wallWidth (1 / 2) (1 / 2) ^ 2 = 9 / 8 := by
        rw [sq_wallWidth hhv₁]
        norm_num
      have heq_sq : wallWidth (1 / 2) (1 / 2) ^ 2 = 9 := by
        rw [heq]
        norm_num
      linarith
    exact lt_of_le_of_ne hgt hne
  have hnotImp : ¬ (((1 - (1 / 2 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) >
        wallWidth (1 / 2) (1 / 2)) →
      ((1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) < (1 / 2 : ℝ) ^ 2)) :=
    fun himp ↦ hnotQ₁ (himp hP₁)
  have hv0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hhv₂ : (1 / 2 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 < 1 := by norm_num
  have hv₂ : (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) < (4 / 5 : ℝ) ^ 2 := by norm_num
  have hlt :
      inPlaneRotationLength (1 / 2) (4 / 5) < wallWidth (1 / 2) (4 / 5) :=
    (inPlaneRotationLength_lt_wallWidth_iff hh0.ne' hv0.ne' hhv₂).mpr hv₂
  have habs₂ : |(1 / 2 : ℝ) * (4 / 5 : ℝ)| = (1 / 2 : ℝ) * (4 / 5 : ℝ) :=
    abs_of_pos (mul_pos hh0 hv0)
  rw [inPlaneRotationLength_def, habs₂] at hlt
  exact ⟨⟨hh0, hhv₁, hnotImp⟩, ⟨hh0, hv0, hhv₂, hv₂, hlt⟩⟩

end

end Papers.arxiv_2503_12426
