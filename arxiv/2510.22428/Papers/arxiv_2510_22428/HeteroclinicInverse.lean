module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.HeteroclinicKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Abscissa `aPert` and Scale Operator `scaleOpVal`

Inverts the centroid abscissa $a \mapsto \bar x(a)$ for perturbed profiles `fPert p₁ p₂ u`,
defines the logarithmic scaling residual operator `scaleOpVal`, and proves its continuity
(`arXiv:2510.22428`).

## Main declarations
- `xBar_fPert_bounds`, `strictMonoOn_xBar_fPert`, `existsUnique_xBar_fPert`: enclosure,
  strict monotonicity, and global invertibility of $\bar x$ on $(0, \infty)$.
- `aPert`, `aPert_pos`, `xBar_aPert`, `aPert_xBar`, `aPert_bounds`, `fnH_aPert_eq`,
  `continuousOn_aPert`: inverse abscissa and its properties.
- `scaleOpVal`, `scaleOpVal_def`, `continuous_scaleOpVal`: normalized scaling residual operator.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Monotonicity and Inversion of `xBar (fPert p₁ p₂ u)` -/

/-- Uniform linear enclosure $a/4 \le \bar x(a) \le 3a/4$ for perturbed profiles. -/
theorem xBar_fPert_bounds {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    a / 4 ≤ xBar (fPert p₁ p₂ u) a ∧ xBar (fPert p₁ p₂ u) a ≤ 3 * a / 4 := by
  have hth := theta_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have hxb : a * theta (fPert p₁ p₂ u) a = xBar (fPert p₁ p₂ u) a :=
    mul_theta_eq_xBar ha.ne' (fPert_pos ha).ne'
  rw [← hxb]
  constructor <;> nlinarith [hth.1, hth.2]

/-- Strict monotonicity of $a \mapsto \bar x(a)$ on $(0, \infty)$ for perturbed profiles. -/
theorem strictMonoOn_xBar_fPert {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R) :
    StrictMonoOn (xBar (fPert p₁ p₂ u)) (Ioi 0) := by
  set f := fPert p₁ p₂ u
  have hc : ContinuousOn f (Ioi 0) := continuousOn_fPert hu_cont
  have h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_fPert_zero hp1_pos hu
  have hf_pos : ∀ x > 0, 0 < f x := fun _ hx ↦ fPert_pos hx
  have hderiv : ∀ a > 0, HasDerivAt (xBar f) ((f a / fnF f a) * (a - xBar f a)) a :=
    fun _ ha ↦ hasDerivAt_xBar hc h0 hf_pos ha
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro a ha; exact (hderiv a ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    rw [(hderiv a ha).deriv]
    exact mul_pos (div_pos (hf_pos a ha) (fnF_pos hc h0 hf_pos ha))
      (sub_pos.mpr (xBar_lt hc h0 hf_pos ha))

/-- For every $x > 0$, there is a unique $a > 0$ with $\bar x(a) = x$. -/
theorem existsUnique_xBar_fPert {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {x : ℝ} (hx : 0 < x) :
    ∃! a : ℝ, 0 < a ∧ xBar (fPert p₁ p₂ u) a = x := by
  set f := fPert p₁ p₂ u
  have hc : ContinuousOn f (Ioi 0) := continuousOn_fPert hu_cont
  have h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_fPert_zero hp1_pos hu
  have hf_pos : ∀ y > 0, 0 < f y := fun _ hy ↦ fPert_pos hy
  have hcont : ContinuousOn (xBar f) (Icc x (4 * x)) := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le hx ha.1
    exact (hasDerivAt_xBar hc h0 hf_pos ha0).continuousAt.continuousWithinAt
  have h_lo : xBar f x ≤ x := by
    linarith [(xBar_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx).2]
  have h_hi : x ≤ xBar f (4 * x) := by
    linarith [(xBar_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu
      (by linarith : 0 < 4 * x)).1]
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by linarith : x ≤ 4 * x) hcont ⟨h_lo, h_hi⟩
  refine ⟨a, ⟨lt_of_lt_of_le hx ha_mem.1, ha_eq⟩, ?_⟩
  intro b ⟨hb0, hb_eq⟩
  exact (strictMonoOn_xBar_fPert (p₂ := p₂) hp1_pos hu_cont hu).injOn hb0
    (lt_of_lt_of_le hx ha_mem.1) (hb_eq.trans ha_eq.symm)

/-- Inverse abscissa $a_u(x) > 0$ solving $\bar x(f_u, a_u(x)) = x$. -/
noncomputable def aPert (p₁ p₂ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ a : ℝ, 0 < a ∧ xBar (fPert p₁ p₂ u) a = x then Classical.choose h else 1

/-- Positivity $a_u(x) > 0$ of the inverse centroid abscissa. -/
theorem aPert_pos (p₁ p₂ : ℝ) (u : ℝ → ℝ) (x : ℝ) : 0 < aPert p₁ p₂ u x := by
  classical
  unfold aPert
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · norm_num

/-- Right-inverse identity $\bar x(f_u, a_u(x)) = x$ for every $x > 0$. -/
theorem xBar_aPert {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {x : ℝ} (hx : 0 < x) :
    xBar (fPert p₁ p₂ u) (aPert p₁ p₂ u x) = x := by
  classical
  unfold aPert
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact False.elim
      (h (existsUnique_xBar_fPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx).exists)

/-- Left-inverse identity $a_u(\bar x(f_u, a)) = a$ for every $a > 0$. -/
theorem aPert_xBar {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    aPert p₁ p₂ u (xBar (fPert p₁ p₂ u) a) = a := by
  classical
  unfold aPert
  split_ifs with h
  · have hspec := Classical.choose_spec h
    exact (strictMonoOn_xBar_fPert (p₂ := p₂) hp1_pos hu_cont hu).injOn hspec.1 ha hspec.2
  · exact False.elim (h ⟨a, ha, rfl⟩)

/-- Uniform linear enclosure $\frac{4}{3} x \le a_u(x) \le 4x$ for every $x > 0$. -/
theorem aPert_bounds {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {x : ℝ} (hx : 0 < x) :
    (4 / 3) * x ≤ aPert p₁ p₂ u x ∧ aPert p₁ p₂ u x ≤ 4 * x := by
  have ha := aPert_pos p₁ p₂ u x
  have hxb := xBar_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  rw [xBar_aPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx] at hxb
  constructor <;> linarith

/-- Moment identity $H(f_u, a_u(x)) = x\,F(f_u, a_u(x))$ for every $x > 0$. -/
theorem fnH_aPert_eq {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {x : ℝ} (hx : 0 < x) :
    fnH (fPert p₁ p₂ u) (aPert p₁ p₂ u x) = x * fnF (fPert p₁ p₂ u) (aPert p₁ p₂ u x) := by
  have ha := aPert_pos p₁ p₂ u x
  have hF : 0 < fnF (fPert p₁ p₂ u) (aPert p₁ p₂ u x) :=
    fnF_pos (continuousOn_fPert hu_cont) (tendsto_fPert_zero hp1_pos hu)
      (fun _ hy ↦ fPert_pos hy) ha
  have hxb := xBar_aPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx
  rw [xBar_def, div_eq_iff hF.ne'] at hxb
  exact hxb

/-- Continuity of the inverse abscissa $x \mapsto a_u(x)$ on $(0, \infty)$. -/
theorem continuousOn_aPert {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R) :
    ContinuousOn (aPert p₁ p₂ u) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  refine continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hx₀_pos) |>.mpr ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set a₀ := aPert p₁ p₂ u x₀
  have ha₀ : 0 < a₀ := aPert_pos p₁ p₂ u x₀
  set ε' := min ε (a₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos ha₀)
  have ha_lo : 0 < a₀ - ε' := by linarith [min_le_right ε (a₀ / 2)]
  have ha_hi : 0 < a₀ + ε' := by linarith
  have hmono := strictMonoOn_xBar_fPert (p₂ := p₂) hp1_pos hu_cont hu
  have hxb0 : xBar (fPert p₁ p₂ u) a₀ = x₀ :=
    xBar_aPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx₀_pos
  have hy₁ : xBar (fPert p₁ p₂ u) (a₀ - ε') < x₀ := by
    rw [← hxb0]; exact hmono ha_lo ha₀ (by linarith)
  have hy₂ : x₀ < xBar (fPert p₁ p₂ u) (a₀ + ε') := by
    rw [← hxb0]; exact hmono ha₀ ha_hi (by linarith)
  have hy₁_pos : 0 < xBar (fPert p₁ p₂ u) (a₀ - ε') :=
    xBar_pos (continuousOn_fPert hu_cont) (tendsto_fPert_zero hp1_pos hu)
      (fun _ hy ↦ fPert_pos hy) ha_lo
  set δ := min (x₀ - xBar (fPert p₁ p₂ u) (a₀ - ε'))
    (xBar (fPert p₁ p₂ u) (a₀ + ε') - x₀)
  refine ⟨δ, lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂), fun {x} hx_dist ↦ ?_⟩
  rw [Real.dist_eq] at hx_dist ⊢
  have hx_lo : xBar (fPert p₁ p₂ u) (a₀ - ε') < x := by
    linarith [(abs_lt.mp hx_dist).1, min_le_left (x₀ - xBar (fPert p₁ p₂ u) (a₀ - ε'))
      (xBar (fPert p₁ p₂ u) (a₀ + ε') - x₀)]
  have hx_hi : x < xBar (fPert p₁ p₂ u) (a₀ + ε') := by
    linarith [(abs_lt.mp hx_dist).2, min_le_right (x₀ - xBar (fPert p₁ p₂ u) (a₀ - ε'))
      (xBar (fPert p₁ p₂ u) (a₀ + ε') - x₀)]
  have hx_pos : 0 < x := lt_trans hy₁_pos hx_lo
  set a := aPert p₁ p₂ u x
  have ha : 0 < a := aPert_pos p₁ p₂ u x
  have hxb : xBar (fPert p₁ p₂ u) a = x :=
    xBar_aPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu hx_pos
  have ha_gt : a₀ - ε' < a := by
    by_contra hle
    have := hmono.monotoneOn ha ha_lo (not_lt.mp hle)
    linarith
  have ha_lt : a < a₀ + ε' := by
    by_contra hle
    have := hmono.monotoneOn ha_hi ha (not_lt.mp hle)
    linarith
  exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith, by linarith⟩) (min_le_left ε (a₀ / 2))

/-! ### 2. Scale Operator `scaleOpVal` and Continuity -/

/-- Logarithmic geometric-scaling residual operator
$(T_\lambda u)(\tau) = \frac{1}{w(e^\tau)} \log \frac{G(a_u(e^\tau))}{2\lambda F(a_u(e^\tau))
f_{\mathrm{Base}}(e^\tau)}$. -/
@[expose] noncomputable def scaleOpVal (p₁ p₂ lam : ℝ) (u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 / wFn (Real.exp τ)) *
    Real.log (fnG (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) /
      (2 * lam * fnF (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) *
        fBase p₁ p₂ (Real.exp τ)))

theorem scaleOpVal_def (p₁ p₂ lam : ℝ) (u : ℝ → ℝ) (τ : ℝ) :
    scaleOpVal p₁ p₂ lam u τ =
      (1 / wFn (Real.exp τ)) *
        Real.log (fnG (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) /
          (2 * lam * fnF (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) *
            fBase p₁ p₂ (Real.exp τ))) := rfl

/-- Continuity of $\tau \mapsto (T_\lambda u)(\tau)$ on $\mathbb{R}$. -/
theorem continuous_scaleOpVal {p₁ p₂ R lam : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    (hlam : 0 < lam) :
    Continuous (scaleOpVal p₁ p₂ lam u) := by
  rw [show scaleOpVal p₁ p₂ lam u = fun τ ↦
    (1 / wFn (Real.exp τ)) *
      Real.log (fnG (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) /
        (2 * lam * fnF (fPert p₁ p₂ u) (aPert p₁ p₂ u (Real.exp τ)) *
          fBase p₁ p₂ (Real.exp τ))) from funext (scaleOpVal_def p₁ p₂ lam u)]
  set f := fPert p₁ p₂ u
  have hc : ContinuousOn f (Ioi 0) := continuousOn_fPert hu_cont
  have h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_fPert_zero hp1_pos hu
  have hf_pos : ∀ x > 0, 0 < f x := fun _ hx ↦ fPert_pos hx
  have ha_cont : Continuous (fun τ : ℝ ↦ aPert p₁ p₂ u (Real.exp τ)) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ((continuousOn_aPert hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu).continuousAt
        (isOpen_Ioi.mem_nhds (Real.exp_pos τ))).comp Real.continuous_exp.continuousAt
  refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
  have hx : 0 < Real.exp τ := Real.exp_pos τ
  have ha : 0 < aPert p₁ p₂ u (Real.exp τ) := aPert_pos p₁ p₂ u (Real.exp τ)
  have hw_at : ContinuousAt (fun t ↦ wFn (Real.exp t)) τ := by
    have h_eq : (fun t ↦ wFn (Real.exp t)) =
        fun t ↦ Real.sqrt (Real.exp t) / (1 + Real.exp t) := by ext t; rw [wFn_def]
    rw [h_eq]
    exact (Real.continuous_sqrt.continuousAt.comp Real.continuous_exp.continuousAt).div
      (continuousAt_const.add Real.continuous_exp.continuousAt) (by positivity)
  have h_invw : ContinuousAt (fun t ↦ 1 / wFn (Real.exp t)) τ :=
    continuousAt_const.div hw_at (wFn_pos hx).ne'
  have hG_at : ContinuousAt (fun t ↦ fnG f (aPert p₁ p₂ u (Real.exp t))) τ :=
    ((continuousOn_fnG hc h0).continuousAt (Ici_mem_nhds ha)).comp_of_eq
      ha_cont.continuousAt rfl
  have hF_at : ContinuousAt (fun t ↦ fnF f (aPert p₁ p₂ u (Real.exp t))) τ :=
    ((continuousOn_fnF hc h0).continuousAt (Ici_mem_nhds ha)).comp_of_eq
      ha_cont.continuousAt rfl
  have hb_at : ContinuousAt (fun t ↦ fBase p₁ p₂ (Real.exp t)) τ :=
    ((continuousOn_fBase p₁ p₂).continuousAt (isOpen_Ioi.mem_nhds hx)).comp
      Real.continuous_exp.continuousAt
  have hden_pos : 0 < 2 * lam * fnF f (aPert p₁ p₂ u (Real.exp τ)) * fBase p₁ p₂ (Real.exp τ) :=
    mul_pos (mul_pos (mul_pos two_pos hlam) (fnF_pos hc h0 hf_pos ha)) (fBase_pos hx)
  have hG_pos : 0 < fnG f (aPert p₁ p₂ u (Real.exp τ)) := fnG_pos hc h0 hf_pos ha
  have hden_at : ContinuousAt
      (fun t ↦ 2 * lam * fnF f (aPert p₁ p₂ u (Real.exp t)) * fBase p₁ p₂ (Real.exp t)) τ :=
    ((continuousAt_const.mul hF_at).mul hb_at)
  have hlog_at : ContinuousAt
      (fun t ↦ Real.log (fnG f (aPert p₁ p₂ u (Real.exp t)) /
        (2 * lam * fnF f (aPert p₁ p₂ u (Real.exp t)) * fBase p₁ p₂ (Real.exp t)))) τ :=
    (hG_at.div hden_at hden_pos.ne').log (div_pos hG_pos hden_pos).ne'
  exact h_invw.mul hlog_at

end Papers.arxiv_2510_22428
