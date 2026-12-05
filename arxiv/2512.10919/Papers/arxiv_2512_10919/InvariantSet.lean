module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10919.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Invariant Rectangular Domain for the Controlled Planar Ricker System

Construction and invariance properties of the compact positive rectangular domains
$D_{\alpha,\beta}$ and $D_{\alpha,\beta}(h)$ separated from the coordinate axes for the
prediction-based controlled planar Ricker system, under constant and variable controls
(`arXiv:2512.10919v1`, Section 2 and Appendix Sections 8.1–8.4).

## Main declarations

* `RickerParams.beta1`, `RickerParams.beta2`, `RickerParams.H2`, `RickerParams.curlyH2`,
  `RickerParams.alpha1`, `RickerParams.alpha2`, `RickerParams.H1`, `RickerParams.curlyH1`:
  one-dimensional threshold controls and upper bounds $\mathcal{H}_1(\alpha)$,
  $\mathcal{H}_2(\beta)$.
* `RickerParams.lem_locmax_a_lt`, `RickerParams.lem_locmax_a_ge`, `RickerParams.lem_locmax_b` ..
  `RickerParams.lem_locmax_h`: upper-bound and unimodality/monotonicity properties of $g$ and $f$,
  together with `lem_locmax_b_counterexample` and `lem_locmax_f_counterexample`.
* `RickerParams.c1`, `RickerParams.c2`, `RickerParams.tildeAlpha`, `RickerParams.tildeBeta`,
  `RickerParams.u1`, `RickerParams.u2`, `RickerParams.underlineC1`, `RickerParams.underlineC2`:
  lower-bound functions and threshold controls $\tilde\alpha, \tilde\beta$.
* `RickerParams.lem_alphainvar0_a` .. `RickerParams.lem_alphainvar0_e`: monotonicity and
  positivity properties of the domain endpoints.
* `RickerParams.D`, `RickerParams.Dh`, `RickerParams.lem_alphainvar_a`,
  `RickerParams.lem_alphainvar_b`: invariant rectangles $D_{\alpha,\beta}$ and
  $D_{\alpha,\beta}(h)$ for $T_{\alpha,\beta}$.
* `RickerParams.lem_Tninvar_a`, `RickerParams.lem_Tninvar_b`, `RickerParams.lem_Tninvar_c`:
  forward invariance and uniform finite-time entry into $D_{\underline\alpha,\underline\beta}(h)$
  along variable-control trajectories.

## Source correspondence

Section 2 and Appendix Sections 8.1–8.4 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex` (`arXiv:2512.10919v1`):
* `\label{def:gbetas}`, `\label{def:alpha12}`: `RickerParams.g_zero_left`,
  `RickerParams.f_zero_right`, `RickerParams.beta1`, `RickerParams.beta2`, `RickerParams.H2`,
  `RickerParams.curlyH2`, `RickerParams.alpha1`, `RickerParams.alpha2`, `RickerParams.H1`,
  `RickerParams.curlyH1`.
* `\label{lem:locmax}` (Lemma 2.1, Appendix `\label{subsec:Ap1}`):
  `RickerParams.lem_locmax_a_lt`, `RickerParams.lem_locmax_a_ge`,
  `RickerParams.lem_locmax_b` .. `RickerParams.lem_locmax_h`.
* `\label{def:c12}`, `\label{def:Dalphabeta}`: `RickerParams.c1`,
  `RickerParams.c2`, `RickerParams.tildeAlpha`, `RickerParams.tildeBeta`, `RickerParams.u1`,
  `RickerParams.u2`, `RickerParams.underlineC1`, `RickerParams.underlineC2`, `RickerParams.D`,
  `RickerParams.Dh`.
* `\label{lem:alphainvar0}` (Lemma 2.2, Appendix `\label{subsec:Ap2}`):
  `RickerParams.lem_alphainvar0_a` .. `RickerParams.lem_alphainvar0_e`.
* `\label{lem:alphainvar}` (Lemma 2.3, Appendix `\label{subsec:Ap3}`):
  `RickerParams.lem_alphainvar_a`, `RickerParams.lem_alphainvar_b`.
* `\label{lem:Tninvar}` (Lemma 2.4, Appendix `\label{subsec:Ap4}`): `RickerParams.lem_Tninvar_a`,
  `RickerParams.lem_Tninvar_b`, `RickerParams.lem_Tninvar_c_uniform`,
  `RickerParams.lem_Tninvar_c`.

## Formalization Notes

* Lemma 2.1(b) states $H_2(\beta) < s$ for $\beta > \beta_2$ before $s > 2$ is imposed in
  Section 2.2 (`lem_locmax_b_counterexample`); `RickerParams.lem_locmax_b` makes $s > 2$ explicit.
* Lemma 2.1(f) prints $H_1(\alpha) < s$ instead of $H_1(\alpha) < r$
  (`lem_locmax_f_counterexample`); `RickerParams.lem_locmax_f` proves $H_1(\alpha) < r \iff
  \alpha > \alpha_2$ for $r > 2$.
* Equations `\label{def:c12}` print $e^{r-1} - 2$ in the denominator of $\beta_2$ instead of
  $e^{s-1} - 2$ from `\label{def:beta12}`; Appendix `\label{subsec:Ap4}` uses
  $\Delta_1 = (1 - \bar\alpha)\mathcal{H}_1(\underline\alpha)(1 -
  e^{r - \mathcal{H}_1(\underline\alpha)})$, which vanishes when $\underline\alpha \ge \alpha_2$
  ($\mathcal{H}_1(\underline\alpha) = r$). `RickerParams.lem_Tninvar_c_uniform` and
  `RickerParams.lem_Tninvar_c` establish finite-time entry across the full range
  $\underline\alpha \in (\tilde\alpha, 1)$, $\underline\beta \in (\tilde\beta, 1)$.
-/

public section

namespace Papers.arxiv_2512_10919

/-- Elementary Ricker hump inequality $u e^{-u} \le e^{-1}$ for all $u \in \mathbb{R}$. -/
theorem mul_exp_neg_le_exp_neg_one (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add (u - 1) (-u)).symm
    _ = Real.exp (-1) := by ring_nf

/-- Strict Ricker hump inequality $u e^{-u} < e^{-1}$ whenever $u \ne 1$. -/
theorem mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ≠ 1) :
    u * Real.exp (-u) < Real.exp (-1) := by
  have h1 : u < Real.exp (u - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hu)]
  calc u * Real.exp (-u) < Real.exp (u - 1) * Real.exp (-u) :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos (-u))
    _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add (u - 1) (-u)).symm
    _ = Real.exp (-1) := by ring_nf

namespace RickerParams

section UpperBound

variable (P : RickerParams)

/-- Monotone threshold $\beta_1 = \frac{e^{s-2}}{e^{s-2} + 1}$ for $y \mapsto g(\beta, 0, y)$. -/
noncomputable def beta1 : ℝ := Real.exp (P.s - 2) / (Real.exp (P.s - 2) + 1)
theorem beta1_def : P.beta1 = Real.exp (P.s - 2) / (Real.exp (P.s - 2) + 1) := by rfl

/-- Threshold $\beta_2 = \frac{e^{s-1} - s}{e^{s-1} - 2}$ comparing $H_2(\beta)$ with $s$. -/
noncomputable def beta2 : ℝ := (Real.exp (P.s - 1) - P.s) / (Real.exp (P.s - 1) - 2)
theorem beta2_def : P.beta2 = (Real.exp (P.s - 1) - P.s) / (Real.exp (P.s - 1) - 2) := by rfl

/-- Auxiliary affine bound $H_2(\beta) = (1 - \beta) e^{s-1} + 2\beta$. -/
noncomputable def H2 (β : ℝ) : ℝ := (1 - β) * Real.exp (P.s - 1) + 2 * β
theorem H2_def : P.H2 = fun β ↦ (1 - β) * Real.exp (P.s - 1) + 2 * β := by rfl
theorem H2_apply (β : ℝ) : P.H2 β = (1 - β) * Real.exp (P.s - 1) + 2 * β := by rfl

/-- Upper bound $\mathcal{H}_2(\beta) = \max\{H_2(\beta), s\}$ for the second coordinate. -/
noncomputable def curlyH2 (β : ℝ) : ℝ := max (P.H2 β) P.s
theorem curlyH2_def : P.curlyH2 = fun β ↦ max (P.H2 β) P.s := by rfl
theorem curlyH2_apply (β : ℝ) : P.curlyH2 β = max (P.H2 β) P.s := by rfl

/-- Threshold $\alpha_1 = \frac{e^{r-2}}{e^{r-2} + 1}$ for $x \mapsto f(\alpha, x, 0)$. -/
noncomputable def alpha1 : ℝ := Real.exp (P.r - 2) / (Real.exp (P.r - 2) + 1)
theorem alpha1_def : P.alpha1 = Real.exp (P.r - 2) / (Real.exp (P.r - 2) + 1) := by rfl

/-- Threshold $\alpha_2 = \frac{e^{r-1} - r}{e^{r-1} - 2}$ comparing $H_1(\alpha)$ with $r$. -/
noncomputable def alpha2 : ℝ := (Real.exp (P.r - 1) - P.r) / (Real.exp (P.r - 1) - 2)
theorem alpha2_def : P.alpha2 = (Real.exp (P.r - 1) - P.r) / (Real.exp (P.r - 1) - 2) := by rfl

/-- Auxiliary affine bound $H_1(\alpha) = (1 - \alpha) e^{r-1} + 2\alpha$. -/
noncomputable def H1 (α : ℝ) : ℝ := (1 - α) * Real.exp (P.r - 1) + 2 * α
theorem H1_def : P.H1 = fun α ↦ (1 - α) * Real.exp (P.r - 1) + 2 * α := by rfl
theorem H1_apply (α : ℝ) : P.H1 α = (1 - α) * Real.exp (P.r - 1) + 2 * α := by rfl

/-- Upper bound $\mathcal{H}_1(\alpha) = \max\{H_1(\alpha), r\}$ for the first coordinate. -/
noncomputable def curlyH1 (α : ℝ) : ℝ := max (P.H1 α) P.r
theorem curlyH1_def : P.curlyH1 = fun α ↦ max (P.H1 α) P.r := by rfl
theorem curlyH1_apply (α : ℝ) : P.curlyH1 α = max (P.H1 α) P.r := by rfl

@[simp] theorem g_zero_left (β y : ℝ) :
    P.g β 0 y = y * ((1 - β) * Real.exp (P.s - y) + β) := by simp [g_def]

@[simp] theorem f_zero_right (α x : ℝ) :
    P.f α x 0 = x * ((1 - α) * Real.exp (P.r - x) + α) := by simp [f_def]

private def swap : RickerParams :=
  { r := P.s, s := P.r, a := P.b, b := P.a, a_pos := P.b_pos, a_lt_one := P.b_lt_one,
    b_pos := P.a_pos, b_lt_one := P.a_lt_one, as_lt_r := P.br_lt_s, br_lt_s := P.as_lt_r }

private theorem swap_r : P.swap.r = P.s := by rfl
private theorem swap_a : P.swap.a = P.b := by rfl
private theorem swap_beta1 : P.swap.beta1 = P.alpha1 := by simp only [beta1_def, alpha1_def, swap]
private theorem swap_beta2 : P.swap.beta2 = P.alpha2 := by simp only [beta2_def, alpha2_def, swap]
private theorem swap_H2 (α : ℝ) : P.swap.H2 α = P.H1 α := by simp only [H2_apply, H1_apply, swap]
private theorem swap_H1 (β : ℝ) : P.swap.H1 β = P.H2 β := by simp only [H2_apply, H1_apply, swap]

private theorem swap_curlyH1 (β : ℝ) : P.swap.curlyH1 β = P.curlyH2 β := by
  rw [curlyH1_apply, curlyH2_apply, P.swap_H1]; rfl

private theorem swap_curlyH2 (α : ℝ) : P.swap.curlyH2 α = P.curlyH1 α := by
  rw [curlyH1_apply, curlyH2_apply, P.swap_H2]; rfl

private theorem swap_f (β x y : ℝ) : P.swap.f β y x = P.g β x y := by
  simp only [f_def, g_def, swap]; ring_nf

private theorem swap_g (α x y : ℝ) : P.swap.g α y x = P.f α x y := by
  simp only [f_def, g_def, swap]; ring_nf

private theorem swap_g_zero_left (α : ℝ) : (fun z ↦ P.swap.g α 0 z) = (fun z ↦ P.f α z 0) := by
  ext z; exact P.swap_g α z 0

/-- Inclusion $\beta_1 \in (0, 1)$ for any $s > 0$. -/
theorem beta1_mem_Ioo : P.beta1 ∈ Set.Ioo 0 1 := by
  rw [beta1_def]; have hexp : 0 < Real.exp (P.s - 2) := Real.exp_pos _
  exact ⟨div_pos hexp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Inclusion $\alpha_1 \in (0, 1)$ for any $r > 0$. -/
theorem alpha1_mem_Ioo : P.alpha1 ∈ Set.Ioo 0 1 := P.swap_beta1 ▸ P.swap.beta1_mem_Ioo

/-- Strict exponential dominance $s < e^{s-1}$ when $s > 2$. -/
theorem s_lt_exp_s_sub_one (hs : 2 < P.s) : P.s < Real.exp (P.s - 1) := by
  linarith [Real.add_one_lt_exp (by linarith : P.s - 1 ≠ 0)]

/-- Strict exponential dominance $r < e^{r-1}$ when $r > 2$. -/
theorem r_lt_exp_r_sub_one (hr : 2 < P.r) : P.r < Real.exp (P.r - 1) :=
  P.swap.s_lt_exp_s_sub_one hr

/-- Inclusion $\beta_2 \in (0, 1)$ when $s > 2$. -/
theorem beta2_mem_Ioo (hs : 2 < P.s) : P.beta2 ∈ Set.Ioo 0 1 := by
  rw [beta2_def]; have hexp : P.s < Real.exp (P.s - 1) := P.s_lt_exp_s_sub_one hs
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Inclusion $\alpha_2 \in (0, 1)$ when $r > 2$. -/
theorem alpha2_mem_Ioo (hr : 2 < P.r) : P.alpha2 ∈ Set.Ioo 0 1 :=
  P.swap_beta2 ▸ P.swap.beta2_mem_Ioo hr

/-- Strict bound $H_2(\beta) < e^{s-1}$ for $\beta \in (0, 1)$ when $s > 2$. -/
theorem H2_lt_exp (hs : 2 < P.s) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.H2 β < Real.exp (P.s - 1) := by
  rw [H2_apply]; nlinarith [lt_trans hs (P.s_lt_exp_s_sub_one hs), hβ.1, hβ.2]

/-- Strict bound $H_1(\alpha) < e^{r-1}$ for $\alpha \in (0, 1)$ when $r > 2$. -/
theorem H1_lt_exp (hr : 2 < P.r) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    P.H1 α < Real.exp (P.r - 1) := by rw [← P.swap_H2]; exact P.swap.H2_lt_exp hr hα

/-- Lower bound $s \le \mathcal{H}_2(\beta)$. -/
theorem s_le_curlyH2 (β : ℝ) : P.s ≤ P.curlyH2 β := le_max_right _ _

/-- Lower bound $r \le \mathcal{H}_1(\alpha)$. -/
theorem r_le_curlyH1 (α : ℝ) : P.r ≤ P.curlyH1 α := le_max_right _ _

/-- Strict positivity $0 < \mathcal{H}_2(\beta)$. -/
theorem curlyH2_pos (β : ℝ) : 0 < P.curlyH2 β := lt_of_lt_of_le P.s_pos (P.s_le_curlyH2 β)

/-- Strict positivity $0 < \mathcal{H}_1(\alpha)$. -/
theorem curlyH1_pos (α : ℝ) : 0 < P.curlyH1 α := lt_of_lt_of_le P.r_pos (P.r_le_curlyH1 α)

end UpperBound

end RickerParams

/-! ### One-dimensional Ricker calculus helpers -/

private noncomputable def ricker1D (c γ z : ℝ) : ℝ := z * ((1 - γ) * Real.exp (c - z) + γ)

private noncomputable def ricker1DDeriv (c γ z : ℝ) : ℝ :=
  (1 - z) * (1 - γ) * Real.exp (c - z) + γ

private theorem hasDerivAt_ricker1D (c γ z : ℝ) :
    HasDerivAt (ricker1D c γ) (ricker1DDeriv c γ z) z := by
  unfold ricker1D ricker1DDeriv
  have hexp : HasDerivAt (fun u ↦ Real.exp (c - u)) (Real.exp (c - z) * (0 - 1)) z :=
    ((hasDerivAt_const z c).sub (hasDerivAt_id' z)).exp
  convert (hasDerivAt_id' z).mul ((hexp.const_mul (1 - γ)).add_const γ) using 1
  ring

private theorem hasDerivAt_ricker1DDeriv (c γ z : ℝ) :
    HasDerivAt (ricker1DDeriv c γ) ((z - 2) * (1 - γ) * Real.exp (c - z)) z := by
  unfold ricker1DDeriv
  have hexp : HasDerivAt (fun u ↦ Real.exp (c - u)) (Real.exp (c - z) * (0 - 1)) z :=
    ((hasDerivAt_const z c).sub (hasDerivAt_id' z)).exp
  have hlin : HasDerivAt (fun u ↦ (1 - u) * (1 - γ)) ((0 - 1) * (1 - γ)) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).mul_const (1 - γ)
  convert (hlin.mul hexp).add_const γ using 1
  ring

private theorem strictAntiOn_ricker1DDeriv_Iic (c : ℝ) {γ : ℝ} (hγ : γ < 1) :
    StrictAntiOn (ricker1DDeriv c γ) (Set.Iic 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 2)
    (fun z _ ↦ (hasDerivAt_ricker1DDeriv c γ z).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Iic] at hz
  rw [(hasDerivAt_ricker1DDeriv c γ z).deriv]
  have hpos : 0 < (1 - γ) * Real.exp (c - z) := mul_pos (sub_pos.mpr hγ) (Real.exp_pos _)
  nlinarith [sub_neg.mpr hz]

private theorem strictMonoOn_ricker1DDeriv_Ici (c : ℝ) {γ : ℝ} (hγ : γ < 1) :
    StrictMonoOn (ricker1DDeriv c γ) (Set.Ici 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 2)
    (fun z _ ↦ (hasDerivAt_ricker1DDeriv c γ z).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Ici] at hz
  rw [(hasDerivAt_ricker1DDeriv c γ z).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hγ)) (Real.exp_pos _)

private theorem not_isLocalMax_ricker1D_of_gt_two {c γ y : ℝ} (hγ : γ < 1) (hy : 2 < y) :
    ¬ IsLocalMax (ricker1D c γ) y := by
  intro hmax
  have hderiv0 : ricker1DDeriv c γ y = 0 := by
    have h := hmax.deriv_eq_zero; rwa [(hasDerivAt_ricker1D c γ y).deriv] at h
  have hmono : StrictMonoOn (ricker1D c γ) (Set.Ici y) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici y)
      (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Ici] at hz; rw [(hasDerivAt_ricker1D c γ z).deriv]
    linarith [strictMonoOn_ricker1DDeriv_Ici c hγ hy.le (lt_trans hy hz).le hz]
  rcases Metric.mem_nhds_iff.mp hmax with ⟨δ, hδ, hball⟩
  have hz_ball : y + δ / 2 ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, Real.dist_eq, show (y + δ / 2) - y = δ / 2 by ring,
      abs_of_pos (half_pos hδ)]
    linarith
  have hle : ricker1D c γ (y + δ / 2) ≤ ricker1D c γ y := hball hz_ball
  linarith [hmono le_rfl (by linarith : y ≤ y + δ / 2) (by linarith)]

private theorem ricker1D_H_term (c γ z : ℝ) (hγ_lt : γ < 1) :
    ricker1D c γ z ≤ (1 - γ) * Real.exp (c - 1) + γ * z := by
  unfold ricker1D
  have heq : z * ((1 - γ) * Real.exp (c - z) + γ) =
      (1 - γ) * Real.exp c * (z * Real.exp (-z)) + γ * z := by
    rw [show c - z = c + (-z) by ring, Real.exp_add]; ring
  have h1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one z)
    (mul_nonneg (sub_nonneg.mpr hγ_lt.le) (Real.exp_pos c).le)
  have h2 : (1 - γ) * Real.exp c * Real.exp (-1) = (1 - γ) * Real.exp (c - 1) := by
    rw [mul_assoc, ← Real.exp_add, show c + (-1) = c - 1 by ring]
  linarith

private theorem ricker1D_strictMono_of_ge {c γ : ℝ}
    (hγ_ge : Real.exp (c - 2) / (Real.exp (c - 2) + 1) ≤ γ) (hγ_lt : γ < 1) :
    StrictMono (ricker1D c γ) := by
  have hderiv2 : 0 ≤ ricker1DDeriv c γ 2 := by
    unfold ricker1DDeriv; linarith [(div_le_iff₀ (by linarith [Real.exp_pos (c - 2)])).mp hγ_ge]
  have hleft : StrictMonoOn (ricker1D c γ) (Set.Iic 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 2)
      (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Iic] at hz; rw [(hasDerivAt_ricker1D c γ z).deriv]
    linarith [strictAntiOn_ricker1DDeriv_Iic c hγ_lt hz.le le_rfl hz]
  have hright : StrictMonoOn (ricker1D c γ) (Set.Ici 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 2)
      (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Ici] at hz; rw [(hasDerivAt_ricker1D c γ z).deriv]
    linarith [strictMonoOn_ricker1DDeriv_Ici c hγ_lt le_rfl hz.le hz]
  intro x y hxy
  rcases le_total y 2 with hy2 | h2y
  · exact hleft (le_trans hxy.le hy2) hy2 hxy
  · rcases le_total 2 x with h2x | hx2
    · exact hright h2x h2y hxy
    · rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
      · exact hright le_rfl h2y hxy
      · rcases eq_or_lt_of_le h2y with rfl | h2y_lt
        · exact hleft hx2 le_rfl hxy
        · exact lt_trans (hleft hx2 le_rfl hx2_lt) (hright le_rfl h2y h2y_lt)

private theorem ricker1D_unique_localMax_of_lt {c γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < Real.exp (c - 2) / (Real.exp (c - 2) + 1)) :
    ∃ y₀ : ℝ, (IsLocalMax (ricker1D c γ) y₀ ∧
      y₀ ∈ Set.Ioo 1 2 ∧ ricker1D c γ y₀ < (1 - γ) * Real.exp (c - 1) + 2 * γ) ∧
      ∀ y : ℝ, IsLocalMax (ricker1D c γ) y → y = y₀ := by
  have hγ_lt_one : γ < 1 := by
    have hexp : 0 < Real.exp (c - 2) := Real.exp_pos _
    exact lt_trans hγ_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hd1 : 0 < ricker1DDeriv c γ 1 := by unfold ricker1DDeriv; ring_nf; exact hγ_pos
  have hd2 : ricker1DDeriv c γ 2 < 0 := by
    unfold ricker1DDeriv; linarith [(lt_div_iff₀ (by linarith [Real.exp_pos (c - 2)])).mp hγ_lt]
  rcases intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2)
      (fun z _ ↦ (hasDerivAt_ricker1DDeriv c γ z).continuousAt.continuousWithinAt) ⟨hd2, hd1⟩
      with ⟨y₀, hy₀_mem, hy₀_eq⟩
  have hanti := strictAntiOn_ricker1DDeriv_Iic c hγ_lt_one
  have hmono_left : StrictMonoOn (ricker1D c γ) (Set.Iic y₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic y₀)
      (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Iic] at hz; rw [(hasDerivAt_ricker1D c γ z).deriv]
    linarith [hanti (lt_trans hz hy₀_mem.2).le hy₀_mem.2.le hz]
  have hanti_right : StrictAntiOn (ricker1D c γ) (Set.Icc y₀ 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc y₀ 2)
      (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Icc] at hz; rw [(hasDerivAt_ricker1D c γ z).deriv]
    linarith [hanti hy₀_mem.2.le hz.2.le hz.1]
  have hisMax : IsLocalMax (ricker1D c γ) y₀ := by
    refine Filter.mem_of_superset (Iic_mem_nhds hy₀_mem.2) (fun z hz ↦ ?_)
    rcases lt_trichotomy z y₀ with hlt | rfl | hgt
    · exact (hmono_left hlt.le le_rfl hlt).le
    · exact le_rfl
    · exact (hanti_right ⟨le_rfl, hy₀_mem.2.le⟩ ⟨hgt.le, hz⟩ hgt).le
  have hval_lt : ricker1D c γ y₀ < (1 - γ) * Real.exp (c - 1) + 2 * γ := by
    have h1 := ricker1D_H_term c γ y₀ hγ_lt_one; nlinarith [hy₀_mem.2]
  refine ⟨y₀, ⟨hisMax, hy₀_mem, hval_lt⟩, fun y hy_max ↦ ?_⟩
  rcases le_or_gt y 2 with hy2 | hy2
  · have hy_deriv : ricker1DDeriv c γ y = 0 := by
      have h := hy_max.deriv_eq_zero; rwa [(hasDerivAt_ricker1D c γ y).deriv] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hanti (lt_trans hlt hy₀_mem.2).le hy₀_mem.2.le hlt]
    · linarith [hanti hy₀_mem.2.le hy2 hgt]
  · exact False.elim (not_isLocalMax_ricker1D_of_gt_two hγ_lt_one hy2 hy_max)

private theorem ricker1D_le_max_bound {c γ y : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Icc 0 (max ((1 - γ) * Real.exp (c - 1) + 2 * γ) c)) :
    ricker1D c γ y ≤ max ((1 - γ) * Real.exp (c - 1) + 2 * γ) c := by
  have hle_two : ∀ z : ℝ, z ≤ 2 → ricker1D c γ z ≤ (1 - γ) * Real.exp (c - 1) + 2 * γ := by
    intro z hz2; have h1 := ricker1D_H_term c γ z hγ.2; nlinarith [hγ.1]
  rcases le_or_gt y 2 with hy2 | h2y
  · exact le_trans (hle_two y hy2) (le_max_left _ _)
  · rcases le_or_gt c y with hcy | hyc
    · unfold ricker1D
      have hexp : Real.exp (c - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hcomb : (1 - γ) * Real.exp (c - y) + γ ≤ 1 := by nlinarith [hγ.2]
      exact le_trans (by nlinarith [hy.1]) hy.2
    · rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (lt_trans h2y hyc).le)
          (fun z _ ↦ (hasDerivAt_ricker1D c γ z).continuousAt.continuousWithinAt) with
        ⟨y₀, hy₀_mem, hy₀_max⟩
      have hy_le_y₀ : ricker1D c γ y ≤ ricker1D c γ y₀ := hy₀_max ⟨h2y.le, hyc.le⟩
      rcases eq_or_lt_of_le hy₀_mem.1 with rfl | h2y₀
      · exact le_trans hy_le_y₀ (le_trans (hle_two 2 le_rfl) (le_max_left _ _))
      · rcases eq_or_lt_of_le hy₀_mem.2 with hy₀_eq_c | hy₀c
        · rw [hy₀_eq_c] at hy_le_y₀
          have hval_c : ricker1D c γ c = c := by unfold ricker1D; simp
          exact le_trans hy_le_y₀ (by rw [hval_c]; exact le_max_right _ _)
        · exact False.elim (not_isLocalMax_ricker1D_of_gt_two hγ.2 h2y₀
            (hy₀_max.isLocalMax (Icc_mem_nhds h2y₀ hy₀c)))

namespace RickerParams

section UpperBoundTheorems

variable (P : RickerParams)

/-- First derivative $g'_y(\beta, 0, y) = (1 - y)(1 - \beta)e^{s - y} + \beta$. -/
theorem hasDerivAt_g_zero_left (β y : ℝ) :
    HasDerivAt (fun z ↦ P.g β 0 z) ((1 - y) * (1 - β) * Real.exp (P.s - y) + β) y := by
  have hfun : (fun z ↦ P.g β 0 z) = ricker1D P.s β := by ext z; rw [P.g_zero_left]; rfl
  exact hfun ▸ hasDerivAt_ricker1D P.s β y

/-- Explicit `deriv` formula for $y \mapsto g(\beta, 0, y)$. -/
theorem deriv_g_zero_left (β y : ℝ) :
    deriv (fun z ↦ P.g β 0 z) y = (1 - y) * (1 - β) * Real.exp (P.s - y) + β :=
  (P.hasDerivAt_g_zero_left β y).deriv

/-- First derivative $f'_x(\alpha, x, 0) = (1 - x)(1 - \alpha)e^{r - x} + \alpha$. -/
theorem hasDerivAt_f_zero_right (α x : ℝ) :
    HasDerivAt (fun z ↦ P.f α z 0) ((1 - x) * (1 - α) * Real.exp (P.r - x) + α) x := by
  rw [← P.swap_g_zero_left]; exact P.swap.hasDerivAt_g_zero_left α x

/-- Explicit `deriv` formula for $x \mapsto f(\alpha, x, 0)$. -/
theorem deriv_f_zero_right (α x : ℝ) :
    deriv (fun z ↦ P.f α z 0) x = (1 - x) * (1 - α) * Real.exp (P.r - x) + α :=
  (P.hasDerivAt_f_zero_right α x).deriv

/-- Unimodal local-maximum regime ($\beta \in (0, \beta_1)$): $y \mapsto g(\beta, 0, y)$ admits a
unique local maximum $\bar y \in \mathbb{R}$, satisfying $\bar y \in (1, 2)$ and
$g(\beta, 0, \bar y) < H_2(\beta)$. -/
theorem lem_locmax_a_lt {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < P.beta1) :
    (∃! y : ℝ, IsLocalMax (fun z ↦ P.g β 0 z) y) ∧
      ∃ y : ℝ, IsLocalMax (fun z ↦ P.g β 0 z) y ∧
        y ∈ Set.Ioo 1 2 ∧ P.g β 0 y < P.H2 β := by
  have hfun : (fun z ↦ P.g β 0 z) = ricker1D P.s β := by ext z; rw [P.g_zero_left]; rfl
  rw [hfun, H2_apply]; rw [beta1_def] at hβ_lt
  rcases ricker1D_unique_localMax_of_lt hβ_pos hβ_lt with ⟨y₀, ⟨h1, h2, h3⟩, huniq⟩
  refine ⟨⟨y₀, h1, huniq⟩, y₀, h1, h2, ?_⟩
  rw [P.g_zero_left]; exact h3

/-- Monotone regime ($\beta \in [\beta_1, 1)$): $y \mapsto g(\beta, 0, y)$ is strictly increasing
on $\mathbb{R}$ (hence monotone on $[0, \infty)$). -/
theorem lem_locmax_a_ge {β : ℝ} (hβ_ge : P.beta1 ≤ β) (hβ_lt : β < 1) :
    StrictMono (fun z ↦ P.g β 0 z) ∧ MonotoneOn (fun z ↦ P.g β 0 z) (Set.Ici 0) := by
  have hfun : (fun z ↦ P.g β 0 z) = ricker1D P.s β := by ext z; rw [P.g_zero_left]; rfl
  rw [hfun]; rw [beta1_def] at hβ_ge
  have hsm := ricker1D_strictMono_of_ge hβ_ge hβ_lt
  exact ⟨hsm, hsm.monotone.monotoneOn _⟩

/-- Comparison $H_2(\beta) < s \iff \beta > \beta_2$ when $s > 2$. -/
theorem lem_locmax_b (hs : 2 < P.s) (β : ℝ) : P.H2 β < P.s ↔ P.beta2 < β := by
  rw [H2_apply, beta2_def]; have hexp := P.s_lt_exp_s_sub_one hs
  rw [div_lt_iff₀ (by linarith : 0 < Real.exp (P.s - 1) - 2)]
  constructor <;> intro h <;> nlinarith

/-- Identity $\mathcal{H}_2(\beta) = s$ when $s > 2$ and $\beta \ge \beta_2$. -/
theorem curlyH2_eq_s_of_ge (hs : 2 < P.s) {β : ℝ} (hβ : P.beta2 ≤ β) :
    P.curlyH2 β = P.s := by
  rw [curlyH2_apply, max_eq_right_iff, H2_apply]; rw [beta2_def] at hβ
  nlinarith [P.s_lt_exp_s_sub_one hs, (div_le_iff₀ (by linarith [P.s_lt_exp_s_sub_one hs] :
    0 < Real.exp (P.s - 1) - 2)).mp hβ]

/-- Identity $\mathcal{H}_2(\beta) = H_2(\beta)$ when $s > 2$ and $\beta \le \beta_2$. -/
theorem curlyH2_eq_H2_of_le (hs : 2 < P.s) {β : ℝ} (hβ : β ≤ P.beta2) :
    P.curlyH2 β = P.H2 β := by
  rw [curlyH2_apply, max_eq_left_iff, H2_apply]; rw [beta2_def] at hβ
  nlinarith [P.s_lt_exp_s_sub_one hs, (le_div_iff₀ (by linarith [P.s_lt_exp_s_sub_one hs] :
    0 < Real.exp (P.s - 1) - 2)).mp hβ]

/-- Dominance $g(\beta, x, y) \le g(\beta, 0, y)$ for $x \ge 0$, $y \ge 0$, $\beta \le 1$. -/
theorem g_le_g_zero_left {β x y : ℝ} (hβ : β ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.g β x y ≤ P.g β 0 y := by
  rw [g_def, g_zero_left]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [Real.exp_le_exp.mpr (by nlinarith [P.b_pos] : P.s - P.b * x - y ≤ P.s - y)]) hy

/-- Upper dominance $f(\alpha, x, y) \le f(\alpha, x, 0)$ for $x \ge 0$, $y \ge 0$,
$\alpha \le 1$. -/
theorem f_le_f_zero_right {α x y : ℝ} (hα : α ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.f α x y ≤ P.f α x 0 := by
  rw [← P.swap_g, ← P.swap_g]; exact P.swap.g_le_g_zero_left hα hy hx

/-- Upper bound $g(\beta, x, y) \le \mathcal{H}_2(\beta)$ for $\beta \in (0, 1)$, $x \ge 0$, and
$y \in [0, \mathcal{H}_2(\beta)]$. -/
theorem lem_locmax_c {β x y : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hx : 0 ≤ x)
    (hy : y ∈ Set.Icc 0 (P.curlyH2 β)) :
    P.g β x y ≤ P.curlyH2 β := by
  calc P.g β x y ≤ P.g β 0 y := P.g_le_g_zero_left hβ.2.le hx hy.1
    _ = ricker1D P.s β y := by rw [P.g_zero_left]; rfl
    _ ≤ P.curlyH2 β := by
        rw [curlyH2_apply, H2_apply] at hy ⊢; exact ricker1D_le_max_bound hβ hy

/-- Upper bound $g(\beta, x, y) \le H$ for any $H > \mathcal{H}_2(\beta)$, $\beta \in (0, 1)$,
$x \ge 0$, and $y \in [0, H]$. -/
theorem lem_locmax_d {β x y H : ℝ} (hH : P.curlyH2 β < H) (hβ : β ∈ Set.Ioo 0 1)
    (hx : 0 ≤ x) (hy : y ∈ Set.Icc 0 H) :
    P.g β x y ≤ H := by
  rcases le_or_gt y (P.curlyH2 β) with hle | hgt
  · exact le_trans (P.lem_locmax_c hβ hx ⟨hy.1, hle⟩) hH.le
  · have hsy : P.s < y := lt_of_le_of_lt (P.s_le_curlyH2 β) hgt
    have hexp : Real.exp (P.s - y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hg0 : P.g β 0 y < y := by
      rw [P.g_zero_left]
      have hcomb : (1 - β) * Real.exp (P.s - y) + β < 1 := by nlinarith [hβ.2]
      nlinarith [lt_trans P.s_pos hsy]
    exact le_trans (P.g_le_g_zero_left hβ.2.le hx hy.1) (le_trans hg0.le hy.2)

/-- Unimodal local-maximum regime ($\alpha \in (0, \alpha_1)$): $x \mapsto f(\alpha, x, 0)$ admits
a unique local maximum $\bar x \in \mathbb{R}$, satisfying $\bar x \in (1, 2)$ and
$f(\alpha, \bar x, 0) < H_1(\alpha)$. -/
theorem lem_locmax_e_lt {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < P.alpha1) :
    (∃! x : ℝ, IsLocalMax (fun z ↦ P.f α z 0) x) ∧
      ∃ x : ℝ, IsLocalMax (fun z ↦ P.f α z 0) x ∧
        x ∈ Set.Ioo 1 2 ∧ P.f α x 0 < P.H1 α := by
  have h := P.swap.lem_locmax_a_lt hα_pos (by rwa [P.swap_beta1])
  simpa only [P.swap_g_zero_left, P.swap_g, P.swap_H2] using h

/-- Monotone regime ($\alpha \in [\alpha_1, 1)$): $x \mapsto f(\alpha, x, 0)$ is strictly
increasing on $\mathbb{R}$ (hence monotone on $[0, \infty)$). -/
theorem lem_locmax_e_ge {α : ℝ} (hα_ge : P.alpha1 ≤ α) (hα_lt : α < 1) :
    StrictMono (fun z ↦ P.f α z 0) ∧ MonotoneOn (fun z ↦ P.f α z 0) (Set.Ici 0) := by
  rw [← P.swap_g_zero_left]; exact P.swap.lem_locmax_a_ge (by rwa [P.swap_beta1]) hα_lt

/-- Comparison $H_1(\alpha) < r \iff \alpha > \alpha_2$ when $r > 2$. -/
theorem lem_locmax_f (hr : 2 < P.r) (α : ℝ) : P.H1 α < P.r ↔ P.alpha2 < α := by
  rw [← P.swap_H2, ← P.swap_beta2]; exact P.swap.lem_locmax_b hr α

/-- Identity $\mathcal{H}_1(\alpha) = r$ when $r > 2$ and $\alpha \ge \alpha_2$. -/
theorem curlyH1_eq_r_of_ge (hr : 2 < P.r) {α : ℝ} (hα : P.alpha2 ≤ α) :
    P.curlyH1 α = P.r := by
  rw [← P.swap_curlyH2]; exact P.swap.curlyH2_eq_s_of_ge hr (by rwa [P.swap_beta2])

/-- Identity $\mathcal{H}_1(\alpha) = H_1(\alpha)$ when $r > 2$ and $\alpha \le \alpha_2$. -/
theorem curlyH1_eq_H1_of_le (hr : 2 < P.r) {α : ℝ} (hα : α ≤ P.alpha2) :
    P.curlyH1 α = P.H1 α := by
  rw [← P.swap_curlyH2, ← P.swap_H2]; exact P.swap.curlyH2_eq_H2_of_le hr (by rwa [P.swap_beta2])

/-- Upper bound $f(\alpha, x, y) \le \mathcal{H}_1(\alpha)$ for $\alpha \in (0, 1)$,
$x \in [0, \mathcal{H}_1(\alpha)]$, and $y \ge 0$. -/
theorem lem_locmax_g {α x y : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 (P.curlyH1 α)) (hy : 0 ≤ y) :
    P.f α x y ≤ P.curlyH1 α := by
  rw [← P.swap_g, ← P.swap_curlyH2]; exact P.swap.lem_locmax_c hα hy (by rwa [P.swap_curlyH2])

/-- Upper bound $f(\alpha, x, y) \le H$ for any $H > \mathcal{H}_1(\alpha)$, $\alpha \in (0, 1)$,
$x \in [0, H]$, and $y \ge 0$. -/
theorem lem_locmax_h {α x y H : ℝ} (hH : P.curlyH1 α < H) (hα : α ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 H) (hy : 0 ≤ y) :
    P.f α x y ≤ H := by
  rw [← P.swap_g]; exact P.swap.lem_locmax_d (by rwa [P.swap_curlyH2]) hα hy hx

end UpperBoundTheorems

end RickerParams

/-- Counterexample showing that $H_2(\beta) < s$ can fail for $\beta \in (\max\{\beta_2, 0\}, 1)$
when $s \le 2$: at $(r, s, a, b) = (1, 3/2, 1/2, 1/2)$ and $\beta = 1/2$, all standing coexistence
conditions hold and $\beta > \beta_2$, yet $H_2(\beta) > s$. -/
theorem lem_locmax_b_counterexample :
    ∃ (P : RickerParams) (β : ℝ),
      β ∈ Set.Ioo 0 1 ∧ P.beta2 < β ∧ P.s < P.H2 β := by
  let P : RickerParams :=
    { r := 1, s := 3 / 2, a := 1 / 2, b := 1 / 2, a_pos := by norm_num, a_lt_one := by norm_num,
      b_pos := by norm_num, b_lt_one := by norm_num,
      as_lt_r := by norm_num, br_lt_s := by norm_num }
  have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  refine ⟨P, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [RickerParams.beta2_def]
    change (Real.exp (3 / 2 - 1) - 3 / 2) / (Real.exp (3 / 2 - 1) - 2) < 1 / 2
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    have hlt : Real.exp (1 / 2) < 2 := by
      have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith [div_neg_of_pos_of_neg (by linarith : 0 < Real.exp (1 / 2) - 3 / 2)
      (by linarith : Real.exp (1 / 2) - 2 < 0)]
  · rw [RickerParams.H2_apply]
    change (3 / 2 : ℝ) < (1 - 1 / 2) * Real.exp (3 / 2 - 1) + 2 * (1 / 2)
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; linarith

/-- Counterexample showing $H_1(\alpha) < s$ can fail for $\alpha \in (\alpha_2, 1)$ even when
$r > 2$ and $s > 2$: at $(r, s, a, b) = (10, 3, 1/5, 1/4)$ and $\alpha = (\alpha_2 + 1) / 2$, all
coexistence conditions hold and $\alpha \in (\alpha_2, 1)$, yet $H_1(\alpha) = 6 > 3 = s$. -/
theorem lem_locmax_f_counterexample :
    ∃ (P : RickerParams) (α : ℝ),
      2 < P.r ∧ 2 < P.s ∧ α ∈ Set.Ioo P.alpha2 1 ∧ P.s < P.H1 α := by
  let P : RickerParams :=
    { r := 10, s := 3, a := 1 / 5, b := 1 / 4, a_pos := by norm_num, a_lt_one := by norm_num,
      b_pos := by norm_num, b_lt_one := by norm_num,
      as_lt_r := by norm_num, br_lt_s := by norm_num }
  have hr : 2 < P.r := by change (2 : ℝ) < 10; norm_num
  have hs : 2 < P.s := by change (2 : ℝ) < 3; norm_num
  have hα2 : P.alpha2 ∈ Set.Ioo 0 1 := P.alpha2_mem_Ioo hr
  refine ⟨P, (P.alpha2 + 1) / 2, hr, hs, ⟨by linarith [hα2.2], by linarith [hα2.2]⟩, ?_⟩
  rw [RickerParams.H1_apply, RickerParams.alpha2_def]
  change (3 : ℝ) < (1 - ((Real.exp (10 - 1) - 10) / (Real.exp (10 - 1) - 2) + 1) / 2) *
      Real.exp (10 - 1) + 2 * (((Real.exp (10 - 1) - 10) / (Real.exp (10 - 1) - 2) + 1) / 2)
  have hne : Real.exp (10 - 1) - 2 ≠ 0 := by linarith [P.r_lt_exp_r_sub_one hr]
  have hval : (1 - ((Real.exp (10 - 1) - 10) / (Real.exp (10 - 1) - 2) + 1) / 2) *
      Real.exp (10 - 1) + 2 * (((Real.exp (10 - 1) - 10) / (Real.exp (10 - 1) - 2) + 1) / 2) =
      6 := by field_simp [hne]; ring
  linarith

/-! ### Lower bounds and the invariant rectangle -/

private theorem csInf_image_compact {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) {φ : X → ℝ} (hφ : ContinuousOn φ S) :
    (∃ z₀ ∈ S, sInf (φ '' S) = φ z₀) ∧ (∀ z ∈ S, sInf (φ '' S) ≤ φ z) ∧
      (∀ m : ℝ, (∀ z ∈ S, m ≤ φ z) → m ≤ sInf (φ '' S)) := by
  rcases hS.exists_isMinOn hne hφ with ⟨z₀, hz₀, hmin⟩
  have hbdd : BddBelow (φ '' S) := ⟨φ z₀, by rintro _ ⟨z, hz, rfl⟩; exact hmin hz⟩
  have himg : (φ '' S).Nonempty := hne.image φ
  exact ⟨⟨z₀, hz₀, le_antisymm (csInf_le hbdd ⟨z₀, hz₀, rfl⟩)
      (le_csInf himg (by rintro _ ⟨z, hz, rfl⟩; exact hmin hz))⟩,
    fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩,
    fun m hm ↦ le_csInf himg (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz)⟩

namespace RickerParams

section LowerBoundAndRectangle

variable (P : RickerParams)

/-- Auxiliary threshold $c_1(\beta) = r - a \mathcal{H}_2(\beta)$. -/
noncomputable def c1 (β : ℝ) : ℝ := P.r - P.a * P.curlyH2 β
theorem c1_def : P.c1 = fun β ↦ P.r - P.a * P.curlyH2 β := by rfl
theorem c1_apply (β : ℝ) : P.c1 β = P.r - P.a * P.curlyH2 β := by rfl

/-- Auxiliary threshold $c_2(\alpha) = s - b \mathcal{H}_1(\alpha)$. -/
noncomputable def c2 (α : ℝ) : ℝ := P.s - P.b * P.curlyH1 α
theorem c2_def : P.c2 = fun α ↦ P.s - P.b * P.curlyH1 α := by rfl
theorem c2_apply (α : ℝ) : P.c2 α = P.s - P.b * P.curlyH1 α := by rfl

/-- Lower control threshold $\tilde\alpha = \max\{\frac{e^{r-1} - s/b}{e^{r-1} - 2}, 0\}$. -/
noncomputable def tildeAlpha : ℝ :=
  max ((Real.exp (P.r - 1) - P.s / P.b) / (Real.exp (P.r - 1) - 2)) 0
theorem tildeAlpha_def :
    P.tildeAlpha = max ((Real.exp (P.r - 1) - P.s / P.b) / (Real.exp (P.r - 1) - 2)) 0 := by rfl

/-- Lower control threshold $\tilde\beta = \max\{\frac{e^{s-1} - r/a}{e^{s-1} - 2}, 0\}$. -/
noncomputable def tildeBeta : ℝ :=
  max ((Real.exp (P.s - 1) - P.r / P.a) / (Real.exp (P.s - 1) - 2)) 0
theorem tildeBeta_def :
    P.tildeBeta = max ((Real.exp (P.s - 1) - P.r / P.a) / (Real.exp (P.s - 1) - 2)) 0 := by rfl

/-- Value $u_1(\alpha, \beta) = \min\{u e^{-u} : u \in [c_1(\beta), \mathcal{H}_1(\alpha)]\}$. -/
noncomputable def u1 (α β : ℝ) : ℝ :=
  sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c1 β) (P.curlyH1 α))
theorem u1_def : P.u1 =
    fun α β ↦ sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c1 β) (P.curlyH1 α)) := by rfl
theorem u1_apply (α β : ℝ) :
    P.u1 α β = sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c1 β) (P.curlyH1 α)) := by rfl

/-- Value $u_2(\alpha, \beta) = \min\{u e^{-u} : u \in [c_2(\alpha), \mathcal{H}_2(\beta)]\}$. -/
noncomputable def u2 (α β : ℝ) : ℝ :=
  sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c2 α) (P.curlyH2 β))
theorem u2_def : P.u2 =
    fun α β ↦ sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c2 α) (P.curlyH2 β)) := by rfl
theorem u2_apply (α β : ℝ) :
    P.u2 α β = sInf ((fun u ↦ u * Real.exp (-u)) '' Set.Icc (P.c2 α) (P.curlyH2 β)) := by rfl

/-- Lower first-coordinate bound $\underline c_1(\alpha, \beta)$. -/
noncomputable def underlineC1 (α β : ℝ) : ℝ :=
  sInf ((fun z : ℝ × ℝ ↦ P.f α z.1 z.2) ''
    (Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β)))
theorem underlineC1_def :
    P.underlineC1 = fun α β ↦ sInf ((fun z : ℝ × ℝ ↦ P.f α z.1 z.2) ''
      (Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β))) := by rfl
theorem underlineC1_apply (α β : ℝ) :
    P.underlineC1 α β = sInf ((fun z : ℝ × ℝ ↦ P.f α z.1 z.2) ''
      (Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β))) := by rfl

/-- Lower second-coordinate bound $\underline c_2(\alpha, \beta)$. -/
noncomputable def underlineC2 (α β : ℝ) : ℝ :=
  sInf ((fun z : ℝ × ℝ ↦ P.g β z.1 z.2) ''
    (Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β)))
theorem underlineC2_def :
    P.underlineC2 = fun α β ↦ sInf ((fun z : ℝ × ℝ ↦ P.g β z.1 z.2) ''
      (Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β))) := by rfl
theorem underlineC2_apply (α β : ℝ) :
    P.underlineC2 α β = sInf ((fun z : ℝ × ℝ ↦ P.g β z.1 z.2) ''
      (Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β))) := by rfl

/-- Invariant closed rectangle $D_{\alpha, \beta} = [\underline c_1(\alpha, \beta),
\mathcal{H}_1(\alpha)] \times [\underline c_2(\alpha, \beta), \mathcal{H}_2(\beta)]$. -/
def D (α β : ℝ) : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Set.Icc (P.underlineC1 α β) (P.curlyH1 α) ∧
       u 1 ∈ Set.Icc (P.underlineC2 α β) (P.curlyH2 β)}
theorem D_def (α β : ℝ) :
    P.D α β = {u | u 0 ∈ Set.Icc (P.underlineC1 α β) (P.curlyH1 α) ∧
      u 1 ∈ Set.Icc (P.underlineC2 α β) (P.curlyH2 β)} := by rfl
@[simp] theorem mem_D_iff {α β : ℝ} {u : Fin 2 → ℝ} :
    u ∈ P.D α β ↔ u 0 ∈ Set.Icc (P.underlineC1 α β) (P.curlyH1 α) ∧
      u 1 ∈ Set.Icc (P.underlineC2 α β) (P.curlyH2 β) := Iff.rfl

/-- Enlarged invariant closed rectangle $D_{\alpha, \beta}(h) =
[\underline c_1(\alpha, \beta) - h, \mathcal{H}_1(\alpha)] \times
[\underline c_2(\alpha, \beta) - h, \mathcal{H}_2(\beta)]$. -/
def Dh (α β h : ℝ) : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Set.Icc (P.underlineC1 α β - h) (P.curlyH1 α) ∧
       u 1 ∈ Set.Icc (P.underlineC2 α β - h) (P.curlyH2 β)}
theorem Dh_def (α β h : ℝ) :
    P.Dh α β h = {u | u 0 ∈ Set.Icc (P.underlineC1 α β - h) (P.curlyH1 α) ∧
      u 1 ∈ Set.Icc (P.underlineC2 α β - h) (P.curlyH2 β)} := by rfl
@[simp] theorem mem_Dh_iff {α β h : ℝ} {u : Fin 2 → ℝ} :
    u ∈ P.Dh α β h ↔ u 0 ∈ Set.Icc (P.underlineC1 α β - h) (P.curlyH1 α) ∧
      u 1 ∈ Set.Icc (P.underlineC2 α β - h) (P.curlyH2 β) := Iff.rfl
@[simp] theorem Dh_zero (α β : ℝ) : P.Dh α β 0 = P.D α β := by ext u; simp

private theorem swap_tildeAlpha : P.swap.tildeAlpha = P.tildeBeta := by
  simp only [tildeAlpha_def, tildeBeta_def, swap]
private theorem swap_tildeBeta : P.swap.tildeBeta = P.tildeAlpha := by
  simp only [tildeAlpha_def, tildeBeta_def, swap]
private theorem swap_c1 (α : ℝ) : P.swap.c1 α = P.c2 α := by
  rw [c1_apply, c2_apply, P.swap_curlyH2]; rfl
private theorem swap_u1 (α β : ℝ) : P.swap.u1 β α = P.u2 α β := by
  simp only [u1_apply, u2_apply, P.swap_c1, P.swap_curlyH1]

/-- Inclusion $\tilde\beta \in [0, \beta_2)$ when $s > 2$. -/
theorem tildeBeta_mem_Ico (hs : 2 < P.s) : P.tildeBeta ∈ Set.Ico 0 P.beta2 := by
  rw [tildeBeta_def, beta2_def]
  have hexp : P.s < Real.exp (P.s - 1) := P.s_lt_exp_s_sub_one hs
  have hra : P.s < P.r / P.a := (lt_div_iff₀ P.a_pos).mpr (by linarith [P.as_lt_r])
  exact ⟨le_max_right _ _,
    max_lt (div_lt_div_of_pos_right (by linarith) (by linarith)) (P.beta2_mem_Ioo hs).1⟩

/-- Inclusion $\tilde\alpha \in [0, \alpha_2)$ when $r > 2$. -/
theorem tildeAlpha_mem_Ico (hr : 2 < P.r) : P.tildeAlpha ∈ Set.Ico 0 P.alpha2 := by
  rw [← P.swap_tildeBeta, ← P.swap_beta2]; exact P.swap.tildeBeta_mem_Ico hr

/-- Upper bound $\tilde\alpha < 1$ when $r > 2$. -/
theorem tildeAlpha_lt_one (hr : 2 < P.r) : P.tildeAlpha < 1 :=
  lt_trans (P.tildeAlpha_mem_Ico hr).2 (P.alpha2_mem_Ioo hr).2

/-- Upper bound $\tilde\beta < 1$ when $s > 2$. -/
theorem tildeBeta_lt_one (hs : 2 < P.s) : P.tildeBeta < 1 :=
  lt_trans (P.tildeBeta_mem_Ico hs).2 (P.beta2_mem_Ioo hs).2

/-- Strict positivity $c_1(\beta) > 0$ for $\beta > \tilde\beta$ when $s > 2$. -/
theorem c1_pos (hs : 2 < P.s) {β : ℝ} (hβ : P.tildeBeta < β) : 0 < P.c1 β := by
  rw [c1_apply]
  rcases le_or_gt P.beta2 β with hge | hlt
  · rw [P.curlyH2_eq_s_of_ge hs hge]; linarith [P.as_lt_r]
  · rw [P.curlyH2_eq_H2_of_le hs hlt.le, H2_apply]; rw [tildeBeta_def, max_lt_iff] at hβ
    have hexp : P.s < Real.exp (P.s - 1) := P.s_lt_exp_s_sub_one hs
    have hmul := (div_lt_iff₀ (by linarith : 0 < Real.exp (P.s - 1) - 2)).mp hβ.1
    have h1 : (1 - β) * Real.exp (P.s - 1) + 2 * β < P.r / P.a := by nlinarith
    nlinarith [(lt_div_iff₀ P.a_pos).mp h1, P.a_pos]

/-- Strict positivity $c_2(\alpha) > 0$ for $\alpha > \tilde\alpha$ when $r > 2$. -/
theorem c2_pos (hr : 2 < P.r) {α : ℝ} (hα : P.tildeAlpha < α) : 0 < P.c2 α := by
  rw [← P.swap_c1]; exact P.swap.c1_pos hr (by rwa [P.swap_tildeBeta])

/-- Strict inequality $c_1(\beta) < r$. -/
theorem c1_lt_r (β : ℝ) : P.c1 β < P.r := by
  rw [c1_apply]; nlinarith [P.a_pos, P.curlyH2_pos β]

/-- Strict inequality $c_2(\alpha) < s$. -/
theorem c2_lt_s (α : ℝ) : P.c2 α < P.s := by
  rw [c2_apply]; nlinarith [P.b_pos, P.curlyH1_pos α]

/-- Strict inequality $c_1(\beta) < \mathcal{H}_1(\alpha)$. -/
theorem c1_lt_curlyH1 (α β : ℝ) : P.c1 β < P.curlyH1 α :=
  lt_of_lt_of_le (P.c1_lt_r β) (P.r_le_curlyH1 α)

/-- Strict inequality $c_2(\alpha) < \mathcal{H}_2(\beta)$. -/
theorem c2_lt_curlyH2 (α β : ℝ) : P.c2 α < P.curlyH2 β :=
  lt_of_lt_of_le (P.c2_lt_s α) (P.s_le_curlyH2 β)

private theorem u1_spec (α β : ℝ) :
    (∃ u₀ ∈ Set.Icc (P.c1 β) (P.curlyH1 α), P.u1 α β = u₀ * Real.exp (-u₀)) ∧
      (∀ u ∈ Set.Icc (P.c1 β) (P.curlyH1 α), P.u1 α β ≤ u * Real.exp (-u)) ∧
      (∀ m : ℝ, (∀ u ∈ Set.Icc (P.c1 β) (P.curlyH1 α), m ≤ u * Real.exp (-u)) →
        m ≤ P.u1 α β) := by
  rw [u1_apply]
  exact csInf_image_compact isCompact_Icc
    (Set.nonempty_Icc.mpr (P.c1_lt_curlyH1 α β).le) (by fun_prop)

private theorem u2_spec (α β : ℝ) :
    (∃ u₀ ∈ Set.Icc (P.c2 α) (P.curlyH2 β), P.u2 α β = u₀ * Real.exp (-u₀)) ∧
      (∀ u ∈ Set.Icc (P.c2 α) (P.curlyH2 β), P.u2 α β ≤ u * Real.exp (-u)) ∧
      (∀ m : ℝ, (∀ u ∈ Set.Icc (P.c2 α) (P.curlyH2 β), m ≤ u * Real.exp (-u)) →
        m ≤ P.u2 α β) := by
  have h := P.swap.u1_spec β α
  simpa only [P.swap_c1, P.swap_curlyH1, P.swap_u1] using h

private theorem underlineC1_spec (α β : ℝ) :
    (∃ z₀ ∈ Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β),
        P.underlineC1 α β = P.f α z₀.1 z₀.2) ∧
      (∀ z ∈ Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β),
        P.underlineC1 α β ≤ P.f α z.1 z.2) ∧
      (∀ m : ℝ, (∀ z ∈ Set.Icc (P.c1 β) (P.curlyH1 α) ×ˢ Set.Icc 0 (P.curlyH2 β),
          m ≤ P.f α z.1 z.2) → m ≤ P.underlineC1 α β) := by
  rw [underlineC1_apply]
  have hcont : Continuous (fun z : ℝ × ℝ ↦ P.f α z.1 z.2) := by simp only [f_def]; fun_prop
  exact csInf_image_compact (isCompact_Icc.prod isCompact_Icc)
    ((Set.nonempty_Icc.mpr (P.c1_lt_curlyH1 α β).le).prod
      (Set.nonempty_Icc.mpr (P.curlyH2_pos β).le)) hcont.continuousOn

private theorem underlineC2_spec (α β : ℝ) :
    (∃ z₀ ∈ Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β),
        P.underlineC2 α β = P.g β z₀.1 z₀.2) ∧
      (∀ z ∈ Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β),
        P.underlineC2 α β ≤ P.g β z.1 z.2) ∧
      (∀ m : ℝ, (∀ z ∈ Set.Icc 0 (P.curlyH1 α) ×ˢ Set.Icc (P.c2 α) (P.curlyH2 β),
          m ≤ P.g β z.1 z.2) → m ≤ P.underlineC2 α β) := by
  rw [underlineC2_apply]
  have hcont : Continuous (fun z : ℝ × ℝ ↦ P.g β z.1 z.2) := by simp only [g_def]; fun_prop
  exact csInf_image_compact (isCompact_Icc.prod isCompact_Icc)
    ((Set.nonempty_Icc.mpr (P.curlyH1_pos α).le).prod
      (Set.nonempty_Icc.mpr (P.c2_lt_curlyH2 α β).le)) hcont.continuousOn

private theorem swap_underlineC1 (α β : ℝ) : P.swap.underlineC1 β α = P.underlineC2 α β := by
  apply le_antisymm
  · refine (P.underlineC2_spec α β).2.2 _ fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    rw [← P.swap_f]
    exact (P.swap.underlineC1_spec β α).2.1 (y, x)
      ⟨by rwa [P.swap_c1, P.swap_curlyH1], by rwa [P.swap_curlyH2]⟩
  · refine (P.swap.underlineC1_spec β α).2.2 _ fun ⟨y, x⟩ ⟨hy, hx⟩ ↦ ?_
    rw [P.swap_f]
    exact (P.underlineC2_spec α β).2.1 (x, y)
      ⟨by rwa [← P.swap_curlyH2], by rwa [← P.swap_c1, ← P.swap_curlyH1]⟩

/-- Attainment of the minimum defining `underlineC1`. -/
theorem exists_eq_underlineC1 (α β : ℝ) :
    ∃ x ∈ Set.Icc (P.c1 β) (P.curlyH1 α), ∃ y ∈ Set.Icc 0 (P.curlyH2 β),
      P.underlineC1 α β = P.f α x y := by
  rcases (P.underlineC1_spec α β).1 with ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩; exact ⟨x, hx, y, hy, heq⟩

/-- Attainment of the minimum defining `underlineC2`. -/
theorem exists_eq_underlineC2 (α β : ℝ) :
    ∃ x ∈ Set.Icc 0 (P.curlyH1 α), ∃ y ∈ Set.Icc (P.c2 α) (P.curlyH2 β),
      P.underlineC2 α β = P.g β x y := by
  rcases (P.underlineC2_spec α β).1 with ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩; exact ⟨x, hx, y, hy, heq⟩

/-- Antitonicity of $\mathcal{H}_1$ and $\mathcal{H}_2$ when $r > 2$ and $s > 2$. -/
theorem lem_alphainvar0_a (hr : 2 < P.r) (hs : 2 < P.s) :
    Antitone P.curlyH1 ∧ Antitone P.curlyH2 := by
  have h1 : ∀ Q : RickerParams, 2 < Q.r → Antitone Q.curlyH1 := fun Q hQr x y hxy ↦ by
    rw [curlyH1_apply, curlyH1_apply, H1_apply, H1_apply]
    have hexp : 2 < Real.exp (Q.r - 1) := lt_trans hQr (Q.r_lt_exp_r_sub_one hQr)
    exact max_le_max_right Q.r (by nlinarith)
  exact ⟨h1 P hr, fun x y hxy ↦ by simpa only [P.swap_curlyH1] using h1 P.swap hs hxy⟩

/-- Monotonicity of $c_1$ and $c_2$ when $r > 2$ and $s > 2$. -/
theorem lem_alphainvar0_b (hr : 2 < P.r) (hs : 2 < P.s) :
    Monotone P.c1 ∧ Monotone P.c2 := by
  rcases P.lem_alphainvar0_a hr hs with ⟨hH1, hH2⟩
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [c1_apply, c1_apply]; nlinarith [P.a_pos, hH2 hxy]
  · rw [c2_apply, c2_apply]; nlinarith [P.b_pos, hH1 hxy]

private theorem underlineC1_le_f_of_ge {α₁ α₂ β₂ x y : ℝ}
    (hα : α₂ ≤ α₁) (hα₁ : α₁ < 1) (hx_pos : 0 < x)
    (hx : x ∈ Set.Icc (P.c1 β₂) (P.curlyH1 α₂)) (hy : y ≤ P.curlyH2 β₂) :
    P.underlineC1 α₂ β₂ ≤ P.f α₁ x y := by
  have hf1 : P.f α₁ x (P.curlyH2 β₂) ≤ P.f α₁ x y := by
    rw [f_def, f_def]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [Real.exp_le_exp.mpr (by nlinarith [P.a_pos] :
        P.r - x - P.a * P.curlyH2 β₂ ≤ P.r - x - P.a * y)]) hx_pos.le
  have hf2 : P.f α₂ x (P.curlyH2 β₂) ≤ P.f α₁ x (P.curlyH2 β₂) := by
    rw [f_def, f_def]
    have hexp_le : Real.exp (P.r - x - P.a * P.curlyH2 β₂) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr; have := hx.1; rw [c1_apply] at this; linarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) hx_pos.le
  linarith [(P.underlineC1_spec α₂ β₂).2.1 (x, P.curlyH2 β₂)
    ⟨hx, ⟨(P.curlyH2_pos β₂).le, le_rfl⟩⟩]

private theorem underlineC1_mono_aux (hs : 2 < P.s) {α₁ α₂ β₁ β₂ : ℝ}
    (hα : α₂ ≤ α₁) (hα₁ : α₁ < 1) (hβ₂ : P.tildeBeta < β₂) (hβ : β₂ ≤ β₁)
    (hH1_le : P.curlyH1 α₁ ≤ P.curlyH1 α₂) (hH2_le : P.curlyH2 β₁ ≤ P.curlyH2 β₂)
    (hc1_le : P.c1 β₂ ≤ P.c1 β₁) :
    P.underlineC1 α₂ β₂ ≤ P.underlineC1 α₁ β₁ :=
  (P.underlineC1_spec α₁ β₁).2.2 _ fun _ ⟨hx, hy⟩ ↦
    P.underlineC1_le_f_of_ge hα hα₁ (lt_of_lt_of_le (P.c1_pos hs (lt_of_lt_of_le hβ₂ hβ)) hx.1)
      ⟨le_trans hc1_le hx.1, le_trans hx.2 hH1_le⟩ (le_trans hy.2 hH2_le)

/-- Monotonicity of $u_1, u_2, \underline c_1, \underline c_2$ for
$\tilde\alpha < \alpha_2 \le \alpha_1 < 1$ and $\tilde\beta < \beta_2 \le \beta_1 < 1$. -/
theorem lem_alphainvar0_c (hr : 2 < P.r) (hs : 2 < P.s)
    {α₁ α₂ β₁ β₂ : ℝ} (hα₂ : P.tildeAlpha < α₂) (hα : α₂ ≤ α₁) (hα₁ : α₁ < 1)
    (hβ₂ : P.tildeBeta < β₂) (hβ : β₂ ≤ β₁) (hβ₁ : β₁ < 1) :
    P.u1 α₂ β₂ ≤ P.u1 α₁ β₁ ∧ P.u2 α₂ β₂ ≤ P.u2 α₁ β₁ ∧
      P.underlineC1 α₂ β₂ ≤ P.underlineC1 α₁ β₁ ∧
      P.underlineC2 α₂ β₂ ≤ P.underlineC2 α₁ β₁ := by
  rcases P.lem_alphainvar0_a hr hs with ⟨hH1, hH2⟩
  rcases P.lem_alphainvar0_b hr hs with ⟨hc1, hc2⟩
  refine ⟨(P.u1_spec α₁ β₁).2.2 _ fun u hu ↦
      (P.u1_spec α₂ β₂).2.1 u ⟨le_trans (hc1 hβ) hu.1, le_trans hu.2 (hH1 hα)⟩,
    (P.u2_spec α₁ β₁).2.2 _ fun u hu ↦
      (P.u2_spec α₂ β₂).2.1 u ⟨le_trans (hc2 hα) hu.1, le_trans hu.2 (hH2 hβ)⟩,
    P.underlineC1_mono_aux hs hα hα₁ hβ₂ hβ (hH1 hα) (hH2 hβ) (hc1 hβ), ?_⟩
  rw [← P.swap_underlineC1, ← P.swap_underlineC1]
  exact P.swap.underlineC1_mono_aux hr hβ hβ₁ (by rwa [P.swap_tildeBeta]) hα
    (by simpa only [P.swap_curlyH1] using hH2 hβ) (by simpa only [P.swap_curlyH2] using hH1 hα)
    (by simpa only [P.swap_c1] using hc2 hα)

/-- Positivity of $u_1(\alpha, \beta)$ and $u_2(\alpha, \beta)$ for $\alpha > \tilde\alpha$ and
$\beta > \tilde\beta$ when $r > 2$ and $s > 2$. -/
theorem u1_u2_pos (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : P.tildeAlpha < α) (hβ : P.tildeBeta < β) :
    0 < P.u1 α β ∧ 0 < P.u2 α β := by
  have h1 : ∀ (Q : RickerParams) {γ δ : ℝ}, 2 < Q.s → Q.tildeBeta < δ → 0 < Q.u1 γ δ := by
    intro Q γ δ hQs hδ; rcases (Q.u1_spec γ δ).1 with ⟨u₀, hu₀, heq⟩
    rw [heq]; exact mul_pos (lt_of_lt_of_le (Q.c1_pos hQs hδ) hu₀.1) (Real.exp_pos _)
  exact ⟨h1 P hs hβ, P.swap_u1 α β ▸ h1 P.swap hr (by rwa [P.swap_tildeBeta])⟩

private theorem underlineC1_lower_aux (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    (1 - α) * Real.exp (P.r - P.a * P.curlyH2 β) * P.u1 α β + α * P.c1 β ≤
        P.underlineC1 α β ∧
      0 < (1 - α) * Real.exp (P.r - P.a * P.curlyH2 β) * P.u1 α β + α * P.c1 β := by
  have hα_pos : 0 < α := lt_of_le_of_lt (P.tildeAlpha_mem_Ico hr).1 hα.1
  have hu1_pos : 0 < P.u1 α β := (P.u1_u2_pos hr hs hα.1 hβ.1).1
  refine ⟨(P.underlineC1_spec α β).2.2 _ fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_,
    add_pos (mul_pos (mul_pos (sub_pos.mpr hα.2) (Real.exp_pos _)) hu1_pos)
      (mul_pos hα_pos (P.c1_pos hs hβ.1))⟩
  rw [f_def, show P.r - x - P.a * y = (P.r - P.a * y) + (-x) by ring, Real.exp_add]
  have hprod : Real.exp (P.r - P.a * P.curlyH2 β) * P.u1 α β ≤
      Real.exp (P.r - P.a * y) * (x * Real.exp (-x)) :=
    mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [P.a_pos, hy.2]))
      ((P.u1_spec α β).2.1 x hx) hu1_pos.le (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hα.2.le),
    mul_le_mul_of_nonneg_left hx.1 hα_pos.le]

/-- Explicit positive lower bounds for $\underline c_1(\alpha, \beta)$ and
$\underline c_2(\alpha, \beta)$ when $\alpha \in (\tilde\alpha, 1)$ and
$\beta \in (\tilde\beta, 1)$. -/
theorem lem_alphainvar0_d (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    ((1 - α) * Real.exp (P.r - P.a * P.curlyH2 β) * P.u1 α β + α * P.c1 β ≤
        P.underlineC1 α β ∧
      0 < (1 - α) * Real.exp (P.r - P.a * P.curlyH2 β) * P.u1 α β + α * P.c1 β) ∧
    ((1 - β) * Real.exp (P.s - P.b * P.curlyH1 α) * P.u2 α β + β * P.c2 α ≤
        P.underlineC2 α β ∧
      0 < (1 - β) * Real.exp (P.s - P.b * P.curlyH1 α) * P.u2 α β + β * P.c2 α) := by
  refine ⟨P.underlineC1_lower_aux hr hs hα hβ, ?_⟩
  have h := P.swap.underlineC1_lower_aux hs hr
    (by rwa [P.swap_tildeAlpha]) (by rwa [P.swap_tildeBeta])
  rwa [P.swap_curlyH2, P.swap_u1, P.swap_c1, P.swap_underlineC1] at h

/-- Strict positivity $0 < \underline c_1(\alpha, \beta)$ for $\alpha \in (\tilde\alpha, 1)$ and
$\beta \in (\tilde\beta, 1)$. -/
theorem underlineC1_pos (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    0 < P.underlineC1 α β :=
  lt_of_lt_of_le (P.lem_alphainvar0_d hr hs hα hβ).1.2 (P.lem_alphainvar0_d hr hs hα hβ).1.1

/-- Strict positivity $0 < \underline c_2(\alpha, \beta)$ for $\alpha \in (\tilde\alpha, 1)$ and
$\beta \in (\tilde\beta, 1)$. -/
theorem underlineC2_pos (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    0 < P.underlineC2 α β :=
  lt_of_lt_of_le (P.lem_alphainvar0_d hr hs hα hβ).2.2 (P.lem_alphainvar0_d hr hs hα hβ).2.1

/-- Upper bounds $\underline c_1(\alpha, \beta) \le c_1(\beta)$ and
$\underline c_2(\alpha, \beta) \le c_2(\alpha)$. -/
theorem lem_alphainvar0_e (α β : ℝ) :
    P.underlineC1 α β ≤ P.c1 β ∧ P.underlineC2 α β ≤ P.c2 α := by
  have h1 : ∀ (Q : RickerParams) (γ δ : ℝ), Q.underlineC1 γ δ ≤ Q.c1 δ := fun Q γ δ ↦ by
    have hle := (Q.underlineC1_spec γ δ).2.1 (Q.c1 δ, Q.curlyH2 δ)
      ⟨⟨le_rfl, (Q.c1_lt_curlyH1 γ δ).le⟩, ⟨(Q.curlyH2_pos δ).le, le_rfl⟩⟩
    have heq : Q.f γ (Q.c1 δ) (Q.curlyH2 δ) = Q.c1 δ := by
      rw [f_def, c1_apply, show Q.r - (Q.r - Q.a * Q.curlyH2 δ) - Q.a * Q.curlyH2 δ = 0 by ring,
        Real.exp_zero]
      ring
    linarith
  exact ⟨h1 P α β, by simpa only [P.swap_underlineC1, P.swap_c1] using h1 P.swap β α⟩

/-- The positive coexistence equilibrium $K = (p, q)$ lies in $D_{\alpha, \beta}$ for all
$\alpha, \beta \in \mathbb{R}$. -/
theorem equilibrium_mem_D (α β : ℝ) : P.equilibrium ∈ P.D α β := by
  rw [mem_D_iff, equilibrium_zero, equilibrium_one]
  have hp_gt : P.c1 β < P.p := by
    have h2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le P.q_lt_s (P.s_le_curlyH2 β)) P.a_pos
    rw [c1_apply]; linarith [P.r_sub_p_sub_aq]
  have hq_gt : P.c2 α < P.q := by
    have h2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le P.p_lt_r (P.r_le_curlyH1 α)) P.b_pos
    rw [c2_apply]; linarith [P.s_sub_bp_sub_q]
  have hp_le : P.p ≤ P.curlyH1 α := le_trans P.p_lt_r.le (P.r_le_curlyH1 α)
  have hq_le : P.q ≤ P.curlyH2 β := le_trans P.q_lt_s.le (P.s_le_curlyH2 β)
  refine ⟨⟨?_, hp_le⟩, ⟨?_, hq_le⟩⟩
  · have h := (P.underlineC1_spec α β).2.1 (P.p, P.q) ⟨⟨hp_gt.le, hp_le⟩, ⟨P.q_pos.le, hq_le⟩⟩
    rwa [P.f_equilibrium] at h
  · have h := (P.underlineC2_spec α β).2.1 (P.p, P.q) ⟨⟨P.p_pos.le, hp_le⟩, ⟨hq_gt.le, hq_le⟩⟩
    rwa [P.g_equilibrium] at h

/-- Invariance of $[\underline c_1(\alpha_2, \beta_2) - h, \mathcal{H}_1(\alpha_2)]$ under
$f(\alpha_1, \cdot, y)$ whenever $y \in [0, \mathcal{H}_2(\beta_2)]$. -/
theorem f_mem_Icc_Dh (hr : 2 < P.r) {α₁ α₂ β₂ h x y : ℝ}
    (hα₂ : P.tildeAlpha < α₂) (hα : α₂ ≤ α₁) (hα₁ : α₁ < 1)
    (hh_nonneg : 0 ≤ h) (hh_lt : h < P.underlineC1 α₂ β₂)
    (hx : x ∈ Set.Icc (P.underlineC1 α₂ β₂ - h) (P.curlyH1 α₂))
    (hy : y ∈ Set.Icc 0 (P.curlyH2 β₂)) :
    P.f α₁ x y ∈ Set.Icc (P.underlineC1 α₂ β₂ - h) (P.curlyH1 α₂) := by
  have hα₁_pos : 0 < α₁ := lt_of_le_of_lt (P.tildeAlpha_mem_Ico hr).1 (lt_of_lt_of_le hα₂ hα)
  have hx_pos : 0 < x := by linarith [hx.1]
  have hH1_le : P.curlyH1 α₁ ≤ P.curlyH1 α₂ := by
    rw [curlyH1_apply, curlyH1_apply, H1_apply, H1_apply]
    exact max_le_max_right P.r (by nlinarith [lt_trans hr (P.r_lt_exp_r_sub_one hr)])
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge x (P.c1 β₂) with hlt | hge
    · rw [f_def]
      have hexp : 1 ≤ Real.exp (P.r - x - P.a * y) := by
        apply Real.one_le_exp
        have : P.r - x - P.a * P.curlyH2 β₂ = P.c1 β₂ - x := by rw [c1_apply]; ring
        nlinarith [P.a_pos, hy.2]
      linarith [hx.1, le_mul_of_one_le_right hx_pos.le
        (by nlinarith : 1 ≤ (1 - α₁) * Real.exp (P.r - x - P.a * y) + α₁)]
    · linarith [P.underlineC1_le_f_of_ge hα hα₁ hx_pos ⟨hge, hx.2⟩ hy.2]
  · rcases eq_or_lt_of_le hH1_le with heq | hlt
    · rw [← heq]; exact P.lem_locmax_g ⟨hα₁_pos, hα₁⟩ ⟨hx_pos.le, heq ▸ hx.2⟩ hy.1
    · exact P.lem_locmax_h hlt ⟨hα₁_pos, hα₁⟩ ⟨hx_pos.le, hx.2⟩ hy.1

/-- Invariance of $[\underline c_2(\alpha_2, \beta_2) - h, \mathcal{H}_2(\beta_2)]$ under
$g(\beta_1, x, \cdot)$ whenever $x \in [0, \mathcal{H}_1(\alpha_2)]$. -/
theorem g_mem_Icc_Dh (hs : 2 < P.s) {α₂ β₁ β₂ h x y : ℝ}
    (hβ₂ : P.tildeBeta < β₂) (hβ : β₂ ≤ β₁) (hβ₁ : β₁ < 1)
    (hh_nonneg : 0 ≤ h) (hh_lt : h < P.underlineC2 α₂ β₂)
    (hx : x ∈ Set.Icc 0 (P.curlyH1 α₂))
    (hy : y ∈ Set.Icc (P.underlineC2 α₂ β₂ - h) (P.curlyH2 β₂)) :
    P.g β₁ x y ∈ Set.Icc (P.underlineC2 α₂ β₂ - h) (P.curlyH2 β₂) := by
  rw [← P.swap_f, ← P.swap_underlineC1, ← P.swap_curlyH1]
  exact P.swap.f_mem_Icc_Dh hs (by rwa [P.swap_tildeAlpha]) hβ hβ₁ hh_nonneg
    (by rwa [P.swap_underlineC1]) (by rwa [P.swap_underlineC1, P.swap_curlyH1])
    (by rwa [P.swap_curlyH2])

/-- Forward invariance of $D_{\alpha_2, \beta_2}$ and $D_{\alpha_2, \beta_2}(h)$ under
$T_{\alpha_1, \beta_1}$ for $\tilde\alpha < \alpha_2 \le \alpha_1 < 1$,
$\tilde\beta < \beta_2 \le \beta_1 < 1$, and
$h \in (0, \min\{\underline c_1(\alpha_2, \beta_2), \underline c_2(\alpha_2, \beta_2)\})$. -/
theorem lem_alphainvar_b (hr : 2 < P.r) (hs : 2 < P.s)
    {α₁ α₂ β₁ β₂ : ℝ} (hα₂ : P.tildeAlpha < α₂) (hα : α₂ ≤ α₁) (hα₁ : α₁ < 1)
    (hβ₂ : P.tildeBeta < β₂) (hβ : β₂ ≤ β₁) (hβ₁ : β₁ < 1) :
    Set.MapsTo (P.pbcMap α₁ β₁) (P.D α₂ β₂) (P.D α₂ β₂) ∧
      ∀ {h : ℝ}, h ∈ Set.Ioo 0 (min (P.underlineC1 α₂ β₂) (P.underlineC2 α₂ β₂)) →
        Set.MapsTo (P.pbcMap α₁ β₁) (P.Dh α₂ β₂ h) (P.Dh α₂ β₂ h) := by
  have hmain : ∀ {h : ℝ}, 0 ≤ h → h < min (P.underlineC1 α₂ β₂) (P.underlineC2 α₂ β₂) →
      Set.MapsTo (P.pbcMap α₁ β₁) (P.Dh α₂ β₂ h) (P.Dh α₂ β₂ h) := by
    intro h hh0 hhlt u hu; rw [mem_Dh_iff] at hu ⊢; rw [lt_min_iff] at hhlt
    exact ⟨P.f_mem_Icc_Dh hr hα₂ hα hα₁ hh0 hhlt.1 hu.1 ⟨by linarith [hu.2.1, hhlt.2], hu.2.2⟩,
      P.g_mem_Icc_Dh hs hβ₂ hβ hβ₁ hh0 hhlt.2 ⟨by linarith [hu.1.1, hhlt.1], hu.1.2⟩ hu.2⟩
  refine ⟨?_, fun hh ↦ hmain hh.1.le hh.2⟩
  rw [← Dh_zero]
  exact hmain le_rfl (lt_min (P.underlineC1_pos hr hs ⟨hα₂, lt_of_le_of_lt hα hα₁⟩
      ⟨hβ₂, lt_of_le_of_lt hβ hβ₁⟩)
    (P.underlineC2_pos hr hs ⟨hα₂, lt_of_le_of_lt hα hα₁⟩ ⟨hβ₂, lt_of_le_of_lt hβ hβ₁⟩))

/-- Self-invariance of $D_{\alpha, \beta}$ and $D_{\alpha, \beta}(h)$ under $T_{\alpha, \beta}$
for $\alpha \in (\tilde\alpha, 1)$ and $\beta \in (\tilde\beta, 1)$. -/
theorem lem_alphainvar_a (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    Set.MapsTo (P.pbcMap α β) (P.D α β) (P.D α β) ∧
      ∀ {h : ℝ}, h ∈ Set.Ioo 0 (min (P.underlineC1 α β) (P.underlineC2 α β)) →
        Set.MapsTo (P.pbcMap α β) (P.Dh α β h) (P.Dh α β h) :=
  P.lem_alphainvar_b hr hs hα.1 le_rfl hα.2 hβ.1 le_rfl hβ.2

end LowerBoundAndRectangle

end RickerParams

/-! ### Variable-control invariance and finite-time entry -/

private theorem step_down_eventually {M B Δ : ℝ} (hΔ : 0 < Δ) {N : ℕ} (hN : (M - B) / Δ < N)
    {x : ℕ → ℝ} (hx0 : x 0 ≤ M) (hstay : ∀ k, x k ≤ B → x (k + 1) ≤ B)
    (hstep : ∀ k, B < x k → x (k + 1) ≤ x k - Δ) :
    ∀ n ≥ N, x n ≤ B := by
  have hex : ∃ k ≤ N, x k ≤ B := by
    by_contra hnone; push Not at hnone
    have hdec : ∀ k ≤ N, x k ≤ M - (k : ℝ) * Δ := fun k ↦ by
      induction k with
      | zero => intro _; simpa using hx0
      | succ k ih =>
        intro hk1; have hk := Nat.le_of_succ_le hk1
        have := ih hk; have := hstep k (hnone k hk); push_cast; linarith
    linarith [hnone N le_rfl, hdec N le_rfl, (div_lt_iff₀ hΔ).mp hN]
  rcases hex with ⟨k, hkN, hxk⟩
  have hfrom : ∀ m, x (k + m) ≤ B := fun m ↦ by
    induction m with
    | zero => simpa using hxk
    | succ m ih => simpa [Nat.add_assoc] using hstay (k + m) ih
  exact fun n hn ↦ by simpa [Nat.add_sub_of_le (le_trans hkN hn)] using hfrom (n - k)

private theorem step_up_eventually {m₀ L Δ : ℝ} (hΔ : 0 < Δ) {K : ℕ} (hK : (L - m₀) / Δ < K)
    {x : ℕ → ℝ} (hx0 : m₀ ≤ x 0) (hstay : ∀ k, L ≤ x k → L ≤ x (k + 1))
    (hstep : ∀ k, m₀ ≤ x k → x k < L → x k + Δ ≤ x (k + 1)) :
    ∀ n ≥ K, L ≤ x n := by
  have hex : ∃ k ≤ K, L ≤ x k := by
    by_contra hnone; push Not at hnone
    have hinc : ∀ k ≤ K, m₀ + (k : ℝ) * Δ ≤ x k := fun k ↦ by
      induction k with
      | zero => intro _; simpa using hx0
      | succ k ih =>
        intro hk1; have hk := Nat.le_of_succ_le hk1
        have := ih hk; have hk_nn : 0 ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ.le
        have := hstep k (by linarith) (hnone k hk); push_cast; linarith
    linarith [hnone K le_rfl, hinc K le_rfl, (div_lt_iff₀ hΔ).mp hK]
  rcases hex with ⟨k, hkK, hxk⟩
  have hfrom : ∀ m, L ≤ x (k + m) := fun m ↦ by
    induction m with
    | zero => simpa using hxk
    | succ m ih => simpa [Nat.add_assoc] using hstay (k + m) ih
  exact fun n hn ↦ by simpa [Nat.add_sub_of_le (le_trans hkK hn)] using hfrom (n - k)

namespace RickerParams

section VariableControls

variable (P : RickerParams)

private theorem swap_varTrajectory (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (n : ℕ) :
    P.swap.varTrajectory β α ![u₀ 1, u₀ 0] n =
      ![P.varTrajectory α β u₀ n 1, P.varTrajectory α β u₀ n 0] := by
  induction n with
  | zero => ext i; fin_cases i <;> rfl
  | succ n ih => ext i; fin_cases i <;> simp [ih, P.swap_f, P.swap_g]

/-- Forward invariance of $D_{\underline\alpha, \underline\beta}$ along variable-control
trajectories with $\alpha_{n+1} \in [\underline\alpha, 1)$ and
$\beta_{n+1} \in [\underline\beta, 1)$. -/
theorem lem_Tninvar_a_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under : ℝ} (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1)
    (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    {α β : ℕ → ℝ} (hα : ∀ n, α_under ≤ α (n + 1) ∧ α (n + 1) < 1)
    (hβ : ∀ n, β_under ≤ β (n + 1) ∧ β (n + 1) < 1)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) (n : ℕ) :
    P.varTrajectory α β u₀ n ∈ P.D α_under β_under := by
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    rw [varTrajectory_succ]
    exact (P.lem_alphainvar_b hr hs hα_u.1 (hα n).1 (hα n).2 hβ_u.1 (hβ n).1 (hβ n).2).1 ih

/-- Forward invariance of $D_{\underline\alpha, \underline\beta}$ along variable-control
trajectories with $\alpha_{n+1} \in (\underline\alpha, \bar\alpha)$ and
$\beta_{n+1} \in (\underline\beta, \bar\beta)$. -/
theorem lem_Tninvar_a (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar ∈ Set.Ioo α_under 1) (hβ_b : β_bar ∈ Set.Ioo β_under 1)
    {α β : ℕ → ℝ} (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) (n : ℕ) :
    P.varTrajectory α β u₀ n ∈ P.D α_under β_under :=
  P.lem_Tninvar_a_Icc hr hs hα_u hβ_u
    (fun k ↦ ⟨(hα k).1.le, lt_trans (hα k).2 hα_b.2⟩)
    (fun k ↦ ⟨(hβ k).1.le, lt_trans (hβ k).2 hβ_b.2⟩) hu₀ n

/-- Forward invariance of $D_{\underline\alpha, \underline\beta}(h)$ along variable-control
trajectories with $\alpha_{n+1} \in [\underline\alpha, 1)$ and
$\beta_{n+1} \in [\underline\beta, 1)$. -/
theorem lem_Tninvar_b_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under h : ℝ} (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1)
    (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hh : h ∈ Set.Ioo 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {α β : ℕ → ℝ} (hα : ∀ n, α_under ≤ α (n + 1) ∧ α (n + 1) < 1)
    (hβ : ∀ n, β_under ≤ β (n + 1) ∧ β (n + 1) < 1)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) (n : ℕ) :
    P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h := by
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    rw [varTrajectory_succ]
    exact (P.lem_alphainvar_b hr hs hα_u.1 (hα n).1 (hα n).2 hβ_u.1 (hβ n).1 (hβ n).2).2 hh ih

/-- Forward invariance of $D_{\underline\alpha, \underline\beta}(h)$ along variable-control
trajectories with $\alpha_{n+1} \in (\underline\alpha, \bar\alpha)$ and
$\beta_{n+1} \in (\underline\beta, \bar\beta)$. -/
theorem lem_Tninvar_b (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar ∈ Set.Ioo α_under 1) (hβ_b : β_bar ∈ Set.Ioo β_under 1)
    (hh : h ∈ Set.Ioo 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {α β : ℕ → ℝ} (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) (n : ℕ) :
    P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h :=
  P.lem_Tninvar_b_Icc hr hs hα_u hβ_u hh
    (fun k ↦ ⟨(hα k).1.le, lt_trans (hα k).2 hα_b.2⟩)
    (fun k ↦ ⟨(hβ k).1.le, lt_trans (hβ k).2 hβ_b.2⟩) hu₀ n

private theorem varTrajectory_coord0_stay (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under α_bar B : ℝ} (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hα_b : α_bar < 1)
    (hB : P.curlyH1 α_under ≤ B) {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    {u₀ : Fin 2 → ℝ} (hpos : ∀ n (i : Fin 2), 0 < P.varTrajectory α β u₀ n i)
    (k : ℕ) (hxk : P.varTrajectory α β u₀ k 0 ≤ B) :
    P.varTrajectory α β u₀ (k + 1) 0 ≤ B := by
  rw [varTrajectory_succ, pbcMap_zero]
  have hα_pos : 0 < α_under := lt_of_le_of_lt (P.tildeAlpha_mem_Ico hr).1 hα_u.1
  have hle : P.curlyH1 (α (k + 1)) ≤ B := le_trans ((P.lem_alphainvar0_a hr hs).1 (hα k).1) hB
  have hαk : α (k + 1) ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hα_pos (hα k).1, lt_of_le_of_lt (hα k).2 hα_b⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq]; exact P.lem_locmax_g hαk ⟨(hpos k 0).le, heq ▸ hxk⟩ (hpos k 1).le
  · exact P.lem_locmax_h hlt hαk ⟨(hpos k 0).le, hxk⟩ (hpos k 1).le

private theorem varTrajectory_coord0_bounds (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar < 1) (hβ_b : β_bar < 1)
    {α β : ℕ → ℝ} (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    (∀ n (i : Fin 2), 0 < P.varTrajectory α β u₀ n i) ∧
      (∀ n, P.varTrajectory α β u₀ n 0 ≤ max (u₀ 0) (P.curlyH1 α_under)) ∧
      (∀ k, P.varTrajectory α β u₀ k 0 * ((1 - α_bar) *
          Real.exp (P.r - max (u₀ 0) (P.curlyH1 α_under) -
            P.a * max (u₀ 1) (P.curlyH2 β_under))) ≤ P.varTrajectory α β u₀ (k + 1) 0) ∧
      (∀ n, u₀ 0 * ((1 - α_bar) *
          Real.exp (P.r - max (u₀ 0) (P.curlyH1 α_under) -
            P.a * max (u₀ 1) (P.curlyH2 β_under))) ^ n ≤ P.varTrajectory α β u₀ n 0) := by
  have hα_pos : 0 < α_under := lt_of_le_of_lt (P.tildeAlpha_mem_Ico hr).1 hα_u.1
  have hβ_pos : 0 < β_under := lt_of_le_of_lt (P.tildeBeta_mem_Ico hs).1 hβ_u.1
  have hpos := P.varTrajectory_pos
    (fun n ↦ ⟨le_trans hα_pos.le (hα n).1, lt_of_le_of_lt (hα n).2 hα_b⟩)
    (fun n ↦ ⟨le_trans hβ_pos.le (hβ n).1, lt_of_le_of_lt (hβ n).2 hβ_b⟩) hu₀
  have hx_Mx : ∀ n, P.varTrajectory α β u₀ n 0 ≤ max (u₀ 0) (P.curlyH1 α_under) := fun n ↦ by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      exact P.varTrajectory_coord0_stay hr hs hα_u hα_b (le_max_right _ _) hα hpos n ih
  have hy_My : ∀ n, P.varTrajectory α β u₀ n 1 ≤ max (u₀ 1) (P.curlyH2 β_under) := fun n ↦ by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have hpos_sw : ∀ m (i : Fin 2), 0 < P.swap.varTrajectory β α ![u₀ 1, u₀ 0] m i := by
        intro m i; rw [P.swap_varTrajectory]; fin_cases i <;> simp [hpos]
      have hB_sw : P.swap.curlyH1 β_under ≤ max (u₀ 1) (P.curlyH2 β_under) := by
        rw [P.swap_curlyH1]; exact le_max_right _ _
      have hsw := P.swap.varTrajectory_coord0_stay hs hr (by rwa [P.swap_tildeAlpha]) hβ_b
        hB_sw hβ hpos_sw n (by simpa only [P.swap_varTrajectory, Matrix.cons_val_zero] using ih)
      simpa only [P.swap_varTrajectory, Matrix.cons_val_zero] using hsw
  let qx := (1 - α_bar) *
    Real.exp (P.r - max (u₀ 0) (P.curlyH1 α_under) - P.a * max (u₀ 1) (P.curlyH2 β_under))
  have hqx_pos : 0 < qx := mul_pos (sub_pos.mpr hα_b) (Real.exp_pos _)
  have hstep : ∀ k, P.varTrajectory α β u₀ k 0 * qx ≤ P.varTrajectory α β u₀ (k + 1) 0 := by
    intro k; rw [varTrajectory_succ, pbcMap_zero, f_def]
    have hexp := Real.exp_le_exp.mpr (by
      nlinarith [P.a_pos, hx_Mx k, hy_My k] :
        P.r - max (u₀ 0) (P.curlyH1 α_under) - P.a * max (u₀ 1) (P.curlyH2 β_under) ≤
          P.r - P.varTrajectory α β u₀ k 0 - P.a * P.varTrajectory α β u₀ k 1)
    have hprod := mul_le_mul (by linarith [(hα k).2] : 1 - α_bar ≤ 1 - α (k + 1)) hexp
      (Real.exp_pos _).le (sub_nonneg.mpr (lt_of_le_of_lt (hα k).2 hα_b).le)
    have hαk_nn : 0 ≤ α (k + 1) := le_trans hα_pos.le (hα k).1
    exact mul_le_mul_of_nonneg_left (by dsimp [qx]; linarith) (hpos k 0).le
  refine ⟨hpos, hx_Mx, hstep, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    calc u₀ 0 * qx ^ (n + 1) = (u₀ 0 * qx ^ n) * qx := by ring
      _ ≤ P.varTrajectory α β u₀ n 0 * qx := mul_le_mul_of_nonneg_right ih hqx_pos.le
      _ ≤ P.varTrajectory α β u₀ (n + 1) 0 := hstep n

private theorem coord0_step_down_est {α_bar B δ : ℝ} (hB_pos : 0 < B) (hα_b : α_bar < 1)
    (hδ : 0 < δ) {α β : ℕ → ℝ} {u₀ : Fin 2 → ℝ} (k : ℕ) (hαk : α (k + 1) ≤ α_bar)
    (hx_gt : B < P.varTrajectory α β u₀ k 0)
    (hlin : P.r + δ ≤ P.varTrajectory α β u₀ k 0 + P.a * P.varTrajectory α β u₀ k 1) :
    P.varTrajectory α β u₀ (k + 1) 0 ≤
      P.varTrajectory α β u₀ k 0 - B * (1 - α_bar) * (1 - Real.exp (-δ)) := by
  have hx_pos : 0 < P.varTrajectory α β u₀ k 0 := lt_trans hB_pos hx_gt
  have hexp_δ : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_le : Real.exp (P.r - P.varTrajectory α β u₀ k 0 -
      P.a * P.varTrajectory α β u₀ k 1) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
  have hdiff : P.varTrajectory α β u₀ k 0 - P.varTrajectory α β u₀ (k + 1) 0 =
      P.varTrajectory α β u₀ k 0 * (1 - α (k + 1)) *
        (1 - Real.exp (P.r - P.varTrajectory α β u₀ k 0 -
          P.a * P.varTrajectory α β u₀ k 1)) := by
    rw [varTrajectory_succ, pbcMap_zero, f_def]; ring
  have hmul := mul_le_mul
    (mul_le_mul hx_gt.le (by linarith) (sub_pos.mpr hα_b).le hx_pos.le)
    (by linarith : 1 - Real.exp (-δ) ≤
      1 - Real.exp (P.r - P.varTrajectory α β u₀ k 0 - P.a * P.varTrajectory α β u₀ k 1))
    (sub_pos.mpr hexp_δ).le (mul_nonneg hx_pos.le (sub_nonneg.mpr (lt_of_le_of_lt hαk hα_b).le))
  linarith

private theorem exists_upper_entry_coord0 (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_under ≤ α_bar ∧ α_bar < 1) (hβ_b : β_under ≤ β_bar ∧ β_bar < 1)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∃ N_x : ℕ, ∀ (α β : ℕ → ℝ),
      (∀ n, α (n + 1) ∈ Set.Icc α_under α_bar) →
      (∀ n, β (n + 1) ∈ Set.Icc β_under β_bar) →
      ∀ n ≥ N_x, P.varTrajectory α β u₀ n 0 ≤ P.curlyH1 α_under := by
  let H1s := P.curlyH1 α_under; let Mx := max (u₀ 0) H1s; let My := max (u₀ 1) (P.curlyH2 β_under)
  let qy := (1 - β_bar) * Real.exp (P.s - My - P.b * Mx)
  have hqy_pos : 0 < qy := mul_pos (sub_pos.mpr hβ_b.2) (Real.exp_pos _)
  let η := (P.s - P.b * P.r) / (2 * P.b)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr P.br_lt_s) (mul_pos zero_lt_two P.b_pos)
  let Hmid := max H1s (P.r + η)
  have hH1s_pos : 0 < H1s := P.curlyH1_pos α_under
  have hHmid_pos : 0 < Hmid := lt_of_lt_of_le hH1s_pos (le_max_left _ _)
  let Δ1 := Hmid * (1 - α_bar) * (1 - Real.exp (-η))
  have hΔ1_pos : 0 < Δ1 := mul_pos (mul_pos hHmid_pos (sub_pos.mpr hα_b.2))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  rcases exists_nat_gt ((Mx - Hmid) / Δ1) with ⟨N1, hN1⟩
  let cy := (P.s - P.b * P.r) / 2; let yfloor := min (u₀ 1 * qy ^ N1) (cy * qy)
  have hyfloor_pos : 0 < yfloor := lt_min (mul_pos (hu₀ 1) (pow_pos hqy_pos N1))
    (mul_pos (half_pos (sub_pos.mpr P.br_lt_s)) hqy_pos)
  let Δ2 := H1s * (1 - α_bar) * (1 - Real.exp (-P.a * yfloor))
  have hΔ2_pos : 0 < Δ2 := mul_pos (mul_pos hH1s_pos (sub_pos.mpr hα_b.2))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [P.a_pos])))
  rcases exists_nat_gt ((Hmid - H1s) / Δ2) with ⟨N2, hN2⟩
  refine ⟨N1 + N2, fun α β hα hβ ↦ ?_⟩
  rcases P.varTrajectory_coord0_bounds hr hs hα_u hβ_u hα_b.2 hβ_b.2 hα hβ hu₀ with
    ⟨hpos, _, _, _⟩
  have hu₀_sw : ∀ i : Fin 2, 0 < (![u₀ 1, u₀ 0] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hu₀]
  rcases P.swap.varTrajectory_coord0_bounds hs hr (by rwa [P.swap_tildeAlpha])
      (by rwa [P.swap_tildeBeta]) hβ_b.2 hα_b.2 hβ hα hu₀_sw with ⟨_, _, hy_step_sw, hy_pow_sw⟩
  have hy_step_q : ∀ k, P.varTrajectory α β u₀ k 1 * qy ≤ P.varTrajectory α β u₀ (k + 1) 1 := by
    intro k; have h := hy_step_sw k
    simpa only [P.swap_varTrajectory, P.swap_curlyH1, P.swap_curlyH2, P.swap_r, P.swap_a,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hy_pow : ∀ n, u₀ 1 * qy ^ n ≤ P.varTrajectory α β u₀ n 1 := fun n ↦ by
    have h := hy_pow_sw n
    simpa only [P.swap_varTrajectory, P.swap_curlyH1, P.swap_curlyH2, P.swap_r, P.swap_a,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hx_mid : ∀ n ≥ N1, P.varTrajectory α β u₀ n 0 ≤ Hmid := by
    apply step_down_eventually hΔ1_pos hN1 (le_max_left _ _)
      (P.varTrajectory_coord0_stay hr hs hα_u hα_b.2 (le_max_left _ _) hα hpos)
    intro k hgt
    exact P.coord0_step_down_est hHmid_pos hα_b.2 hη_pos k (hα k).2 hgt
      (by nlinarith [le_max_right H1s (P.r + η), P.a_pos, hpos k 1])
  rcases le_or_gt (P.r + η) H1s with hHmid_eq | hHmid_gt
  · exact fun n hn ↦ le_trans (hx_mid n (by omega)) (max_le le_rfl hHmid_eq)
  · have hy_floor : ∀ m, yfloor ≤ P.varTrajectory α β u₀ (N1 + m) 1 := fun m ↦ by
      induction m with
      | zero => rw [Nat.add_zero]; exact le_trans (min_le_left _ _) (hy_pow N1)
      | succ m ih =>
        set k := N1 + m
        have hxk_le : P.varTrajectory α β u₀ k 0 ≤ P.r + η :=
          le_trans (hx_mid k (by omega)) (max_le hHmid_gt.le le_rfl)
        have hcalc : P.s - P.b * (P.r + η) = cy := by
          dsimp [η, cy]; field_simp [P.b_pos.ne']; ring
        rw [show N1 + (m + 1) = k + 1 by omega]
        rcases le_or_gt (P.varTrajectory α β u₀ k 1) cy with hyle | hygt
        · have hexp1 : 1 ≤ Real.exp (P.s - P.b * P.varTrajectory α β u₀ k 0 -
              P.varTrajectory α β u₀ k 1) := Real.one_le_exp (by nlinarith [P.b_pos])
          have hβk_lt : β (k + 1) < 1 := lt_of_le_of_lt (hβ k).2 hβ_b.2
          have hinc : P.varTrajectory α β u₀ k 1 ≤ P.varTrajectory α β u₀ (k + 1) 1 := by
            rw [varTrajectory_succ, pbcMap_one, g_def]
            exact le_mul_of_one_le_right (hpos k 1).le (by nlinarith)
          exact le_trans ih hinc
        · exact le_trans (min_le_right _ _)
            (le_trans (mul_le_mul_of_nonneg_right hygt.le hqy_pos.le) (hy_step_q k))
    have hshift : ∀ m ≥ N2, P.varTrajectory α β u₀ (N1 + m) 0 ≤ H1s := by
      apply step_down_eventually hΔ2_pos hN2 (hx_mid N1 le_rfl)
        (fun m hm ↦ by rw [show N1 + (m + 1) = (N1 + m) + 1 by omega]
                       exact P.varTrajectory_coord0_stay hr hs hα_u hα_b.2 le_rfl hα hpos _ hm)
      intro m hgt; rw [show N1 + (m + 1) = (N1 + m) + 1 by omega]
      have h := P.coord0_step_down_est hH1s_pos hα_b.2 (mul_pos P.a_pos hyfloor_pos) (N1 + m)
        (hα (N1 + m)).2 hgt (by nlinarith [P.r_le_curlyH1 α_under, hy_floor m, P.a_pos])
      have hΔ2_eq : Δ2 = H1s * (1 - α_bar) * (1 - Real.exp (-(P.a * yfloor))) := by
        dsimp [Δ2]; ring_nf
      linarith
    intro n hn; have h := hshift (n - N1) (by omega); rwa [Nat.add_sub_of_le (by omega)] at h

private theorem exists_coord0_entry_Dh (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_under ≤ α_bar ∧ α_bar < 1) (hβ_b : β_under ≤ β_bar ∧ β_bar < 1)
    (hh_pos : 0 < h) (hh_lt1 : h < P.underlineC1 α_under β_under)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∃ S1 : ℕ, ∀ (α β : ℕ → ℝ),
      (∀ n, α (n + 1) ∈ Set.Icc α_under α_bar) →
      (∀ n, β (n + 1) ∈ Set.Icc β_under β_bar) →
      ∀ n ≥ S1, P.varTrajectory α β u₀ n 0 ∈
        Set.Icc (P.underlineC1 α_under β_under - h) (P.curlyH1 α_under) := by
  rcases P.exists_upper_entry_coord0 hr hs hα_u hβ_u hα_b hβ_b hu₀ with ⟨Nx, hNx⟩
  have hu₀_sw : ∀ i : Fin 2, 0 < (![u₀ 1, u₀ 0] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hu₀]
  rcases P.swap.exists_upper_entry_coord0 hs hr
    (by rwa [P.swap_tildeAlpha]) (by rwa [P.swap_tildeBeta]) hβ_b hα_b hu₀_sw with ⟨Ny, hNy⟩
  let Ntop := max Nx Ny
  let qx := (1 - α_bar) *
    Real.exp (P.r - max (u₀ 0) (P.curlyH1 α_under) - P.a * max (u₀ 1) (P.curlyH2 β_under))
  have hqx_pos : 0 < qx := mul_pos (sub_pos.mpr hα_b.2) (Real.exp_pos _)
  let xfloor := u₀ 0 * qx ^ Ntop
  have hxfloor_pos : 0 < xfloor := mul_pos (hu₀ 0) (pow_pos hqx_pos Ntop)
  have hexp_h : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh_pos
  let Δlow := xfloor * (1 - α_bar) * (Real.exp h - 1)
  have hΔlow_pos : 0 < Δlow :=
    mul_pos (mul_pos hxfloor_pos (sub_pos.mpr hα_b.2)) (sub_pos.mpr hexp_h)
  let L1 := P.underlineC1 α_under β_under - h
  rcases exists_nat_gt ((L1 - xfloor) / Δlow) with ⟨K1, hK1⟩
  refine ⟨Ntop + K1, fun α β hα hβ ↦ ?_⟩
  rcases P.varTrajectory_coord0_bounds hr hs hα_u hβ_u hα_b.2 hβ_b.2 hα hβ hu₀ with
    ⟨hpos, _, _, hx_pow⟩
  have hx_top : ∀ n ≥ Ntop, P.varTrajectory α β u₀ n 0 ≤ P.curlyH1 α_under :=
    fun n hn ↦ hNx α β hα hβ n (le_trans (le_max_left _ _) hn)
  have hy_top : ∀ n ≥ Ntop, P.varTrajectory α β u₀ n 1 ≤ P.curlyH2 β_under := fun n hn ↦ by
    have hsw := hNy β α hβ hα n (le_trans (le_max_right _ _) hn)
    simpa only [P.swap_varTrajectory, P.swap_curlyH1, Matrix.cons_val_zero] using hsw
  have hlow_shift : ∀ m ≥ K1, L1 ≤ P.varTrajectory α β u₀ (Ntop + m) 0 := by
    apply step_up_eventually hΔlow_pos hK1 (hx_pow Ntop)
    · intro m hm; set k := Ntop + m
      have hmem := P.f_mem_Icc_Dh hr hα_u.1 (hα k).1 (lt_of_le_of_lt (hα k).2 hα_b.2)
        hh_pos.le hh_lt1 ⟨hm, hx_top k (by omega)⟩ ⟨(hpos k 1).le, hy_top k (by omega)⟩
      rw [show Ntop + (m + 1) = k + 1 by omega, varTrajectory_succ, pbcMap_zero]; exact hmem.1
    · intro m hm_ge hm_lt; set k := Ntop + m
      have hexp_ge : Real.exp h ≤ Real.exp (P.r - P.varTrajectory α β u₀ k 0 -
          P.a * P.varTrajectory α β u₀ k 1) := by
        apply Real.exp_le_exp.mpr
        have hc1_ge := (P.lem_alphainvar0_e α_under β_under).1
        have hc1_eq := P.c1_apply β_under; have hyk_le := hy_top k (by omega)
        dsimp [L1] at hm_lt; nlinarith [P.a_pos]
      have hdiff : P.varTrajectory α β u₀ (Ntop + (m + 1)) 0 - P.varTrajectory α β u₀ k 0 =
          P.varTrajectory α β u₀ k 0 * (1 - α (k + 1)) *
            (Real.exp (P.r - P.varTrajectory α β u₀ k 0 -
              P.a * P.varTrajectory α β u₀ k 1) - 1) := by
        rw [show Ntop + (m + 1) = k + 1 by omega, varTrajectory_succ, pbcMap_zero, f_def]; ring
      have hmul := mul_le_mul
        (mul_le_mul hm_ge (by linarith [(hα k).2]) (sub_pos.mpr hα_b.2).le (hpos k 0).le)
        (by linarith : Real.exp h - 1 ≤
          Real.exp (P.r - P.varTrajectory α β u₀ k 0 - P.a * P.varTrajectory α β u₀ k 1) - 1)
        (sub_pos.mpr hexp_h).le
        (mul_nonneg (hpos k 0).le (sub_nonneg.mpr (lt_of_le_of_lt (hα k).2 hα_b.2).le))
      have hΔlow_eq : Δlow = xfloor * (1 - α_bar) * (Real.exp h - 1) := rfl
      linarith
  intro n hn
  have hNtop_n : Ntop ≤ n := by omega
  refine ⟨?_, hx_top n hNtop_n⟩
  have h := hlow_shift (n - Ntop) (by omega); rwa [Nat.add_sub_of_le hNtop_n] at h

/-- Uniform closed-interval finite-time entry into $D_{\underline\alpha, \underline\beta}(h)$:
for any $u_0 \in (0, \infty)^2$, there exists a deterministic step count $\tilde S \in \mathbb{N}$
depending only on $(P, u_0, \underline\alpha, \underline\beta, \bar\alpha, \bar\beta, h)$ such
that every variable-control trajectory with $\alpha_n \in [\underline\alpha, \bar\alpha]$ and
$\beta_n \in [\underline\beta, \bar\beta]$ lies in $D_{\underline\alpha, \underline\beta}(h)$ for
all $n \ge \tilde S$ (including when $\mathcal{H}_1(\underline\alpha) = r$ or
$\mathcal{H}_2(\underline\beta) = s$). -/
theorem lem_Tninvar_c_uniform (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_under ≤ α_bar ∧ α_bar < 1) (hβ_b : β_under ≤ β_bar ∧ β_bar < 1)
    (hh : h ∈ Set.Ioo 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∃ S_tilde : ℕ, ∀ (α β : ℕ → ℝ),
      (∀ n, α (n + 1) ∈ Set.Icc α_under α_bar) →
      (∀ n, β (n + 1) ∈ Set.Icc β_under β_bar) →
      ∀ n ≥ S_tilde, P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h := by
  have hh_min := lt_min_iff.mp hh.2
  rcases P.exists_coord0_entry_Dh hr hs hα_u hβ_u hα_b hβ_b hh.1 hh_min.1 hu₀ with ⟨S1, hS1⟩
  have hu₀_sw : ∀ i : Fin 2, 0 < (![u₀ 1, u₀ 0] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hu₀]
  rcases P.swap.exists_coord0_entry_Dh hs hr
    (by rwa [P.swap_tildeAlpha]) (by rwa [P.swap_tildeBeta]) hβ_b hα_b hh.1
    (by rw [P.swap_underlineC1]; exact hh_min.2) hu₀_sw with ⟨S2, hS2⟩
  refine ⟨max S1 S2, fun α β hα hβ n hn ↦ ?_⟩
  rw [mem_Dh_iff]
  refine ⟨hS1 α β hα hβ n (le_trans (le_max_left _ _) hn), ?_⟩
  have hsw := hS2 β α hβ hα n (le_trans (le_max_right _ _) hn)
  simpa only [P.swap_varTrajectory, P.swap_underlineC1, P.swap_curlyH1, Matrix.cons_val_zero]
    using hsw

/-- Finite-time entry into $D_{\underline\alpha, \underline\beta}(h)$ for any positive initial
state $u_0 \in (0, \infty)^2$ along variable-control trajectories with
$\alpha_{n+1} \in (\underline\alpha, \bar\alpha)$ and
$\beta_{n+1} \in (\underline\beta, \bar\beta)$. -/
theorem lem_Tninvar_c (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar ∈ Set.Ioo α_under 1) (hβ_b : β_bar ∈ Set.Ioo β_under 1)
    (hh : h ∈ Set.Ioo 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {α β : ℕ → ℝ} (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∃ S_tilde : ℕ, ∀ n ≥ S_tilde, P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h := by
  rcases P.lem_Tninvar_c_uniform hr hs hα_u hβ_u ⟨hα_b.1.le, hα_b.2⟩ ⟨hβ_b.1.le, hβ_b.2⟩ hh hu₀
    with ⟨S_tilde, hS⟩
  exact ⟨S_tilde, hS α β (fun n ↦ ⟨(hα n).1.le, (hα n).2.le⟩)
    (fun n ↦ ⟨(hβ n).1.le, (hβ n).2.le⟩)⟩

end VariableControls

end RickerParams

end Papers.arxiv_2512_10919
