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

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.Linearization

import Mathlib.Tactic.FinCases

/-!
# Local Stability of the Planar Ricker System under Constant PBC

Schur-stability equivalence, critical control thresholds $\alpha_*$ and $\beta_*(\alpha)$,
local asymptotic stability, instability when $\lambda_{\min} < -1$, and monotonicity under
stronger constant controls for Braverman and Rodkina, *Global stabilization of the planar Ricker
system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.condIFFPBC`, `RickerParams.G_fn`, `RickerParams.g_fn`,
  `RickerParams.alphaStar`, `RickerParams.betaStar`: Jury-type local stability condition and
  critical lower control bounds.
* `RickerParams.pbcEigenvalueMax`, `RickerParams.pbcEigenvalueMin`,
  `RickerParams.isSchurStable_pbcJacobian_iff`: eigenvalues of $J_{\alpha,\beta}$ and Schur
  characterization.
* `RickerParams.lem_locstPBCpar_a`, `RickerParams.lem_locstPBCpar_b`, `RickerParams.cor_locstab_a`,
  `RickerParams.cor_locstab_b`, `RickerParams.cor_locstab_c`: constant-control local asymptotic
  stability and monotonicity.
* `RickerParams.example61Params`, `RickerParams.example61_betaStar_pos`: concrete parameter
  witness refuting the remark claiming $\beta_* = 0$ whenever $q < 2$.

## Source correspondence

Corresponds to Section 3.1 and Appendix Section 8.5 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{rel:eigenvl}`, `\label{cor:locstab}`.

## Formalization Notes

Line 725 states that $\beta_* = 0$ whenever $q < 2$. In fact $\beta_*(\alpha) =
\max\{1 - g(p_\alpha)/q, 0\}$; at $r = 3, s = 2.5, a = b = 0.5, \alpha = 0.36$, $q = 4/3 < 2$
yet $\beta_* = 3/22 > 0$, and $K$ is Lyapunov unstable at $\beta = 0.132$
(`RickerParams.example61_betaStar_pos`).
-/

public section

open Filter Matrix Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2512_10919

namespace RickerParams

section ConstantControl

variable (P : RickerParams)

/-- Jury-type local stability condition $p_\alpha + q_\beta < 4$ and
$2 - p_\alpha - q_\beta + \frac{1}{2} p_\alpha q_\beta (1 - ab) > 0$ for constant-control PBC. -/
def condIFFPBC (α β : ℝ) : Prop :=
  P.pAlpha α + P.qBeta β < 4 ∧
    2 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b) / 2 > 0

theorem condIFFPBC_def (α β : ℝ) :
    P.condIFFPBC α β = (P.pAlpha α + P.qBeta β < 4 ∧
      2 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b) / 2 > 0) := by rfl

@[simp] theorem condIFFPBC_iff (α β : ℝ) :
    P.condIFFPBC α β ↔ P.pAlpha α + P.qBeta β < 4 ∧
      2 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b) / 2 > 0 := by rfl

/-- Auxiliary bilinear stability function $G(x, y) = 2 - x - y + \frac{1}{2} x y (1 - ab)$. -/
noncomputable def G_fn (x y : ℝ) : ℝ := 2 - x - y + x * y * (1 - P.a * P.b) / 2

theorem G_fn_def : P.G_fn = fun x y ↦ 2 - x - y + x * y * (1 - P.a * P.b) / 2 := by rfl

@[simp] theorem G_fn_apply (x y : ℝ) :
    P.G_fn x y = 2 - x - y + x * y * (1 - P.a * P.b) / 2 := by rfl

/-- Boundary rational curve $g(x) = \frac{2 - x}{1 - \frac{1 - ab}{2} x}$ solving $G(x, y) = 0$. -/
noncomputable def g_fn (x : ℝ) : ℝ := (2 - x) / (1 - (1 - P.a * P.b) / 2 * x)

theorem g_fn_def : P.g_fn = fun x ↦ (2 - x) / (1 - (1 - P.a * P.b) / 2 * x) := by rfl

@[simp] theorem g_fn_apply (x : ℝ) :
    P.g_fn x = (2 - x) / (1 - (1 - P.a * P.b) / 2 * x) := by rfl

/-- Critical lower control threshold $\alpha_* = \max\{1 - 2/p, 0\}$ for constant PBC. -/
noncomputable def alphaStar : ℝ := max (1 - 2 / P.p) 0

theorem alphaStar_def : P.alphaStar = max (1 - 2 / P.p) 0 := by rfl

/-- Critical lower control threshold $\beta_*(\alpha)$ for the second species given $\alpha$. -/
noncomputable def betaStar (α : ℝ) : ℝ :=
  max (1 - 2 / (P.q * (1 - P.a * P.b)) -
    4 * P.a * P.b / (P.q * (1 - P.a * P.b) * ((1 - α) * (1 - P.a * P.b) * P.p - 2))) 0

theorem betaStar_def (α : ℝ) :
    P.betaStar α = max (1 - 2 / (P.q * (1 - P.a * P.b)) -
      4 * P.a * P.b / (P.q * (1 - P.a * P.b) * ((1 - α) * (1 - P.a * P.b) * P.p - 2))) 0 := by rfl

/-- Non-negativity of `RickerParams.alphaStar`. -/
theorem alphaStar_nonneg : 0 ≤ P.alphaStar := by rw [alphaStar_def]; exact le_max_right _ _

/-- Strict upper bound $\alpha_* < 1$. -/
theorem alphaStar_lt_one : P.alphaStar < 1 := by
  rw [alphaStar_def]; exact max_lt (by linarith [div_pos two_pos P.p_pos]) zero_lt_one

/-- Membership $\alpha_* \in [0, 1)$. -/
theorem alphaStar_mem_Ico : P.alphaStar ∈ Set.Ico 0 1 := ⟨P.alphaStar_nonneg, P.alphaStar_lt_one⟩

/-- Characterization $\alpha_* = 0 \iff p \le 2$. -/
theorem alphaStar_eq_zero_iff : P.alphaStar = 0 ↔ P.p ≤ 2 := by
  rw [alphaStar_def, max_eq_right_iff, sub_nonpos, le_div_iff₀ P.p_pos, one_mul]

/-- Non-negativity of `RickerParams.betaStar`. -/
theorem betaStar_nonneg (α : ℝ) : 0 ≤ P.betaStar α := by rw [betaStar_def]; exact le_max_right _ _

/-- Positivity of $p_\alpha = (1 - \alpha) p$ for $\alpha < 1$. -/
theorem pAlpha_pos {α : ℝ} (hα : α < 1) : 0 < P.pAlpha α := by
  rw [pAlpha_def]; exact mul_pos (sub_pos.mpr hα) P.p_pos

/-- Positivity of $q_\beta = (1 - \beta) q$ for $\beta < 1$. -/
theorem qBeta_pos {β : ℝ} (hβ : β < 1) : 0 < P.qBeta β := by
  rw [qBeta_def]; exact mul_pos (sub_pos.mpr hβ) P.q_pos

/-- Range containment $p_\alpha \in (0, 2)$ for $\alpha \in (\alpha_*, 1)$. -/
theorem pAlpha_mem_Ioo_of_mem_Ioo_alphaStar {α : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1) :
    P.pAlpha α ∈ Set.Ioo 0 2 := by
  refine ⟨P.pAlpha_pos hα.2, ?_⟩
  have hgt : 1 - 2 / P.p < α := (le_max_left _ _).trans_lt (P.alphaStar_def ▸ hα.1)
  rw [pAlpha_def]; exact (lt_div_iff₀ P.p_pos).mp (by linarith)

/-- Partial-fraction expansion of `g_fn` away from its pole $x = \frac{2}{1 - ab}$. -/
theorem g_fn_eq_partial_fraction {x : ℝ} (hx : (1 - P.a * P.b) * x ≠ 2) :
    P.g_fn x = 2 / (1 - P.a * P.b) +
      (4 * P.a * P.b / (1 - P.a * P.b) ^ 2) / (x - 2 / (1 - P.a * P.b)) := by
  rw [g_fn_apply]
  have h1 : 1 - P.a * P.b ≠ 0 := P.one_sub_ab_ne_zero
  have h2 : 1 - (1 - P.a * P.b) / 2 * x ≠ 0 := fun h0 ↦ hx (by linarith)
  have h3 : x - 2 / (1 - P.a * P.b) ≠ 0 :=
    fun h0 ↦ hx (by rw [sub_eq_zero.mp h0]; field_simp [h1])
  rw [show 2 / (1 - P.a * P.b) + (4 * P.a * P.b / (1 - P.a * P.b) ^ 2) / (x - 2 / (1 - P.a * P.b)) =
      (2 * (1 - P.a * P.b) ^ 2 * (x - 2 / (1 - P.a * P.b)) + 4 * P.a * P.b * (1 - P.a * P.b)) /
        ((1 - P.a * P.b) ^ 3 * (x - 2 / (1 - P.a * P.b))) by field_simp [h1, h3],
    div_eq_div_iff h2 (mul_ne_zero (pow_ne_zero 3 h1) h3)]
  have hclear : (1 - P.a * P.b) * (x - 2 / (1 - P.a * P.b)) = (1 - P.a * P.b) * x - 2 := by
    field_simp [h1]
  linear_combination ((2 - x) * (1 - P.a * P.b) ^ 2 -
    (1 - (1 - P.a * P.b) / 2 * x) * 2 * (1 - P.a * P.b)) * hclear

/-- Strict antitonicity of `g_fn` below its pole $2 / (1 - ab)$. -/
theorem g_fn_strictAntiOn : StrictAntiOn P.g_fn (Set.Iio (2 / (1 - P.a * P.b))) := by
  intro x hx y hy hxy
  have hc : 0 < 1 - P.a * P.b := P.one_sub_ab_pos
  have hdx : 0 < 1 - (1 - P.a * P.b) / 2 * x := by linarith [(lt_div_iff₀ hc).mp hx]
  have hdy : 0 < 1 - (1 - P.a * P.b) / 2 * y := by linarith [(lt_div_iff₀ hc).mp hy]
  rw [g_fn_apply, g_fn_apply, div_lt_div_iff₀ hdy hdx]
  nlinarith [mul_pos P.a_pos P.b_pos]

/-- Range bound $g(x) \in (0, 2)$ for $x \in (0, 2)$. -/
theorem g_fn_mem_Ioo_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    P.g_fn x ∈ Set.Ioo 0 2 := by
  have hden : 0 < 1 - (1 - P.a * P.b) / 2 * x := by
    nlinarith [P.one_sub_ab_pos, mul_pos P.a_pos P.b_pos, hx.1, hx.2]
  rw [g_fn_apply]
  exact ⟨div_pos (by linarith [hx.2]) hden,
    (div_lt_iff₀ hden).mpr (by nlinarith [hx.1, mul_pos P.a_pos P.b_pos])⟩

/-- Exact representation $\beta_*(\alpha) = \max\{1 - g(p_\alpha) / q, 0\}$ away from the pole. -/
theorem betaStar_eq_max_one_sub_g_fn_div_q {α : ℝ}
    (hne : (1 - α) * (1 - P.a * P.b) * P.p ≠ 2) :
    P.betaStar α = max (1 - P.g_fn (P.pAlpha α) / P.q) 0 := by
  have hq : P.q ≠ 0 := P.q_pos.ne'; have hc : 1 - P.a * P.b ≠ 0 := P.one_sub_ab_ne_zero
  have hd : 1 - (1 - P.a * P.b) / 2 * ((1 - α) * P.p) ≠ 0 := fun h0 ↦ hne (by linarith)
  have hd2 : (1 - α) * (1 - P.a * P.b) * P.p - 2 ≠ 0 := sub_ne_zero.mpr hne
  rw [betaStar_def, g_fn_apply, pAlpha_def, sub_sub, div_div]; congr 2
  rw [show 2 / (P.q * (1 - P.a * P.b)) = (2 * ((1 - α) * (1 - P.a * P.b) * P.p - 2)) /
      (P.q * (1 - P.a * P.b) * ((1 - α) * (1 - P.a * P.b) * P.p - 2)) from
    (mul_div_mul_right _ _ hd2).symm, ← add_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hq hc) hd2) (mul_ne_zero hd hq)]; ring

private lemma pbc_denom_ne_two {α : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1) :
    (1 - α) * (1 - P.a * P.b) * P.p ≠ 2 := by
  have hpα := P.pAlpha_mem_Ioo_of_mem_Ioo_alphaStar hα; rw [pAlpha_def] at hpα
  exact (by nlinarith [mul_pos P.a_pos P.b_pos, hpα.1, hpα.2] :
    (1 - α) * (1 - P.a * P.b) * P.p < 2).ne

/-- Strict upper bound $\beta_*(\alpha) < 1$ for $\alpha \in (\alpha_*, 1)$. -/
theorem betaStar_lt_one {α : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1) : P.betaStar α < 1 := by
  rw [P.betaStar_eq_max_one_sub_g_fn_div_q (P.pbc_denom_ne_two hα)]
  have hg_pos := (P.g_fn_mem_Ioo_of_mem_Ioo (P.pAlpha_mem_Ioo_of_mem_Ioo_alphaStar hα)).1
  exact max_lt (by linarith [div_pos hg_pos P.q_pos]) zero_lt_one

/-- Interval containment $\beta_*(\alpha) \in [0, 1)$ for $\alpha \in (\alpha_*, 1)$. -/
theorem betaStar_mem_Ico {α : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1) :
    P.betaStar α ∈ Set.Ico 0 1 := ⟨P.betaStar_nonneg α, P.betaStar_lt_one hα⟩

/-- Characterization $\beta_*(\alpha) = 0 \iff q \le g(p_\alpha)$ for $\alpha \in (\alpha_*, 1)$.
-/
theorem betaStar_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1) :
    P.betaStar α = 0 ↔ P.q ≤ P.g_fn (P.pAlpha α) := by
  rw [P.betaStar_eq_max_one_sub_g_fn_div_q (P.pbc_denom_ne_two hα), max_eq_right_iff, sub_nonpos,
    one_le_div P.q_pos]

/-- Coordinate upper bound $x < 2$ whenever $x, y > 0$, $x + y < 4$, and $G(x, y) \ge 0$. -/
lemma lt_two_of_G_fn_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hsum : x + y < 4)
    (hG : 0 ≤ P.G_fn x y) : x < 2 := by
  have hc_pos : 0 < 1 - P.a * P.b := P.one_sub_ab_pos
  have hab_pos : 0 < P.a * P.b := mul_pos P.a_pos P.b_pos
  rw [G_fn_apply] at hG
  by_contra hx2; push Not at hx2
  rcases lt_trichotomy ((1 - P.a * P.b) * x) 2 with hlt | heq | hgt
  · nlinarith [mul_pos hy (show 0 < 1 - (1 - P.a * P.b) / 2 * x by linarith)]
  · nlinarith
  · have hden : 0 < (1 - P.a * P.b) / 2 * x - 1 := by linarith
    have hy_ge : (x - 2) / ((1 - P.a * P.b) / 2 * x - 1) ≤ y := (div_le_iff₀ hden).mpr (by linarith)
    have hgt_pole : 2 / (1 - P.a * P.b) < (x - 2) / ((1 - P.a * P.b) / 2 * x - 1) := by
      rw [div_lt_div_iff₀ hc_pos hden]; nlinarith
    linarith [(div_lt_iff₀ hc_pos).mpr (by linarith : 2 * (1 - P.a * P.b) < x * (1 - P.a * P.b)),
      (lt_div_iff₀ hc_pos).mpr (by nlinarith : 2 * (1 - P.a * P.b) < 2)]

/-- Characterization of $\mathcal{E} = \{(x, y) : x > 0, y > 0, x + y < 4, G(x, y) > 0\}$. -/
theorem mathcalE_iff {x y : ℝ} :
    (0 < x ∧ 0 < y ∧ x + y < 4 ∧ P.G_fn x y > 0) ↔
      x ∈ Set.Ioo 0 2 ∧ y ∈ Set.Ioo 0 (P.g_fn x) := by
  constructor
  · rintro ⟨hx, hy, hsum, hG⟩
    have hx_lt2 : x < 2 := P.lt_two_of_G_fn_nonneg hx hy hsum hG.le
    have hden : 0 < 1 - (1 - P.a * P.b) / 2 * x := by
      nlinarith [P.one_sub_ab_pos, mul_pos P.a_pos P.b_pos]
    rw [G_fn_apply] at hG
    exact ⟨⟨hx, hx_lt2⟩, ⟨hy, by rw [g_fn_apply, lt_div_iff₀ hden]; linarith⟩⟩
  · rintro ⟨hx, hy⟩
    have hg := P.g_fn_mem_Ioo_of_mem_Ioo hx
    have hden : 0 < 1 - (1 - P.a * P.b) / 2 * x := by
      nlinarith [P.one_sub_ab_pos, hx.1, hx.2, mul_pos P.a_pos P.b_pos]
    have hy_lt : y * (1 - (1 - P.a * P.b) / 2 * x) < 2 - x := by
      have := hy.2; rwa [g_fn_apply, lt_div_iff₀ hden] at this
    exact ⟨hx.1, hy.1, by linarith [hx.2, hy.2, hg.2], by rw [G_fn_apply]; linarith⟩

/-- Explicit discriminant formula for `P.pbcJacobian α β`. -/
theorem pbcJacobian_discriminant (α β : ℝ) :
    (P.pbcJacobian α β).trace ^ 2 - 4 * (P.pbcJacobian α β).det =
      (P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β := by
  rw [P.pbcJacobian_trace, P.pbcJacobian_det]; ring

/-- Strict positivity of the Jacobian discriminant for $\alpha < 1$ and $\beta < 1$. -/
theorem pbcJacobian_discriminant_pos {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    0 < (P.pbcJacobian α β).trace ^ 2 - 4 * (P.pbcJacobian α β).det := by
  rw [P.pbcJacobian_discriminant]
  have := P.pAlpha_pos hα; have := P.qBeta_pos hβ; have := P.a_pos; have := P.b_pos; positivity

/-- Larger real eigenvalue of `P.pbcJacobian α β`. -/
noncomputable def pbcEigenvalueMax (α β : ℝ) : ℝ :=
  (2 - P.pAlpha α - P.qBeta β +
    √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β)) / 2

theorem pbcEigenvalueMax_def (α β : ℝ) :
    P.pbcEigenvalueMax α β = (2 - P.pAlpha α - P.qBeta β +
      √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β)) / 2 := by rfl

/-- Smaller real eigenvalue of `P.pbcJacobian α β`. -/
noncomputable def pbcEigenvalueMin (α β : ℝ) : ℝ :=
  (2 - P.pAlpha α - P.qBeta β -
    √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β)) / 2

theorem pbcEigenvalueMin_def (α β : ℝ) :
    P.pbcEigenvalueMin α β = (2 - P.pAlpha α - P.qBeta β -
      √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β)) / 2 := by rfl

/-- Real characteristic roots and eigenvalue ordering `pbcEigenvalueMin < pbcEigenvalueMax < 1`. -/
theorem pbcJacobian_charpoly_roots_real {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    (P.pbcJacobian α β).charpoly.eval (P.pbcEigenvalueMin α β) = 0 ∧
      (P.pbcJacobian α β).charpoly.eval (P.pbcEigenvalueMax α β) = 0 ∧
      P.pbcEigenvalueMin α β < P.pbcEigenvalueMax α β ∧
      P.pbcEigenvalueMax α β < 1 := by
  have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hβ
  have ha := P.a_pos; have hb := P.b_pos; have hc := P.one_sub_ab_pos
  set Δ : ℝ := (P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β
  have hΔ_pos : 0 < Δ := by positivity
  have hsq : (√Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hrt_pos : 0 < √Δ := Real.sqrt_pos.mpr hΔ_pos
  have hchar := Matrix.charpoly_fin_two (P.pbcJacobian α β)
  refine ⟨?_, ?_, by rw [pbcEigenvalueMin_def, pbcEigenvalueMax_def]; linarith, ?_⟩
  · rw [hchar, P.pbcJacobian_trace, P.pbcJacobian_det, pbcEigenvalueMin_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (1 / 4 : ℝ) * hsq
  · rw [hchar, P.pbcJacobian_trace, P.pbcJacobian_det, pbcEigenvalueMax_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (1 / 4 : ℝ) * hsq
  · rw [pbcEigenvalueMax_def]
    have hlt_sq : Δ < (P.pAlpha α + P.qBeta β) ^ 2 := by
      have hid : (P.pAlpha α + P.qBeta β) ^ 2 - Δ =
          4 * (P.pAlpha α * P.qBeta β) * (1 - P.a * P.b) := by
        dsimp [Δ]; ring
      linarith [show 0 < 4 * (P.pAlpha α * P.qBeta β) * (1 - P.a * P.b) by positivity]
    linarith [(Real.sqrt_lt_sqrt hΔ_pos.le hlt_sq).trans_eq (Real.sqrt_sq (by linarith))]

/-- Equivalence between Schur stability of `P.pbcJacobian α β` and `P.condIFFPBC α β`. -/
theorem isSchurStable_pbcJacobian_iff {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    (P.pbcJacobian α β).IsSchurStable ↔ P.condIFFPBC α β := by
  rw [Matrix.isSchurStable_fin_two_iff, condIFFPBC_iff, P.pbcJacobian_trace, P.pbcJacobian_det]
  have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hβ; have hc := P.one_sub_ab_pos
  have h1 : 0 < 1 - (2 - P.pAlpha α - P.qBeta β) +
      (1 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b)) := by
    rw [show 1 - (2 - P.pAlpha α - P.qBeta β) +
      (1 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b)) =
      P.pAlpha α * P.qBeta β * (1 - P.a * P.b) by ring]; positivity
  refine ⟨fun ⟨_, h2, h3⟩ ↦ ⟨by linarith [(abs_lt.mp h3).2], by linarith⟩, fun ⟨hsum, hG⟩ ↦ ?_⟩
  refine ⟨h1, by linarith, abs_lt.mpr ⟨by linarith, ?_⟩⟩
  have hE := P.mathcalE_iff.mp ⟨hp, hq, hsum, by simpa only [G_fn_apply] using hG⟩
  have hq_lt2 : P.qBeta β < 2 := hE.2.2.trans (P.g_fn_mem_Ioo_of_mem_Ioo hE.1).2
  have hmul_lt : P.pAlpha α * P.qBeta β * (1 - P.a * P.b) < P.pAlpha α * P.qBeta β :=
    mul_lt_of_lt_one_right (mul_pos hp hq) (by linarith [mul_pos P.a_pos P.b_pos])
  nlinarith [hE.1.1, hE.1.2, hE.2.1, hq_lt2]

/-- Quantitative exponential convergence near $K$ under `condIFFPBC` for constant controls. -/
theorem exists_norm_iterate_pbcMap_sub_le {α β : ℝ} (hα : α < 1) (hβ : β < 1)
    (hcond : P.condIFFPBC α β) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u : Fin 2 → ℝ, ‖u - P.equilibrium‖ < δ → ∀ n : ℕ,
        ‖(P.pbcMap α β)^[n] u - P.equilibrium‖ ≤ C * γ ^ n * ‖u - P.equilibrium‖ :=
  Dynamics.exists_norm_iterate_sub_le_of_isSchurStable (P.pbcMap_equilibrium α β)
    (P.hasFDerivAt_pbcMap_equilibrium α β) ((P.isSchurStable_pbcJacobian_iff hα hβ).mpr hcond)

/-- Sufficiency of `condIFFPBC` for local asymptotic stability under constant-control PBC. -/
theorem lem_locstPBCpar_a {α β : ℝ} (hα : α < 1) (hβ : β < 1) (hcond : P.condIFFPBC α β) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable (P.pbcMap_equilibrium α β)
    (P.hasFDerivAt_pbcMap_equilibrium α β) ((P.isSchurStable_pbcJacobian_iff hα hβ).mpr hcond)

/-- Critical-interval sufficiency $\alpha \in (\alpha_*, 1), \beta \in (\beta_*(\alpha), 1)
\implies$ `condIFFPBC`. -/
theorem lem_locstPBCpar_b {α β : ℝ} (hα : α ∈ Set.Ioo P.alphaStar 1)
    (hβ : β ∈ Set.Ioo (P.betaStar α) 1) : P.condIFFPBC α β := by
  have hpα := P.pAlpha_mem_Ioo_of_mem_Ioo_alphaStar hα
  have hβ_gt : 1 - P.g_fn (P.pAlpha α) / P.q < β :=
    (le_max_left _ _).trans_lt
      (P.betaStar_eq_max_one_sub_g_fn_div_q (P.pbc_denom_ne_two hα) ▸ hβ.1)
  have hqβ_lt : P.qBeta β < P.g_fn (P.pAlpha α) := by
    rw [qBeta_def]; exact (lt_div_iff₀ P.q_pos).mp (by linarith)
  have hE := P.mathcalE_iff.mpr ⟨hpα, ⟨P.qBeta_pos hβ.2, hqβ_lt⟩⟩
  exact (P.condIFFPBC_iff α β).mpr ⟨hE.2.2.1, by simpa only [G_fn_apply] using hE.2.2.2⟩

/-- Local asymptotic stability of `P.pbcMap α β` on the critical box
$(\alpha_*, 1) \times (\beta_*(\alpha), 1)$. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_mem_Ioo_alphaStar_betaStar {α β : ℝ}
    (hα : α ∈ Set.Ioo P.alphaStar 1) (hβ : β ∈ Set.Ioo (P.betaStar α) 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium :=
  P.lem_locstPBCpar_a hα.2 hβ.2 (P.lem_locstPBCpar_b hα hβ)

private lemma one_add_mul_sub_le_pow {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (zero_le_one.trans hr)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (r - 1))]

/-- Nonlinear cone instability when `P.pbcEigenvalueMin α β < -1` ($\alpha < 1$, $\beta < 1$). -/
theorem not_isDiscreteLyapunovStable_of_pbcEigenvalueMin_lt_neg_one {α β : ℝ}
    (hα : α < 1) (hβ : β < 1) (heig : P.pbcEigenvalueMin α β < -1) :
    ¬ Dynamics.IsDiscreteLyapunovStable (P.pbcMap α β) P.equilibrium := by
  intro hstab
  set p₀ : ℝ := P.pAlpha α; set q₀ : ℝ := P.qBeta β
  have hp₀ : 0 < p₀ := P.pAlpha_pos hα; have hq₀ : 0 < q₀ := P.qBeta_pos hβ
  have ha : 0 < P.a := P.a_pos; have hb : 0 < P.b := P.b_pos
  set Δ : ℝ := (p₀ - q₀) ^ 2 + 4 * P.a * P.b * p₀ * q₀
  have h4pos : 0 < 4 * P.a * P.b * p₀ * q₀ := by positivity
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith [sq_nonneg (p₀ - q₀)]
  set D : ℝ := √Δ
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hΔ_pos
  have hD_sq : D ^ 2 = (p₀ - q₀) ^ 2 + 4 * P.a * P.b * p₀ * q₀ := Real.sq_sqrt hΔ_pos.le
  obtain ⟨hD_lo, hD_hi⟩ := abs_lt.mp (show |p₀ - q₀| < D by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [Δ]; linarith))
  set lam₁ : ℝ := P.pbcEigenvalueMin α β; set lam₂ : ℝ := P.pbcEigenvalueMax α β
  have hroots := P.pbcJacobian_charpoly_roots_real hα hβ
  have hlam₁_lt_lam₂ : lam₁ < lam₂ := hroots.2.2.1; have hlam₂_lt_one : lam₂ < 1 := hroots.2.2.2
  set σ₁ : ℝ := |lam₁|; set σ₂ : ℝ := |lam₂|
  have hσ₁_eq : σ₁ = -lam₁ := abs_of_neg (by linarith)
  have hσ₁_gt_one : 1 < σ₁ := by linarith
  have hσ₂_lt_σ₁ : σ₂ < σ₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hσ₂_nn : 0 ≤ σ₂ := abs_nonneg _
  let w₁ : Fin 2 → ℝ := ![P.b * q₀, (q₀ - p₀ + D) / 2]
  let w₂ : Fin 2 → ℝ := ![-P.b * q₀, (p₀ - q₀ + D) / 2]
  let v₁ : Fin 2 → ℝ := ![P.a * p₀, (q₀ - p₀ + D) / 2]
  have hw₁_J : ∀ z : Fin 2 → ℝ, w₁ ⬝ᵥ (P.pbcJacobian α β *ᵥ z) = lam₁ * (w₁ ⬝ᵥ z) := fun z ↦ by
    simp only [w₁, lam₁, pbcEigenvalueMin_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pbcJacobian_zero_zero, pbcJacobian_zero_one,
      pbcJacobian_one_zero, pbcJacobian_one_one]
    change P.b * q₀ * ((1 - p₀) * z 0 + -P.a * p₀ * z 1) +
        (q₀ - p₀ + D) / 2 * (-P.b * q₀ * z 0 + (1 - q₀) * z 1) =
      (2 - p₀ - q₀ - D) / 2 * (P.b * q₀ * z 0 + (q₀ - p₀ + D) / 2 * z 1)
    linear_combination (z 1 / 4) * hD_sq
  have hw₂_J : ∀ z : Fin 2 → ℝ, w₂ ⬝ᵥ (P.pbcJacobian α β *ᵥ z) = lam₂ * (w₂ ⬝ᵥ z) := fun z ↦ by
    simp only [w₂, lam₂, pbcEigenvalueMax_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pbcJacobian_zero_zero, pbcJacobian_zero_one,
      pbcJacobian_one_zero, pbcJacobian_one_one]
    change -P.b * q₀ * ((1 - p₀) * z 0 + -P.a * p₀ * z 1) +
        (p₀ - q₀ + D) / 2 * (-P.b * q₀ * z 0 + (1 - q₀) * z 1) =
      (2 - p₀ - q₀ + D) / 2 * (-P.b * q₀ * z 0 + (p₀ - q₀ + D) / 2 * z 1)
    linear_combination (-z 1 / 4) * hD_sq
  have hw₁_v₁_pos : 0 < w₁ ⬝ᵥ v₁ := by
    simp only [w₁, v₁, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 0 < (q₀ - p₀ + D) / 2 := by linarith
    positivity
  have hw₂_v₁_zero : w₂ ⬝ᵥ v₁ = 0 := by
    simp only [w₂, v₁, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 4 : ℝ) * hD_sq
  let μ : ℝ := P.b * q₀ + D; have hμ_pos : 0 < μ := by positivity
  have hw_upper : ∀ r : Fin 2 → ℝ, |w₁ ⬝ᵥ r| ≤ μ * ‖r‖ ∧ |w₂ ⬝ᵥ r| ≤ μ * ‖r‖ := fun r ↦ by
    have hr0 : |r 0| ≤ ‖r‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r 0
    have hr1 : |r 1| ≤ ‖r‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r 1
    have hc1 : 0 < (q₀ - p₀ + D) / 2 := by linarith
    have hc2 : 0 < (p₀ - q₀ + D) / 2 := by linarith
    refine ⟨?_, ?_⟩
    · simp only [w₁, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have htri := abs_add_le (P.b * q₀ * r 0) ((q₀ - p₀ + D) / 2 * r 1)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hq₀, abs_of_pos hc1] at htri
      dsimp [μ]; linarith [mul_le_mul_of_nonneg_left hr0 (mul_pos hb hq₀).le,
        mul_le_mul (by linarith : (q₀ - p₀ + D) / 2 ≤ D) hr1 (abs_nonneg _) hD_pos.le]
    · simp only [w₂, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have htri := abs_add_le (-P.b * q₀ * r 0) ((p₀ - q₀ + D) / 2 * r 1)
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hb, abs_of_pos hq₀, abs_of_pos hc2]
        at htri
      dsimp [μ]; linarith [mul_le_mul_of_nonneg_left hr0 (mul_pos hb hq₀).le,
        mul_le_mul (by linarith : (p₀ - q₀ + D) / 2 ≤ D) hr1 (abs_nonneg _) hD_pos.le]
  let κ : ℝ := max ((P.b * q₀)⁻¹) (2 / D)
  have hκ_pos : 0 < κ := lt_max_of_lt_left (inv_pos.mpr (mul_pos hb hq₀))
  have hz_lower : ∀ z : Fin 2 → ℝ, |w₂ ⬝ᵥ z| ≤ |w₁ ⬝ᵥ z| → ‖z‖ ≤ κ * |w₁ ⬝ᵥ z| := fun z hcone ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hκ_pos.le (abs_nonneg _))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hbq_ne : P.b * q₀ ≠ 0 := (mul_pos hb hq₀).ne'; have hD_ne : D ≠ 0 := hD_pos.ne'
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [show z 0 = ((p₀ - q₀ + D) / 2 * (w₁ ⬝ᵥ z) - (q₀ - p₀ + D) / 2 * (w₂ ⬝ᵥ z)) /
          (P.b * q₀ * D) by
        simp only [w₁, w₂, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hbq_ne, hD_ne]; ring,
        abs_div, abs_of_pos (mul_pos (mul_pos hb hq₀) hD_pos)]
      have hc1 : 0 < (p₀ - q₀ + D) / 2 := by linarith
      have hc2 : 0 < (q₀ - p₀ + D) / 2 := by linarith
      have htri := abs_add_le ((p₀ - q₀ + D) / 2 * (w₁ ⬝ᵥ z)) (-((q₀ - p₀ + D) / 2 * (w₂ ⬝ᵥ z)))
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hc1, abs_of_pos hc2] at htri
      have hnum : |(p₀ - q₀ + D) / 2 * (w₁ ⬝ᵥ z) - (q₀ - p₀ + D) / 2 * (w₂ ⬝ᵥ z)| ≤
          D * |w₁ ⬝ᵥ z| := by
        simpa only [sub_eq_add_neg] using
          htri.trans (by linarith [mul_le_mul_of_nonneg_left hcone hc2.le])
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        ((by field_simp [hbq_ne, hD_ne] : (D * |w₁ ⬝ᵥ z|) / (P.b * q₀ * D) =
          (P.b * q₀)⁻¹ * |w₁ ⬝ᵥ z|).trans_le
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    · simp only [Fin.mk_one]
      rw [show z 1 = (w₁ ⬝ᵥ z + w₂ ⬝ᵥ z) / D by
        simp only [w₁, w₂, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hD_ne]; ring, abs_div, abs_of_pos hD_pos]
      exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hD_pos.le).trans
        ((by ring : (2 * |w₁ ⬝ᵥ z|) / D = (2 / D) * |w₁ ⬝ᵥ z|).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
  let η : ℝ := min (σ₁ - 1) (σ₁ - σ₂) / 3
  have hη_pos : 0 < η := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hσ₁_sub_gt : 1 < σ₁ - η := by
    have := div_le_div_of_nonneg_right (min_le_left (σ₁ - 1) (σ₁ - σ₂)) (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [η]; linarith
  have hσ₂_add_le : σ₂ + η ≤ σ₁ - η := by
    have := div_le_div_of_nonneg_right (min_le_right (σ₁ - 1) (σ₁ - σ₂)) (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [η]; linarith
  let ε_r : ℝ := η / (μ * κ); have hε_r_pos : 0 < ε_r := div_pos hη_pos (mul_pos hμ_pos hκ_pos)
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp
    ((P.hasFDerivAt_pbcMap_equilibrium α β).isLittleO.bound hε_r_pos)
  obtain ⟨δ, hδ_pos, hlyap⟩ := (Dynamics.isDiscreteLyapunovStable_iff_norm.mp hstab) δ₀ hδ₀_pos
  let t : ℝ := δ / (2 * (‖v₁‖ + 1)); have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  let x₀ : Fin 2 → ℝ := P.equilibrium + t • v₁
  have hx₀_sub : x₀ - P.equilibrium = t • v₁ := by dsimp [x₀]; abel
  have hx₀_norm : ‖x₀ - P.equilibrium‖ < δ := by
    rw [hx₀_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖v₁‖ ≤ ‖v₁‖ + 1) (by positivity)).trans_lt
      (by rw [show δ / (2 * (‖v₁‖ + 1)) * (‖v₁‖ + 1) = δ / 2 by
        field_simp [show ‖v₁‖ + 1 ≠ 0 by positivity]]; linarith)
  have horbit : ∀ n : ℕ,
      |w₂ ⬝ᵥ ((P.pbcMap α β)^[n] x₀ - P.equilibrium)| ≤
        |w₁ ⬝ᵥ ((P.pbcMap α β)^[n] x₀ - P.equilibrium)| ∧
      (σ₁ - η) ^ n * (t * (w₁ ⬝ᵥ v₁)) ≤
        |w₁ ⬝ᵥ ((P.pbcMap α β)^[n] x₀ - P.equilibrium)| := fun n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, hx₀_sub, dotProduct_smul, smul_eq_mul, hw₂_v₁_zero,
        mul_zero, abs_zero, pow_zero, one_mul, abs_of_pos (mul_pos ht_pos hw₁_v₁_pos)]
      exact ⟨(mul_pos ht_pos hw₁_v₁_pos).le, le_rfl⟩
    | succ n ih =>
      obtain ⟨hcone_n, hgrow_n⟩ := ih
      let zn : Fin 2 → ℝ := (P.pbcMap α β)^[n] x₀ - P.equilibrium
      let rn : Fin 2 → ℝ := P.pbcMap α β ((P.pbcMap α β)^[n] x₀) - P.pbcMap α β P.equilibrium -
        (Matrix.mulVecLin (P.pbcJacobian α β)).toContinuousLinearMap zn
      have hrn_norm : ‖rn‖ ≤ ε_r * ‖zn‖ :=
        hrem (by simpa only [dist_eq_norm] using hlyap x₀ hx₀_norm n)
      have hzn1_eq : (P.pbcMap α β)^[n + 1] x₀ - P.equilibrium = P.pbcJacobian α β *ᵥ zn + rn := by
        rw [Function.iterate_succ_apply']; dsimp only [rn]; rw [P.pbcMap_equilibrium α β]
        change P.pbcMap α β ((P.pbcMap α β)^[n] x₀) - P.equilibrium = P.pbcJacobian α β *ᵥ zn +
          (P.pbcMap α β ((P.pbcMap α β)^[n] x₀) - P.equilibrium - P.pbcJacobian α β *ᵥ zn); abel
      have hchain : μ * ‖rn‖ ≤ η * |w₁ ⬝ᵥ zn| :=
        (mul_le_mul_of_nonneg_left hrn_norm hμ_pos.le).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz_lower zn hcone_n)
            hε_r_pos.le) hμ_pos.le).trans_eq (by dsimp [ε_r]; field_simp [hμ_pos.ne', hκ_pos.ne']))
      have hw₁_next : (σ₁ - η) * |w₁ ⬝ᵥ zn| ≤
          |w₁ ⬝ᵥ ((P.pbcMap α β)^[n + 1] x₀ - P.equilibrium)| := by
        rw [hzn1_eq, dotProduct_add, hw₁_J zn]
        have hrev := abs_sub_abs_le_abs_sub (lam₁ * (w₁ ⬝ᵥ zn)) (-(w₁ ⬝ᵥ rn))
        rw [abs_mul, abs_neg, sub_neg_eq_add] at hrev
        change σ₁ * |w₁ ⬝ᵥ zn| - |w₁ ⬝ᵥ rn| ≤ |lam₁ * (w₁ ⬝ᵥ zn) + w₁ ⬝ᵥ rn| at hrev
        linarith [(hw_upper rn).1.trans hchain]
      have hw₂_next : |w₂ ⬝ᵥ ((P.pbcMap α β)^[n + 1] x₀ - P.equilibrium)| ≤
          (σ₂ + η) * |w₁ ⬝ᵥ zn| := by
        rw [hzn1_eq, dotProduct_add, hw₂_J zn]
        have htri := abs_add_le (lam₂ * (w₂ ⬝ᵥ zn)) (w₂ ⬝ᵥ rn); rw [abs_mul] at htri
        linarith [mul_le_mul_of_nonneg_left hcone_n hσ₂_nn, (hw_upper rn).2.trans hchain]
      exact ⟨hw₂_next.trans ((mul_le_mul_of_nonneg_right hσ₂_add_le (abs_nonneg _)).trans hw₁_next),
        by rw [pow_succ', mul_assoc]
           exact (mul_le_mul_of_nonneg_left hgrow_n (by linarith)).trans hw₁_next⟩
  let c₀ : ℝ := t * (w₁ ⬝ᵥ v₁); have hc₀_pos : 0 < c₀ := mul_pos ht_pos hw₁_v₁_pos
  let N : ℕ := Nat.ceil ((μ * δ₀ / c₀) / (σ₁ - η - 1)) + 1
  have hN_gt : μ * δ₀ / c₀ < (N : ℝ) * (σ₁ - η - 1) := by
    have := Nat.le_ceil ((μ * δ₀ / c₀) / (σ₁ - η - 1))
    exact (div_lt_iff₀ (by linarith : 0 < σ₁ - η - 1)).mp (by dsimp [N]; push_cast; linarith)
  have hlow_N : μ * δ₀ < (σ₁ - η) ^ N * c₀ :=
    ((div_lt_iff₀ hc₀_pos).mp hN_gt |>.trans_le (by linarith)).trans_le
      (mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow hσ₁_sub_gt.le N) hc₀_pos.le)
  have hup_N : |w₁ ⬝ᵥ ((P.pbcMap α β)^[N] x₀ - P.equilibrium)| ≤ μ * δ₀ :=
    ((hw_upper _).1).trans (mul_le_mul_of_nonneg_left (hlyap x₀ hx₀_norm N).le hμ_pos.le)
  linarith [(horbit N).2]

/-- Necessary closed-disk condition for Lyapunov stability when $\alpha < 1$, $\beta < 1$. -/
theorem isDiscreteLyapunovStable_imp_G_fn_nonneg {α β : ℝ} (hα : α < 1) (hβ : β < 1)
    (hstab : Dynamics.IsDiscreteLyapunovStable (P.pbcMap α β) P.equilibrium) :
    P.pAlpha α + P.qBeta β < 4 ∧ 0 ≤ P.G_fn (P.pAlpha α) (P.qBeta β) := by
  have hge : -1 ≤ P.pbcEigenvalueMin α β := by
    by_contra hlt; push Not at hlt
    exact P.not_isDiscreteLyapunovStable_of_pbcEigenvalueMin_lt_neg_one hα hβ hlt hstab
  rw [pbcEigenvalueMin_def] at hge
  set Δ : ℝ := (P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β
  have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hβ; have ha := P.a_pos; have hb := P.b_pos
  have hΔ_pos : 0 < Δ := by positivity
  have hrt_pos : 0 < √Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsq_le : Δ ≤ (4 - P.pAlpha α - P.qBeta β) ^ 2 :=
    (Real.sq_sqrt hΔ_pos.le).symm.trans_le (sq_le_sq' (by linarith) (by linarith))
  refine ⟨by linarith, ?_⟩
  rw [G_fn_apply]; dsimp [Δ] at hsq_le
  linarith [show (4 - P.pAlpha α - P.qBeta β) ^ 2 -
    ((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β) =
    8 * (2 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b) / 2) by ring]

/-- Sufficiency of $(1 - \alpha) p + (1 - \beta) q < 2$ for `condIFFPBC` and local stability. -/
theorem cor_locstab_a {α β : ℝ} (hα : α < 1) (hβ : β < 1)
    (hsum : (1 - α) * P.p + (1 - β) * P.q < 2) :
    P.condIFFPBC α β ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium := by
  have hp := P.pAlpha_pos hα; have hq := P.qBeta_pos hβ; have hc := P.one_sub_ab_pos
  have hsum' : P.pAlpha α + P.qBeta β < 2 := by rwa [pAlpha_def, qBeta_def]
  have hcond : P.condIFFPBC α β :=
    (P.condIFFPBC_iff α β).mpr
      ⟨by linarith, by
        linarith [show 0 < P.pAlpha α * P.qBeta β * (1 - P.a * P.b) / 2 by positivity]⟩
  exact ⟨hcond, P.lem_locstPBCpar_a hα hβ hcond⟩

/-- Existence of thresholds $\alpha_0, \beta_0 \in [0, 1)$ locally stabilizing $K$ on
$(\alpha_0, 1) \times (\beta_0, 1)$. -/
theorem cor_locstab_b :
    ∃ α₀ ∈ Set.Ico (0 : ℝ) 1, ∃ β₀ ∈ Set.Ico (0 : ℝ) 1,
      ∀ α ∈ Set.Ioo α₀ 1, ∀ β ∈ Set.Ioo β₀ 1,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium := by
  refine ⟨max (1 - 1 / P.p) 0,
    ⟨le_max_right _ _, max_lt (by linarith [div_pos zero_lt_one P.p_pos]) zero_lt_one⟩,
    max (1 - 1 / P.q) 0,
    ⟨le_max_right _ _, max_lt (by linarith [div_pos zero_lt_one P.q_pos]) zero_lt_one⟩,
    fun α hα β hβ ↦ ?_⟩
  have h1 : (1 - α) * P.p < 1 :=
    (lt_div_iff₀ P.p_pos).mp (by linarith [(le_max_left (1 - 1 / P.p) 0).trans_lt hα.1])
  have h2 : (1 - β) * P.q < 1 :=
    (lt_div_iff₀ P.q_pos).mp (by linarith [(le_max_left (1 - 1 / P.q) 0).trans_lt hβ.1])
  exact (P.cor_locstab_a hα.2 hβ.2 (by linarith)).2

/-- Monotonicity of local stability under stronger constant PBC controls (from Lyapunov stability).
-/
theorem isDiscreteLocallyAsymptoticallyStable_of_lyapunovStable_of_mem_Ioo {α₀ β₀ α β : ℝ}
    (hstab : Dynamics.IsDiscreteLyapunovStable (P.pbcMap α₀ β₀) P.equilibrium)
    (hα : α ∈ Set.Ioo α₀ 1) (hβ : β ∈ Set.Ioo β₀ 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium := by
  have hα₀ : α₀ < 1 := hα.1.trans hα.2; have hβ₀ : β₀ < 1 := hβ.1.trans hβ.2
  obtain ⟨hsum₀, hG₀⟩ := P.isDiscreteLyapunovStable_imp_G_fn_nonneg hα₀ hβ₀ hstab
  set x₀ : ℝ := P.pAlpha α₀; set y₀ : ℝ := P.qBeta β₀
  have hx₀_pos : 0 < x₀ := P.pAlpha_pos hα₀; have hy₀_pos : 0 < y₀ := P.qBeta_pos hβ₀
  have hx₀_lt2 : x₀ < 2 := P.lt_two_of_G_fn_nonneg hx₀_pos hy₀_pos hsum₀ hG₀
  have hy₀_lt2 : y₀ < 2 :=
    P.lt_two_of_G_fn_nonneg hy₀_pos hx₀_pos (by linarith) (by rw [G_fn_apply] at hG₀ ⊢; linarith)
  have hp_lt : P.pAlpha α < x₀ := by
    dsimp [x₀]; rw [pAlpha_def, pAlpha_def]
    exact mul_lt_mul_of_pos_right (by linarith [hα.1]) P.p_pos
  have hq_lt : P.qBeta β < y₀ := by
    dsimp [y₀]; rw [qBeta_def, qBeta_def]
    exact mul_lt_mul_of_pos_right (by linarith [hβ.1]) P.q_pos
  have hdiff : P.G_fn (P.pAlpha α) (P.qBeta β) - P.G_fn x₀ y₀ =
      (x₀ - P.pAlpha α) * (1 - (1 - P.a * P.b) / 2 * P.qBeta β) +
        (y₀ - P.qBeta β) * (1 - (1 - P.a * P.b) / 2 * x₀) := by simp only [G_fn_apply]; ring
  have hab : 0 < P.a * P.b := mul_pos P.a_pos P.b_pos
  have hfac1 : 0 < 1 - (1 - P.a * P.b) / 2 * P.qBeta β := by
    nlinarith [P.qBeta_pos hβ.2, hq_lt, hy₀_lt2, P.one_sub_ab_pos]
  have hfac2 : 0 < 1 - (1 - P.a * P.b) / 2 * x₀ := by nlinarith [hx₀_pos, hx₀_lt2, P.one_sub_ab_pos]
  have hG_pos : 0 < P.G_fn (P.pAlpha α) (P.qBeta β) := by
    linarith [hG₀, hdiff,
      add_pos (mul_pos (sub_pos.mpr hp_lt) hfac1) (mul_pos (sub_pos.mpr hq_lt) hfac2)]
  exact P.lem_locstPBCpar_a hα.2 hβ.2
    ((P.condIFFPBC_iff α β).mpr ⟨by linarith, by simpa only [G_fn_apply] using hG_pos⟩)

/-- Monotonicity of local asymptotic stability under stronger constant PBC controls. -/
theorem cor_locstab_c {α₀ β₀ α β : ℝ}
    (hstab : Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α₀ β₀) P.equilibrium)
    (hα : α ∈ Set.Ioo α₀ 1) (hβ : β ∈ Set.Ioo β₀ 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium :=
  P.isDiscreteLocallyAsymptoticallyStable_of_lyapunovStable_of_mem_Ioo
    hstab.isDiscreteLyapunovStable hα hβ

/-- Concrete parameter set $r = 3$, $s = 5/2$, $a = 1/2$, $b = 1/2$. -/
noncomputable def example61Params : RickerParams :=
  ⟨3, 5 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

theorem example61Params_def :
    example61Params = ⟨3, 5 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩ := by rfl

/-- Counterexample showing that $\beta_*(\alpha) > 0$ can occur when $q < 2$: at `example61Params`
with $\alpha = 9/25$, $q = 4/3 < 2$ yet $\beta_*(9/25) = 3/22 > 0$, and $K$ is Lyapunov unstable at
$\beta = 33/250$. -/
theorem example61_betaStar_pos :
    example61Params.p = 7 / 3 ∧ example61Params.q = 4 / 3 ∧ example61Params.q < 2 ∧
      example61Params.alphaStar = 1 / 7 ∧ (9 / 25 : ℝ) ∈ Set.Ioo example61Params.alphaStar 1 ∧
      example61Params.betaStar (9 / 25) = 3 / 22 ∧ 0 < example61Params.betaStar (9 / 25) ∧
      ¬ example61Params.condIFFPBC (9 / 25) (33 / 250) ∧
      ¬ (example61Params.pbcJacobian (9 / 25) (33 / 250)).IsSchurStable ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (example61Params.pbcMap (9 / 25) (33 / 250)) example61Params.equilibrium := by
  have hr : example61Params.r = 3 := by rw [example61Params_def]
  have hs : example61Params.s = 5 / 2 := by rw [example61Params_def]
  have ha : example61Params.a = 1 / 2 := by rw [example61Params_def]
  have hb : example61Params.b = 1 / 2 := by rw [example61Params_def]
  have hp : example61Params.p = 7 / 3 := by rw [p_def, hr, hs, ha, hb]; norm_num
  have hq : example61Params.q = 4 / 3 := by rw [q_def, hr, hs, ha, hb]; norm_num
  have hαs : example61Params.alphaStar = 1 / 7 := by rw [alphaStar_def, hp]; norm_num
  have hβs : example61Params.betaStar (9 / 25) = 3 / 22 := by
    rw [betaStar_def, hp, hq, ha, hb]; norm_num
  have hpα : example61Params.pAlpha (9 / 25) = 112 / 75 := by rw [pAlpha_def, hp]; norm_num
  have hqβ : example61Params.qBeta (33 / 250) = 868 / 750 := by rw [qBeta_def, hq]; norm_num
  have hnot_cond : ¬ example61Params.condIFFPBC (9 / 25) (33 / 250) := by
    rw [condIFFPBC_iff, hpα, hqβ, ha, hb]; norm_num
  have hnot_schur : ¬ (example61Params.pbcJacobian (9 / 25) (33 / 250)).IsSchurStable :=
    (example61Params.isSchurStable_pbcJacobian_iff (by norm_num) (by norm_num)).not.mpr hnot_cond
  have hnot_lyap : ¬ Dynamics.IsDiscreteLyapunovStable
      (example61Params.pbcMap (9 / 25) (33 / 250)) example61Params.equilibrium := fun hlyap ↦ by
    have hG := (example61Params.isDiscreteLyapunovStable_imp_G_fn_nonneg
      (by norm_num) (by norm_num) hlyap).2
    rw [G_fn_apply, hpα, hqβ, ha, hb] at hG; norm_num at hG
  exact ⟨hp, hq, by linarith, hαs, by rw [hαs]; norm_num, hβs, by linarith,
    hnot_cond, hnot_schur, hnot_lyap⟩

end ConstantControl

end RickerParams

end Papers.arxiv_2512_10919
