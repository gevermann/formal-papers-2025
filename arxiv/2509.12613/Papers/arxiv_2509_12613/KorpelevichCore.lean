module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.FeasibilityUpdates
public import Papers.arxiv_2509_12613.InfeasibilityGap

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Korpelevich Core Inequalities, Filtration, and Averaged Gap Bounds

Deterministic one-step bounds, auxiliary projected error sequence `\label{lem_new_seq}`, natural
Korpelevich filtration and measurability, and expected modified dual-gap inequalities under
step-size weighting `\label{lem_Kor_normal_avg}` and inverse step-size weighting for Algorithm 1
(Modified Stochastic Korpelevich Method).

## Main declarations

- `projErrSeq`, `projErrSeq_zero`, `projErrSeq_succ`, `projErrSeq_mem`, `lem_new_seq`:
  auxiliary projected error sequence and descent inequality.
- `korErr₁`, `korErr₂`: Korpelevich stochastic errors `b_k^1` and `b_k^2` (`\eqref{errors}`).
- `lem_Kor1`: pathwise one-step extragradient bound.
- `lem_Kor2`, `lem_Kor2_unbounded`: combined Korpelevich + feasibility one-step bounds
  (`\label{lem_Kor2}` and `\label{rem_Kor_parameter_free}` core).
- `korFiltU`, `korFiltMid`, `korFiltV`: three-stage filtration for Algorithm 1 and measurability
  of iterates `u_k`, `v_k`, `x_k` and `projErrSeq`.
- `kor_expectation_weighted`: general weighted expectation bound framework for Algorithm 1.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 3: `\label{lem_Kor1}`.
- Section 4 (`\label{sec:rand_feas_updates}`, lines 647–650): the filtration `korFiltU`,
  `korFiltMid`, `korFiltV` adjoins `(ξ_1^1, ..., ξ_{k+1}^1)` and `(ξ_1^2, ..., ξ_k^2)` at the
  appropriate stages so that `u_{k+1}` is `korFiltMid k`-measurable and `v_{k+1}` is
  `korFiltV k`-measurable.
- Section 5: `\label{lem_new_seq}`, `\eqref{inv_avg_eq1}`, `\eqref{inv_avg_eq2}`, and
  `\label{rem_Kor_parameter_free}`.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section AuxiliaryProjectedSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary projected error sequence `h_{k+1} = Π_S [h_k - α_k • err (k + 1)]` from Lemma
`\label{lem_new_seq}`. -/
def projErrSeq (S : Set H) (err : ℕ → H) (αseq : ℕ → ℝ) (h₀ : H) : ℕ → H
  | 0 => h₀
  | k + 1 => Optimization.metricProj S (projErrSeq S err αseq h₀ k - αseq k • err (k + 1))

/-- Value of `projErrSeq` at step `0`. -/
@[simp, grind =]
theorem projErrSeq_zero (S : Set H) (err : ℕ → H) (αseq : ℕ → ℝ) (h₀ : H) :
    projErrSeq S err αseq h₀ 0 = h₀ := by
  unfold projErrSeq; rfl

/-- Recurrence equation for `projErrSeq`. -/
@[simp, grind =]
theorem projErrSeq_succ (S : Set H) (err : ℕ → H) (αseq : ℕ → ℝ) (h₀ : H) (k : ℕ) :
    projErrSeq S err αseq h₀ (k + 1) =
      Optimization.metricProj S (projErrSeq S err αseq h₀ k - αseq k • err (k + 1)) := by
  rw [projErrSeq.eq_2]

/-- Every iterate of `projErrSeq` lies in `S` when `h₀ ∈ S` and `S` is closed and convex. -/
theorem projErrSeq_mem {S : Set H} (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (err : ℕ → H) (αseq : ℕ → ℝ) {h₀ : H} (hh₀ : h₀ ∈ S) (k : ℕ) :
    projErrSeq S err αseq h₀ k ∈ S := by
  cases k with
  | zero => simp [hh₀]
  | succ m =>
      rw [projErrSeq_succ]
      exact Optimization.metricProj_mem ⟨h₀, hh₀⟩ hScl hSconv _

/-- **Lemma:** for `h_{k+1} = Π_S[h_k - α_k • err (k + 1)]` with
`h₀ ∈ S`, every `x ∈ S` satisfies
`2 * α_k * ⟪err (k + 1), h_k - x⟫ ≤ ‖h_k - x‖^2 - ‖h_{k+1} - x‖^2 + α_k^2 * ‖err (k + 1)‖^2`. -/
theorem lem_new_seq {S : Set H} (hScl : IsClosed S) (hSconv : Convex ℝ S) (err : ℕ → H)
    (αseq : ℕ → ℝ) {h₀ x : H} (hx : x ∈ S) (k : ℕ) :
    2 * αseq k * ⟪err (k + 1), projErrSeq S err αseq h₀ k - x⟫_ℝ ≤
      ‖projErrSeq S err αseq h₀ k - x‖ ^ 2 - ‖projErrSeq S err αseq h₀ (k + 1) - x‖ ^ 2 +
        (αseq k) ^ 2 * ‖err (k + 1)‖ ^ 2 := by
  let hk := projErrSeq S err αseq h₀ k
  let b := err (k + 1)
  have hproj := norm_metricProj_sub_sq_add_norm_sq_le ⟨x, hx⟩ hScl hSconv (hk - αseq k • b) hx
  have hdrop : ‖Optimization.metricProj S (hk - αseq k • b) - x‖ ^ 2 ≤
      ‖(hk - αseq k • b) - x‖ ^ 2 := by
    linarith [sq_nonneg ‖(hk - αseq k • b) - Optimization.metricProj S (hk - αseq k • b)‖]
  have hexp : ‖(hk - αseq k • b) - x‖ ^ 2 =
      ‖hk - x‖ ^ 2 - 2 * αseq k * ⟪b, hk - x⟫_ℝ + (αseq k) ^ 2 * ‖b‖ ^ 2 := by
    rw [show (hk - αseq k • b) - x = (hk - x) - αseq k • b by abel, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm (hk - x) b, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [projErrSeq_succ]
  change 2 * αseq k * ⟪b, hk - x⟫_ℝ ≤
    ‖hk - x‖ ^ 2 - ‖Optimization.metricProj S (hk - αseq k • b) - x‖ ^ 2 + (αseq k) ^ 2 * ‖b‖ ^ 2
  linarith

end AuxiliaryProjectedSequence

section KorpelevichPathwise

variable {H α Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First stochastic error `b_j^1 = F(x_{j-1}) - Fhat(x_{j-1}, ξ₁ j)` (`\eqref{errors}`). -/
def korErr₁ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) : H :=
  F (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) -
    Fhat (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) (ξ₁ j)

/-- Definitional unfolding of `korErr₁`. -/
theorem korErr₁_def (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ = fun j ↦
      F (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) -
        Fhat (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) (ξ₁ j) := by
  unfold korErr₁; rfl

/-- Application formula for `korErr₁`. -/
@[simp, grind =]
theorem korErr₁_apply (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) :
    korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j =
      F (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) -
        Fhat (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (j - 1)) (ξ₁ j) := by
  unfold korErr₁; rfl

/-- Second stochastic error `b_j^2 = F(u_j) - Fhat(u_j, ξ₂ j)` (`\eqref{errors}`). -/
def korErr₂ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) : H :=
  F (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) -
    Fhat (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) (ξ₂ j)

/-- Definitional unfolding of `korErr₂`. -/
theorem korErr₂_def (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ = fun j ↦
      F (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) -
        Fhat (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) (ξ₂ j) := by
  unfold korErr₂; rfl

/-- Application formula for `korErr₂`. -/
@[simp, grind =]
theorem korErr₂_apply (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) :
    korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j =
      F (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) -
        Fhat (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ j) (ξ₂ j) := by
  unfold korErr₂; rfl

private lemma two_mul_le_two_sq_div_add_half_mul_sq {a b w : ℝ} (hw : 0 < w) :
    2 * a * b ≤ 2 * a ^ 2 / w + (w / 2) * b ^ 2 := by
  have hsq : 0 ≤ (2 * a - w * b) ^ 2 / (2 * w) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : 2 * a ^ 2 / w + (w / 2) * b ^ 2 - 2 * a * b =
      (2 * a - w * b) ^ 2 / (2 * w) := by
    field_simp [hw.ne']; ring
  linarith

/-- **Lemma:** one-step squared-distance relation for Algorithm 1
(`korpelevichU`, `korpelevichV`, `korpelevichX`). -/
theorem lem_Kor1 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ) {F : H → H} (Fhat : H → Ξ → H)
    {L M w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ Y) (k : ℕ) (hα : 0 < αseq k) :
    let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₁ := korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₂ := korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    ‖v (k + 1) - x‖ ^ 2 ≤
      ‖xIt k - x‖ ^ 2 + 2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ +
        2 * αseq k * ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ +
        (2 * (αseq k) ^ 2 / w₁) * (‖b₂ (k + 1)‖ ^ 2 + ‖b₁ (k + 1)‖ ^ 2) +
        2 * M ^ 2 * (αseq k) ^ 2 / w₃ -
        (1 - 2 * L ^ 2 * (αseq k) ^ 2 / w₂) * ‖xIt k - u (k + 1)‖ ^ 2 -
        (1 - (2 * w₁ + w₂ + w₃) / 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 := by
  intro u v xIt b₁ b₂
  have hYne : Y.Nonempty := ⟨x, hx⟩
  have hxk_mem : xIt k ∈ Y :=
    korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ k
  have hu_mem : u (k + 1) ∈ Y :=
    korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ (k + 1)
  have hv_mem : v (k + 1) ∈ Y :=
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ (k + 1)
  let f₁ : H := Fhat (xIt k) (ξ₁ (k + 1))
  let f₂ : H := Fhat (u (k + 1)) (ξ₂ (k + 1))
  have hv_eq : v (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₂) := by
    dsimp [v, f₂, xIt, u]; rw [korpelevichV_succ]
  have hu_eq : u (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₁) := by
    dsimp [u, f₁, xIt]; rw [korpelevichU_succ]
  have hproj_v := norm_metricProj_sub_sq_add_norm_sq_le hYne hYcl hYconv (xIt k - αseq k • f₂) hx
  rw [← hv_eq] at hproj_v
  have hexp1 : ‖(xIt k - αseq k • f₂) - x‖ ^ 2 =
      ‖xIt k - x‖ ^ 2 - 2 * αseq k * ⟪f₂, xIt k - x⟫_ℝ + (αseq k) ^ 2 * ‖f₂‖ ^ 2 := by
    rw [show (xIt k - αseq k • f₂) - x = (xIt k - x) - αseq k • f₂ by abel, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm (xIt k - x) f₂, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hexp2 : ‖(xIt k - αseq k • f₂) - v (k + 1)‖ ^ 2 =
      ‖xIt k - v (k + 1)‖ ^ 2 - 2 * αseq k * ⟪f₂, xIt k - v (k + 1)⟫_ℝ +
        (αseq k) ^ 2 * ‖f₂‖ ^ 2 := by
    rw [show (xIt k - αseq k • f₂) - v (k + 1) = (xIt k - v (k + 1)) - αseq k • f₂ by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xIt k - v (k + 1)) f₂,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_main1 : ‖v (k + 1) - x‖ ^ 2 ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - xIt k‖ ^ 2 + 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ := by
    have hsub_inn : 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ =
        2 * αseq k * ⟪f₂, xIt k - v (k + 1)⟫_ℝ - 2 * αseq k * ⟪f₂, xIt k - x⟫_ℝ := by
      have hid : ⟪f₂, x - v (k + 1)⟫_ℝ = ⟪f₂, xIt k - v (k + 1)⟫_ℝ - ⟪f₂, xIt k - x⟫_ℝ := by
        rw [← inner_sub_right, sub_sub_sub_cancel_left]
      rw [hid]; ring
    rw [norm_sub_rev (v (k + 1)) (xIt k)]
    linarith
  have h_vx_split : ‖v (k + 1) - xIt k‖ ^ 2 =
      ‖v (k + 1) - u (k + 1)‖ ^ 2 + ‖xIt k - u (k + 1)‖ ^ 2 -
        2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    rw [← sub_sub_sub_cancel_right (v (k + 1)) (xIt k) (u (k + 1)),
      norm_sub_sq_real, real_inner_comm (v (k + 1) - u (k + 1)) (xIt k - u (k + 1))]
    ring
  have h_f2_split : 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ =
      2 * αseq k * ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ +
        2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ +
        2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ +
        2 * αseq k * ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
    have hb2_def : b₂ (k + 1) = F (u (k + 1)) - f₂ := rfl
    have h1 : ⟪f₂, x - u (k + 1)⟫_ℝ =
        ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ + ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ := by
      have hneg : u (k + 1) - x = -(x - u (k + 1)) := (neg_sub _ _).symm
      rw [hb2_def, inner_sub_left, hneg]
      simp only [inner_neg_right]
      ring
    have h2 : ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ =
        ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ + ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
      have hneg : v (k + 1) - u (k + 1) = -(u (k + 1) - v (k + 1)) := (neg_sub _ _).symm
      rw [inner_sub_left, hneg]
      simp only [inner_neg_right]
      ring
    have h3 : ⟪f₂, x - v (k + 1)⟫_ℝ =
        ⟪f₂, x - u (k + 1)⟫_ℝ + ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    rw [h3, h1, h2]
    ring
  have h_not_pos : 2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ ≤ 0 := by
    have hin := Optimization.inner_sub_metricProj_le_zero hYne hYcl hYconv
      (xIt k - αseq k • f₁) hv_mem
    rw [← hu_eq] at hin
    linarith
  have h_u_proj_id : 2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ +
      2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ =
      2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    have hneg : u (k + 1) - v (k + 1) = -(v (k + 1) - u (k + 1)) := (neg_sub _ _).symm
    rw [hneg, inner_neg_right, sub_right_comm (xIt k) (αseq k • f₁) (u (k + 1)),
      inner_sub_left (xIt k - u (k + 1)), real_inner_smul_left]
    ring
  have h_err_split : 2 * αseq k * ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ =
      2 * αseq k * ⟪F (xIt k) - F (u (k + 1)), v (k + 1) - u (k + 1)⟫_ℝ +
        2 * αseq k * ⟪b₂ (k + 1), v (k + 1) - u (k + 1)⟫_ℝ -
        2 * αseq k * ⟪b₁ (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    have hb1_def : b₁ (k + 1) = F (xIt k) - f₁ := by simp [b₁, f₁, xIt]
    have hb2_def : b₂ (k + 1) = F (u (k + 1)) - f₂ := rfl
    have heq : f₁ - f₂ = (F (xIt k) - F (u (k + 1))) + b₂ (k + 1) - b₁ (k + 1) := by
      rw [hb1_def, hb2_def]; abel
    rw [heq, inner_sub_left, inner_add_left]
    ring
  let d := v (k + 1) - u (k + 1)
  have h_b2 : 2 * αseq k * ⟪b₂ (k + 1), d⟫_ℝ ≤
      2 * (αseq k) ^ 2 / w₁ * ‖b₂ (k + 1)‖ ^ 2 + (w₁ / 2) * ‖d‖ ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (b₂ (k + 1)) d) (by positivity :
      0 ≤ 2 * αseq k)
    have hy := two_mul_le_two_sq_div_add_half_mul_sq (a := αseq k * ‖b₂ (k + 1)‖) (b := ‖d‖) hw₁
    have halg : 2 * (αseq k * ‖b₂ (k + 1)‖) ^ 2 / w₁ =
        2 * (αseq k) ^ 2 / w₁ * ‖b₂ (k + 1)‖ ^ 2 := by ring
    linarith
  have h_b1 : -(2 * αseq k * ⟪b₁ (k + 1), d⟫_ℝ) ≤
      2 * (αseq k) ^ 2 / w₁ * ‖b₁ (k + 1)‖ ^ 2 + (w₁ / 2) * ‖d‖ ^ 2 := by
    have hcs : -(2 * αseq k * ⟪b₁ (k + 1), d⟫_ℝ) ≤ 2 * (αseq k * ‖b₁ (k + 1)‖) * ‖d‖ := by
      have hneg : -⟪b₁ (k + 1), d⟫_ℝ ≤ ‖b₁ (k + 1)‖ * ‖d‖ := by
        simpa [real_inner_comm] using (abs_le.mp (abs_real_inner_le_norm (b₁ (k + 1)) d)).1 |>
          fun h ↦ by linarith
      have hmul := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2 * αseq k)
      linarith
    have hy := two_mul_le_two_sq_div_add_half_mul_sq (a := αseq k * ‖b₁ (k + 1)‖) (b := ‖d‖) hw₁
    have halg : 2 * (αseq k * ‖b₁ (k + 1)‖) ^ 2 / w₁ =
        2 * (αseq k) ^ 2 / w₁ * ‖b₁ (k + 1)‖ ^ 2 := by ring
    linarith
  have h_Fdiff : 2 * αseq k * ⟪F (xIt k) - F (u (k + 1)), d⟫_ℝ ≤
      2 * L ^ 2 * (αseq k) ^ 2 / w₂ * ‖xIt k - u (k + 1)‖ ^ 2 +
        2 * M ^ 2 * (αseq k) ^ 2 / w₃ + ((w₂ + w₃) / 2) * ‖d‖ ^ 2 := by
    have hcs := real_inner_le_norm (F (xIt k) - F (u (k + 1))) d
    have hgr := mul_le_mul_of_nonneg_right (hgrowth (xIt k) hxk_mem (u (k + 1)) hu_mem)
      (norm_nonneg d)
    have hmul : 2 * αseq k * ⟪F (xIt k) - F (u (k + 1)), d⟫_ℝ ≤
        2 * (αseq k * L * ‖xIt k - u (k + 1)‖) * ‖d‖ + 2 * (αseq k * M) * ‖d‖ := by
      have h1 := mul_le_mul_of_nonneg_left (hcs.trans hgr) (by positivity : 0 ≤ 2 * αseq k)
      linarith
    have hy2 := two_mul_le_two_sq_div_add_half_mul_sq
      (a := αseq k * L * ‖xIt k - u (k + 1)‖) (b := ‖d‖) hw₂
    have hy3 := two_mul_le_two_sq_div_add_half_mul_sq (a := αseq k * M) (b := ‖d‖) hw₃
    have halg2 : 2 * (αseq k * L * ‖xIt k - u (k + 1)‖) ^ 2 / w₂ =
        2 * L ^ 2 * (αseq k) ^ 2 / w₂ * ‖xIt k - u (k + 1)‖ ^ 2 := by ring
    have halg3 : 2 * (αseq k * M) ^ 2 / w₃ = 2 * M ^ 2 * (αseq k) ^ 2 / w₃ := by ring
    linarith
  linarith [h_b2, h_b1, h_Fdiff, h_not_pos]

private lemma kor_step_general {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) {F : H → H} (Fhat : H → Ξ → H)
    {L M w₁ w₂ w₃ w₄ ζ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₃ : 0 < w₃) (hw₄ : 0 < w₄) (hζ : 0 < ζ) (hw_sum : 2 * w₁ + w₂ + w₃ ≤ 2)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) {k : ℕ} (hk : 1 ≤ k)
    (hα : 0 < αseq k) :
    let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₂ := korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₁ := korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 + 2 * M ^ 2 / w₃ +
          (2 / w₁ + 1) * ‖b₂ (k + 1)‖ ^ 2 + (2 / w₁) * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 -
        (1 - w₄ - 2 * L ^ 2 * (αseq k) ^ 2 / w₂) * ‖xIt k - u (k + 1)‖ ^ 2 := by
  intro v u xIt b₂ b₁ h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hxk_mem : xIt k ∈ Y :=
    korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ k
  have hu_mem : u (k + 1) ∈ Y :=
    korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ (k + 1)
  have hvk_mem : v k ∈ Y :=
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ k
  have hkor1 := lem_Kor1 hYcl hYconv g subgradSel d₀ β Fhat hw₁ hw₂ hw₃ hgrowth αseq Nseq
    ξ₁ ξ₂ ω hx₀ hxY k hα
  dsimp only at hkor1
  have hnew := lem_new_seq hScl hSconv b₂ αseq (h₀ := h₀) hx k
  have h_b2_split : 2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ =
      2 * αseq k * ⟪b₂ (k + 1), h k - x⟫_ℝ + 2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ := by
    have hid : ⟪b₂ (k + 1), u (k + 1) - x⟫_ℝ =
        ⟪b₂ (k + 1), h k - x⟫_ℝ + ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ := by
      rw [← inner_add_right, add_comm (h k - x), sub_add_sub_cancel]
    rw [hid]; ring
  have h_mono_bound : 2 * αseq k * ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ ≤
      2 * αseq k * ⟪F x, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ +
        (1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
    have hmon := (GameTheory.isMonotoneOperatorOn_iff.mp hmono) (u (k + 1)) hu_mem x hxY
    have hF_mon : ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ ≤ ⟪F x, x - u (k + 1)⟫_ℝ := by
      rw [inner_sub_left] at hmon
      have hneg1 : x - u (k + 1) = -(u (k + 1) - x) := (neg_sub _ _).symm
      rw [hneg1, inner_neg_right, inner_neg_right]; linarith
    let px := Optimization.metricProj (feasibleSet Y g) (xIt k)
    have hsplit : 2 * αseq k * ⟪F x, x - u (k + 1)⟫_ℝ =
        2 * αseq k * ⟪F x, x - px⟫_ℝ + 2 * αseq k * ⟪F x, px - xIt k⟫_ℝ +
          2 * αseq k * ⟪F x, xIt k - u (k + 1)⟫_ℝ := by
      have hadd : ⟪F x, x - u (k + 1)⟫_ℝ =
          ⟪F x, x - px⟫_ℝ + ⟪F x, px - xIt k⟫_ℝ + ⟪F x, xIt k - u (k + 1)⟫_ℝ := by
        rw [← inner_add_right, ← inner_add_right, sub_add_sub_cancel, sub_add_sub_cancel]
      rw [hadd]; ring
    have hy_ζ : 2 * αseq k * ⟪F x, px - xIt k⟫_ℝ ≤
        (1 / ζ) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 := by
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (F x) (px - xIt k)) (by positivity :
        0 ≤ 2 * αseq k)
      have hassoc : 2 * αseq k * (‖F x‖ * ‖px - xIt k‖) =
          2 * (αseq k * ‖F x‖) * ‖px - xIt k‖ := by ring
      have hy0 : 0 ≤ (αseq k * ‖F x‖ / Real.sqrt ζ - Real.sqrt ζ * ‖px - xIt k‖) ^ 2 :=
        sq_nonneg _
      have hsq_ne : Real.sqrt ζ ≠ 0 := (Real.sqrt_pos.mpr hζ).ne'
      have hy : 2 * (αseq k * ‖F x‖) * ‖px - xIt k‖ ≤
          (1 / ζ) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + ζ * ‖px - xIt k‖ ^ 2 := by
        have hid : (1 / ζ) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + ζ * ‖px - xIt k‖ ^ 2 -
            2 * (αseq k * ‖F x‖) * ‖px - xIt k‖ =
            (αseq k * ‖F x‖ / Real.sqrt ζ - Real.sqrt ζ * ‖px - xIt k‖) ^ 2 := by
          have hsqz : (Real.sqrt ζ) ^ 2 = ζ := Real.sq_sqrt hζ.le
          field_simp [hζ.ne', hsq_ne]
          rw [show Real.sqrt ζ ^ 2 = ζ from hsqz]
          ring
        linarith
      have hdist : ‖px - xIt k‖ ^ 2 = Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 := by
        rw [norm_sub_rev, infDist_sq_eq_norm_sub_metricProj_sq hSne hScl hSconv (xIt k)]
      rw [hdist] at hy
      linarith
    have hy_w4 : 2 * αseq k * ⟪F x, xIt k - u (k + 1)⟫_ℝ ≤
        (1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (F x) (xIt k - u (k + 1)))
        (by positivity : 0 ≤ 2 * αseq k)
      have hassoc : 2 * αseq k * (‖F x‖ * ‖xIt k - u (k + 1)‖) =
          2 * (αseq k * ‖F x‖) * ‖xIt k - u (k + 1)‖ := by ring
      have hy0 : 0 ≤ (αseq k * ‖F x‖ / Real.sqrt w₄ - Real.sqrt w₄ * ‖xIt k - u (k + 1)‖) ^ 2 :=
        sq_nonneg _
      have hsq_ne : Real.sqrt w₄ ≠ 0 := (Real.sqrt_pos.mpr hw₄).ne'
      have hy : 2 * (αseq k * ‖F x‖) * ‖xIt k - u (k + 1)‖ ≤
          (1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
        have hid : (1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + w₄ * ‖xIt k - u (k + 1)‖ ^ 2 -
            2 * (αseq k * ‖F x‖) * ‖xIt k - u (k + 1)‖ =
            (αseq k * ‖F x‖ / Real.sqrt w₄ - Real.sqrt w₄ * ‖xIt k - u (k + 1)‖) ^ 2 := by
          have hsqw : (Real.sqrt w₄) ^ 2 = w₄ := Real.sq_sqrt hw₄.le
          field_simp [hw₄.ne', hsq_ne]
          rw [show Real.sqrt w₄ ^ 2 = w₄ from hsqw]
          ring
        linarith
      linarith
    have hmul_mon := mul_le_mul_of_nonneg_left hF_mon (by positivity : 0 ≤ 2 * αseq k)
    linarith
  have hfeas : ‖xIt k - x‖ ^ 2 ≤ ‖v k - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
      ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hxk_eq : xIt k =
        feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (Nseq k) := by
      dsimp [xIt, v]; conv_lhs => rw [hk_eq, korpelevichX_succ, ← hk_eq]
    rw [hxk_eq]
    exact feasIter_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hvk_mem hx
      (fun i ↦ ω k i) (Nseq k)
  have h_vu_drop : 0 ≤ (1 - (2 * w₁ + w₂ + w₃) / 2) * ‖v (k + 1) - u (k + 1)‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h_inner_flip : 2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      -(2 * αseq k * ⟪F x, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ) := by
    rw [← neg_sub x (Optimization.metricProj (feasibleSet Y g) (xIt k)), inner_neg_right]; ring
  have hdist_u : (1 - w₄ - 2 * L ^ 2 * (αseq k) ^ 2 / w₂) * ‖xIt k - u (k + 1)‖ ^ 2 =
      (1 - 2 * L ^ 2 * (αseq k) ^ 2 / w₂) * ‖xIt k - u (k + 1)‖ ^ 2 -
        w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
    ring
  have halg_err : (2 * (αseq k) ^ 2 / w₁) * (‖b₂ (k + 1)‖ ^ 2 + ‖b₁ (k + 1)‖ ^ 2) +
      2 * M ^ 2 * (αseq k) ^ 2 / w₃ + (αseq k) ^ 2 * ‖b₂ (k + 1)‖ ^ 2 +
      (1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 =
      ((1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 + 2 * M ^ 2 / w₃ +
        (2 / w₁ + 1) * ‖b₂ (k + 1)‖ ^ 2 + (2 / w₁) * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
    ring
  linarith [hkor1, hnew, h_mono_bound, hfeas, h_vu_drop, h_inner_flip, hdist_u, halg_err]

/-- **Lemma:** combined Korpelevich and feasibility one-step inequality for
`1 ≤ k` under the capped step-size condition `0 < α_k ≤ √(1 - w₄) / (√2 L)`. -/
theorem lem_Kor2 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) {F : H → H} (Fhat : H → Ξ → H)
    {L M w₄ ζ : ℝ} (hL : 0 < L) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) {k : ℕ} (hk : 1 ≤ k)
    (hα₀ : 0 < αseq k) (hα_ub : αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) :
    let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₂ := korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₁ := korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 + 6 * M ^ 2 +
          7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
  intro xIt v u b₂ b₁ h
  have hgen := kor_step_general hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat
    (w₁ := 1 / 3) (w₂ := 1) (w₃ := 1 / 3) (w₄ := w₄) (ζ := ζ)
    (by norm_num) (by norm_num) (by norm_num) hw₄₀ hζ (by norm_num)
    hmono hgrowth αseq Nseq ξ₁ ξ₂ ω (h₀ := h₀) hx₀ hx hk hα₀
  dsimp only at hgen
  have hdrop : 0 ≤ (1 - w₄ - 2 * L ^ 2 * (αseq k) ^ 2 / 1) * ‖xIt k - u (k + 1)‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    have hsq_le : (αseq k) ^ 2 ≤ (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ^ 2 :=
      pow_le_pow_left₀ hα₀.le hα_ub 2
    have hsq_eq : (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) ^ 2 = (1 - w₄) / (2 * L ^ 2) := by
      rw [div_pow, Real.sq_sqrt (sub_pos.mpr hw₄₁).le, mul_pow, Real.sq_sqrt (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left (hsq_le.trans_eq hsq_eq) (by positivity : 0 ≤ 2 * L ^ 2)
    have hcancel : 2 * L ^ 2 * ((1 - w₄) / (2 * L ^ 2)) = 1 - w₄ := by
      field_simp [hL.ne']
    linarith
  have hnum : ((1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 + 2 * M ^ 2 / (1 / 3 : ℝ) +
      (2 / (1 / 3 : ℝ) + 1) * ‖b₂ (k + 1)‖ ^ 2 + (2 / (1 / 3 : ℝ)) * ‖b₁ (k + 1)‖ ^ 2) *
        (αseq k) ^ 2 =
      ((1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 + 6 * M ^ 2 +
        7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
    ring
  linarith [hgen, hdrop, hnum]

/-- Parameter-free one-step inequality (`\label{rem_Kor_parameter_free}` core) avoiding the
step-size upper bound by bounding `‖x_k - u_{k+1}‖ ^ 2 ≤ D` (`w₄ = 1`). -/
theorem lem_Kor2_unbounded {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} (Fhat : H → Ξ → H) {L M ζ : ℝ} (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) {k : ℕ} (hk : 1 ≤ k)
    (hα₀ : 0 < αseq k) :
    let h := projErrSeq (feasibleSet Y g)
      (korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀) αseq h₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g)
        (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k) - x⟫_ℝ ≤
      ‖korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k - x‖ ^ 2 -
        ‖korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1) - x‖ ^ 2 +
        ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β
              (korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k)
              (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist
          (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1),
          korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 1) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 2 * L ^ 2 * D +
          7 * ‖korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2 +
          6 * ‖korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2) *
          (αseq k) ^ 2 := by
  intro h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hgen := kor_step_general hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat
    (w₁ := 1 / 3) (w₂ := 1) (w₃ := 1 / 3) (w₄ := 1) (ζ := ζ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hζ (by norm_num)
    hmono hgrowth αseq Nseq ξ₁ ξ₂ ω (h₀ := h₀) hx₀ hx hk hα₀
  dsimp only at hgen
  have hxk_mem := korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ k
  have hu_mem :=
    korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀ (k + 1)
  have hbd_D : ‖korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k -
      korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2 ≤ D :=
    hdiam _ hxk_mem _ hu_mem
  have h_extra : -(1 - 1 - 2 * L ^ 2 * (αseq k) ^ 2 / 1) *
      ‖korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k -
        korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2 ≤
      2 * L ^ 2 * D * (αseq k) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbd_D (by positivity : 0 ≤ 2 * L ^ 2 * (αseq k) ^ 2)
    linarith
  have hnum : ((1 / ζ + 1 / (1 : ℝ)) * ‖F x‖ ^ 2 + 2 * M ^ 2 / (1 / 3 : ℝ) +
      (2 / (1 / 3 : ℝ) + 1) *
        ‖korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2 +
      (2 / (1 / 3 : ℝ)) *
        ‖korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2) *
        (αseq k) ^ 2 + 2 * L ^ 2 * D * (αseq k) ^ 2 =
      ((1 / ζ + 1) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 2 * L ^ 2 * D +
        7 * ‖korErr₂ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2 +
        6 * ‖korErr₁ Y g subgradSel d₀ β F Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1)‖ ^ 2) *
        (αseq k) ^ 2 := by
    ring
  linarith [hgen, h_extra, hnum]

end KorpelevichPathwise

section KorpelevichFiltration

variable {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]

/-- Outer Korpelevich filtration at the start of outer step `k`: `ℱ_0 = m₀`, and
`ℱ_{k+1} = feasFilt (korFiltV k) (ω (k+1)) (Nseq (k+1))`. -/
@[instance_reducible]
def korFiltU (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) : ℕ → MeasurableSpace Ω
  | 0 => m₀
  | k + 1 => feasFilt
      ((korFiltU m₀ ξ₁ ξ₂ ω Nseq k ⊔ mΞ.comap (ξ₁ (k + 1))) ⊔ mΞ.comap (ξ₂ (k + 1)))
      (ω (k + 1)) (Nseq (k + 1))

/-- Mid-step Korpelevich filtration after sampling `ξ₁ (k + 1)`. -/
@[instance_reducible]
def korFiltMid (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) : MeasurableSpace Ω :=
  korFiltU m₀ ξ₁ ξ₂ ω Nseq k ⊔ mΞ.comap (ξ₁ (k + 1))

/-- Post-map Korpelevich filtration after sampling `ξ₁ (k + 1)` and `ξ₂ (k + 1)`. -/
@[instance_reducible]
def korFiltV (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) : MeasurableSpace Ω :=
  korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ⊔ mΞ.comap (ξ₂ (k + 1))

/-- Base value `korFiltU m₀ ξ₁ ξ₂ ω Nseq 0 = m₀`. -/
@[simp, grind =]
theorem korFiltU_zero (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) :
    korFiltU m₀ ξ₁ ξ₂ ω Nseq 0 = m₀ := by
  unfold korFiltU; rfl

/-- Definitional unfolding of `korFiltMid`. -/
theorem korFiltMid_def (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltMid m₀ ξ₁ ξ₂ ω Nseq k = korFiltU m₀ ξ₁ ξ₂ ω Nseq k ⊔ mΞ.comap (ξ₁ (k + 1)) := by
  unfold korFiltMid; rfl

/-- Definitional unfolding of `korFiltV`. -/
theorem korFiltV_def (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltV m₀ ξ₁ ξ₂ ω Nseq k = korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ⊔ mΞ.comap (ξ₂ (k + 1)) := by
  unfold korFiltV korFiltMid; rfl

/-- Recursive step `korFiltU ... (k + 1) = feasFilt (korFiltV ... k) (ω (k + 1)) (Nseq (k + 1))`.
-/
@[simp, grind =]
theorem korFiltU_succ (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltU m₀ ξ₁ ξ₂ ω Nseq (k + 1) =
      feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq k) (ω (k + 1)) (Nseq (k + 1)) := by
  rw [korFiltU.eq_2, korFiltV_def, korFiltMid_def]

/-- `korFiltU k ≤ korFiltMid k`. -/
theorem korFiltU_le_korFiltMid (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltU m₀ ξ₁ ξ₂ ω Nseq k ≤ korFiltMid m₀ ξ₁ ξ₂ ω Nseq k := by
  rw [korFiltMid_def]; exact le_sup_left

/-- `korFiltMid k ≤ korFiltV k`. -/
theorem korFiltMid_le_korFiltV (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ≤ korFiltV m₀ ξ₁ ξ₂ ω Nseq k := by
  rw [korFiltV_def]; exact le_sup_left

/-- `korFiltV k ≤ korFiltU (k + 1)`. -/
theorem korFiltV_le_korFiltU_succ (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    korFiltV m₀ ξ₁ ξ₂ ω Nseq k ≤ korFiltU m₀ ξ₁ ξ₂ ω Nseq (k + 1) := by
  rw [korFiltU_succ]
  simpa [feasFilt_zero] using feasFilt_mono (korFiltV m₀ ξ₁ ξ₂ ω Nseq k) (ω (k + 1))
    (Nat.zero_le (Nseq (k + 1)))

/-- `korFiltU` is monotone in `k`. -/
theorem korFiltU_mono (m₀ : MeasurableSpace Ω) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) : Monotone (korFiltU m₀ ξ₁ ξ₂ ω Nseq) :=
  monotone_nat_of_le_succ fun k ↦
    (korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq k).trans
      ((korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq k).trans
        (korFiltV_le_korFiltU_succ m₀ ξ₁ ξ₂ ω Nseq k))

/-- Each `korFiltU k` is a sub-σ-algebra of `mΩ` whenever `m₀ ≤ mΩ` and samples up to `k` are
measurable. -/
theorem korFiltU_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ₁ ξ₂ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T : ℕ}
    (hξ₁ : ∀ k ∈ Finset.Icc 1 T, Measurable (ξ₁ k))
    (hξ₂ : ∀ k ∈ Finset.Icc 1 T, Measurable (ξ₂ k))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    {k : ℕ} (hk : k ≤ T) :
    korFiltU m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ := by
  induction k with
  | zero => simpa using hm₀
  | succ m ih =>
      rw [korFiltU_succ]
      have hm_le : m ≤ T := Nat.le_of_succ_le hk
      have hm1_mem : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩
      have hV_le : korFiltV m₀ ξ₁ ξ₂ ω Nseq m ≤ mΩ := by
        rw [korFiltV_def, korFiltMid_def]
        exact sup_le (sup_le (ih hm_le) (hξ₁ (m + 1) hm1_mem).comap_le)
          (hξ₂ (m + 1) hm1_mem).comap_le
      exact feasFilt_le hV_le fun j hj1 hjN ↦ hω (m + 1) hm1_mem j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)

/-- `korFiltMid k ≤ mΩ` under measurability up to `k + 1`. -/
theorem korFiltMid_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ₁ ξ₂ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T k : ℕ}
    (hξ₁ : ∀ j ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ j))
    (hξ₂ : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hk : k ≤ T) :
    korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ := by
  rw [korFiltMid_def]
  refine sup_le (korFiltU_le hm₀ (fun j hj ↦ hξ₁ j (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ T)⟩)) hξ₂ hω hk) ?_
  exact (hξ₁ (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk⟩)).comap_le

/-- `korFiltV k ≤ mΩ` under measurability up to `k + 1`. -/
theorem korFiltV_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ₁ ξ₂ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T k : ℕ}
    (hξ₁ : ∀ j ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ j))
    (hξ₂ : ∀ j ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hk : k ≤ T) :
    korFiltV m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ := by
  rw [korFiltV_def]
  refine sup_le (korFiltMid_le hm₀ hξ₁
    (fun j hj ↦ hξ₂ j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ T)⟩)) hω hk) ?_
  exact (hξ₂ (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk⟩)).comap_le

section KorpelevichVectorMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Filtration measurability of `korpelevichX ... k` with respect to `korFiltU ... k`. -/
theorem measurable_korpelevichX_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[korFiltU m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k) := by
  induction k with
  | zero =>
      have heq : (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) 0) = x₀ := by
        ext s; exact korpelevichX_zero _ _ _ _ _ _ _ _ _ _ _ _
      rw [heq, korFiltU_zero]; exact hx₀
  | succ m ih =>
      have hξ₁_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq m] (ξ₁ (m + 1)) := by
        rw [korFiltMid_def]
        exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
      have hxm_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) m) :=
        ih.mono (korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq m) le_rfl
      have hu_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) := by
        have heq : (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) =
            fun s ↦ Optimization.metricProj Y
              (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
                (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) m -
                αseq m • Fhat
                  (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
                    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) m)
                  (ξ₁ (m + 1) s)) := by
          ext s; exact korpelevichU_succ _ _ _ _ _ _ _ _ _ _ _ _ m
        rw [heq]
        exact (Optimization.continuous_metricProj Y).measurable.comp
          (hxm_mid.sub ((hFhat.comp (hxm_mid.prodMk hξ₁_mid)).const_smul (αseq m)))
      have hξ₂_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (ξ₂ (m + 1)) := by
        rw [korFiltV_def]
        exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
      have hxm_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) m) :=
        hxm_mid.mono (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq m) le_rfl
      have hu_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) :=
        hu_mid.mono (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq m) le_rfl
      have hv_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) := by
        have heq : (fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) =
            fun s ↦ Optimization.metricProj Y
              (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
                (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) m -
                αseq m • Fhat
                  (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
                    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1))
                  (ξ₂ (m + 1) s)) := by
          ext s; exact korpelevichV_succ _ _ _ _ _ _ _ _ _ _ _ _ m
        rw [heq]
        exact (Optimization.continuous_metricProj Y).measurable.comp
          (hxm_V.sub ((hFhat.comp (hu_V.prodMk hξ₂_V)).const_smul (αseq m)))
      have heq_x : (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) =
          fun s ↦ feasIter Y g subgradSel d₀ β
            (korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
              (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1))
            (fun i ↦ ω (m + 1) i s) (Nseq (m + 1)) := by
        ext s; exact korpelevichX_succ _ _ _ _ _ _ _ _ _ _ _ _ m
      rw [heq_x, korFiltU_succ]
      exact measurable_feasIter_filt d₀ β hg hsel hv_V (ω (m + 1)) (Nseq (m + 1))

/-- Measurability of `u (k + 1)` with respect to `korFiltMid m₀ ξ₁ ξ₂ ω Nseq k`. -/
theorem measurable_korpelevichU_succ_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) := by
  have hξ₁_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq k] (ξ₁ (k + 1)) := by
    rw [korFiltMid_def]
    exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
  have hxk_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k) :=
    (measurable_korpelevichX_filt d₀ β hg hsel hFhat αseq Nseq ξ₁ ξ₂ ω hx₀ k).mono
      (korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq k) le_rfl
  have heq : (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) =
      fun s ↦ Optimization.metricProj Y
        (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k -
          αseq k • Fhat
            (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
              (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k)
            (ξ₁ (k + 1) s)) := by
    ext s; exact korpelevichU_succ _ _ _ _ _ _ _ _ _ _ _ _ k
  rw [heq]
  exact (Optimization.continuous_metricProj Y).measurable.comp
    (hxk_mid.sub ((hFhat.comp (hxk_mid.prodMk hξ₁_mid)).const_smul (αseq k)))

/-- Measurability of `v (k + 1)` with respect to `korFiltV m₀ ξ₁ ξ₂ ω Nseq k`. -/
theorem measurable_korpelevichV_succ_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) := by
  have hξ₂_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq k] (ξ₂ (k + 1)) := by
    rw [korFiltV_def]
    exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
  have hxk_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k) :=
    (measurable_korpelevichX_filt d₀ β hg hsel hFhat αseq Nseq ξ₁ ξ₂ ω hx₀ k).mono
      ((korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq k).trans
        (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq k)) le_rfl
  have hu_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq k]
      (fun s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) :=
    (measurable_korpelevichU_succ_filt d₀ β hg hsel hFhat αseq Nseq ξ₁ ξ₂ ω hx₀ k).mono
      (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq k) le_rfl
  have heq : (fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) =
      fun s ↦ Optimization.metricProj Y
        (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k -
          αseq k • Fhat
            (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
              (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1))
            (ξ₂ (k + 1) s)) := by
    ext s; exact korpelevichV_succ _ _ _ _ _ _ _ _ _ _ _ _ k
  rw [heq]
  exact (Optimization.continuous_metricProj Y).measurable.comp
    (hxk_V.sub ((hFhat.comp (hu_V.prodMk hξ₂_V)).const_smul (αseq k)))

/-- Filtration measurability of `projErrSeq` driven by `korFiltV`-measurable errors `err (k + 1)`.
-/
theorem measurable_projErrSeq_kor {m₀ : MeasurableSpace Ω} (S : Set H)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ)
    {err : ℕ → Ω → H} (herr : ∀ k : ℕ, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq k] (err (k + 1)))
    (αseq : ℕ → ℝ) (h₀ : H) (k : ℕ) :
    Measurable[korFiltU m₀ ξ₁ ξ₂ ω Nseq k] (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ k) := by
  induction k with
  | zero =>
      have heq : (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ 0) = fun _ ↦ h₀ := by
        ext s; exact projErrSeq_zero _ _ _ _
      rw [heq]; exact measurable_const
  | succ m ih =>
      have hm_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ m) :=
        ih.mono ((korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq m).trans
          (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq m)) le_rfl
      have hsucc : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m]
          (fun s ↦ Optimization.metricProj S
            (projErrSeq S (fun j ↦ err j s) αseq h₀ m - αseq m • err (m + 1) s)) :=
        (Optimization.continuous_metricProj S).measurable.comp
          (hm_V.sub ((herr m).const_smul (αseq m)))
      have heq : (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ (m + 1)) =
          fun s ↦ Optimization.metricProj S
            (projErrSeq S (fun j ↦ err j s) αseq h₀ m - αseq m • err (m + 1) s) := by
        ext s; exact projErrSeq_succ _ _ _ _ m
      rw [heq]
      exact hsucc.mono (korFiltV_le_korFiltU_succ m₀ ξ₁ ξ₂ ω Nseq m) le_rfl

end KorpelevichVectorMeasurability

end KorpelevichFiltration

section KorpelevichExpectation

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- General weighted expected modified dual-gap bound for Algorithm 1 (`korpelevichX`) given a
pathwise weighted summed inequality `hpath_sum`. -/
theorem kor_expectation_weighted {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    {initBound C_B C_extra : ℝ} (hCB : 0 ≤ C_B)
    (hpath_sum : ∀ s : Ω, ∀ x ∈ feasibleSet Y g,
      let u := fun k ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt := fun k ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b₁ : ℕ → H := fun j ↦ F (xIt (j - 1)) - Fhat (xIt (j - 1)) (ξ₁ j s)
      let b₂ : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ₂ j s)
      let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
        initBound - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (β * (2 - β) / (c * M_g ^ 2) / (1 - β * (2 - β) / (c * M_g ^ 2))) *
            ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
            (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2)) :
    let B : ℝ := boundedOpConst F L M D xref
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F
        (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro B xIt
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hB : 0 ≤ B := boundedOpConst_nonneg F hL hM D xref
  have hF_bd_Y : ∀ x ∈ Y, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth hx
  have hF_bd_S : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    hF_bd_Y x (feasibleSet_subset_base Y g hx)
  have hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let uIt : ℕ → Ω → H := fun k s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let vIt : ℕ → Ω → H := fun k s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let b₁ : ℕ → Ω → H := fun j s ↦ F (xIt (j - 1) s) - Fhat (xIt (j - 1) s) (ξ₁ j s)
  let b₂ : ℕ → Ω → H := fun j s ↦ F (uIt j s) - Fhat (uIt j s) (ξ₂ j s)
  let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b₂ j s) αseq h₀ k
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun k ↦ xIt k s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)
  have hξ₁_T : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j) := fun j hj ↦
    hξ₁_meas j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ T)⟩)
  have hξ₂_T : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j) := fun j hj ↦
    hξ₂_meas j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ T)⟩)
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_korpelevichX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω
      hx₀_meas k).mono
      (korFiltU_le hm₀ hξ₁_T hξ₂_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
  have hxHat_meas : Measurable xHat := measurable_weightedAvg T γ hx_meas
  have hxTil_meas : Measurable xTil := measurable_projectedWeightedAvg (feasibleSet Y g) T γ hx_meas
  have hxHat_mem : ∀ s, xHat s ∈ Y := fun s ↦
    weightedAvg_mem_of_convex hYconv hγ_nonneg hγ_sum_pos fun k hk ↦ hx_mem k hk s
  have hxTil_mem : ∀ s, xTil s ∈ feasibleSet Y g := fun s ↦
    projectedWeightedAvg_mem ⟨xStar, hxStar⟩ hScl hSconv (fun k ↦ xIt k s) hγ_nonneg hγ_sum_pos
  have hint_dg := integrable_dualGap (P := P) ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
    hF_bd_S hxTil_meas (ae_of_all P fun s ↦ feasibleSet_subset_base Y g (hxTil_mem s))
  have hb₂_V : ∀ m : ℕ, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (b₂ (m + 1)) := fun m ↦ by
    have hu_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (uIt (m + 1)) :=
      (measurable_korpelevichU_succ_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω
        hx₀_meas m).mono (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq m) le_rfl
    have hξ₂_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (ξ₂ (m + 1)) := by
      rw [korFiltV_def]
      exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    exact (hF_meas.comp hu_V).sub (hFhat_meas.comp (hu_V.prodMk hξ₂_V))
  have hinner_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ) P ∧
        ∫ s, ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hm_le : korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ :=
      korFiltMid_le hm₀ hξ₁_meas hξ₂_T hω_meas hk_le
    have hu_mid := measurable_korpelevichU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ₁ ξ₂ ω hx₀_meas k
    have hh_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq k] (hIt k) :=
      (measurable_projErrSeq_kor (feasibleSet Y g) ξ₁ ξ₂ ω Nseq hb₂_V αseq h₀ k).mono
        (korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq k) le_rfl
    have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
      korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) (k + 1)
    have hW_bd : ∀ s, ‖uIt (k + 1) s - hIt k s‖ ≤ Real.sqrt D := fun s ↦
      norm_sub_le_sqrt_diam hdiam (hu_mem s)
        (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ k))
    have hind := hξ₂_indep (k + 1) hk1_mem
    simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_integrable_and_integral_eq_zero hm_le hYcl.measurableSet hF_meas
      hFhat_meas hu_mid (hu_mid.sub hh_mid) hu_mem hW_bd (hξ₂_meas (k + 1) hk1_mem) hind
      (hFhat_int₂ (k + 1) hk1_mem) (hunbiased₂ (k + 1) hk1_mem)
      (hvarInt₂ (k + 1) hk1_mem) (hvar₂ (k + 1) hk1_mem)
  have hb₁_sq : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ‖b₁ (k + 1) s‖ ^ 2) P ∧ ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P ≤ σ ^ 2 :=
    fun k hk ↦ by
      have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
      have hm_le : korFiltU m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ := korFiltU_le hm₀ hξ₁_T hξ₂_T hω_meas hk_le
      have hxk_filt := measurable_korpelevichX_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
        αseq Nseq ξ₁ ξ₂ ω hx₀_meas k
      have hxk_mem : ∀ s, xIt k s ∈ Y := fun s ↦
        korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
      have hind := hξ₁_indep (k + 1) hk1_mem
      simp only [Nat.add_sub_cancel] at hind
      have hres := stochError_sq_integrable_and_integral_le hm_le hYcl.measurableSet hF_meas
        hFhat_meas hxk_filt hxk_mem (hξ₁_meas (k + 1) hk1_mem) hind
        (hvarInt₁ (k + 1) hk1_mem) (hvar₁ (k + 1) hk1_mem)
      simpa [b₁, Nat.add_sub_cancel] using hres
  have hb₂_sq : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ‖b₂ (k + 1) s‖ ^ 2) P ∧ ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P ≤ σ ^ 2 :=
    fun k hk ↦ by
      have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
      have hm_le : korFiltMid m₀ ξ₁ ξ₂ ω Nseq k ≤ mΩ :=
        korFiltMid_le hm₀ hξ₁_meas hξ₂_T hω_meas hk_le
      have hu_mid := measurable_korpelevichU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
        αseq Nseq ξ₁ ξ₂ ω hx₀_meas k
      have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
        korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) (k + 1)
      have hind := hξ₂_indep (k + 1) hk1_mem
      simp only [Nat.add_sub_cancel] at hind
      have hres := stochError_sq_integrable_and_integral_le hm_le hYcl.measurableSet hF_meas
        hFhat_meas hu_mid hu_mem (hξ₂_meas (k + 1) hk1_mem) hind
        (hvarInt₂ (k + 1) hk1_mem) (hvar₂ (k + 1) hk1_mem)
      simpa only [b₂] using hres
  let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
  let ζ : ℝ := q / (1 - q)
  let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
    ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
      (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
  let distTerm : ℕ → Ω → ℝ := fun k s ↦
    (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
  let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
  let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
    (C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2)
  have h_feas_int : ∀ k ∈ Finset.Icc 1 T, Integrable (feasTerm k) P := fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    have hk_eq : k = (k - 1) + 1 := by omega
    have hm_le : korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1) ≤ mΩ :=
      korFiltV_le hm₀ hξ₁_meas hξ₂_meas hω_meas (by omega)
    have hv_filt : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] (vIt k) := by
      have hv1 := measurable_korpelevichV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω hx₀_meas (k - 1)
      have heq : vIt k = fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) ((k - 1) + 1) := by
        ext s; dsimp [vIt]; rw [← hk_eq]
      rwa [heq]
    have hv_mem : ∀ s, vIt k s ∈ Y := fun s ↦
      korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
    have hi_int : ∀ i ∈ Finset.Icc 1 (Nseq k), Integrable (fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2) P :=
      fun i hi ↦ by
        have hz_meas : Measurable (fun s ↦
            feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1)) :=
          measurable_feasIter hm_le d₀ β hg_meas hsel_meas hv_filt
            fun j hj1 hji ↦ hω_meas k hk j (Finset.mem_Icc.mpr ⟨hj1,
              hji.trans ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)⟩)
        have hz_mem : ∀ s,
            feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1) ∈ Y := fun s ↦
          feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun i ↦ ω k i s) (i - 1)
        exact integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩
          (hω_meas k hk i hi) hz_meas (ae_of_all P hz_mem)
    exact (MeasureTheory.integrable_finsetSum (Finset.Icc 1 (Nseq k)) hi_int).const_mul _
  have h_dist_int : ∀ k ∈ Finset.Icc 1 T, Integrable (distTerm k) P := fun k hk ↦
    (integrable_infDist_sq_of_mem ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
      (hx_meas k hk) (ae_of_all P (hx_mem k hk))).const_mul _
  have h_inn_int : ∀ k ∈ Finset.Icc 1 T, Integrable (innTerm k) P := fun k hk ↦
    (hinner_zero k hk).1.const_mul _
  have h_err_int : ∀ k ∈ Finset.Icc 1 T, Integrable (errTerm k) P := fun k hk ↦ by
    have h1 : Integrable (fun _ : Ω ↦ C_B * B ^ 2 + 6 * M ^ 2 + C_extra) P := integrable_const _
    have h2 : Integrable (fun s ↦ 7 * ‖b₂ (k + 1) s‖ ^ 2) P := (hb₂_sq k hk).1.const_mul 7
    have h3 : Integrable (fun s ↦ 6 * ‖b₁ (k + 1) s‖ ^ 2) P := (hb₁_sq k hk).1.const_mul 6
    have h12 : Integrable (fun s ↦
        C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1) s‖ ^ 2) P := h1.add h2
    have h123 : Integrable (fun s ↦
        C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1) s‖ ^ 2 +
          6 * ‖b₁ (k + 1) s‖ ^ 2) P := h12.add h3
    exact h123.const_mul (γ k * αseq k)
  have h_sum_feas_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, feasTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_feas_int
  have h_sum_dist_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, distTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_dist_int
  have h_sum_inn_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, innTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_inn_int
  have h_sum_err_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, errTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_err_int
  have hpath_dg : ∀ s : Ω,
      (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * dualGap (feasibleSet Y g) F (xTil s) ≤
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) := fun s ↦ by
    have hle_all : ∀ x ∈ feasibleSet Y g,
        ⟪F x, xTil s - x⟫_ℝ ≤
          (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
            (∑ k ∈ Finset.Icc 1 T, errTerm k s)) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
      fun x hx ↦ by
        rw [le_div_iff₀ (by positivity)]
        have hp := hpath_sum s x hx
        have hF_sq : ‖F x‖ ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hF_bd_S x hx) 2
        have hsum_le :
            ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
                (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
                  7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) ≤
              ∑ k ∈ Finset.Icc 1 T, errTerm k s := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hcoeff_nn : 0 ≤ γ k * αseq k := mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          have hcb_le := mul_le_mul_of_nonneg_left hF_sq hCB
          linarith
        have hp' : 2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪F x, xTil s - x⟫_ℝ ≤
            initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
              ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
              2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
              ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
                (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
                  7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) := by
          simpa [feasTerm, distTerm, innTerm, b₁, b₂, uIt, xIt, hIt, vIt, xTil, q, ζ] using hp
        have hmul_comm : ⟪F x, xTil s - x⟫_ℝ * (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
            2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪F x, xTil s - x⟫_ℝ := by ring
        linarith
    have hdg := dualGap_le_of_forall ⟨xStar, hxStar⟩ hle_all
    exact (mul_le_mul_of_nonneg_left hdg (by positivity :
      0 ≤ 2 * ∑ k ∈ Finset.Icc 1 T, γ k)).trans_eq (by
      rw [mul_div_cancel₀ _ (by positivity)])
  have hint_rhs : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
        (∑ k ∈ Finset.Icc 1 T, errTerm k s)) P :=
    ((((integrable_const initBound).sub (h_sum_feas_int.const_mul _)).add
      (h_sum_dist_int.const_mul _)).add (h_sum_inn_int.const_mul _)).add h_sum_err_int
  have hint_main := integral_mono (hint_dg.const_mul (2 * ∑ k ∈ Finset.Icc 1 T, γ k)) hint_rhs
    hpath_dg
  have h_inn_eval : ∫ s, 2 * ∑ k ∈ Finset.Icc 1 T, innTerm k s ∂P = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ h_inn_int]
    have hterm0 : ∀ k ∈ Finset.Icc 1 T, ∫ s, innTerm k s ∂P = 0 := fun k hk ↦ by
      change ∫ s, γ k * ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0
      rw [integral_const_mul, (hinner_zero k hk).2, mul_zero]
    rw [Finset.sum_eq_zero hterm0, mul_zero]
  have h_err_eval : ∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P ≤
      (C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k := by
    rw [MeasureTheory.integral_finsetSum _ h_err_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcoeff_nn : 0 ≤ γ k * αseq k := mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le
    have heq : ∫ s, errTerm k s ∂P =
        (γ k * αseq k) * ((C_B * B ^ 2 + 6 * M ^ 2 + C_extra) +
          7 * ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P + 6 * ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P) := by
      have h1 : Integrable (fun _ : Ω ↦ C_B * B ^ 2 + 6 * M ^ 2 + C_extra) P := integrable_const _
      have h2 : Integrable (fun s ↦ 7 * ‖b₂ (k + 1) s‖ ^ 2) P := (hb₂_sq k hk).1.const_mul 7
      have h3 : Integrable (fun s ↦ 6 * ‖b₁ (k + 1) s‖ ^ 2) P := (hb₁_sq k hk).1.const_mul 6
      have h12 : Integrable (fun s ↦
          C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1) s‖ ^ 2) P := h1.add h2
      change ∫ s, (γ k * αseq k) * (C_B * B ^ 2 + 6 * M ^ 2 + C_extra +
        7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) ∂P = _
      rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2, integral_const,
        integral_const_mul, integral_const_mul]
      simp
    rw [heq]
    have hle_inner : (C_B * B ^ 2 + 6 * M ^ 2 + C_extra) +
        7 * ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P + 6 * ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P ≤
        C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2 := by
      linarith [(hb₂_sq k hk).2, (hb₁_sq k hk).2]
    exact (mul_le_mul_of_nonneg_left hle_inner hcoeff_nn).trans_eq (by ring)
  have h_feas_cancel :
      ζ * ∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P -
        (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P ≤ 0 := by
    rw [MeasureTheory.integral_finsetSum _ h_dist_int,
      MeasureTheory.integral_finsetSum _ h_feas_int,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun k hk ↦ ?_
    have hk_b := Finset.mem_Icc.mp hk
    have hk_eq : k = (k - 1) + 1 := by omega
    have hm_le : korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1) ≤ mΩ :=
      korFiltV_le hm₀ hξ₁_meas hξ₂_meas hω_meas (by omega)
    have hv_filt : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] (vIt k) := by
      have hv1 := measurable_korpelevichV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω hx₀_meas (k - 1)
      have heq : vIt k = fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) ((k - 1) + 1) := by
        ext s; dsimp [vIt]; rw [← hk_eq]
      rwa [heq]
    have hv_mem : ∀ s, vIt k s ∈ Y := fun s ↦
      korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
    have hce := thm_inf_updates_condExp_sum (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
      hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hm_le hv_filt hv_mem (hω_meas k hk)
      (hω_indep k hk) hc_pos hq_lt (hc_reg k hk)
    have hxIt_pt : ∀ s, feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (Nseq k) =
        xIt k s := fun s ↦ by
      dsimp [xIt, vIt]
      conv_rhs => rw [hk_eq, korpelevichX_succ, ← hk_eq]
    dsimp only at hce
    simp_rw [hxIt_pt] at hce
    have hceL : Integrable (fun s ↦
        ((1 - β * (2 - β) / (c * M_g ^ 2))⁻¹ ^ Nseq k - 1) *
          P[fun s ↦ Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 |
            korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s) P :=
      integrable_condExp.const_mul _
    have hceR : Integrable (fun s ↦
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          P[fun s ↦ (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s)
            (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
            korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s) P :=
      (MeasureTheory.integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _
    have hce_pt : (fun s ↦
        ((1 - β * (2 - β) / (c * M_g ^ 2))⁻¹ ^ Nseq k - 1) *
          P[fun s ↦ Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 |
            korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s) ≤ᵐ[P] fun s ↦
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          P[fun s ↦ (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s)
            (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
            korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s :=
      hce.mono fun s hs ↦ by simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hs
    have hint_ce := integral_mono_ae hceL hceR hce_pt
    rw [integral_const_mul, integral_const_mul, integral_condExp hm_le,
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ integrable_condExp)] at hint_ce
    have hsum_ce : ∑ i ∈ Finset.Icc 1 (Nseq k), ∫ s,
        P[fun s ↦ (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
          korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s ∂P =
        ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P := by
      have hi_int : ∀ i ∈ Finset.Icc 1 (Nseq k), Integrable (fun s ↦ (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2) P :=
        fun i hi ↦ by
          have hz_meas : Measurable (fun s ↦
              feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1)) :=
            measurable_feasIter hm_le d₀ β hg_meas hsel_meas hv_filt
              fun j hj1 hji ↦ hω_meas k hk j (Finset.mem_Icc.mpr ⟨hj1,
                hji.trans ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)⟩)
          have hz_mem : ∀ s,
              feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1) ∈ Y := fun s ↦
            feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω k j s) (i - 1)
          exact integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩
            (hω_meas k hk i hi) hz_meas (ae_of_all P hz_mem)
      rw [MeasureTheory.integral_finsetSum _ hi_int]
      exact Finset.sum_congr rfl fun i _ ↦ integral_condExp hm_le
    rw [hsum_ce] at hint_ce
    have hq_pos : 0 < q :=
      div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    have hinv_gt1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ h1q_pos).mpr (by linarith)
    have hζ_le : ζ ≤ (1 - q)⁻¹ ^ Nseq k - 1 := by
      have hpow : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ Nseq k :=
        le_self_pow₀ hinv_gt1 (Nat.one_le_iff_ne_zero.mp (hN_pos k hk))
      have hζ_eq : ζ = (1 - q)⁻¹ - 1 := by
        dsimp [ζ]; field_simp [h1q_pos.ne']; ring
      linarith
    have hdist_nn : 0 ≤ ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb : ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P ≤
        (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
      (mul_le_mul_of_nonneg_right hζ_le hdist_nn).trans (by simpa [smul_eq_mul] using hint_ce)
    have hratio_nn : 0 ≤ γ k / αseq k := div_nonneg (hγ_pos k hk).le (hα_pos k hk).le
    have hmul := mul_le_mul_of_nonneg_left hcomb hratio_nn
    have hd_eq : ∫ s, distTerm k s ∂P =
        (γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
      integral_const_mul _ _
    have hf_eq : ∫ s, feasTerm k s ∂P =
        (γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
      integral_const_mul _ _
    have hd_alg : ζ * ∫ s, distTerm k s ∂P =
        (γ k / αseq k) * (ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) := by
      rw [hd_eq]; ring
    have hf_alg : (β * (2 - β) / M_g ^ 2) * ∫ s, feasTerm k s ∂P =
        (γ k / αseq k) * ((β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i s)
            (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P) := by
      rw [hf_eq]; ring
    linarith [hmul, hd_alg, hf_alg]
  have hrhs_split :
      ∫ s, initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P =
        initBound - (β * (2 - β) / M_g ^ 2) * (∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P) +
          ζ * (∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P) +
          (∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
          (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P) := by
    have h0 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s)) P :=
      (integrable_const initBound).sub (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2))
    have h1 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s)) P :=
      h0.add (h_sum_dist_int.const_mul ζ)
    have h2 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s)) P :=
      h1.add (h_sum_inn_int.const_mul 2)
    calc ∫ s, initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
            (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P
        = ∫ s, (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s)) ∂P +
            ∫ s, (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P :=
          integral_add h2 h_sum_err_int
      _ = (∫ s, (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s)) ∂P +
            ∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
            ∫ s, (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P := by
          rw [integral_add h1 (h_sum_inn_int.const_mul 2)]
      _ = ((∫ s, (initBound - (β * (2 - β) / M_g ^ 2) *
              (∑ k ∈ Finset.Icc 1 T, feasTerm k s)) ∂P +
            ∫ s, ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) ∂P) +
            ∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
            ∫ s, (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P := by
          rw [integral_add h0 (h_sum_dist_int.const_mul ζ)]
      _ = ((∫ _s : Ω, initBound ∂P -
              ∫ s, (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) ∂P) +
            ∫ s, ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) ∂P) +
            ∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P +
            ∫ s, (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P := by
          rw [integral_sub (integrable_const initBound)
            (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2))]
      _ = initBound - (β * (2 - β) / M_g ^ 2) * (∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P) +
            ζ * (∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P) +
            (∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
            (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P) := by
          rw [integral_const, integral_const_mul, integral_const_mul]
          simp
  rw [integral_const_mul, hrhs_split, h_inn_eval] at hint_main
  have hdg_bound : (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound + (C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) *
        ∑ k ∈ Finset.Icc 1 T, γ k * αseq k := by
    linarith [hint_main, h_feas_cancel, h_err_eval]
  have hdg_div : ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hsplit := integral_modDualGap_le_add_infeasTerm (P := P) ⟨xStar, hxStar⟩
    (feasibleSet_subset_base Y g) hdiam hF_bd_S hxHat_meas hxTil_meas
    (ae_of_all P hxHat_mem) (ae_of_all P hxTil_mem)
  change ∫ s, modDualGap (feasibleSet Y g) F (xHat s) ∂P ≤
    ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P +
      ∫ s, infeasTerm (feasibleSet Y g) F (xHat s) (xTil s) ∂P at hsplit
  linarith

end KorpelevichExpectation

end

end Papers.arxiv_2509_12613
