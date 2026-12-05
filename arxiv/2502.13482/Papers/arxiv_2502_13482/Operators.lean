/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive

import Mathlib.Tactic.Positivity

/-!
# Smoothed Normalization, Clipping, and Single-Node EF21 Dynamics

Formalizes the smoothed normalization and clipping operators (`arXiv:2502.13482v1`, Section 3.3,
Table 1, and Appendices B–D) on real inner product spaces, together with single-node EF21
recurrences and the scalar contraction bounds driving both the repaired Lemma 2 and the
strengthened invariant of Theorems 1 and 2.

## Main declarations

* `Papers.arxiv_2502_13482.smoothedNorm`: smoothed normalization operator
  $\mathrm{Norm}_\alpha(g) := (\alpha + \|g\|)^{-1} g$ (Eq. `\label{eqn:normalize}`).
* `Papers.arxiv_2502_13482.gradientClip`: gradient clipping operator
  $\mathrm{Clip}_\tau(g) := \min(1, \tau / \|g\|) g$ (Eq. `\label{eq:clipping}`).
* `Papers.arxiv_2502_13482.norm_smoothedNorm_le_one`,
  `Papers.arxiv_2502_13482.norm_sub_smul_smoothedNorm_sq`: Lemma 1
  (`\label{lemma:prop_norm_vr2}`, Eqs. `\label{eq:norm_1}`).
* `Papers.arxiv_2502_13482.norm_sub_gradientClip_sq`,
  `Papers.arxiv_2502_13482.isDetContractiveCompressor_iff_sq`,
  `not_isDetContractiveCompressor_gradientClip`: Table 1 properties and separation between
  clipping and
  contractive compression.
* `Papers.arxiv_2502_13482.ef21MemoryIter`,
  `Papers.arxiv_2502_13482.norm_ef21MemoryIter_clip_sub_le`,
  `Papers.arxiv_2502_13482.norm_sub_ef21MemoryIter_smoothedNorm_sq_eq`,
  `Papers.arxiv_2502_13482.tendsto_ef21MemoryIter_smoothedNorm`: Appendix C comparison of
  single-node EF21 with clipping vs smoothed normalization.
* `Papers.arxiv_2502_13482.norm_sub_smul_smoothedNorm_le_of_le`,
  `Papers.arxiv_2502_13482.norm_sub_smul_smoothedNorm_le_of_strengthened`: vector contraction
  bounds for Lemma 2 ($\beta \le \alpha$) and the strengthened invariant
  ($\beta / (\alpha + R) < 1$).

## Source correspondence

* Eq. `\label{eq:clipping}`: `gradientClip`.
* Eq. `\label{eqn:normalize}`: `smoothedNorm`.
* Lemma 1 (`\label{lemma:prop_norm_vr2}`, Eqs. `\label{eq:norm_1}`,
  Appendix B): `norm_smoothedNorm_le_one`, `norm_sub_smul_smoothedNorm_sq`.
* Table 1: `isDetContractiveCompressor_iff_sq`,
  `norm_sub_gradientClip_sq`, `norm_sub_smoothedNorm_sq`,
  `not_isDetContractiveCompressor_gradientClip`.
* Appendix C: `ef21MemoryIter`, `norm_ef21MemoryIter_clip_sub_le`,
  `ef21MemoryIter_clip_eq_of_le`, `norm_sub_ef21MemoryIter_smoothedNorm_sq_eq`,
  `tendsto_ef21MemoryIter_smoothedNorm`.

## Formalization Notes

* Appendix C (`main.tex:672`) omits the stepsize $\beta$ in the display for $g^{k+1}$ while using
  $\beta$ in `main.tex:685`; `ef21MemoryIter` includes $\beta$ explicitly (specializing to
  $\beta = 1$ for clipping).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_13482

/-! ### Smoothed normalization and clipping operators -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smoothed normalization operator** (`\label{eqn:normalize}`, Eq. (6)):
$\mathrm{Norm}_\alpha(g) = (\alpha + \|g\|)^{-1} g$, defaulting to $0$ when $\alpha = 0$ and
$g = 0$. -/
noncomputable def smoothedNorm (α : ℝ) (g : E) : E := (α + ‖g‖)⁻¹ • g

/-- Unfolding formula for `smoothedNorm`. -/
lemma smoothedNorm_def (α : ℝ) (g : E) :
    smoothedNorm α g = (α + ‖g‖)⁻¹ • g := rfl

@[simp]
lemma smoothedNorm_zero (α : ℝ) : smoothedNorm α (0 : E) = 0 := by
  simp [smoothedNorm_def]

/-- **Eq. (7)**: for $\alpha \ge 0$ and $g \in E$,
$\|\mathrm{Norm}_\alpha(g)\| \le 1$. -/
theorem norm_smoothedNorm_le_one {α : ℝ} (hα : 0 ≤ α) (g : E) :
    ‖smoothedNorm α g‖ ≤ 1 := by
  rw [smoothedNorm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < α + ‖g‖ := by positivity
    rw [inv_mul_le_one₀ hpos]
    linarith

/-- **Gradient clipping operator** (`\label{eq:clipping}`, Eq. (5)):
$\mathrm{Clip}_\tau(g) = \min(1, \tau / \|g\|) g$, defaulting to $0$ at $g = 0$. -/
noncomputable def gradientClip (τ : ℝ) (g : E) : E := min 1 (τ / ‖g‖) • g

/-- Unfolding formula for `gradientClip`. -/
lemma gradientClip_def (τ : ℝ) (g : E) :
    gradientClip τ g = min 1 (τ / ‖g‖) • g := rfl

@[simp]
lemma gradientClip_zero (τ : ℝ) : gradientClip τ (0 : E) = 0 := by
  simp [gradientClip_def]

/-- For $\tau \ge 0$, clipped vectors satisfy $\|\mathrm{Clip}_\tau(g)\| \le \tau$. -/
theorem norm_gradientClip_le {τ : ℝ} (hτ : 0 ≤ τ) (g : E) :
    ‖gradientClip τ g‖ ≤ τ := by
  by_cases hg : g = 0
  · simp [hg, hτ]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg
    have hc : 0 ≤ min 1 (τ / ‖g‖) := le_min zero_le_one (div_nonneg hτ hgn.le)
    rw [gradientClip_def, norm_smul, Real.norm_of_nonneg hc]
    calc min 1 (τ / ‖g‖) * ‖g‖
        ≤ (τ / ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hgn.le
      _ = τ := div_mul_cancel₀ τ hgn.ne'

/-- Clipping acts as the identity whenever $\|g\| \le \tau$. -/
theorem gradientClip_eq_self_of_norm_le {τ : ℝ} {g : E} (hg : ‖g‖ ≤ τ) :
    gradientClip τ g = g := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
    have h1 : 1 ≤ τ / ‖g‖ := (one_le_div hgn).2 hg
    rw [gradientClip_def, min_eq_left h1, one_smul]

/-- **Table 1 (`\label{tab:clipping_normalization}`, clipping row)**: for $\tau \ge 0$,
$\|\mathrm{Clip}_\tau(g) - g\|^2 = \max(0, \|g\| - \tau)^2$. -/
theorem norm_sub_gradientClip_sq {τ : ℝ} (hτ : 0 ≤ τ) (g : E) :
    ‖gradientClip τ g - g‖ ^ 2 = (max 0 (‖g‖ - τ)) ^ 2 := by
  by_cases hg : ‖g‖ ≤ τ
  · rw [gradientClip_eq_self_of_norm_le hg, sub_self, norm_zero, max_eq_left (by linarith)]
  · push Not at hg
    have hgn : 0 < ‖g‖ := lt_of_le_of_lt hτ hg
    have hlt : τ / ‖g‖ < 1 := (div_lt_one hgn).2 hg
    have hsub : gradientClip τ g - g = (τ / ‖g‖ - 1) • g := by
      rw [gradientClip_def, min_eq_right hlt.le, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonpos (by linarith), max_eq_right (by linarith)]
    have halg : -(τ / ‖g‖ - 1) * ‖g‖ = ‖g‖ - τ := by
      field_simp [hgn.ne']
      ring
    rw [halg]

/-- Norm error bound for gradient clipping ($\tau \ge 0$):
$\|\mathrm{Clip}_\tau(g) - g\| \le \max(0, \|g\| - \tau)$. -/
theorem norm_sub_gradientClip_le {τ : ℝ} (hτ : 0 ≤ τ) (g : E) :
    ‖gradientClip τ g - g‖ ≤ max 0 (‖g‖ - τ) := by
  have hsq : ‖gradientClip τ g - g‖ ^ 2 ≤ (max 0 (‖g‖ - τ)) ^ 2 :=
    (norm_sub_gradientClip_sq hτ g).le
  nlinarith [norm_nonneg (gradientClip τ g - g), le_max_left (0 : ℝ) (‖g‖ - τ)]

omit [NormedSpace ℝ E] in
/-- **Table 1 (`\label{tab:clipping_normalization}`, contractive compressor equivalence)**:
reparameterizing `Optimization.IsDetContractiveCompressor` by $\eta(2 - \eta)$ matches
$\|C(g) - g\|^2 \le (1 - \eta)^2 \|g\|^2$. -/
theorem isDetContractiveCompressor_iff_sq (C : E → E) (η : ℝ) :
    Optimization.IsDetContractiveCompressor C (η * (2 - η)) ↔
      ∀ g : E, ‖C g - g‖ ^ 2 ≤ (1 - η) ^ 2 * ‖g‖ ^ 2 := by
  rw [Optimization.isDetContractiveCompressor_iff]
  refine forall_congr' fun g ↦ ?_
  have halg : 1 - η * (2 - η) = (1 - η) ^ 2 := by ring
  rw [halg]

/-- **Table 1 (`\label{tab:clipping_normalization}`, contractive compressor separation)**:
for any nontrivial real normed space $E$, threshold $\tau \ge 0$, and non-degenerate
contraction parameter $\eta \in (0, 2)$, gradient clipping $\mathrm{Clip}_\tau$ is not a
deterministic contractive compressor with parameter $\eta(2 - \eta)$. -/
theorem not_isDetContractiveCompressor_gradientClip [Nontrivial E] {τ η : ℝ}
    (hτ : 0 ≤ τ) (hη0 : 0 < η) (hη2 : η < 2) :
    ¬ Optimization.IsDetContractiveCompressor (gradientClip (E := E) τ) (η * (2 - η)) := by
  intro hC
  rw [isDetContractiveCompressor_iff_sq] at hC
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1η_lt : (1 - η) ^ 2 < 1 := by nlinarith
  set c : ℝ := 1 - (1 - η) ^ 2
  have hc_pos : 0 < c := sub_pos.2 h1η_lt
  set s : ℝ := (2 * τ / c + τ + 1) / ‖v‖
  have hs_pos : 0 < s := by positivity
  let g : E := s • v
  have hg_norm : ‖g‖ = 2 * τ / c + τ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    dsimp [s]
    exact div_mul_cancel₀ _ hv_pos.ne'
  have hτ_lt : τ < ‖g‖ := by
    have : 0 ≤ 2 * τ / c := by positivity
    linarith
  have hbound := hC g
  rw [norm_sub_gradientClip_sq hτ g, max_eq_right (sub_nonneg.2 hτ_lt.le)] at hbound
  have hc_mul : c * ‖g‖ = 2 * τ + c * (τ + 1) := by
    rw [hg_norm]
    field_simp [hc_pos.ne']
    ring
  have h2τ_lt : 2 * τ < c * ‖g‖ := by
    have : 0 < c * (τ + 1) := by positivity
    linarith
  have hdiff_gt : 0 < (‖g‖ - τ) ^ 2 - (1 - η) ^ 2 * ‖g‖ ^ 2 := by
    have hfactor : (‖g‖ - τ) ^ 2 - (1 - η) ^ 2 * ‖g‖ ^ 2 =
        (c * ‖g‖ - 2 * τ) * ‖g‖ + τ ^ 2 := by
      dsimp [c]
      ring
    rw [hfactor]
    have h1 : 0 < (c * ‖g‖ - 2 * τ) * ‖g‖ :=
      mul_pos (sub_pos.2 h2τ_lt) (lt_of_le_of_lt hτ hτ_lt)
    nlinarith [sq_nonneg τ]
  linarith

end Operators

/-! ### Lemma 1 and Table 1 inner-product contraction identities -/

section InnerProductProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Eq. (8) (`\label{eq:norm_2}`, Lemma 1 / Appendix B)**: for $\alpha \ge 0$,
$\beta \in \mathbb{R}$, and $g \in E$, $\|g - \beta\,\mathrm{Norm}_\alpha(g)\|^2 =
\left(1 - \frac{\beta}{\alpha + \|g\|}\right)^2 \|g\|^2$. -/
theorem norm_sub_smul_smoothedNorm_sq {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (g : E) :
    ‖g - β • smoothedNorm α g‖ ^ 2 = (1 - β / (α + ‖g‖)) ^ 2 * ‖g‖ ^ 2 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < α + ‖g‖ := by positivity
    have hvec : g - β • smoothedNorm α g = (1 - β / (α + ‖g‖)) • g := by
      rw [smoothedNorm_def, smul_smul]
      nth_rw 1 [← one_smul ℝ g]
      rw [← sub_smul]
      congr 1
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Norm identity form of Lemma 1:
$\|g - \beta\,\mathrm{Norm}_\alpha(g)\| = \left|1 - \frac{\beta}{\alpha + \|g\|}\right| \|g\|$. -/
theorem norm_sub_smul_smoothedNorm {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (g : E) :
    ‖g - β • smoothedNorm α g‖ = |1 - β / (α + ‖g‖)| * ‖g‖ := by
  have hsq : ‖g - β • smoothedNorm α g‖ ^ 2 =
      (|1 - β / (α + ‖g‖)| * ‖g‖) ^ 2 := by
    rw [norm_sub_smul_smoothedNorm_sq hα β g, mul_pow, sq_abs]
  have h0 : 0 ≤ ‖g - β • smoothedNorm α g‖ := norm_nonneg _
  have h1 : 0 ≤ |1 - β / (α + ‖g‖)| * ‖g‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  nlinarith

/-- **Table 1 (`\label{tab:clipping_normalization}`, smoothed normalization row)**:
$\|\mathrm{Norm}_\alpha(g) - g\|^2 \le \left(1 - \frac{1}{\alpha + \|g\|}\right)^2 \|g\|^2$. -/
theorem norm_sub_smoothedNorm_sq {α : ℝ} (hα : 0 ≤ α) (g : E) :
    ‖smoothedNorm α g - g‖ ^ 2 ≤ (1 - 1 / (α + ‖g‖)) ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_sub_rev]
  simpa using (norm_sub_smul_smoothedNorm_sq hα 1 g).le

end InnerProductProperties

/-! ### Appendix C: Single-node EF21 dynamics with clipping vs smoothed normalization -/

section SingleNodeEF21

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Single-node EF21 memory iteration** (Appendix C, `main.tex:672` and `main.tex:685`):
starting from $g^0 \in E$ with target vector $g^\star \in E$,
$g^{k+1} = g^k + \beta\,\Psi(g^\star - g^k)$. -/
def ef21MemoryIter (Ψ : E → E) (β : ℝ) (gStar g₀ : E) : ℕ → E
  | 0 => g₀
  | k + 1 =>
      let gk := ef21MemoryIter Ψ β gStar g₀ k
      gk + β • Ψ (gStar - gk)

/-- Base case evaluation of `ef21MemoryIter`. -/
@[simp]
lemma ef21MemoryIter_zero (Ψ : E → E) (β : ℝ) (gStar g₀ : E) :
    ef21MemoryIter Ψ β gStar g₀ 0 = g₀ := rfl

/-- Recursive step evaluation of `ef21MemoryIter`. -/
@[simp]
lemma ef21MemoryIter_succ (Ψ : E → E) (β : ℝ) (gStar g₀ : E) (k : ℕ) :
    ef21MemoryIter Ψ β gStar g₀ (k + 1) =
      ef21MemoryIter Ψ β gStar g₀ k +
        β • Ψ (gStar - ef21MemoryIter Ψ β gStar g₀ k) := rfl

/-- **Appendix C (`main.tex:678`, Clip21 single-node bound)**: for $\tau \ge 0$ and $\beta = 1$,
$\|g^k - g^\star\| \le \max(0, \|g^0 - g^\star\| - k\tau)$. -/
theorem norm_ef21MemoryIter_clip_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (gStar g₀ : E) (k : ℕ) :
    ‖ef21MemoryIter (gradientClip τ) 1 gStar g₀ k - gStar‖ ≤
      max 0 (‖g₀ - gStar‖ - (k : ℝ) * τ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set gk := ef21MemoryIter (gradientClip τ) 1 gStar g₀ k
    have hstep : ef21MemoryIter (gradientClip τ) 1 gStar g₀ (k + 1) - gStar =
        gradientClip τ (gStar - gk) - (gStar - gk) := by
      simp only [ef21MemoryIter_succ, one_smul]
      abel
    have hclip := (norm_sub_gradientClip_le hτ (gStar - gk)).trans_eq (by rw [norm_sub_rev])
    rw [hstep]
    refine hclip.trans ?_
    rw [max_le_iff]
    refine ⟨le_max_left _ _, ?_⟩
    rcases le_total (‖g₀ - gStar‖ - (k : ℝ) * τ) 0 with hle0 | hgt0
    · rw [max_eq_left hle0] at ih
      linarith [le_max_left (0 : ℝ) (‖g₀ - gStar‖ - ((k + 1 : ℕ) : ℝ) * τ)]
    · rw [max_eq_right hgt0] at ih
      have hcast : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
      linarith [le_max_right (0 : ℝ) (‖g₀ - gStar‖ - ((k + 1 : ℕ) : ℝ) * τ)]

/-- **Finite-step convergence of single-node EF21 with clipping** (Appendix C, `main.tex:691`):
if $\tau > 0$ and $k \tau \ge \|g^0 - g^\star\|$, then $g^k = g^\star$. -/
theorem ef21MemoryIter_clip_eq_of_le {τ : ℝ} (hτ : 0 ≤ τ) {gStar g₀ : E} {k : ℕ}
    (hk : ‖g₀ - gStar‖ ≤ (k : ℝ) * τ) :
    ef21MemoryIter (gradientClip τ) 1 gStar g₀ k = gStar := by
  have h := norm_ef21MemoryIter_clip_sub_le hτ gStar g₀ k
  rw [max_eq_left (by linarith)] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- **Appendix C (`main.tex:688`, smoothed normalization product identity)**: for $\alpha \ge 0$
and $\beta \in \mathbb{R}$,
$\|g^\star - g^k\|^2 = \|g^\star - g^0\|^2 \prod_{l=0}^{k-1}
\left(1 - \frac{\beta}{\alpha + \|g^\star - g^l\|}\right)^2$. -/
theorem norm_sub_ef21MemoryIter_smoothedNorm_sq_eq {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (gStar g₀ : E) (k : ℕ) :
    ‖gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ k‖ ^ 2 =
      ‖gStar - g₀‖ ^ 2 *
        ∏ l ∈ Finset.range k,
          (1 - β / (α + ‖gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ l‖)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set gk := ef21MemoryIter (smoothedNorm α) β gStar g₀ k
    have hdiff : gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ (k + 1) =
        (gStar - gk) - β • smoothedNorm α (gStar - gk) := by
      simp only [ef21MemoryIter_succ]
      abel
    rw [hdiff, norm_sub_smul_smoothedNorm_sq hα β (gStar - gk), ih, Finset.prod_range_succ]
    ring

/-- **Asymptotic convergence of single-node EF21 with smoothed normalization** (Appendix C,
`main.tex:691`): for $\alpha > 0$ and $0 < \beta < \alpha$ (so $\beta / \alpha < 1$),
$g^k \to g^\star$ as $k \to \infty$. -/
theorem tendsto_ef21MemoryIter_smoothedNorm {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβα : β < α)
    (gStar g₀ : E) :
    Tendsto (ef21MemoryIter (smoothedNorm α) β gStar g₀) atTop (nhds gStar) := by
  let e : ℕ → ℝ := fun k ↦ ‖gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ k‖
  have he_step : ∀ k : ℕ, e (k + 1) = |1 - β / (α + e k)| * e k := fun k ↦ by
    change ‖gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ (k + 1)‖ =
      |1 - β / (α + e k)| * e k
    have hdiff : gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ (k + 1) =
        (gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ k) -
          β • smoothedNorm α (gStar - ef21MemoryIter (smoothedNorm α) β gStar g₀ k) := by
      simp only [ef21MemoryIter_succ]
      abel
    rw [hdiff, norm_sub_smul_smoothedNorm hα.le β]
  have he_nonneg : ∀ k : ℕ, 0 ≤ e k := fun _ ↦ norm_nonneg _
  have hfac_pos : ∀ k : ℕ, 0 < 1 - β / (α + e k) := fun k ↦ by
    have hden : 0 < α + e k := by linarith [he_nonneg k]
    have hlt : β / (α + e k) < 1 := (div_lt_one hden).2 (by linarith [he_nonneg k])
    linarith
  have hfac_le_one : ∀ k : ℕ, 1 - β / (α + e k) ≤ 1 := fun k ↦ by
    have hden : 0 < α + e k := by linarith [he_nonneg k]
    have hpos : 0 < β / (α + e k) := div_pos hβ0 hden
    linarith
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    rw [he_step k, abs_of_pos (hfac_pos k)]
    exact mul_le_of_le_one_left (he_nonneg k) (hfac_le_one k)
  let q : ℝ := 1 - β / (α + e 0)
  have hq_nonneg : 0 ≤ q := (hfac_pos 0).le
  have hq_lt_one : q < 1 := by
    have hden : 0 < α + e 0 := by linarith [he_nonneg 0]
    have hpos : 0 < β / (α + e 0) := div_pos hβ0 hden
    dsimp [q]
    linarith
  have he_geom : ∀ k : ℕ, e k ≤ q ^ k * e 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : e k ≤ e 0 := he_anti (Nat.zero_le k)
      have hfac_le_q : 1 - β / (α + e k) ≤ q := by
        dsimp [q]
        have hdiv : β / (α + e 0) ≤ β / (α + e k) :=
          div_le_div_of_nonneg_left hβ0.le (by linarith [he_nonneg k]) (by linarith)
        linarith
      calc
        e (k + 1) = (1 - β / (α + e k)) * e k := by
          rw [he_step k, abs_of_pos (hfac_pos k)]
        _ ≤ q * (q ^ k * e 0) :=
          mul_le_mul hfac_le_q ih (he_nonneg k) hq_nonneg
        _ = q ^ (k + 1) * e 0 := by rw [pow_succ']; ring
  have he_tendsto : Tendsto e atTop (nhds 0) := by
    refine squeeze_zero he_nonneg he_geom ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const (e 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [e, norm_sub_rev] using he_tendsto

end SingleNodeEF21

/-! ### Vector contraction inequalities for Lemma 2 and Theorems 1–2 -/

section VectorContraction

private lemma abs_one_sub_div_mul_le_of_le {α β r R : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβα : β ≤ α)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    |1 - β / (α + r)| * r ≤ (1 - β / (α + R)) * R := by
  have hden_r : 0 < α + r := by linarith
  have hden_R : 0 < α + R := by linarith
  have hnn_r : 0 ≤ 1 - β / (α + r) := by
    have : β / (α + r) ≤ 1 := (div_le_one hden_r).2 (by linarith)
    linarith
  have hnn_R : 0 ≤ 1 - β / (α + R) := by
    have : β / (α + R) ≤ 1 := (div_le_one hden_R).2 (by linarith)
    linarith
  have hdiv : β / (α + R) ≤ β / (α + r) :=
    div_le_div_of_nonneg_left hβ0.le hden_r (by linarith)
  rw [abs_of_nonneg hnn_r]
  exact mul_le_mul (by linarith) hrR hr0 hnn_R

private lemma abs_one_sub_div_mul_le_strengthened {α β r R : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hR0 : 0 ≤ R) (hβR : β / (α + R) < 1) (hr0 : 0 ≤ r)
    (hr_hi : r ≤ R + β * R / (α + R)) :
    |1 - β / (α + r)| * r ≤ R := by
  have hden_r : 0 < α + r := by linarith
  have hden_R : 0 < α + R := by linarith
  have hβ_lt_αR : β < α + R := (div_lt_one hden_R).1 hβR
  by_cases hsign : β ≤ α + r
  · have hnn : 0 ≤ 1 - β / (α + r) := by
      have : β / (α + r) ≤ 1 := (div_le_one hden_r).2 hsign
      linarith
    rw [abs_of_nonneg hnn]
    let R' : ℝ := R + β * R / (α + R)
    have hden_R' : 0 < α + R' := by
      have : 0 ≤ β * R / (α + R) := by positivity
      linarith
    have hmono : (1 - β / (α + r)) * r ≤ (1 - β / (α + R')) * R' := by
      have hdiff : (1 - β / (α + R')) * R' - (1 - β / (α + r)) * r =
          (R' - r) * (1 - α * β / ((α + r) * (α + R'))) := by
        field_simp [hden_r.ne', hden_R'.ne']
        ring
      have hfac_nonneg : 0 ≤ 1 - α * β / ((α + r) * (α + R')) := by
        rw [sub_nonneg, div_le_one (mul_pos hden_r hden_R')]
        by_cases hβα : β ≤ α
        · nlinarith
        · push Not at hβα
          have h1 : α ≤ α + R' := by
            have : 0 ≤ β * R / (α + R) := by positivity
            linarith
          nlinarith
      linarith [mul_nonneg (sub_nonneg.2 hr_hi) hfac_nonneg]
    have htop_le : (1 - β / (α + R')) * R' ≤ R := by
      have hid : R - (1 - β / (α + R')) * R' =
          α * β ^ 2 * R / ((α + R) ^ 2 * (α + R')) := by
        dsimp [R']
        field_simp [hden_R.ne', hden_R'.ne']
        ring
      have hrem : 0 ≤ α * β ^ 2 * R / ((α + R) ^ 2 * (α + R')) := by positivity
      linarith
    exact hmono.trans htop_le
  · push Not at hsign
    have hneg : 1 - β / (α + r) < 0 := by
      have : 1 < β / (α + r) := (one_lt_div hden_r).2 hsign
      linarith
    rw [abs_of_neg hneg]
    have h1 : -(1 - β / (α + r)) * r = (β - α - r) * (r / (α + r)) := by
      field_simp [hden_r.ne']
      ring
    rw [h1]
    have hlt_R : β - α - r ≤ R := by linarith
    have hfrac_le_one : r / (α + r) ≤ 1 := (div_le_one hden_r).2 (by linarith)
    have hfrac_nonneg : 0 ≤ r / (α + r) := div_nonneg hr0 hden_r.le
    calc
      (β - α - r) * (r / (α + r)) ≤ R * 1 :=
        mul_le_mul hlt_R hfrac_le_one hfrac_nonneg hR0
      _ = R := mul_one R

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Vector contraction inequality for repaired Lemma 2 (`main.tex:734`)**: when
$0 < \beta \le \alpha$ and $\|g\| \le R$,
$\|g - \beta\,\mathrm{Norm}_\alpha(g)\| \le \left(1 - \frac{\beta}{\alpha + R}\right) R$. -/
theorem norm_sub_smul_smoothedNorm_le_of_le {α β R : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβα : β ≤ α) {g : E} (hg : ‖g‖ ≤ R) :
    ‖g - β • smoothedNorm α g‖ ≤ (1 - β / (α + R)) * R := by
  rw [norm_sub_smul_smoothedNorm hα.le β g]
  exact abs_one_sub_div_mul_le_of_le hα hβ0 hβα (norm_nonneg g) hg

/-- **Strengthened vector contraction inequality for Theorems 1 and 2 (`main.tex:734`, `885`)**:
for any $\alpha > 0$, $\beta > 0$, and $R \ge 0$ with $\beta / (\alpha + R) < 1$ (even when
$\beta > \alpha$), every $g \in E$ with $\|g\| \le R + \frac{\beta R}{\alpha + R}$ satisfies
$\|g - \beta\,\mathrm{Norm}_\alpha(g)\| \le R$. -/
theorem norm_sub_smul_smoothedNorm_le_of_strengthened {α β R : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hR0 : 0 ≤ R) (hβR : β / (α + R) < 1) {g : E} (hg : ‖g‖ ≤ R + β * R / (α + R)) :
    ‖g - β • smoothedNorm α g‖ ≤ R := by
  rw [norm_sub_smul_smoothedNorm hα.le β g]
  exact abs_one_sub_div_mul_le_strengthened hα hβ0 hR0 hβR (norm_nonneg g) hg

end VectorContraction

end Papers.arxiv_2502_13482
