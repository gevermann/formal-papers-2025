module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Alternative Model 2: Attachment Rate Depending on $\Delta$

This module formalizes Section 8.2 of E. Franco and J. J. L. Velázquez, *Critical lack of
equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983`), analyzing the kinetic
proofreading network in which the cycle affinity $\Delta$ enters through the $k$-dependent
attachment rate $e^{-k(E + \Delta)}$.

## Main declarations

- `Papers.arxiv_2508_19983.attachmentCycleRatio`,
  `Papers.arxiv_2508_19983.attachmentCycleRatio_eq_exp`: cycle affinity ratio equals $e^\Delta$.
- `Papers.arxiv_2508_19983.attachmentSumS`, `Papers.arxiv_2508_19983.attachmentDisc`,
  `Papers.arxiv_2508_19983.attachmentRootG`, `Papers.arxiv_2508_19983.attachmentRootG_pos`,
  `Papers.arxiv_2508_19983.attachmentRootG_lt_exp_neg`,
  `Papers.arxiv_2508_19983.attachmentRootG_lt_one`,
  `Papers.arxiv_2508_19983.strictAnti_attachmentRootG`,
  `Papers.arxiv_2508_19983.strictMono_attachmentDecayRate`,
  `Papers.arxiv_2508_19983.attachmentRootG_quadratic`,
  `Papers.arxiv_2508_19983.tendsto_attachmentRootG_mul_exp_atTop`: characteristic root
  $g_{\mathrm{att}}$.
- `Papers.arxiv_2508_19983.attachmentCritDelta`,
  `Papers.arxiv_2508_19983.attachmentCritDelta_pos`: positive critical affinity threshold
  $\Delta_c^{\mathrm{att}}(\alpha, E, \sigma) = -\log(g_{\mathrm{att}}(\alpha, E, \sigma) e^E)$.
- `Papers.arxiv_2508_19983.attachmentSteadyS`, `Papers.arxiv_2508_19983.attachmentSteadyZero`,
  `Papers.arxiv_2508_19983.attachmentSteadyRec`, `Papers.arxiv_2508_19983.attachmentSteadySeq`,
  `Papers.arxiv_2508_19983.attachmentSteadySeq_zero`,
  `Papers.arxiv_2508_19983.attachmentSteadySeq_rec`,
  `Papers.arxiv_2508_19983.attachmentSteadySeq_summable`,
  `Papers.arxiv_2508_19983.attachmentSteadySeq_steadyS`: explicit steady-state sequence solving
  the mass-conserving network equations.
- `Papers.arxiv_2508_19983.tendsto_attachmentSteadySeq_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_attachmentSteadySeq_supercrit`: subcritical
  ($\sigma$-independent exponent $E + \Delta$) vs. supercritical (strictly $\sigma$-monotone
  exponent $-\log g_{\mathrm{att}}$) spatial asymptotics.
- `Papers.arxiv_2508_19983.attachmentWrittenODE_erratum`: divergence of the weighted sum written
  in `\eqref{ODEsalt2}` on nontrivial steady states.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 8.2: attachment-modified network `\eqref{cycleDelta1}` (line 2091), ODE system
  `\eqref{ODEsalt2}` (line 2095), root $g(\sigma)$, and threshold $\Delta_c$.

## Formalization Notes

In Section 8.2 (`\eqref{ODEsalt2}`, line 2095), the $dn_S/dt$ equation writes
$-\frac{n_S}{1 - e^{-E}} + e^\sigma \sum_{k=0}^\infty n_k e^{k(\Delta + E)}$, whereas mass
conservation $\frac{d}{dt}(n_S + \sum_{k=0}^\infty n_k) = 0$ for the reaction network
`\eqref{cycleDelta1}` (line 2091) requires $-\frac{n_S}{1 - e^{-(E+\Delta)}} + e^\sigma
\sum_{k=0}^\infty n_k$; moreover, $\sum_{k=0}^\infty \tilde{n}_k e^{k(E+\Delta)}$ diverges on
any nontrivial steady state $\tilde{n}_k = B \tilde{n}_S e^{-k(E+\Delta)} + C g(\sigma)^k$
(`attachmentWrittenODE_erratum`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Attachment Rate Depending on $\Delta$ -/

section AttachmentModel

/-- Cycle product ratio for the $\Delta$-dependent attachment network:
$\frac{e^{-k(E+\Delta)} \cdot \alpha \cdot e^\sigma}{e^\sigma \cdot (\alpha e^E) \cdot
e^{-(k+1)(E+\Delta)}}$. -/
noncomputable def attachmentCycleRatio (α E Δ σ : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (-(k : ℝ) * (E + Δ)) * α * Real.exp σ) /
    (Real.exp σ * (α * Real.exp E) * Real.exp (-((k : ℝ) + 1) * (E + Δ)))

/-- The cycle product ratio equals $e^\Delta$ for every cycle $k \in \mathbb{N}$. -/
theorem attachmentCycleRatio_eq_exp {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (k : ℕ) :
    attachmentCycleRatio α E Δ σ k = Real.exp Δ := by
  rw [attachmentCycleRatio]
  have h1 : Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp σ =
      Real.exp (-(k : ℝ) * (E + Δ) + σ) := by rw [← Real.exp_add]
  have h2 : Real.exp σ * Real.exp E * Real.exp (-((k : ℝ) + 1) * (E + Δ)) =
      Real.exp (σ + E - ((k : ℝ) + 1) * (E + Δ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-(k : ℝ) * (E + Δ)) * α * Real.exp σ) /
        (Real.exp σ * (α * Real.exp E) * Real.exp (-((k : ℝ) + 1) * (E + Δ)))
      = (α * (Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp σ)) /
          (α * (Real.exp σ * Real.exp E * Real.exp (-((k : ℝ) + 1) * (E + Δ)))) := by ring
    _ = Real.exp (-(k : ℝ) * (E + Δ) + σ) /
          Real.exp (σ + E - ((k : ℝ) + 1) * (E + Δ)) := by
          rw [h1, h2, mul_div_mul_left _ _ hα]
    _ = Real.exp Δ := by
          rw [← Real.exp_sub]
          congr 1
          ring

/-- Trace coefficient $s_{\mathrm{att}}(\alpha, E, \sigma) = 1 + \frac{e^{\sigma - E}}{\alpha} +
e^{-E}$ of the attachment-model characteristic quadratic. -/
noncomputable def attachmentSumS (α E σ : ℝ) : ℝ :=
  1 + Real.exp (σ - E) / α + Real.exp (-E)

/-- Discriminant $s_{\mathrm{att}}(\alpha, E, \sigma)^2 - 4 e^{-E}$ of the attachment-model
characteristic quadratic. -/
noncomputable def attachmentDisc (α E σ : ℝ) : ℝ :=
  attachmentSumS α E σ ^ 2 - 4 * Real.exp (-E)

private lemma attachmentDisc_eq_sq_add (α E σ : ℝ) :
    attachmentDisc α E σ =
      (1 - Real.exp (-E) + Real.exp (σ - E) / α) ^ 2 +
        4 * Real.exp (-E) * (Real.exp (σ - E) / α) := by
  rw [attachmentDisc, attachmentSumS]
  ring

private lemma attachmentDisc_pos {α : ℝ} (hα : 0 < α) (E σ : ℝ) : 0 < attachmentDisc α E σ := by
  rw [attachmentDisc_eq_sq_add]
  positivity

/-- Characteristic spatial decay multiplier $g_{\mathrm{att}}(\alpha, E, \sigma)$ for the
attachment-modified network:
$g(\sigma) = \frac{1}{2}\left(1 + \frac{e^{\sigma - E}}{\alpha} + e^{-E} -
\sqrt{\left(1 + \frac{e^{\sigma - E}}{\alpha} + e^{-E}\right)^2 - 4 e^{-E}}\right)$. -/
noncomputable def attachmentRootG (α E σ : ℝ) : ℝ :=
  (attachmentSumS α E σ - Real.sqrt (attachmentDisc α E σ)) / 2

theorem attachmentRootG_def (α E σ : ℝ) :
    attachmentRootG α E σ =
      (1 + Real.exp (σ - E) / α + Real.exp (-E) -
        Real.sqrt ((1 + Real.exp (σ - E) / α + Real.exp (-E)) ^ 2 - 4 * Real.exp (-E))) / 2 :=
  rfl

/-- Rationalized form $g_{\mathrm{att}}(\alpha, E, \sigma) = \frac{2 e^{-E}}{s(\sigma) +
\sqrt{s(\sigma)^2 - 4 e^{-E}}}$. -/
theorem attachmentRootG_eq_div {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    attachmentRootG α E σ =
      2 * Real.exp (-E) / (attachmentSumS α E σ + Real.sqrt (attachmentDisc α E σ)) := by
  have hsq : Real.sqrt (attachmentDisc α E σ) ^ 2 = attachmentDisc α E σ :=
    Real.sq_sqrt (attachmentDisc_pos hα E σ).le
  have hden : attachmentSumS α E σ + Real.sqrt (attachmentDisc α E σ) ≠ 0 := by
    have h1 : 0 < attachmentSumS α E σ := by rw [attachmentSumS]; positivity
    have h2 : 0 ≤ Real.sqrt (attachmentDisc α E σ) := Real.sqrt_nonneg _
    linarith
  rw [attachmentRootG]
  field_simp
  nlinarith [hsq, show attachmentDisc α E σ = attachmentSumS α E σ ^ 2 - 4 * Real.exp (-E) from rfl]

/-- Strict positivity $0 < g_{\mathrm{att}}(\alpha, E, \sigma)$ for all $\alpha > 0$. -/
theorem attachmentRootG_pos {α : ℝ} (hα : 0 < α) (E σ : ℝ) : 0 < attachmentRootG α E σ := by
  rw [attachmentRootG_eq_div hα]
  have h1 : 0 < attachmentSumS α E σ := by rw [attachmentSumS]; positivity
  have h2 : 0 ≤ Real.sqrt (attachmentDisc α E σ) := Real.sqrt_nonneg _
  positivity

/-- Strict upper bound $g_{\mathrm{att}}(\alpha, E, \sigma) < e^{-E}$ for all $\alpha > 0$. -/
theorem attachmentRootG_lt_exp_neg {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    attachmentRootG α E σ < Real.exp (-E) := by
  rw [attachmentRootG, div_lt_iff₀ (by norm_num), sub_lt_comm]
  by_cases hle : attachmentSumS α E σ - Real.exp (-E) * 2 ≤ 0
  · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (attachmentDisc_pos hα E σ))
  · push Not at hle
    rw [← Real.sqrt_sq hle.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [attachmentDisc, attachmentSumS]
    have hpos : 0 < 4 * Real.exp (-E) * (Real.exp (σ - E) / α) := by positivity
    nlinarith

/-- Strict upper bound $g_{\mathrm{att}}(\alpha, E, \sigma) < 1$ whenever $\alpha, E > 0$. -/
theorem attachmentRootG_lt_one {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (σ : ℝ) :
    attachmentRootG α E σ < 1 :=
  (attachmentRootG_lt_exp_neg hα E σ).trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))

/-- Strict anti-monotonicity of $g_{\mathrm{att}}(\alpha, E, \sigma)$ in $\sigma$ for all
$\alpha > 0$. -/
theorem strictAnti_attachmentRootG {α : ℝ} (hα : 0 < α) (E : ℝ) :
    StrictAnti (attachmentRootG α E) := by
  intro σ₁ σ₂ hσ
  rw [attachmentRootG_eq_div hα, attachmentRootG_eq_div hα]
  have hs1 : 0 < attachmentSumS α E σ₁ := by rw [attachmentSumS]; positivity
  have hs_lt : attachmentSumS α E σ₁ < attachmentSumS α E σ₂ := by
    rw [attachmentSumS, attachmentSumS]
    have hexp : Real.exp (σ₁ - E) < Real.exp (σ₂ - E) := Real.exp_lt_exp.mpr (by linarith)
    have hdiv : Real.exp (σ₁ - E) / α < Real.exp (σ₂ - E) / α := div_lt_div_of_pos_right hexp hα
    linarith
  have hd_lt : attachmentDisc α E σ₁ < attachmentDisc α E σ₂ := by
    rw [attachmentDisc, attachmentDisc]
    nlinarith
  have hsqrt_lt : Real.sqrt (attachmentDisc α E σ₁) < Real.sqrt (attachmentDisc α E σ₂) :=
    Real.sqrt_lt_sqrt (attachmentDisc_pos hα E σ₁).le hd_lt
  have hden1 : 0 < attachmentSumS α E σ₁ + Real.sqrt (attachmentDisc α E σ₁) :=
    add_pos hs1 (Real.sqrt_pos.mpr (attachmentDisc_pos hα E σ₁))
  exact div_lt_div_of_pos_left (by positivity) hden1 (add_lt_add hs_lt hsqrt_lt)

/-- Strict monotonicity of the attachment-model decay rate
$-\log g_{\mathrm{att}}(\alpha, E, \sigma)$ with respect to $\sigma$. -/
theorem strictMono_attachmentDecayRate {α : ℝ} (hα : 0 < α) (E : ℝ) :
    StrictMono (fun σ ↦ -Real.log (attachmentRootG α E σ)) := fun _ σ₂ hσ ↦
  neg_lt_neg (Real.log_lt_log (attachmentRootG_pos hα E σ₂) (strictAnti_attachmentRootG hα E hσ))

/-- Quadratic equation satisfied by $g = g_{\mathrm{att}}(\alpha, E, \sigma)$:
$\alpha e^E g^2 - (e^\sigma + \alpha e^E + \alpha) g + \alpha = 0$. -/
theorem attachmentRootG_quadratic {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    α * Real.exp E * attachmentRootG α E σ ^ 2 -
      (Real.exp σ + α * Real.exp E + α) * attachmentRootG α E σ + α = 0 := by
  have hsq : Real.sqrt (attachmentDisc α E σ) ^ 2 = attachmentDisc α E σ :=
    Real.sq_sqrt (attachmentDisc_pos hα E σ).le
  have hg_quad : attachmentRootG α E σ ^ 2 - attachmentSumS α E σ * attachmentRootG α E σ +
      Real.exp (-E) = 0 := by
    rw [attachmentRootG]
    have h1 : ((attachmentSumS α E σ - Real.sqrt (attachmentDisc α E σ)) / 2) ^ 2 -
        attachmentSumS α E σ * ((attachmentSumS α E σ - Real.sqrt (attachmentDisc α E σ)) / 2) +
        Real.exp (-E) =
        (Real.sqrt (attachmentDisc α E σ) ^ 2 -
          (attachmentSumS α E σ ^ 2 - 4 * Real.exp (-E))) / 4 := by ring
    rw [h1, hsq, ← attachmentDisc, sub_self, zero_div]
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hσE : Real.exp E * Real.exp (σ - E) = Real.exp σ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum_eq : α * Real.exp E * attachmentSumS α E σ = Real.exp σ + α * Real.exp E + α := by
    rw [attachmentSumS]
    field_simp [hα.ne']
    linear_combination α * hEE + hσE
  linear_combination α * Real.exp E * hg_quad + attachmentRootG α E σ * hsum_eq - α * hEE

/-- Divergence $\lim_{\Delta \to \infty} g_{\mathrm{att}}(\alpha, E, \sigma) e^{E + \Delta} =
+\infty$ for all $\alpha > 0$, ensuring that the ratio crosses $1$ at a unique positive threshold
$\Delta_c^{\mathrm{att}}$. -/
theorem tendsto_attachmentRootG_mul_exp_atTop {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    Tendsto (fun Δ : ℝ ↦ attachmentRootG α E σ * Real.exp (E + Δ)) atTop atTop := by
  have harg : Tendsto (fun Δ : ℝ ↦ E + Δ) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  exact Tendsto.const_mul_atTop (attachmentRootG_pos hα E σ) (Real.tendsto_exp_atTop.comp harg)

/-- Critical lack of detailed balance $\Delta_c^{\mathrm{att}}(\alpha, E, \sigma) =
-\log(g_{\mathrm{att}}(\alpha, E, \sigma) e^E)$ for the attachment-modified network. -/
noncomputable def attachmentCritDelta (α E σ : ℝ) : ℝ :=
  -Real.log (attachmentRootG α E σ * Real.exp E)

theorem attachmentCritDelta_pos {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    0 < attachmentCritDelta α E σ := by
  rw [attachmentCritDelta, neg_pos]
  refine Real.log_neg (mul_pos (attachmentRootG_pos hα E σ) (Real.exp_pos E)) ?_
  have h1 : attachmentRootG α E σ * Real.exp E < Real.exp (-E) * Real.exp E :=
    mul_lt_mul_of_pos_right (attachmentRootG_lt_exp_neg hα E σ) (Real.exp_pos E)
  have hEE : Real.exp (-E) * Real.exp E = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [hEE] at h1

private lemma attachmentRootG_mul_exp_lt_one_iff {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    attachmentRootG α E σ * Real.exp (E + Δ) < 1 ↔ Δ < attachmentCritDelta α E σ := by
  have hpos : 0 < attachmentRootG α E σ * Real.exp (E + Δ) :=
    mul_pos (attachmentRootG_pos hα E σ) (Real.exp_pos _)
  rw [← Real.log_lt_log_iff hpos zero_lt_one, Real.log_one, attachmentCritDelta,
    Real.exp_add, ← mul_assoc, Real.log_mul (mul_pos (attachmentRootG_pos hα E σ)
      (Real.exp_pos E)).ne' (Real.exp_pos Δ).ne', Real.log_exp]
  constructor <;> intro h <;> linarith

private lemma attachmentRootG_mul_exp_gt_one_iff {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    1 < attachmentRootG α E σ * Real.exp (E + Δ) ↔ attachmentCritDelta α E σ < Δ := by
  have hpos : 0 < attachmentRootG α E σ * Real.exp (E + Δ) :=
    mul_pos (attachmentRootG_pos hα E σ) (Real.exp_pos _)
  rw [← Real.log_lt_log_iff zero_lt_one hpos, Real.log_one, attachmentCritDelta,
    Real.exp_add, ← mul_assoc, Real.log_mul (mul_pos (attachmentRootG_pos hα E σ)
      (Real.exp_pos E)).ne' (Real.exp_pos Δ).ne', Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Characteristic denominator $P_{\mathrm{att}}(\alpha, E, \Delta, \sigma) =
e^\sigma + \alpha e^E + \alpha - \alpha e^{-\Delta} - \alpha e^{E + \Delta}$ for the
attachment-modified steady-state equations. -/
noncomputable def attachmentDenomP (α E Δ σ : ℝ) : ℝ :=
  Real.exp σ + α * Real.exp E + α - α * Real.exp (-Δ) - α * Real.exp (E + Δ)

private lemma attachmentDenomP_factor {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    let g := attachmentRootG α E σ
    attachmentDenomP α E Δ σ =
      α * Real.exp E * (Real.exp (-(E + Δ)) - g) * (Real.exp Δ / g - 1) := by
  intro g
  have hg_pos : 0 < g := attachmentRootG_pos hα E σ
  have hquad := attachmentRootG_quadratic hα E σ
  have h1 : Real.exp E * Real.exp (-(E + Δ)) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp E * Real.exp Δ = Real.exp (E + Δ) := (Real.exp_add E Δ).symm
  have h3 : Real.exp E * Real.exp (-(E + Δ)) * Real.exp Δ = 1 := by
    rw [h1, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [attachmentDenomP]
  field_simp [hg_pos.ne']
  calc
    (Real.exp σ + α * Real.exp E + α - α * Real.exp (-Δ) - α * Real.exp (E + Δ)) * g
      = (Real.exp σ + α * Real.exp E + α) * g -
          α * (Real.exp E * Real.exp (-(E + Δ))) * g -
          α * (Real.exp E * Real.exp Δ) * g := by rw [h1, h2]; ring
    _ = α * Real.exp E * g ^ 2 + α -
          α * (Real.exp E * Real.exp (-(E + Δ))) * g -
          α * (Real.exp E * Real.exp Δ) * g := by linarith [hquad]
    _ = α * Real.exp E * (Real.exp (-(E + Δ)) - g) * (Real.exp Δ - g) := by
          linear_combination -α * h3

private lemma attachmentDenomP_ne_zero {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ0 : 0 ≤ Δ)
    (σ : ℝ) (hΔ : Δ ≠ attachmentCritDelta α E σ) :
    attachmentDenomP α E Δ σ ≠ 0 := by
  let g := attachmentRootG α E σ
  rw [attachmentDenomP_factor hα]
  have hg_pos : 0 < g := attachmentRootG_pos hα E σ
  have hfac1 : Real.exp (-(E + Δ)) - g ≠ 0 := by
    intro h
    have hmul : g * Real.exp (E + Δ) = 1 := by
      have : g = Real.exp (-(E + Δ)) := (sub_eq_zero.mp h).symm
      rw [this, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
    have hlog : attachmentCritDelta α E σ = Δ := by
      rw [attachmentCritDelta, Real.exp_add, ← mul_assoc] at *
      have h1 : Real.log (g * Real.exp E * Real.exp Δ) = Real.log 1 := by rw [hmul]
      rw [Real.log_mul (mul_pos hg_pos (Real.exp_pos E)).ne' (Real.exp_pos Δ).ne',
        Real.log_exp, Real.log_one] at h1
      linarith
    exact hΔ hlog.symm
  have hfac2 : Real.exp Δ / g - 1 ≠ 0 := by
    have hpos : 0 < Real.exp Δ / g - 1 := by
      rw [sub_pos, one_lt_div hg_pos]
      exact (attachmentRootG_lt_exp_neg hα E σ).trans (Real.exp_lt_exp.mpr (by linarith))
    exact hpos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα.ne' (Real.exp_pos E).ne') hfac1) hfac2

private lemma attachmentDenomP_pos_of_lt {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ : ℝ) (hlt : Δ < attachmentCritDelta α E σ) :
    0 < attachmentDenomP α E Δ σ := by
  rw [attachmentDenomP_factor hα]
  have hg_pos : 0 < attachmentRootG α E σ := attachmentRootG_pos hα E σ
  have hmul_lt : attachmentRootG α E σ * Real.exp (E + Δ) < 1 :=
    (attachmentRootG_mul_exp_lt_one_iff hα E Δ σ).mpr hlt
  have hfac1 : 0 < Real.exp (-(E + Δ)) - attachmentRootG α E σ := by
    have h1 : attachmentRootG α E σ * Real.exp (E + Δ) <
        Real.exp (-(E + Δ)) * Real.exp (E + Δ) := by
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le)
  have hfac2 : 0 < Real.exp Δ / attachmentRootG α E σ - 1 := by
    rw [sub_pos, one_lt_div hg_pos]
    exact (attachmentRootG_lt_exp_neg hα E σ).trans (Real.exp_lt_exp.mpr (by linarith))
  positivity

private lemma attachmentDenomP_neg_of_gt {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hgt : attachmentCritDelta α E σ < Δ) :
    attachmentDenomP α E Δ σ < 0 := by
  have hΔ : 0 < Δ := (attachmentCritDelta_pos hα E σ).trans hgt
  rw [attachmentDenomP_factor hα]
  have hg_pos : 0 < attachmentRootG α E σ := attachmentRootG_pos hα E σ
  have hmul_gt : 1 < attachmentRootG α E σ * Real.exp (E + Δ) :=
    (attachmentRootG_mul_exp_gt_one_iff hα E Δ σ).mpr hgt
  have hfac1 : Real.exp (-(E + Δ)) - attachmentRootG α E σ < 0 := by
    have h1 : Real.exp (-(E + Δ)) * Real.exp (E + Δ) <
        attachmentRootG α E σ * Real.exp (E + Δ) := by
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact sub_neg.mpr (lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le)
  have hfac2 : 0 < Real.exp Δ / attachmentRootG α E σ - 1 := by
    rw [sub_pos, one_lt_div hg_pos]
    exact (attachmentRootG_lt_exp_neg hα E σ).trans (Real.exp_lt_exp.mpr (by linarith))
  have hpre : 0 < α * Real.exp E := mul_pos hα (Real.exp_pos E)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre hfac1) hfac2

/-- Free-ligand mass-conserving steady-state residual for the attachment-modified network:
$-\frac{n_S}{1 - e^{-(E+\Delta)}} + e^\sigma \sum_{k=0}^\infty n_k$. -/
noncomputable def attachmentSteadyS (E Δ σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  - nS / (1 - Real.exp (-(E + Δ))) + Real.exp σ * ∑' k : ℕ, n k

/-- Boundary steady-state residual at $k = 0$ for the attachment-modified network:
$n_S - e^\sigma n_0 + \alpha e^E n_1 - \alpha n_0$. -/
noncomputable def attachmentSteadyZero (α E σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  nS - Real.exp σ * n 0 + α * Real.exp E * n 1 - α * n 0

/-- Interior steady-state residual at $k \ge 1$ for the attachment-modified network:
$n_S e^{-k(E+\Delta)} - (e^\sigma + \alpha e^E + \alpha) n_k + \alpha e^E n_{k+1} +
\alpha n_{k-1}$. -/
noncomputable def attachmentSteadyRec (α E Δ σ nS : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  nS * Real.exp (-(k : ℝ) * (E + Δ)) -
    (Real.exp σ + α * Real.exp E + α) * n k +
    α * Real.exp E * n (k + 1) + α * n (k - 1)

/-- Particular-mode coefficient $B_{\mathrm{att}} = \frac{1}{P_{\mathrm{att}}(\alpha, E, \Delta,
\sigma)}$ for the attachment-modified steady-state sequence. -/
noncomputable def attachmentCoeffB (α E Δ σ : ℝ) : ℝ :=
  1 / attachmentDenomP α E Δ σ

/-- Homogeneous-mode coefficient $C_{\mathrm{att}}$ for the attachment-modified steady-state
sequence. -/
noncomputable def attachmentCoeffC (α E Δ σ : ℝ) : ℝ :=
  attachmentCoeffB α E Δ σ * attachmentRootG α E σ * (1 - Real.exp Δ) /
    (Real.exp (-E) - attachmentRootG α E σ)

/-- Explicit steady-state sequence $\tilde{n}_k = B_{\mathrm{att}} \tilde{n}_S e^{-k(E+\Delta)} +
C_{\mathrm{att}} \tilde{n}_S g_{\mathrm{att}}(\sigma)^k$ for the attachment-modified network. -/
noncomputable def attachmentSteadySeq (α E Δ σ nS : ℝ) (k : ℕ) : ℝ :=
  attachmentCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * (E + Δ)) +
    attachmentCoeffC α E Δ σ * nS * attachmentRootG α E σ ^ k

theorem attachmentCoeffB_pos_of_lt {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ : ℝ) (hlt : Δ < attachmentCritDelta α E σ) :
    0 < attachmentCoeffB α E Δ σ :=
  one_div_pos.mpr (attachmentDenomP_pos_of_lt hα hE hΔ σ hlt)

theorem attachmentCoeffC_pos_of_gt {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hgt : attachmentCritDelta α E σ < Δ) :
    0 < attachmentCoeffC α E Δ σ := by
  have hΔ : 0 < Δ := (attachmentCritDelta_pos hα E σ).trans hgt
  have hB : attachmentCoeffB α E Δ σ < 0 :=
    one_div_neg.mpr (attachmentDenomP_neg_of_gt hα hE Δ σ hgt)
  have hg : 0 < attachmentRootG α E σ := attachmentRootG_pos hα E σ
  have h1Δ : 1 - Real.exp Δ < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hΔ)
  have hEg : 0 < Real.exp (-E) - attachmentRootG α E σ :=
    sub_pos.mpr (attachmentRootG_lt_exp_neg hα E σ)
  rw [attachmentCoeffC]
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hB hg) h1Δ) hEg

/-- Exact steady-state boundary equation at $k = 0$ for `attachmentSteadySeq`. -/
theorem attachmentSteadySeq_zero {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ0 : 0 ≤ Δ)
    (σ nS : ℝ) (hΔ : Δ ≠ attachmentCritDelta α E σ) :
    attachmentSteadyZero α E σ nS (attachmentSteadySeq α E Δ σ nS) = 0 := by
  let g := attachmentRootG α E σ
  let P := attachmentDenomP α E Δ σ
  have hP_ne : P ≠ 0 := attachmentDenomP_ne_zero hα hE hΔ0 σ hΔ
  have hEg_ne : Real.exp (-E) - g ≠ 0 := (sub_pos.mpr (attachmentRootG_lt_exp_neg hα E σ)).ne'
  have hquad := attachmentRootG_quadratic hα E σ
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEΔ : Real.exp E * Real.exp (-(E + Δ)) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE_add : Real.exp E * Real.exp Δ = Real.exp (E + Δ) := (Real.exp_add E Δ).symm
  rw [attachmentSteadyZero]
  simp only [attachmentSteadySeq, attachmentCoeffB, attachmentCoeffC, CharP.cast_eq_zero, neg_zero,
    zero_mul, Real.exp_zero, mul_one, pow_zero, Nat.cast_one, neg_one_mul, pow_one]
  change nS - Real.exp σ * (1 / P * nS + 1 / P * g * (1 - Real.exp Δ) / (Real.exp (-E) - g) * nS) +
      α * Real.exp E * (1 / P * nS * Real.exp (-(E + Δ)) +
        1 / P * g * (1 - Real.exp Δ) / (Real.exp (-E) - g) * nS * g) -
      α * (1 / P * nS + 1 / P * g * (1 - Real.exp Δ) / (Real.exp (-E) - g) * nS) = 0
  have hP_def : P = Real.exp σ + α * Real.exp E + α - α * Real.exp (-Δ) - α * Real.exp (E + Δ) :=
    rfl
  field_simp [hP_ne, hEg_ne]
  rw [mul_zero]
  linear_combination nS * (Real.exp (-E) - g) * hP_def +
    nS * α * (Real.exp (-E) - g) * hEΔ +
    nS * α * (Real.exp (-E) - g) * hE_add +
    nS * α * (1 - Real.exp Δ) * hEE +
    nS * (1 - Real.exp Δ) * hquad

/-- Exact steady-state interior recurrence for all $k \ge 1$ for `attachmentSteadySeq`. -/
theorem attachmentSteadySeq_rec {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ0 : 0 ≤ Δ)
    (σ nS : ℝ) (hΔ : Δ ≠ attachmentCritDelta α E σ) {k : ℕ} (hk : 1 ≤ k) :
    attachmentSteadyRec α E Δ σ nS (attachmentSteadySeq α E Δ σ nS) k = 0 := by
  let g := attachmentRootG α E σ
  let P := attachmentDenomP α E Δ σ
  have hP_ne : P ≠ 0 := attachmentDenomP_ne_zero hα hE hΔ0 σ hΔ
  have hquad := attachmentRootG_quadratic hα E σ
  have hk1_exp : Real.exp (-((k + 1 : ℕ) : ℝ) * (E + Δ)) =
      Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (-(E + Δ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hkm1_exp : Real.exp (-((k - 1 : ℕ) : ℝ) * (E + Δ)) =
      Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (E + Δ) := by
    rw [← Real.exp_add]
    congr 1
    rw [Nat.cast_pred hk]
    ring
  have hEΔ_next : Real.exp E * Real.exp (-(E + Δ)) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hk1_pow : g ^ (k + 1) = g ^ k * g := pow_succ g k
  have hkm1_pow : g ^ k = g ^ (k - 1) * g := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [attachmentSteadyRec]
  simp only [attachmentSteadySeq, attachmentCoeffB]
  rw [hk1_exp, hkm1_exp, hk1_pow, hkm1_pow]
  change nS * Real.exp (-(k : ℝ) * (E + Δ)) -
      (Real.exp σ + α * Real.exp E + α) *
        (1 / P * nS * Real.exp (-(k : ℝ) * (E + Δ)) +
          attachmentCoeffC α E Δ σ * nS * (g ^ (k - 1) * g)) +
      α * Real.exp E *
        (1 / P * nS * (Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (-(E + Δ))) +
          attachmentCoeffC α E Δ σ * nS * (g ^ (k - 1) * g * g)) +
      α * (1 / P * nS * (Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (E + Δ)) +
        attachmentCoeffC α E Δ σ * nS * g ^ (k - 1)) = 0
  have hP_def : P = Real.exp σ + α * Real.exp E + α - α * Real.exp (-Δ) - α * Real.exp (E + Δ) :=
    rfl
  calc
    nS * Real.exp (-(k : ℝ) * (E + Δ)) -
        (Real.exp σ + α * Real.exp E + α) *
          (1 / P * nS * Real.exp (-(k : ℝ) * (E + Δ)) +
            attachmentCoeffC α E Δ σ * nS * (g ^ (k - 1) * g)) +
        α * Real.exp E *
          (1 / P * nS * (Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (-(E + Δ))) +
            attachmentCoeffC α E Δ σ * nS * (g ^ (k - 1) * g * g)) +
        α * (1 / P * nS * (Real.exp (-(k : ℝ) * (E + Δ)) * Real.exp (E + Δ)) +
          attachmentCoeffC α E Δ σ * nS * g ^ (k - 1))
      = nS * Real.exp (-(k : ℝ) * (E + Δ)) *
          (1 - (Real.exp σ + α * Real.exp E + α - α * (Real.exp E * Real.exp (-(E + Δ))) -
            α * Real.exp (E + Δ)) / P) +
        attachmentCoeffC α E Δ σ * nS * g ^ (k - 1) *
          (α * Real.exp E * g ^ 2 - (Real.exp σ + α * Real.exp E + α) * g + α) := by
          ring
    _ = 0 := by
          rw [hEΔ_next, ← hP_def, div_self hP_ne, sub_self, mul_zero, zero_add, hquad, mul_zero]

/-- Summability of `attachmentSteadySeq` when $\alpha, E, \Delta > 0$. -/
theorem attachmentSteadySeq_summable {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ nS : ℝ) :
    Summable (attachmentSteadySeq α E Δ σ nS) := by
  have h1 : Summable (fun k : ℕ ↦
      attachmentCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * (E + Δ))) := by
    have hcongr : (fun k : ℕ ↦ attachmentCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * (E + Δ))) =
        fun k : ℕ ↦ (attachmentCoeffB α E Δ σ * nS) * (Real.exp (-(E + Δ))) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have h2 : Summable (fun k : ℕ ↦ attachmentCoeffC α E Δ σ * nS * attachmentRootG α E σ ^ k) := by
    have hlt : attachmentRootG α E σ < 1 :=
      (attachmentRootG_lt_exp_neg hα E σ).trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))
    exact (summable_geometric_of_lt_one (attachmentRootG_pos hα E σ).le hlt).mul_left _
  exact h1.add h2

/-- Exact free-ligand mass-conserving steady-state equation `attachmentSteadyS ... = 0`. -/
theorem attachmentSteadySeq_steadyS {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ nS : ℝ) (hΔc : Δ ≠ attachmentCritDelta α E σ) :
    attachmentSteadyS E Δ σ nS (attachmentSteadySeq α E Δ σ nS) = 0 := by
  let n := attachmentSteadySeq α E Δ σ nS
  let F : ℕ → ℝ := fun k ↦ α * (Real.exp E * n (k + 1) - n k)
  have h0 : Real.exp σ * n 0 - nS * Real.exp (-(0 : ℕ) * (E + Δ)) = F 0 := by
    have hz := attachmentSteadySeq_zero hα hE hΔ.le σ nS hΔc
    rw [attachmentSteadyZero] at hz
    simp only [F, CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    linarith
  have hk : ∀ k : ℕ, 1 ≤ k →
      Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * (E + Δ)) = F k - F (k - 1) := by
    intro k hk1
    have hr := attachmentSteadySeq_rec hα hE hΔ.le σ nS hΔc hk1
    rw [attachmentSteadyRec] at hr
    simp only [F, Nat.sub_add_cancel hk1]
    linarith
  have hsum_K : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), (Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * (E + Δ))) =
        F K := by
    intro K
    induction K with
    | zero => simpa using h0
    | @succ K ih =>
      rw [Finset.sum_range_succ, ih, hk (K + 1) (by omega), Nat.add_sub_cancel]
      ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hn_lim := (attachmentSteadySeq_summable hα hE hΔ σ nS).tendsto_atTop_zero
    have hn1_lim : Tendsto (fun k : ℕ ↦ n (k + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hn_lim
    have hF_eq : F = fun k : ℕ ↦ α * (Real.exp E * n (k + 1) - n k) := rfl
    rw [hF_eq]
    simpa using ((hn1_lim.const_mul (Real.exp E)).sub hn_lim).const_mul α
  have hsum1 : Summable (fun k : ℕ ↦ Real.exp σ * n k) :=
    (attachmentSteadySeq_summable hα hE hΔ σ nS).mul_left _
  have hsum2 : Summable (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * (E + Δ))) := by
    have hcongr : (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * (E + Δ))) =
        fun k : ℕ ↦ nS * (Real.exp (-(E + Δ))) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have htsum_zero :
      (∑' k : ℕ, (Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * (E + Δ)))) = 0 := by
    have htend_shift := (tendsto_add_atTop_iff_nat 1).mpr (hsum1.sub hsum2).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique htend_shift (hF_lim.congr fun K ↦ (hsum_K K).symm)
  rw [hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left] at htsum_zero
  have hgeom : (∑' k : ℕ, Real.exp (-(k : ℝ) * (E + Δ))) = (1 - Real.exp (-(E + Δ)))⁻¹ := by
    have hcongr : (fun k : ℕ ↦ Real.exp (-(k : ℝ) * (E + Δ))) =
        fun k : ℕ ↦ (Real.exp (-(E + Δ))) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hcongr, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))]
  rw [hgeom] at htsum_zero
  rw [attachmentSteadyS, div_eq_mul_inv]
  linarith

/-- Subcritical asymptotic ($\Delta < \Delta_c^{\mathrm{att}}$) for the attachment-modified network:
$\lim_{k \to \infty} \frac{\tilde{n}_k}{e^{-k(E + \Delta)}} = B_{\mathrm{att}} \tilde{n}_S$,
so the decay exponent $E + \Delta$ is independent of $\sigma$. -/
theorem tendsto_attachmentSteadySeq_subcrit {α : ℝ} (hα : 0 < α) (E Δ σ nS : ℝ)
    (hlt : Δ < attachmentCritDelta α E σ) :
    Tendsto (fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k /
        Real.exp (-(k : ℝ) * (E + Δ)))
      atTop (𝓝 (attachmentCoeffB α E Δ σ * nS)) := by
  have hcongr : (fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k /
      Real.exp (-(k : ℝ) * (E + Δ))) =
      fun k : ℕ ↦ attachmentCoeffB α E Δ σ * nS +
        attachmentCoeffC α E Δ σ * nS * (attachmentRootG α E σ * Real.exp (E + Δ)) ^ k := by
    ext k
    have hexp : (Real.exp (-(k : ℝ) * (E + Δ)))⁻¹ = Real.exp (E + Δ) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    rw [attachmentSteadySeq, add_div, mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
      div_eq_mul_inv, hexp, mul_assoc (attachmentCoeffC α E Δ σ * nS), ← mul_pow]
  rw [hcongr]
  have hr_nonneg : 0 ≤ attachmentRootG α E σ * Real.exp (E + Δ) :=
    mul_nonneg (attachmentRootG_pos hα E σ).le (Real.exp_pos _).le
  have hr_lt : attachmentRootG α E σ * Real.exp (E + Δ) < 1 :=
    (attachmentRootG_mul_exp_lt_one_iff hα E Δ σ).mpr hlt
  have hpow : Tendsto (fun k : ℕ ↦ (attachmentRootG α E σ * Real.exp (E + Δ)) ^ k)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  simpa using tendsto_const_nhds.add (hpow.const_mul (attachmentCoeffC α E Δ σ * nS))

/-- Supercritical asymptotic ($\Delta > \Delta_c^{\mathrm{att}}$) for the attachment-modified
network: $\lim_{k \to \infty} \frac{\tilde{n}_k}{g_{\mathrm{att}}(\sigma)^k} =
C_{\mathrm{att}} \tilde{n}_S$, so the decay exponent $-\log g_{\mathrm{att}}(\alpha, E, \sigma)$
is strictly increasing in $\sigma$. -/
theorem tendsto_attachmentSteadySeq_supercrit {α : ℝ} (hα : 0 < α) (E Δ σ nS : ℝ)
    (hgt : attachmentCritDelta α E σ < Δ) :
    Tendsto (fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k / attachmentRootG α E σ ^ k)
      atTop (𝓝 (attachmentCoeffC α E Δ σ * nS)) := by
  have hg_pos : 0 < attachmentRootG α E σ := attachmentRootG_pos hα E σ
  have hcongr : (fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k / attachmentRootG α E σ ^ k) =
      fun k : ℕ ↦ attachmentCoeffB α E Δ σ * nS *
        (Real.exp (-(E + Δ)) / attachmentRootG α E σ) ^ k +
        attachmentCoeffC α E Δ σ * nS := by
    ext k
    have hexp : Real.exp (-(k : ℝ) * (E + Δ)) = Real.exp (-(E + Δ)) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [attachmentSteadySeq, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hg_pos.ne'),
      hexp, mul_div_assoc (attachmentCoeffB α E Δ σ * nS), ← div_pow]
  rw [hcongr]
  have hr_nonneg : 0 ≤ Real.exp (-(E + Δ)) / attachmentRootG α E σ :=
    div_nonneg (Real.exp_pos _).le hg_pos.le
  have hr_lt : Real.exp (-(E + Δ)) / attachmentRootG α E σ < 1 := by
    rw [div_lt_one hg_pos]
    have hmul_gt : 1 < attachmentRootG α E σ * Real.exp (E + Δ) :=
      (attachmentRootG_mul_exp_gt_one_iff hα E Δ σ).mpr hgt
    have h1 : Real.exp (-(E + Δ)) * Real.exp (E + Δ) <
        attachmentRootG α E σ * Real.exp (E + Δ) := by
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  have hpow : Tendsto (fun k : ℕ ↦ (Real.exp (-(E + Δ)) / attachmentRootG α E σ) ^ k)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  simpa using (hpow.const_mul (attachmentCoeffB α E Δ σ * nS)).add_const
    (attachmentCoeffC α E Δ σ * nS)

/-- Non-summability of the exponentially weighted series
$\sum_{k=0}^\infty \tilde{n}_k e^{k(E+\Delta)}$ on any nontrivial steady state
`attachmentSteadySeq` with $n_S > 0$ and $\Delta \neq \Delta_c^{\mathrm{att}}$. -/
theorem attachmentWrittenODE_erratum {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ : ℝ) {nS : ℝ} (hnS : 0 < nS) (hΔc : Δ ≠ attachmentCritDelta α E σ) :
    ¬ Summable (fun k : ℕ ↦
      attachmentSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * (E + Δ))) := by
  intro hsum
  have hzero := hsum.tendsto_atTop_zero
  have hcongr : (fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * (E + Δ))) =
      fun k : ℕ ↦ attachmentSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * (E + Δ)) := by
    ext k
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hcongr] at hzero
  rcases lt_or_gt_of_ne hΔc with hlt | hgt
  · have hlim := tendsto_attachmentSteadySeq_subcrit hα E Δ σ nS hlt
    have heq : attachmentCoeffB α E Δ σ * nS = 0 := tendsto_nhds_unique hlim hzero
    have hpos : 0 < attachmentCoeffB α E Δ σ * nS :=
      mul_pos (attachmentCoeffB_pos_of_lt hα hE hΔ σ hlt) hnS
    linarith
  · have hpos : 0 < attachmentCoeffC α E Δ σ * nS :=
      mul_pos (attachmentCoeffC_pos_of_gt hα hE Δ σ hgt) hnS
    have hdiv_lim : Tendsto (fun k : ℕ ↦
        attachmentSteadySeq α E Δ σ nS k / attachmentRootG α E σ ^ k)
        atTop (𝓝 (attachmentCoeffC α E Δ σ * nS)) :=
      tendsto_attachmentSteadySeq_supercrit hα E Δ σ nS hgt
    have hg_pos : 0 < attachmentRootG α E σ := attachmentRootG_pos hα E σ
    have hmul_gt : 1 < attachmentRootG α E σ * Real.exp (E + Δ) :=
      (attachmentRootG_mul_exp_gt_one_iff hα E Δ σ).mpr hgt
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (attachmentRootG α E σ * Real.exp (E + Δ))⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hmul_gt)
    have hseq_lim : Tendsto (fun k : ℕ ↦
        attachmentSteadySeq α E Δ σ nS k / attachmentRootG α E σ ^ k) atTop (𝓝 0) := by
      have hcongr2 : (fun k : ℕ ↦
          attachmentSteadySeq α E Δ σ nS k / attachmentRootG α E σ ^ k) =
          fun k : ℕ ↦
            (attachmentSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * (E + Δ))) *
              (attachmentRootG α E σ * Real.exp (E + Δ))⁻¹ ^ k := by
        ext k
        have hexp : Real.exp (-(k : ℝ) * (E + Δ)) = (Real.exp (E + Δ) ^ k)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1
          ring
        rw [hexp, inv_pow, mul_pow]
        field_simp [pow_ne_zero k hg_pos.ne', pow_ne_zero k (Real.exp_pos (E + Δ)).ne']
      rw [hcongr2]
      simpa using hzero.mul hpow_lim
    have heq : attachmentCoeffC α E Δ σ * nS = 0 := tendsto_nhds_unique hdiv_lim hseq_lim
    linarith

end AttachmentModel

end Papers.arxiv_2508_19983
