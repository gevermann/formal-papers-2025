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
# Alternative Model 3 (Dephosphorylation Depending on $\Delta$) and One-Directional Limit

This module formalizes Sections 8.3 and 8.4 of E. Franco and J. J. L. Velázquez, *Critical lack of
equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983`), analyzing the kinetic
proofreading network in which the cycle affinity $\Delta$ enters through the dephosphorylation
rate $\alpha e^{E - \Delta}$, followed by the one-directional limit $\Delta \to \infty$ with
$\alpha e^\Delta = \gamma > 0$.

## Main declarations

- **Section 8.3 (Dephosphorylation rate depending on $\Delta$)**:
  - `Papers.arxiv_2508_19983.dephosphorylationCycleRatio`,
    `Papers.arxiv_2508_19983.dephosphorylationCycleRatio_eq_exp`: cycle affinity ratio equals
    $e^\Delta$.
  - `Papers.arxiv_2508_19983.dephosphorylationSumS`,
    `Papers.arxiv_2508_19983.dephosphorylationDisc`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_pos`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_lt_one`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_lt_exp_sub`,
    `Papers.arxiv_2508_19983.strictAnti_dephosphorylationRootG`,
    `Papers.arxiv_2508_19983.strictMono_dephosphorylationDecayRate`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_quadratic`: characteristic root
    $g_{\mathrm{dep}}$.
  - `Papers.arxiv_2508_19983.dephosphorylationCritDelta`,
    `Papers.arxiv_2508_19983.dephosphorylationCritDelta_pos`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_lt_exp_neg_of_ge`,
    `Papers.arxiv_2508_19983.dephosphorylationRootG_lt_exp_neg_iff_of_lt`: sharp phase
    dichotomy governed by $\frac{e^{\sigma - E}}{\alpha(1 - e^{-E})}$ and
    $\Delta_c^{\mathrm{dep}}$.
  - `Papers.arxiv_2508_19983.dephosphorylationSteadyS`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadyZero`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadyRec`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadySeq`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadySeq_zero`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadySeq_rec`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadySeq_summable`,
    `Papers.arxiv_2508_19983.dephosphorylationSteadySeq_steadyS`,
    `Papers.arxiv_2508_19983.tendsto_dephosphorylationSteadySeq_subcrit`,
    `Papers.arxiv_2508_19983.tendsto_dephosphorylationSteadySeq_supercrit`,
    `Papers.arxiv_2508_19983.dephosphorylationWrittenODE_erratum`: explicit steady states,
    subcritical/supercritical spatial asymptotics, and ODE erratum witness.
- **Section 8.4 (One-directional limit $\Delta \to \infty$, $\alpha e^\Delta = \gamma$)**:
  - `Papers.arxiv_2508_19983.tendsto_phiRate_oneDirectional`,
    `Papers.arxiv_2508_19983.tendsto_psiExponent_oneDirectional`,
    `Papers.arxiv_2508_19983.lambdaExponent_eq_min`,
    `Papers.arxiv_2508_19983.tendsto_lambdaExponent_oneDirectional`,
    `Papers.arxiv_2508_19983.tendsto_sub_critDelta_oneDirectional`,
    `Papers.arxiv_2508_19983.neg_log_oneDirectional_pos_iff`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 8.3: dephosphorylation-modified network `\eqref{cycleDelta1}` (line 2119), ODE system
  `\eqref{ODEsalt3}` (line 2123), root $g(\sigma)$, and threshold $\Delta_c$.
- Section 8.4: $\Delta \to \infty$ limit with $\alpha e^\Delta = \gamma$ (lines 2171–2175).

## Formalization Notes

In Section 8.3 (`\eqref{ODEsalt3}`, line 2123), the $dn_S/dt$ equation writes
$-\frac{n_S}{1 - e^{-E}} + e^\sigma \sum_{k=0}^\infty n_k e^{kE}$, whereas mass conservation for
the reaction network `\eqref{cycleDelta1}` (line 2119) requires $-\frac{n_S}{1 - e^{-E}} +
e^\sigma \sum_{k=0}^\infty n_k$; moreover, $\sum_{k=0}^\infty \tilde{n}_k e^{kE}$ diverges on
any nontrivial steady state $\tilde{n}_k = B \tilde{n}_S e^{-kE} + C g(\sigma)^k$
(`dephosphorylationWrittenODE_erratum`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Dephosphorylation Rate Depending on $\Delta$ -/

section DephosphorylationModel

/-- Cycle product ratio for the $\Delta$-dependent dephosphorylation network:
$\frac{e^{-kE} \cdot \alpha \cdot e^\sigma}{e^\sigma \cdot (\alpha e^{E-\Delta}) \cdot
e^{-(k+1)E}}$. -/
noncomputable def dephosphorylationCycleRatio (α E Δ σ : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (-(k : ℝ) * E) * α * Real.exp σ) /
    (Real.exp σ * (α * Real.exp (E - Δ)) * Real.exp (-((k : ℝ) + 1) * E))

/-- The cycle product ratio equals $e^\Delta$ for every cycle $k \in \mathbb{N}$. -/
theorem dephosphorylationCycleRatio_eq_exp {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (k : ℕ) :
    dephosphorylationCycleRatio α E Δ σ k = Real.exp Δ := by
  rw [dephosphorylationCycleRatio]
  have h1 : Real.exp (-(k : ℝ) * E) * Real.exp σ =
      Real.exp (-(k : ℝ) * E + σ) := by rw [← Real.exp_add]
  have h2 : Real.exp σ * Real.exp (E - Δ) * Real.exp (-((k : ℝ) + 1) * E) =
      Real.exp (σ - Δ - (k : ℝ) * E) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-(k : ℝ) * E) * α * Real.exp σ) /
        (Real.exp σ * (α * Real.exp (E - Δ)) * Real.exp (-((k : ℝ) + 1) * E))
      = (α * (Real.exp (-(k : ℝ) * E) * Real.exp σ)) /
          (α * (Real.exp σ * Real.exp (E - Δ) * Real.exp (-((k : ℝ) + 1) * E))) := by ring
    _ = Real.exp (-(k : ℝ) * E + σ) / Real.exp (σ - Δ - (k : ℝ) * E) := by
          rw [h1, h2, mul_div_mul_left _ _ hα]
    _ = Real.exp Δ := by
          rw [← Real.exp_sub]
          congr 1
          ring

/-- Trace coefficient $s_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) =
1 + e^{\Delta - E} + \frac{e^{\sigma + \Delta - E}}{\alpha}$ of the dephosphorylation-model
characteristic quadratic. -/
noncomputable def dephosphorylationSumS (α E Δ σ : ℝ) : ℝ :=
  1 + Real.exp (Δ - E) + Real.exp (σ + Δ - E) / α

/-- Discriminant $s_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)^2 - 4 e^{\Delta - E}$ of the
dephosphorylation-model characteristic quadratic. -/
noncomputable def dephosphorylationDisc (α E Δ σ : ℝ) : ℝ :=
  dephosphorylationSumS α E Δ σ ^ 2 - 4 * Real.exp (Δ - E)

private lemma dephosphorylationDisc_eq_sq_add (α E Δ σ : ℝ) :
    dephosphorylationDisc α E Δ σ =
      (Real.exp (Δ - E) - 1 + Real.exp (σ + Δ - E) / α) ^ 2 +
        4 * (Real.exp (σ + Δ - E) / α) := by
  rw [dephosphorylationDisc, dephosphorylationSumS]
  ring

private lemma dephosphorylationDisc_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    0 < dephosphorylationDisc α E Δ σ := by
  rw [dephosphorylationDisc_eq_sq_add]
  positivity

/-- Characteristic spatial decay multiplier $g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$ for
the dephosphorylation-modified network:
$g(\sigma) = \frac{1}{2}\left(1 + e^{\Delta - E} + \frac{e^{\sigma + \Delta - E}}{\alpha} -
\sqrt{\left(1 + e^{\Delta - E} + \frac{e^{\sigma + \Delta - E}}{\alpha}\right)^2 -
4 e^{\Delta - E}}\right)$. -/
noncomputable def dephosphorylationRootG (α E Δ σ : ℝ) : ℝ :=
  (dephosphorylationSumS α E Δ σ - Real.sqrt (dephosphorylationDisc α E Δ σ)) / 2

theorem dephosphorylationRootG_def (α E Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ =
      (1 + Real.exp (Δ - E) + Real.exp (σ + Δ - E) / α -
        Real.sqrt ((1 + Real.exp (Δ - E) + Real.exp (σ + Δ - E) / α) ^ 2 -
          4 * Real.exp (Δ - E))) / 2 :=
  rfl

/-- Rationalized form
$g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) = \frac{2 e^{\Delta - E}}
{s_{\mathrm{dep}}(\Delta, \sigma) +
\sqrt{s_{\mathrm{dep}}(\Delta, \sigma)^2 - 4 e^{\Delta - E}}}$. -/
theorem dephosphorylationRootG_eq_div {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ =
      2 * Real.exp (Δ - E) /
        (dephosphorylationSumS α E Δ σ + Real.sqrt (dephosphorylationDisc α E Δ σ)) := by
  have hsq : Real.sqrt (dephosphorylationDisc α E Δ σ) ^ 2 = dephosphorylationDisc α E Δ σ :=
    Real.sq_sqrt (dephosphorylationDisc_pos hα E Δ σ).le
  have hden : dephosphorylationSumS α E Δ σ + Real.sqrt (dephosphorylationDisc α E Δ σ) ≠ 0 := by
    have h1 : 0 < dephosphorylationSumS α E Δ σ := by rw [dephosphorylationSumS]; positivity
    have h2 : 0 ≤ Real.sqrt (dephosphorylationDisc α E Δ σ) := Real.sqrt_nonneg _
    linarith
  rw [dephosphorylationRootG]
  field_simp
  nlinarith [hsq,
    show dephosphorylationDisc α E Δ σ = dephosphorylationSumS α E Δ σ ^ 2 - 4 * Real.exp (Δ - E)
      from rfl]

/-- Strict positivity $0 < g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$ for all $\alpha > 0$
and $\Delta \in \mathbb{R}$. -/
theorem dephosphorylationRootG_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    0 < dephosphorylationRootG α E Δ σ := by
  rw [dephosphorylationRootG_eq_div hα]
  have h1 : 0 < dephosphorylationSumS α E Δ σ := by rw [dephosphorylationSumS]; positivity
  have h2 : 0 ≤ Real.sqrt (dephosphorylationDisc α E Δ σ) := Real.sqrt_nonneg _
  positivity

/-- Strict upper bound $g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) < 1$ for all $\alpha > 0$
and all $\Delta \in \mathbb{R}$. -/
theorem dephosphorylationRootG_lt_one {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ < 1 := by
  rw [dephosphorylationRootG, div_lt_one (by norm_num), sub_lt_comm]
  by_cases hle : dephosphorylationSumS α E Δ σ - 2 ≤ 0
  · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (dephosphorylationDisc_pos hα E Δ σ))
  · push Not at hle
    rw [← Real.sqrt_sq hle.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [dephosphorylationDisc, dephosphorylationSumS]
    have hpos : 0 < 4 * (Real.exp (σ + Δ - E) / α) := by positivity
    nlinarith

/-- Strict upper bound $g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) < e^{\Delta - E}$ for all
$\alpha > 0$ and all $E, \Delta, \sigma \in \mathbb{R}$. -/
theorem dephosphorylationRootG_lt_exp_sub {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ < Real.exp (Δ - E) := by
  rw [dephosphorylationRootG, div_lt_iff₀ (by norm_num), sub_lt_comm]
  by_cases hle : dephosphorylationSumS α E Δ σ - Real.exp (Δ - E) * 2 ≤ 0
  · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (dephosphorylationDisc_pos hα E Δ σ))
  · push Not at hle
    rw [← Real.sqrt_sq hle.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [dephosphorylationDisc, dephosphorylationSumS]
    have hpos : 0 < 4 * Real.exp (Δ - E) * (Real.exp (σ + Δ - E) / α) := by positivity
    nlinarith

/-- Strict anti-monotonicity of $g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$ in $\sigma$ for any
fixed $\Delta \in \mathbb{R}$. -/
theorem strictAnti_dephosphorylationRootG {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    StrictAnti (dephosphorylationRootG α E Δ) := by
  intro σ₁ σ₂ hσ
  rw [dephosphorylationRootG_eq_div hα, dephosphorylationRootG_eq_div hα]
  have hs1 : 0 < dephosphorylationSumS α E Δ σ₁ := by rw [dephosphorylationSumS]; positivity
  have hs_lt : dephosphorylationSumS α E Δ σ₁ < dephosphorylationSumS α E Δ σ₂ := by
    rw [dephosphorylationSumS, dephosphorylationSumS]
    have hexp : Real.exp (σ₁ + Δ - E) < Real.exp (σ₂ + Δ - E) := Real.exp_lt_exp.mpr (by linarith)
    have hdiv : Real.exp (σ₁ + Δ - E) / α < Real.exp (σ₂ + Δ - E) / α :=
      div_lt_div_of_pos_right hexp hα
    linarith
  have hd_lt : dephosphorylationDisc α E Δ σ₁ < dephosphorylationDisc α E Δ σ₂ := by
    rw [dephosphorylationDisc, dephosphorylationDisc]
    nlinarith
  have hsqrt_lt :
      Real.sqrt (dephosphorylationDisc α E Δ σ₁) < Real.sqrt (dephosphorylationDisc α E Δ σ₂) :=
    Real.sqrt_lt_sqrt (dephosphorylationDisc_pos hα E Δ σ₁).le hd_lt
  have hden1 : 0 < dephosphorylationSumS α E Δ σ₁ + Real.sqrt (dephosphorylationDisc α E Δ σ₁) :=
    add_pos hs1 (Real.sqrt_pos.mpr (dephosphorylationDisc_pos hα E Δ σ₁))
  exact div_lt_div_of_pos_left (by positivity) hden1 (add_lt_add hs_lt hsqrt_lt)

/-- Strict monotonicity of the dephosphorylation-model decay rate
$-\log g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$ with respect to $\sigma$. -/
theorem strictMono_dephosphorylationDecayRate {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    StrictMono (fun σ ↦ -Real.log (dephosphorylationRootG α E Δ σ)) := fun _ σ₂ hσ ↦
  neg_lt_neg (Real.log_lt_log (dephosphorylationRootG_pos hα E Δ σ₂)
    (strictAnti_dephosphorylationRootG hα E Δ hσ))

/-- Quadratic equation satisfied by $g = g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$:
$\alpha e^{E - \Delta} g^2 - (e^\sigma + \alpha e^{E - \Delta} + \alpha) g + \alpha = 0$. -/
theorem dephosphorylationRootG_quadratic {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    α * Real.exp (E - Δ) * dephosphorylationRootG α E Δ σ ^ 2 -
      (Real.exp σ + α * Real.exp (E - Δ) + α) * dephosphorylationRootG α E Δ σ + α = 0 := by
  have hsq : Real.sqrt (dephosphorylationDisc α E Δ σ) ^ 2 = dephosphorylationDisc α E Δ σ :=
    Real.sq_sqrt (dephosphorylationDisc_pos hα E Δ σ).le
  have hg_quad : dephosphorylationRootG α E Δ σ ^ 2 -
      dephosphorylationSumS α E Δ σ * dephosphorylationRootG α E Δ σ + Real.exp (Δ - E) = 0 := by
    rw [dephosphorylationRootG]
    have h1 : ((dephosphorylationSumS α E Δ σ -
        Real.sqrt (dephosphorylationDisc α E Δ σ)) / 2) ^ 2 -
        dephosphorylationSumS α E Δ σ *
          ((dephosphorylationSumS α E Δ σ - Real.sqrt (dephosphorylationDisc α E Δ σ)) / 2) +
        Real.exp (Δ - E) =
        (Real.sqrt (dephosphorylationDisc α E Δ σ) ^ 2 -
          (dephosphorylationSumS α E Δ σ ^ 2 - 4 * Real.exp (Δ - E))) / 4 := by ring
    rw [h1, hsq, ← dephosphorylationDisc, sub_self, zero_div]
  have hEΔ1 : Real.exp (E - Δ) * Real.exp (Δ - E) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hEΔ2 : Real.exp (E - Δ) * Real.exp (σ + Δ - E) = Real.exp σ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum_eq : α * Real.exp (E - Δ) * dephosphorylationSumS α E Δ σ =
      Real.exp σ + α * Real.exp (E - Δ) + α := by
    rw [dephosphorylationSumS]
    field_simp [hα.ne']
    linear_combination α * hEΔ1 + hEΔ2
  linear_combination
    α * Real.exp (E - Δ) * hg_quad + dephosphorylationRootG α E Δ σ * hsum_eq - α * hEΔ1

private lemma dephosphorylationRootG_lt_secondRoot {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ < Real.exp (Δ - E) / dephosphorylationRootG α E Δ σ := by
  have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
  have hsq : Real.sqrt (dephosphorylationDisc α E Δ σ) ^ 2 = dephosphorylationDisc α E Δ σ :=
    Real.sq_sqrt (dephosphorylationDisc_pos hα E Δ σ).le
  have hdisc : dephosphorylationDisc α E Δ σ =
      dephosphorylationSumS α E Δ σ ^ 2 - 4 * Real.exp (Δ - E) := rfl
  have hprod : dephosphorylationRootG α E Δ σ *
      ((dephosphorylationSumS α E Δ σ + Real.sqrt (dephosphorylationDisc α E Δ σ)) / 2) =
      Real.exp (Δ - E) := by
    rw [dephosphorylationRootG]
    linear_combination (-hsq - hdisc) / 4
  have hdiv : Real.exp (Δ - E) / dephosphorylationRootG α E Δ σ =
      (dephosphorylationSumS α E Δ σ + Real.sqrt (dephosphorylationDisc α E Δ σ)) / 2 :=
    (div_eq_iff hg_pos.ne').mpr (by rw [mul_comm, hprod])
  rw [hdiv, dephosphorylationRootG]
  have hsqrt : 0 < Real.sqrt (dephosphorylationDisc α E Δ σ) :=
    Real.sqrt_pos.mpr (dephosphorylationDisc_pos hα E Δ σ)
  linarith

/-- Strict bound $g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) < e^\Delta$ for all
$\alpha, E > 0$ and all $\Delta, \sigma \in \mathbb{R}$. -/
private lemma dephosphorylationRootG_lt_exp_delta {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) :
    dephosphorylationRootG α E Δ σ < Real.exp Δ := by
  by_cases hΔ : 0 ≤ Δ
  · exact (dephosphorylationRootG_lt_one hα E Δ σ).trans_le (Real.one_le_exp hΔ)
  · push Not at hΔ
    by_contra! hle
    let g := dephosphorylationRootG α E Δ σ
    have hg_pos : 0 < g := dephosphorylationRootG_pos hα E Δ σ
    have h2root : g < Real.exp (Δ - E) / g := dephosphorylationRootG_lt_secondRoot hα E Δ σ
    have hquad := dephosphorylationRootG_quadratic hα E Δ σ
    have hEΔ1 : Real.exp (E - Δ) * Real.exp (Δ - E) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hEΔ2 : Real.exp (E - Δ) * Real.exp Δ = Real.exp E := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hEΔ3 : Real.exp (E - Δ) * Real.exp Δ ^ 2 = Real.exp E * Real.exp Δ := by
      rw [sq, ← mul_assoc, hEΔ2]
    have hQ_neg : α * Real.exp (E - Δ) * Real.exp Δ ^ 2 -
        (Real.exp σ + α * Real.exp (E - Δ) + α) * Real.exp Δ + α < 0 := by
      have hEq : α * Real.exp (E - Δ) * Real.exp Δ ^ 2 -
          (Real.exp σ + α * Real.exp (E - Δ) + α) * Real.exp Δ + α =
          α * (Real.exp E - 1) * (Real.exp Δ - 1) - Real.exp σ * Real.exp Δ := by
        linear_combination α * hEΔ3 - α * hEΔ2
      rw [hEq]
      have h1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
      have h2 : Real.exp Δ - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hΔ)
      have h3 : α * (Real.exp E - 1) * (Real.exp Δ - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hα h1) h2
      have h4 : 0 < Real.exp σ * Real.exp Δ := by positivity
      linarith
    have hQ_fac : α * Real.exp (E - Δ) * ((Real.exp Δ - g) * (Real.exp Δ - Real.exp (Δ - E) / g)) =
        α * Real.exp (E - Δ) * Real.exp Δ ^ 2 -
          (Real.exp σ + α * Real.exp (E - Δ) + α) * Real.exp Δ + α := by
      field_simp [hg_pos.ne']
      linear_combination α * (g - Real.exp Δ) * hEΔ1 - Real.exp Δ * hquad
    have hfac_nonneg : 0 ≤ (Real.exp Δ - g) * (Real.exp Δ - Real.exp (Δ - E) / g) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hle.trans_lt h2root).le)
    have hQ_nonneg : 0 ≤ α * Real.exp (E - Δ) *
        ((Real.exp Δ - g) * (Real.exp Δ - Real.exp (Δ - E) / g)) :=
      mul_nonneg (mul_pos hα (Real.exp_pos _)).le hfac_nonneg
    linarith

/-- Characteristic denominator $P_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) =
e^\sigma + \alpha e^{E - \Delta} + \alpha - \alpha e^{-\Delta} - \alpha e^E$ for the
dephosphorylation-modified steady-state equations. -/
noncomputable def dephosphorylationDenomP (α E Δ σ : ℝ) : ℝ :=
  Real.exp σ + α * Real.exp (E - Δ) + α - α * Real.exp (-Δ) - α * Real.exp E

private lemma dephosphorylationDenomP_eq_factor {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    let g := dephosphorylationRootG α E Δ σ
    dephosphorylationDenomP α E Δ σ =
      α * Real.exp (E - Δ) * (Real.exp (-E) - g) * (Real.exp Δ / g - 1) := by
  intro g
  have hg_pos : 0 < g := dephosphorylationRootG_pos hα E Δ σ
  have hquad := dephosphorylationRootG_quadratic hα E Δ σ
  have h1 : Real.exp (E - Δ) * Real.exp (-E) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (E - Δ) * Real.exp Δ = Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (E - Δ) * Real.exp (-E) * Real.exp Δ = 1 := by
    rw [h1, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [dephosphorylationDenomP]
  field_simp [hg_pos.ne']
  calc
    (Real.exp σ + α * Real.exp (E - Δ) + α - α * Real.exp (-Δ) - α * Real.exp E) * g
      = (Real.exp σ + α * Real.exp (E - Δ) + α) * g -
          α * (Real.exp (E - Δ) * Real.exp (-E)) * g -
          α * (Real.exp (E - Δ) * Real.exp Δ) * g := by rw [h1, h2]; ring
    _ = α * Real.exp (E - Δ) * g ^ 2 + α -
          α * (Real.exp (E - Δ) * Real.exp (-E)) * g -
          α * (Real.exp (E - Δ) * Real.exp Δ) * g := by linarith [hquad]
    _ = α * Real.exp (E - Δ) * (Real.exp (-E) - g) * (Real.exp Δ - g) := by
          linear_combination -α * h3

private lemma dephosphorylationDenomP_ne_zero {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hne : dephosphorylationRootG α E Δ σ ≠ Real.exp (-E)) :
    dephosphorylationDenomP α E Δ σ ≠ 0 := by
  let g := dephosphorylationRootG α E Δ σ
  have hg_pos : 0 < g := dephosphorylationRootG_pos hα E Δ σ
  rw [dephosphorylationDenomP_eq_factor hα]
  have hfac1 : Real.exp (-E) - g ≠ 0 := sub_ne_zero.mpr hne.symm
  have hfac2 : Real.exp Δ / g - 1 ≠ 0 :=
    (sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα.ne' (Real.exp_pos (E - Δ)).ne') hfac1) hfac2

private lemma dephosphorylationDenomP_eq_threshold {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) :
    dephosphorylationDenomP α E Δ σ =
      α * (Real.exp E - 1) *
        (Real.exp (σ - E) / (α * (1 - Real.exp (-E))) - (1 - Real.exp (-Δ))) := by
  have h1 : Real.exp E - 1 = Real.exp E * (1 - Real.exp (-E)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp E * Real.exp (σ - E) = Real.exp σ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp E * Real.exp (-Δ) = Real.exp (E - Δ) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have h4 : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1mE : 1 - Real.exp (-E) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))).ne'
  rw [dephosphorylationDenomP, h1]
  field_simp [hα.ne', h1mE]
  linear_combination -h2 - α * h3 - α * (1 - Real.exp (-Δ)) * h4

/-- Critical lack of detailed balance $\Delta_c^{\mathrm{dep}}(\alpha, E, \sigma) =
\log\left(\frac{1}{1 - \frac{e^{\sigma - E}}{\alpha(1 - e^{-E})}}\right)$ for the
dephosphorylation-modified network when $\frac{e^{\sigma - E}}{\alpha(1 - e^{-E})} < 1$. -/
noncomputable def dephosphorylationCritDelta (α E σ : ℝ) : ℝ :=
  Real.log (1 / (1 - Real.exp (σ - E) / (α * (1 - Real.exp (-E)))))

theorem dephosphorylationCritDelta_pos {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (σ : ℝ)
    (hlt : Real.exp (σ - E) / (α * (1 - Real.exp (-E))) < 1) :
    0 < dephosphorylationCritDelta α E σ := by
  rw [dephosphorylationCritDelta]
  refine Real.log_pos (one_lt_one_div (sub_pos.mpr hlt) ?_)
  have h1mE : 0 < 1 - Real.exp (-E) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))
  have hpos : 0 < Real.exp (σ - E) / (α * (1 - Real.exp (-E))) := by positivity
  linarith

private lemma dephosphorylation_exp_neg_critDelta (α E σ : ℝ)
    (hlt : Real.exp (σ - E) / (α * (1 - Real.exp (-E))) < 1) :
    1 - Real.exp (-dephosphorylationCritDelta α E σ) =
      Real.exp (σ - E) / (α * (1 - Real.exp (-E))) := by
  have hden_pos : 0 < 1 - Real.exp (σ - E) / (α * (1 - Real.exp (-E))) := sub_pos.mpr hlt
  rw [dephosphorylationCritDelta, Real.exp_neg, Real.exp_log (one_div_pos.mpr hden_pos),
    one_div, inv_inv]
  ring

private lemma dephosphorylationRootG_lt_exp_neg_of_denomP_pos {α E : ℝ} (hα : 0 < α)
    (hE : 0 < E) (Δ σ : ℝ) (hP : 0 < dephosphorylationDenomP α E Δ σ) :
    dephosphorylationRootG α E Δ σ < Real.exp (-E) := by
  rw [dephosphorylationDenomP_eq_factor hα] at hP
  have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
  have hpre : 0 < α * Real.exp (E - Δ) := mul_pos hα (Real.exp_pos _)
  have hfac2 : 0 < Real.exp Δ / dephosphorylationRootG α E Δ σ - 1 :=
    sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))
  have hfac1 : 0 < Real.exp (-E) - dephosphorylationRootG α E Δ σ := by
    by_contra! hle
    have hnonpos : α * Real.exp (E - Δ) * (Real.exp (-E) - dephosphorylationRootG α E Δ σ) *
        (Real.exp Δ / dephosphorylationRootG α E Δ σ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpre.le hle) hfac2.le
    linarith
  exact sub_pos.mp hfac1

/-- First half of the dephosphorylation-model phase dichotomy: when
$\frac{e^{\sigma - E}}{\alpha(1 - e^{-E})} \ge 1$,
$g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma) < e^{-E}$ for **all** $\Delta \in \mathbb{R}$,
so no critical $\Delta_c$ exists and the decay exponent $E$ is independent of $\sigma$. -/
theorem dephosphorylationRootG_lt_exp_neg_of_ge {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hge : 1 ≤ Real.exp (σ - E) / (α * (1 - Real.exp (-E)))) :
    dephosphorylationRootG α E Δ σ < Real.exp (-E) := by
  refine dephosphorylationRootG_lt_exp_neg_of_denomP_pos hα hE Δ σ ?_
  rw [dephosphorylationDenomP_eq_threshold hα hE]
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hΔ : 1 - Real.exp (-Δ) < 1 := sub_lt_self 1 (Real.exp_pos (-Δ))
  exact mul_pos (mul_pos hα hE1) (by linarith)

/-- Second half of the dephosphorylation-model phase dichotomy: when
$\frac{e^{\sigma - E}}{\alpha(1 - e^{-E})} < 1$, $\Delta_c^{\mathrm{dep}} > 0$ separates
$\Delta < \Delta_c^{\mathrm{dep}}$ ($g_{\mathrm{dep}} < e^{-E}$, $\sigma$-independent exponent
$E$) from $\Delta > \Delta_c^{\mathrm{dep}}$ ($e^{-E} < g_{\mathrm{dep}} < 1$, strictly
$\sigma$-monotone exponent $-\log g_{\mathrm{dep}} < E$). -/
theorem dephosphorylationRootG_lt_exp_neg_iff_of_lt {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) (hlt : Real.exp (σ - E) / (α * (1 - Real.exp (-E))) < 1) :
    (dephosphorylationRootG α E Δ σ < Real.exp (-E) ↔ Δ < dephosphorylationCritDelta α E σ) ∧
    (Real.exp (-E) < dephosphorylationRootG α E Δ σ ↔ dephosphorylationCritDelta α E σ < Δ) := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hcrit_eq := dephosphorylation_exp_neg_critDelta α E σ hlt
  have hP_eq : dephosphorylationDenomP α E Δ σ =
      α * (Real.exp E - 1) * (Real.exp (-Δ) - Real.exp (-dephosphorylationCritDelta α E σ)) := by
    rw [dephosphorylationDenomP_eq_threshold hα hE, ← hcrit_eq]
    ring
  have hP_pos_iff : 0 < dephosphorylationDenomP α E Δ σ ↔ Δ < dephosphorylationCritDelta α E σ := by
    rw [hP_eq, mul_pos_iff_of_pos_left (mul_pos hα hE1), sub_pos, Real.exp_lt_exp]
    constructor <;> intro h <;> linarith
  have hP_neg_iff : dephosphorylationDenomP α E Δ σ < 0 ↔ dephosphorylationCritDelta α E σ < Δ := by
    rw [hP_eq]
    have hc : 0 < α * (Real.exp E - 1) := mul_pos hα hE1
    constructor
    · intro h
      have hsub : Real.exp (-Δ) - Real.exp (-dephosphorylationCritDelta α E σ) < 0 := by
        by_contra! hle
        linarith [mul_nonneg hc.le hle]
      have hexp : Real.exp (-Δ) < Real.exp (-dephosphorylationCritDelta α E σ) := sub_neg.mp hsub
      linarith [Real.exp_lt_exp.mp hexp]
    · intro h
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hsub : Δ < dephosphorylationCritDelta α E σ →
      dephosphorylationRootG α E Δ σ < Real.exp (-E) :=
    fun h ↦ dephosphorylationRootG_lt_exp_neg_of_denomP_pos hα hE Δ σ (hP_pos_iff.mpr h)
  have hsup : dephosphorylationCritDelta α E σ < Δ →
      Real.exp (-E) < dephosphorylationRootG α E Δ σ := by
    intro h
    have hP_neg : dephosphorylationDenomP α E Δ σ < 0 := hP_neg_iff.mpr h
    rw [dephosphorylationDenomP_eq_factor hα] at hP_neg
    have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
    have hfac2 : 0 < Real.exp Δ / dephosphorylationRootG α E Δ σ - 1 :=
      sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))
    have hpre : 0 < α * Real.exp (E - Δ) := mul_pos hα (Real.exp_pos _)
    have hfac1 : Real.exp (-E) - dephosphorylationRootG α E Δ σ < 0 := by
      by_contra! hle
      have hnonneg : 0 ≤ α * Real.exp (E - Δ) * (Real.exp (-E) - dephosphorylationRootG α E Δ σ) *
          (Real.exp Δ / dephosphorylationRootG α E Δ σ - 1) :=
        mul_nonneg (mul_nonneg hpre.le hle) hfac2.le
      linarith
    exact sub_neg.mp hfac1
  have heq : Δ = dephosphorylationCritDelta α E σ →
      dephosphorylationRootG α E Δ σ = Real.exp (-E) := by
    rintro rfl
    have hP0 : dephosphorylationDenomP α E (dephosphorylationCritDelta α E σ) σ = 0 := by
      rw [hP_eq, sub_self, mul_zero]
    rw [dephosphorylationDenomP_eq_factor hα] at hP0
    have hg_pos : 0 < dephosphorylationRootG α E (dephosphorylationCritDelta α E σ) σ :=
      dephosphorylationRootG_pos hα E _ σ
    have hfac2 : Real.exp (dephosphorylationCritDelta α E σ) /
        dephosphorylationRootG α E (dephosphorylationCritDelta α E σ) σ - 1 ≠ 0 :=
      (sub_pos.mpr ((one_lt_div hg_pos).mpr
        (dephosphorylationRootG_lt_exp_delta hα hE _ σ))).ne'
    have hpre : α * Real.exp (E - dephosphorylationCritDelta α E σ) ≠ 0 :=
      (mul_pos hα (Real.exp_pos _)).ne'
    rcases mul_eq_zero.mp hP0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · exact absurd h11 hpre
      · exact (sub_eq_zero.mp h12).symm
    · exact absurd h2 hfac2
  refine ⟨⟨fun h ↦ ?_, hsub⟩, ⟨fun h ↦ ?_, hsup⟩⟩
  · rcases lt_trichotomy Δ (dephosphorylationCritDelta α E σ) with h1 | h1 | h1
    · exact h1
    · rw [heq h1] at h; exact absurd h (lt_irrefl _)
    · have := hsup h1; linarith
  · rcases lt_trichotomy Δ (dephosphorylationCritDelta α E σ) with h1 | h1 | h1
    · have := hsub h1; linarith
    · rw [heq h1] at h; exact absurd h (lt_irrefl _)
    · exact h1

/-- Free-ligand mass-conserving steady-state residual for the dephosphorylation-modified network:
$-\frac{n_S}{1 - e^{-E}} + e^\sigma \sum_{k=0}^\infty n_k$. -/
noncomputable def dephosphorylationSteadyS (E σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  - nS / (1 - Real.exp (-E)) + Real.exp σ * ∑' k : ℕ, n k

/-- Boundary steady-state residual at $k = 0$ for the dephosphorylation-modified network:
$n_S - e^\sigma n_0 + \alpha e^{E - \Delta} n_1 - \alpha n_0$. -/
noncomputable def dephosphorylationSteadyZero (α E Δ σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  nS - Real.exp σ * n 0 + α * Real.exp (E - Δ) * n 1 - α * n 0

/-- Interior steady-state residual at $k \ge 1$ for the dephosphorylation-modified network:
$n_S e^{-kE} - (e^\sigma + \alpha e^{E-\Delta} + \alpha) n_k + \alpha e^{E-\Delta} n_{k+1} +
\alpha n_{k-1}$. -/
noncomputable def dephosphorylationSteadyRec (α E Δ σ nS : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  nS * Real.exp (-(k : ℝ) * E) -
    (Real.exp σ + α * Real.exp (E - Δ) + α) * n k +
    α * Real.exp (E - Δ) * n (k + 1) + α * n (k - 1)

/-- Particular-mode coefficient $B_{\mathrm{dep}} = \frac{1}{P_{\mathrm{dep}}(\alpha, E, \Delta,
\sigma)}$ for the dephosphorylation-modified steady-state sequence. -/
noncomputable def dephosphorylationCoeffB (α E Δ σ : ℝ) : ℝ :=
  1 / dephosphorylationDenomP α E Δ σ

/-- Homogeneous-mode coefficient $C_{\mathrm{dep}} =
\frac{B_{\mathrm{dep}} g_{\mathrm{dep}} (1 - e^\Delta)}{e^{\Delta - E} - g_{\mathrm{dep}}}$
for the dephosphorylation-modified steady-state sequence. -/
noncomputable def dephosphorylationCoeffC (α E Δ σ : ℝ) : ℝ :=
  dephosphorylationCoeffB α E Δ σ * dephosphorylationRootG α E Δ σ * (1 - Real.exp Δ) /
    (Real.exp (Δ - E) - dephosphorylationRootG α E Δ σ)

/-- Explicit steady-state sequence $\tilde{n}_k = B_{\mathrm{dep}} \tilde{n}_S e^{-kE} +
C_{\mathrm{dep}} \tilde{n}_S g_{\mathrm{dep}}(\sigma, \Delta)^k$ for the
dephosphorylation-modified network. -/
noncomputable def dephosphorylationSteadySeq (α E Δ σ nS : ℝ) (k : ℕ) : ℝ :=
  dephosphorylationCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * E) +
    dephosphorylationCoeffC α E Δ σ * nS * dephosphorylationRootG α E Δ σ ^ k

theorem dephosphorylationCoeffB_pos_of_lt {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hlt : dephosphorylationRootG α E Δ σ < Real.exp (-E)) :
    0 < dephosphorylationCoeffB α E Δ σ := by
  rw [dephosphorylationCoeffB, one_div_pos, dephosphorylationDenomP_eq_factor hα]
  have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
  have h1 : 0 < Real.exp (-E) - dephosphorylationRootG α E Δ σ := sub_pos.mpr hlt
  have h2 : 0 < Real.exp Δ / dephosphorylationRootG α E Δ σ - 1 :=
    sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))
  positivity

theorem dephosphorylationCoeffC_pos_of_gt {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    (hlt : Real.exp (σ - E) / (α * (1 - Real.exp (-E))) < 1)
    (hgt : dephosphorylationCritDelta α E σ < Δ) :
    0 < dephosphorylationCoeffC α E Δ σ := by
  have hΔ : 0 < Δ := (dephosphorylationCritDelta_pos hα hE σ hlt).trans hgt
  have hg_gt : Real.exp (-E) < dephosphorylationRootG α E Δ σ :=
    (dephosphorylationRootG_lt_exp_neg_iff_of_lt hα hE Δ σ hlt).2.mpr hgt
  have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
  have hP_neg : dephosphorylationDenomP α E Δ σ < 0 := by
    rw [dephosphorylationDenomP_eq_factor hα]
    have h1 : Real.exp (-E) - dephosphorylationRootG α E Δ σ < 0 := sub_neg.mpr hg_gt
    have h2 : 0 < Real.exp Δ / dephosphorylationRootG α E Δ σ - 1 :=
      sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))
    have hpre : 0 < α * Real.exp (E - Δ) := mul_pos hα (Real.exp_pos _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre h1) h2
  have hB_neg : dephosphorylationCoeffB α E Δ σ < 0 := one_div_neg.mpr hP_neg
  have h1Δ : 1 - Real.exp Δ < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hΔ)
  have hden : 0 < Real.exp (Δ - E) - dephosphorylationRootG α E Δ σ :=
    sub_pos.mpr (dephosphorylationRootG_lt_exp_sub hα E Δ σ)
  rw [dephosphorylationCoeffC]
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hB_neg hg_pos) h1Δ) hden

/-- Exact steady-state boundary equation at $k = 0$ for `dephosphorylationSteadySeq`. -/
theorem dephosphorylationSteadySeq_zero {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ nS : ℝ)
    (hne : dephosphorylationRootG α E Δ σ ≠ Real.exp (-E)) :
    dephosphorylationSteadyZero α E Δ σ nS (dephosphorylationSteadySeq α E Δ σ nS) = 0 := by
  let g := dephosphorylationRootG α E Δ σ
  let P := dephosphorylationDenomP α E Δ σ
  have hEΔg : Real.exp (Δ - E) - g ≠ 0 :=
    (sub_pos.mpr (dephosphorylationRootG_lt_exp_sub hα E Δ σ)).ne'
  have hP_ne : P ≠ 0 := dephosphorylationDenomP_ne_zero hα hE Δ σ hne
  have hquad := dephosphorylationRootG_quadratic hα E Δ σ
  have hEΔ_prev : Real.exp (E - Δ) * Real.exp (-E) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEΔ_inv : Real.exp (E - Δ) * Real.exp (Δ - E) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hEΔ_mul : Real.exp (E - Δ) * Real.exp Δ = Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [dephosphorylationSteadyZero]
  simp only [dephosphorylationSteadySeq, dephosphorylationCoeffB, dephosphorylationCoeffC,
    CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, pow_zero, Nat.cast_one,
    neg_one_mul, pow_one]
  change nS - Real.exp σ *
      (1 / P * nS + 1 / P * g * (1 - Real.exp Δ) / (Real.exp (Δ - E) - g) * nS) +
      α * Real.exp (E - Δ) * (1 / P * nS * Real.exp (-E) +
        1 / P * g * (1 - Real.exp Δ) / (Real.exp (Δ - E) - g) * nS * g) -
      α * (1 / P * nS + 1 / P * g * (1 - Real.exp Δ) / (Real.exp (Δ - E) - g) * nS) = 0
  have hP_def : P = Real.exp σ + α * Real.exp (E - Δ) + α - α * Real.exp (-Δ) - α * Real.exp E :=
    rfl
  field_simp [hP_ne, hEΔg]
  rw [mul_zero]
  linear_combination nS * (Real.exp (Δ - E) - g) * hP_def +
    nS * α * (Real.exp (Δ - E) - g) * hEΔ_prev +
    nS * α * (Real.exp (Δ - E) - g) * hEΔ_mul +
    nS * α * (1 - Real.exp Δ) * hEΔ_inv +
    nS * (1 - Real.exp Δ) * hquad

/-- Exact steady-state interior recurrence for all $k \ge 1$ for `dephosphorylationSteadySeq`. -/
theorem dephosphorylationSteadySeq_rec {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ nS : ℝ)
    (hne : dephosphorylationRootG α E Δ σ ≠ Real.exp (-E)) {k : ℕ} (hk : 1 ≤ k) :
    dephosphorylationSteadyRec α E Δ σ nS (dephosphorylationSteadySeq α E Δ σ nS) k = 0 := by
  let g := dephosphorylationRootG α E Δ σ
  let P := dephosphorylationDenomP α E Δ σ
  have hP_ne : P ≠ 0 := dephosphorylationDenomP_ne_zero hα hE Δ σ hne
  have hquad := dephosphorylationRootG_quadratic hα E Δ σ
  have hk1_exp : Real.exp (-((k + 1 : ℕ) : ℝ) * E) =
      Real.exp (-(k : ℝ) * E) * Real.exp (-E) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hkm1_exp : Real.exp (-((k - 1 : ℕ) : ℝ) * E) =
      Real.exp (-(k : ℝ) * E) * Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    rw [Nat.cast_pred hk]
    ring
  have hEΔ_prev : Real.exp (E - Δ) * Real.exp (-E) = Real.exp (-Δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hk1_pow : g ^ (k + 1) = g ^ k * g := pow_succ g k
  have hkm1_pow : g ^ k = g ^ (k - 1) * g := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [dephosphorylationSteadyRec]
  simp only [dephosphorylationSteadySeq, dephosphorylationCoeffB]
  rw [hk1_exp, hkm1_exp, hk1_pow, hkm1_pow]
  change nS * Real.exp (-(k : ℝ) * E) -
      (Real.exp σ + α * Real.exp (E - Δ) + α) *
        (1 / P * nS * Real.exp (-(k : ℝ) * E) +
          dephosphorylationCoeffC α E Δ σ * nS * (g ^ (k - 1) * g)) +
      α * Real.exp (E - Δ) *
        (1 / P * nS * (Real.exp (-(k : ℝ) * E) * Real.exp (-E)) +
          dephosphorylationCoeffC α E Δ σ * nS * (g ^ (k - 1) * g * g)) +
      α * (1 / P * nS * (Real.exp (-(k : ℝ) * E) * Real.exp E) +
        dephosphorylationCoeffC α E Δ σ * nS * g ^ (k - 1)) = 0
  have hP_def : P = Real.exp σ + α * Real.exp (E - Δ) + α - α * Real.exp (-Δ) - α * Real.exp E :=
    rfl
  calc
    nS * Real.exp (-(k : ℝ) * E) -
        (Real.exp σ + α * Real.exp (E - Δ) + α) *
          (1 / P * nS * Real.exp (-(k : ℝ) * E) +
            dephosphorylationCoeffC α E Δ σ * nS * (g ^ (k - 1) * g)) +
        α * Real.exp (E - Δ) *
          (1 / P * nS * (Real.exp (-(k : ℝ) * E) * Real.exp (-E)) +
            dephosphorylationCoeffC α E Δ σ * nS * (g ^ (k - 1) * g * g)) +
        α * (1 / P * nS * (Real.exp (-(k : ℝ) * E) * Real.exp E) +
          dephosphorylationCoeffC α E Δ σ * nS * g ^ (k - 1))
      = nS * Real.exp (-(k : ℝ) * E) *
          (1 - (Real.exp σ + α * Real.exp (E - Δ) + α -
            α * (Real.exp (E - Δ) * Real.exp (-E)) - α * Real.exp E) / P) +
        dephosphorylationCoeffC α E Δ σ * nS * g ^ (k - 1) *
          (α * Real.exp (E - Δ) * g ^ 2 - (Real.exp σ + α * Real.exp (E - Δ) + α) * g + α) := by
          ring
    _ = 0 := by
          rw [hEΔ_prev, ← hP_def, div_self hP_ne, sub_self, mul_zero, zero_add, hquad, mul_zero]

/-- Summability of `dephosphorylationSteadySeq` for all $\alpha, E > 0$ and all
$\Delta \in \mathbb{R}$. -/
theorem dephosphorylationSteadySeq_summable {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ nS : ℝ) :
    Summable (dephosphorylationSteadySeq α E Δ σ nS) := by
  have h1 : Summable (fun k : ℕ ↦
      dephosphorylationCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * E)) := by
    have hcongr : (fun k : ℕ ↦ dephosphorylationCoeffB α E Δ σ * nS * Real.exp (-(k : ℝ) * E)) =
        fun k : ℕ ↦ (dephosphorylationCoeffB α E Δ σ * nS) * (Real.exp (-E)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))).mul_left _
  have h2 : Summable (fun k : ℕ ↦
      dephosphorylationCoeffC α E Δ σ * nS * dephosphorylationRootG α E Δ σ ^ k) :=
    (summable_geometric_of_lt_one (dephosphorylationRootG_pos hα E Δ σ).le
      (dephosphorylationRootG_lt_one hα E Δ σ)).mul_left _
  exact h1.add h2

/-- Exact free-ligand mass-conserving steady-state equation `dephosphorylationSteadyS ... = 0`. -/
theorem dephosphorylationSteadySeq_steadyS {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ nS : ℝ) (hne : dephosphorylationRootG α E Δ σ ≠ Real.exp (-E)) :
    dephosphorylationSteadyS E σ nS (dephosphorylationSteadySeq α E Δ σ nS) = 0 := by
  let n := dephosphorylationSteadySeq α E Δ σ nS
  let F : ℕ → ℝ := fun k ↦ α * (Real.exp (E - Δ) * n (k + 1) - n k)
  have h0 : Real.exp σ * n 0 - nS * Real.exp (-(0 : ℕ) * E) = F 0 := by
    have hz := dephosphorylationSteadySeq_zero hα hE Δ σ nS hne
    rw [dephosphorylationSteadyZero] at hz
    simp only [F, CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one, neg_zero, zero_add]
    linarith
  have hk : ∀ k : ℕ, 1 ≤ k →
      Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * E) = F k - F (k - 1) := by
    intro k hk1
    have hr := dephosphorylationSteadySeq_rec hα hE Δ σ nS hne hk1
    rw [dephosphorylationSteadyRec] at hr
    simp only [F, Nat.sub_add_cancel hk1]
    linarith
  have hsum_K : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), (Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * E)) = F K := by
    intro K
    induction K with
    | zero => simpa using h0
    | @succ K ih =>
      rw [Finset.sum_range_succ, ih, hk (K + 1) (by omega), Nat.add_sub_cancel]
      ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hn_lim := (dephosphorylationSteadySeq_summable hα hE Δ σ nS).tendsto_atTop_zero
    have hn1_lim : Tendsto (fun k : ℕ ↦ n (k + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hn_lim
    have hF_eq : F = fun k : ℕ ↦ α * (Real.exp (E - Δ) * n (k + 1) - n k) := rfl
    rw [hF_eq]
    simpa using ((hn1_lim.const_mul (Real.exp (E - Δ))).sub hn_lim).const_mul α
  have hsum1 : Summable (fun k : ℕ ↦ Real.exp σ * n k) :=
    (dephosphorylationSteadySeq_summable hα hE Δ σ nS).mul_left _
  have hsum2 : Summable (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * E)) := by
    have hcongr : (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * E)) =
        fun k : ℕ ↦ nS * (Real.exp (-E)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))).mul_left _
  have htsum_zero :
      (∑' k : ℕ, (Real.exp σ * n k - nS * Real.exp (-(k : ℝ) * E))) = 0 := by
    have htend_shift := (tendsto_add_atTop_iff_nat 1).mpr (hsum1.sub hsum2).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique htend_shift (hF_lim.congr fun K ↦ (hsum_K K).symm)
  rw [hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left] at htsum_zero
  have hgeom : (∑' k : ℕ, Real.exp (-(k : ℝ) * E)) = (1 - Real.exp (-E))⁻¹ := by
    have hcongr : (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) = fun k : ℕ ↦ (Real.exp (-E)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hcongr, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))]
  rw [hgeom] at htsum_zero
  rw [dephosphorylationSteadyS, div_eq_mul_inv]
  linarith

/-- Subcritical / non-discriminating asymptotic ($g_{\mathrm{dep}} < e^{-E}$) for the
dephosphorylation-modified network:
$\lim_{k \to \infty} \frac{\tilde{n}_k}{e^{-kE}} = B_{\mathrm{dep}} \tilde{n}_S$,
so the decay exponent $E$ is independent of $\sigma$. -/
theorem tendsto_dephosphorylationSteadySeq_subcrit {α : ℝ} (hα : 0 < α) (E Δ σ nS : ℝ)
    (hlt : dephosphorylationRootG α E Δ σ < Real.exp (-E)) :
    Tendsto (fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * E))
      atTop (𝓝 (dephosphorylationCoeffB α E Δ σ * nS)) := by
  have hcongr : (fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * E)) =
      fun k : ℕ ↦ dephosphorylationCoeffB α E Δ σ * nS +
        dephosphorylationCoeffC α E Δ σ * nS *
          (dephosphorylationRootG α E Δ σ * Real.exp E) ^ k := by
    ext k
    have hexp : (Real.exp (-(k : ℝ) * E))⁻¹ = Real.exp E ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    rw [dephosphorylationSteadySeq, add_div, mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
      div_eq_mul_inv, hexp, mul_assoc (dephosphorylationCoeffC α E Δ σ * nS), ← mul_pow]
  rw [hcongr]
  have hr_nonneg : 0 ≤ dephosphorylationRootG α E Δ σ * Real.exp E :=
    mul_nonneg (dephosphorylationRootG_pos hα E Δ σ).le (Real.exp_pos _).le
  have hr_lt : dephosphorylationRootG α E Δ σ * Real.exp E < 1 := by
    have h1 := mul_lt_mul_of_pos_right hlt (Real.exp_pos E)
    have hEE : Real.exp (-E) * Real.exp E = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rwa [hEE] at h1
  have hpow : Tendsto (fun k : ℕ ↦ (dephosphorylationRootG α E Δ σ * Real.exp E) ^ k)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  simpa using tendsto_const_nhds.add (hpow.const_mul (dephosphorylationCoeffC α E Δ σ * nS))

/-- Supercritical asymptotic ($e^{-E} < g_{\mathrm{dep}} < 1$) for the
dephosphorylation-modified network:
$\lim_{k \to \infty} \frac{\tilde{n}_k}{g_{\mathrm{dep}}(\sigma, \Delta)^k} =
C_{\mathrm{dep}} \tilde{n}_S$,
so the decay exponent $-\log g_{\mathrm{dep}}(\alpha, E, \Delta, \sigma)$ is strictly increasing
in $\sigma$. -/
theorem tendsto_dephosphorylationSteadySeq_supercrit {α : ℝ} (hα : 0 < α) (E Δ σ nS : ℝ)
    (hgt : Real.exp (-E) < dephosphorylationRootG α E Δ σ) :
    Tendsto (fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k /
        dephosphorylationRootG α E Δ σ ^ k)
      atTop (𝓝 (dephosphorylationCoeffC α E Δ σ * nS)) := by
  have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
  have hcongr : (fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k /
      dephosphorylationRootG α E Δ σ ^ k) =
      fun k : ℕ ↦ dephosphorylationCoeffB α E Δ σ * nS *
        (Real.exp (-E) / dephosphorylationRootG α E Δ σ) ^ k +
        dephosphorylationCoeffC α E Δ σ * nS := by
    ext k
    have hexp : Real.exp (-(k : ℝ) * E) = Real.exp (-E) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [dephosphorylationSteadySeq, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hg_pos.ne'),
      hexp, mul_div_assoc (dephosphorylationCoeffB α E Δ σ * nS), ← div_pow]
  rw [hcongr]
  have hr_nonneg : 0 ≤ Real.exp (-E) / dephosphorylationRootG α E Δ σ :=
    div_nonneg (Real.exp_pos _).le hg_pos.le
  have hr_lt : Real.exp (-E) / dephosphorylationRootG α E Δ σ < 1 := (div_lt_one hg_pos).mpr hgt
  have hpow : Tendsto (fun k : ℕ ↦ (Real.exp (-E) / dephosphorylationRootG α E Δ σ) ^ k)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  simpa using (hpow.const_mul (dephosphorylationCoeffB α E Δ σ * nS)).add_const
    (dephosphorylationCoeffC α E Δ σ * nS)

/-- Non-summability of the exponentially weighted series
$\sum_{k=0}^\infty \tilde{n}_k e^{kE}$ on any nontrivial steady state
`dephosphorylationSteadySeq` with $n_S > 0$ and $g_{\mathrm{dep}} \neq e^{-E}$. -/
theorem dephosphorylationWrittenODE_erratum {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    {nS : ℝ} (hnS : 0 < nS) (hne : dephosphorylationRootG α E Δ σ ≠ Real.exp (-E)) :
    ¬ Summable (fun k : ℕ ↦
      dephosphorylationSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * E)) := by
  intro hsum
  have hzero := hsum.tendsto_atTop_zero
  have hcongr : (fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * E)) =
      fun k : ℕ ↦ dephosphorylationSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * E) := by
    ext k
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hcongr] at hzero
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlim := tendsto_dephosphorylationSteadySeq_subcrit hα E Δ σ nS hlt
    have heq : dephosphorylationCoeffB α E Δ σ * nS = 0 := tendsto_nhds_unique hlim hzero
    have hpos : 0 < dephosphorylationCoeffB α E Δ σ * nS :=
      mul_pos (dephosphorylationCoeffB_pos_of_lt hα hE Δ σ hlt) hnS
    linarith
  · have hg_pos : 0 < dephosphorylationRootG α E Δ σ := dephosphorylationRootG_pos hα E Δ σ
    have hmul_gt : 1 < dephosphorylationRootG α E Δ σ * Real.exp E := by
      have h1 := mul_lt_mul_of_pos_right hgt (Real.exp_pos E)
      have hEE : Real.exp (-E) * Real.exp E = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rwa [hEE] at h1
    have hP_neg : dephosphorylationDenomP α E Δ σ < 0 := by
      rw [dephosphorylationDenomP_eq_factor hα]
      have h1 : Real.exp (-E) - dephosphorylationRootG α E Δ σ < 0 := sub_neg.mpr hgt
      have h2 : 0 < Real.exp Δ / dephosphorylationRootG α E Δ σ - 1 :=
        sub_pos.mpr ((one_lt_div hg_pos).mpr (dephosphorylationRootG_lt_exp_delta hα hE Δ σ))
      have hpre : 0 < α * Real.exp (E - Δ) := mul_pos hα (Real.exp_pos _)
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre h1) h2
    have hΔ_pos : 0 < Δ := by
      have hP_th := hP_neg
      rw [dephosphorylationDenomP_eq_threshold hα hE] at hP_th
      have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
      have h1mE : 0 < 1 - Real.exp (-E) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))
      have hterm_pos : 0 < Real.exp (σ - E) / (α * (1 - Real.exp (-E))) := by positivity
      have hsub_neg :
          Real.exp (σ - E) / (α * (1 - Real.exp (-E))) - (1 - Real.exp (-Δ)) < 0 := by
        by_contra! hle
        linarith [mul_nonneg (mul_pos hα hE1).le hle]
      have hexp_lt : Real.exp (-Δ) < 1 := by linarith
      have hneg : -Δ < 0 := Real.exp_lt_one_iff.mp hexp_lt
      linarith
    have hC_pos : 0 < dephosphorylationCoeffC α E Δ σ * nS := by
      have hB : dephosphorylationCoeffB α E Δ σ < 0 := one_div_neg.mpr hP_neg
      have h1Δ : 1 - Real.exp Δ < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hΔ_pos)
      have hden : 0 < Real.exp (Δ - E) - dephosphorylationRootG α E Δ σ :=
        sub_pos.mpr (dephosphorylationRootG_lt_exp_sub hα E Δ σ)
      have hC : 0 < dephosphorylationCoeffC α E Δ σ := by
        rw [dephosphorylationCoeffC]
        exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hB hg_pos) h1Δ) hden
      exact mul_pos hC hnS
    have hdiv_lim : Tendsto (fun k : ℕ ↦
        dephosphorylationSteadySeq α E Δ σ nS k / dephosphorylationRootG α E Δ σ ^ k)
        atTop (𝓝 (dephosphorylationCoeffC α E Δ σ * nS)) :=
      tendsto_dephosphorylationSteadySeq_supercrit hα E Δ σ nS hgt
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (dephosphorylationRootG α E Δ σ * Real.exp E)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hmul_gt)
    have hseq_lim : Tendsto (fun k : ℕ ↦
        dephosphorylationSteadySeq α E Δ σ nS k / dephosphorylationRootG α E Δ σ ^ k)
        atTop (𝓝 0) := by
      have hcongr2 : (fun k : ℕ ↦
          dephosphorylationSteadySeq α E Δ σ nS k / dephosphorylationRootG α E Δ σ ^ k) =
          fun k : ℕ ↦
            (dephosphorylationSteadySeq α E Δ σ nS k / Real.exp (-(k : ℝ) * E)) *
              (dephosphorylationRootG α E Δ σ * Real.exp E)⁻¹ ^ k := by
        ext k
        have hexp : Real.exp (-(k : ℝ) * E) = (Real.exp E ^ k)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1
          ring
        rw [hexp, inv_pow, mul_pow]
        field_simp [pow_ne_zero k hg_pos.ne', pow_ne_zero k (Real.exp_pos E).ne']
      rw [hcongr2]
      simpa using hzero.mul hpow_lim
    have heq : dephosphorylationCoeffC α E Δ σ * nS = 0 := tendsto_nhds_unique hdiv_lim hseq_lim
    linarith

end DephosphorylationModel

/-! ### One-Directional Limit $\Delta \to \infty$ with $\alpha e^\Delta = \gamma$ -/

section OneDirectionalLimit

/-- Convergence of the characteristic multiplier $\varphi(\gamma e^{-\Delta}, E, \Delta, \sigma)$
to $\frac{\gamma e^E}{\gamma + e^\sigma}$ as $\Delta \to \infty$ with $\alpha = \gamma e^{-\Delta}$
($\gamma > 0$). -/
theorem tendsto_phiRate_oneDirectional {γ : ℝ} (hγ : 0 < γ) (E σ : ℝ) :
    Tendsto (fun Δ : ℝ ↦ phiRate (γ * Real.exp (-Δ)) E Δ σ)
      atTop (𝓝 (γ * Real.exp E / (γ + Real.exp σ))) := by
  let s : ℝ → ℝ := fun Δ ↦ Real.exp σ + γ + γ * Real.exp (E - Δ)
  let D : ℝ → ℝ := fun Δ ↦ s Δ ^ 2 - 4 * γ ^ 2 * Real.exp (E - Δ)
  have hexp : Tendsto (fun Δ : ℝ ↦ Real.exp (E - Δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := E)).add_atBot tendsto_neg_atTop_atBot |>.congr fun Δ ↦
        (sub_eq_add_neg E Δ).symm)
  have hs_lim : Tendsto s atTop (𝓝 (Real.exp σ + γ + 0)) := by
    simpa [s] using tendsto_const_nhds.add (hexp.const_mul γ)
  have hD_lim : Tendsto D atTop (𝓝 ((Real.exp σ + γ) ^ 2)) := by
    simpa [D] using (hs_lim.pow 2).sub (hexp.const_mul (4 * γ ^ 2))
  have hsum_pos : 0 < Real.exp σ + γ := by positivity
  have hsqrt_lim : Tendsto (fun Δ : ℝ ↦ Real.sqrt (D Δ)) atTop (𝓝 (Real.exp σ + γ)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hD_lim).trans
      (by rw [Real.sqrt_sq hsum_pos.le])
  have hden_lim : Tendsto (fun Δ : ℝ ↦ s Δ + Real.sqrt (D Δ))
      atTop (𝓝 (2 * (γ + Real.exp σ))) := by
    have h1 := hs_lim.add hsqrt_lim
    have hval : Real.exp σ + γ + 0 + (Real.exp σ + γ) = 2 * (γ + Real.exp σ) := by ring
    rwa [hval] at h1
  have hcongr : (fun Δ : ℝ ↦ phiRate (γ * Real.exp (-Δ)) E Δ σ) =
      fun Δ : ℝ ↦ (2 * γ * Real.exp E) / (s Δ + Real.sqrt (D Δ)) := by
    ext Δ
    have hα : 0 < γ * Real.exp (-Δ) := mul_pos hγ (Real.exp_pos _)
    rw [phiRate_eq_div hα]
    have hnum : 2 * (γ * Real.exp (-Δ)) * Real.exp (Δ + E) = 2 * γ * Real.exp E := by
      have hexp' : Real.exp (-Δ) * Real.exp (Δ + E) = Real.exp E := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        2 * (γ * Real.exp (-Δ)) * Real.exp (Δ + E)
          = 2 * γ * (Real.exp (-Δ) * Real.exp (Δ + E)) := by ring
        _ = 2 * γ * Real.exp E := by rw [hexp']
    have hω : omegaZero (γ * Real.exp (-Δ)) E Δ σ = s Δ := by
      rw [omegaZero_def]
      have h1 : γ * Real.exp (-Δ) * Real.exp E = γ * Real.exp (E - Δ) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have h2 : γ * Real.exp (-Δ) * Real.exp Δ = γ := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc
        Real.exp σ + γ * Real.exp (-Δ) * (Real.exp E + Real.exp Δ)
          = Real.exp σ + γ * Real.exp (-Δ) * Real.exp Δ + γ * Real.exp (-Δ) * Real.exp E := by ring
        _ = Real.exp σ + γ + γ * Real.exp (E - Δ) := by rw [h1, h2]
    have hdisc : omegaDisc (γ * Real.exp (-Δ)) E Δ σ = D Δ := by
      rw [omegaDisc_def, hω]
      have h1 : 4 * (γ * Real.exp (-Δ)) ^ 2 * Real.exp (Δ + E) = 4 * γ ^ 2 * Real.exp (E - Δ) := by
        have hexp' : Real.exp (-Δ) ^ 2 * Real.exp (Δ + E) = Real.exp (E - Δ) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          4 * (γ * Real.exp (-Δ)) ^ 2 * Real.exp (Δ + E)
            = 4 * γ ^ 2 * (Real.exp (-Δ) ^ 2 * Real.exp (Δ + E)) := by ring
          _ = 4 * γ ^ 2 * Real.exp (E - Δ) := by rw [hexp']
      rw [h1]
    rw [hnum, hω, hdisc]
  rw [hcongr]
  have hdiv := (tendsto_const_nhds (x := 2 * γ * Real.exp E)).div hden_lim
    (by positivity : 2 * (γ + Real.exp σ) ≠ 0)
  have htarget : (2 * γ * Real.exp E) / (2 * (γ + Real.exp σ)) =
      γ * Real.exp E / (γ + Real.exp σ) := by
    calc
      (2 * γ * Real.exp E) / (2 * (γ + Real.exp σ))
        = (2 * (γ * Real.exp E)) / (2 * (γ + Real.exp σ)) := by ring
      _ = γ * Real.exp E / (γ + Real.exp σ) := mul_div_mul_left _ _ two_ne_zero
  rwa [htarget] at hdiv

/-- Convergence of the spatial decay exponent $\psi_\Delta(\gamma e^{-\Delta}, E, \Delta, \sigma)$
to $\log\left(1 + \frac{e^\sigma}{\gamma}\right)$ as $\Delta \to \infty$ with
$\alpha = \gamma e^{-\Delta}$. -/
theorem tendsto_psiExponent_oneDirectional {γ : ℝ} (hγ : 0 < γ) (E σ : ℝ) :
    Tendsto (fun Δ : ℝ ↦ psiExponent (γ * Real.exp (-Δ)) E Δ σ)
      atTop (𝓝 (Real.log (1 + Real.exp σ / γ))) := by
  have hphi := tendsto_phiRate_oneDirectional hγ E σ
  have hlim_pos : 0 < γ * Real.exp E / (γ + Real.exp σ) := by positivity
  have hlog : Tendsto (fun Δ : ℝ ↦ Real.log (phiRate (γ * Real.exp (-Δ)) E Δ σ))
      atTop (𝓝 (Real.log (γ * Real.exp E / (γ + Real.exp σ)))) :=
    (Real.continuousAt_log hlim_pos.ne').tendsto.comp hphi
  have hcongr : (fun Δ : ℝ ↦ psiExponent (γ * Real.exp (-Δ)) E Δ σ) =
      fun Δ : ℝ ↦ E - Real.log (phiRate (γ * Real.exp (-Δ)) E Δ σ) := rfl
  rw [hcongr]
  have hsub := Tendsto.const_sub E hlog
  have htarget : E - Real.log (γ * Real.exp E / (γ + Real.exp σ)) =
      Real.log (1 + Real.exp σ / γ) := by
    have h1 : γ * Real.exp E / (γ + Real.exp σ) = Real.exp E / (1 + Real.exp σ / γ) := by
      field_simp [hγ.ne']
    have hden_pos : 0 < 1 + Real.exp σ / γ := by positivity
    rw [h1, Real.log_div (Real.exp_pos E).ne' hden_pos.ne', Real.log_exp]
    ring
  rwa [htarget] at hsub

/-- Identity $\lambda_\Delta(\alpha, E, \sigma) = \min\{\psi_\Delta(\alpha, E, \Delta, \sigma), E\}$
for all $\alpha, E > 0$ and $\Delta, \sigma \in \mathbb{R}$. -/
theorem lambdaExponent_eq_min {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    lambdaExponent α E Δ σ = min (psiExponent α E Δ σ) E := by
  by_cases hlt : Δ < critDelta α E σ
  · rw [lambdaExponent_of_lt hlt]
    have hnot : ¬ (psiExponent α E Δ σ < E) := by
      rw [psiExponent_lt_E_iff hα hE]
      exact not_lt.mpr hlt.le
    exact (min_eq_right (not_lt.mp hnot)).symm
  · rw [lambdaExponent_of_not_lt hlt]
    rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
    · rw [psiExponent_eq_E_of_eq hα hE heq.symm, min_self]
    · have hpsi : psiExponent α E Δ σ < E := (psiExponent_lt_E_iff hα hE Δ σ).mpr hgt
      exact (min_eq_left hpsi.le).symm

/-- Convergence of the piecewise decay exponent $\lambda_\Delta(\gamma e^{-\Delta}, E, \sigma)$
to $\min\left\{\log\left(1 + \frac{e^\sigma}{\gamma}\right), E\right\}$ as $\Delta \to \infty$
with $\alpha = \gamma e^{-\Delta}$. -/
theorem tendsto_lambdaExponent_oneDirectional {γ E : ℝ} (hγ : 0 < γ) (hE : 0 < E) (σ : ℝ) :
    Tendsto (fun Δ : ℝ ↦ lambdaExponent (γ * Real.exp (-Δ)) E Δ σ)
      atTop (𝓝 (min (Real.log (1 + Real.exp σ / γ)) E)) := by
  have hcongr : (fun Δ : ℝ ↦ lambdaExponent (γ * Real.exp (-Δ)) E Δ σ) =
      fun Δ : ℝ ↦ min (psiExponent (γ * Real.exp (-Δ)) E Δ σ) E := by
    ext Δ
    exact lambdaExponent_eq_min (mul_pos hγ (Real.exp_pos _)) hE Δ σ
  rw [hcongr]
  exact (tendsto_psiExponent_oneDirectional hγ E σ).min tendsto_const_nhds

/-- Convergence of the supercritical margin $\Delta - \Delta_c(\gamma e^{-\Delta}, E, \sigma)$
to $-\log\left(\frac{e^\sigma}{\gamma(e^E - 1)}\right)$ as $\Delta \to \infty$. -/
theorem tendsto_sub_critDelta_oneDirectional {γ E : ℝ} (hγ : 0 < γ) (hE : 0 < E) (σ : ℝ) :
    Tendsto (fun Δ : ℝ ↦ Δ - critDelta (γ * Real.exp (-Δ)) E σ)
      atTop (𝓝 (-Real.log (Real.exp σ / (γ * (Real.exp E - 1))))) := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hcongr : (fun Δ : ℝ ↦ Δ - critDelta (γ * Real.exp (-Δ)) E σ) =
      fun Δ : ℝ ↦ -Real.log (Real.exp (-Δ) + Real.exp σ / (γ * (Real.exp E - 1))) := by
    ext Δ
    have hpos : 0 < Real.exp (-Δ) + Real.exp σ / (γ * (Real.exp E - 1)) := by positivity
    have h1 : 1 + Real.exp σ / (γ * Real.exp (-Δ) * (Real.exp E - 1)) =
        Real.exp Δ * (Real.exp (-Δ) + Real.exp σ / (γ * (Real.exp E - 1))) := by
      field_simp [hγ.ne', hE1.ne', (Real.exp_pos (-Δ)).ne']
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [critDelta_def, h1, Real.log_mul (Real.exp_pos Δ).ne' hpos.ne', Real.log_exp]
    ring
  rw [hcongr]
  have hexp : Tendsto (fun Δ : ℝ ↦ Real.exp (-Δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hsum : Tendsto (fun Δ : ℝ ↦ Real.exp (-Δ) + Real.exp σ / (γ * (Real.exp E - 1)))
      atTop (𝓝 (Real.exp σ / (γ * (Real.exp E - 1)))) := by
    simpa using hexp.add_const (Real.exp σ / (γ * (Real.exp E - 1)))
  have hpos_lim : 0 < Real.exp σ / (γ * (Real.exp E - 1)) := by positivity
  exact ((Real.continuousAt_log hpos_lim.ne').tendsto.comp hsum).neg

/-- Positivity of the limiting supercritical margin $-\log\left(\frac{e^\sigma}{\gamma(e^E - 1)}
\right) > 0$ holds if and only if $\log\left(1 + \frac{e^\sigma}{\gamma}\right) < E$. -/
theorem neg_log_oneDirectional_pos_iff {γ E : ℝ} (hγ : 0 < γ) (hE : 0 < E) (σ : ℝ) :
    0 < -Real.log (Real.exp σ / (γ * (Real.exp E - 1))) ↔
      Real.log (1 + Real.exp σ / γ) < E := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hpos1 : 0 < Real.exp σ / (γ * (Real.exp E - 1)) := by positivity
  have hpos2 : 0 < 1 + Real.exp σ / γ := by positivity
  rw [neg_pos, Real.log_neg_iff hpos1, div_lt_one (mul_pos hγ hE1)]
  have h1 : Real.exp σ < γ * (Real.exp E - 1) ↔ 1 + Real.exp σ / γ < Real.exp E := by
    constructor
    · intro h
      have : Real.exp σ / γ < Real.exp E - 1 := (div_lt_iff₀ hγ).mpr (by linarith)
      linarith
    · intro h
      have : Real.exp σ / γ < Real.exp E - 1 := by linarith
      have h' := (div_lt_iff₀ hγ).mp this
      linarith
  rw [h1]
  conv_rhs => rw [← Real.log_exp E]
  exact (Real.log_lt_log_iff hpos2 (Real.exp_pos E)).symm

end OneDirectionalLimit

end Papers.arxiv_2508_19983
