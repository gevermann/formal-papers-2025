module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2502_01827.SameSidePolicy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coupled Potential Curve and Uniqueness of $S_b$ (Theorem 3 Preliminary)

Potential functions $\Phi_{\pm}$, boundary root maps $\psi_0, \psi_1$, opposite-side regime
thresholds $b_l', b_h'$, strict bimonotonicity of $m(a_0, a_1)$, and the singleton proof for
the coupled intermediate set $S_b$ (`arXiv:2502.01827v1`, Section III.B Eqs. (39)–(44) and
Appendix B.3 `\label{sec:appendix_sbnonempty}`).

## Main declarations

* `Papers.arxiv_2502_01827.phiPlus`, `Papers.arxiv_2502_01827.phiMinus`,
  `Papers.arxiv_2502_01827.psiP0`, `Papers.arxiv_2502_01827.psiP1`,
  `Papers.arxiv_2502_01827.diffSideMargCost`,
  `Papers.arxiv_2502_01827.diffSideCoupledSet`: potential functions $\Phi_{\pm}$, $\Psi_{p_0}$,
  $\Psi_{p_1}$, marginal TV cost $m(a_0, a_1)$, and coupled solution set $S_b$ (Eqs. (39)–(44)).
* `Papers.arxiv_2502_01827.psiZero`, `Papers.arxiv_2502_01827.psiOne`,
  `Papers.arxiv_2502_01827.diffSideLowThreshold`,
  `Papers.arxiv_2502_01827.diffSideHighThreshold`: boundary root maps $\psi_0, \psi_1$ and regime
  thresholds $b_l', b_h'$ (Eqs. (40)–(43)).
* `Papers.arxiv_2502_01827.diffSideCoupledSet_subsingleton`,
  `Papers.arxiv_2502_01827.exists_mem_diffSideCoupledSet`,
  `Papers.arxiv_2502_01827.diffSideCoupledSet_singleton`: strict bimonotonicity of $m$ along the
  level curve $\Phi_+(a_0) = \Phi_-(a_1)$ and proof that $S_b$ is a singleton for
  $b \in [b_l', b_h']$ (Appendix B.3 `\label{sec:appendix_sbnonempty}`).

## Source correspondence

* Section III.B, Eqs. (39)–(44): `phiPlus`, `phiMinus`, `psiP0`, `psiP1`, `diffSideMargCost`,
  `diffSideCoupledSet`, `psiZero`, `psiOne`, `diffSideLowThreshold`, `diffSideHighThreshold`.
* Appendix B.3 (`\label{sec:appendix_sbnonempty}`, Eqs. (90)–(94)): `diffSideMargCost_sub_eq`,
  `diffSideMargCost_lt_of_le_of_ge`, `diffSideCoupledSet_subsingleton`,
  `exists_mem_diffSideCoupledSet`, `diffSideCoupledSet_singleton`.

## Formalization Notes

None in Appendix B.3; see `README.md#formalization-notes` for discrepancies in Eq. (32),
Appendix B.2, and Appendix C.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2502_01827

/-! ### Potential Functions $\Phi_{\pm}$, Marginal Cost $m$, and Coupled Set $S_b$ -/

section PotentialsAndCoupledSet

/-- Potential function $\Phi_+(a) = (1 + \gamma p_0 + \gamma p_1)\log(\frac{1 - a}{a}) -
2\gamma\log(1 - a)$ (Eq. (42)). -/
def phiPlus (cmdp : TwoStateStegaCMDP) (a : ℝ) : ℝ :=
  (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
    2 * cmdp.γ * Real.log (1 - a)

/-- Definitional unfolding of `phiPlus`. -/
lemma phiPlus_def (cmdp : TwoStateStegaCMDP) (a : ℝ) :
    phiPlus cmdp a =
      (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
        2 * cmdp.γ * Real.log (1 - a) := rfl

/-- Potential function $\Phi_-(a) = (-1 + \gamma p_0 + \gamma p_1)\log(\frac{1 - a}{a}) -
2\gamma\log(1 - a)$ (Eq. (42)). -/
def phiMinus (cmdp : TwoStateStegaCMDP) (a : ℝ) : ℝ :=
  (-1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
    2 * cmdp.γ * Real.log (1 - a)

/-- Definitional unfolding of `phiMinus`. -/
lemma phiMinus_def (cmdp : TwoStateStegaCMDP) (a : ℝ) :
    phiMinus cmdp a =
      (-1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
        2 * cmdp.γ * Real.log (1 - a) := rfl

/-- Auxiliary difference $\Psi_{p_0}(a_1) = \Phi_+(p_0) - \Phi_-(a_1)$ (Eq. (43)). -/
def psiP0 (cmdp : TwoStateStegaCMDP) (a1 : ℝ) : ℝ :=
  phiPlus cmdp (cmdp.p 0) - phiMinus cmdp a1

/-- Definitional unfolding of `psiP0`. -/
lemma psiP0_def (cmdp : TwoStateStegaCMDP) (a1 : ℝ) :
    psiP0 cmdp a1 = phiPlus cmdp (cmdp.p 0) - phiMinus cmdp a1 := rfl

/-- Auxiliary difference $\Psi_{p_1}(a_0) = \Phi_+(a_0) - \Phi_-(p_1)$ (Eq. (43)). -/
def psiP1 (cmdp : TwoStateStegaCMDP) (a0 : ℝ) : ℝ :=
  phiPlus cmdp a0 - phiMinus cmdp (cmdp.p 1)

/-- Definitional unfolding of `psiP1`. -/
lemma psiP1_def (cmdp : TwoStateStegaCMDP) (a0 : ℝ) :
    psiP1 cmdp a0 = phiPlus cmdp a0 - phiMinus cmdp (cmdp.p 1) := rfl

/-- Marginal total variation cost $m(a_0, a_1) = d_0(a_0, a_1)(a_0 - p_0) +
d_1(a_0, a_1)(p_1 - a_1)$ along the opposite-side branch (Eq. (44)). -/
def diffSideMargCost (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) : ℝ :=
  visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0) +
    visitationDist cmdp ![a0, a1] 1 * (cmdp.p 1 - a1)

/-- Definitional unfolding of `diffSideMargCost`. -/
lemma diffSideMargCost_def (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) :
    diffSideMargCost cmdp a0 a1 =
      visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0) +
        visitationDist cmdp ![a0, a1] 1 * (cmdp.p 1 - a1) := rfl

/-- Coupled intermediate-regime solution set $S_b$ (Eq. (39)), guarded on $(0, 1)^2$ against
totalized `Real.log` defaults at boundary points `0` and `1`. -/
def diffSideCoupledSet (cmdp : TwoStateStegaCMDP) (b : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Icc (cmdp.p 0) (1 / 2) ∧ q.2 ∈ Icc (1 / 2) (cmdp.p 1) ∧
    q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
    phiMinus cmdp q.2 = phiPlus cmdp q.1 ∧ diffSideMargCost cmdp q.1 q.2 = b / 2}

/-- Definitional unfolding of `diffSideCoupledSet`. -/
lemma diffSideCoupledSet_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    diffSideCoupledSet cmdp b =
      {q : ℝ × ℝ | q.1 ∈ Icc (cmdp.p 0) (1 / 2) ∧ q.2 ∈ Icc (1 / 2) (cmdp.p 1) ∧
        q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
        phiMinus cmdp q.2 = phiPlus cmdp q.1 ∧ diffSideMargCost cmdp q.1 q.2 = b / 2} := rfl

/-- Membership characterization for `diffSideCoupledSet`. -/
@[simp, grind =] theorem mem_diffSideCoupledSet_iff (cmdp : TwoStateStegaCMDP) (b : ℝ)
    (q : ℝ × ℝ) :
    q ∈ diffSideCoupledSet cmdp b ↔
      q.1 ∈ Icc (cmdp.p 0) (1 / 2) ∧ q.2 ∈ Icc (1 / 2) (cmdp.p 1) ∧
      q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
      phiMinus cmdp q.2 = phiPlus cmdp q.1 ∧ diffSideMargCost cmdp q.1 q.2 = b / 2 :=
  Iff.rfl

/-- Evaluation of `phiPlus` at `1 / 2`. -/
theorem phiPlus_half (cmdp : TwoStateStegaCMDP) :
    phiPlus cmdp (1 / 2) = -2 * cmdp.γ * Real.log (1 / 2) := by
  rw [phiPlus_def]
  have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  have h2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, h2, Real.log_one, mul_zero, zero_sub]
  ring

/-- Evaluation of `phiMinus` at `1 / 2`. -/
theorem phiMinus_half (cmdp : TwoStateStegaCMDP) :
    phiMinus cmdp (1 / 2) = -2 * cmdp.γ * Real.log (1 / 2) := by
  rw [phiMinus_def]
  have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  have h2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, h2, Real.log_one, mul_zero, zero_sub]
  ring

/-- At `a = 1 / 2`, `phiPlus cmdp (1 / 2) = phiMinus cmdp (1 / 2)`. -/
theorem phiPlus_half_eq_phiMinus_half (cmdp : TwoStateStegaCMDP) :
    phiPlus cmdp (1 / 2) = phiMinus cmdp (1 / 2) := by
  rw [phiPlus_half, phiMinus_half]

/-- Exact algebraic link `auxZ0 + auxZ1 = -(phiPlus a0 - phiMinus a1)` on `(0, 1)^2`. -/
theorem auxZ0_add_auxZ1_eq_neg_sub (cmdp : TwoStateStegaCMDP) {a0 a1 : ℝ}
    (ha0 : a0 ∈ Ioo (0 : ℝ) 1) (ha1 : a1 ∈ Ioo (0 : ℝ) 1) :
    auxZ0 cmdp a0 a1 + auxZ1 cmdp a0 a1 = -(phiPlus cmdp a0 - phiMinus cmdp a1) := by
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0.2
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1.2
  rw [auxZ0_def, auxZ1_def, phiPlus_def, phiMinus_def, Real.log_div h1a0.ne' h1a1.ne']
  ring

/-- Exact algebraic link `auxZ1 - auxZ0 = (1 / scaleM) * (log((1 - a0)/a0) - log((1 - a1)/a1))`. -/
theorem auxZ1_sub_auxZ0_eq (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) :
    auxZ1 cmdp a0 a1 - auxZ0 cmdp a0 a1 =
      (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) *
        (Real.log ((1 - a0) / a0) - Real.log ((1 - a1) / a1)) := by
  rw [auxZ0_def, auxZ1_def]
  ring

end PotentialsAndCoupledSet

/-! ### Continuity, Strict Monotonicity, and Anti-Symmetry of $\Phi_{\pm}$ -/

section PotentialProperties

/-- Continuity of `phiPlus cmdp` on `(0, 1)`. -/
theorem continuousOn_phiPlus (cmdp : TwoStateStegaCMDP) :
    ContinuousOn (phiPlus cmdp) (Ioo 0 1) := by
  have hfn : phiPlus cmdp = fun a ↦
      (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
        2 * cmdp.γ * Real.log (1 - a) := rfl
  rw [hfn]
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx ↦ ?_)
    · exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
        fun x hx ↦ hx.1.ne'
    · exact (div_pos (sub_pos.2 hx.2) hx.1).ne'
  · exact ContinuousOn.mul continuousOn_const
      ((continuousOn_const.sub continuousOn_id).log fun x hx ↦ (sub_pos.2 hx.2).ne')

/-- Continuity of `phiMinus cmdp` on `(0, 1)`. -/
theorem continuousOn_phiMinus (cmdp : TwoStateStegaCMDP) :
    ContinuousOn (phiMinus cmdp) (Ioo 0 1) := by
  have hfn : phiMinus cmdp = fun a ↦
      (-1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
        2 * cmdp.γ * Real.log (1 - a) := rfl
  rw [hfn]
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx ↦ ?_)
    · exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
        fun x hx ↦ hx.1.ne'
    · exact (div_pos (sub_pos.2 hx.2) hx.1).ne'
  · exact ContinuousOn.mul continuousOn_const
      ((continuousOn_const.sub continuousOn_id).log fun x hx ↦ (sub_pos.2 hx.2).ne')

private theorem phiPlus_eq_decomp (cmdp : TwoStateStegaCMDP) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    phiPlus cmdp a =
      (1 - cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - a) / a) -
        cmdp.γ * Real.log (a * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha.2
  rw [phiPlus_def, Real.log_div h1a.ne' ha.1.ne', Real.log_mul ha.1.ne' h1a.ne']
  ring

private theorem phiMinus_eq_decomp (cmdp : TwoStateStegaCMDP) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    phiMinus cmdp a =
      (1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log (a / (1 - a)) -
        cmdp.γ * Real.log (a * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha.2
  rw [phiMinus_def, Real.log_div h1a.ne' ha.1.ne', Real.log_div ha.1.ne' h1a.ne',
    Real.log_mul ha.1.ne' h1a.ne']
  ring

/-- `phiPlus cmdp` is strictly decreasing on `(0, 1 / 2]` (Appendix B.3 Claim 1). -/
theorem phiPlus_strictAntiOn (cmdp : TwoStateStegaCMDP) :
    StrictAntiOn (phiPlus cmdp) (Ioc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt (by norm_num)⟩
  rw [phiPlus_eq_decomp cmdp hx_oo, phiPlus_eq_decomp cmdp hy_oo]
  have h1x : 0 < 1 - x := sub_pos.2 hx_oo.2
  have h1y : 0 < 1 - y := sub_pos.2 hy_oo.2
  have hratio : (1 - y) / y < (1 - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]
    nlinarith
  have hlog_ratio : Real.log ((1 - y) / y) < Real.log ((1 - x) / x) :=
    Real.log_lt_log (div_pos h1y hy.1) hratio
  have hprod : x * (1 - x) < y * (1 - y) := by
    have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
    have hpos : 0 < (y - x) * (1 - x - y) :=
      mul_pos (sub_pos.2 hxy) (by linarith [hx.1, hy.2])
    linarith
  have hlog_prod : Real.log (x * (1 - x)) < Real.log (y * (1 - y)) :=
    Real.log_lt_log (mul_pos hx.1 h1x) hprod
  have hc1 : 0 < 1 - cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
    have hp0 : 0 ≤ cmdp.γ * cmdp.p 0 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 0).1
    have hp1 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  have ht1 : (1 - cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - y) / y) <
      (1 - cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - x) / x) :=
    mul_lt_mul_of_pos_left hlog_ratio hc1
  have ht2 : cmdp.γ * Real.log (x * (1 - x)) ≤ cmdp.γ * Real.log (y * (1 - y)) :=
    mul_le_mul_of_nonneg_left hlog_prod.le cmdp.hγ_nonneg
  linarith

/-- `phiMinus cmdp` is strictly increasing on `[1 / 2, 1)` whenever `cmdp.p 0 < 1 / 2`
(Appendix B.3 Claim 1). -/
theorem phiMinus_strictMonoOn (cmdp : TwoStateStegaCMDP) (hp0 : cmdp.p 0 < 1 / 2) :
    StrictMonoOn (phiMinus cmdp) (Ico (1 / 2) 1) := by
  intro x hx y hy hxy
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hy.1, hy.2⟩
  rw [phiMinus_eq_decomp cmdp hx_oo, phiMinus_eq_decomp cmdp hy_oo]
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have h1y : 0 < 1 - y := sub_pos.2 hy.2
  have hratio : x / (1 - x) < y / (1 - y) := by
    rw [div_lt_div_iff₀ h1x h1y]
    nlinarith
  have hlog_ratio : Real.log (x / (1 - x)) < Real.log (y / (1 - y)) :=
    Real.log_lt_log (div_pos hx_oo.1 h1x) hratio
  have hprod : y * (1 - y) < x * (1 - x) := by
    have hdiff : x * (1 - x) - y * (1 - y) = (y - x) * (x + y - 1) := by ring
    have hpos : 0 < (y - x) * (x + y - 1) :=
      mul_pos (sub_pos.2 hxy) (by linarith [hx.1])
    linarith
  have hlog_prod : Real.log (y * (1 - y)) < Real.log (x * (1 - x)) :=
    Real.log_lt_log (mul_pos hy_oo.1 h1y) hprod
  have hc1 : 0 < 1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1 := by
    have h0 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hp0.le cmdp.hγ_nonneg
    have h1 : cmdp.γ * cmdp.p 1 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 1).2
    linarith [cmdp.hγ_lt_one]
  have ht1 : (1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log (x / (1 - x)) <
      (1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log (y / (1 - y)) :=
    mul_lt_mul_of_pos_left hlog_ratio hc1
  have ht2 : cmdp.γ * Real.log (y * (1 - y)) ≤ cmdp.γ * Real.log (x * (1 - x)) :=
    mul_le_mul_of_nonneg_left hlog_prod.le cmdp.hγ_nonneg
  linarith

/-- Exact reflection identity between `phiMinus cmdp (1 - t)` and `phiPlus cmdp t` on `(0, 1)`. -/
theorem phiMinus_one_sub_sub_phiPlus (cmdp : TwoStateStegaCMDP) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    phiMinus cmdp (1 - t) - phiPlus cmdp t =
      2 * cmdp.γ * (1 - cmdp.p 0 - cmdp.p 1) * Real.log ((1 - t) / t) := by
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  rw [phiMinus_def, phiPlus_def]
  have hsub : 1 - (1 - t) = t := by ring
  rw [hsub, Real.log_div ht.1.ne' h1t.ne', Real.log_div h1t.ne' ht.1.ne']
  ring

private theorem kernel_K_deriv_self_nonpos {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    (2 * y - 1) / (y * (1 - y)) + 2 * Real.log ((1 - y) / y) ≤ 0 := by
  let g : ℝ → ℝ := fun u ↦ (2 * u - 1) / (u * (1 - u)) + 2 * Real.log ((1 - u) / u)
  let g' : ℝ → ℝ := fun u ↦ (1 - 2 * u) ^ 2 / (u ^ 2 * (1 - u) ^ 2)
  have hg_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      g u = (1 - u)⁻¹ - u⁻¹ + 2 * (Real.log (1 - u) - Real.log u) := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu.2
    dsimp [g]
    rw [Real.log_div h1u.ne' hu.1.ne']
    field_simp [hu.1.ne', h1u.ne']
    ring
  have hg_cont : ContinuousOn g (Icc y (1 / 2)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hy0 hu.1
    have hu1 : u < 1 := hu.2.trans_lt (by norm_num)
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.add ?_ ?_
    · exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_pos hu0 h1u).ne'
    · exact continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).div continuousAt_id hu0.ne').log
          (div_pos h1u hu0).ne')
  have hg_deriv : ∀ u ∈ interior (Icc y (1 / 2)),
      HasDerivWithinAt g (g' u) (interior (Icc y (1 / 2))) u := by
    rw [interior_Icc]
    intro u hu
    have hu0 : 0 < u := hy0.trans hu.1
    have hu1 : u < 1 := hu.2.trans (by norm_num)
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have hd1 : HasDerivAt (fun v : ℝ ↦ (1 - v)⁻¹) (-(-1) / (1 - u) ^ 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_inv h1u.ne'
    have hd2 : HasDerivAt (fun v : ℝ ↦ v⁻¹) (-1 / u ^ 2) u :=
      (hasDerivAt_id u).inv hu0.ne'
    have hd3 : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-1 / (1 - u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).log h1u.ne'
    have hd4 : HasDerivAt (fun v : ℝ ↦ Real.log v) (1 / u) u :=
      (hasDerivAt_id u).log hu0.ne'
    have hd_all : HasDerivAt
        (fun v : ℝ ↦ (1 - v)⁻¹ - v⁻¹ + 2 * (Real.log (1 - v) - Real.log v)) (g' u) u := by
      convert (hd1.sub hd2).add ((hd3.sub hd4).const_mul 2) using 1
      simp only [g']
      field_simp [hu0.ne', h1u.ne']
      ring
    refine hd_all.hasDerivWithinAt.congr
      (fun v hv ↦ hg_eq v ⟨hy0.trans hv.1, hv.2.trans (by norm_num)⟩)
      (hg_eq u ⟨hu0, hu1⟩)
  have hmono : MonotoneOn g (Icc y (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y (1 / 2)) hg_cont hg_deriv
      fun u _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle := hmono (left_mem_Icc.2 hy1) (right_mem_Icc.2 hy1) hy1
  have hg_half : g (1 / 2) = 0 := by
    simp only [g]
    norm_num
  linarith

private theorem kernel_K_pos {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y ≤ 1 / 2) :
    0 < Real.log (y * (1 - y) / (x * (1 - x))) -
      (y - x) * Real.log ((1 - x) * (1 - y) / (x * y)) := by
  let K : ℝ → ℝ := fun u ↦
    Real.log (y * (1 - y) / (u * (1 - u))) - (y - u) * Real.log ((1 - u) * (1 - y) / (u * y))
  let K' : ℝ → ℝ := fun u ↦
    (u + y - 1) / (u * (1 - u)) + Real.log ((1 - u) * (1 - y) / (u * y))
  let K'' : ℝ → ℝ := fun u ↦
    (1 - 2 * u) * (1 - u - y) / (u ^ 2 * (1 - u) ^ 2)
  have hy0 : 0 < y := hx0.trans hxy
  have hy_lt1 : y < 1 := hy1.trans_lt (by norm_num)
  have h1y : 0 < 1 - y := sub_pos.2 hy_lt1
  have hK_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      K u = (u - y - 1) * Real.log (1 - u) + (y - u - 1) * Real.log u +
        (1 - y + u) * Real.log (1 - y) + (1 + y - u) * Real.log y := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu.2
    dsimp [K]
    rw [Real.log_div (mul_pos hy0 h1y).ne' (mul_pos hu.1 h1u).ne',
      Real.log_div (mul_pos h1u h1y).ne' (mul_pos hu.1 hy0).ne',
      Real.log_mul hy0.ne' h1y.ne', Real.log_mul hu.1.ne' h1u.ne',
      Real.log_mul h1u.ne' h1y.ne', Real.log_mul hu.1.ne' hy0.ne']
    ring
  have hK'_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      K' u = Real.log (1 - u) - Real.log u + Real.log (1 - y) - Real.log y +
        y * (1 - u)⁻¹ - (1 - y) * u⁻¹ := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu.2
    dsimp [K']
    rw [Real.log_div (mul_pos h1u h1y).ne' (mul_pos hu.1 hy0).ne',
      Real.log_mul h1u.ne' h1y.ne', Real.log_mul hu.1.ne' hy0.ne']
    field_simp [hu.1.ne', h1u.ne']
    ring
  have hK'_cont : ContinuousOn K' (Icc x y) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
    have hu1 : u < 1 := hu.2.trans_lt hy_lt1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.add ?_ ?_
    · exact (((continuousAt_id.add continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_pos hu0 h1u).ne')
    · exact (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
        (continuousAt_id.mul continuousAt_const) (mul_pos hu0 hy0).ne').log
        (div_pos (mul_pos h1u h1y) (mul_pos hu0 hy0)).ne'
  have hK'_deriv : ∀ u ∈ interior (Icc x y),
      HasDerivWithinAt K' (K'' u) (interior (Icc x y)) u := by
    rw [interior_Icc]
    intro u hu
    have hu0 : 0 < u := hx0.trans hu.1
    have hu1 : u < 1 := hu.2.trans hy_lt1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have hd_l1u : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-1 / (1 - u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).log h1u.ne'
    have hd_lu : HasDerivAt (fun v : ℝ ↦ Real.log v) (1 / u) u :=
      (hasDerivAt_id u).log hu0.ne'
    have hd_i1u : HasDerivAt (fun v : ℝ ↦ (1 - v)⁻¹) (-(-1) / (1 - u) ^ 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_inv h1u.ne'
    have hd_iu : HasDerivAt (fun v : ℝ ↦ v⁻¹) (-1 / u ^ 2) u :=
      (hasDerivAt_id u).inv hu0.ne'
    have hd_all : HasDerivAt
        (fun v : ℝ ↦ Real.log (1 - v) - Real.log v + Real.log (1 - y) - Real.log y +
          y * (1 - v)⁻¹ - (1 - y) * v⁻¹) (K'' u) u := by
      convert (((((hd_l1u.sub hd_lu).add_const (Real.log (1 - y))).sub_const (Real.log y)).add
        (hd_i1u.const_mul y)).sub (hd_iu.const_mul (1 - y))) using 1
      simp only [K'']
      field_simp [hu0.ne', h1u.ne']
      ring
    refine hd_all.hasDerivWithinAt.congr (fun v hv ↦ hK'_eq v ⟨hx0.trans hv.1, hv.2.trans hy_lt1⟩)
      (hK'_eq u ⟨hu0, hu1⟩)
  have hK'_mono : StrictMonoOn K' (Icc x y) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x y) hK'_cont hK'_deriv fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu0 : 0 < u := hx0.trans hu.1
    have hu1 : u < 1 := hu.2.trans hy_lt1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have h12u : 0 < 1 - 2 * u := by linarith [hu.2, hy1]
    have h1uy : 0 < 1 - u - y := by linarith [hu.2, hy1]
    exact div_pos (mul_pos h12u h1uy) (mul_pos (sq_pos_of_pos hu0) (sq_pos_of_pos h1u))
  have hK_cont : ContinuousOn K (Icc x y) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
    have hu1 : u < 1 := hu.2.trans_lt hy_lt1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.sub ?_ ?_
    · exact ((continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_pos hu0 h1u).ne').log (div_pos (mul_pos hy0 h1y) (mul_pos hu0 h1u)).ne')
    · exact (continuousAt_const.sub continuousAt_id).mul
        ((((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
          (continuousAt_id.mul continuousAt_const) (mul_pos hu0 hy0).ne').log
          (div_pos (mul_pos h1u h1y) (mul_pos hu0 hy0)).ne')
  have hK_deriv : ∀ u ∈ interior (Icc x y),
      HasDerivWithinAt K (K' u) (interior (Icc x y)) u := by
    rw [interior_Icc]
    intro u hu
    have hu0 : 0 < u := hx0.trans hu.1
    have hu1 : u < 1 := hu.2.trans hy_lt1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have hd_f1 : HasDerivAt (fun v : ℝ ↦ v - y - 1) 1 u := by
      simpa using ((hasDerivAt_id u).sub_const y).sub_const 1
    have hd_l1u : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-1 / (1 - u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).log h1u.ne'
    have hd_f2 : HasDerivAt (fun v : ℝ ↦ y - v - 1) (-1) u := by
      simpa using ((hasDerivAt_const u y).fun_sub (hasDerivAt_id u)).sub_const 1
    have hd_lu : HasDerivAt (fun v : ℝ ↦ Real.log v) (1 / u) u :=
      (hasDerivAt_id u).log hu0.ne'
    have hd_f3 : HasDerivAt (fun v : ℝ ↦ 1 - y + v) 1 u := by
      simpa using (hasDerivAt_const u (1 - y)).fun_add (hasDerivAt_id u)
    have hd_f4 : HasDerivAt (fun v : ℝ ↦ 1 + y - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 + y)).fun_sub (hasDerivAt_id u)
    have hd_all : HasDerivAt
        (fun v : ℝ ↦ (v - y - 1) * Real.log (1 - v) + (y - v - 1) * Real.log v +
          (1 - y + v) * Real.log (1 - y) + (1 + y - v) * Real.log y) (K' u) u := by
      convert (((((hd_f1.fun_mul hd_l1u).fun_add (hd_f2.fun_mul hd_lu)).fun_add
        (hd_f3.mul_const (Real.log (1 - y)))).fun_add (hd_f4.mul_const (Real.log y)))) using 1
      have hlog_eq : Real.log ((1 - u) * (1 - y) / (u * y)) =
          Real.log (1 - u) - Real.log u + Real.log (1 - y) - Real.log y := by
        rw [Real.log_div (mul_pos h1u h1y).ne' (mul_pos hu0 hy0).ne',
          Real.log_mul h1u.ne' h1y.ne', Real.log_mul hu0.ne' hy0.ne']
        ring
      dsimp only [K']
      rw [hlog_eq]
      field_simp [hu0.ne', h1u.ne']
      ring
    refine hd_all.hasDerivWithinAt.congr (fun v hv ↦ hK_eq v ⟨hx0.trans hv.1, hv.2.trans hy_lt1⟩)
      (hK_eq u ⟨hu0, hu1⟩)
  have hK_anti : StrictAntiOn K (Icc x y) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x y) hK_cont hK_deriv fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_mem : u ∈ Icc x y := ⟨hu.1.le, hu.2.le⟩
    have hlt := hK'_mono hu_mem (right_mem_Icc.2 hxy.le) hu.2
    have hy_le : K' y ≤ 0 := by
      have hself := kernel_K_deriv_self_nonpos hy0 hy1
      have hsimp : (y + y - 1) / (y * (1 - y)) + Real.log ((1 - y) * (1 - y) / (y * y)) =
          (2 * y - 1) / (y * (1 - y)) + 2 * Real.log ((1 - y) / y) := by
        have heq : (1 - y) * (1 - y) / (y * y) = ((1 - y) / y) ^ 2 := by ring
        rw [heq, Real.log_pow]
        ring
      simpa [K', hsimp] using hself
    linarith
  have hKy : K y = 0 := by
    simp only [K, sub_self, zero_mul, div_self (mul_pos hy0 h1y).ne', Real.log_one]
  have hgt := hK_anti (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  linarith

private theorem phiMinus_one_sub_sub_phiPlus_kernel (cmdp : TwoStateStegaCMDP)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) (hp1 : cmdp.p 1 = 1 - x)
    (hp0 : cmdp.p 0 = y) :
    phiMinus cmdp (cmdp.p 1) - phiPlus cmdp (cmdp.p 0) =
      Real.log ((1 - x) * y / (x * (1 - y))) +
        cmdp.γ * (Real.log (y * (1 - y) / (x * (1 - x))) -
          (y - x) * Real.log ((1 - x) * (1 - y) / (x * y))) := by
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have h1y : 0 < 1 - y := sub_pos.2 hy1
  have h1sub : 1 - (1 - x) = x := by ring
  rw [phiMinus_def, phiPlus_def, hp1, hp0, h1sub]
  rw [Real.log_div hx0.ne' h1x.ne', Real.log_div h1y.ne' hy0.ne',
    Real.log_div (mul_pos h1x hy0).ne' (mul_pos hx0 h1y).ne',
    Real.log_div (mul_pos hy0 h1y).ne' (mul_pos hx0 h1x).ne',
    Real.log_div (mul_pos h1x h1y).ne' (mul_pos hx0 hy0).ne',
    Real.log_mul h1x.ne' hy0.ne', Real.log_mul hx0.ne' h1y.ne',
    Real.log_mul hy0.ne' h1y.ne', Real.log_mul hx0.ne' h1x.ne',
    Real.log_mul h1x.ne' h1y.ne', Real.log_mul hx0.ne' hy0.ne']
  ring

/-- Sign correspondence between `phiMinus cmdp (cmdp.p 1) - phiPlus cmdp (cmdp.p 0)` and
`cmdp.p 0 + cmdp.p 1 - 1` (i.e., `|1/2 - p_1| - |1/2 - p_0|`) for interior `(p_0, p_1)`. -/
theorem phiMinus_p1_sub_phiPlus_p0_signs (cmdp : TwoStateStegaCMDP)
    (hp0_pos : 0 < cmdp.p 0) (hp0_lt : cmdp.p 0 < 1 / 2)
    (hp1_ge : 1 / 2 ≤ cmdp.p 1) (hp1_lt : cmdp.p 1 < 1) :
    (cmdp.p 0 + cmdp.p 1 < 1 → phiMinus cmdp (cmdp.p 1) < phiPlus cmdp (cmdp.p 0)) ∧
      (cmdp.p 0 + cmdp.p 1 = 1 → phiMinus cmdp (cmdp.p 1) = phiPlus cmdp (cmdp.p 0)) ∧
      (1 < cmdp.p 0 + cmdp.p 1 → phiPlus cmdp (cmdp.p 0) < phiMinus cmdp (cmdp.p 1)) := by
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · set u := cmdp.p 0
    set v := 1 - cmdp.p 1
    have hu0 : 0 < u := hp0_pos
    have hv0 : 0 < v := sub_pos.2 hp1_lt
    have huv : u < v := by dsimp [u, v]; linarith
    have hv1 : v ≤ 1 / 2 := by dsimp [v]; linarith
    have hv_lt1 : v < 1 := lt_of_le_of_lt hv1 (by norm_num)
    have hu_lt1 : u < 1 := huv.trans hv_lt1
    have hident := phiMinus_one_sub_sub_phiPlus_kernel cmdp hv0 hv_lt1 hu0 hu_lt1
      (by dsimp [v]; ring) rfl
    have hswap : phiPlus cmdp (cmdp.p 0) - phiMinus cmdp (cmdp.p 1) =
        Real.log ((1 - u) * v / (u * (1 - v))) +
          cmdp.γ * (Real.log (v * (1 - v) / (u * (1 - u))) -
            (v - u) * Real.log ((1 - u) * (1 - v) / (u * v))) := by
      have hsub : phiPlus cmdp (cmdp.p 0) - phiMinus cmdp (cmdp.p 1) =
          -(phiMinus cmdp (cmdp.p 1) - phiPlus cmdp (cmdp.p 0)) := by ring
      have h1 : (1 - v) * u / (v * (1 - u)) = ((1 - u) * v / (u * (1 - v)))⁻¹ := by
        rw [inv_div]
        ring
      have h2 : u * (1 - u) / (v * (1 - v)) = (v * (1 - v) / (u * (1 - u)))⁻¹ :=
        (inv_div _ _).symm
      have h3 : (1 - v) * (1 - u) / (v * u) = (1 - u) * (1 - v) / (u * v) := by ring
      rw [hsub, hident, h1, h2, h3, Real.log_inv, Real.log_inv]
      ring
    have hratio_gt : 1 < (1 - u) * v / (u * (1 - v)) := by
      rw [one_lt_div (mul_pos hu0 (sub_pos.2 hv_lt1))]
      nlinarith
    have ht1 : 0 < Real.log ((1 - u) * v / (u * (1 - v))) :=
      Real.log_pos hratio_gt
    have ht2 : 0 ≤ cmdp.γ * (Real.log (v * (1 - v) / (u * (1 - u))) -
        (v - u) * Real.log ((1 - u) * (1 - v) / (u * v))) :=
      mul_nonneg cmdp.hγ_nonneg (kernel_K_pos hu0 huv hv1).le
    linarith
  · have href := phiMinus_one_sub_sub_phiPlus cmdp (t := cmdp.p 0)
      ⟨hp0_pos, hp0_lt.trans (by norm_num)⟩
    have hp1_eq : cmdp.p 1 = 1 - cmdp.p 0 := by linarith
    have hzero : 1 - cmdp.p 0 - cmdp.p 1 = 0 := by linarith
    rw [hp1_eq, ← sub_eq_zero, href, hzero, mul_zero, zero_mul]
  · set x := 1 - cmdp.p 1
    set y := cmdp.p 0
    have hx0 : 0 < x := sub_pos.2 hp1_lt
    have hy0 : 0 < y := hp0_pos
    have hxy : x < y := by dsimp [x, y]; linarith
    have hy1 : y ≤ 1 / 2 := hp0_lt.le
    have hy_lt1 : y < 1 := lt_of_le_of_lt hy1 (by norm_num)
    have hx_lt1 : x < 1 := hxy.trans hy_lt1
    have hident := phiMinus_one_sub_sub_phiPlus_kernel cmdp hx0 hx_lt1 hy0 hy_lt1
      (by dsimp [x]; ring) rfl
    have hratio_gt : 1 < (1 - x) * y / (x * (1 - y)) := by
      rw [one_lt_div (mul_pos hx0 (sub_pos.2 hy_lt1))]
      nlinarith
    have ht1 : 0 < Real.log ((1 - x) * y / (x * (1 - y))) :=
      Real.log_pos hratio_gt
    have ht2 : 0 ≤ cmdp.γ * (Real.log (y * (1 - y) / (x * (1 - x))) -
        (y - x) * Real.log ((1 - x) * (1 - y) / (x * y))) :=
      mul_nonneg cmdp.hγ_nonneg (kernel_K_pos hx0 hxy hy1).le
    linarith

end PotentialProperties

/-! ### Boundary Roots $\psi_0, \psi_1$ and Thresholds $b_l', b_h'$ -/

section BoundaryRootsAndThresholds

/-- Existence and uniqueness of the boundary root `psiZero cmdp ∈ (p_0, 1 - p_1]` solving
`phiPlus cmdp a0 = phiMinus cmdp (cmdp.p 1)` when `p_0 + p_1 < 1` and `1 / 2 ≤ p_1`. -/
theorem existsUnique_psiZero (cmdp : TwoStateStegaCMDP)
    (hp1_ge : 1 / 2 ≤ cmdp.p 1) (hsum : cmdp.p 0 + cmdp.p 1 < 1) :
    ∃! a0 ∈ Ioc (cmdp.p 0) (1 - cmdp.p 1), phiPlus cmdp a0 = phiMinus cmdp (cmdp.p 1) := by
  have hp1_lt : cmdp.p 1 < 1 := by linarith [(cmdp.hp 0).1]
  have hp0_lt : cmdp.p 0 < 1 / 2 := by linarith
  let δ : ℝ := min ((1 - cmdp.p 1) / 2) ((1 / 2) * Real.exp (-max 0 (phiMinus cmdp (cmdp.p 1))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
  have hδ_lt : δ < 1 - cmdp.p 1 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := hδ_lt.le.trans (by linarith)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hphi_δ : phiMinus cmdp (cmdp.p 1) ≤ phiPlus cmdp δ := by
    rw [phiPlus_def]
    have hratio : Real.exp (max 0 (phiMinus cmdp (cmdp.p 1))) ≤ (1 - δ) / δ := by
      have hδ_exp : δ ≤ (1 / 2) * Real.exp (-max 0 (phiMinus cmdp (cmdp.p 1))) := min_le_right _ _
      rw [Real.exp_neg] at hδ_exp
      rw [le_div_iff₀ hδ_pos]
      have h12 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
      calc
        Real.exp (max 0 (phiMinus cmdp (cmdp.p 1))) * δ
            ≤ Real.exp (max 0 (phiMinus cmdp (cmdp.p 1))) *
                ((1 / 2) * (Real.exp (max 0 (phiMinus cmdp (cmdp.p 1))))⁻¹) :=
              mul_le_mul_of_nonneg_left hδ_exp (Real.exp_pos _).le
        _ = 1 / 2 := by
              rw [mul_comm, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
        _ ≤ 1 - δ := h12
    have hlog1 : max 0 (phiMinus cmdp (cmdp.p 1)) ≤ Real.log ((1 - δ) / δ) :=
      (Real.le_log_iff_exp_le (div_pos h1δ_pos hδ_pos)).2 hratio
    have hlog1_nn : 0 ≤ Real.log ((1 - δ) / δ) := (le_max_left _ _).trans hlog1
    have hc : 1 ≤ 1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : 0 ≤ cmdp.γ * cmdp.p 0 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 0).1
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith
    have hterm1 : phiMinus cmdp (cmdp.p 1) ≤
        (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - δ) / δ) := by
      calc
        phiMinus cmdp (cmdp.p 1) ≤ max 0 (phiMinus cmdp (cmdp.p 1)) := le_max_right _ _
        _ ≤ Real.log ((1 - δ) / δ) := hlog1
        _ = 1 * Real.log ((1 - δ) / δ) := (one_mul _).symm
        _ ≤ (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log ((1 - δ) / δ) :=
              mul_le_mul_of_nonneg_right hc hlog1_nn
    have hlog2 : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ_pos.le (by linarith)
    have hterm2 : 2 * cmdp.γ * Real.log (1 - δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) cmdp.hγ_nonneg) hlog2
    linarith
  let a0L : ℝ := max (cmdp.p 0) δ
  have ha0L_pos : 0 < a0L := lt_of_lt_of_le hδ_pos (le_max_right _ _)
  have ha0L_le : a0L ≤ 1 - cmdp.p 1 := max_le (by linarith) hδ_lt.le
  have hphi_L : phiMinus cmdp (cmdp.p 1) ≤ phiPlus cmdp a0L := by
    rcases le_total (cmdp.p 0) δ with hle | hle
    · dsimp only [a0L]
      rw [max_eq_right hle]
      exact hphi_δ
    · dsimp only [a0L]
      rw [max_eq_left hle]
      exact (phiMinus_p1_sub_phiPlus_p0_signs cmdp (lt_of_lt_of_le hδ_pos hle) hp0_lt hp1_ge
        hp1_lt).1 hsum |>.le
  have hphi_R : phiPlus cmdp (1 - cmdp.p 1) ≤ phiMinus cmdp (cmdp.p 1) := by
    have href := phiMinus_one_sub_sub_phiPlus cmdp (t := 1 - cmdp.p 1)
      ⟨sub_pos.2 hp1_lt, by linarith⟩
    have h1sub : 1 - (1 - cmdp.p 1) = cmdp.p 1 := by ring
    rw [h1sub] at href
    have hlog_nn : 0 ≤ Real.log (cmdp.p 1 / (1 - cmdp.p 1)) :=
      Real.log_nonneg ((one_le_div (sub_pos.2 hp1_lt)).2 (by linarith))
    have hprod_nn : 0 ≤ 2 * cmdp.γ * (1 - cmdp.p 0 - cmdp.p 1) *
        Real.log (cmdp.p 1 / (1 - cmdp.p 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) cmdp.hγ_nonneg) (by linarith)) hlog_nn
    exact sub_nonneg.1 (href ▸ hprod_nn)
  have hsub_oo : Icc a0L (1 - cmdp.p 1) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha0L_pos hx.1, hx.2.trans_lt (by linarith)⟩
  have hcont : ContinuousOn (phiPlus cmdp) (Icc a0L (1 - cmdp.p 1)) :=
    (continuousOn_phiPlus cmdp).mono hsub_oo
  obtain ⟨a0, ha0_mem, ha0_eq⟩ := intermediate_value_Icc' ha0L_le hcont ⟨hphi_R, hphi_L⟩
  have ha0_gt : cmdp.p 0 < a0 := by
    rcases eq_or_lt_of_le (cmdp.hp 0).1 with hp0_zero | hp0_pos
    · rw [← hp0_zero]
      exact lt_of_lt_of_le ha0L_pos ha0_mem.1
    · have hp0_le : cmdp.p 0 ≤ a0 := (le_max_left _ _).trans ha0_mem.1
      refine lt_of_le_of_ne hp0_le fun heq ↦ ?_
      have hlt_p := (phiMinus_p1_sub_phiPlus_p0_signs cmdp hp0_pos hp0_lt hp1_ge hp1_lt).1 hsum
      rw [← heq] at ha0_eq
      linarith
  have hsub_oc : Icc a0L (1 - cmdp.p 1) ⊆ Ioc (0 : ℝ) (1 / 2) := fun x hx ↦
    ⟨lt_of_lt_of_le ha0L_pos hx.1, hx.2.trans (by linarith)⟩
  refine ⟨a0, ⟨⟨ha0_gt, ha0_mem.2⟩, ha0_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hy_oc : y ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨(cmdp.hp 0).1.trans_lt hy_mem.1, hy_mem.2.trans (by linarith)⟩
  exact (phiPlus_strictAntiOn cmdp).injOn hy_oc (hsub_oc ha0_mem) (hy_eq.trans ha0_eq.symm)

/-- Existence and uniqueness of the boundary root `psiOne cmdp ∈ [1 - p_0, p_1)` solving
`phiMinus cmdp a1 = phiPlus cmdp (cmdp.p 0)` when `1 < p_0 + p_1` and `p_0 < 1 / 2`. -/
theorem existsUnique_psiOne (cmdp : TwoStateStegaCMDP)
    (hp0_lt : cmdp.p 0 < 1 / 2) (hsum : 1 < cmdp.p 0 + cmdp.p 1) :
    ∃! a1 ∈ Ico (1 - cmdp.p 0) (cmdp.p 1), phiMinus cmdp a1 = phiPlus cmdp (cmdp.p 0) := by
  have hp0_pos : 0 < cmdp.p 0 := by linarith [(cmdp.hp 1).2]
  have hp1_ge : 1 / 2 ≤ cmdp.p 1 := by linarith
  have hphi_L : phiMinus cmdp (1 - cmdp.p 0) ≤ phiPlus cmdp (cmdp.p 0) := by
    have href := phiMinus_one_sub_sub_phiPlus cmdp (t := cmdp.p 0)
      ⟨hp0_pos, hp0_lt.trans (by norm_num)⟩
    have hlog_pos : 0 < Real.log ((1 - cmdp.p 0) / cmdp.p 0) :=
      Real.log_pos ((one_lt_div hp0_pos).2 (by linarith))
    have hprod_np : 2 * cmdp.γ * (1 - cmdp.p 0 - cmdp.p 1) *
        Real.log ((1 - cmdp.p 0) / cmdp.p 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) cmdp.hγ_nonneg) (by linarith))
        hlog_pos.le
    exact sub_nonpos.1 (href ▸ hprod_np)
  let ε : ℝ := min ((cmdp.p 1 - (1 - cmdp.p 0)) / 2)
    ((1 / 2) * Real.exp (-2 * max 0 (phiPlus cmdp (cmdp.p 0))))
  have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
  have hε_lt : ε < cmdp.p 1 - (1 - cmdp.p 0) := (min_le_left _ _).trans_lt (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := by
    have hle1 : Real.exp (-2 * max 0 (phiPlus cmdp (cmdp.p 0))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [le_max_left 0 (phiPlus cmdp (cmdp.p 0))])
    have : (1 / 2) * Real.exp (-2 * max 0 (phiPlus cmdp (cmdp.p 0))) ≤ 1 / 2 := by linarith
    exact (min_le_right _ _).trans this
  have h1ε_ge_half : 1 / 2 ≤ 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hphi_ε : phiPlus cmdp (cmdp.p 0) ≤ phiMinus cmdp (1 - ε) := by
    rw [phiMinus_eq_decomp cmdp ⟨by linarith, h1ε_lt1⟩]
    have hratio : Real.exp (2 * max 0 (phiPlus cmdp (cmdp.p 0))) ≤ (1 - ε) / ε := by
      have hε_exp : ε ≤ (1 / 2) * Real.exp (-2 * max 0 (phiPlus cmdp (cmdp.p 0))) :=
        min_le_right _ _
      have hexp : -2 * max 0 (phiPlus cmdp (cmdp.p 0)) =
          -(2 * max 0 (phiPlus cmdp (cmdp.p 0))) := by ring
      rw [hexp, Real.exp_neg] at hε_exp
      rw [le_div_iff₀ hε_pos]
      calc
        Real.exp (2 * max 0 (phiPlus cmdp (cmdp.p 0))) * ε
            ≤ Real.exp (2 * max 0 (phiPlus cmdp (cmdp.p 0))) *
                ((1 / 2) * (Real.exp (2 * max 0 (phiPlus cmdp (cmdp.p 0))))⁻¹) :=
              mul_le_mul_of_nonneg_left hε_exp (Real.exp_pos _).le
        _ = 1 / 2 := by
              rw [mul_comm, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
        _ ≤ 1 - ε := h1ε_ge_half
    have hlog1 : 2 * max 0 (phiPlus cmdp (cmdp.p 0)) ≤ Real.log ((1 - ε) / ε) :=
      (Real.le_log_iff_exp_le (div_pos (by linarith) hε_pos)).2 hratio
    have hlog1_nn : 0 ≤ Real.log ((1 - ε) / ε) :=
      (mul_nonneg (by norm_num) (le_max_left _ _)).trans hlog1
    have hc : 1 / 2 ≤ 1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1 := by
      have h0 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ * (1 / 2) :=
        mul_le_mul_of_nonneg_left hp0_lt.le cmdp.hγ_nonneg
      have h1 : cmdp.γ * cmdp.p 1 ≤ cmdp.γ :=
        mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 1).2
      linarith [cmdp.hγ_lt_one]
    have hterm1 : phiPlus cmdp (cmdp.p 0) ≤
        (1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log ((1 - ε) / ε) := by
      calc
        phiPlus cmdp (cmdp.p 0) ≤ max 0 (phiPlus cmdp (cmdp.p 0)) := le_max_right _ _
        _ = (1 / 2) * (2 * max 0 (phiPlus cmdp (cmdp.p 0))) := by ring
        _ ≤ (1 / 2) * Real.log ((1 - ε) / ε) := by linarith
        _ ≤ (1 + cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log ((1 - ε) / ε) :=
              mul_le_mul_of_nonneg_right hc hlog1_nn
    have hlog2 : Real.log ((1 - ε) * ε) ≤ 0 :=
      Real.log_nonpos (mul_pos (by linarith) hε_pos).le (by nlinarith)
    have hterm2 : cmdp.γ * Real.log ((1 - ε) * ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos cmdp.hγ_nonneg hlog2
    have h11 : 1 - (1 - ε) = ε := by ring
    rw [h11]
    linarith
  let a1R : ℝ := min (cmdp.p 1) (1 - ε)
  have h1p0_le : 1 - cmdp.p 0 ≤ 1 - ε := by linarith [(cmdp.hp 1).2]
  have ha1R_ge : 1 - cmdp.p 0 ≤ a1R := le_min (by linarith) h1p0_le
  have ha1R_le : a1R ≤ cmdp.p 1 := min_le_left _ _
  have ha1R_lt1 : a1R < 1 := (min_le_right _ _).trans_lt h1ε_lt1
  have hphi_R : phiPlus cmdp (cmdp.p 0) ≤ phiMinus cmdp a1R := by
    rcases le_total (cmdp.p 1) (1 - ε) with hle | hle
    · dsimp only [a1R]
      rw [min_eq_left hle]
      exact (phiMinus_p1_sub_phiPlus_p0_signs cmdp hp0_pos hp0_lt hp1_ge
        (hle.trans_lt h1ε_lt1)).2.2 hsum |>.le
    · dsimp only [a1R]
      rw [min_eq_right hle]
      exact hphi_ε
  have hsub_oo : Icc (1 - cmdp.p 0) a1R ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le (by linarith) hx.1, hx.2.trans_lt ha1R_lt1⟩
  have hcont : ContinuousOn (phiMinus cmdp) (Icc (1 - cmdp.p 0) a1R) :=
    (continuousOn_phiMinus cmdp).mono hsub_oo
  obtain ⟨a1, ha1_mem, ha1_eq⟩ := intermediate_value_Icc ha1R_ge hcont ⟨hphi_L, hphi_R⟩
  have ha1_lt : a1 < cmdp.p 1 := by
    rcases eq_or_lt_of_le (cmdp.hp 1).2 with hp1_one | hp1_lt
    · rw [hp1_one]
      exact ha1_mem.2.trans_lt ha1R_lt1
    · have ha1_le : a1 ≤ cmdp.p 1 := ha1_mem.2.trans ha1R_le
      refine lt_of_le_of_ne ha1_le fun heq ↦ ?_
      have hlt_p := (phiMinus_p1_sub_phiPlus_p0_signs cmdp hp0_pos hp0_lt hp1_ge hp1_lt).2.2 hsum
      rw [heq] at ha1_eq
      linarith
  have hsub_co : Icc (1 - cmdp.p 0) a1R ⊆ Ico (1 / 2) 1 := fun x hx ↦
    ⟨by linarith [hx.1], hx.2.trans_lt ha1R_lt1⟩
  refine ⟨a1, ⟨⟨ha1_mem.1, ha1_lt⟩, ha1_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hy_co : y ∈ Ico (1 / 2) 1 := ⟨by linarith [hy_mem.1], hy_mem.2.trans_le (cmdp.hp 1).2⟩
  exact (phiMinus_strictMonoOn cmdp hp0_lt).injOn hy_co (hsub_co ha1_mem) (hy_eq.trans ha1_eq.symm)

/-- Boundary root $\psi_0 = \Psi_{p_1}^{-1}(0) \in (p_0, 1 - p_1]$ when $p_0 + p_1 < 1$
(Eq. (43)). -/
def psiZero (cmdp : TwoStateStegaCMDP) : ℝ :=
  if h : 1 / 2 ≤ cmdp.p 1 ∧ cmdp.p 0 + cmdp.p 1 < 1 then
    Classical.choose (existsUnique_psiZero cmdp h.1 h.2).exists
  else
    cmdp.p 0

/-- Definitional unfolding of `psiZero`. -/
lemma psiZero_def (cmdp : TwoStateStegaCMDP) :
    psiZero cmdp =
      if h : 1 / 2 ≤ cmdp.p 1 ∧ cmdp.p 0 + cmdp.p 1 < 1 then
        Classical.choose (existsUnique_psiZero cmdp h.1 h.2).exists
      else
        cmdp.p 0 := rfl

/-- Specification of `psiZero`: when $\frac{1}{2} \le p_1$ and $p_0 + p_1 < 1$,
`psiZero cmdp ∈ (p_0, 1 - p_1]` and `phiPlus cmdp (psiZero cmdp) = phiMinus cmdp (cmdp.p 1)`. -/
theorem psiZero_spec (cmdp : TwoStateStegaCMDP)
    (hp1 : 1 / 2 ≤ cmdp.p 1) (hsum : cmdp.p 0 + cmdp.p 1 < 1) :
    psiZero cmdp ∈ Ioc (cmdp.p 0) (1 - cmdp.p 1) ∧
      phiPlus cmdp (psiZero cmdp) = phiMinus cmdp (cmdp.p 1) := by
  have h : 1 / 2 ≤ cmdp.p 1 ∧ cmdp.p 0 + cmdp.p 1 < 1 := ⟨hp1, hsum⟩
  rw [psiZero_def]
  simp only [h]
  exact Classical.choose_spec (existsUnique_psiZero cmdp hp1 hsum).exists

/-- Uniqueness of `psiZero` on `(0, 1 / 2]`. -/
theorem eq_psiZero_of (cmdp : TwoStateStegaCMDP)
    (hp1 : 1 / 2 ≤ cmdp.p 1) (hsum : cmdp.p 0 + cmdp.p 1 < 1)
    {a0 : ℝ} (ha0 : a0 ∈ Ioc (0 : ℝ) (1 / 2)) (heq : phiPlus cmdp a0 = phiMinus cmdp (cmdp.p 1)) :
    a0 = psiZero cmdp := by
  obtain ⟨hmem, hphi⟩ := psiZero_spec cmdp hp1 hsum
  have hmem_oc : psiZero cmdp ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨(cmdp.hp 0).1.trans_lt hmem.1, hmem.2.trans (by linarith)⟩
  exact (phiPlus_strictAntiOn cmdp).injOn ha0 hmem_oc (heq.trans hphi.symm)

/-- Boundary root $\psi_1 = \Psi_{p_0}^{-1}(0) \in [1 - p_0, p_1)$ when $p_0 + p_1 > 1$
(Eq. (43)). -/
def psiOne (cmdp : TwoStateStegaCMDP) : ℝ :=
  if h : cmdp.p 0 < 1 / 2 ∧ 1 < cmdp.p 0 + cmdp.p 1 then
    Classical.choose (existsUnique_psiOne cmdp h.1 h.2).exists
  else
    cmdp.p 1

/-- Definitional unfolding of `psiOne`. -/
lemma psiOne_def (cmdp : TwoStateStegaCMDP) :
    psiOne cmdp =
      if h : cmdp.p 0 < 1 / 2 ∧ 1 < cmdp.p 0 + cmdp.p 1 then
        Classical.choose (existsUnique_psiOne cmdp h.1 h.2).exists
      else
        cmdp.p 1 := rfl

/-- Specification of `psiOne`: when $p_0 < \frac{1}{2}$ and $1 < p_0 + p_1$,
`psiOne cmdp ∈ [1 - p_0, p_1)` and `phiMinus cmdp (psiOne cmdp) = phiPlus cmdp (cmdp.p 0)`. -/
theorem psiOne_spec (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hsum : 1 < cmdp.p 0 + cmdp.p 1) :
    psiOne cmdp ∈ Ico (1 - cmdp.p 0) (cmdp.p 1) ∧
      phiMinus cmdp (psiOne cmdp) = phiPlus cmdp (cmdp.p 0) := by
  have h : cmdp.p 0 < 1 / 2 ∧ 1 < cmdp.p 0 + cmdp.p 1 := ⟨hp0, hsum⟩
  rw [psiOne_def]
  simp only [h]
  exact Classical.choose_spec (existsUnique_psiOne cmdp hp0 hsum).exists

/-- Uniqueness of `psiOne` on `[1 / 2, 1)`. -/
theorem eq_psiOne_of (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hsum : 1 < cmdp.p 0 + cmdp.p 1)
    {a1 : ℝ} (ha1 : a1 ∈ Ico (1 / 2) 1) (heq : phiMinus cmdp a1 = phiPlus cmdp (cmdp.p 0)) :
    a1 = psiOne cmdp := by
  obtain ⟨hmem, hphi⟩ := psiOne_spec cmdp hp0 hsum
  have hmem_co : psiOne cmdp ∈ Ico (1 / 2) 1 :=
    ⟨by linarith [hmem.1], hmem.2.trans_le (cmdp.hp 1).2⟩
  exact (phiMinus_strictMonoOn cmdp hp0).injOn ha1 hmem_co (heq.trans hphi.symm)

/-- Lower regime threshold $b_l'$ in Theorem 3 (Eq. (40)). -/
def diffSideLowThreshold (cmdp : TwoStateStegaCMDP) : ℝ :=
  if cmdp.p 0 + cmdp.p 1 < 1 then
    2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) /
      (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)) * (psiZero cmdp - cmdp.p 0)
  else if 1 < cmdp.p 0 + cmdp.p 1 then
    2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) /
      (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)) * (cmdp.p 1 - psiOne cmdp)
  else
    0

/-- Definitional unfolding of `diffSideLowThreshold`. -/
lemma diffSideLowThreshold_def (cmdp : TwoStateStegaCMDP) :
    diffSideLowThreshold cmdp =
      if cmdp.p 0 + cmdp.p 1 < 1 then
        2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) /
          (1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1)) * (psiZero cmdp - cmdp.p 0)
      else if 1 < cmdp.p 0 + cmdp.p 1 then
        2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) /
          (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp)) * (cmdp.p 1 - psiOne cmdp)
      else
        0 := rfl

/-- Upper regime threshold $b_h' = (2\mathbf{d}_0^\gamma + \gamma)(1 - p_0 - p_1) + 2p_1 - 1$
in Theorem 3 (Eq. (41)). -/
def diffSideHighThreshold (cmdp : TwoStateStegaCMDP) : ℝ :=
  (2 * cmdp.discountedInit 0 + cmdp.γ) * (1 - cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1

/-- Definitional unfolding of `diffSideHighThreshold`. -/
lemma diffSideHighThreshold_def (cmdp : TwoStateStegaCMDP) :
    diffSideHighThreshold cmdp =
      (2 * cmdp.discountedInit 0 + cmdp.γ) * (1 - cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1 := rfl

/-- At `(1 / 2, 1 / 2)`, `diffSideMargCost cmdp (1 / 2) (1 / 2) = diffSideHighThreshold cmdp / 2`
(Appendix B.3 Eq. (94)). -/
theorem diffSideMargCost_half_half (cmdp : TwoStateStegaCMDP) :
    diffSideMargCost cmdp (1 / 2) (1 / 2) = diffSideHighThreshold cmdp / 2 := by
  rw [diffSideMargCost_def, diffSideHighThreshold_def, visitationDist_zero, visitationDist_one]
  dsimp
  have hden : (1 : ℝ) - cmdp.γ * (1 / 2) + cmdp.γ * (1 / 2) = 1 := by ring
  rw [hden, div_one, div_one]
  ring

/-- Nonnegativity of `diffSideLowThreshold cmdp` for $p_0 < \frac{1}{2} \le p_1$. -/
theorem diffSideLowThreshold_nonneg (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) :
    0 ≤ diffSideLowThreshold cmdp := by
  rw [diffSideLowThreshold_def]
  split_ifs with hlt hgt
  · obtain ⟨hmem, _⟩ := psiZero_spec cmdp hp1 hlt
    have hnum : 0 ≤ cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 :=
      add_nonneg (cmdp.discountedInit_nonneg 0) (mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1)
    have hden : 0 < 1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * psiZero cmdp ≤ cmdp.γ :=
        mul_le_of_le_one_right cmdp.hγ_nonneg (hmem.2.trans (by linarith [(cmdp.hp 1).1]))
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hnum hden.le)) (by linarith [hmem.1])
  · obtain ⟨hmem, _⟩ := psiOne_spec cmdp hp0 hgt
    have hnum : 0 ≤ 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
      linarith
    have hden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * psiOne cmdp :=
        mul_nonneg cmdp.hγ_nonneg (by linarith [hmem.1, hp0])
      linarith [cmdp.hγ_lt_one]
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hnum hden.le)) (by linarith [hmem.2])
  · exact le_rfl

end BoundaryRootsAndThresholds

/-! ### Bimonotonicity of $m(a_0, a_1)$ and Singleton Proof for $S_b$ (Appendix B.3) -/

section CoupledSetUniqueness

/-- Exact two-step decomposition for `diffSideMargCost cmdp a0' a1' - diffSideMargCost cmdp a0 a1`
(Appendix B.3). -/
theorem diffSideMargCost_sub_eq (cmdp : TwoStateStegaCMDP) (a0 a1 a0' a1' : ℝ)
    (hden1 : 1 - cmdp.γ * a0' + cmdp.γ * a1' ≠ 0)
    (hden2 : 1 - cmdp.γ * a0 + cmdp.γ * a1' ≠ 0)
    (hden3 : 1 - cmdp.γ * a0 + cmdp.γ * a1 ≠ 0) :
    diffSideMargCost cmdp a0' a1' - diffSideMargCost cmdp a0 a1 =
      (a0' - a0) * (cmdp.discountedInit 0 + cmdp.γ * a1') *
        (1 + 2 * cmdp.γ * a1' - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) /
        ((1 - cmdp.γ * a0' + cmdp.γ * a1') * (1 - cmdp.γ * a0 + cmdp.γ * a1')) +
      (a1 - a1') * (1 - cmdp.γ * a0 - cmdp.discountedInit 0) *
        (1 - 2 * cmdp.γ * a0 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) /
        ((1 - cmdp.γ * a0 + cmdp.γ * a1) * (1 - cmdp.γ * a0 + cmdp.γ * a1')) := by
  rw [diffSideMargCost_def, diffSideMargCost_def, visitationDist_zero, visitationDist_one,
    visitationDist_zero, visitationDist_one]
  dsimp
  field_simp [hden1, hden2, hden3]
  ring

/-- Strict opposite-direction monotonicity of `diffSideMargCost`: if `0 ≤ a0 ≤ a0' ≤ 1/2` and
`1/2 ≤ a1' ≤ a1 ≤ 1` with strict progress in a state having positive flow weight
`(a0 < a0' ∧ 0 < cmdp.discountedInit 0 + cmdp.γ * a1') ∨
(a1' < a1 ∧ 0 < 1 - cmdp.γ * a0 - cmdp.discountedInit 0)`, then
`diffSideMargCost cmdp a0 a1 < diffSideMargCost cmdp a0' a1'`. -/
theorem diffSideMargCost_lt_of_le_of_ge (cmdp : TwoStateStegaCMDP) {a0 a1 a0' a1' : ℝ}
    (ha0_nn : 0 ≤ a0) (ha0_le : a0 ≤ a0') (ha0'_le : a0' ≤ 1 / 2)
    (ha1'_ge : 1 / 2 ≤ a1') (ha1'_le : a1' ≤ a1) (ha1_le : a1 ≤ 1)
    (hne : (a0 < a0' ∧ 0 < cmdp.discountedInit 0 + cmdp.γ * a1') ∨
      (a1' < a1 ∧ 0 < 1 - cmdp.γ * a0 - cmdp.discountedInit 0)) :
    diffSideMargCost cmdp a0 a1 < diffSideMargCost cmdp a0' a1' := by
  have ha0_mem : ∀ s, ![a0, a1] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have ha0'_mem : ∀ s, ![a0', a1'] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have ha_mix_mem : ∀ s, ![a0, a1'] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hden1 : 0 < 1 - cmdp.γ * a0' + cmdp.γ * a1' := visitationDenom_pos cmdp ha0'_mem
  have hden2 : 0 < 1 - cmdp.γ * a0 + cmdp.γ * a1' := visitationDenom_pos cmdp ha_mix_mem
  have hden3 : 0 < 1 - cmdp.γ * a0 + cmdp.γ * a1 := visitationDenom_pos cmdp ha0_mem
  rw [← sub_pos, diffSideMargCost_sub_eq cmdp a0 a1 a0' a1' hden1.ne' hden2.ne' hden3.ne']
  set w0 := cmdp.discountedInit 0 + cmdp.γ * a1'
  set w1 := 1 - cmdp.γ * a0 - cmdp.discountedInit 0
  have hw0_nn : 0 ≤ w0 :=
    add_nonneg (cmdp.discountedInit_nonneg 0) (mul_nonneg cmdp.hγ_nonneg (by linarith))
  have hw1_nn : 0 ≤ w1 := by
    have h1 : cmdp.γ * a0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (by linarith)
    have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
    linarith
  have hc0_pos : 0 < 1 + 2 * cmdp.γ * a1' - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1 := by
    have h1 : cmdp.γ ≤ 2 * cmdp.γ * a1' := by nlinarith [cmdp.hγ_nonneg]
    have h2 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h3 : cmdp.γ * cmdp.p 1 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 1).2
    linarith [cmdp.hγ_lt_one]
  have hc1_pos : 0 < 1 - 2 * cmdp.γ * a0 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
    have h1 : 2 * cmdp.γ * a0 ≤ cmdp.γ := by nlinarith [cmdp.hγ_nonneg]
    have h2 : 0 ≤ cmdp.γ * cmdp.p 0 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 0).1
    have h3 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  have ht1_nn : 0 ≤ (a0' - a0) * w0 *
      (1 + 2 * cmdp.γ * a1' - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) /
      ((1 - cmdp.γ * a0' + cmdp.γ * a1') * (1 - cmdp.γ * a0 + cmdp.γ * a1')) :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 ha0_le) hw0_nn) hc0_pos.le)
      (mul_pos hden1 hden2).le
  have ht2_nn : 0 ≤ (a1 - a1') * w1 *
      (1 - 2 * cmdp.γ * a0 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) /
      ((1 - cmdp.γ * a0 + cmdp.γ * a1) * (1 - cmdp.γ * a0 + cmdp.γ * a1')) :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 ha1'_le) hw1_nn) hc1_pos.le)
      (mul_pos hden3 hden2).le
  rcases hne with ⟨ha0_lt, hw0_pos⟩ | ⟨ha1_lt, hw1_pos⟩
  · have ht1_pos : 0 < (a0' - a0) * w0 *
        (1 + 2 * cmdp.γ * a1' - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) /
        ((1 - cmdp.γ * a0' + cmdp.γ * a1') * (1 - cmdp.γ * a0 + cmdp.γ * a1')) :=
      div_pos (mul_pos (mul_pos (sub_pos.2 ha0_lt) hw0_pos) hc0_pos) (mul_pos hden1 hden2)
    linarith
  · have ht2_pos : 0 < (a1 - a1') * w1 *
        (1 - 2 * cmdp.γ * a0 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) /
        ((1 - cmdp.γ * a0 + cmdp.γ * a1) * (1 - cmdp.γ * a0 + cmdp.γ * a1')) :=
      div_pos (mul_pos (mul_pos (sub_pos.2 ha1_lt) hw1_pos) hc1_pos) (mul_pos hden3 hden2)
    linarith

/-- Uniqueness of solutions in `diffSideCoupledSet cmdp b` ($|S_b| \le 1$) for ALL `b : ℝ`
(Appendix B.3 `\label{sec:appendix_sbnonempty}`). -/
theorem diffSideCoupledSet_subsingleton (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (b : ℝ) :
    (diffSideCoupledSet cmdp b).Subsingleton := by
  intro q hq q' hq'
  rcases hq with ⟨hq1, hq2, hq1_oo, hq2_oo, hphi, hm⟩
  rcases hq' with ⟨hq1', hq2', hq1'_oo, hq2'_oo, hphi', hm'⟩
  have h_order : ∀ {u v : ℝ × ℝ}, u ∈ diffSideCoupledSet cmdp b → v ∈ diffSideCoupledSet cmdp b →
      (u.1 ≤ v.1 ↔ v.2 ≤ u.2) := by
    intro u v ⟨hu1, hu2, hu1_oo, hu2_oo, huphi, _⟩ ⟨hv1, hv2, hv1_oo, hv2_oo, hvphi, _⟩
    have hu1_oc : u.1 ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hu1_oo.1, hu1.2⟩
    have hv1_oc : v.1 ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hv1_oo.1, hv1.2⟩
    have hu2_co : u.2 ∈ Ico (1 / 2) 1 := ⟨hu2.1, hu2_oo.2⟩
    have hv2_co : v.2 ∈ Ico (1 / 2) 1 := ⟨hv2.1, hv2_oo.2⟩
    constructor
    · intro hle
      by_contra! hlt
      have h1 : phiPlus cmdp v.1 ≤ phiPlus cmdp u.1 :=
        (phiPlus_strictAntiOn cmdp).antitoneOn hu1_oc hv1_oc hle
      have h2 : phiMinus cmdp u.2 < phiMinus cmdp v.2 :=
        phiMinus_strictMonoOn cmdp hp0 hu2_co hv2_co hlt
      linarith
    · intro hle
      by_contra! hlt
      have h1 : phiMinus cmdp v.2 ≤ phiMinus cmdp u.2 :=
        (phiMinus_strictMonoOn cmdp hp0).monotoneOn hv2_co hu2_co hle
      have h2 : phiPlus cmdp u.1 < phiPlus cmdp v.1 :=
        phiPlus_strictAntiOn cmdp hv1_oc hu1_oc hlt
      linarith
  have hq_mem : q ∈ diffSideCoupledSet cmdp b := ⟨hq1, hq2, hq1_oo, hq2_oo, hphi, hm⟩
  have hq'_mem : q' ∈ diffSideCoupledSet cmdp b := ⟨hq1', hq2', hq1'_oo, hq2'_oo, hphi', hm'⟩
  rcases lt_trichotomy q.1 q'.1 with hlt | heq | hgt
  · have hlt2 : q'.2 < q.2 := by
      by_contra! hle
      have hle1 : q'.1 ≤ q.1 := (h_order hq'_mem hq_mem).2 hle
      linarith
    have ha_mix : ∀ s, ![q.1, q'.2] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      fin_cases s <;> dsimp
      · exact ⟨hq1_oo.1.le, hq1.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hq2'.1, hq2'_oo.2.le⟩
    have hden := visitationDenom_pos cmdp ha_mix
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hden
    have hw_or : 0 < cmdp.discountedInit 0 + cmdp.γ * q'.2 ∨
        0 < 1 - cmdp.γ * q.1 - cmdp.discountedInit 0 := by
      by_contra! hboth
      linarith
    have hne : (q.1 < q'.1 ∧ 0 < cmdp.discountedInit 0 + cmdp.γ * q'.2) ∨
        (q'.2 < q.2 ∧ 0 < 1 - cmdp.γ * q.1 - cmdp.discountedInit 0) :=
      hw_or.imp (fun hw0 ↦ ⟨hlt, hw0⟩) (fun hw1 ↦ ⟨hlt2, hw1⟩)
    have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp hq1_oo.1.le hlt.le hq1'.2
      hq2'.1 hlt2.le hq2_oo.2.le hne
    linarith
  · have h2_eq : q.2 = q'.2 :=
      le_antisymm ((h_order hq'_mem hq_mem).1 heq.symm.le) ((h_order hq_mem hq'_mem).1 heq.le)
    exact Prod.ext heq h2_eq
  · have hlt2 : q.2 < q'.2 := by
      by_contra! hle
      have hle1 : q.1 ≤ q'.1 := (h_order hq_mem hq'_mem).2 hle
      linarith
    have ha_mix : ∀ s, ![q'.1, q.2] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      fin_cases s <;> dsimp
      · exact ⟨hq1'_oo.1.le, hq1'.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hq2.1, hq2_oo.2.le⟩
    have hden := visitationDenom_pos cmdp ha_mix
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hden
    have hw_or : 0 < cmdp.discountedInit 0 + cmdp.γ * q.2 ∨
        0 < 1 - cmdp.γ * q'.1 - cmdp.discountedInit 0 := by
      by_contra! hboth
      linarith
    have hne : (q'.1 < q.1 ∧ 0 < cmdp.discountedInit 0 + cmdp.γ * q.2) ∨
        (q.2 < q'.2 ∧ 0 < 1 - cmdp.γ * q'.1 - cmdp.discountedInit 0) :=
      hw_or.imp (fun hw0 ↦ ⟨hgt, hw0⟩) (fun hw1 ↦ ⟨hlt2, hw1⟩)
    have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp hq1'_oo.1.le hgt.le hq1.2
      hq2.1 hlt2.le hq2'_oo.2.le hne
    linarith

private theorem exists_coupled_on_compact_arc (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2)
    {a0L a1R : ℝ} (ha0L_pos : 0 < a0L) (hp0_le : cmdp.p 0 ≤ a0L) (ha0L_le : a0L ≤ 1 / 2)
    (ha1R_ge : 1 / 2 ≤ a1R) (ha1R_le : a1R ≤ cmdp.p 1) (ha1R_lt1 : a1R < 1)
    (hmatch : phiPlus cmdp a0L = phiMinus cmdp a1R)
    {b : ℝ} (hlo : 2 * diffSideMargCost cmdp a0L a1R ≤ b)
    (hhi : b ≤ diffSideHighThreshold cmdp) :
    (diffSideCoupledSet cmdp b).Nonempty := by
  let S0 : Type := Icc a0L (1 / 2)
  let S1 : Type := Icc (1 / 2) a1R
  let T : Type := Icc (phiMinus cmdp (1 / 2)) (phiMinus cmdp a1R)
  have hS0_sub : Icc a0L (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha0L_pos hx.1, hx.2.trans_lt (by norm_num)⟩
  have hS1_sub : Icc (1 / 2) a1R ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
    ⟨lt_of_lt_of_le (by norm_num) hy.1, hy.2.trans_lt ha1R_lt1⟩
  have hS0_oc : Icc a0L (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) := fun x hx ↦
    ⟨lt_of_lt_of_le ha0L_pos hx.1, hx.2⟩
  have hS1_co : Icc (1 / 2) a1R ⊆ Ico (1 / 2) 1 := fun y hy ↦
    ⟨hy.1, hy.2.trans_lt ha1R_lt1⟩
  have hphiMinus_mono : StrictMonoOn (phiMinus cmdp) (Icc (1 / 2) a1R) :=
    (phiMinus_strictMonoOn cmdp hp0).mono hS1_co
  have hphiMinus_cont : ContinuousOn (phiMinus cmdp) (Icc (1 / 2) a1R) :=
    (continuousOn_phiMinus cmdp).mono hS1_sub
  have himg1 : phiMinus cmdp '' Icc (1 / 2) a1R =
      Icc (phiMinus cmdp (1 / 2)) (phiMinus cmdp a1R) :=
    hphiMinus_cont.image_Icc_of_monotoneOn ha1R_ge hphiMinus_mono.monotoneOn
  let e1 : S1 ≃ T :=
    { toFun := fun y ↦ ⟨phiMinus cmdp y.1, himg1.subset (mem_image_of_mem _ y.2)⟩
      invFun := fun t ↦
        ⟨Classical.choose (himg1.superset t.2), (Classical.choose_spec (himg1.superset t.2)).1⟩
      left_inv := fun y ↦ Subtype.ext <|
        hphiMinus_mono.injOn
          (Classical.choose_spec (himg1.superset (himg1.subset (mem_image_of_mem _ y.2)))).1
          y.2
          (Classical.choose_spec (himg1.superset (himg1.subset (mem_image_of_mem _ y.2)))).2
      right_inv := fun t ↦ Subtype.ext <| (Classical.choose_spec (himg1.superset t.2)).2 }
  have he1_cont : Continuous e1 := by
    refine Continuous.subtype_mk ?_ _
    exact hphiMinus_cont.comp_continuous continuous_subtype_val fun y ↦ y.2
  let _ : CompactSpace S1 := isCompact_iff_compactSpace.mp isCompact_Icc
  let e1_homeo : S1 ≃ₜ T := he1_cont.homeoOfEquivCompactToT2
  have hphiPlus_anti : StrictAntiOn (phiPlus cmdp) (Icc a0L (1 / 2)) :=
    (phiPlus_strictAntiOn cmdp).mono hS0_oc
  have hphiPlus_cont : ContinuousOn (phiPlus cmdp) (Icc a0L (1 / 2)) :=
    (continuousOn_phiPlus cmdp).mono hS0_sub
  let fT : S0 → T := fun x ↦ ⟨phiPlus cmdp x.1, by
    refine ⟨?_, ?_⟩
    · rw [← phiPlus_half_eq_phiMinus_half]
      exact hphiPlus_anti.antitoneOn x.2 ⟨ha0L_le, le_rfl⟩ x.2.2
    · rw [← hmatch]
      exact hphiPlus_anti.antitoneOn ⟨le_rfl, ha0L_le⟩ x.2 x.2.1⟩
  have hfT_cont : Continuous fT := by
    refine Continuous.subtype_mk ?_ _
    exact hphiPlus_cont.comp_continuous continuous_subtype_val fun x ↦ x.2
  let g : ℝ → ℝ := fun x ↦
    if hx : x ∈ Icc a0L (1 / 2) then (e1_homeo.symm (fT ⟨x, hx⟩)).1 else 1 / 2
  have hg_mem : ∀ x ∈ Icc a0L (1 / 2), g x ∈ Icc (1 / 2) a1R := fun x hx ↦ by
    dsimp [g]
    simp only [hx, ↓reduceDIte]
    exact (e1_homeo.symm (fT ⟨x, hx⟩)).2
  have hg_phi : ∀ x ∈ Icc a0L (1 / 2), phiMinus cmdp (g x) = phiPlus cmdp x := fun x hx ↦ by
    dsimp [g]
    simp only [hx, ↓reduceDIte]
    have hinv := e1_homeo.apply_symm_apply (fT ⟨x, hx⟩)
    exact congrArg Subtype.val hinv
  have hg_cont : ContinuousOn g (Icc a0L (1 / 2)) := by
    have hsub_cont : Continuous (fun x : S0 ↦ (e1_homeo.symm (fT x)).1) :=
      continuous_subtype_val.comp (e1_homeo.symm.continuous.comp hfT_cont)
    exact continuousOn_iff_continuous_domRestrict.2 <| hsub_cont.congr fun ⟨x, hx⟩ ↦ by
      dsimp [g, domRestrict]
      simp only [hx, ↓reduceDIte]
  have hg_L : g a0L = a1R := by
    have hmemL := left_mem_Icc.2 ha0L_le
    exact hphiMinus_mono.injOn (hg_mem a0L hmemL) ⟨ha1R_ge, le_rfl⟩
      ((hg_phi a0L hmemL).trans hmatch)
  have hg_R : g (1 / 2) = 1 / 2 := by
    have hmemR := right_mem_Icc.2 ha0L_le
    exact hphiMinus_mono.injOn (hg_mem (1 / 2) hmemR) ⟨le_rfl, ha1R_ge⟩
      ((hg_phi (1 / 2) hmemR).trans (phiPlus_half_eq_phiMinus_half cmdp))
  let M_fn : ℝ → ℝ := fun x ↦ diffSideMargCost cmdp x (g x)
  have hM_cont : ContinuousOn M_fn (Icc a0L (1 / 2)) := by
    intro x hx
    have hx_mem : ∀ s, ![x, g x] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      fin_cases s <;> dsimp
      · exact ⟨(hS0_sub hx).1.le, (hS0_sub hx).2.le⟩
      · exact ⟨(hS1_sub (hg_mem x hx)).1.le, (hS1_sub (hg_mem x hx)).2.le⟩
    have hden_pos : 0 < 1 - cmdp.γ * x + cmdp.γ * g x := visitationDenom_pos cmdp hx_mem
    have hden_cont : ContinuousWithinAt (fun u ↦ 1 - cmdp.γ * u + cmdp.γ * g u)
        (Icc a0L (1 / 2)) x :=
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)).add
        (continuousWithinAt_const.mul (hg_cont x hx))
    have hd0_cont : ContinuousWithinAt (fun u ↦ visitationDist cmdp ![u, g u] 0)
        (Icc a0L (1 / 2)) x := by
      simp_rw [visitationDist_zero]
      exact (continuousWithinAt_const.add (continuousWithinAt_const.mul (hg_cont x hx))).div
        hden_cont hden_pos.ne'
    have hd1_cont : ContinuousWithinAt (fun u ↦ visitationDist cmdp ![u, g u] 1)
        (Icc a0L (1 / 2)) x := by
      simp_rw [visitationDist_one]
      exact ((continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)).sub
        continuousWithinAt_const).div hden_cont hden_pos.ne'
    exact (hd0_cont.mul (continuousWithinAt_id.sub continuousWithinAt_const)).add
      (hd1_cont.mul (continuousWithinAt_const.sub (hg_cont x hx)))
  have hML : M_fn a0L = diffSideMargCost cmdp a0L a1R := by
    dsimp [M_fn]; rw [hg_L]
  have hMR : M_fn (1 / 2) = diffSideHighThreshold cmdp / 2 := by
    dsimp [M_fn]; rw [hg_R, diffSideMargCost_half_half]
  obtain ⟨a0, ha0_mem, ha0_eq⟩ := intermediate_value_Icc ha0L_le hM_cont
    (show b / 2 ∈ Icc (M_fn a0L) (M_fn (1 / 2)) from ⟨by linarith, by linarith⟩)
  refine ⟨(a0, g a0), ?_⟩
  rw [mem_diffSideCoupledSet_iff]
  refine ⟨⟨hp0_le.trans ha0_mem.1, ha0_mem.2⟩,
    ⟨(hg_mem a0 ha0_mem).1, (hg_mem a0 ha0_mem).2.trans ha1R_le⟩,
    hS0_sub ha0_mem, hS1_sub (hg_mem a0 ha0_mem), hg_phi a0 ha0_mem, ha0_eq⟩

private theorem diffSideLowThreshold_eq_double_margCost_left (cmdp : TwoStateStegaCMDP)
    (hp1 : 1 / 2 ≤ cmdp.p 1) (hsum : cmdp.p 0 + cmdp.p 1 < 1) :
    diffSideLowThreshold cmdp = 2 * diffSideMargCost cmdp (psiZero cmdp) (cmdp.p 1) := by
  obtain ⟨hmem, _⟩ := psiZero_spec cmdp hp1 hsum
  have hψ_mem : ∀ s, ![psiZero cmdp, cmdp.p 1] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp
    · exact ⟨(cmdp.hp 0).1.trans hmem.1.le, hmem.2.trans (by linarith [(cmdp.hp 1).1])⟩
    · exact cmdp.hp 1
  have hden_ne : 1 - cmdp.γ * psiZero cmdp + cmdp.γ * cmdp.p 1 ≠ 0 :=
    (visitationDenom_pos cmdp hψ_mem).ne'
  rw [diffSideLowThreshold_def]
  simp only [hsum, ↓reduceIte]
  rw [diffSideMargCost_def, visitationDist_zero, visitationDist_one]
  dsimp
  field_simp [hden_ne]
  ring

private theorem diffSideLowThreshold_eq_double_margCost_right (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hsum : 1 < cmdp.p 0 + cmdp.p 1) :
    diffSideLowThreshold cmdp = 2 * diffSideMargCost cmdp (cmdp.p 0) (psiOne cmdp) := by
  obtain ⟨hmem, _⟩ := psiOne_spec cmdp hp0 hsum
  have hψ_mem : ∀ s, ![cmdp.p 0, psiOne cmdp] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    fin_cases s <;> dsimp
    · exact cmdp.hp 0
    · exact ⟨by linarith [hmem.1, hp0], hmem.2.le.trans (cmdp.hp 1).2⟩
  have hden_ne : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * psiOne cmdp ≠ 0 :=
    (visitationDenom_pos cmdp hψ_mem).ne'
  have hnot_lt : ¬(cmdp.p 0 + cmdp.p 1 < 1) := not_lt.2 hsum.le
  rw [diffSideLowThreshold_def]
  simp only [hnot_lt, hsum, ↓reduceIte]
  rw [diffSideMargCost_def, visitationDist_zero, visitationDist_one]
  dsimp
  field_simp [hden_ne]
  ring

/-- `diffSideLowThreshold cmdp ≤ diffSideHighThreshold cmdp` for $p_0 < \frac{1}{2} \le p_1$. -/
theorem diffSideLowThreshold_le_highThreshold (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) :
    diffSideLowThreshold cmdp ≤ diffSideHighThreshold cmdp := by
  rcases lt_trichotomy (cmdp.p 0 + cmdp.p 1) 1 with hlt | heq | hgt
  · have hhalf : diffSideHighThreshold cmdp =
        2 * diffSideMargCost cmdp (1 / 2) (1 / 2) := by
      rw [diffSideMargCost_half_half]
      ring
    rw [diffSideLowThreshold_eq_double_margCost_left cmdp hp1 hlt, hhalf]
    obtain ⟨hmem, hphi⟩ := psiZero_spec cmdp hp1 hlt
    have hp1_lt : cmdp.p 1 < 1 := by linarith [(cmdp.hp 0).1]
    have hψ_le_half : psiZero cmdp ≤ 1 / 2 := hmem.2.trans (by linarith)
    have ha_mix : ∀ s, ![psiZero cmdp, (1 / 2 : ℝ)] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      fin_cases s <;> dsimp
      · exact ⟨(cmdp.hp 0).1.trans hmem.1.le, hψ_le_half.trans (by norm_num)⟩
      · norm_num
    have hden := visitationDenom_pos cmdp ha_mix
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hden
    have hw_or : 0 < cmdp.discountedInit 0 + cmdp.γ * (1 / 2) ∨
        0 < 1 - cmdp.γ * psiZero cmdp - cmdp.discountedInit 0 := by
      by_contra! hboth
      linarith
    rcases hw_or with hw0_pos | hw1_pos
    · rcases eq_or_lt_of_le hψ_le_half with hψ_half | hψ_lt
      · rcases eq_or_lt_of_le hp1 with hp1_half | hp1_gt
        · simp [hψ_half, hp1_half]
        · have hw1_pos : 0 < 1 - cmdp.γ * psiZero cmdp - cmdp.discountedInit 0 := by
            by_contra! hw1_le
            have h1 : cmdp.γ * psiZero cmdp ≤ cmdp.γ :=
              mul_le_of_le_one_right cmdp.hγ_nonneg (hψ_le_half.trans (by norm_num))
            have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
            have hw1_eq : 1 - cmdp.γ * psiZero cmdp - cmdp.discountedInit 0 = 0 := by linarith
            have hg_eq : cmdp.γ = 0 := by
              rcases eq_or_lt_of_le cmdp.hγ_nonneg with hg0 | hg_pos
              · exact hg0.symm
              · exfalso
                have : cmdp.γ * psiZero cmdp < cmdp.γ := mul_lt_of_lt_one_right hg_pos (by linarith)
                linarith
            rw [hψ_half, phiPlus_def, phiMinus_def, hg_eq] at hphi
            have hlog1 : (-1 + 0 * cmdp.p 0 + 0 * cmdp.p 1) *
                Real.log ((1 - cmdp.p 1) / cmdp.p 1) -
                2 * 0 * Real.log (1 - cmdp.p 1) = Real.log (cmdp.p 1 / (1 - cmdp.p 1)) := by
              rw [Real.log_div (sub_pos.2 hp1_lt).ne' (by linarith : cmdp.p 1 ≠ 0),
                Real.log_div (by linarith : cmdp.p 1 ≠ 0) (sub_pos.2 hp1_lt).ne']
              ring
            have hlog0 : (1 + 0 * cmdp.p 0 + 0 * cmdp.p 1) *
                Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2)) -
                2 * 0 * Real.log (1 - (1 / 2 : ℝ)) = 0 := by
              have hdiv1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
              rw [hdiv1, Real.log_one]
              ring
            rw [hlog0, hlog1] at hphi
            have hlt_div : 1 - cmdp.p 1 < cmdp.p 1 := by linarith [hp1_gt]
            have h1_lt : 1 < cmdp.p 1 / (1 - cmdp.p 1) :=
              (one_lt_div (sub_pos.2 hp1_lt)).2 hlt_div
            have hpos := Real.log_pos h1_lt
            linarith
          have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp
            ((cmdp.hp 0).1.trans hmem.1.le) hψ_le_half le_rfl le_rfl hp1 hp1_lt.le
            (Or.inr ⟨hp1_gt, hw1_pos⟩)
          linarith
      · have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp
          ((cmdp.hp 0).1.trans hmem.1.le) hψ_le_half le_rfl le_rfl hp1 hp1_lt.le
          (Or.inl ⟨hψ_lt, hw0_pos⟩)
        linarith
    · rcases eq_or_lt_of_le hp1 with hp1_half | hp1_gt
      · have hmem_oc : psiZero cmdp ∈ Ioc (0 : ℝ) (1 / 2) :=
          ⟨(cmdp.hp 0).1.trans_lt hmem.1, hψ_le_half⟩
        have hphi_eq : phiPlus cmdp (psiZero cmdp) = phiPlus cmdp (1 / 2) := by
          rw [hphi, ← hp1_half, phiPlus_half_eq_phiMinus_half]
        have hψ_half : psiZero cmdp = 1 / 2 :=
          (phiPlus_strictAntiOn cmdp).injOn hmem_oc ⟨by norm_num, le_rfl⟩ hphi_eq
        simp [hψ_half, ← hp1_half]
      · have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp
          ((cmdp.hp 0).1.trans hmem.1.le) hψ_le_half le_rfl le_rfl hp1 hp1_lt.le
          (Or.inr ⟨hp1_gt, hw1_pos⟩)
        linarith
  · have hlt_eq : ¬(cmdp.p 0 + cmdp.p 1 < 1) := by linarith
    have hgt_eq : ¬(1 < cmdp.p 0 + cmdp.p 1) := by linarith
    rw [diffSideLowThreshold_def]
    simp only [hlt_eq, hgt_eq, ↓reduceIte]
    rw [diffSideHighThreshold_def, show 1 - cmdp.p 0 - cmdp.p 1 = 0 by linarith]
    ring_nf
    linarith [(cmdp.hp 0).1]
  · have hhalf : diffSideHighThreshold cmdp =
        2 * diffSideMargCost cmdp (1 / 2) (1 / 2) := by
      rw [diffSideMargCost_half_half]
      ring
    rw [diffSideLowThreshold_eq_double_margCost_right cmdp hp0 hgt, hhalf]
    obtain ⟨hmem, _⟩ := psiOne_spec cmdp hp0 hgt
    have hp0_pos : 0 < cmdp.p 0 := by linarith [(cmdp.hp 1).2]
    have ha_mix : ∀ s, ![cmdp.p 0, (1 / 2 : ℝ)] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      fin_cases s <;> dsimp
      · exact cmdp.hp 0
      · norm_num
    have hden := visitationDenom_pos cmdp ha_mix
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hden
    rcases le_or_gt (cmdp.discountedInit 0 + cmdp.γ * (1 / 2)) 0 with hw0_le | hw0_pos
    · have hd0_eq : cmdp.discountedInit 0 = 0 := by
        linarith [cmdp.discountedInit_nonneg 0,
          mul_nonneg cmdp.hγ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hg_eq : cmdp.γ = 0 := by
        have : cmdp.γ * (1 / 2) = 0 := by
          linarith [hw0_le, cmdp.discountedInit_nonneg 0,
            mul_nonneg cmdp.hγ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (mul_eq_zero.1 this).resolve_right (by norm_num)
      rw [diffSideMargCost_def, diffSideMargCost_def, visitationDist_zero, visitationDist_one,
        visitationDist_zero, visitationDist_one]
      dsimp
      rw [hg_eq, hd0_eq]
      simp only [add_zero, sub_zero, div_one, zero_mul]
      linarith [hmem.1]
    · have hmlt := diffSideMargCost_lt_of_le_of_ge cmdp
        (a0 := cmdp.p 0) (a1 := psiOne cmdp) (a0' := 1 / 2) (a1' := 1 / 2)
        (cmdp.hp 0).1 hp0.le le_rfl le_rfl (by linarith [hmem.1])
        (hmem.2.le.trans (cmdp.hp 1).2) (Or.inl ⟨hp0, hw0_pos⟩)
      linarith

/-- Nonemptiness of `diffSideCoupledSet cmdp b` for $b \in [b_l', b_h']$ whenever
`0 < b ∨ 0 < cmdp.p 0 ∨ cmdp.p 1 < 1` (Appendix B.3 `\label{sec:appendix_sbnonempty}`). -/
theorem exists_mem_diffSideCoupledSet (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ}
    (hbl : diffSideLowThreshold cmdp ≤ b) (hbh : b ≤ diffSideHighThreshold cmdp)
    (hguard : 0 < b ∨ 0 < cmdp.p 0 ∨ cmdp.p 1 < 1) :
    (diffSideCoupledSet cmdp b).Nonempty := by
  rcases lt_trichotomy (cmdp.p 0 + cmdp.p 1) 1 with hlt | heq | hgt
  · obtain ⟨hmem, hphi⟩ := psiZero_spec cmdp hp1 hlt
    have hp1_lt : cmdp.p 1 < 1 := by linarith [(cmdp.hp 0).1]
    have hbl' : 2 * diffSideMargCost cmdp (psiZero cmdp) (cmdp.p 1) ≤ b := by
      rwa [← diffSideLowThreshold_eq_double_margCost_left cmdp hp1 hlt]
    exact exists_coupled_on_compact_arc cmdp hp0
      ((cmdp.hp 0).1.trans_lt hmem.1) hmem.1.le (hmem.2.trans (by linarith))
      hp1 le_rfl hp1_lt hphi hbl' hbh
  · by_cases hp0_pos : 0 < cmdp.p 0
    · have hp1_lt : cmdp.p 1 < 1 := by linarith
      have hphi : phiPlus cmdp (cmdp.p 0) = phiMinus cmdp (cmdp.p 1) :=
        (phiMinus_p1_sub_phiPlus_p0_signs cmdp hp0_pos hp0 hp1 hp1_lt).2.1 heq |>.symm
      have hm0 : diffSideMargCost cmdp (cmdp.p 0) (cmdp.p 1) = 0 := by
        simp [diffSideMargCost_def]
      have hb0 : 0 ≤ b := by
        have hlt_eq : ¬(cmdp.p 0 + cmdp.p 1 < 1) := by linarith
        have hgt_eq : ¬(1 < cmdp.p 0 + cmdp.p 1) := by linarith
        simpa [diffSideLowThreshold_def, hlt_eq, hgt_eq] using hbl
      exact exists_coupled_on_compact_arc cmdp hp0 hp0_pos le_rfl hp0.le
        hp1 le_rfl hp1_lt hphi (by linarith) hbh
    · have hp0_zero : cmdp.p 0 = 0 := le_antisymm (not_lt.1 hp0_pos) (cmdp.hp 0).1
      have hp1_one : cmdp.p 1 = 1 := by linarith
      have hb_pos : 0 < b := by
        rcases hguard with h | h | h
        · exact h
        · exfalso; linarith
        · exfalso; linarith
      have hbh_one : diffSideHighThreshold cmdp = 1 := by
        rw [diffSideHighThreshold_def, hp0_zero, hp1_one]
        ring
      have hb_le : b ≤ 1 := hbh.trans_eq hbh_one
      refine ⟨(b / 2, 1 - b / 2), ?_⟩
      rw [mem_diffSideCoupledSet_iff]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · have href := phiMinus_one_sub_sub_phiPlus cmdp (t := b / 2) ⟨by linarith, by linarith⟩
        rw [hp0_zero, hp1_one] at href
        have hzero : (1 : ℝ) - 0 - 1 = 0 := by ring
        rw [hzero, mul_zero, zero_mul, sub_eq_zero] at href
        exact href
      · have ha_mem : ∀ s, ![b / 2, 1 - b / 2] s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
          fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
        rw [diffSideMargCost_def, hp0_zero, hp1_one]
        have hsum1 := visitationDist_sum_eq_one cmdp ha_mem
        have halg : visitationDist cmdp ![b / 2, 1 - b / 2] 0 * (b / 2 - 0) +
            visitationDist cmdp ![b / 2, 1 - b / 2] 1 * (1 - (1 - b / 2)) =
            (visitationDist cmdp ![b / 2, 1 - b / 2] 0 +
              visitationDist cmdp ![b / 2, 1 - b / 2] 1) * (b / 2) := by ring
        rw [halg, hsum1, one_mul]
  · obtain ⟨hmem, hphi⟩ := psiOne_spec cmdp hp0 hgt
    have hp0_pos : 0 < cmdp.p 0 := by linarith [(cmdp.hp 1).2]
    have hbl' : 2 * diffSideMargCost cmdp (cmdp.p 0) (psiOne cmdp) ≤ b := by
      rwa [← diffSideLowThreshold_eq_double_margCost_right cmdp hp0 hgt]
    exact exists_coupled_on_compact_arc cmdp hp0 hp0_pos le_rfl hp0.le
      (by linarith [hmem.1]) hmem.2.le (hmem.2.trans_le (cmdp.hp 1).2) hphi.symm hbl' hbh

/-- **Singleton theorem for $S_b$** (Appendix B.3 `\label{sec:appendix_sbnonempty}`): for every
$b \in [b_l', b_h']$ with `0 < b ∨ 0 < cmdp.p 0 ∨ cmdp.p 1 < 1`, `diffSideCoupledSet cmdp b` is a
singleton set `∃! q, q ∈ diffSideCoupledSet cmdp b`. -/
theorem diffSideCoupledSet_singleton (cmdp : TwoStateStegaCMDP)
    (hp0 : cmdp.p 0 < 1 / 2) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ}
    (hbl : diffSideLowThreshold cmdp ≤ b) (hbh : b ≤ diffSideHighThreshold cmdp)
    (hguard : 0 < b ∨ 0 < cmdp.p 0 ∨ cmdp.p 1 < 1) :
    ∃! q : ℝ × ℝ, q ∈ diffSideCoupledSet cmdp b := by
  obtain ⟨q, hq⟩ := exists_mem_diffSideCoupledSet cmdp hp0 hp1 hbl hbh hguard
  exact ⟨q, hq, fun q' hq' ↦ diffSideCoupledSet_subsingleton cmdp hp0 b hq' hq⟩

end CoupledSetUniqueness

end Papers.arxiv_2502_01827
