module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.QCACCore

import Mathlib.Topology.Order.Compact

/-!
# Convexity, Attainment, Incomparability, and Monotonicity of QCAC

This module proves the main structural, Weierstrass existence, optimization, incomparability, and
monotonicity theorems for the QCAC approximation defined in `Papers.«arxiv-2501.05623».QCACCore`
(Section II.B of Constante-Flores and Li, 2026) under standard Lean axioms (Section II.C sparsity
and Figure 1 geometry live in `Papers.«arxiv-2501.05623».QCACGeometry`):

1. **Joint convexity, closedness, and convex objective**: `convex_qcacVoltageApproxSet`,
   `isClosed_qcacVoltageApproxSet`, `convex_qcacFeasibleSet`, `isClosed_qcacFeasibleSet`,
   `convex_zeroSlackQCACFeasibleSet`, `isClosed_zeroSlackQCACFeasibleSet`, and
   `convexOn_qcacObjective`.
2. **Zero-slack inner approximation, minimal slack lifting, and Weierstrass attainment**:
   zero-slack inclusion `zeroSlackQCACFeasibleSet_subset_acFeasibleSet`, valid upper bound
   `acObjective_le_of_isZeroSlackQCACFeasible`, exact characterization
   `isZeroSlackQCACFeasible_iff`, minimal slack vector `minimalQCACSlack`, compactness and global
   minimizer attainment for zero-slack QCAC (`isCompact_zeroSlackQCACFeasibleSet`,
   `exists_isZeroSlackQCACOptimal_of_nonempty`,
   `exists_isZeroSlackQCACOptimal_of_mem_acFeasibleSet`,
   `exists_isACOptimal_and_isZeroSlackQCACOptimal_le`), and Weierstrass attainment for penalized
   QCAC with `0 < ρ` (`continuousOn_qcacObjective`, `exists_isQCACOptimal_of_nonempty`,
   `exists_isQCACOptimal_of_nonempty_acFeasibleSet`).
3. **Neither-inner-nor-outer bound incomparability**: concrete two-bus network `incompGrid`
   exhibiting both (a) an AC-infeasible QCAC point with penalized cost strictly below the AC-OPF
   global minimum `incompACOpt` and (b) an AC-infeasible base point whose zero-slack region is
   empty while every penalized QCAC point has cost strictly above `incompACOpt`, together with
   explicit QCAC and zero-slack optimality witnesses.
4. **Penalty parameter monotonicity**: antitonicity of optimal `totalSlack`, monotonicity of
   unpenalized generation cost `acObjective`, monotonicity of optimal penalized cost in `ρ`, and
   unconditional existence of monotone optimal pairs `exists_isQCACOptimal_monotone_of_nonempty`.

## Main declarations

- `Papers.«arxiv-2501.05623».convex_qcacVoltageApproxSet`,
  `Papers.«arxiv-2501.05623».isClosed_qcacVoltageApproxSet`,
  `Papers.«arxiv-2501.05623».convex_qcacFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_qcacFeasibleSet`,
  `Papers.«arxiv-2501.05623».convex_zeroSlackQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_zeroSlackQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».convexOn_qcacObjective`.
- `Papers.«arxiv-2501.05623».zeroSlackQCACFeasibleSet_subset_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».acObjective_le_of_isZeroSlackQCACFeasible`,
  `Papers.«arxiv-2501.05623».isZeroSlackQCACFeasible_iff`,
  `Papers.«arxiv-2501.05623».nonempty_zeroSlackQCACFeasibleSet_iff`,
  `Papers.«arxiv-2501.05623».minimalQCACSlack`,
  `Papers.«arxiv-2501.05623».acFeasibleSet_lifts_to_qcacFeasibleSet`,
  `Papers.«arxiv-2501.05623».minimalQCACSlack_eq_zero_iff_of_isExactVoltageLift`,
  `Papers.«arxiv-2501.05623».isCompact_zeroSlackQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isZeroSlackQCACOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_isZeroSlackQCACOptimal_of_mem_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isACOptimal_and_isZeroSlackQCACOptimal_le`,
  `Papers.«arxiv-2501.05623».continuousOn_qcacObjective`,
  `Papers.«arxiv-2501.05623».exists_isQCACOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_isQCACOptimal_of_nonempty_acFeasibleSet`.
- `Papers.«arxiv-2501.05623».incompGrid`, `Papers.«arxiv-2501.05623».incompACOpt`,
  `Papers.«arxiv-2501.05623».incompACOpt_isACOptimal`,
  `Papers.«arxiv-2501.05623».qcac_not_inner_and_not_upperBound`,
  `Papers.«arxiv-2501.05623».qcac_not_lowerBound_and_rescues_infeasible_base`,
  `Papers.«arxiv-2501.05623».incompACOpt_isZeroSlackQCACOptimal`,
  `Papers.«arxiv-2501.05623».exists_isQCACOptimal_incompGrid`,
  `Papers.«arxiv-2501.05623».exists_isQCACOptimal_monotone_incompGrid`.
- `Papers.«arxiv-2501.05623».totalSlack_antitone_of_isQCACOptimal`,
  `Papers.«arxiv-2501.05623».acObjective_monotone_of_isQCACOptimal`,
  `Papers.«arxiv-2501.05623».qcacObjective_monotone_of_isQCACOptimal`,
  `Papers.«arxiv-2501.05623».exists_isQCACOptimal_monotone_of_nonempty`.

## Source correspondence

Formalizes the main theorems of Section II.B (lines 251–254) of
`main.tex` (Section II.C sparsity and Figure 1 geometry live in
`Papers.«arxiv-2501.05623».QCACGeometry`).
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. Convexity, Closedness, and Convex Objective -/

section ConvexityAndClosedness

variable {N G E : Type*}

private lemma convex_qcacDiagLower :
    Convex ℝ {p : ACState N G E × QCACSlack N E | IsQCACDiagLower p.1} := by
  intro p hp q hq a b ha hb hab i
  simp only [Prod.fst_add, Prod.smul_fst, ACState.add_vRe, ACState.smul_vRe, ACState.add_vIm,
    ACState.smul_vIm, ACState.add_cDiag, ACState.smul_cDiag, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have h1 : (a * p.1.vRe i + b * q.1.vRe i) ^ 2 ≤ a * p.1.vRe i ^ 2 + b * q.1.vRe i ^ 2 := by
    nlinarith [sq_nonneg (p.1.vRe i - q.1.vRe i), mul_nonneg ha hb, hab]
  have h2 : (a * p.1.vIm i + b * q.1.vIm i) ^ 2 ≤ a * p.1.vIm i ^ 2 + b * q.1.vIm i ^ 2 := by
    nlinarith [sq_nonneg (p.1.vIm i - q.1.vIm i), mul_nonneg ha hb, hab]
  linarith [mul_le_mul_of_nonneg_left (hp i) ha, mul_le_mul_of_nonneg_left (hq i) hb]

private lemma convex_qcacDiagUpper (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {p : ACState N G E × QCACSlack N E | IsQCACDiagUpper vBaseRe vBaseIm p.1 p.2} := by
  intro p hp q hq a b ha hb hab i
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ACState.add_cDiag,
    ACState.smul_cDiag, ACState.add_vRe, ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm,
    QCACSlack.add_xiCDiag, QCACSlack.smul_xiCDiag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : (a + b) * (vBaseRe i ^ 2 + vBaseIm i ^ 2) = vBaseRe i ^ 2 + vBaseIm i ^ 2 := by
    rw [hab, one_mul]
  have hpi := mul_le_mul_of_nonneg_left (hp i) ha
  have hqi := mul_le_mul_of_nonneg_left (hq i) hb
  linarith

private lemma convex_qcacCosLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {p : ACState N G E × QCACSlack N E |
      IsQCACCosLower grid vBaseRe vBaseIm p.1 p.2} := by
  intro p hp q hq a b ha hb hab e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, ACState.add_cBranch, ACState.smul_cBranch,
    QCACSlack.add_xiCBranch, QCACSlack.smul_xiCBranch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (a * p.1.vRe (grid.busFrom e) + b * q.1.vRe (grid.busFrom e) +
      (a * p.1.vRe (grid.busTo e) + b * q.1.vRe (grid.busTo e))) ^ 2 ≤
      a * (p.1.vRe (grid.busFrom e) + p.1.vRe (grid.busTo e)) ^ 2 +
      b * (q.1.vRe (grid.busFrom e) + q.1.vRe (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busFrom e) + p.1.vRe (grid.busTo e)) -
      (q.1.vRe (grid.busFrom e) + q.1.vRe (grid.busTo e))), mul_nonneg ha hb, hab]
  have h2 : (a * p.1.vIm (grid.busFrom e) + b * q.1.vIm (grid.busFrom e) +
      (a * p.1.vIm (grid.busTo e) + b * q.1.vIm (grid.busTo e))) ^ 2 ≤
      a * (p.1.vIm (grid.busFrom e) + p.1.vIm (grid.busTo e)) ^ 2 +
      b * (q.1.vIm (grid.busFrom e) + q.1.vIm (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vIm (grid.busFrom e) + p.1.vIm (grid.busTo e)) -
      (q.1.vIm (grid.busFrom e) + q.1.vIm (grid.busTo e))), mul_nonneg ha hb, hab]
  have hc : (a + b) * ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
      (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2) =
      (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
      (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 := by rw [hab, one_mul]
  have hpe := mul_le_mul_of_nonneg_left (hp e) ha
  have hqe := mul_le_mul_of_nonneg_left (hq e) hb
  linarith

private lemma convex_qcacCosUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {p : ACState N G E × QCACSlack N E |
      IsQCACCosUpper grid vBaseRe vBaseIm p.1 p.2} := by
  intro p hp q hq a b ha hb hab e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, ACState.add_cBranch, ACState.smul_cBranch,
    QCACSlack.add_xiCBranch, QCACSlack.smul_xiCBranch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (a * p.1.vRe (grid.busFrom e) + b * q.1.vRe (grid.busFrom e) -
      (a * p.1.vRe (grid.busTo e) + b * q.1.vRe (grid.busTo e))) ^ 2 ≤
      a * (p.1.vRe (grid.busFrom e) - p.1.vRe (grid.busTo e)) ^ 2 +
      b * (q.1.vRe (grid.busFrom e) - q.1.vRe (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busFrom e) - p.1.vRe (grid.busTo e)) -
      (q.1.vRe (grid.busFrom e) - q.1.vRe (grid.busTo e))), mul_nonneg ha hb, hab]
  have h2 : (a * p.1.vIm (grid.busFrom e) + b * q.1.vIm (grid.busFrom e) -
      (a * p.1.vIm (grid.busTo e) + b * q.1.vIm (grid.busTo e))) ^ 2 ≤
      a * (p.1.vIm (grid.busFrom e) - p.1.vIm (grid.busTo e)) ^ 2 +
      b * (q.1.vIm (grid.busFrom e) - q.1.vIm (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vIm (grid.busFrom e) - p.1.vIm (grid.busTo e)) -
      (q.1.vIm (grid.busFrom e) - q.1.vIm (grid.busTo e))), mul_nonneg ha hb, hab]
  have hc : (a + b) * ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
      (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2) =
      (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
      (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 := by rw [hab, one_mul]
  have hpe := mul_le_mul_of_nonneg_left (hp e) ha
  have hqe := mul_le_mul_of_nonneg_left (hq e) hb
  linarith

private lemma convex_qcacSinUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {p : ACState N G E × QCACSlack N E |
      IsQCACSinUpper grid vBaseRe vBaseIm p.1 p.2} := by
  intro p hp q hq a b ha hb hab e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, ACState.add_sBranch, ACState.smul_sBranch,
    QCACSlack.add_xiSBranch, QCACSlack.smul_xiSBranch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (a * p.1.vRe (grid.busFrom e) + b * q.1.vRe (grid.busFrom e) -
      (a * p.1.vIm (grid.busTo e) + b * q.1.vIm (grid.busTo e))) ^ 2 ≤
      a * (p.1.vRe (grid.busFrom e) - p.1.vIm (grid.busTo e)) ^ 2 +
      b * (q.1.vRe (grid.busFrom e) - q.1.vIm (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busFrom e) - p.1.vIm (grid.busTo e)) -
      (q.1.vRe (grid.busFrom e) - q.1.vIm (grid.busTo e))), mul_nonneg ha hb, hab]
  have h2 : (a * p.1.vRe (grid.busTo e) + b * q.1.vRe (grid.busTo e) +
      (a * p.1.vIm (grid.busFrom e) + b * q.1.vIm (grid.busFrom e))) ^ 2 ≤
      a * (p.1.vRe (grid.busTo e) + p.1.vIm (grid.busFrom e)) ^ 2 +
      b * (q.1.vRe (grid.busTo e) + q.1.vIm (grid.busFrom e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busTo e) + p.1.vIm (grid.busFrom e)) -
      (q.1.vRe (grid.busTo e) + q.1.vIm (grid.busFrom e))), mul_nonneg ha hb, hab]
  have hc : (a + b) * ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
      (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2) =
      (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
      (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2 := by rw [hab, one_mul]
  have hpe := mul_le_mul_of_nonneg_left (hp e) ha
  have hqe := mul_le_mul_of_nonneg_left (hq e) hb
  linarith

private lemma convex_qcacSinLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {p : ACState N G E × QCACSlack N E |
      IsQCACSinLower grid vBaseRe vBaseIm p.1 p.2} := by
  intro p hp q hq a b ha hb hab e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, ACState.add_sBranch, ACState.smul_sBranch,
    QCACSlack.add_xiSBranch, QCACSlack.smul_xiSBranch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (a * p.1.vRe (grid.busFrom e) + b * q.1.vRe (grid.busFrom e) +
      (a * p.1.vIm (grid.busTo e) + b * q.1.vIm (grid.busTo e))) ^ 2 ≤
      a * (p.1.vRe (grid.busFrom e) + p.1.vIm (grid.busTo e)) ^ 2 +
      b * (q.1.vRe (grid.busFrom e) + q.1.vIm (grid.busTo e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busFrom e) + p.1.vIm (grid.busTo e)) -
      (q.1.vRe (grid.busFrom e) + q.1.vIm (grid.busTo e))), mul_nonneg ha hb, hab]
  have h2 : (a * p.1.vRe (grid.busTo e) + b * q.1.vRe (grid.busTo e) -
      (a * p.1.vIm (grid.busFrom e) + b * q.1.vIm (grid.busFrom e))) ^ 2 ≤
      a * (p.1.vRe (grid.busTo e) - p.1.vIm (grid.busFrom e)) ^ 2 +
      b * (q.1.vRe (grid.busTo e) - q.1.vIm (grid.busFrom e)) ^ 2 := by
    nlinarith [sq_nonneg ((p.1.vRe (grid.busTo e) - p.1.vIm (grid.busFrom e)) -
      (q.1.vRe (grid.busTo e) - q.1.vIm (grid.busFrom e))), mul_nonneg ha hb, hab]
  have hc : (a + b) * ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
      (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2) =
      (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
      (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2 := by rw [hab, one_mul]
  have hpe := mul_le_mul_of_nonneg_left (hp e) ha
  have hqe := mul_le_mul_of_nonneg_left (hq e) hb
  linarith

private lemma convex_qcacSlackNonneg :
    Convex ℝ {p : ACState N G E × QCACSlack N E | IsQCACSlackNonneg p.2} := by
  rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ a b ha hb _
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;>
  · simp only [Prod.snd_add, Prod.smul_snd, QCACSlack.add_xiCDiag, QCACSlack.smul_xiCDiag,
      QCACSlack.add_xiCBranch, QCACSlack.smul_xiCBranch, QCACSlack.add_xiSBranch,
      QCACSlack.smul_xiSBranch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    first | exact add_nonneg (mul_nonneg ha (hp1 i)) (mul_nonneg hb (hq1 i))
          | exact add_nonneg (mul_nonneg ha (hp2 e)) (mul_nonneg hb (hq2 e))
          | exact add_nonneg (mul_nonneg ha (hp3 e)) (mul_nonneg hb (hq3 e))

/-- Joint convexity of the QCAC voltage convexification set `qcacVoltageApproxSet` in
`ACState N G E × QCACSlack N E`. -/
theorem convex_qcacVoltageApproxSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (qcacVoltageApproxSet grid vBaseRe vBaseIm) := by
  have hset : qcacVoltageApproxSet grid vBaseRe vBaseIm =
      {p : ACState N G E × QCACSlack N E | IsQCACDiagLower p.1} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACDiagUpper vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACCosLower grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACCosUpper grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACSinUpper grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACSinLower grid vBaseRe vBaseIm p.1 p.2} ∩
      {p : ACState N G E × QCACSlack N E | IsQCACSlackNonneg p.2}))))) := by
    ext p; simp
  rw [hset]
  exact convex_qcacDiagLower.inter ((convex_qcacDiagUpper vBaseRe vBaseIm).inter
    ((convex_qcacCosLower grid vBaseRe vBaseIm).inter
      ((convex_qcacCosUpper grid vBaseRe vBaseIm).inter
        ((convex_qcacSinUpper grid vBaseRe vBaseIm).inter
          ((convex_qcacSinLower grid vBaseRe vBaseIm).inter convex_qcacSlackNonneg)))))

private lemma continuous_p_vRe (i : N) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.1.vRe i) :=
  (ACState.continuous_vRe_apply i).comp continuous_fst

private lemma continuous_p_vIm (i : N) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.1.vIm i) :=
  (ACState.continuous_vIm_apply i).comp continuous_fst

private lemma continuous_p_cDiag (i : N) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.1.cDiag i) :=
  (ACState.continuous_cDiag_apply i).comp continuous_fst

private lemma continuous_p_cBranch (e : E) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.1.cBranch e) :=
  (ACState.continuous_cBranch_apply e).comp continuous_fst

private lemma continuous_p_sBranch (e : E) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.1.sBranch e) :=
  (ACState.continuous_sBranch_apply e).comp continuous_fst

private lemma continuous_p_xiCDiag (i : N) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.2.xiCDiag i) :=
  (QCACSlack.continuous_xiCDiag_apply i).comp continuous_snd

private lemma continuous_p_xiCBranch (e : E) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.2.xiCBranch e) :=
  (QCACSlack.continuous_xiCBranch_apply e).comp continuous_snd

private lemma continuous_p_xiSBranch (e : E) :
    Continuous (fun p : ACState N G E × QCACSlack N E ↦ p.2.xiSBranch e) :=
  (QCACSlack.continuous_xiSBranch_apply e).comp continuous_snd

private lemma isClosed_qcacDiagLower :
    IsClosed {p : ACState N G E × QCACSlack N E | IsQCACDiagLower p.1} := by
  have hset : {p : ACState N G E × QCACSlack N E | IsQCACDiagLower p.1} =
      ⋂ i : N, {p : ACState N G E × QCACSlack N E | p.1.vRe i ^ 2 + p.1.vIm i ^ 2 ≤ p.1.cDiag i} :=
    by ext p; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_le
    (((continuous_p_vRe i).pow 2).add ((continuous_p_vIm i).pow 2)) (continuous_p_cDiag i)

private lemma isClosed_qcacDiagUpper (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {p : ACState N G E × QCACSlack N E | IsQCACDiagUpper vBaseRe vBaseIm p.1 p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E | IsQCACDiagUpper vBaseRe vBaseIm p.1 p.2} =
      ⋂ i : N, {p : ACState N G E × QCACSlack N E |
        p.1.cDiag i ≤ 2 * (vBaseRe i * p.1.vRe i + vBaseIm i * p.1.vIm i) -
          (vBaseRe i ^ 2 + vBaseIm i ^ 2) + p.2.xiCDiag i} := by ext p; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_le (continuous_p_cDiag i) ?_
  exact (((continuous_const.mul ((continuous_const.mul (continuous_p_vRe i)).add
    (continuous_const.mul (continuous_p_vIm i)))).sub continuous_const).add
      (continuous_p_xiCDiag i))

private lemma isClosed_qcacCosLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {p : ACState N G E × QCACSlack N E |
      IsQCACCosLower grid vBaseRe vBaseIm p.1 p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E |
      IsQCACCosLower grid vBaseRe vBaseIm p.1 p.2} =
      ⋂ e : E, {p : ACState N G E × QCACSlack N E |
        (p.1.vRe (grid.busFrom e) + p.1.vRe (grid.busTo e)) ^ 2 +
          (p.1.vIm (grid.busFrom e) + p.1.vIm (grid.busTo e)) ^ 2 - 4 * p.1.cBranch e ≤
        p.2.xiCBranch e +
          2 * (p.1.vRe (grid.busFrom e) - p.1.vRe (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
          2 * (p.1.vIm (grid.busFrom e) - p.1.vIm (grid.busTo e)) *
              (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2)} := by ext p; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · exact ((((continuous_p_vRe _).add (continuous_p_vRe _)).pow 2).add
      (((continuous_p_vIm _).add (continuous_p_vIm _)).pow 2)).sub
      (continuous_const.mul (continuous_p_cBranch e))
  · exact ((((continuous_p_xiCBranch e).add
      ((continuous_const.mul ((continuous_p_vRe _).sub (continuous_p_vRe _))).mul
        continuous_const)).add
      ((continuous_const.mul ((continuous_p_vIm _).sub (continuous_p_vIm _))).mul
        continuous_const)).sub continuous_const)

private lemma isClosed_qcacCosUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {p : ACState N G E × QCACSlack N E |
      IsQCACCosUpper grid vBaseRe vBaseIm p.1 p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E |
      IsQCACCosUpper grid vBaseRe vBaseIm p.1 p.2} =
      ⋂ e : E, {p : ACState N G E × QCACSlack N E |
        (p.1.vRe (grid.busFrom e) - p.1.vRe (grid.busTo e)) ^ 2 +
          (p.1.vIm (grid.busFrom e) - p.1.vIm (grid.busTo e)) ^ 2 + 4 * p.1.cBranch e ≤
        p.2.xiCBranch e +
          2 * (p.1.vRe (grid.busFrom e) + p.1.vRe (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
          2 * (p.1.vIm (grid.busFrom e) + p.1.vIm (grid.busTo e)) *
              (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2)} := by ext p; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · exact ((((continuous_p_vRe _).sub (continuous_p_vRe _)).pow 2).add
      (((continuous_p_vIm _).sub (continuous_p_vIm _)).pow 2)).add
      (continuous_const.mul (continuous_p_cBranch e))
  · exact ((((continuous_p_xiCBranch e).add
      ((continuous_const.mul ((continuous_p_vRe _).add (continuous_p_vRe _))).mul
        continuous_const)).add
      ((continuous_const.mul ((continuous_p_vIm _).add (continuous_p_vIm _))).mul
        continuous_const)).sub continuous_const)

private lemma isClosed_qcacSinUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {p : ACState N G E × QCACSlack N E |
      IsQCACSinUpper grid vBaseRe vBaseIm p.1 p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E |
      IsQCACSinUpper grid vBaseRe vBaseIm p.1 p.2} =
      ⋂ e : E, {p : ACState N G E × QCACSlack N E |
        (p.1.vRe (grid.busFrom e) - p.1.vIm (grid.busTo e)) ^ 2 +
          (p.1.vRe (grid.busTo e) + p.1.vIm (grid.busFrom e)) ^ 2 + 4 * p.1.sBranch e ≤
        p.2.xiSBranch e +
          2 * (p.1.vRe (grid.busFrom e) + p.1.vIm (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
          2 * (p.1.vRe (grid.busTo e) - p.1.vIm (grid.busFrom e)) *
              (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2)} := by ext p; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · exact ((((continuous_p_vRe _).sub (continuous_p_vIm _)).pow 2).add
      (((continuous_p_vRe _).add (continuous_p_vIm _)).pow 2)).add
      (continuous_const.mul (continuous_p_sBranch e))
  · exact ((((continuous_p_xiSBranch e).add
      ((continuous_const.mul ((continuous_p_vRe _).add (continuous_p_vIm _))).mul
        continuous_const)).add
      ((continuous_const.mul ((continuous_p_vRe _).sub (continuous_p_vIm _))).mul
        continuous_const)).sub continuous_const)

private lemma isClosed_qcacSinLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {p : ACState N G E × QCACSlack N E |
      IsQCACSinLower grid vBaseRe vBaseIm p.1 p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E |
      IsQCACSinLower grid vBaseRe vBaseIm p.1 p.2} =
      ⋂ e : E, {p : ACState N G E × QCACSlack N E |
        (p.1.vRe (grid.busFrom e) + p.1.vIm (grid.busTo e)) ^ 2 +
          (p.1.vRe (grid.busTo e) - p.1.vIm (grid.busFrom e)) ^ 2 - 4 * p.1.sBranch e ≤
        p.2.xiSBranch e +
          2 * (p.1.vRe (grid.busFrom e) - p.1.vIm (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
          2 * (p.1.vRe (grid.busTo e) + p.1.vIm (grid.busFrom e)) *
              (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2)} := by ext p; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · exact ((((continuous_p_vRe _).add (continuous_p_vIm _)).pow 2).add
      (((continuous_p_vRe _).sub (continuous_p_vIm _)).pow 2)).sub
      (continuous_const.mul (continuous_p_sBranch e))
  · exact ((((continuous_p_xiSBranch e).add
      ((continuous_const.mul ((continuous_p_vRe _).sub (continuous_p_vIm _))).mul
        continuous_const)).add
      ((continuous_const.mul ((continuous_p_vRe _).add (continuous_p_vIm _))).mul
        continuous_const)).sub continuous_const)

private lemma isClosed_qcacSlackNonneg :
    IsClosed {p : ACState N G E × QCACSlack N E | IsQCACSlackNonneg p.2} := by
  have hset : {p : ACState N G E × QCACSlack N E | IsQCACSlackNonneg p.2} =
      (⋂ i : N, {p : ACState N G E × QCACSlack N E | 0 ≤ p.2.xiCDiag i}) ∩
      ((⋂ e : E, {p : ACState N G E × QCACSlack N E | 0 ≤ p.2.xiCBranch e}) ∩
      (⋂ e : E, {p : ACState N G E × QCACSlack N E | 0 ≤ p.2.xiSBranch e})) := by
    ext p; simp
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_p_xiCDiag i)).inter
    ((isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_p_xiCBranch e)).inter
      (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_p_xiSBranch e)))

/-- Closedness of the QCAC voltage convexification set `qcacVoltageApproxSet`. -/
theorem isClosed_qcacVoltageApproxSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (qcacVoltageApproxSet grid vBaseRe vBaseIm) := by
  have hset : qcacVoltageApproxSet grid vBaseRe vBaseIm =
      {p : ACState N G E × QCACSlack N E | IsQCACDiagLower p.1} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACDiagUpper vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACCosLower grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACCosUpper grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACSinUpper grid vBaseRe vBaseIm p.1 p.2} ∩
      ({p : ACState N G E × QCACSlack N E | IsQCACSinLower grid vBaseRe vBaseIm p.1 p.2} ∩
      {p : ACState N G E × QCACSlack N E | IsQCACSlackNonneg p.2}))))) := by
    ext p; simp
  rw [hset]
  exact isClosed_qcacDiagLower.inter ((isClosed_qcacDiagUpper vBaseRe vBaseIm).inter
    ((isClosed_qcacCosLower grid vBaseRe vBaseIm).inter
      ((isClosed_qcacCosUpper grid vBaseRe vBaseIm).inter
        ((isClosed_qcacSinUpper grid vBaseRe vBaseIm).inter
          ((isClosed_qcacSinLower grid vBaseRe vBaseIm).inter isClosed_qcacSlackNonneg)))))

/-- Joint convexity of the full penalized QCAC feasible region `qcacFeasibleSet`. -/
theorem convex_qcacFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (qcacFeasibleSet grid vBaseRe vBaseIm) := by
  have hset : qcacFeasibleSet grid vBaseRe vBaseIm =
      (Prod.fst ⁻¹' linearConicCoreSet grid) ∩ qcacVoltageApproxSet grid vBaseRe vBaseIm := by
    ext p; simp
  rw [hset]
  exact ((convex_linearConicCoreSet grid).linear_preimage (LinearMap.fst ℝ _ _)).inter
    (convex_qcacVoltageApproxSet grid vBaseRe vBaseIm)

/-- Closedness of the full penalized QCAC feasible region `qcacFeasibleSet`. -/
theorem isClosed_qcacFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (qcacFeasibleSet grid vBaseRe vBaseIm) := by
  have hset : qcacFeasibleSet grid vBaseRe vBaseIm =
      (Prod.fst ⁻¹' linearConicCoreSet grid) ∩ qcacVoltageApproxSet grid vBaseRe vBaseIm := by
    ext p; simp
  rw [hset]
  exact ((isClosed_linearConicCoreSet grid).preimage continuous_fst).inter
    (isClosed_qcacVoltageApproxSet grid vBaseRe vBaseIm)

/-- Convexity of the zero-slack QCAC feasible region `zeroSlackQCACFeasibleSet`. -/
theorem convex_zeroSlackQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) := by
  let ι : ACState N G E →ᵃ[ℝ] (ACState N G E × QCACSlack N E) :=
    (LinearMap.inl ℝ (ACState N G E) (QCACSlack N E)).toAffineMap
  have hpre : zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm =
      ι ⁻¹' qcacFeasibleSet grid vBaseRe vBaseIm := by
    ext x; simp [ι]
  rw [hpre]
  exact (convex_qcacFeasibleSet grid vBaseRe vBaseIm).affine_preimage ι

/-- Closedness of the zero-slack QCAC feasible region `zeroSlackQCACFeasibleSet`. -/
theorem isClosed_zeroSlackQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) := by
  have hpre : zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm =
      (fun x : ACState N G E ↦ (x, (0 : QCACSlack N E))) ⁻¹'
        qcacFeasibleSet grid vBaseRe vBaseIm := by
    ext x; simp
  rw [hpre]
  exact (isClosed_qcacFeasibleSet grid vBaseRe vBaseIm).preimage
    (continuous_id.prodMk continuous_const)

/-- Joint convexity of the penalized QCAC objective `qcacObjective` on any convex set `S`
satisfying generator active-power bounds whenever each generator cost is convex on
`[pMin k, pMax k]`. -/
theorem convexOn_qcacObjective [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (rho : ℝ) {S : Set (ACState N G E × QCACSlack N E)}
    (hS : Convex ℝ S)
    (hcost : ∀ k : G, ConvexOn ℝ (Set.Icc (grid.pMin k) (grid.pMax k)) (grid.genCost k))
    (hgen : ∀ p ∈ S, IsActiveGenBounded grid p.1) :
    ConvexOn ℝ S (fun p : ACState N G E × QCACSlack N E ↦ qcacObjective grid rho p.1 p.2) := by
  refine ⟨hS, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [qcacObjective_apply, acObjective_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, ACState.add_pGen, ACState.smul_pGen, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    totalSlack_add, totalSlack_smul]
  have hsum : ∑ k : G, grid.genCost k (a * p.1.pGen k + b * q.1.pGen k) ≤
      a * ∑ k : G, grid.genCost k (p.1.pGen k) + b * ∑ k : G, grid.genCost k (q.1.pGen k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ (hcost k).2 (hgen p hp k) (hgen q hq k) ha hb hab
  linarith

end ConvexityAndClosedness

/-! ### 2. Zero-Slack Inner Approximation and Minimal Slack Lifting -/

section ZeroSlackAndLifting

variable {N G E : Type*}

/-- Every zero-slack QCAC-feasible state is AC-OPF feasible. -/
theorem IsZeroSlackQCACFeasible.isACFeasible [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E}
    (hx : IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x) : IsACFeasible grid x := by
  rw [isZeroSlackQCACFeasible_iff_zero, isQCACFeasible_iff, isQCACVoltageApprox_iff] at hx
  obtain ⟨hcore, hdl, hdu, hcl, hcu, hsu, hsl, _⟩ := hx
  have hvRe : x.vRe = vBaseRe := funext fun i ↦ by
    have h1 := hdl i; have h2 := hdu i
    simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero] at h2
    nlinarith [sq_nonneg (x.vIm i - vBaseIm i)]
  have hvIm : x.vIm = vBaseIm := funext fun i ↦ by
    have h1 := hdl i; have h2 := hdu i
    simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero] at h2
    nlinarith [sq_nonneg (x.vRe i - vBaseRe i)]
  refine ⟨hcore, fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · have h1 := hdl i; have h2 := hdu i
    simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero, hvRe, hvIm] at h1 h2
    rw [hvRe, hvIm]; ring_nf at h1 h2 ⊢; linarith
  · have h1 := hcl e; have h2 := hcu e
    simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add, hvRe, hvIm] at h1 h2
    rw [hvRe, hvIm]; ring_nf at h1 h2 ⊢; linarith
  · have h1 := hsu e; have h2 := hsl e
    simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add, hvRe, hvIm] at h1 h2
    rw [hvRe, hvIm]; ring_nf at h1 h2 ⊢; linarith

/-- **Zero-slack inner approximation**: `zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ⊆
acFeasibleSet grid`. -/
theorem zeroSlackQCACFeasibleSet_subset_acFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ⊆ acFeasibleSet grid :=
  fun _ hx ↦ hx.isACFeasible

/-- **Valid upper bound property of zero-slack QCAC**: every zero-slack QCAC-feasible point yields
an upper bound on the AC-OPF optimal cost. -/
theorem acObjective_le_of_isZeroSlackQCACFeasible [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {xStar x : ACState N G E}
    (hOpt : IsACOptimal grid xStar)
    (hx : x ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) :
    acObjective grid xStar ≤ acObjective grid x :=
  hOpt.2 x (zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm hx)

/-- **Exact characterization of zero-slack QCAC feasibility**: a state `x` is zero-slack QCAC
feasible around `(vBaseRe, vBaseIm)` if and only if `x` is AC-OPF feasible and its nodal voltages
equal `(vBaseRe, vBaseIm)`. -/
theorem isZeroSlackQCACFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x ↔
      IsACFeasible grid x ∧ x.vRe = vBaseRe ∧ x.vIm = vBaseIm := by
  constructor
  · intro hx
    refine ⟨hx.isACFeasible, ?_, ?_⟩
    · ext i
      have h1 := hx.2.1 i
      have h2 := hx.2.2.1 i
      simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero] at h2
      nlinarith [sq_nonneg (x.vIm i - vBaseIm i)]
    · ext i
      have h1 := hx.2.1 i
      have h2 := hx.2.2.1 i
      simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero] at h2
      nlinarith [sq_nonneg (x.vRe i - vBaseRe i)]
  · rintro ⟨⟨hcore, hdiag, hcos, hsin⟩, rfl, rfl⟩
    refine ⟨hcore, fun i ↦ (hdiag i).ge, fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_,
      fun e ↦ ?_, fun e ↦ ?_, isQCACSlackNonneg_zero⟩
    · simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero]
      rw [hdiag i]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add]
      rw [hcos e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add]
      rw [hcos e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add]
      rw [hsin e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add]
      rw [hsin e]; ring_nf; rfl

/-- The zero-slack QCAC feasible region is nonempty if and only if the convexification base point
`(vBaseRe, vBaseIm)` admits an AC-feasible dispatch. -/
theorem nonempty_zeroSlackQCACFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty ↔
      ∃ x ∈ acFeasibleSet grid, x.vRe = vBaseRe ∧ x.vIm = vBaseIm := by
  simp only [Set.Nonempty, mem_zeroSlackQCACFeasibleSet_iff, isZeroSlackQCACFeasible_iff,
    mem_acFeasibleSet_iff]

/-- Canonical minimal nonnegative slack vector `minimalQCACSlack grid vBaseRe vBaseIm x` making
`(x, minimalQCACSlack ...)` satisfy `IsQCACVoltageApprox` whenever `IsQCACDiagLower x` (in
particular, `IsExactVoltageLift grid x`) holds. -/
noncomputable def minimalQCACSlack (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) : QCACSlack N E where
  xiCDiag i := max 0 (x.cDiag i -
    (2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) - (vBaseRe i ^ 2 + vBaseIm i ^ 2)))
  xiCBranch e := max 0 (max
    ((x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e -
      (2 * (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
        2 * (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) *
          (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
        ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
          (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2)))
    ((x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e -
      (2 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
        2 * (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) *
          (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
        ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
          (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2))))
  xiSBranch e := max 0 (max
    ((x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e -
      (2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
        2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) *
          (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
        ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
          (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2)))
    ((x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e -
      (2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
        2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) *
          (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
        ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
          (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2))))

/-- For any state satisfying `IsQCACDiagLower x` (in particular, any `IsExactVoltageLift`),
`(x, minimalQCACSlack grid vBaseRe vBaseIm x)` satisfies `IsQCACVoltageApprox`. -/
theorem isQCACVoltageApprox_minimalQCACSlack (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) {x : ACState N G E} (hdl : IsQCACDiagLower x) :
    IsQCACVoltageApprox grid vBaseRe vBaseIm x (minimalQCACSlack grid vBaseRe vBaseIm x) := by
  have hle_of_sub_le : ∀ {L A B C s : ℝ}, L - (A + B - C) ≤ s → L ≤ s + A + B - C :=
    fun h ↦ by linarith
  refine ⟨hdl, fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_,
    fun i ↦ le_max_left _ _, fun e ↦ le_max_left _ _, fun e ↦ le_max_left _ _⟩
  · dsimp only [minimalQCACSlack]; linarith [le_max_right (0 : ℝ) (x.cDiag i -
      (2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) - (vBaseRe i ^ 2 + vBaseIm i ^ 2)))]
  · dsimp only [minimalQCACSlack]
    exact hle_of_sub_le ((le_max_left _ _).trans (le_max_right 0 _))
  · dsimp only [minimalQCACSlack]
    exact hle_of_sub_le ((le_max_right _ _).trans (le_max_right 0 _))
  · dsimp only [minimalQCACSlack]
    exact hle_of_sub_le ((le_max_left _ _).trans (le_max_right 0 _))
  · dsimp only [minimalQCACSlack]
    exact hle_of_sub_le ((le_max_right _ _).trans (le_max_right 0 _))

/-- Componentwise minimality of `minimalQCACSlack` among all QCAC-feasible slacks for `x`. -/
theorem minimalQCACSlack_le_of_isQCACVoltageApprox {grid : PowerGrid N G E}
    {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E} {xi : QCACSlack N E}
    (h : IsQCACVoltageApprox grid vBaseRe vBaseIm x xi) :
    (∀ i : N, (minimalQCACSlack grid vBaseRe vBaseIm x).xiCDiag i ≤ xi.xiCDiag i) ∧
    (∀ e : E, (minimalQCACSlack grid vBaseRe vBaseIm x).xiCBranch e ≤ xi.xiCBranch e) ∧
    (∀ e : E, (minimalQCACSlack grid vBaseRe vBaseIm x).xiSBranch e ≤ xi.xiSBranch e) := by
  obtain ⟨_, hdu, hcl, hcu, hsu, hsl, hnn⟩ := h
  refine ⟨fun i ↦ max_le (hnn.1 i) (by linarith [hdu i]),
    fun e ↦ max_le (hnn.2.1 e) (max_le (by linarith [hcl e]) (by linarith [hcu e])),
    fun e ↦ max_le (hnn.2.2 e) (max_le (by linarith [hsu e]) (by linarith [hsl e]))⟩

/-- Closed-form squared voltage-perturbation formula for `minimalQCACSlack` under
`IsExactVoltageLift`. -/
theorem minimalQCACSlack_of_isExactVoltageLift {grid : PowerGrid N G E}
    (vBaseRe vBaseIm : N → ℝ) {x : ACState N G E} (hlift : IsExactVoltageLift grid x) :
    (∀ i : N, (minimalQCACSlack grid vBaseRe vBaseIm x).xiCDiag i =
      (x.vRe i - vBaseRe i) ^ 2 + (x.vIm i - vBaseIm i) ^ 2) ∧
    (∀ e : E, (minimalQCACSlack grid vBaseRe vBaseIm x).xiCBranch e =
      max
        (((x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e))) ^ 2 +
          ((x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) -
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e))) ^ 2)
        (((x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e))) ^ 2 +
          ((x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) -
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e))) ^ 2)) ∧
    (∀ e : E, (minimalQCACSlack grid vBaseRe vBaseIm x).xiSBranch e =
      max
        (((x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e))) ^ 2 +
          ((x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) -
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e))) ^ 2)
        (((x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e))) ^ 2 +
          ((x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) -
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e))) ^ 2)) := by
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · dsimp only [minimalQCACSlack]
    have heq : x.cDiag i -
        (2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) - (vBaseRe i ^ 2 + vBaseIm i ^ 2)) =
        (x.vRe i - vBaseRe i) ^ 2 + (x.vIm i - vBaseIm i) ^ 2 := by
      rw [hlift.1 i]; ring
    rw [heq, max_eq_right (by positivity)]
  · dsimp only [minimalQCACSlack]
    have h1 : (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e -
        (2 * (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
          2 * (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) *
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2)) =
        ((x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e))) ^ 2 +
          ((x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) -
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e))) ^ 2 := by
      rw [hlift.2.1 e]; ring
    have h2 : (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e -
        (2 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
          2 * (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) *
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2)) =
        ((x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e))) ^ 2 +
          ((x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) -
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e))) ^ 2 := by
      rw [hlift.2.1 e]; ring
    rw [h1, h2, max_eq_right (le_max_of_le_left (by positivity))]
  · dsimp only [minimalQCACSlack]
    have h1 : (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e -
        (2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) *
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2)) =
        ((x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e))) ^ 2 +
          ((x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) -
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e))) ^ 2 := by
      rw [hlift.2.2 e]; ring
    have h2 : (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e -
        (2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) *
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2)) =
        ((x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) -
            (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e))) ^ 2 +
          ((x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) -
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e))) ^ 2 := by
      rw [hlift.2.2 e]; ring
    rw [h1, h2, max_eq_right (le_max_of_le_left (by positivity))]

/-- **Canonical lifting of AC-OPF into QCAC**: every AC-OPF feasible state `x` lifts to
`(x, minimalQCACSlack grid vBaseRe vBaseIm x) ∈ qcacFeasibleSet grid vBaseRe vBaseIm`. -/
theorem acFeasibleSet_lifts_to_qcacFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) {x : ACState N G E}
    (hx : x ∈ acFeasibleSet grid) :
    (x, minimalQCACSlack grid vBaseRe vBaseIm x) ∈ qcacFeasibleSet grid vBaseRe vBaseIm :=
  ⟨hx.1, isQCACVoltageApprox_minimalQCACSlack grid vBaseRe vBaseIm fun i ↦ (hx.2.1 i).ge⟩

/-- Under `IsExactVoltageLift`, `minimalQCACSlack grid vBaseRe vBaseIm x = 0` holds if and only
if the nodal voltages `(x.vRe, x.vIm)` coincide with `(vBaseRe, vBaseIm)`. -/
theorem minimalQCACSlack_eq_zero_iff_of_isExactVoltageLift {grid : PowerGrid N G E}
    (vBaseRe vBaseIm : N → ℝ) {x : ACState N G E} (hlift : IsExactVoltageLift grid x) :
    minimalQCACSlack grid vBaseRe vBaseIm x = 0 ↔ x.vRe = vBaseRe ∧ x.vIm = vBaseIm := by
  obtain ⟨hd, hc, hs⟩ := minimalQCACSlack_of_isExactVoltageLift vBaseRe vBaseIm hlift
  constructor
  · intro h0
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hdi : (minimalQCACSlack grid vBaseRe vBaseIm x).xiCDiag i = 0 := by
        rw [h0]; rfl
      rw [hd i] at hdi
      nlinarith [sq_nonneg (x.vIm i - vBaseIm i)]
    · have hdi : (minimalQCACSlack grid vBaseRe vBaseIm x).xiCDiag i = 0 := by
        rw [h0]; rfl
      rw [hd i] at hdi
      nlinarith [sq_nonneg (x.vRe i - vBaseRe i)]
  · rintro ⟨rfl, rfl⟩
    ext i
    · rw [hd i]; simp
    · rw [hc i]; simp
    · rw [hs i]; simp

/-- **Unconditional compactness of `zeroSlackQCACFeasibleSet`**: as a closed subset of the
compact AC-OPF feasible region `acFeasibleSet grid`, the zero-slack QCAC feasible region is
compact. -/
theorem isCompact_zeroSlackQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsCompact (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) :=
  (isCompact_acFeasibleSet grid).of_isClosed_subset
    (isClosed_zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm)
    (zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm)

/-- **Global attainment of zero-slack QCAC**: whenever `zeroSlackQCACFeasibleSet grid vBaseRe
vBaseIm` is nonempty and each generator cost is continuous on `[pMin k, pMax k]`, a global
zero-slack QCAC minimizer exists unconditionally. -/
theorem exists_isZeroSlackQCACOptimal_of_nonempty [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ}
    (hne : (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xStar : ACState N G E, IsZeroSlackQCACOptimal grid vBaseRe vBaseIm xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm).exists_isMinOn hne
      ((continuousOn_acObjective_acFeasibleSet hcost).mono
        (zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm))
  exact ⟨xStar, hxStar, fun x hx ↦ hmin hx⟩

/-- **Global attainment of zero-slack QCAC around an AC-feasible base point**: if `x0` is
AC-OPF feasible, then zero-slack QCAC convexified around `(x0.vRe, x0.vIm)` attains a global
minimizer. -/
theorem exists_isZeroSlackQCACOptimal_of_mem_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {x0 : ACState N G E} (hx0 : x0 ∈ acFeasibleSet grid)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xStar : ACState N G E, IsZeroSlackQCACOptimal grid x0.vRe x0.vIm xStar :=
  exists_isZeroSlackQCACOptimal_of_nonempty
    ((nonempty_zeroSlackQCACFeasibleSet_iff grid x0.vRe x0.vIm).mpr ⟨x0, hx0, rfl, rfl⟩) hcost

/-- **Global existence and valid upper bound for zero-slack QCAC**: whenever
`zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm` is nonempty and unit costs are continuous on
`[pMin k, pMax k]`, both an AC-OPF global minimizer `xAC` and a zero-slack QCAC global minimizer
`xQC0` exist, and `acObjective grid xAC ≤ acObjective grid xQC0`. -/
theorem exists_isACOptimal_and_isZeroSlackQCACOptimal_le [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ}
    (hne : (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xAC xQC0 : ACState N G E,
      IsACOptimal grid xAC ∧ IsZeroSlackQCACOptimal grid vBaseRe vBaseIm xQC0 ∧
        acObjective grid xAC ≤ acObjective grid xQC0 := by
  obtain ⟨x0, hx0⟩ := hne
  have hne_ac : (acFeasibleSet grid).Nonempty :=
    ⟨x0, zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm hx0⟩
  obtain ⟨xAC, hAC⟩ := exists_isACOptimal_of_nonempty hne_ac hcost
  obtain ⟨xQC0, hQC0⟩ := exists_isZeroSlackQCACOptimal_of_nonempty ⟨x0, hx0⟩ hcost
  exact ⟨xAC, xQC0, hAC, hQC0, acObjective_le_of_isZeroSlackQCACFeasible hAC hQC0.1⟩

/-- Continuity of the penalized QCAC objective `qcacObjective grid rho` on
`qcacFeasibleSet grid vBaseRe vBaseIm` whenever each generator cost is continuous on
`[pMin k, pMax k]`. -/
theorem continuousOn_qcacObjective [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} (rho : ℝ)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ContinuousOn (fun p : ACState N G E × QCACSlack N E ↦ qcacObjective grid rho p.1 p.2)
      (qcacFeasibleSet grid vBaseRe vBaseIm) := by
  have h1 : ContinuousOn (fun p : ACState N G E × QCACSlack N E ↦ acObjective grid p.1)
      (qcacFeasibleSet grid vBaseRe vBaseIm) := by
    simp only [acObjective_apply]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    exact (hcost k).comp ((ACState.continuous_pGen_apply k).comp continuous_fst).continuousOn
      fun p hp ↦ hp.1.2.2.2.2.2.1 k
  have h2 : ContinuousOn (fun p : ACState N G E × QCACSlack N E ↦ rho * totalSlack p.2)
      (qcacFeasibleSet grid vBaseRe vBaseIm) :=
    (continuous_const.mul (continuous_totalSlack.comp continuous_snd)).continuousOn
  simpa only [qcacObjective_apply] using h1.fun_add h2

private lemma mem_Icc_neg_abs_of_sq_add_sq_le {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    a ∈ Set.Icc (-|r|) |r| ∧ b ∈ Set.Icc (-|r|) |r| :=
  ⟨abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg b])),
   abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg a]))⟩

private lemma abs_qcac_bilinear_le {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (h1 : |a₁| ≤ c₁) (h2 : |a₂| ≤ c₂) :
    |2 * (a₁ + a₂) * (b₁ + b₂)| ≤ 2 * (c₁ + c₂) * (|b₁| + |b₂|) ∧
    |2 * (a₁ - a₂) * (b₁ - b₂)| ≤ 2 * (c₁ + c₂) * (|b₁| + |b₂|) := by
  have hle1 : |a₁ + a₂| ≤ c₁ + c₂ := (abs_add_le a₁ a₂).trans (add_le_add h1 h2)
  have hle2 : |a₁ - a₂| ≤ c₁ + c₂ := (abs_sub_le a₁ 0 a₂).trans (by
    simpa only [sub_zero, zero_sub, abs_neg] using add_le_add h1 h2)
  have hble1 : |b₁ + b₂| ≤ |b₁| + |b₂| := abs_add_le b₁ b₂
  have hble2 : |b₁ - b₂| ≤ |b₁| + |b₂| := (abs_sub_le b₁ 0 b₂).trans (by simp)
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by norm_num)) hble1 (abs_nonneg _)
      (by linarith [abs_nonneg a₁, abs_nonneg a₂])
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle2 (by norm_num)) hble2 (abs_nonneg _)
      (by linarith [abs_nonneg a₁, abs_nonneg a₂])

private lemma four_mul_le_of_envelope {t s1 s2 xi a b M K1 K2 K : ℝ}
    (h : s1 + t ≤ xi + a + b - s2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hxi : xi ≤ M) (ha : |a| ≤ K1) (hb : |b| ≤ K2) (hK : K1 + K2 = K) :
    t ≤ M + K := by
  linarith [(le_abs_self a).trans ha, (le_abs_self b).trans hb]

private lemma neg_four_mul_le_of_envelope {t s1 s2 xi a b M K1 K2 K : ℝ}
    (h : s1 - t ≤ xi + a + b - s2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hxi : xi ≤ M) (ha : |a| ≤ K1) (hb : |b| ≤ K2) (hK : K1 + K2 = K) :
    -t ≤ M + K := by
  linarith [(le_abs_self a).trans ha, (le_abs_self b).trans hb]

private def acStateBox (grid : PowerGrid N G E) (cBnd : E → ℝ) : Set (ACState N G E) :=
  (ACState.homeomorph N G E).symm ''
    ((Set.univ.pi fun k : G ↦ Set.Icc (grid.pMin k) (grid.pMax k)) ×ˢ
    ((Set.univ.pi fun k : G ↦ Set.Icc (grid.qMin k) (grid.qMax k)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (grid.vMin i ^ 2) (grid.vMax i ^ 2)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|) ×ˢ
      (Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|)))))))))))

private lemma isCompact_acStateBox (grid : PowerGrid N G E) (cBnd : E → ℝ) :
    IsCompact (acStateBox grid cBnd) :=
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc))))))))))).image
    (ACState.homeomorph N G E).symm.continuous

private lemma mem_acStateBox_of_core [Fintype G] [Fintype E] {grid : PowerGrid N G E}
    {cBnd : E → ℝ} {x : ACState N G E} (hcore : IsLinearConicCore grid x)
    (hcs : ∀ e : E, x.cBranch e ∈ Set.Icc (-cBnd e) (cBnd e) ∧
      x.sBranch e ∈ Set.Icc (-cBnd e) (cBnd e))
    (hv : ∀ i : N, x.vRe i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| ∧
      x.vIm i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i|) :
    x ∈ acStateBox grid cBnd := by
  refine ⟨ACState.homeomorph N G E x, ?_, (ACState.homeomorph N G E).symm_apply_apply x⟩
  obtain ⟨_, _, _, htherm, hvmag, hpgen, hqgen⟩ := hcore
  exact ⟨fun k _ ↦ hpgen k, fun k _ ↦ hqgen k,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).1).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).1).2,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).2).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).2).2,
    fun i _ ↦ hvmag i,
    fun e _ ↦ (hcs e).1, fun e _ ↦ (hcs e).2, fun i _ ↦ (hv i).1, fun i _ ↦ (hv i).2⟩

private lemma qcac_cBranch_sBranch_mem_Icc {grid : PowerGrid N G E}
    {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E} {xi : QCACSlack N E} {M : ℝ}
    (hv : ∀ i : N, x.vRe i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| ∧
      x.vIm i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i|)
    (hcl : IsQCACCosLower grid vBaseRe vBaseIm x xi)
    (hcu : IsQCACCosUpper grid vBaseRe vBaseIm x xi)
    (hsu : IsQCACSinUpper grid vBaseRe vBaseIm x xi)
    (hsl : IsQCACSinLower grid vBaseRe vBaseIm x xi)
    (hxi_c : ∀ e : E, xi.xiCBranch e ≤ M) (hxi_s : ∀ e : E, xi.xiSBranch e ≤ M) (e : E) :
    let cBnd : ℝ := |(1 / 4 : ℝ) * (M + 2 * (|grid.vMax (grid.busFrom e)| +
      |grid.vMax (grid.busTo e)|) * (|vBaseRe (grid.busFrom e)| + |vBaseRe (grid.busTo e)| +
      |vBaseIm (grid.busFrom e)| + |vBaseIm (grid.busTo e)|))|
    x.cBranch e ∈ Set.Icc (-cBnd) cBnd ∧ x.sBranch e ∈ Set.Icc (-cBnd) cBnd := by
  have hvRe : ∀ i : N, |x.vRe i| ≤ |grid.vMax i| := fun i ↦ abs_le.mpr (hv i).1
  have hvIm : ∀ i : N, |x.vIm i| ≤ |grid.vMax i| := fun i ↦ abs_le.mpr (hv i).2
  let i := grid.busFrom e; let j := grid.busTo e
  let K : ℝ := 2 * (|grid.vMax i| + |grid.vMax j|) *
    (|vBaseRe i| + |vBaseRe j| + |vBaseIm i| + |vBaseIm j|)
  have hc1 := abs_qcac_bilinear_le (b₁ := vBaseRe i) (b₂ := vBaseRe j) (hvRe i) (hvRe j)
  have hc2 := abs_qcac_bilinear_le (b₁ := vBaseIm i) (b₂ := vBaseIm j) (hvIm i) (hvIm j)
  have hs1 := abs_qcac_bilinear_le (b₁ := vBaseRe i) (b₂ := vBaseIm j) (hvRe i) (hvIm j)
  have hs2 := abs_qcac_bilinear_le (b₁ := vBaseRe j) (b₂ := vBaseIm i) (hvRe j) (hvIm i)
  have hKc : 2 * (|grid.vMax i| + |grid.vMax j|) * (|vBaseRe i| + |vBaseRe j|) +
      2 * (|grid.vMax i| + |grid.vMax j|) * (|vBaseIm i| + |vBaseIm j|) = K := by
    dsimp only [K]; ring
  have hKs : 2 * (|grid.vMax i| + |grid.vMax j|) * (|vBaseRe i| + |vBaseIm j|) +
      2 * (|grid.vMax j| + |grid.vMax i|) * (|vBaseRe j| + |vBaseIm i|) = K := by
    dsimp only [K]; ring
  have hc_hi : 4 * x.cBranch e ≤ M + K := four_mul_le_of_envelope (hcu e)
    (by positivity) (by positivity) (hxi_c e) hc1.1 hc2.1 hKc
  have hc_lo : -(4 * x.cBranch e) ≤ M + K := neg_four_mul_le_of_envelope (hcl e)
    (by positivity) (by positivity) (hxi_c e) hc1.2 hc2.2 hKc
  have hs_hi : 4 * x.sBranch e ≤ M + K := four_mul_le_of_envelope (hsu e)
    (by positivity) (by positivity) (hxi_s e) hs1.1 hs2.2 hKs
  have hs_lo : -(4 * x.sBranch e) ≤ M + K := neg_four_mul_le_of_envelope (hsl e)
    (by positivity) (by positivity) (hxi_s e) hs1.2 hs2.1 hKs
  have hcb : |x.cBranch e| ≤ (1 / 4 : ℝ) * (M + K) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsb : |x.sBranch e| ≤ (1 / 4 : ℝ) * (M + K) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨abs_le.mp (hcb.trans (le_abs_self _)), abs_le.mp (hsb.trans (le_abs_self _))⟩

/-- **Global attainment of penalized QCAC for strictly positive penalty `0 < rho`**: whenever
`qcacFeasibleSet grid vBaseRe vBaseIm` is nonempty, `0 < rho`, and each generator cost is
continuous on `[pMin k, pMax k]`, a global penalized QCAC minimizer `(xStar, xiStar)` exists
unconditionally. -/
theorem exists_isQCACOptimal_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hne : (qcacFeasibleSet grid vBaseRe vBaseIm).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xStar : ACState N G E, ∃ xiStar : QCACSlack N E,
      IsQCACOptimal grid vBaseRe vBaseIm rho xStar xiStar := by
  obtain ⟨⟨x0, xi0⟩, hp0⟩ := hne
  have hmin_gen : ∀ k : G, ∃ pk ∈ Set.Icc (grid.pMin k) (grid.pMax k),
      IsMinOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k)) pk := fun k ↦
    isCompact_Icc.exists_isMinOn ⟨x0.pGen k, hp0.1.2.2.2.2.2.1 k⟩ (hcost k)
  choose pk _ hpk_min using hmin_gen
  let m : G → ℝ := fun k ↦ grid.genCost k (pk k)
  let obj0 : ℝ := qcacObjective grid rho x0 xi0
  let S : Set (ACState N G E × QCACSlack N E) :=
    qcacFeasibleSet grid vBaseRe vBaseIm ∩ {p | qcacObjective grid rho p.1 p.2 ≤ obj0}
  have hS_closed : IsClosed S :=
    (continuousOn_qcacObjective rho hcost).preimage_isClosed_of_isClosed
      (isClosed_qcacFeasibleSet grid vBaseRe vBaseIm) isClosed_Iic
  let M : ℝ := (obj0 - ∑ k : G, m k) / rho
  let cBnd : E → ℝ := fun e ↦
    |(1 / 4 : ℝ) * (M + 2 * (|grid.vMax (grid.busFrom e)| + |grid.vMax (grid.busTo e)|) *
      (|vBaseRe (grid.busFrom e)| + |vBaseRe (grid.busTo e)| +
        |vBaseIm (grid.busFrom e)| + |vBaseIm (grid.busTo e)|))|
  let boxXi : Set (QCACSlackCoord N E) :=
    (Set.univ.pi fun _ : N ↦ Set.Icc (0 : ℝ) M) ×ˢ
    ((Set.univ.pi fun _ : E ↦ Set.Icc (0 : ℝ) M) ×ˢ
      (Set.univ.pi fun _ : E ↦ Set.Icc (0 : ℝ) M))
  have hbox_xi : IsCompact ((QCACSlack.homeomorph N E).symm '' boxXi) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))).image
      (QCACSlack.homeomorph N E).symm.continuous
  have hS_compact : IsCompact S := by
    refine ((isCompact_acStateBox grid cBnd).prod hbox_xi).of_isClosed_subset hS_closed ?_
    rintro ⟨x, xi⟩ ⟨⟨hcore, hdl, _, hcl, hcu, hsu, hsl, hnn⟩, hobj⟩
    have hv_bnd : ∀ i : N, x.vRe i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| ∧
        x.vIm i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| := fun i ↦
      mem_Icc_neg_abs_of_sq_add_sq_le (by linarith [hdl i, (hcore.2.2.2.2.1 i).2])
    have hac_lb : ∑ k : G, m k ≤ acObjective grid x := by
      rw [acObjective_apply]
      exact Finset.sum_le_sum fun k _ ↦ hpk_min k (hcore.2.2.2.2.2.1 k)
    have htot_le : totalSlack xi ≤ M := (le_div_iff₀' hrho).mpr (by
      change qcacObjective grid rho x xi ≤ obj0 at hobj
      rw [qcacObjective_apply] at hobj
      linarith)
    have hdiag_nn : 0 ≤ ∑ j : N, xi.xiCDiag j := Finset.sum_nonneg fun j _ ↦ hnn.1 j
    have hbr_nn : 0 ≤ ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) :=
      Finset.sum_nonneg fun e _ ↦ add_nonneg (hnn.2.1 e) (hnn.2.2 e)
    have hxi_diag : ∀ i : N, xi.xiCDiag i ≤ M := fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ hnn.1 j) (Finset.mem_univ i)
      rw [totalSlack_apply] at htot_le; linarith
    have hxi_c : ∀ e : E, xi.xiCBranch e ≤ M := fun e ↦ by
      have := Finset.single_le_sum (fun f _ ↦ add_nonneg (hnn.2.1 f) (hnn.2.2 f))
        (Finset.mem_univ e)
      rw [totalSlack_apply] at htot_le; linarith [hnn.2.2 e]
    have hxi_s : ∀ e : E, xi.xiSBranch e ≤ M := fun e ↦ by
      have := Finset.single_le_sum (fun f _ ↦ add_nonneg (hnn.2.1 f) (hnn.2.2 f))
        (Finset.mem_univ e)
      rw [totalSlack_apply] at htot_le; linarith [hnn.2.1 e]
    exact ⟨mem_acStateBox_of_core hcore
        (qcac_cBranch_sBranch_mem_Icc hv_bnd hcl hcu hsu hsl hxi_c hxi_s) hv_bnd,
      ⟨QCACSlack.homeomorph N E xi, ⟨fun i _ ↦ ⟨hnn.1 i, hxi_diag i⟩,
        fun e _ ↦ ⟨hnn.2.1 e, hxi_c e⟩, fun e _ ↦ ⟨hnn.2.2 e, hxi_s e⟩⟩,
        (QCACSlack.homeomorph N E).symm_apply_apply xi⟩⟩
  obtain ⟨⟨xStar, xiStar⟩, hStar, hmin⟩ :=
    hS_compact.exists_isMinOn ⟨(x0, xi0), hp0, show qcacObjective grid rho x0 xi0 ≤
      obj0 from le_rfl⟩
      ((continuousOn_qcacObjective rho hcost).mono Set.inter_subset_left)
  refine ⟨xStar, xiStar, hStar.1, fun p hp ↦ ?_⟩
  by_cases hle : qcacObjective grid rho p.1 p.2 ≤ obj0
  · exact hmin ⟨hp, hle⟩
  · exact hStar.2.trans (le_of_not_ge hle)

/-- **Global attainment of penalized QCAC from AC-OPF feasibility**: whenever `acFeasibleSet grid`
is nonempty, `0 < rho`, and each generator cost is continuous on `[pMin k, pMax k]`, penalized QCAC
convexified around any base point `(vBaseRe, vBaseIm)` attains a global minimizer. -/
theorem exists_isQCACOptimal_of_nonempty_acFeasibleSet [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (vBaseRe vBaseIm : N → ℝ) {rho : ℝ} (hrho : 0 < rho)
    (hne : (acFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xStar : ACState N G E, ∃ xiStar : QCACSlack N E,
      IsQCACOptimal grid vBaseRe vBaseIm rho xStar xiStar := by
  obtain ⟨x0, hx0⟩ := hne
  exact exists_isQCACOptimal_of_nonempty hrho
    ⟨_, acFeasibleSet_lifts_to_qcacFeasibleSet grid vBaseRe vBaseIm hx0⟩ hcost

end ZeroSlackAndLifting

/-! ### 3. Neither-Inner-Nor-Outer Incomparability Witnesses -/

section IncomparabilityWitnesses

/-- Concrete two-bus resistive AC network witnessing both directions of QCAC bound
incomparability (`pDemand 1 = 4 / 25`, `vMin = 4 / 5`, `vMax = 1`, `gSeries = 1`). -/
noncomputable def incompGrid : PowerGrid (Fin 2) Unit Unit where
  genBus _ := 0
  busFrom _ := 0
  busTo _ := 1
  gSh _ := 0
  bSh _ := 0
  pDemand i := if i = 0 then 0 else 4 / 25
  qDemand _ := 0
  vMin _ := 4 / 5
  vMax _ := 1
  gSeries _ := 1
  bSeries _ := 0
  bLineSh _ := 0
  tap _ := 1
  sMax _ := 2
  pMin _ := 0
  pMax _ := 2
  qMin _ := -2
  qMax _ := 2
  genCost _ p := p

/-- Unique global AC-OPF minimizer on `incompGrid` with `V₀ = 1`, `V₁ = 4 / 5`, and
`acObjective incompGrid incompACOpt = 1 / 5`. -/
noncomputable def incompACOpt : ACState (Fin 2) Unit Unit :=
  stateOfVoltages incompGrid (fun _ ↦ 1 / 5) (fun _ ↦ 0)
    (fun i ↦ if i = 0 then 1 else 4 / 5) (fun _ ↦ 0)

/-- `incompACOpt` is AC-OPF feasible on `incompGrid`. -/
theorem incompACOpt_mem_acFeasibleSet : incompACOpt ∈ acFeasibleSet incompGrid := by
  refine ⟨⟨?_, ?_, isBranchPowerFlow_stateOfVoltages _ _ _ _ _, ?_, ?_, ?_, ?_⟩,
    isExactVoltageLift_stateOfVoltages _ _ _ _ _⟩
  · intro i
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [incompACOpt, incompGrid] <;> norm_num
  · intro i
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [incompACOpt, incompGrid]
  · intro _; simp [incompACOpt, incompGrid]; norm_num
  · intro i; fin_cases i <;> simp [incompACOpt, incompGrid] <;> norm_num
  · intro _; simp [incompACOpt, incompGrid]; norm_num
  · intro _; simp [incompACOpt, incompGrid]

private lemma incompGrid_active_eq {x : ACState (Fin 2) Unit Unit}
    (hbal : IsActivePowerBalance incompGrid x) (hflow : IsBranchPowerFlow incompGrid x) :
    x.pGen () = x.cDiag 0 - x.cBranch () ∧ -(4 / 25 : ℝ) = x.cDiag 1 - x.cBranch () := by
  have h0 := hbal 0
  have h1 := hbal 1
  rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter] at h0 h1
  simp only [incompGrid, Fin.isValue, ↓reduceIte, zero_mul, sub_zero, Fin.reduceEq,
    Finset.sum_filter, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0 h1
  have hpFr : x.pFr () = x.cDiag 0 - x.cBranch () := by
    have := hflow.1 ()
    simp only [branchActiveFromVal_apply, incompGrid, one_pow, div_one, zero_mul, add_zero] at this
    linarith
  have hpTo : x.pTo () = x.cDiag 1 - x.cBranch () := by
    have := hflow.2.1 ()
    simp only [branchActiveToVal_apply, incompGrid, one_mul, div_one, zero_mul, sub_zero] at this
    linarith
  exact ⟨by linarith, by linarith⟩

/-- `incompACOpt` is globally AC-OPF optimal on `incompGrid` with cost `1 / 5`. -/
theorem incompACOpt_isACOptimal : IsACOptimal incompGrid incompACOpt := by
  refine ⟨incompACOpt_mem_acFeasibleSet, fun x hx ↦ ?_⟩
  obtain ⟨⟨hbal, _, hflow, _, hvmag, _, _⟩, hlift⟩ := hx
  obtain ⟨hp0, hp1⟩ := incompGrid_active_eq hbal hflow
  have hc0 : 16 / 25 ≤ x.cDiag 0 ∧ x.cDiag 0 ≤ 1 := by
    have := hvmag 0; simp only [incompGrid] at this; norm_num at this; exact this
  have hc1 : 16 / 25 ≤ x.cDiag 1 ∧ x.cDiag 1 ≤ 1 := by
    have := hvmag 1; simp only [incompGrid] at this; norm_num at this; exact this
  have hcs := cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift ()
  have hc_prod : x.cBranch () ^ 2 ≤ x.cDiag 0 * x.cDiag 1 := by
    have h01 : incompGrid.busFrom () = 0 ∧ incompGrid.busTo () = 1 := ⟨rfl, rfl⟩
    rw [h01.1, h01.2] at hcs
    nlinarith [sq_nonneg (x.sBranch ())]
  have hc_le : x.cBranch () ^ 2 ≤ x.cDiag 1 := by nlinarith [hc0.2, hc1.1]
  have hc1_eq : x.cDiag 1 = 16 / 25 := by
    have hquad : (x.cDiag 1 - 16 / 25) * (x.cDiag 1 - 1 / 25) ≤ 0 := by nlinarith
    nlinarith [hc1.1]
  have hcB_eq : x.cBranch () = 4 / 5 := by linarith
  have hc0_eq : x.cDiag 0 = 1 := by
    have hmul : (4 / 5 : ℝ) ^ 2 ≤ x.cDiag 0 * (16 / 25) := by
      rw [← hcB_eq, ← hc1_eq]; exact hc_prod
    nlinarith [hc0.2]
  have hp_eq : x.pGen () = 1 / 5 := by linarith
  simp only [acObjective_apply, incompGrid, Finset.univ_unique, Finset.sum_singleton,
    incompACOpt, stateOfVoltages_pGen]
  linarith

/-- Non-AC-feasible state witnessing that penalized QCAC is neither an inner approximation nor a
valid upper bound on `incompGrid`. -/
noncomputable def incompOuterState : ACState (Fin 2) Unit Unit where
  pGen _ := 3 / 25
  qGen _ := 0
  pFr _ := 3 / 25
  qFr _ := 0
  pTo _ := -(4 / 25)
  qTo _ := 0
  cDiag i := if i = 0 then 1 else 18 / 25
  cBranch _ := 22 / 25
  sBranch _ := 0
  vRe i := if i = 0 then 1 else 4 / 5
  vIm _ := 0

/-- Matching slack vector for `incompOuterState`. -/
noncomputable def incompOuterSlack : QCACSlack (Fin 2) Unit where
  xiCDiag i := if i = 0 then 0 else 2 / 25
  xiCBranch _ := 8 / 25
  xiSBranch _ := 0

/-- **QCAC is neither an inner approximation nor a valid upper bound**: around the AC-optimal
voltages on `incompGrid` with `rho = 1 / 10`, `(incompOuterState, incompOuterSlack)` is QCAC
feasible, `incompOuterState ∉ acFeasibleSet incompGrid`, and its penalized QCAC cost `4 / 25` is
strictly below the AC-OPF global optimum `1 / 5`. -/
theorem qcac_not_inner_and_not_upperBound :
    let vBaseRe : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4 / 5
    let vBaseIm : Fin 2 → ℝ := fun _ ↦ 0
    (incompOuterState, incompOuterSlack) ∈ qcacFeasibleSet incompGrid vBaseRe vBaseIm ∧
      incompOuterState ∉ acFeasibleSet incompGrid ∧
      qcacObjective incompGrid (1 / 10) incompOuterState incompOuterSlack <
        acObjective incompGrid incompACOpt := by
  intro vBaseRe vBaseIm
  refine ⟨⟨⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [incompOuterState, incompGrid]
  · intro i
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [incompOuterState, incompGrid]
  · intro _; simp [incompOuterState, incompGrid]; norm_num
  · intro _; simp [incompOuterState, incompGrid]; norm_num
  · intro _; simp [incompOuterState, incompGrid]
  · intro _; simp [incompOuterState, incompGrid]
  · intro _; simp [incompOuterState, incompGrid]; norm_num
  · intro i; fin_cases i <;> simp [incompOuterState, incompGrid] <;> norm_num
  · intro _; simp [incompOuterState, incompGrid]; norm_num
  · intro _; simp [incompOuterState, incompGrid]
  · intro i; fin_cases i <;> simp [incompOuterState]; norm_num
  · intro i; fin_cases i <;> simp [incompOuterState, incompOuterSlack, vBaseRe, vBaseIm] <;>
      norm_num
  · intro _; simp [incompOuterState, incompOuterSlack, incompGrid, vBaseRe, vBaseIm]; norm_num
  · intro _; simp [incompOuterState, incompOuterSlack, incompGrid, vBaseRe, vBaseIm]; norm_num
  · intro _; simp [incompOuterState, incompOuterSlack, incompGrid, vBaseRe, vBaseIm]; norm_num
  · intro _; simp [incompOuterState, incompOuterSlack, incompGrid, vBaseRe, vBaseIm]; norm_num
  · refine ⟨fun i ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i
      · simp [incompOuterSlack]
      · simp [incompOuterSlack]; norm_num
    · simp [incompOuterSlack]; norm_num
    · simp [incompOuterSlack]
  · intro h
    have hd := h.2.1 1
    simp [incompOuterState] at hd
    norm_num at hd
  · simp [qcacObjective_apply, acObjective_apply, totalSlack_apply, incompGrid,
      incompOuterState, incompOuterSlack, incompACOpt]
    norm_num

/-- **QCAC is not a valid lower bound and rescues infeasible base points**: around the AC-infeasible
flat base point `(1, 0)` on `incompGrid` with `rho = 50`, the zero-slack QCAC feasible set is
empty, the penalized QCAC feasible set is nonempty, and every QCAC-feasible point has objective
strictly greater than the AC-OPF global optimum `1 / 5`. -/
theorem qcac_not_lowerBound_and_rescues_infeasible_base :
    let vBaseRe : Fin 2 → ℝ := fun _ ↦ 1
    let vBaseIm : Fin 2 → ℝ := fun _ ↦ 0
    zeroSlackQCACFeasibleSet incompGrid vBaseRe vBaseIm = ∅ ∧
      (qcacFeasibleSet incompGrid vBaseRe vBaseIm).Nonempty ∧
      ∀ p ∈ qcacFeasibleSet incompGrid vBaseRe vBaseIm,
        acObjective incompGrid incompACOpt < qcacObjective incompGrid 50 p.1 p.2 := by
  intro vBaseRe vBaseIm
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_zeroSlackQCACFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hzero := (isZeroSlackQCACFeasible_iff incompGrid vBaseRe vBaseIm x).mp hx
    obtain ⟨⟨hbal, _, hflow, _, _, _, _⟩, hlift⟩ := hzero.1
    obtain ⟨_, hp1⟩ := incompGrid_active_eq hbal hflow
    have hc1 : x.cDiag 1 = 1 := by
      have := hlift.1 1; rw [hzero.2.1, hzero.2.2] at this; simpa [vBaseRe, vBaseIm] using this
    have hcB : x.cBranch () = 1 := by
      have := hlift.2.1 (); rw [hzero.2.1, hzero.2.2] at this; simpa [vBaseRe, vBaseIm] using this
    linarith
  · exact ⟨_, acFeasibleSet_lifts_to_qcacFeasibleSet incompGrid vBaseRe vBaseIm
      incompACOpt_mem_acFeasibleSet⟩
  · rintro ⟨x, xi⟩ ⟨⟨hbal, _, hflow, _, hvmag, hpgen, _⟩, hdl, hdu, _, _, _, _, hnn⟩
    obtain ⟨hp0, hp1⟩ := incompGrid_active_eq hbal hflow
    have hc0_le : x.cDiag 0 ≤ 1 := by
      have := (hvmag 0).2; simp only [incompGrid] at this; linarith
    have hp_nonneg : 0 ≤ x.pGen () := (hpgen ()).1
    have hc1_le : x.cDiag 1 ≤ 21 / 25 := by linarith
    have hv1_sq : x.vRe 1 ^ 2 ≤ 21 / 25 := by
      nlinarith [hdl 1, sq_nonneg (x.vIm 1)]
    have hv1_le : x.vRe 1 ≤ 23 / 25 := by nlinarith
    have hdu1 := hdu 1
    simp only [vBaseRe, vBaseIm, one_mul, zero_mul, add_zero, one_pow] at hdu1
    have hxi1 : 4 / 625 ≤ xi.xiCDiag 1 := by
      have hsq : x.vRe 1 ^ 2 ≤ x.cDiag 1 := by linarith [hdl 1, sq_nonneg (x.vIm 1)]
      nlinarith
    have htot : 4 / 625 ≤ totalSlack xi := by
      rw [totalSlack_apply, Fin.sum_univ_two]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith [hnn.1 0, hnn.2.1 (), hnn.2.2 ()]
    have hac_nonneg : 0 ≤ acObjective incompGrid x := by
      simp only [acObjective_apply, incompGrid, Finset.univ_unique, Finset.sum_singleton]
      exact hp_nonneg
    have hopt_val : acObjective incompGrid incompACOpt = 1 / 5 := by
      simp [acObjective_apply, incompGrid, incompACOpt]
    rw [hopt_val, qcacObjective_apply]
    linarith

/-- `incompACOpt` is globally zero-slack QCAC optimal around its own voltages
`(incompACOpt.vRe, incompACOpt.vIm)`. -/
theorem incompACOpt_isZeroSlackQCACOptimal :
    IsZeroSlackQCACOptimal incompGrid incompACOpt.vRe incompACOpt.vIm incompACOpt :=
  ⟨(isZeroSlackQCACFeasible_iff incompGrid incompACOpt.vRe incompACOpt.vIm incompACOpt).mpr
      ⟨incompACOpt_mem_acFeasibleSet, rfl, rfl⟩,
    fun _ hx ↦ incompACOpt_isACOptimal.2 _
      (zeroSlackQCACFeasibleSet_subset_acFeasibleSet incompGrid _ _ hx)⟩

/-- For any base voltage `(vBaseRe, vBaseIm)` and strictly positive penalty `0 < rho`, penalized
QCAC attains a global minimizer on `incompGrid`. -/
theorem exists_isQCACOptimal_incompGrid (vBaseRe vBaseIm : Fin 2 → ℝ) {rho : ℝ}
    (hrho : 0 < rho) :
    ∃ xStar xiStar, IsQCACOptimal incompGrid vBaseRe vBaseIm rho xStar xiStar :=
  exists_isQCACOptimal_of_nonempty_acFeasibleSet vBaseRe vBaseIm hrho
    ⟨incompACOpt, incompACOpt_mem_acFeasibleSet⟩ fun _ ↦ continuous_id.continuousOn

/-- Concrete monotone optimal pair witness on `incompGrid` around any base voltage
`(vBaseRe, vBaseIm)` for `0 < rho₁ < rho₂`. -/
theorem exists_isQCACOptimal_monotone_incompGrid (vBaseRe vBaseIm : Fin 2 → ℝ)
    {rho₁ rho₂ : ℝ} (hrho1 : 0 < rho₁) (hrho : rho₁ < rho₂) :
    ∃ x₁ x₂ xi₁ xi₂,
      IsQCACOptimal incompGrid vBaseRe vBaseIm rho₁ x₁ xi₁ ∧
        IsQCACOptimal incompGrid vBaseRe vBaseIm rho₂ x₂ xi₂ ∧
        totalSlack xi₂ ≤ totalSlack xi₁ ∧
        acObjective incompGrid x₁ ≤ acObjective incompGrid x₂ ∧
        qcacObjective incompGrid rho₁ x₁ xi₁ ≤ qcacObjective incompGrid rho₂ x₂ xi₂ := by
  obtain ⟨x₁, xi₁, h1⟩ := exists_isQCACOptimal_incompGrid vBaseRe vBaseIm hrho1
  obtain ⟨x₂, xi₂, h2⟩ := exists_isQCACOptimal_incompGrid vBaseRe vBaseIm (hrho1.trans hrho)
  have h12 := h1.2 (x₂, xi₂) h2.1
  have h21 := h2.2 (x₁, xi₁) h1.1
  have hnn : 0 ≤ totalSlack xi₂ := totalSlack_nonneg h2.1.2.2.2.2.2.2.2
  simp only [qcacObjective_apply] at h12 h21
  have hmul : (rho₂ - rho₁) * (totalSlack xi₂ - totalSlack xi₁) ≤ 0 := by linarith
  have hslack : totalSlack xi₂ ≤ totalSlack xi₁ := by nlinarith
  have hac : acObjective incompGrid x₁ ≤ acObjective incompGrid x₂ := by nlinarith
  have hqc : qcacObjective incompGrid rho₁ x₁ xi₁ ≤ qcacObjective incompGrid rho₂ x₂ xi₂ := by
    simp only [qcacObjective_apply]
    nlinarith
  exact ⟨x₁, x₂, xi₁, xi₂, h1, h2, hslack, hac, hqc⟩

end IncomparabilityWitnesses

/-! ### 4. Penalty Parameter Monotonicity -/

section PenaltyMonotonicity

variable {N G E : Type*}

/-- Cross-optimality inequality: if `(x₁, xi₁)` minimizes `qcacObjective grid rho₁` and
`(x₂, xi₂)` minimizes `qcacObjective grid rho₂` on `qcacFeasibleSet`, then
`(rho₂ - rho₁) * (totalSlack xi₂ - totalSlack xi₁) ≤ 0`. -/
theorem mul_sub_totalSlack_nonpos_of_isQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsQCACOptimal grid vBaseRe vBaseIm rho₁ x₁ xi₁)
    (h2 : IsQCACOptimal grid vBaseRe vBaseIm rho₂ x₂ xi₂) :
    (rho₂ - rho₁) * (totalSlack xi₂ - totalSlack xi₁) ≤ 0 := by
  have h12 := h1.2 (x₂, xi₂) h2.1
  have h21 := h2.2 (x₁, xi₁) h1.1
  simp only [qcacObjective_apply] at h12 h21
  nlinarith

/-- **Slack antitonicity in penalty parameter**: if `rho₁ < rho₂`, optimal total slack is
monotonically nonincreasing (`totalSlack xi₂ ≤ totalSlack xi₁`). -/
theorem totalSlack_antitone_of_isQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho : rho₁ < rho₂) {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsQCACOptimal grid vBaseRe vBaseIm rho₁ x₁ xi₁)
    (h2 : IsQCACOptimal grid vBaseRe vBaseIm rho₂ x₂ xi₂) :
    totalSlack xi₂ ≤ totalSlack xi₁ := by
  have hmul := mul_sub_totalSlack_nonpos_of_isQCACOptimal h1 h2
  nlinarith

/-- **Generation cost monotonicity in penalty parameter**: if `0 ≤ rho₁` and `rho₁ < rho₂`, the
optimal unpenalized generation cost is monotonically nondecreasing
(`acObjective grid x₁ ≤ acObjective grid x₂`). -/
theorem acObjective_monotone_of_isQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho1 : 0 ≤ rho₁) (hrho : rho₁ < rho₂) {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsQCACOptimal grid vBaseRe vBaseIm rho₁ x₁ xi₁)
    (h2 : IsQCACOptimal grid vBaseRe vBaseIm rho₂ x₂ xi₂) :
    acObjective grid x₁ ≤ acObjective grid x₂ := by
  have hslack := totalSlack_antitone_of_isQCACOptimal hrho h1 h2
  have h12 := h1.2 (x₂, xi₂) h2.1
  simp only [qcacObjective_apply] at h12
  nlinarith

/-- **Penalized optimal cost monotonicity in `rho`**: for `rho₁ ≤ rho₂`, the optimal penalized QCAC
objective value is monotonically nondecreasing. -/
theorem qcacObjective_monotone_of_isQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho : rho₁ ≤ rho₂) {x₁ x₂ : ACState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsQCACOptimal grid vBaseRe vBaseIm rho₁ x₁ xi₁)
    (h2 : IsQCACOptimal grid vBaseRe vBaseIm rho₂ x₂ xi₂) :
    qcacObjective grid rho₁ x₁ xi₁ ≤ qcacObjective grid rho₂ x₂ xi₂ := by
  have h12 := h1.2 (x₂, xi₂) h2.1
  have hnn : 0 ≤ totalSlack xi₂ := totalSlack_nonneg h2.1.2.2.2.2.2.2.2
  simp only [qcacObjective_apply] at h12 ⊢
  nlinarith

/-- **Unconditional existence of monotone optimal pairs along the penalty frontier**: whenever
`qcacFeasibleSet grid vBaseRe vBaseIm` is nonempty, `0 < rho₁ < rho₂`, and unit costs are
continuous on `[pMin k, pMax k]`, global penalized QCAC minimizers `(x₁, xi₁)` for `rho₁` and
`(x₂, xi₂)` for `rho₂` exist and satisfy `totalSlack xi₂ ≤ totalSlack xi₁`,
`acObjective grid x₁ ≤ acObjective grid x₂`, and
`qcacObjective grid rho₁ x₁ xi₁ ≤ qcacObjective grid rho₂ x₂ xi₂`. -/
theorem exists_isQCACOptimal_monotone_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho1 : 0 < rho₁) (hrho : rho₁ < rho₂)
    (hne : (qcacFeasibleSet grid vBaseRe vBaseIm).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ x₁ x₂ xi₁ xi₂,
      IsQCACOptimal grid vBaseRe vBaseIm rho₁ x₁ xi₁ ∧
        IsQCACOptimal grid vBaseRe vBaseIm rho₂ x₂ xi₂ ∧
        totalSlack xi₂ ≤ totalSlack xi₁ ∧
        acObjective grid x₁ ≤ acObjective grid x₂ ∧
        qcacObjective grid rho₁ x₁ xi₁ ≤ qcacObjective grid rho₂ x₂ xi₂ := by
  obtain ⟨x₁, xi₁, h1⟩ := exists_isQCACOptimal_of_nonempty hrho1 hne hcost
  obtain ⟨x₂, xi₂, h2⟩ := exists_isQCACOptimal_of_nonempty (hrho1.trans hrho) hne hcost
  exact ⟨x₁, x₂, xi₁, xi₂, h1, h2,
    totalSlack_antitone_of_isQCACOptimal hrho h1 h2,
    acObjective_monotone_of_isQCACOptimal hrho1.le hrho h1 h2,
    qcacObjective_monotone_of_isQCACOptimal hrho.le h1 h2⟩

end PenaltyMonotonicity

end Papers.arxiv_2501_05623
