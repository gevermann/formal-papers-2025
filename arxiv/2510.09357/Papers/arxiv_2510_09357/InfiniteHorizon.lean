module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2510_09357.Algorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Infinite-Horizon Per-Period Operational Bounds via SLLN and TSA Loop

Formalizes infinite-horizon per-period operational limits via the Strong Law of Large Numbers and
direct wiring to the iterative Time Series Aggregation (TSA) loop `tsaRun` under standard Lean
axioms:

1. **Per-period normalization & investment amortization**: `perPeriodMILPObj`, `perPeriodMIQPObj`,
   algebraic decompositions, uniform capacity bounds `0 ≤ z.x i ≤ max (P.xUpper i) 0` on
   `IsFullLPRelaxFeasible`, and vanishing amortized investment cost as $T \to \infty$.
2. **Infinite-horizon operational limits**: pathwise Cesàro limit theorems (no independence needed
   for storage-coupled trajectories), SLLN theorems via `ProbabilityTheory.strong_law_ae` on
   `stochPeriodOpCost` and `stochPeriodMIQPCost`, general asymptotic sandwich bounds
   (`long_term_operational_bounds_milp`, `long_term_operational_bounds_miqp`), and direct
   algorithm-wired bounds (`long_term_operational_bounds_milp_tsaRun`,
   `long_term_operational_bounds_miqp_tsaRun`, `long_term_operational_bounds_miqp_avgState_tsaRun`).
3. **Infinite-horizon TSA-loop bounds**: direct wiring of `tsaRun` to Proposition 2
   (`long_term_operational_bounds_milp_tsaRun`, `long_term_operational_bounds_miqp_tsaRun`,
   `long_term_operational_bounds_miqp_avgState_tsaRun`).

## Main declarations

- **Normalization & amortization**: `perPeriodMILPObj`, `perPeriodMIQPObj`,
  `perPeriodMILPObj_eq_inv_add_op`, `perPeriodMIQPObj_eq_inv_add_op_add_quad`,
  `IsFullLPRelaxFeasible.x_le_max_xUpper`, `IsFullLPRelaxFeasible.abs_fullInvCost_le`,
  `tendsto_invCost_div_horizon_zero_of_bounded`,
  `tendsto_invCost_div_horizon_zero_of_isFullFeasible`.
- **Cesàro & SLLN limits**: `periodOpCost`, `periodQuadPenalty`, `periodMIQPCost`,
  `tendsto_perPeriodMILPObj_of_cesaro`, `tendsto_perPeriodMIQPObj_of_cesaro`, `stochPeriodOpCost`,
  `stochPeriodQuadPenalty`, `stochPeriodMIQPCost`, `tendsto_perPeriodMILPObj_ae`,
  `tendsto_perPeriodMIQPObj_ae`, `long_term_operational_bounds_milp`,
  `long_term_operational_bounds_miqp`, `long_term_operational_bounds_milp_tsaRun`,
  `long_term_operational_bounds_miqp_tsaRun`, `long_term_operational_bounds_miqp_avgState_tsaRun`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.7: `\label{prop:long_term_operational_bounds}`, and
`\label{MIQP_inf_bounds}`.

## Formalization Notes

In the MIQP proof display of `\label{prop:long_term_operational_bounds}`, the sum
$\sum_{t \in \boldsymbol{T}}$ is omitted before $\|\mathbf{A} \boldsymbol{z}^{\mathrm{op}}_t -
\boldsymbol{Z}^{\mathrm{ref}}_t\|_2^2$ (cf. `\label{MIQP_full_scale_investment_model_obj}`). We
formalize the summed MIQP objective with explicit integrability, pairwise independence, identical
distribution, and bounded-investment SLLN hypotheses (plus Cesàro limits without independence).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory ENNReal Function

/-! ### Per-period objective normalization and investment-cost amortization -/

section PerPeriodObjectives
variable {G N T R : ℕ}

/-- Per-period normalized full-scale MILP objective $\frac{1}{T} J(\boldsymbol{z})$. -/
noncomputable def perPeriodMILPObj (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ :=
  (1 / (T : ℝ)) * fullMILPObj P z
lemma perPeriodMILPObj_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    perPeriodMILPObj P z = (1 / (T : ℝ)) * fullMILPObj P z := rfl
@[simp, grind =] lemma perPeriodMILPObj_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    perPeriodMILPObj P z = (1 / (T : ℝ)) * fullMILPObj P z := rfl

/-- Per-period normalized full-scale MIQP objective $\frac{1}{T} \bar{J}(\boldsymbol{z})$. -/
noncomputable def perPeriodMIQPObj (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) : ℝ := (1 / (T : ℝ)) * fullMIQPObj P A zRef z
lemma perPeriodMIQPObj_def (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) :
    perPeriodMIQPObj P A zRef z = (1 / (T : ℝ)) * fullMIQPObj P A zRef z := rfl
@[simp, grind =] lemma perPeriodMIQPObj_apply (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) :
    perPeriodMIQPObj P A zRef z = (1 / (T : ℝ)) * fullMIQPObj P A zRef z := rfl

/-- Decomposition of `perPeriodMILPObj` into amortized investment and operational costs. -/
theorem perPeriodMILPObj_eq_inv_add_op (P : GEPProgram G N T) (z : FullDecision G N T) :
    perPeriodMILPObj P z = (1 / (T : ℝ)) * fullInvCost P z + (1 / (T : ℝ)) * fullOpCost P z := by
  rw [perPeriodMILPObj_apply, fullMILPObj_eq_invCost_add_opCost, mul_add]

/-- Decomposition of `perPeriodMIQPObj` into `perPeriodMILPObj` and per-period quadratic penalty. -/
theorem perPeriodMIQPObj_eq_perPeriodMILP_add_quad (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) : perPeriodMIQPObj P A zRef z =
      perPeriodMILPObj P z + (1 / (T : ℝ)) * fullQuadPenalty A zRef z := by
  rw [perPeriodMIQPObj_apply, fullMIQPObj_apply, ← fullQuadPenalty_apply, mul_add,
    perPeriodMILPObj_apply]

/-- Three-term decomposition of `perPeriodMIQPObj`. -/
theorem perPeriodMIQPObj_eq_inv_add_op_add_quad (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) : perPeriodMIQPObj P A zRef z = (1 / (T : ℝ)) * fullInvCost P z +
      ((1 / (T : ℝ)) * fullOpCost P z + (1 / (T : ℝ)) * fullQuadPenalty A zRef z) := by
  rw [perPeriodMIQPObj_eq_perPeriodMILP_add_quad, perPeriodMILPObj_eq_inv_add_op, add_assoc]

/-- Nonnegativity of every coordinate of `z.x` under `IsFullContinuousFeasible`. -/
theorem IsFullContinuousFeasible.x_nonneg {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullContinuousFeasible P z) (i : Fin (G + N)) : 0 ≤ z.x i := by
  refine Fin.addCases (fun g ↦ ?_) (fun n ↦ ?_) i
  · rw [FullDecision.x_castAdd]; exact hz.xP_nonneg g
  · rw [FullDecision.x_natAdd]; exact hz.xS_nonneg n

/-- Capacity bound `z.x i ≤ max (P.xUpper i) 0` for `IsFullLPRelaxFeasible`. -/
theorem IsFullLPRelaxFeasible.x_le_max_xUpper {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullLPRelaxFeasible P z) (i : Fin (G + N)) : z.x i ≤ max (P.xUpper i) 0 := by
  rw [isFullLPRelaxFeasible_iff, Optimization.isUnitIntervalVec_iff] at hz
  have hNonneg : 0 ≤ z.x i := hz.1.x_nonneg i
  have hUpper : z.x i ≤ z.b i * P.xUpper i := hz.1.inv_limits.2 i
  rcases eq_or_lt_of_le (hz.2 i).1 with hEq | hPos
  · exact (by simpa [← hEq] using hUpper : z.x i ≤ 0).trans (le_max_right _ _)
  · have hXUNonneg : 0 ≤ P.xUpper i := nonneg_of_mul_nonneg_right (hNonneg.trans hUpper) hPos
    exact (hUpper.trans (by simpa using mul_le_mul_of_nonneg_right (hz.2 i).2 hXUNonneg)).trans
      (le_max_left _ _)

/-- Capacity bound `z.x i ≤ max (P.xUpper i) 0` for `IsFullFeasible`. -/
theorem IsFullFeasible.x_le_max_xUpper {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullFeasible P z) (i : Fin (G + N)) : z.x i ≤ max (P.xUpper i) 0 :=
  hz.isFullLPRelaxFeasible.x_le_max_xUpper i

/-- Uniform upper bound on `|fullInvCost P z|` for every unit-interval-relaxation feasible `z`. -/
theorem IsFullLPRelaxFeasible.abs_fullInvCost_le {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullLPRelaxFeasible P z) :
    |fullInvCost P z| ≤ ∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0 := by
  rw [fullInvCost_apply, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hz.1.x_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hz.x_le_max_xUpper i) (abs_nonneg _)

/-- Uniform upper bound on `|fullInvCost P z|` for every full-scale feasible `z`. -/
theorem IsFullFeasible.abs_fullInvCost_le {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullFeasible P z) :
    |fullInvCost P z| ≤ ∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0 :=
  hz.isFullLPRelaxFeasible.abs_fullInvCost_le

private theorem tendsto_one_div_nat_mul_const_zero (C : ℝ) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * C) atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).congr fun _ ↦ by
    rw [one_div, div_eq_mul_inv, mul_comm]

/-- Amortized investment cost vanishes as `T → ∞` whenever `|fullInvCost|` is bounded in `T`. -/
theorem tendsto_invCost_div_horizon_zero_of_bounded {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T}
    (hBdd : ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T) (z T)| ≤ C) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hBdd
  have hPos := tendsto_one_div_nat_mul_const_zero C
  have hNeg := hPos.neg; simp only [neg_zero] at hNeg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNeg hPos
    (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun T ↦ ?_) <;>
    have hNonneg : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  · nlinarith [(abs_le.mp (hC T)).1]
  · nlinarith [(abs_le.mp (hC T)).2]
end PerPeriodObjectives

section AmortizationCorollaries
variable {G N : ℕ}

/-- Amortized investment cost vanishes for fixed `cInv` and fixed capacities `(xP, xS)`. -/
theorem tendsto_invCost_div_horizon_zero_of_const {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} (xP : Fin G → ℝ) (xS : Fin N → ℝ)
    (cInv : Fin (G + N) → ℝ) (hc : ∀ T : ℕ, (P T).cInv = cInv)
    (hx : ∀ T : ℕ, (z T).xP = xP ∧ (z T).xS = xS) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0) := by
  have hFun : (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) =
      fun T : ℕ ↦ (1 / (T : ℝ)) * dotProduct cInv (concatCap xP xS) := by
    funext T; rw [fullInvCost_apply, hc T, FullDecision.x_def, (hx T).1, (hx T).2]
  rw [hFun]; exact tendsto_one_div_nat_mul_const_zero _

/-- Amortized investment cost vanishes automatically for `IsFullLPRelaxFeasible` sequences with
horizon-independent `cInv` and `xUpper`. -/
theorem tendsto_invCost_div_horizon_zero_of_isFullLPRelaxFeasible
    {P : ∀ T : ℕ, GEPProgram G N T} {z : ∀ T : ℕ, FullDecision G N T}
    (cInv xUpper : Fin (G + N) → ℝ) (hc : ∀ T : ℕ, (P T).cInv = cInv)
    (hu : ∀ T : ℕ, (P T).xUpper = xUpper) (hz : ∀ T : ℕ, IsFullLPRelaxFeasible (P T) (z T)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0) :=
  tendsto_invCost_div_horizon_zero_of_bounded ⟨∑ i : Fin (G + N), |cInv i| * max (xUpper i) 0,
    fun T ↦ by simpa [hc T, hu T] using (hz T).abs_fullInvCost_le⟩

/-- Amortized investment cost vanishes automatically for `IsFullFeasible` sequences with
horizon-independent `cInv` and `xUpper`. -/
theorem tendsto_invCost_div_horizon_zero_of_isFullFeasible
    {P : ∀ T : ℕ, GEPProgram G N T} {z : ∀ T : ℕ, FullDecision G N T}
    (cInv xUpper : Fin (G + N) → ℝ) (hc : ∀ T : ℕ, (P T).cInv = cInv)
    (hu : ∀ T : ℕ, (P T).xUpper = xUpper) (hz : ∀ T : ℕ, IsFullFeasible (P T) (z T)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0) :=
  tendsto_invCost_div_horizon_zero_of_isFullLPRelaxFeasible cInv xUpper hc hu
    fun T ↦ (hz T).isFullLPRelaxFeasible
end AmortizationCorollaries

/-! ### Pathwise Cesàro and SLLN infinite-horizon operational limits -/

section DeterministicInfiniteHorizon
variable {G N R : ℕ}

/-- Single-period deterministic MILP operational cost at index `t : ℕ`. -/
def periodOpCost (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ) (t : ℕ) :
    ℝ := dotProduct cP (p t) * delta + cNs * dNs t
lemma periodOpCost_def (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (t : ℕ) : periodOpCost cP delta cNs p dNs t = dotProduct cP (p t) * delta + cNs * dNs t := rfl
@[simp, grind =] lemma periodOpCost_apply (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Fin G → ℝ)
    (dNs : ℕ → ℝ) (t : ℕ) :
    periodOpCost cP delta cNs p dNs t = dotProduct cP (p t) * delta + cNs * dNs t := rfl

/-- Single-period deterministic quadratic penalty at index `t : ℕ`. -/
noncomputable def periodQuadPenalty (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ) (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ)
    (t : ℕ) : ℝ :=
  ‖(WithLp.toLp 2 (A.mulVec (opVec (p t) (dNs t) (s t) (pC t) (pD t)) - zRef t) :
    EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma periodQuadPenalty_def (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Fin G → ℝ)
    (dNs : ℕ → ℝ) (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) (t : ℕ) :
    periodQuadPenalty A p dNs s pC pD zRef t =
      ‖(WithLp.toLp 2 (A.mulVec (opVec (p t) (dNs t) (s t) (pC t) (pD t)) - zRef t) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma periodQuadPenalty_apply (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ) (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) (t : ℕ) :
    periodQuadPenalty A p dNs s pC pD zRef t =
      ‖(WithLp.toLp 2 (A.mulVec (opVec (p t) (dNs t) (s t) (pC t) (pD t)) - zRef t) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

/-- Single-period deterministic MIQP operational cost plus quadratic penalty. -/
noncomputable def periodMIQPCost (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) (t : ℕ) : ℝ :=
  periodOpCost cP delta cNs p dNs t + periodQuadPenalty A p dNs s pC pD zRef t
lemma periodMIQPCost_def (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) (t : ℕ) :
    periodMIQPCost cP delta cNs A p dNs s pC pD zRef t =
      periodOpCost cP delta cNs p dNs t + periodQuadPenalty A p dNs s pC pD zRef t := rfl
@[simp, grind =] lemma periodMIQPCost_apply (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) (t : ℕ) :
    periodMIQPCost cP delta cNs A p dNs s pC pD zRef t =
      periodOpCost cP delta cNs p dNs t + periodQuadPenalty A p dNs s pC pD zRef t := rfl

/-- Rewriting `(1 / T) * fullOpCost P z` as the Cesàro average over `Finset.range T`. -/
theorem one_div_mul_fullOpCost_eq_avg_range {T : ℕ} (P : GEPProgram G N T) (z : FullDecision G N T)
    (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (hParam : P.cP = cP ∧ P.delta = delta ∧ P.cNs = cNs)
    (hRestrict : ∀ t : Fin T, z.p t = p t.1 ∧ z.dNs t = dNs t.1) :
    (1 / (T : ℝ)) * fullOpCost P z =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, periodOpCost cP delta cNs p dNs t := by
  rw [fullOpCost_apply, smul_eq_mul, one_div]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ periodOpCost cP delta cNs p dNs t) T]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [periodOpCost_apply, hParam.1, hParam.2.1, hParam.2.2, (hRestrict t).1, (hRestrict t).2]

/-- Rewriting `(1 / T) * fullQuadPenalty` as the Cesàro average over `Finset.range T`. -/
theorem one_div_mul_fullQuadPenalty_eq_avg_range {T : ℕ}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (z : FullDecision G N T) (p : ℕ → Fin G → ℝ)
    (dNs : ℕ → ℝ) (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ)
    (hRestrict : ∀ t : Fin T, z.p t = p t.1 ∧ z.dNs t = dNs t.1 ∧
      z.s t.castSucc = s t.1 ∧ z.pC t = pC t.1 ∧ z.pD t = pD t.1) :
    (1 / (T : ℝ)) * fullQuadPenalty A (fun t ↦ zRef t.1) z =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, periodQuadPenalty A p dNs s pC pD zRef t := by
  rw [fullQuadPenalty_apply, smul_eq_mul, one_div]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ periodQuadPenalty A p dNs s pC pD zRef t) T]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  obtain ⟨hp, hd, hs, hpc, hpd⟩ := hRestrict t
  rw [periodQuadPenalty_apply, FullDecision.zOp_def, hp, hd, hs, hpc, hpd]

/-- Convergence of `perPeriodMILPObj` from vanishing amortized investment cost and convergent
per-period operational cost. -/
theorem tendsto_perPeriodMILPObj_of_inv_of_op {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} {L : ℝ}
    (hInv : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0))
    (hOp : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullOpCost (P T) (z T)) atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ perPeriodMILPObj (P T) (z T)) atTop (𝓝 L) := by
  have hAdd := hInv.add hOp; rw [zero_add] at hAdd
  exact hAdd.congr fun T ↦ (perPeriodMILPObj_eq_inv_add_op (P T) (z T)).symm

/-- Convergence of `perPeriodMIQPObj` from vanishing amortized investment cost and convergent
per-period operational plus quadratic-penalty cost. -/
theorem tendsto_perPeriodMIQPObj_of_inv_of_op_quad {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : ∀ T : ℕ, Fin T → Fin R → ℝ) {L : ℝ}
    (hInv : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0))
    (hOpQuad : Tendsto (fun T : ℕ ↦
      (1 / (T : ℝ)) * fullOpCost (P T) (z T) + (1 / (T : ℝ)) * fullQuadPenalty A (zRef T) (z T))
      atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ perPeriodMIQPObj (P T) A (zRef T) (z T)) atTop (𝓝 L) := by
  have hAdd := hInv.add hOpQuad; rw [zero_add] at hAdd
  exact hAdd.congr fun T ↦ (perPeriodMIQPObj_eq_inv_add_op_add_quad (P T) A (zRef T) (z T)).symm

/-- Pathwise Cesàro limit theorem for `perPeriodMILPObj` (no independence assumption needed). -/
theorem tendsto_perPeriodMILPObj_of_cesaro {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Fin G → ℝ)
    (dNs : ℕ → ℝ) {L : ℝ}
    (hInv : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0))
    (hParam : ∀ T : ℕ, (P T).cP = cP ∧ (P T).delta = delta ∧ (P T).cNs = cNs)
    (hRestrict : ∀ (T : ℕ) (t : Fin T), (z T).p t = p t.1 ∧ (z T).dNs t = dNs t.1)
    (hCesaro : Tendsto (fun T : ℕ ↦
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, periodOpCost cP delta cNs p dNs t) atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ perPeriodMILPObj (P T) (z T)) atTop (𝓝 L) :=
  tendsto_perPeriodMILPObj_of_inv_of_op hInv <| hCesaro.congr fun T ↦
    (one_div_mul_fullOpCost_eq_avg_range (P T) (z T) cP delta cNs p dNs
      (hParam T) (hRestrict T)).symm

/-- Pathwise Cesàro limit theorem for `perPeriodMIQPObj`. -/
theorem tendsto_perPeriodMIQPObj_of_cesaro {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Fin G → ℝ) (dNs : ℕ → ℝ)
    (s pC pD : ℕ → Fin N → ℝ) (zRef : ℕ → Fin R → ℝ) {L : ℝ}
    (hInv : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * fullInvCost (P T) (z T)) atTop (𝓝 0))
    (hParam : ∀ T : ℕ, (P T).cP = cP ∧ (P T).delta = delta ∧ (P T).cNs = cNs)
    (hRestrict : ∀ (T : ℕ) (t : Fin T), (z T).p t = p t.1 ∧ (z T).dNs t = dNs t.1 ∧
      (z T).s t.castSucc = s t.1 ∧ (z T).pC t = pC t.1 ∧ (z T).pD t = pD t.1)
    (hCesaro : Tendsto (fun T : ℕ ↦
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, periodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ perPeriodMIQPObj (P T) A (fun t ↦ zRef t.1) (z T)) atTop (𝓝 L) := by
  refine tendsto_perPeriodMIQPObj_of_inv_of_op_quad A (fun _ t ↦ zRef t.1) hInv
    (hCesaro.congr fun T ↦ ?_)
  have hOp := one_div_mul_fullOpCost_eq_avg_range (P T) (z T) cP delta cNs p dNs (hParam T)
    fun t ↦ ⟨(hRestrict T t).1, (hRestrict T t).2.1⟩
  have hQuad := one_div_mul_fullQuadPenalty_eq_avg_range A (z T) p dNs s pC pD zRef (hRestrict T)
  rw [hOp, hQuad, ← smul_add, ← Finset.sum_add_distrib]; rfl

/-- Asymptotic sandwich inequality for any convergent per-period MILP sequence. -/
theorem cesaro_bounds_sandwich_milp {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T} {lbSeq ubSeq : ℕ → ℝ} {L lbInf ubInf : ℝ}
    (hObj : Tendsto (fun T : ℕ ↦ perPeriodMILPObj (P T) (z T)) atTop (𝓝 L))
    (hBound : ∀ᶠ T in atTop, lbSeq T ≤ perPeriodMILPObj (P T) (z T) ∧
      perPeriodMILPObj (P T) (z T) ≤ ubSeq T)
    (hLB : Tendsto lbSeq atTop (𝓝 lbInf)) (hUB : Tendsto ubSeq atTop (𝓝 ubInf)) :
    lbInf ≤ L ∧ L ≤ ubInf :=
  ⟨le_of_tendsto_of_tendsto hLB hObj (hBound.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hObj hUB (hBound.mono fun _ h ↦ h.2)⟩

/-- Asymptotic sandwich inequality for any convergent per-period MIQP sequence. -/
theorem cesaro_bounds_sandwich_miqp {P : ∀ T : ℕ, GEPProgram G N T}
    {z : ∀ T : ℕ, FullDecision G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : ∀ T : ℕ, Fin T → Fin R → ℝ)
    {lbSeq ubSeq : ℕ → ℝ} {L lbInf ubInf : ℝ}
    (hObj : Tendsto (fun T : ℕ ↦ perPeriodMIQPObj (P T) A (zRef T) (z T)) atTop (𝓝 L))
    (hBound : ∀ᶠ T in atTop, lbSeq T ≤ perPeriodMIQPObj (P T) A (zRef T) (z T) ∧
      perPeriodMIQPObj (P T) A (zRef T) (z T) ≤ ubSeq T)
    (hLB : Tendsto lbSeq atTop (𝓝 lbInf)) (hUB : Tendsto ubSeq atTop (𝓝 ubInf)) :
    lbInf ≤ L ∧ L ≤ ubInf :=
  ⟨le_of_tendsto_of_tendsto hLB hObj (hBound.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hObj hUB (hBound.mono fun _ h ↦ h.2)⟩
end DeterministicInfiniteHorizon

section StochasticInfiniteHorizon
variable {G N R : ℕ} {Ω : Type*}

/-- Single-period stochastic MILP operational cost process. -/
def stochPeriodOpCost (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ)
    (dNs : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := dotProduct cP (p t ω) * delta + cNs * dNs t ω
lemma stochPeriodOpCost_def (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ)
    (dNs : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodOpCost cP delta cNs p dNs t ω = dotProduct cP (p t ω) * delta + cNs * dNs t ω := rfl
@[simp, grind =] lemma stochPeriodOpCost_apply (cP : Fin G → ℝ) (delta cNs : ℝ)
    (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodOpCost cP delta cNs p dNs t ω = dotProduct cP (p t ω) * delta + cNs * dNs t ω := rfl

/-- Single-period stochastic quadratic regularization penalty process. -/
noncomputable def stochPeriodQuadPenalty (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (s pC pD : ℕ → Ω → Fin N → ℝ)
    (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ‖(WithLp.toLp 2 (A.mulVec (opVec (p t ω) (dNs t ω) (s t ω) (pC t ω) (pD t ω)) - zRef t ω) :
    EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma stochPeriodQuadPenalty_def (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (s pC pD : ℕ → Ω → Fin N → ℝ)
    (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodQuadPenalty A p dNs s pC pD zRef t ω =
      ‖(WithLp.toLp 2 (A.mulVec (opVec (p t ω) (dNs t ω) (s t ω) (pC t ω) (pD t ω)) -
        zRef t ω) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma stochPeriodQuadPenalty_apply (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (s pC pD : ℕ → Ω → Fin N → ℝ)
    (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodQuadPenalty A p dNs s pC pD zRef t ω =
      ‖(WithLp.toLp 2 (A.mulVec (opVec (p t ω) (dNs t ω) (s t ω) (pC t ω) (pD t ω)) -
        zRef t ω) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

/-- Single-period stochastic MIQP operational cost plus quadratic penalty process. -/
noncomputable def stochPeriodMIQPCost (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  stochPeriodOpCost cP delta cNs p dNs t ω + stochPeriodQuadPenalty A p dNs s pC pD zRef t ω
lemma stochPeriodMIQPCost_def (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t ω = stochPeriodOpCost cP delta cNs
      p dNs t ω + stochPeriodQuadPenalty A p dNs s pC pD zRef t ω := rfl
@[simp, grind =] lemma stochPeriodMIQPCost_apply (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ) (t : ℕ) (ω : Ω) :
    stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t ω = stochPeriodOpCost cP delta cNs
      p dNs t ω + stochPeriodQuadPenalty A p dNs s pC pD zRef t ω := rfl

/-- Almost-sure convergence of `perPeriodMILPObj` via `ProbabilityTheory.strong_law_ae`. -/
theorem tendsto_perPeriodMILPObj_ae [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T) (cP : Fin G → ℝ)
    (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (z T ω)| ≤ C)
    (hInt : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodOpCost cP delta cNs p dNs))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodOpCost cP delta cNs p dNs t)
      (stochPeriodOpCost cP delta cNs p dNs 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ perPeriodMILPObj (P T ω) (z T ω)) atTop
      (𝓝 (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ)) := by
  have hSLLN := ProbabilityTheory.strong_law_ae
    (stochPeriodOpCost cP delta cNs p dNs) hInt hIndep hIdent
  filter_upwards [hInvBound, hSLLN] with ω hInv hCes
  refine tendsto_perPeriodMILPObj_of_cesaro cP delta cNs (fun t ↦ p t ω) (fun t ↦ dNs t ω)
    (tendsto_invCost_div_horizon_zero_of_bounded hInv) (fun T ↦ hParam T ω)
    (fun T t ↦ hRestrict T ω t) ?_
  simpa [stochPeriodOpCost_apply, periodOpCost_apply] using hCes

/-- Almost-sure convergence of `perPeriodMILPObj` for `IsFullFeasible` decisions with
deterministic `cInv` and `xUpper`. -/
theorem tendsto_perPeriodMILPObj_ae_of_isFullFeasible [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T)
    (cInv xUpper : Fin (G + N) → ℝ) (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ)
    (dNs : ℕ → Ω → ℝ) (hInvParam : ∀ T ω, (P T ω).cInv = cInv ∧ (P T ω).xUpper = xUpper)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hFeas : ∀ T ω, IsFullFeasible (P T ω) (z T ω))
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω)
    (hInt : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodOpCost cP delta cNs p dNs))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodOpCost cP delta cNs p dNs t)
      (stochPeriodOpCost cP delta cNs p dNs 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ perPeriodMILPObj (P T ω) (z T ω)) atTop
      (𝓝 (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ)) :=
  tendsto_perPeriodMILPObj_ae P z cP delta cNs p dNs hParam hRestrict
    (Eventually.of_forall fun ω ↦ ⟨∑ i : Fin (G + N), |cInv i| * max (xUpper i) 0,
      fun T ↦ by simpa [(hInvParam T ω).1, (hInvParam T ω).2] using (hFeas T ω).abs_fullInvCost_le⟩)
    hInt hIndep hIdent

/-- Almost-sure convergence of `perPeriodMIQPObj` via `ProbabilityTheory.strong_law_ae`. -/
theorem tendsto_perPeriodMIQPObj_ae [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T) (cP : Fin G → ℝ)
    (delta cNs : ℝ) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ)
    (dNs : ℕ → Ω → ℝ) (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω ∧
      (z T ω).s t.castSucc = s t.1 ω ∧ (z T ω).pC t = pC t.1 ω ∧ (z T ω).pD t = pD t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (z T ω)| ≤ C)
    (hInt : Integrable (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (z T ω))
      atTop (𝓝 (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ)) := by
  have hSLLN := ProbabilityTheory.strong_law_ae
    (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef) hInt hIndep hIdent
  filter_upwards [hInvBound, hSLLN] with ω hInv hCes
  refine tendsto_perPeriodMIQPObj_of_cesaro cP delta cNs A (fun t ↦ p t ω) (fun t ↦ dNs t ω)
    (fun t ↦ s t ω) (fun t ↦ pC t ω) (fun t ↦ pD t ω) (fun t ↦ zRef t ω)
    (tendsto_invCost_div_horizon_zero_of_bounded hInv) (fun T ↦ hParam T ω)
    (fun T t ↦ hRestrict T ω t) ?_
  simpa [stochPeriodMIQPCost_apply, stochPeriodOpCost_apply, stochPeriodQuadPenalty_apply,
    periodMIQPCost_apply, periodOpCost_apply, periodQuadPenalty_apply] using hCes

/-- Split-expectation version of `tendsto_perPeriodMIQPObj_ae` for `IsFullFeasible` decisions
with deterministic `cInv` and `xUpper`. -/
theorem tendsto_perPeriodMIQPObj_ae_of_isFullFeasible [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T)
    (cInv xUpper : Fin (G + N) → ℝ) (cP : Fin G → ℝ) (delta cNs : ℝ)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ)
    (hInvParam : ∀ T ω, (P T ω).cInv = cInv ∧ (P T ω).xUpper = xUpper)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hFeas : ∀ T ω, IsFullFeasible (P T ω) (z T ω))
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω ∧
      (z T ω).s t.castSucc = s t.1 ω ∧ (z T ω).pC t = pC t.1 ω ∧ (z T ω).pD t = pD t.1 ω)
    (hIntOp : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIntQuad : Integrable (stochPeriodQuadPenalty A p dNs s pC pD zRef 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (z T ω))
      atTop (𝓝 ((∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) +
        (∫ ω', stochPeriodQuadPenalty A p dNs s pC pD zRef 0 ω' ∂μ))) := by
  rw [← integral_add hIntOp hIntQuad]
  exact tendsto_perPeriodMIQPObj_ae P z cP delta cNs A p dNs s pC pD zRef hParam hRestrict
    (Eventually.of_forall fun ω ↦ ⟨∑ i : Fin (G + N), |cInv i| * max (xUpper i) 0,
      fun T ↦ by simpa [(hInvParam T ω).1, (hInvParam T ω).2] using (hFeas T ω).abs_fullInvCost_le⟩)
    (hIntOp.add hIntQuad) hIndep hIdent

/-- Almost-sure asymptotic sandwich inequality for MILP per-period bounds under SLLN. -/
theorem long_term_operational_bounds_milp_ae [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T) (cP : Fin G → ℝ)
    (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (lbSeq ubSeq : ℕ → Ω → ℝ)
    (lbInf ubInf : Ω → ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (z T ω)| ≤ C)
    (hInt : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodOpCost cP delta cNs p dNs))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodOpCost cP delta cNs p dNs t)
      (stochPeriodOpCost cP delta cNs p dNs 0) μ μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop, lbSeq T ω ≤ perPeriodMILPObj (P T ω) (z T ω) ∧
      perPeriodMILPObj (P T ω) (z T ω) ≤ ubSeq T ω)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ lbSeq T ω) atTop (𝓝 (lbInf ω)))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ ubSeq T ω) atTop (𝓝 (ubInf ω))) :
    ∀ᵐ ω ∂μ, lbInf ω ≤ (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ≤ ubInf ω := by
  have hObj := tendsto_perPeriodMILPObj_ae P z cP delta cNs p dNs hParam hRestrict hInvBound
    hInt hIndep hIdent
  filter_upwards [hObj, hBound, hLB, hUB] with ω hωObj hωBound hωLB hωUB
  exact cesaro_bounds_sandwich_milp hωObj hωBound hωLB hωUB

/-- Deterministic asymptotic sandwich inequality for MILP infinite-horizon bounds under
`[NeZero μ]` and Etemadi's SLLN. -/
theorem long_term_operational_bounds_milp [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T) (cP : Fin G → ℝ)
    (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (lbSeq ubSeq : ℕ → Ω → ℝ)
    (lbInf ubInf : ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (z T ω)| ≤ C)
    (hInt : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodOpCost cP delta cNs p dNs))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodOpCost cP delta cNs p dNs t)
      (stochPeriodOpCost cP delta cNs p dNs 0) μ μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop, lbSeq T ω ≤ perPeriodMILPObj (P T ω) (z T ω) ∧
      perPeriodMILPObj (P T ω) (z T ω) ≤ ubSeq T ω)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ lbSeq T ω) atTop (𝓝 lbInf))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ ubSeq T ω) atTop (𝓝 ubInf)) :
    lbInf ≤ (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ≤ ubInf :=
  (long_term_operational_bounds_milp_ae P z cP delta cNs p dNs lbSeq ubSeq
    (fun _ ↦ lbInf) (fun _ ↦ ubInf) hParam hRestrict hInvBound hInt hIndep hIdent hBound
    hLB hUB).exists.elim fun _ hω ↦ hω

/-- Deterministic asymptotic sandwich inequality for MIQP infinite-horizon bounds under
`[NeZero μ]` and Etemadi's SLLN. -/
theorem long_term_operational_bounds_miqp [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (z : ∀ T : ℕ, Ω → FullDecision G N T) (cP : Fin G → ℝ)
    (delta cNs : ℝ) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (p : ℕ → Ω → Fin G → ℝ)
    (dNs : ℕ → Ω → ℝ) (s pC pD : ℕ → Ω → Fin N → ℝ) (zRef : ℕ → Ω → Fin R → ℝ)
    (lbSeq ubSeq : ℕ → Ω → ℝ) (lbInf ubInf : ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (z T ω).p t = p t.1 ω ∧ (z T ω).dNs t = dNs t.1 ω ∧
      (z T ω).s t.castSucc = s t.1 ω ∧ (z T ω).pC t = pC t.1 ω ∧ (z T ω).pD t = pD t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (z T ω)| ≤ C)
    (hInt : Integrable (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop,
      lbSeq T ω ≤ perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (z T ω) ∧
        perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (z T ω) ≤ ubSeq T ω)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ lbSeq T ω) atTop (𝓝 lbInf))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ ubSeq T ω) atTop (𝓝 ubInf)) :
    lbInf ≤ (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ≤ ubInf := by
  have hObj := tendsto_perPeriodMIQPObj_ae P z cP delta cNs A p dNs s pC pD zRef hParam hRestrict
    hInvBound hInt hIndep hIdent
  exact ((hObj.and (hBound.and (hLB.and hUB))).mono fun ω ⟨hωObj, hωBound, hωLB, hωUB⟩ ↦
    cesaro_bounds_sandwich_miqp A (fun _ t ↦ zRef t.1 ω) hωObj hωBound hωLB hωUB).exists.elim
      fun _ hω ↦ hω

/-- Proposition 2 (MILP) wired directly to the iterative TSA loop `tsaRun`: normalized per-period
bounds `(1 / T) * (run m).lb` and `(1 / T) * (run m).ub` converge to `[J^{LB∞}, J^{UB∞}]`
bracketing the expected per-period MILP operational cost. -/
theorem long_term_operational_bounds_milp_tsaRun [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (zStar : ∀ T : ℕ, Ω → FullDecision G N T)
    (K0 rho mIter : ℕ → Ω → ℕ)
    (clusters : ∀ (T : ℕ) (ω : Ω) (i : ℕ), Fin (K0 T ω + i * rho T ω) → Finset (Fin T))
    (hC : ∀ᶠ T in atTop, ∀ ω i, IsChronologicalClustering (clusters T ω i))
    (zHat : ∀ (T : ℕ) (ω : Ω) (i : ℕ), AggDecision G N (K0 T ω + i * rho T ω))
    (hzHat : ∀ᶠ T in atTop, ∀ ω i, zHat T ω i ∈ aggFeasibleSet (P T ω) (clusters T ω i))
    (hMinAgg : ∀ᶠ T in atTop, ∀ ω i, IsMinOn (aggMILPObj (P T ω) (clusters T ω i))
      (aggFeasibleSet (P T ω) (clusters T ω i)) (zHat T ω i))
    (zCand : ∀ T : ℕ, Ω → ℕ → FullDecision G N T)
    (hzSub : ∀ᶠ T in atTop, ∀ ω i,
      zCand T ω i ∈ fullFixedBinaryFeasibleSet (P T ω) (zHat T ω i).b)
    (hzStar : ∀ᶠ T in atTop, ∀ ω, zStar T ω ∈ fullFeasibleSet (P T ω))
    (hMinFull : ∀ᶠ T in atTop, ∀ ω,
      IsMinOn (fullMILPObj (P T ω)) (fullFeasibleSet (P T ω)) (zStar T ω))
    (hmPos : ∀ᶠ T in atTop, ∀ ω, 0 < mIter T ω)
    (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ) (lbInf ubInf : ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (zStar T ω).p t = p t.1 ω ∧ (zStar T ω).dNs t = dNs t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (zStar T ω)| ≤ C)
    (hInt : Integrable (stochPeriodOpCost cP delta cNs p dNs 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodOpCost cP delta cNs p dNs))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodOpCost cP delta cNs p dNs t)
      (stochPeriodOpCost cP delta cNs p dNs 0) μ μ)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun (fullMILPObj (P T ω))
      (K0 T ω) (rho T ω) (fun i ↦ aggMILPObj (P T ω) (clusters T ω i) (zHat T ω i))
      (zCand T ω) (mIter T ω)).lb) atTop (𝓝 lbInf))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun (fullMILPObj (P T ω))
      (K0 T ω) (rho T ω) (fun i ↦ aggMILPObj (P T ω) (clusters T ω i) (zHat T ω i))
      (zCand T ω) (mIter T ω)).ub) atTop (𝓝 ubInf)) :
    lbInf ≤ (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodOpCost cP delta cNs p dNs 0 ω' ∂μ) ≤ ubInf := by
  let lbSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun (fullMILPObj (P T ω))
    (K0 T ω) (rho T ω) (fun i ↦ aggMILPObj (P T ω) (clusters T ω i) (zHat T ω i))
    (zCand T ω) (mIter T ω)).lb
  let ubSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun (fullMILPObj (P T ω))
    (K0 T ω) (rho T ω) (fun i ↦ aggMILPObj (P T ω) (clusters T ω i) (zHat T ω i))
    (zCand T ω) (mIter T ω)).ub
  have hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop,
      lbSeq T ω ≤ perPeriodMILPObj (P T ω) (zStar T ω) ∧
        perPeriodMILPObj (P T ω) (zStar T ω) ≤ ubSeq T ω := by
    filter_upwards with ω
    filter_upwards [hC, hzHat, hMinAgg, hzSub, hzStar, hMinFull, hmPos]
      with T hCT hzHT hMAT hzST hZ hM hm
    obtain ⟨_, _, _, _, hL, hU, _⟩ := tsaRun_milp_sound (K0 T ω) (rho T ω) (clusters T ω)
      (hCT ω) (zHat T ω) (hzHT ω) (hMAT ω) (zCand T ω) (hzST ω) (hZ ω) (hM ω)
      (mIter T ω) (hm ω)
    have hPos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    exact ⟨mul_le_mul_of_nonneg_left hL hPos, mul_le_mul_of_nonneg_left hU hPos⟩
  exact long_term_operational_bounds_milp P zStar cP delta cNs p dNs lbSeq ubSeq lbInf ubInf
    hParam hRestrict hInvBound hInt hIndep hIdent hBound hLB hUB

/-- Proposition 2 (literal initial-state MIQP under `IsStateIndependentMatrix A`) wired directly
to `tsaRun`. -/
theorem long_term_operational_bounds_miqp_tsaRun [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    (P : ∀ T : ℕ, Ω → GEPProgram G N T) (zBarStar : ∀ T : ℕ, Ω → FullDecision G N T)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : ℕ → Ω → Fin R → ℝ) (K0 rho mIter : ℕ → Ω → ℕ)
    (clusters : ∀ (T : ℕ) (ω : Ω) (i : ℕ), Fin (K0 T ω + i * rho T ω) → Finset (Fin T))
    (hC : ∀ᶠ T in atTop, ∀ ω i, IsChronologicalClustering (clusters T ω i))
    (zHat : ∀ (T : ℕ) (ω : Ω) (i : ℕ), AggDecision G N (K0 T ω + i * rho T ω))
    (hzHat : ∀ᶠ T in atTop, ∀ ω i, zHat T ω i ∈ aggFeasibleSet (P T ω) (clusters T ω i))
    (hMinAgg : ∀ᶠ T in atTop, ∀ ω i,
      IsMinOn (aggMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω))
        (aggFeasibleSet (P T ω) (clusters T ω i)) (zHat T ω i))
    (zCand : ∀ T : ℕ, Ω → ℕ → FullDecision G N T)
    (hzSub : ∀ᶠ T in atTop, ∀ ω i,
      zCand T ω i ∈ fullFixedBinaryFeasibleSet (P T ω) (zHat T ω i).b)
    (hzStar : ∀ᶠ T in atTop, ∀ ω, zBarStar T ω ∈ fullFeasibleSet (P T ω))
    (hMinFull : ∀ᶠ T in atTop, ∀ ω, IsMinOn (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω))
      (fullFeasibleSet (P T ω)) (zBarStar T ω))
    (hmPos : ∀ᶠ T in atTop, ∀ ω, 0 < mIter T ω)
    (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (lbInf ubInf : ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (zBarStar T ω).p t = p t.1 ω ∧
      (zBarStar T ω).dNs t = dNs t.1 ω ∧ (zBarStar T ω).s t.castSucc = s t.1 ω ∧
      (zBarStar T ω).pC t = pC t.1 ω ∧ (zBarStar T ω).pD t = pD t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (zBarStar T ω)| ≤ C)
    (hInt : Integrable (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ μ)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun
      (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
      (fun i ↦ aggMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (zHat T ω i))
      (zCand T ω) (mIter T ω)).lb) atTop (𝓝 lbInf))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun
      (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
      (fun i ↦ aggMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (zHat T ω i))
      (zCand T ω) (mIter T ω)).ub) atTop (𝓝 ubInf)) :
    lbInf ≤ (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ≤ ubInf := by
  let lbSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun
    (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
    (fun i ↦ aggMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (zHat T ω i))
    (zCand T ω) (mIter T ω)).lb
  let ubSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun
    (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
    (fun i ↦ aggMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (zHat T ω i))
    (zCand T ω) (mIter T ω)).ub
  have hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop,
      lbSeq T ω ≤ perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (zBarStar T ω) ∧
        perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (zBarStar T ω) ≤ ubSeq T ω := by
    filter_upwards with ω
    filter_upwards [hC, hzHat, hMinAgg, hzSub, hzStar, hMinFull, hmPos]
      with T hCT hzHT hMAT hzST hZ hM hm
    obtain ⟨_, _, _, _, hL, hU, _⟩ := tsaRun_miqp_sound hA (fun t ↦ zRef t.1 ω) (K0 T ω)
      (rho T ω) (clusters T ω) (hCT ω) (zHat T ω) (hzHT ω) (hMAT ω) (zCand T ω)
      (hzST ω) (hZ ω) (hM ω) (mIter T ω) (hm ω)
    have hPos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    exact ⟨mul_le_mul_of_nonneg_left hL hPos, mul_le_mul_of_nonneg_left hU hPos⟩
  exact long_term_operational_bounds_miqp P zBarStar cP delta cNs A p dNs s pC pD zRef lbSeq
    ubSeq lbInf ubInf hParam hRestrict hInvBound hInt hIndep hIdent hBound hLB hUB

/-- Proposition 2 (cluster-average-state MIQP for arbitrary matrix `A`) wired directly to
`tsaRun`. -/
theorem long_term_operational_bounds_miqp_avgState_tsaRun [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] (P : ∀ T : ℕ, Ω → GEPProgram G N T) (zBarStar : ∀ T : ℕ, Ω → FullDecision G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : ℕ → Ω → Fin R → ℝ)
    (K0 rho mIter : ℕ → Ω → ℕ)
    (clusters : ∀ (T : ℕ) (ω : Ω) (i : ℕ), Fin (K0 T ω + i * rho T ω) → Finset (Fin T))
    (hC : ∀ᶠ T in atTop, ∀ ω i, IsChronologicalClustering (clusters T ω i))
    (wHat : ∀ (T : ℕ) (ω : Ω) (i : ℕ), AggAvgStateDecision G N (K0 T ω + i * rho T ω))
    (hwHat : ∀ᶠ T in atTop, ∀ ω i,
      wHat T ω i ∈ aggAvgStateFeasibleSet (P T ω) (clusters T ω i))
    (hMinAgg : ∀ᶠ T in atTop, ∀ ω i,
      IsMinOn (aggAvgStateMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω))
        (aggAvgStateFeasibleSet (P T ω) (clusters T ω i)) (wHat T ω i))
    (zCand : ∀ T : ℕ, Ω → ℕ → FullDecision G N T)
    (hzSub : ∀ᶠ T in atTop, ∀ ω i,
      zCand T ω i ∈ fullFixedBinaryFeasibleSet (P T ω) (wHat T ω i).base.b)
    (hzStar : ∀ᶠ T in atTop, ∀ ω, zBarStar T ω ∈ fullFeasibleSet (P T ω))
    (hMinFull : ∀ᶠ T in atTop, ∀ ω, IsMinOn (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω))
      (fullFeasibleSet (P T ω)) (zBarStar T ω))
    (hmPos : ∀ᶠ T in atTop, ∀ ω, 0 < mIter T ω)
    (cP : Fin G → ℝ) (delta cNs : ℝ) (p : ℕ → Ω → Fin G → ℝ) (dNs : ℕ → Ω → ℝ)
    (s pC pD : ℕ → Ω → Fin N → ℝ) (lbInf ubInf : ℝ)
    (hParam : ∀ T ω, (P T ω).cP = cP ∧ (P T ω).delta = delta ∧ (P T ω).cNs = cNs)
    (hRestrict : ∀ T ω (t : Fin T), (zBarStar T ω).p t = p t.1 ω ∧
      (zBarStar T ω).dNs t = dNs t.1 ω ∧ (zBarStar T ω).s t.castSucc = s t.1 ω ∧
      (zBarStar T ω).pC t = pC t.1 ω ∧ (zBarStar T ω).pD t = pD t.1 ω)
    (hInvBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ T : ℕ, |fullInvCost (P T ω) (zBarStar T ω)| ≤ C)
    (hInt : Integrable (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ)
    (hIndep : Pairwise ((· ⟂ᵢ[μ] ·) on stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef))
    (hIdent : ∀ t : ℕ, IdentDistrib (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef t)
      (stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0) μ μ)
    (hLB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun
      (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
      (fun i ↦ aggAvgStateMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (wHat T ω i))
      (zCand T ω) (mIter T ω)).lb) atTop (𝓝 lbInf))
    (hUB : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (tsaRun
      (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
      (fun i ↦ aggAvgStateMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (wHat T ω i))
      (zCand T ω) (mIter T ω)).ub) atTop (𝓝 ubInf)) :
    lbInf ≤ (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ∧
      (∫ ω', stochPeriodMIQPCost cP delta cNs A p dNs s pC pD zRef 0 ω' ∂μ) ≤ ubInf := by
  let lbSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun
    (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
    (fun i ↦ aggAvgStateMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (wHat T ω i))
    (zCand T ω) (mIter T ω)).lb
  let ubSeq : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * (tsaRun
    (fullMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω)) (K0 T ω) (rho T ω)
    (fun i ↦ aggAvgStateMIQPObj (P T ω) (clusters T ω i) A (fun t ↦ zRef t.1 ω) (wHat T ω i))
    (zCand T ω) (mIter T ω)).ub
  have hBound : ∀ᵐ ω ∂μ, ∀ᶠ T in atTop,
      lbSeq T ω ≤ perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (zBarStar T ω) ∧
        perPeriodMIQPObj (P T ω) A (fun t ↦ zRef t.1 ω) (zBarStar T ω) ≤ ubSeq T ω := by
    filter_upwards with ω
    filter_upwards [hC, hwHat, hMinAgg, hzSub, hzStar, hMinFull, hmPos]
      with T hCT hwHT hMAT hzST hZ hM hm
    obtain ⟨_, _, _, _, hL, hU, _⟩ := tsaRun_miqp_avgState_sound A (fun t ↦ zRef t.1 ω) (K0 T ω)
      (rho T ω) (clusters T ω) (hCT ω) (wHat T ω) (hwHT ω) (hMAT ω) (zCand T ω)
      (hzST ω) (hZ ω) (hM ω) (mIter T ω) (hm ω)
    have hPos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    exact ⟨mul_le_mul_of_nonneg_left hL hPos, mul_le_mul_of_nonneg_left hU hPos⟩
  exact long_term_operational_bounds_miqp P zBarStar cP delta cNs A p dNs s pC pD zRef lbSeq
    ubSeq lbInf ubInf hParam hRestrict hInvBound hInt hIndep hIdent hBound hLB hUB

end StochasticInfiniteHorizon

end Papers.arxiv_2510_09357
