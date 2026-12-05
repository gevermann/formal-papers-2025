module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "An Iterative Problem-Driven Scenario Reduction Framework for
   Stochastic Optimization with Conditional Value-at-Risk", arXiv:2510.15251,
   https://arxiv.org/abs/2510.15251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15251.SBSOCVaR
public import Papers.arxiv_2510_15251.VPPOffering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Problem-Driven Scenario Reduction (IPDSR), MIP Model, Aggregation, and VPP Bridge

Formalizes Sections II.D--II.F (IPDSR, MIP model, objective aggregation, Algorithm 1) and the
VPP--SBSO-CVaR bridge from Section III of Zhuang, Cheng, Qi, Almassalkhi, and Liu
(arXiv:2510.15251), all proved under standard Lean axioms.

## Main declarations

- **VPP--SBSO bridge**: `vppObjective_eq_sbsoCVaR`, `vppObjective_policy_eq_sbsoCVaR`.
- **Iterative objective & errata**: `ipdsrIterObj`, `ipdsrIterObj_eq_abs_sub`, `printedIterObjMid`,
  `printedIterObjMid_ne_abs_sub`, `printedIterObjFinal`, `printedIterObjFinal_ne_abs_sub`.
- **IPDSR MIP & errata**: `ipdsrMipObj`, `ipdsrMipObj_eq_abs_sub`, `RepairedIPDSRMIPFeasible`,
  `repairedIPDSRMIPFeasible_iff_partition`, `repairedIPDSRMIPFeasible_of_partition`,
  `ipdsrMipObj_eq_abs_sub_of_repaired`, `PrintedIPDSRMIPFeasible`,
  `printedIPDSRMIPFeasible_infeasible_witness`, `printedIPDSRMIPFeasible_rejects_k_lt_n_partition`,
  `printedIPDSRMIPFeasible_tie_ambiguity`.
- **Aggregation & remapping**: `aggWeight`, `aggCost`, `isProbDist_aggWeight`,
  `agg_expectation_eq`, `sbsoCVaR_agg_le`, `abs_sbsoCVaR_sub_sbsoCVaR_agg_le`,
  `agg_strict_drop_example`, `remapCluster`, `isScenarioPartition_remapCluster`,
  `reducedWeight_remapCluster_eq`.
- **Algorithm 1 & witness**: `IPDSRIterate`, `IsIPDSRTrajectory`,
  `ipdsr_best_minimizes_optimalityGap`, `exists_ipdsr_fin4_witness`.

## Source correspondence & errata

Corresponds to compiled sections of `pscc2026.tex`: Section II.D.2
(`\eqref{eq:Iter_obj}`, `\eqref{eq:mip}`), Section II.E (objective aggregation, Eq. (6)),
Section II.F, and Section III (`\eqref{problem}`). Source discrepancies formalized:
- **Eq. `\eqref{eq:Iter_obj}`**: the intermediate step squares `\gamma_i` inside both
  `(1 - \alpha)^{-1}` tail sums (`printedIterObjMid_ne_abs_sub`), and the final line omits outer
  parentheses so `\lambda / (1 - \alpha)` misses `-[f(z,\zeta_k)-v^{\alpha,\kappa}_\zeta]_+`
  (`printedIterObjFinal_ne_abs_sub`).
- **MIP `\eqref{eq:mip}` (5e)--(5g)**: `(5e)` defines `h_i = u_i (1 - \sum_{p \le i} n_p)`
  (`1_{j < j^*}`, not `1_{j \le j^*}`); `(5f)` uses non-strict `\le \alpha` causing tie ambiguity
  (`printedIPDSRMIPFeasible_tie_ambiguity`); `(5g)` multiplies by `(u_k - h_k)` instead of `n_k`,
  constraining all clusters `k \ge j^*` and rendering `N = K = 3` infeasible
  (`printedIPDSRMIPFeasible_infeasible_witness`) and rejecting `K < N` partitions
  (`printedIPDSRMIPFeasible_rejects_k_lt_n_partition`).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Papers.arxiv_2510_15251
/-! ### 1. VPP--SBSO-CVaR Bridge (Section III to Section II.A) -/
section VPPBridge

/-- The VPP offering objective `vppObjective p γ ξ α lam daTrade y` is an instance of the general
SBSO-CVaR objective `sbsoCVaR` over joint decision pairs `(daTrade, y)`. -/
theorem vppObjective_eq_sbsoCVaR {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α lam : ℝ) (daTrade : Fin T → ℝ)
    (y : Fin N → VPPRecourse T) : vppObjective p γ ξ α lam daTrade y =
      sbsoCVaR γ (fun (z : (Fin T → ℝ) × (Fin N → VPPRecourse T)) i ↦
        vppScenarioCost p (ξ i) z.1 (z.2 i)) α lam (daTrade, y) := by
  rw [vppObjective_apply, sbsoCVaR_apply]

/-- For any second-stage recourse policy `yOpt : (Fin T → ℝ) → VPPScenario T → VPPRecourse T`,
evaluating `vppObjective` along `yOpt daTrade (ξ i)` equals `sbsoCVaR` of the induced
scenario cost function over the first-stage decision `daTrade : Fin T → ℝ`. -/
theorem vppObjective_policy_eq_sbsoCVaR {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α lam : ℝ) (daTrade : Fin T → ℝ)
    (yOpt : (Fin T → ℝ) → VPPScenario T → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade (fun i ↦ yOpt daTrade (ξ i)) =
      sbsoCVaR γ (fun z i ↦ vppScenarioCost p (ξ i) z (yOpt z (ξ i))) α lam daTrade := by
  rw [vppObjective_apply, sbsoCVaR_apply]
end VPPBridge

/-! ### 2. Iterative Scenario-Reduction Objective and Source Discrepancies -/
section IterObj

/-- Repaired IPDSR iterative objective measuring `|F(z, ζ) - F(z, ξ)|` by summing clusterwise
differences of expected costs, VaR shifts, and `(1 - α)⁻¹`-scaled tail excesses without extra
inner weight factors. -/
noncomputable def ipdsrIterObj {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) : ℝ :=
  let vZeta : ℝ := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
  let vXi : ℝ := ProbabilityTheory.finVaR γ α (f z)
  |∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) - f z i + lam * (vZeta - vXi) +
    lam * (1 - α)⁻¹ * (max (f z (rep k) - vZeta) 0 - max (f z i - vXi) 0))|

/-- Unfolding formula for `ipdsrIterObj`. -/
lemma ipdsrIterObj_def {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    ipdsrIterObj γ C rep f α lam z =
      let vZeta := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
      let vXi := ProbabilityTheory.finVaR γ α (f z)
      |∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) - f z i + lam * (vZeta - vXi) +
        lam * (1 - α)⁻¹ * (max (f z (rep k) - vZeta) 0 - max (f z i - vXi) 0))| := rfl

/-- Evaluation formula for `ipdsrIterObj`. -/
@[simp, grind =]
lemma ipdsrIterObj_apply {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    ipdsrIterObj γ C rep f α lam z =
      |∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) - f z i +
        lam * (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k)) -
          ProbabilityTheory.finVaR γ α (f z)) +
        lam * (1 - α)⁻¹ * (max (f z (rep k) -
          ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))) 0 -
          max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0))| := rfl

private lemma sum_k_rep_cost {Ω Γ : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (F : Ω → ℝ) :
    ∑ k : Γ, ∑ i ∈ C k, γ i * F (rep k) = ∑ k : Γ, reducedWeight γ C k * F (rep k) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, reducedWeight_apply]

private lemma sum_k_rep_tail {Ω Γ : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (F : Ω → ℝ) (α lam vZeta : ℝ) :
    ∑ k : Γ, ∑ i ∈ C k, γ i * (lam * (1 - α)⁻¹ * max (F (rep k) - vZeta) 0) =
      lam * ((1 - α)⁻¹ * ∑ k : Γ, reducedWeight γ C k * max (F (rep k) - vZeta) 0) := by
  have h1 : ∑ k : Γ, ∑ i ∈ C k, γ i * (lam * (1 - α)⁻¹ * max (F (rep k) - vZeta) 0) =
      ∑ k : Γ, lam * (1 - α)⁻¹ * (reducedWeight γ C k * max (F (rep k) - vZeta) 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, reducedWeight_apply]; ring
  rw [h1, ← Finset.mul_sum, mul_assoc]

private lemma sum_i_tail {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {γ : Ω → ℝ} {C : Γ → Finset Ω} (hC : Optimization.IsScenarioPartition C)
    (F : Ω → ℝ) (α lam vXi : ℝ) :
    ∑ k : Γ, ∑ i ∈ C k, γ i * (lam * (1 - α)⁻¹ * max (F i - vXi) 0) =
      lam * ((1 - α)⁻¹ * ∑ i : Ω, γ i * max (F i - vXi) 0) := by
  rw [hC.sum_eq_sum (fun i ↦ γ i * (lam * (1 - α)⁻¹ * max (F i - vXi) 0)),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Under probability weights `γ` and scenario partition `C`, `ipdsrIterObj` coincides exactly with
`|sbsoCVaRReduced γ C rep f α lam z - sbsoCVaR γ f α lam z|`. -/
theorem ipdsrIterObj_eq_abs_sub {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    {γ : Ω → ℝ} {C : Γ → Finset Ω} (hγ : ProbabilityTheory.IsProbDist γ)
    (hC : Optimization.IsScenarioPartition C) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    ipdsrIterObj γ C rep f α lam z =
      |sbsoCVaRReduced γ C rep f α lam z - sbsoCVaR γ f α lam z| := by
  let vZeta : ℝ := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
  let vXi : ℝ := ProbabilityTheory.finVaR γ α (f z)
  have hsum_var : ∑ k : Γ, ∑ i ∈ C k, γ i * (lam * (vZeta - vXi)) = lam * (vZeta - vXi) := by
    have h1 : ∑ k : Γ, ∑ i ∈ C k, γ i * (lam * (vZeta - vXi)) =
        (∑ k : Γ, ∑ i ∈ C k, γ i) * (lam * (vZeta - vXi)) := by simp_rw [← Finset.sum_mul]
    rw [h1, hC.sum_eq_sum γ, hγ.sum_eq_one, one_mul]
  have hcongr :
      ∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) - f z i + lam * (vZeta - vXi) +
        lam * (1 - α)⁻¹ * (max (f z (rep k) - vZeta) 0 - max (f z i - vXi) 0)) =
      ∑ k : Γ, ∑ i ∈ C k,
        ((γ i * f z (rep k) + γ i * (lam * (vZeta - vXi)) +
          γ i * (lam * (1 - α)⁻¹ * max (f z (rep k) - vZeta) 0)) -
         (γ i * f z i + γ i * (lam * (1 - α)⁻¹ * max (f z i - vXi) 0))) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [ipdsrIterObj_apply, hcongr]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_k_rep_cost, hsum_var, sum_k_rep_tail, hC.sum_eq_sum (fun i ↦ γ i * f z i),
    sum_i_tail hC (f z), sbsoCVaRReduced_apply, sbsoCVaR_apply]
  change |(∑ k : Γ, reducedWeight γ C k * f z (rep k)) + lam * (vZeta - vXi) +
      lam * ((1 - α)⁻¹ * ∑ k : Γ, reducedWeight γ C k * max (f z (rep k) - vZeta) 0) -
      ((∑ i : Ω, γ i * f z i) + lam * ((1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - vXi) 0))| = _
  congr 1; ring

/-- Literal printed intermediate expression of the iterative objective (with an extra `γ i` inside
each `(1 - α)⁻¹` tail term). -/
noncomputable def printedIterObjMid {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) : ℝ :=
  let vZeta := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
  let vXi := ProbabilityTheory.finVaR γ α (f z)
  |(∑ k : Γ, ∑ i ∈ C k,
      γ i * (f z (rep k) + lam * (vZeta + (1 - α)⁻¹ * γ i * max (f z (rep k) - vZeta) 0))) -
    (∑ k : Γ, ∑ i ∈ C k,
      γ i * (f z i + lam * (vXi + (1 - α)⁻¹ * γ i * max (f z i - vXi) 0)))|

/-- Unfolding formula for `printedIterObjMid`. -/
lemma printedIterObjMid_def {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    printedIterObjMid γ C rep f α lam z =
      let vZeta := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
      let vXi := ProbabilityTheory.finVaR γ α (f z)
      |(∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) + lam *
          (vZeta + (1 - α)⁻¹ * γ i * max (f z (rep k) - vZeta) 0))) -
        (∑ k : Γ, ∑ i ∈ C k, γ i * (f z i + lam *
          (vXi + (1 - α)⁻¹ * γ i * max (f z i - vXi) 0)))| := rfl

/-- Evaluation formula for `printedIterObjMid`. -/
@[simp, grind =]
lemma printedIterObjMid_apply {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    printedIterObjMid γ C rep f α lam z =
      |(∑ k : Γ, ∑ i ∈ C k, γ i * (f z (rep k) + lam *
          (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k)) +
            (1 - α)⁻¹ * γ i * max (f z (rep k) -
              ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))) 0))) -
        (∑ k : Γ, ∑ i ∈ C k, γ i * (f z i + lam * (ProbabilityTheory.finVaR γ α (f z) +
          (1 - α)⁻¹ * γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0)))| := rfl

/-- Literal printed final expression of the iterative objective (omitting outer parentheses around
the difference of positive-part terms so `lam / (1 - α)` omits `-[f z (rep k) - vZeta]_+`). -/
noncomputable def printedIterObjFinal {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) : ℝ :=
  let vZeta := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
  let vXi := ProbabilityTheory.finVaR γ α (f z)
  |∑ k : Γ, ∑ i ∈ C k, γ i * (f z i - f z (rep k) + lam * (vXi - vZeta) +
    lam * (1 - α)⁻¹ * max (f z i - vXi) 0 - max (f z (rep k) - vZeta) 0)|

/-- Unfolding formula for `printedIterObjFinal`. -/
lemma printedIterObjFinal_def {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    printedIterObjFinal γ C rep f α lam z =
      let vZeta := ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))
      let vXi := ProbabilityTheory.finVaR γ α (f z)
      |∑ k : Γ, ∑ i ∈ C k, γ i * (f z i - f z (rep k) + lam * (vXi - vZeta) +
        lam * (1 - α)⁻¹ * max (f z i - vXi) 0 - max (f z (rep k) - vZeta) 0)| := rfl

/-- Evaluation formula for `printedIterObjFinal`. -/
@[simp, grind =]
lemma printedIterObjFinal_apply {Ω Γ Z : Type*} [Fintype Ω] [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    printedIterObjFinal γ C rep f α lam z =
      |∑ k : Γ, ∑ i ∈ C k, γ i * (f z i - f z (rep k) +
        lam * (ProbabilityTheory.finVaR γ α (f z) -
          ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))) +
        lam * (1 - α)⁻¹ * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0 -
        max (f z (rep k) -
          ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))) 0)| := rfl

private lemma isProbDist_fin3_of_pos {γ : Fin 3 → ℝ} (hpos : ∀ i, 0 < γ i)
    (hsum : γ 0 + γ 1 + γ 2 = 1) : ProbabilityTheory.IsProbDist γ :=
  ⟨fun i ↦ (hpos i).le, by rw [Fin.sum_univ_three]; exact hsum⟩

private lemma isScenarioPartition_fin3_0_12 :
    Optimization.IsScenarioPartition
      (fun k : Fin 2 ↦ if k = 0 then ({0} : Finset (Fin 3)) else {1, 2}) :=
  ⟨fun k ↦ by fin_cases k <;> simp,
   fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp at hne ⊢,
   fun i ↦ by fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨1, by simp⟩]⟩

/-- Concrete positive-weight `Fin 3, K = 2` counterexample showing that `printedIterObjMid`
differs strictly from `|sbsoCVaRReduced - sbsoCVaR|` under all standing assumptions. -/
theorem printedIterObjMid_ne_abs_sub :
    ∃ (γ : Fin 3 → ℝ) (C : Fin 2 → Finset (Fin 3)) (rep : Fin 2 → Fin 3)
      (f : Unit → Fin 3 → ℝ) (α lam : ℝ),
      ProbabilityTheory.IsProbDist γ ∧ (∀ i, 0 < γ i) ∧ Optimization.IsScenarioPartition C ∧
      StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧
      printedIterObjMid γ C rep f α lam () ≠
        |sbsoCVaRReduced γ C rep f α lam () - sbsoCVaR γ f α lam ()| := by
  let γ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
  let rep : Fin 2 → Fin 3 := ![0, 1]; let f : Unit → Fin 3 → ℝ := fun _ ↦ ![1, 4, 10]
  let α : ℝ := 1 / 2; let lam : ℝ := 1
  have hγ_pos : ∀ i : Fin 3, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin3_of_pos hγ_pos (by norm_num [γ])
  have hC := isScenarioPartition_fin3_0_12
  have hrep_mono : StrictMono rep := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep]
  have hrep_mem : ∀ k : Fin 2, rep k ∈ C k := fun k ↦ by fin_cases k <;> simp [rep, C]
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hvXi : ProbabilityTheory.finVaR γ α (f ()) = 4 := (eq_finVaR_of_isVaRIndex (val := f ())
    (idx := 1) hγ ⟨hα.1, hα.2.le⟩ (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp [f]; norm_num))
    (by rw [isVaRIndex_iff, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [γ, α])).symm
  have hw0 : reducedWeight γ C 0 = 1 / 4 := by rw [reducedWeight_apply]; simp [C, γ]
  have hw1 : reducedWeight γ C 1 = 3 / 4 := by rw [reducedWeight_apply]; simp [C, γ]; norm_num
  have hvZeta : ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f () (rep k)) = 4 :=
    (eq_finVaR_of_isVaRIndex (val := fun k ↦ f () (rep k)) (idx := 1)
      (isProbDist_reducedWeight hγ hC) ⟨hα.1, hα.2.le⟩ (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | (dsimp [rep, f]; norm_num))
      (by rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]; norm_num [α])).symm
  refine ⟨γ, C, rep, f, α, lam, hγ, hγ_pos, hC, hrep_mono, hrep_mem, hα, by norm_num [lam], ?_⟩
  rw [printedIterObjMid_apply, sbsoCVaRReduced_apply, sbsoCVaR_apply, hvZeta, hvXi]
  simp_rw [Fin.sum_univ_two, Fin.sum_univ_three, hw0, hw1, show C 0 = {0} from rfl,
    show C 1 = {1, 2} from rfl, Finset.sum_singleton]
  rw [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  norm_num [γ, rep, f, α, lam]

/-- Concrete positive-weight `Fin 3, K = 2` counterexample showing that `printedIterObjFinal`
differs strictly from `|sbsoCVaRReduced - sbsoCVaR|` under all standing assumptions. -/
theorem printedIterObjFinal_ne_abs_sub :
    ∃ (γ : Fin 3 → ℝ) (C : Fin 2 → Finset (Fin 3)) (rep : Fin 2 → Fin 3)
      (f : Unit → Fin 3 → ℝ) (α lam : ℝ),
      ProbabilityTheory.IsProbDist γ ∧ (∀ i, 0 < γ i) ∧ Optimization.IsScenarioPartition C ∧
      StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧
      printedIterObjFinal γ C rep f α lam () ≠
        |sbsoCVaRReduced γ C rep f α lam () - sbsoCVaR γ f α lam ()| := by
  let γ : Fin 3 → ℝ := ![3 / 5, 1 / 5, 1 / 5]
  let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
  let rep : Fin 2 → Fin 3 := ![0, 2]; let f : Unit → Fin 3 → ℝ := fun _ ↦ ![1, 4, 10]
  let α : ℝ := 1 / 2; let lam : ℝ := 1
  have hγ_pos : ∀ i : Fin 3, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin3_of_pos hγ_pos (by norm_num [γ])
  have hC := isScenarioPartition_fin3_0_12
  have hrep_mono : StrictMono rep := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep]
  have hrep_mem : ∀ k : Fin 2, rep k ∈ C k := fun k ↦ by fin_cases k <;> simp [rep, C]
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hvXi : ProbabilityTheory.finVaR γ α (f ()) = 1 := (eq_finVaR_of_isVaRIndex (val := f ())
    (idx := 0) hγ ⟨hα.1, hα.2.le⟩ (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp [f]; norm_num))
    (by rw [isVaRIndex_iff, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [γ, α])).symm
  have hw0 : reducedWeight γ C 0 = 3 / 5 := by rw [reducedWeight_apply]; simp [C, γ]
  have hw1 : reducedWeight γ C 1 = 2 / 5 := by rw [reducedWeight_apply]; simp [C, γ]; norm_num
  have hvZeta : ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f () (rep k)) = 1 :=
    (eq_finVaR_of_isVaRIndex (val := fun k ↦ f () (rep k)) (idx := 0)
      (isProbDist_reducedWeight hγ hC) ⟨hα.1, hα.2.le⟩ (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | (dsimp [rep, f]; norm_num))
      (by rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]; norm_num [α])).symm
  refine ⟨γ, C, rep, f, α, lam, hγ, hγ_pos, hC, hrep_mono, hrep_mem, hα, by norm_num [lam], ?_⟩
  rw [printedIterObjFinal_apply, sbsoCVaRReduced_apply, sbsoCVaR_apply, hvZeta, hvXi]
  simp_rw [Fin.sum_univ_two, Fin.sum_univ_three, hw0, hw1, show C 0 = {0} from rfl,
    show C 1 = {1, 2} from rfl, Finset.sum_singleton]
  rw [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  norm_num [γ, rep, f, α, lam]

end IterObj

/-! ### 3. IPDSR Mixed-Integer Program Formulation and Disproofs -/

section IPDSRMIP

/-- Objective function of the IPDSR mixed-integer program for assignment matrix `v` and reduced
VaR threshold `vZeta`. -/
noncomputable def ipdsrMipObj {N : ℕ} (γ F : Fin N → ℝ) (α lam vXi : ℝ)
    (v : Fin N → Fin N → ℝ) (vZeta : ℝ) : ℝ :=
  |(∑ j : Fin N, ∑ i : Fin N, v i j * γ i *
      (F i - F j + lam * (1 - α)⁻¹ * (max (F i - vXi) 0 - max (F j - vZeta) 0))) +
    lam * (vXi - vZeta)|

/-- Unfolding formula for `ipdsrMipObj`. -/
lemma ipdsrMipObj_def {N : ℕ} (γ F : Fin N → ℝ) (α lam vXi : ℝ) (v : Fin N → Fin N → ℝ)
    (vZeta : ℝ) : ipdsrMipObj γ F α lam vXi v vZeta =
      |(∑ j, ∑ i, v i j * γ i *
          (F i - F j + lam * (1 - α)⁻¹ * (max (F i - vXi) 0 - max (F j - vZeta) 0))) +
        lam * (vXi - vZeta)| := rfl

/-- Evaluation formula for `ipdsrMipObj`. -/
@[simp, grind =]
lemma ipdsrMipObj_apply {N : ℕ} (γ F : Fin N → ℝ) (α lam vXi : ℝ) (v : Fin N → Fin N → ℝ)
    (vZeta : ℝ) : ipdsrMipObj γ F α lam vXi v vZeta =
      |(∑ j, ∑ i, v i j * γ i *
          (F i - F j + lam * (1 - α)⁻¹ * (max (F i - vXi) 0 - max (F j - vZeta) 0))) +
        lam * (vXi - vZeta)| := rfl

/-- Whenever `v` encodes a scenario partition `C` with representative selection `rep`
and `vXi`, `vZeta` match the original and reduced `finVaR` values, `ipdsrMipObj` equals
`|sbsoCVaR γ (fun _ ↦ F) α lam () - sbsoCVaRReduced γ C rep (fun _ ↦ F) α lam ()|`. -/
theorem ipdsrMipObj_eq_abs_sub {N K : ℕ} {γ F : Fin N → ℝ} {α lam vXi vZeta : ℝ}
    {v : Fin N → Fin N → ℝ} {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N}
    (hC : Optimization.IsScenarioPartition C)
    (hv : ∀ i j : Fin N, v i j = if ∃ k : Fin K, i ∈ C k ∧ rep k = j then 1 else 0)
    (hvXi : vXi = ProbabilityTheory.finVaR γ α F)
    (hvZeta : vZeta = ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k))) :
    ipdsrMipObj γ F α lam vXi v vZeta =
      |sbsoCVaR γ (fun _ : Unit ↦ F) α lam () -
        sbsoCVaRReduced γ C rep (fun _ : Unit ↦ F) α lam ()| := by
  let g : Fin N → Fin N → ℝ := fun i j ↦
    γ i * (F i - F j + lam * (1 - α)⁻¹ * (max (F i - vXi) 0 - max (F j - vZeta) 0))
  have hmul : ∀ j i : Fin N,
      v i j * γ i * (F i - F j + lam * (1 - α)⁻¹ * (max (F i - vXi) 0 - max (F j - vZeta) 0)) =
      v i j * g i j := fun j i ↦ mul_assoc _ _ _
  have hsum_j : ∑ j : Fin N, ∑ i : Fin N, v i j * g i j =
      ∑ k : Fin K, ∑ i ∈ C k, g i (rep k) := by
    rw [Finset.sum_comm, ← hC.sum_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single (rep k)]
    · simp [hv i (rep k), show ∃ k', i ∈ C k' ∧ rep k' = rep k from ⟨k, hi, rfl⟩]
    · intro j _ hjne
      have hnex : ¬ ∃ k', i ∈ C k' ∧ rep k' = j := by
        rintro ⟨k', hi', hkj⟩; by_cases hkk : k' = k
        · exact hjne (hkj.symm.trans (congrArg rep hkk))
        · exact Finset.disjoint_left.mp (hC.disjoint hkk) hi' hi
      simp [hv i j, hnex]
    · intro hmem; exact absurd (Finset.mem_univ (rep k)) hmem
  have hcongr : ∑ k : Fin K, ∑ i ∈ C k, g i (rep k) =
      ∑ k : Fin K, ∑ i ∈ C k,
        ((γ i * F i + γ i * (lam * (1 - α)⁻¹ * max (F i - vXi) 0)) -
         (γ i * F (rep k) + γ i * (lam * (1 - α)⁻¹ * max (F (rep k) - vZeta) 0))) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; ring
  rw [ipdsrMipObj_apply]; simp_rw [hmul]; rw [hsum_j, hcongr]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hC.sum_eq_sum (fun i ↦ γ i * F i), sum_i_tail hC F, sum_k_rep_cost, sum_k_rep_tail,
    sbsoCVaR_apply, sbsoCVaRReduced_apply, ← hvXi, ← hvZeta]
  congr 1; ring

/-- Repaired IPDSR mixed-integer feasibility predicate: tightens the prefix mass inequality to
strict `< α` and replaces `(u k - h k)` by `n k` in the VaR crossing lower bound, while keeping
`h i = u i * (1 - ∑ p ≤ i, n p)` which sets `h j = u j * 1_{j < j*}`. -/
def RepairedIPDSRMIPFeasible {N : ℕ} (γ F : Fin N → ℝ) (α : ℝ) (K : ℕ)
    (v : Fin N → Fin N → ℝ) (u n h : Fin N → ℝ) (vZeta : ℝ) : Prop :=
  (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
  (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
  (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
  (∑ j, h j * ∑ i, v i j * γ i < α) ∧
  (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + n k * ∑ i, v i k * γ i ≥ α * n k) ∧
  (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
  (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j))

/-- Unfolding formula for `RepairedIPDSRMIPFeasible`. -/
lemma repairedIPDSRMIPFeasible_def {N : ℕ} (γ F : Fin N → ℝ) (α : ℝ) (K : ℕ)
    (v : Fin N → Fin N → ℝ) (u n h : Fin N → ℝ) (vZeta : ℝ) :
    RepairedIPDSRMIPFeasible γ F α K v u n h vZeta =
      ((∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
      (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
      (∑ j, h j * ∑ i, v i j * γ i < α) ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + n k * ∑ i, v i k * γ i ≥ α * n k) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j))) := rfl

/-- Characterization of `RepairedIPDSRMIPFeasible`. -/
@[simp, grind =]
lemma repairedIPDSRMIPFeasible_iff {N : ℕ} {γ F : Fin N → ℝ} {α : ℝ} {K : ℕ}
    {v : Fin N → Fin N → ℝ} {u n h : Fin N → ℝ} {vZeta : ℝ} :
    RepairedIPDSRMIPFeasible γ F α K v u n h vZeta ↔
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
      (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
      (∑ j, h j * ∑ i, v i j * γ i < α) ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + n k * ∑ i, v i k * γ i ≥ α * n k) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j)) := Iff.rfl

/-- Literal printed IPDSR mixed-integer feasibility predicate with non-strict prefix mass `≤ α`
and `(u k - h k)` multiplier in the VaR crossing constraint. -/
def PrintedIPDSRMIPFeasible {N : ℕ} (γ F : Fin N → ℝ) (α : ℝ) (K : ℕ)
    (v : Fin N → Fin N → ℝ) (u n h : Fin N → ℝ) (vZeta : ℝ) : Prop :=
  (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
  (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
  (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
  (∑ j, h j * ∑ i, v i j * γ i ≤ α) ∧
  (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i ≥ α * (u k - h k)) ∧
  (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
  (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j))

/-- Unfolding formula for `PrintedIPDSRMIPFeasible`. -/
lemma printedIPDSRMIPFeasible_def {N : ℕ} (γ F : Fin N → ℝ) (α : ℝ) (K : ℕ)
    (v : Fin N → Fin N → ℝ) (u n h : Fin N → ℝ) (vZeta : ℝ) :
    PrintedIPDSRMIPFeasible γ F α K v u n h vZeta =
      ((∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
      (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
      (∑ j, h j * ∑ i, v i j * γ i ≤ α) ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i ≥ α * (u k - h k)) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j))) := rfl

/-- Characterization of `PrintedIPDSRMIPFeasible`. -/
@[simp, grind =]
lemma printedIPDSRMIPFeasible_iff {N : ℕ} {γ F : Fin N → ℝ} {α : ℝ} {K : ℕ}
    {v : Fin N → Fin N → ℝ} {u n h : Fin N → ℝ} {vZeta : ℝ} :
    PrintedIPDSRMIPFeasible γ F α K v u n h vZeta ↔
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧ (∀ j, h j ≤ u j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ (∑ j, u j = (K : ℝ)) ∧ (∑ j, n j = 1) ∧ (∑ i, n i * F i = vZeta) ∧
      (∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) ∧
      (∑ j, h j * ∑ i, v i j * γ i ≤ α) ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i ≥ α * (u k - h k)) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (n j)) ∧ (∀ j, Optimization.IsBinary (h j)) := Iff.rfl

private lemma binary_sum_eq_one_existsUnique {M : ℕ} {x : Fin M → ℝ}
    (hx_bin : ∀ j : Fin M, Optimization.IsBinary (x j)) (hx_sum : ∑ j : Fin M, x j = 1) :
    ∃! j₀ : Fin M, x j₀ = 1 := by
  by_contra hnone
  have hex : ∃ j₀ : Fin M, x j₀ = 1 := by
    by_contra h0
    have hzero : ∀ j, x j = 0 := fun j ↦ (hx_bin j).eq_zero_of_ne_one fun h1 ↦ h0 ⟨j, h1⟩
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hzero j]
  obtain ⟨j₀, hj₀⟩ := hex; refine hnone ⟨j₀, hj₀, fun j hj ↦ ?_⟩; by_contra hne
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
  have h2 := Finset.single_le_sum (fun k _ ↦ (hx_bin k).nonneg)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩); linarith

private lemma binary_sum_eq_card_filter {M : ℕ} (x : Fin M → ℝ)
    (hx_bin : ∀ j : Fin M, Optimization.IsBinary (x j)) :
    ∑ j : Fin M, x j = ((Finset.univ.filter (fun j : Fin M ↦ x j = 1)).card : ℝ) := by
  classical
  have hpt : ∀ j : Fin M, x j = if x j = 1 then 1 else 0 := fun j ↦ by
    rcases (Optimization.isBinary_iff (x j)).mp (hx_bin j) with h0 | h1 <;>
      [rw [h0]; rw [h1]] <;> norm_num
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_boole]

private lemma mip_sum_n_le_eq {N : ℕ} {n : Fin N → ℝ} {jStar j : Fin N}
    (hn : ∀ p : Fin N, n p = if p = jStar then 1 else 0) :
    (∑ p : Fin N, if p ≤ j then n p else 0) = if jStar ≤ j then 1 else 0 := by
  have hpt : ∀ p : Fin N,
      (if p ≤ j then n p else 0) = if p = jStar then (if jStar ≤ j then 1 else 0) else 0 :=
    fun p ↦ by rw [hn p]; by_cases hp : p = jStar <;> simp [hp]
  rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_ite_eq', ite_eq_left_iff]
  exact fun h ↦ absurd (Finset.mem_univ jStar) h

private lemma mip_h_eq_iff {N K : ℕ} {u n h : Fin N → ℝ} {rep : Fin K → Fin N} {kStar : Fin K}
    (hrep : StrictMono rep) (hu : ∀ j, u j = if j ∈ Set.range rep then 1 else 0)
    (hn : ∀ j, n j = if j = rep kStar then 1 else 0)
    (hheq : ∀ i, h i = u i * (1 - ∑ p, if p ≤ i then n p else 0)) :
    ∀ j : Fin N, h j = if ∃ k < kStar, rep k = j then 1 else 0 := by
  intro j; rw [hheq j, hu j, mip_sum_n_le_eq hn]; by_cases hj : j ∈ Set.range rep
  · obtain ⟨k, rfl⟩ := hj; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨k, rfl⟩ hnot)]
    by_cases hk : k < kStar
    · simp [not_le.mpr (hrep hk), show ∃ k' < kStar, rep k' = rep k from ⟨k, hk, rfl⟩]
    · have hnex : ¬ ∃ k' < kStar, rep k' = rep k := fun ⟨k', hk', heq⟩ ↦
        hk (hrep.injective heq ▸ hk')
      simpa [hrep.monotone (not_lt.mp hk)] using hnex
  · simp [hj, show ¬ ∃ k < kStar, rep k = j from fun ⟨k, _, heq⟩ ↦ hj ⟨k, heq⟩]

private lemma mip_col_weight_eq {N K : ℕ} {γ : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} (hrep : StrictMono rep)
    (hv : ∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) (k : Fin K) :
    ∑ i : Fin N, v i (rep k) * γ i = reducedWeight γ C k := by
  classical
  have hpt : ∀ i : Fin N, v i (rep k) * γ i = if i ∈ C k then γ i else 0 := fun i ↦ by
    rw [hv i (rep k)]; by_cases hik : i ∈ C k
    · simp [hik, show ∃ k', i ∈ C k' ∧ rep k' = rep k from ⟨k, hik, rfl⟩]
    · have hnex : ¬ ∃ k', i ∈ C k' ∧ rep k' = rep k := fun ⟨k', hik', heq⟩ ↦
        hik (hrep.injective heq ▸ hik')
      simp [hik, hnex]
  simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    reducedWeight_apply]

private lemma mip_prefix_h_sum_eq {N K : ℕ} {γ : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    {h : Fin N → ℝ} {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} {kStar : Fin K}
    (hrep : StrictMono rep) (hv : ∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0)
    (hh : ∀ j, h j = if ∃ k < kStar, rep k = j then 1 else 0) :
    ∑ j : Fin N, h j * ∑ i : Fin N, v i j * γ i =
      ∑ k : Fin K, if k < kStar then reducedWeight γ C k else 0 := by
  classical
  have hsub : ∀ j : Fin N, h j * ∑ i : Fin N, v i j * γ i =
      if j ∈ Set.range rep then h j * ∑ i : Fin N, v i j * γ i else 0 := fun j ↦ by
    by_cases hj : j ∈ Set.range rep
    · simp [hj]
    · have h0 : h j = 0 := by
        rw [hh j]; exact ite_eq_right_iff.mpr fun ⟨k, _, heq⟩ ↦ absurd ⟨k, heq⟩ hj
      simp [hj, h0]
  have himg : Finset.univ.filter (fun j : Fin N ↦ j ∈ Set.range rep) = Finset.univ.image rep := by
    ext j; simp
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j, ← Finset.sum_filter, himg,
    Finset.sum_image fun a _ b _ hab ↦ hrep.injective hab]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hh (rep k), mip_col_weight_eq hrep hv k]
  by_cases hk : k < kStar
  · simp [hk, show ∃ k' < kStar, rep k' = rep k from ⟨k, hk, rfl⟩]
  · have hnex : ¬ ∃ k' < kStar, rep k' = rep k := fun ⟨k', hk', heq⟩ ↦
      hk (hrep.injective heq ▸ hk')
    simp [hk, hnex]

private lemma sum_le_eq_sum_lt_add {K : ℕ} (w : Fin K → ℝ) (kStar : Fin K) :
    ∑ k : Fin K, (if k ≤ kStar then w k else 0) =
      (∑ k : Fin K, if k < kStar then w k else 0) + w kStar := by
  have hpt : ∀ k : Fin K, (if k ≤ kStar then w k else 0) =
      (if k < kStar then w k else 0) + (if k = kStar then w kStar else 0) := fun k ↦ by
    rcases lt_trichotomy k kStar with hlt | rfl | hgt <;>
      [simp [hlt, hlt.le, hlt.ne]; simp; simp [hgt.not_ge, hgt.not_gt, hgt.ne']]
  rw [Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

/-- Exact 1-to-1 correspondence between repaired IPDSR MIP feasible points `(v, u, n, h, vZeta)`
and `K`-partitions `(C, rep)` equipped with their VaR crossing index `kStar : Fin K` (where
`h j = 1` iff `j = rep k` for some `k < kStar`). -/
theorem repairedIPDSRMIPFeasible_iff_partition {N K : ℕ} {γ F : Fin N → ℝ} {α : ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ)
    (v : Fin N → Fin N → ℝ) (u n h : Fin N → ℝ) (vZeta : ℝ) :
    RepairedIPDSRMIPFeasible γ F α K v u n h vZeta ↔
      ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (kStar : Fin K),
        Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧
        (∀ j, u j = if j ∈ Set.range rep then 1 else 0) ∧
        (∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
        IsVaRIndex (reducedWeight γ C) α kStar ∧ (∀ j, n j = if j = rep kStar then 1 else 0) ∧
        (∀ j, h j = if ∃ k < kStar, rep k = j then 1 else 0) ∧ vZeta = F (rep kStar) := by
  classical
  constructor
  · intro hfeas; rcases (repairedIPDSRMIPFeasible_iff).mp hfeas with
      ⟨hvu, hvjj, hnu, _, hvsum, husum, hnsum, hnv, hheq, hhlt, hnge, hvbin, hubin, hnbin, _⟩
    let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ u j = 1)
    have hcard_eq : S.card = K := Nat.cast_injective
      (by rw [← binary_sum_eq_card_filter u hubin]; exact husum)
    let rep : Fin K → Fin N := S.orderEmbOfFin hcard_eq
    have hrep_mono : StrictMono rep := (S.orderEmbOfFin hcard_eq).strictMono
    have hrep_range : Set.range rep = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S hcard_eq
    have hu_eq : ∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0 := fun j ↦ by
      by_cases hj : j ∈ Set.range rep
      · have hjS : j ∈ S := Finset.mem_coe.mp (hrep_range ▸ hj)
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]; exact (Finset.mem_filter.mp hjS).2
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hj]
        exact (hubin j).eq_zero_of_ne_one fun h1 ↦
          hj (hrep_range ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))
    let C : Fin K → Finset (Fin N) := fun k ↦ Finset.univ.filter (fun i : Fin N ↦ v i (rep k) = 1)
    have hrep_mem : ∀ k : Fin K, rep k ∈ C k := fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hvjj (rep k), hu_eq (rep k), ite_eq_left_iff.mpr fun hn ↦ absurd ⟨k, rfl⟩ hn]⟩
    have hC : Optimization.IsScenarioPartition C := ⟨fun k ↦ ⟨rep k, hrep_mem k⟩,
      fun k₁ k₂ hne ↦ by
        dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
        obtain ⟨j₀, _, hj₀_uniq⟩ := binary_sum_eq_one_existsUnique (hvbin i) (hvsum i)
        exact hne (hrep_mono.injective ((hj₀_uniq (rep k₁) (Finset.mem_filter.mp hi₁).2).trans
          (hj₀_uniq (rep k₂) (Finset.mem_filter.mp hi₂).2).symm)),
      fun i ↦ by
        obtain ⟨j₀, hj₀, _⟩ := binary_sum_eq_one_existsUnique (hvbin i) (hvsum i)
        have hu1 : u j₀ = 1 := le_antisymm (hubin j₀).le_one (hj₀ ▸ hvu i j₀)
        obtain ⟨k, hk⟩ : j₀ ∈ Set.range rep :=
          hrep_range ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hu1⟩)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk ▸ hj₀⟩⟩⟩
    have hv_eq : ∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0 := fun i j ↦ by
      by_cases hex : ∃ k, i ∈ C k ∧ rep k = j
      · obtain ⟨k, hik, rfl⟩ := hex
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨k, hik, rfl⟩ hnot]
        exact (Finset.mem_filter.mp hik).2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
        refine (hvbin i j).eq_zero_of_ne_one fun hv1 ↦ hex ?_
        have hu1 : u j = 1 := le_antisymm (hubin j).le_one (hv1 ▸ hvu i j)
        obtain ⟨k, rfl⟩ : j ∈ Set.range rep :=
          hrep_range ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu1⟩)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩, rfl⟩
    obtain ⟨jStar, hjStar, hjStar_uniq⟩ := binary_sum_eq_one_existsUnique hnbin hnsum
    have huStar : u jStar = 1 := le_antisymm (hubin jStar).le_one (hjStar ▸ hnu jStar)
    obtain ⟨kStar, rfl⟩ : jStar ∈ Set.range rep :=
      hrep_range ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ jStar, huStar⟩)
    have hn_eq : ∀ j : Fin N, n j = if j = rep kStar then 1 else 0 := fun j ↦ by
      by_cases hj : j = rep kStar <;>
        [simp [hj, hjStar]; simp [hj, (hnbin j).eq_zero_of_ne_one fun h1 ↦ hj (hjStar_uniq j h1)]]
    have hh_eq := mip_h_eq_iff hrep_mono hu_eq hn_eq hheq
    have hh_sum := mip_prefix_h_sum_eq (γ := γ) hrep_mono hv_eq hh_eq
    have hvar_lt : (∑ k : Fin K, if k < kStar then reducedWeight γ C k else 0) < α :=
      hh_sum ▸ hhlt
    have hvar_ge : α ≤ ∑ k : Fin K, if k ≤ kStar then reducedWeight γ C k else 0 := by
      have hge := hnge (rep kStar)
      rw [hh_sum, hn_eq (rep kStar), ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot),
        one_mul, mul_one, mip_col_weight_eq hrep_mono hv_eq kStar] at hge
      rw [sum_le_eq_sum_lt_add]; linarith
    have hvZeta_eq : vZeta = F (rep kStar) := by
      have hpt : ∀ i : Fin N, n i * F i = if i = rep kStar then F (rep kStar) else 0 := fun i ↦ by
        rw [hn_eq i]; split_ifs with hi <;> simp [hi]
      rw [← hnv, Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ _) hnot]
    exact ⟨C, rep, kStar, hC, hrep_mono, hrep_mem, hu_eq, hv_eq, ⟨hvar_lt, hvar_ge⟩,
      hn_eq, hh_eq, hvZeta_eq⟩
  · rintro ⟨C, rep, kStar, hC, hrep_mono, hrep_mem, hu_eq, hv_eq, hvar, hn_eq, hh_eq, hvZeta_eq⟩
    have hvu : ∀ i j : Fin N, v i j ≤ u j := fun i j ↦ by
      rw [hv_eq i j, hu_eq j]; split_ifs with h1 h2 <;>
        [exact le_rfl; exact absurd (let ⟨k, _, r⟩ := h1; r ▸ ⟨k, rfl⟩) h2; exact zero_le_one;
          exact le_rfl]
    have hvjj : ∀ j : Fin N, v j j = u j := fun j ↦ by
      rw [hv_eq j j, hu_eq j]; by_cases hj : j ∈ Set.range rep
      · obtain ⟨k, rfl⟩ := hj
        simp [show ∃ k', rep k ∈ C k' ∧ rep k' = rep k from ⟨k, hrep_mem k, rfl⟩]
      · simp [hj, show ¬ ∃ k, j ∈ C k ∧ rep k = j from fun ⟨k, _, heq⟩ ↦ hj ⟨k, heq⟩]
    have hnu : ∀ j : Fin N, n j ≤ u j := fun j ↦ by
      rw [hn_eq j, hu_eq j]; split_ifs with h1 h2 <;>
        [exact le_rfl; exact absurd (h1 ▸ ⟨kStar, rfl⟩) h2; exact zero_le_one; exact le_rfl]
    have hhu : ∀ j : Fin N, h j ≤ u j := fun j ↦ by
      rw [hh_eq j, hu_eq j]; split_ifs with h1 h2 <;>
        [exact le_rfl; exact absurd (let ⟨k, _, r⟩ := h1; r ▸ ⟨k, rfl⟩) h2; exact zero_le_one;
          exact le_rfl]
    have hvsum : ∀ i : Fin N, ∑ j : Fin N, v i j = 1 := fun i ↦ by
      obtain ⟨k, hik⟩ := hC.exists_mem i; rw [Finset.sum_eq_single (rep k)]
      · simp [hv_eq i (rep k), show ∃ k', i ∈ C k' ∧ rep k' = rep k from ⟨k, hik, rfl⟩]
      · intro j _ hjne; have hnex : ¬ ∃ k', i ∈ C k' ∧ rep k' = j := by
          rintro ⟨k', hik', rfl⟩; by_cases hkk : k' = k
          · exact hjne (congrArg rep hkk)
          · exact Finset.disjoint_left.mp (hC.disjoint hkk) hik' hik
        simp [hv_eq i j, hnex]
      · intro hmem; exact absurd (Finset.mem_univ (rep k)) hmem
    have husum : ∑ j : Fin N, u j = (K : ℝ) := by
      have hpt : ∀ j : Fin N, u j = if j ∈ Finset.univ.image rep then 1 else 0 := fun j ↦ by
        rw [hu_eq j]; simp
      rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.card_image_of_injective _ hrep_mono.injective, Finset.card_fin]
    have hnsum : ∑ j : Fin N, n j = 1 := by
      rw [Finset.sum_congr rfl fun j _ ↦ hn_eq j, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ _) hnot]
    have hnv : ∑ i : Fin N, n i * F i = vZeta := by
      have hpt : ∀ i : Fin N, n i * F i = if i = rep kStar then F (rep kStar) else 0 := fun i ↦ by
        rw [hn_eq i]; split_ifs with hi <;> simp [hi]
      rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ _) hnot, hvZeta_eq]
    have hheq : ∀ i : Fin N, h i = u i * (1 - ∑ p : Fin N, if p ≤ i then n p else 0) := by
      intro i; rw [hh_eq i, hu_eq i, mip_sum_n_le_eq hn_eq]; by_cases hi : i ∈ Set.range rep
      · obtain ⟨k, rfl⟩ := hi; simp only [show rep k ∈ Set.range rep from ⟨k, rfl⟩, ite_true]
        by_cases hk : k < kStar
        · simp [not_le.mpr (hrep_mono hk),
            show ∃ k' < kStar, rep k' = rep k from ⟨k, hk, rfl⟩]
        · have hnex : ¬ ∃ k' < kStar, rep k' = rep k := fun ⟨k', hk', heq⟩ ↦
            hk (hrep_mono.injective heq ▸ hk')
          simpa [hrep_mono.monotone (not_lt.mp hk)] using hnex
      · simp [hi, show ¬ ∃ k < kStar, rep k = i from fun ⟨k, _, heq⟩ ↦ hi ⟨k, heq⟩]
    have hh_sum := mip_prefix_h_sum_eq (γ := γ) hrep_mono hv_eq hh_eq
    have hhlt : ∑ j : Fin N, h j * ∑ i : Fin N, v i j * γ i < α := hh_sum ▸ hvar.lt_alpha
    have hnge : ∀ k : Fin N, (∑ j : Fin N, h j * ∑ i : Fin N, v i j * γ i) +
        n k * ∑ i : Fin N, v i k * γ i ≥ α * n k := fun j ↦ by
      rw [hh_sum, hn_eq j]; by_cases hj : j = rep kStar
      · subst hj; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot), one_mul, mul_one,
          mip_col_weight_eq hrep_mono hv_eq kStar]
        have hlt := hvar.alpha_le; rw [sum_le_eq_sum_lt_add] at hlt; linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul, mul_zero, add_zero]
        exact Finset.sum_nonneg fun k _ ↦ by
          split_ifs <;> [exact reducedWeight_nonneg hγ.nonneg C k; exact le_rfl]
    exact (repairedIPDSRMIPFeasible_iff).mpr ⟨hvu, hvjj, hnu, hhu, hvsum, husum, hnsum, hnv, hheq,
      hhlt, hnge, fun i j ↦ by rw [hv_eq i j]; exact Optimization.isBinary_ite _,
      fun j ↦ by rw [hu_eq j]; exact Optimization.isBinary_ite _,
      fun j ↦ by rw [hn_eq j]; exact Optimization.isBinary_ite _,
      fun j ↦ by rw [hh_eq j]; exact Optimization.isBinary_ite _⟩

/-- Constructive converse: every `K`-partition `(C, rep)` with `StrictMono rep` and `rep k ∈ C k`
canonically induces a unique `(n, h, vZeta)` satisfying `RepairedIPDSRMIPFeasible`. -/
theorem repairedIPDSRMIPFeasible_of_partition {N K : ℕ} {γ F : Fin N → ℝ} {α : ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N}
    (hC : Optimization.IsScenarioPartition C) (hrep_mono : StrictMono rep)
    (hrep_mem : ∀ k : Fin K, rep k ∈ C k) :
    ∃! (nhv : (Fin N → ℝ) × (Fin N → ℝ) × ℝ),
      let u : Fin N → ℝ := fun j ↦ if j ∈ Set.range rep then 1 else 0
      let v : Fin N → Fin N → ℝ := fun i j ↦ if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0
      RepairedIPDSRMIPFeasible γ F α K v u nhv.1 nhv.2.1 nhv.2.2 := by
  classical
  have _ : Nonempty (Fin N) := hγ.nonempty
  have hNeK : Nonempty (Fin K) := hC.nonempty_index
  have hK : NeZero K := ⟨Nat.ne_of_gt (Fin.pos (Classical.arbitrary (Fin K)))⟩
  let hw := isProbDist_reducedWeight hγ hC; let kStar : Fin K := varIndex (reducedWeight γ C) α
  let hkStar : IsVaRIndex (reducedWeight γ C) α kStar := isVaRIndex_varIndex hw hα
  let u : Fin N → ℝ := fun j ↦ if j ∈ Set.range rep then 1 else 0
  let v : Fin N → Fin N → ℝ := fun i j ↦ if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0
  refine ⟨(fun j ↦ if j = rep kStar then 1 else 0,
    fun j ↦ if ∃ k < kStar, rep k = j then 1 else 0, F (rep kStar)), ?_, ?_⟩
  · exact (repairedIPDSRMIPFeasible_iff_partition hγ v u _ _ _).mpr ⟨C, rep, kStar, hC, hrep_mono,
      hrep_mem, fun _ ↦ rfl, fun _ _ ↦ rfl, hkStar, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
  · rintro ⟨n', h', vZeta'⟩ hfeas
    obtain ⟨C', rep', kStar', _, hrep_mono', _, hu', hv', hkStar', hn', hh', hvZeta'⟩ :=
      (repairedIPDSRMIPFeasible_iff_partition hγ v u n' h' vZeta').mp hfeas
    have hrange_eq : Set.range rep' = Set.range rep := by
      ext j; have hu_eq := congrArg (· = (1 : ℝ)) (hu' j); dsimp only [u] at hu_eq
      by_cases h1 : j ∈ Set.range rep' <;> by_cases h2 : j ∈ Set.range rep <;> simp_all
    have hrep_eq : rep' = rep := by
      have hfin2 : (Finset.univ.image rep).card = K := by
        rw [Finset.card_image_of_injective _ hrep_mono.injective, Finset.card_fin]
      have himg : Finset.univ.image rep' = Finset.univ.image rep := Finset.coe_injective
        (by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hrange_eq)
      exact (Finset.orderEmbOfFin_unique hfin2
        (fun k ↦ himg ▸ Finset.mem_image_of_mem rep' (Finset.mem_univ k)) hrep_mono').trans
        (Finset.orderEmbOfFin_unique hfin2
          (fun k ↦ Finset.mem_image_of_mem rep (Finset.mem_univ k)) hrep_mono).symm
    have hC_eq : C' = C := by
      ext k i; have hv_eq := congrArg (· = (1 : ℝ)) (hv' i (rep k))
      dsimp only [v] at hv_eq; rw [hrep_eq] at hv_eq
      have hiff' : (∃ k₁, i ∈ C' k₁ ∧ rep k₁ = rep k) ↔ i ∈ C' k :=
        ⟨fun ⟨k₁, hi₁, hr⟩ ↦ (hrep_mono.injective hr) ▸ hi₁, fun hi ↦ ⟨k, hi, rfl⟩⟩
      have hiff : (∃ k₁, i ∈ C k₁ ∧ rep k₁ = rep k) ↔ i ∈ C k :=
        ⟨fun ⟨k₁, hi₁, hr⟩ ↦ (hrep_mono.injective hr) ▸ hi₁, fun hi ↦ ⟨k, hi, rfl⟩⟩
      simpa [hiff', hiff] using hv_eq.symm
    have hk_eq : kStar' = kStar := (existsUnique_isVaRIndex hw hα).unique
      (by simpa [hC_eq] using hkStar') hkStar
    ext j <;> dsimp only <;> [rw [hn' j, hrep_eq, hk_eq]; rw [hh' j, hrep_eq, hk_eq];
      rw [hvZeta', hrep_eq, hk_eq]]

/-- For any monotone sorted costs `F` and any `RepairedIPDSRMIPFeasible` point `(v, u, n, h, vZeta)`
with `vXi = finVaR γ α F`, the MIP objective `ipdsrMipObj` equals
`|sbsoCVaR γ (fun _ ↦ F) α lam () - sbsoCVaRReduced γ C rep (fun _ ↦ F) α lam ()|` for the
induced partition `(C, rep)`. -/
theorem ipdsrMipObj_eq_abs_sub_of_repaired {N K : ℕ} {γ F : Fin N → ℝ} {α lam vXi vZeta : ℝ}
    {v : Fin N → Fin N → ℝ} {u n h : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hF : Monotone F)
    (hvXi : vXi = ProbabilityTheory.finVaR γ α F)
    (hfeas : RepairedIPDSRMIPFeasible γ F α K v u n h vZeta) :
    ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N),
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧
      (∀ j, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      vZeta = ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k)) ∧
      ipdsrMipObj γ F α lam vXi v vZeta =
        |sbsoCVaR γ (fun _ : Unit ↦ F) α lam () -
          sbsoCVaRReduced γ C rep (fun _ : Unit ↦ F) α lam ()| := by
  obtain ⟨C, rep, kStar, hC, hrep_mono, hrep_mem, hu_eq, hv_eq, hkStar, _, _, hvZeta_eq⟩ :=
    (repairedIPDSRMIPFeasible_iff_partition hγ v u n h vZeta).mp hfeas
  have hvZeta_var : vZeta = ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k)) :=
    hvZeta_eq ▸ eq_finVaR_of_isVaRIndex (isProbDist_reducedWeight hγ hC) ⟨hα.1, hα.2.le⟩
      (hF.comp hrep_mono.monotone) hkStar
  exact ⟨C, rep, hC, hrep_mono, hrep_mem, hu_eq, hv_eq, hvZeta_var,
    ipdsrMipObj_eq_abs_sub hC hv_eq hvXi hvZeta_var⟩

/-- Disproof 1: on `N = K = 3`, `α = 4/5`, and positive weights `γ = ![1/2, 7/20, 3/20]`,
`PrintedIPDSRMIPFeasible` is empty, whereas `RepairedIPDSRMIPFeasible` is inhabited. -/
theorem printedIPDSRMIPFeasible_infeasible_witness :
    let γ : Fin 3 → ℝ := ![1 / 2, 7 / 20, 3 / 20]
    let F : Fin 3 → ℝ := ![1, 2, 3]; let α : ℝ := 4 / 5
    ProbabilityTheory.IsProbDist γ ∧ (∀ i : Fin 3, 0 < γ i) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ v u n h vZeta, ¬ PrintedIPDSRMIPFeasible γ F α 3 v u n h vZeta) ∧
      (∃ v u n h vZeta, RepairedIPDSRMIPFeasible γ F α 3 v u n h vZeta) := by
  intro γ F α
  have hγ_pos : ∀ i : Fin 3, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin3_of_pos hγ_pos (by norm_num [γ])
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  refine ⟨hγ, hγ_pos, hα, ?_, ?_⟩
  · intro v u n h vZeta hprint
    rcases (printedIPDSRMIPFeasible_iff).mp hprint with
      ⟨_, hvjj, _, _, hvsum, husum, hnsum, _, hheq, hhle, hnge, hvbin, hubin, hnbin, _⟩
    have hu1 : ∀ j : Fin 3, u j = 1 := fun j ↦ by
      by_contra hne; have h0 := (hubin j).eq_zero_of_ne_one hne
      have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase j) ↦ (hubin k).le_one
      have hcard : (Finset.univ.erase j).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hsum_le
      norm_cast at husum hsum_le; linarith
    have hv_id : ∀ i j : Fin 3, v i j = if i = j then 1 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [hvjj i, hu1 i]
      · simp only [hij, ite_false]; refine (hvbin i j).eq_zero_of_ne_one fun h1 ↦ ?_
        have hii : v i i = 1 := (hvjj i).trans (hu1 i)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j})
          (Finset.subset_univ _) fun k _ _ ↦ (hvbin i k).nonneg
        rw [Finset.sum_pair hij] at hle; linarith [hvsum i]
    have hcol : ∀ j : Fin 3, ∑ i : Fin 3, v i j * γ i = γ j := fun j ↦ by
      have hpt : ∀ i : Fin 3, v i j * γ i = if i = j then γ j else 0 := fun i ↦ by
        rw [hv_id i j]; by_cases h : i = j <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ _) hnot]
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := binary_sum_eq_one_existsUnique hnbin hnsum
    have hn_eq : ∀ j : Fin 3, n j = if j = j₀ then 1 else 0 := fun j ↦ by
      by_cases hj : j = j₀ <;>
        [simp [hj, hj₀]; simp [hj, (hnbin j).eq_zero_of_ne_one fun h1 ↦ hj (hj₀_uniq j h1)]]
    have hh_eval : ∀ j : Fin 3,
        h j = (1 - ∑ p : Fin 3, if p ≤ j then if p = j₀ then 1 else 0 else 0) := fun j ↦ by
      rw [hheq j, hu1 j, one_mul]; simp_rw [hn_eq]
    fin_cases j₀
    · have h0 := hnge 0; rw [Fin.sum_univ_three] at h0
      simp_rw [hcol, hh_eval, Fin.sum_univ_three] at h0; rw [hu1 0] at h0; norm_num [γ, α] at h0
    · have h2 := hnge 2; rw [Fin.sum_univ_three] at h2
      simp_rw [hcol, hh_eval, Fin.sum_univ_three] at h2; rw [hu1 2] at h2; norm_num [γ, α] at h2
    · rw [Fin.sum_univ_three] at hhle; simp_rw [hcol, hh_eval, Fin.sum_univ_three] at hhle
      norm_num [γ, α] at hhle
  · obtain ⟨⟨n, h, vZeta⟩, hrep, _⟩ := repairedIPDSRMIPFeasible_of_partition hγ ⟨hα.1, hα.2.le⟩
      (Optimization.isScenarioPartition_singletonPartition (Fin 3)) strictMono_id
      (fun k ↦ Finset.mem_singleton_self k)
    exact ⟨_, _, n, h, vZeta, hrep⟩

private lemma isProbDist_fin4_of_pos {γ : Fin 4 → ℝ} (hpos : ∀ i, 0 < γ i)
    (hsum : γ 0 + γ 1 + γ 2 + γ 3 = 1) : ProbabilityTheory.IsProbDist γ :=
  ⟨fun i ↦ (hpos i).le, by rw [Fin.sum_univ_four]; exact hsum⟩

/-- Disproof 2: on `N = 4, K = 3`, `α = 3/4`, `γ = ![1/2, 1/8, 1/4, 1/8]`, the valid partition
`({0}, {1, 2}, {3})` with representatives `(0, 1, 3)` is rejected by `PrintedIPDSRMIPFeasible` for
every `(n, h, vZeta)`, whereas `RepairedIPDSRMIPFeasible` accepts it. -/
theorem printedIPDSRMIPFeasible_rejects_k_lt_n_partition :
    let γ : Fin 4 → ℝ := ![1 / 2, 1 / 8, 1 / 4, 1 / 8]; let F : Fin 4 → ℝ := ![1, 2, 3, 4]
    let α : ℝ := 3 / 4
    let C : Fin 3 → Finset (Fin 4) := fun k ↦ if k = 0 then {0} else if k = 1 then {1, 2} else {3}
    let rep : Fin 3 → Fin 4 := ![0, 1, 3]
    let u : Fin 4 → ℝ := fun j ↦ if j ∈ Set.range rep then 1 else 0
    let v : Fin 4 → Fin 4 → ℝ := fun i j ↦ if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0
    ProbabilityTheory.IsProbDist γ ∧ (∀ i : Fin 4, 0 < γ i) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧
      (∀ n h vZeta, ¬ PrintedIPDSRMIPFeasible γ F α 3 v u n h vZeta) ∧
      (∃ n h vZeta, RepairedIPDSRMIPFeasible γ F α 3 v u n h vZeta) := by
  intro γ F α C rep u v
  have hγ_pos : ∀ i : Fin 4, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin4_of_pos hγ_pos (by norm_num [γ])
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hC : Optimization.IsScenarioPartition C := ⟨fun k ↦ by fin_cases k <;> simp [C],
    fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [C] at hne ⊢, fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [C]⟩; exact ⟨1, by simp [C]⟩;
      exact ⟨1, by simp [C]⟩; exact ⟨2, by simp [C]⟩]⟩
  have hrep_mono : StrictMono rep := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep]
  have hrep_mem : ∀ k : Fin 3, rep k ∈ C k := fun k ↦ by fin_cases k <;> simp [rep, C]
  refine ⟨hγ, hγ_pos, hα, hC, hrep_mono, hrep_mem, ?_, ?_⟩
  · intro n h vZeta hprint
    rcases (printedIPDSRMIPFeasible_iff).mp hprint with
      ⟨_, _, hnu, _, _, _, hnsum, _, hheq, hhle, hnge, _, _, hnbin, _⟩
    have hu_all : ∀ j : Fin 4, u j = ![1, 1, 0, 1] j := fun j ↦ by
      have heq : j ∈ Set.range rep ↔ j = 0 ∨ j = 1 ∨ j = 3 :=
        ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp_all [rep], fun h ↦ by
          rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
      rw [show u j = if j ∈ Set.range rep then 1 else 0 from rfl, if_congr heq rfl rfl]
      fin_cases j <;> norm_num
    have hv_id : ∀ i j : Fin 4, v i j = if
        (i = 0 ∧ j = 0) ∨ ((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0 := fun i j ↦ by
      have heq : (∃ k : Fin 3, i ∈ C k ∧ rep k = j) ↔
          (i = 0 ∧ j = 0) ∨ ((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 3) :=
        ⟨fun ⟨k, hik, hkj⟩ ↦ by fin_cases k <;> simp_all [C, rep], fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact ⟨0, by simp [C], rfl⟩ | exact ⟨1, by simp [C], rfl⟩ |
              exact ⟨2, by simp [C], rfl⟩⟩
      simp_rw [v, heq]
    have hcol_all : ∀ k : Fin 4, ∑ i : Fin 4, v i k * γ i = ![1 / 2, 3 / 8, 0, 1 / 8] k := by
      intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; simp_rw [hv_id]; norm_num [γ])
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := binary_sum_eq_one_existsUnique hnbin hnsum
    have hn_eq : ∀ j : Fin 4, n j = if j = j₀ then 1 else 0 := fun j ↦ by
      by_cases hj : j = j₀ <;>
        [simp [hj, hj₀]; simp [hj, (hnbin j).eq_zero_of_ne_one fun h1 ↦ hj (hj₀_uniq j h1)]]
    have hh_eval : ∀ j : Fin 4,
        h j = u j * (1 - ∑ p : Fin 4, if p ≤ j then if p = j₀ then 1 else 0 else 0) := fun j ↦ by
      rw [hheq j]; simp_rw [hn_eq]
    fin_cases j₀
    · have h0 := hnge 0; rw [Fin.sum_univ_four] at h0
      simp_rw [hcol_all, hh_eval, hu_all, Fin.sum_univ_four] at h0; norm_num [α] at h0
    · have h3 := hnge 3; rw [Fin.sum_univ_four] at h3
      simp_rw [hcol_all, hh_eval, hu_all, Fin.sum_univ_four] at h3; norm_num [α] at h3
    · have hle2 := hnu 2; rw [hn_eq 2, hu_all 2] at hle2; norm_num at hle2
    · rw [Fin.sum_univ_four] at hhle
      simp_rw [hcol_all, hh_eval, hu_all, Fin.sum_univ_four] at hhle; norm_num [α] at hhle
  · obtain ⟨⟨n, h, vZeta⟩, hrep, _⟩ :=
      repairedIPDSRMIPFeasible_of_partition hγ ⟨hα.1, hα.2.le⟩ hC hrep_mono hrep_mem
    exact ⟨n, h, vZeta, hrep⟩

/-- Disproof 3: on `N = 4, K = 3`, `α = 1/2`, uniform weights `γ = ![1/4, 1/4, 1/4, 1/4]`, and
`F = ![1, 2, 10, 20]`, the non-strict prefix mass inequality permits a `PrintedIPDSRMIPFeasible`
point with `vZeta = 10 ≠ 2 = finVaR`, whereas `RepairedIPDSRMIPFeasible` uniquely forces
`vZeta = 2`. -/
theorem printedIPDSRMIPFeasible_tie_ambiguity :
    let γ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]; let F : Fin 4 → ℝ := ![1, 2, 10, 20]
    let α : ℝ := 1 / 2
    let C : Fin 3 → Finset (Fin 4) := fun k ↦ if k = 0 then {0} else if k = 1 then {1} else {2, 3}
    let rep : Fin 3 → Fin 4 := ![0, 1, 2]
    let u : Fin 4 → ℝ := fun j ↦ if j ∈ Set.range rep then 1 else 0
    let v : Fin 4 → Fin 4 → ℝ := fun i j ↦ if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0
    let n : Fin 4 → ℝ := ![0, 0, 1, 0]; let h : Fin 4 → ℝ := ![1, 1, 0, 0]; let vZeta : ℝ := 10
    ProbabilityTheory.IsProbDist γ ∧ (∀ i : Fin 4, 0 < γ i) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k, rep k ∈ C k) ∧
      PrintedIPDSRMIPFeasible γ F α 3 v u n h vZeta ∧
      ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k)) = 2 ∧
      vZeta ≠ ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k)) ∧
      (∀ n' h' vZeta', RepairedIPDSRMIPFeasible γ F α 3 v u n' h' vZeta' → vZeta' = 2) := by
  intro γ F α C rep u v n h vZeta
  have hγ_pos : ∀ i : Fin 4, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin4_of_pos hγ_pos (by norm_num [γ])
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hC : Optimization.IsScenarioPartition C := ⟨fun k ↦ by fin_cases k <;> simp [C],
    fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [C] at hne ⊢, fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [C]⟩; exact ⟨1, by simp [C]⟩;
      exact ⟨2, by simp [C]⟩; exact ⟨2, by simp [C]⟩]⟩
  have hrep_mono : StrictMono rep := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep]
  have hrep_mem : ∀ k : Fin 3, rep k ∈ C k := fun k ↦ by fin_cases k <;> simp [rep, C]
  have hu_all : ∀ j : Fin 4, u j = ![1, 1, 1, 0] j := fun j ↦ by
    have heq : j ∈ Set.range rep ↔ j = 0 ∨ j = 1 ∨ j = 2 :=
      ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp_all [rep], fun h ↦ by
        rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
    rw [show u j = if j ∈ Set.range rep then 1 else 0 from rfl, if_congr heq rfl rfl]
    fin_cases j <;> norm_num
  have hv_id : ∀ i j : Fin 4, v i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ ((i = 2 ∨ i = 3) ∧ j = 2) then 1 else 0 := fun i j ↦ by
    have heq : (∃ k : Fin 3, i ∈ C k ∧ rep k = j) ↔
        (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ ((i = 2 ∨ i = 3) ∧ j = 2) :=
      ⟨fun ⟨k, hik, hkj⟩ ↦ by fin_cases k <;> simp_all [C, rep], fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
          first | exact ⟨0, by simp [C], rfl⟩ | exact ⟨1, by simp [C], rfl⟩ |
            exact ⟨2, by simp [C], rfl⟩⟩
    simp_rw [v, heq]
  have hcol_all : ∀ k : Fin 4, ∑ i : Fin 4, v i k * γ i = ![1 / 4, 1 / 4, 1 / 2, 0] k := by
    intro k; fin_cases k <;> (rw [Fin.sum_univ_four]; simp_rw [hv_id]; norm_num [γ])
  have hprint : PrintedIPDSRMIPFeasible γ F α 3 v u n h vZeta := (printedIPDSRMIPFeasible_iff).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rw [hv_id, hu_all] <;> norm_num,
     fun j ↦ by fin_cases j <;> rw [hv_id, hu_all] <;> norm_num,
     fun j ↦ by fin_cases j <;> rw [hu_all] <;> norm_num [n],
     fun j ↦ by fin_cases j <;> rw [hu_all] <;> norm_num [h],
     fun i ↦ by rw [Fin.sum_univ_four]; fin_cases i <;> simp_rw [hv_id] <;> norm_num,
     by rw [Fin.sum_univ_four]; simp_rw [hu_all]; norm_num, by rw [Fin.sum_univ_four]; norm_num [n],
     by rw [Fin.sum_univ_four]; norm_num [n, F, vZeta],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_four] <;> simp [h, n, hu_all],
     by rw [Fin.sum_univ_four]; simp_rw [hcol_all]; norm_num [h, α],
     fun k ↦ by rw [Fin.sum_univ_four]; simp_rw [hcol_all, hu_all]; fin_cases k <;> norm_num [h, α],
     fun i j ↦ by rw [hv_id i j]; exact Optimization.isBinary_ite _,
     fun j ↦ by fin_cases j <;> rw [hu_all] <;>
       first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one,
     fun j ↦ by fin_cases j <;> norm_num [n, Optimization.isBinary_zero, Optimization.isBinary_one],
     fun j ↦ by fin_cases j <;> norm_num [h, Optimization.isBinary_zero, Optimization.isBinary_one]⟩
  have hw0 : reducedWeight γ C 0 = 1 / 4 := by rw [reducedWeight_apply]; simp [C, γ]
  have hw1 : reducedWeight γ C 1 = 1 / 4 := by rw [reducedWeight_apply]; simp [C, γ]
  have hw2 : reducedWeight γ C 2 = 1 / 2 := by rw [reducedWeight_apply]; simp [C, γ]; norm_num
  have hidx_rep : IsVaRIndex (reducedWeight γ C) α 1 := by
    rw [isVaRIndex_iff, Fin.sum_univ_three, Fin.sum_univ_three, hw0, hw1, hw2]; norm_num [α]
  have hvar : ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ F (rep k)) = 2 := by
    rw [(eq_finVaR_of_isVaRIndex (isProbDist_reducedWeight hγ hC) ⟨hα.1, hα.2.le⟩
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep, F]; norm_num [rep, F])
      hidx_rep).symm]; norm_num [rep, F]
  refine ⟨hγ, hγ_pos, hα, hC, hrep_mono, hrep_mem, hprint, hvar, by rw [hvar]; norm_num [vZeta], ?_⟩
  intro n' h' vZeta' hrep_feas
  obtain ⟨_, _, huniq⟩ :=
    repairedIPDSRMIPFeasible_of_partition hγ ⟨hα.1, hα.2.le⟩ hC hrep_mono hrep_mem
  have hcanon : RepairedIPDSRMIPFeasible γ F α 3 v u ![0, 1, 0, 0] ![1, 0, 0, 0] 2 :=
    (repairedIPDSRMIPFeasible_iff_partition hγ v u ![0, 1, 0, 0] ![1, 0, 0, 0] 2).mpr
      ⟨C, rep, 1, hC, hrep_mono, hrep_mem, fun _ ↦ rfl, fun _ _ ↦ rfl, hidx_rep,
        fun j ↦ by fin_cases j <;> simp [rep], fun j ↦ by
          have hlt1 : (∃ k < (1 : Fin 3), rep k = j) ↔ j = 0 :=
            ⟨fun ⟨k, hk, hkj⟩ ↦ by have hk0 : k = 0 := Fin.ext (by omega); exact (hk0 ▸ hkj).symm,
              fun hj ↦ ⟨0, by decide, hj.symm⟩⟩
          rw [if_congr hlt1 rfl rfl]; fin_cases j <;> norm_num, by norm_num [rep, F]⟩
  exact congrArg (fun t ↦ t.2.2) ((huniq (n', h', vZeta') hrep_feas).trans
    (huniq (![0, 1, 0, 0], ![1, 0, 0, 0], (2 : ℝ)) hcanon).symm)
end IPDSRMIP

/-! ### 4. Objective Aggregation and Cluster Remapping (Section II.E) -/
section ObjectiveAggregation
variable {Ω Γ' Z : Type*}

/-- Aggregated weight of original scenarios belonging to cluster `I j`:
`aggWeight γ I j = ∑ i ∈ I j, γ i`. -/
def aggWeight (γ : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') : ℝ := ∑ i ∈ I j, γ i

/-- Unfolding formula for `aggWeight`. -/
lemma aggWeight_def (γ : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') :
    aggWeight γ I j = ∑ i ∈ I j, γ i := rfl

/-- Evaluation formula for `aggWeight`. -/
@[simp, grind =] lemma aggWeight_apply (γ : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') :
    aggWeight γ I j = ∑ i ∈ I j, γ i := rfl

/-- Aggregated scenario cost on cluster `I j`:
`aggCost γ F I j = (aggWeight γ I j)⁻¹ * ∑ i ∈ I j, γ i * F i`. -/
noncomputable def aggCost (γ F : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') : ℝ :=
  (aggWeight γ I j)⁻¹ * ∑ i ∈ I j, γ i * F i

/-- Unfolding formula for `aggCost`. -/
lemma aggCost_def (γ F : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') :
    aggCost γ F I j = (aggWeight γ I j)⁻¹ * ∑ i ∈ I j, γ i * F i := rfl

/-- Evaluation formula for `aggCost`. -/
@[simp, grind =] lemma aggCost_apply (γ F : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') :
    aggCost γ F I j = (aggWeight γ I j)⁻¹ * ∑ i ∈ I j, γ i * F i := rfl

private lemma aggWeight_mul_aggCost {γ : Ω → ℝ} (hγ : ∀ ω, 0 ≤ γ ω)
    (F : Ω → ℝ) (I : Γ' → Finset Ω) (j : Γ') :
    aggWeight γ I j * aggCost γ F I j = ∑ i ∈ I j, γ i * F i :=
  Optimization.groupWeight_mul_groupRecourseObjective (q := fun ω (_ : Unit) ↦ F ω) hγ ()

/-- When `γ` is a probability distribution and `I` partitions `Ω`, `aggWeight γ I` is a
probability distribution on `Γ'`. -/
theorem isProbDist_aggWeight [Fintype Ω] [Fintype Γ'] {γ : Ω → ℝ} {I : Γ' → Finset Ω}
    (hγ : ProbabilityTheory.IsProbDist γ) (hI : Optimization.IsScenarioPartition I) :
    ProbabilityTheory.IsProbDist (aggWeight γ I) :=
  ⟨fun _ ↦ Finset.sum_nonneg fun i _ ↦ hγ.nonneg i,
    by simp_rw [aggWeight_apply]; rw [hI.sum_eq_sum γ, hγ.sum_eq_one]⟩

/-- Expected cost invariance under cluster aggregation (`\bar{F}_j = Fbar`). -/
theorem agg_expectation_eq [Fintype Ω] [Fintype Γ'] {γ : Ω → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (F : Ω → ℝ) {I : Γ' → Finset Ω}
    (hI : Optimization.IsScenarioPartition I) :
    ∑ j : Γ', aggWeight γ I j * aggCost γ F I j = ∑ i : Ω, γ i * F i := by
  rw [Finset.sum_congr rfl fun j _ ↦ aggWeight_mul_aggCost hγ.nonneg F I j,
    hI.sum_eq_sum (fun i ↦ γ i * F i)]

/-- Convexity lower bound on the aggregated CVaR objective (`\widetilde{g}^{\mathrm{agg}} \le g`):
replacing scenario costs within each cluster `I j` by their probability-weighted average
`aggCost γ F I j` never increases `sbsoCVaR` when `0 ≤ lam`. -/
theorem sbsoCVaR_agg_le [Fintype Ω] [Fintype Γ'] {γ : Ω → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ) {I : Γ' → Finset Ω}
    (hI : Optimization.IsScenarioPartition I) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) α lam z ≤ sbsoCVaR γ f α lam z := by
  have _ : Nonempty Ω := hγ.nonempty; have _ : Nonempty Γ' := hI.nonempty_index
  let vOrig : ℝ := ProbabilityTheory.finVaR γ α (f z)
  refine (sbsoCVaR_le_sbsoRUObj (isProbDist_aggWeight hγ hI) _ hα hlam z vOrig).trans ?_
  rw [sbsoRUObj_apply, sbsoCVaR_apply, agg_expectation_eq hγ (f z) hI]
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hcl : ∀ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vOrig) 0 ≤
      ∑ i ∈ I j, γ i * max (f z i - vOrig) 0 := fun j ↦ by
    have hw_nn : 0 ≤ aggWeight γ I j := Finset.sum_nonneg fun i _ ↦ hγ.nonneg i
    rw [mul_max_of_nonneg _ _ hw_nn, mul_zero, mul_sub, aggWeight_mul_aggCost hγ.nonneg,
      aggWeight_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine max_le (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ.nonneg i) (le_max_right _ _))
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hγ.nonneg i)
  have htail : ∑ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vOrig) 0 ≤
      ∑ i : Ω, γ i * max (f z i - vOrig) 0 :=
    (Finset.sum_le_sum fun j _ ↦ hcl j).trans_eq (hI.sum_eq_sum _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left htail h1α) _) hlam) _

/-- Two-sided approximation bound between the original and aggregated `sbsoCVaR` objectives:
`0 ≤ sbsoCVaR γ f - sbsoCVaR (aggWeight γ I) (aggCost γ f I) ≤
  lam * (1 - α)⁻¹ * ∑ j, ∑ i ∈ I j, γ i * |f z i - aggCost γ (f z) I j|`. -/
theorem abs_sbsoCVaR_sub_sbsoCVaR_agg_le [Fintype Ω] [Fintype Γ'] {γ : Ω → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ) {I : Γ' → Finset Ω}
    (hI : Optimization.IsScenarioPartition I) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    |sbsoCVaR γ f α lam z - sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) α lam z| ≤
      lam * (1 - α)⁻¹ * ∑ j : Γ', ∑ i ∈ I j, γ i * |f z i - aggCost γ (f z) I j| := by
  have _ : Nonempty Ω := hγ.nonempty
  rw [abs_of_nonneg (sub_nonneg.mpr (sbsoCVaR_agg_le hγ f hI hα hlam z))]
  let vAgg : ℝ := ProbabilityTheory.finVaR (aggWeight γ I) α (fun j ↦ aggCost γ (f z) I j)
  have hup := sbsoCVaR_le_sbsoRUObj hγ f hα hlam z vAgg
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hsub : sbsoRUObj γ f α lam z vAgg -
      sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) α lam z =
      lam * (1 - α)⁻¹ * (∑ i : Ω, γ i * max (f z i - vAgg) 0 -
        ∑ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vAgg) 0) := by
    rw [sbsoRUObj_apply, sbsoCVaR_apply, ← agg_expectation_eq hγ (f z) hI]; ring
  have hpt : ∀ j : Γ', ∀ i ∈ I j,
      max (f z i - vAgg) 0 - max (aggCost γ (f z) I j - vAgg) 0 ≤
        |f z i - aggCost γ (f z) I j| := fun j i _ ↦ by
    by_cases h1 : 0 ≤ f z i - vAgg <;> by_cases h2 : 0 ≤ aggCost γ (f z) I j - vAgg
    · rw [max_eq_left h1, max_eq_left h2]; exact (by ring_nf; exact le_abs_self _)
    · rw [max_eq_left h1, max_eq_right (le_of_not_ge h2), sub_zero]
      exact (by linarith : f z i - vAgg ≤ f z i - aggCost γ (f z) I j).trans (le_abs_self _)
    · rw [max_eq_right (le_of_not_ge h1), max_eq_left h2, zero_sub]
      linarith [abs_nonneg (f z i - aggCost γ (f z) I j)]
    · rw [max_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2), sub_zero]
      exact abs_nonneg _
  have hsum_le : ∑ i : Ω, γ i * max (f z i - vAgg) 0 -
      ∑ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vAgg) 0 ≤
      ∑ j : Γ', ∑ i ∈ I j, γ i * |f z i - aggCost γ (f z) I j| := by
    rw [← hI.sum_eq_sum (fun i ↦ γ i * max (f z i - vAgg) 0)]
    have hagg_sum : ∑ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vAgg) 0 =
        ∑ j : Γ', ∑ i ∈ I j, γ i * max (aggCost γ (f z) I j - vAgg) 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [aggWeight_apply, Finset.sum_mul]
    rw [hagg_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hpt j i hi) (hγ.nonneg i)
  calc sbsoCVaR γ f α lam z -
        sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) α lam z
      ≤ sbsoRUObj γ f α lam z vAgg -
          sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) α lam z := sub_le_sub_right hup _
    _ = lam * (1 - α)⁻¹ * (∑ i : Ω, γ i * max (f z i - vAgg) 0 -
          ∑ j : Γ', aggWeight γ I j * max (aggCost γ (f z) I j - vAgg) 0) := hsub
    _ ≤ lam * (1 - α)⁻¹ * ∑ j : Γ', ∑ i ∈ I j, γ i * |f z i - aggCost γ (f z) I j| :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hlam h1α)

/-- Concrete 4-scenario sanity check: with uniform weights, costs `![1, 2, 10, 10]`, `α = 1/2`,
`lam = 1`, and straddling clusters `{0, 2}` and `{1, 3}`, aggregated costs are `![11/2, 6]` and
`sbsoCVaR_agg = 47/4 < 63/4 = sbsoCVaR_orig`. -/
theorem agg_strict_drop_example :
    let γ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let f : Unit → Fin 4 → ℝ := fun _ ↦ ![1, 2, 10, 10]
    let I : Fin 2 → Finset (Fin 4) := fun j ↦ if j = 0 then {0, 2} else {1, 3}
    sbsoCVaR γ f (1 / 2) 1 () = 63 / 4 ∧
      sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) (1 / 2) 1 () = 47 / 4 ∧
      sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) (1 / 2) 1 () <
        sbsoCVaR γ f (1 / 2) 1 () := by
  intro γ f I
  have hγ : ProbabilityTheory.IsProbDist γ :=
    isProbDist_fin4_of_pos (fun i ↦ by fin_cases i <;> norm_num [γ]) (by norm_num [γ])
  have hI : Optimization.IsScenarioPartition I := ⟨fun j ↦ by fin_cases j <;> simp [I],
    fun j₁ j₂ hne ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp [I] at hne ⊢, fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [I]⟩; exact ⟨1, by simp [I]⟩;
      exact ⟨0, by simp [I]⟩; exact ⟨1, by simp [I]⟩]⟩
  have hv_orig : ProbabilityTheory.finVaR γ (1 / 2) (f ()) = 2 := by
    have hm : Monotone (f ()) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp [f]; norm_num)
    have hw : IsVaRIndex γ (1 / 2) 1 := by
      rw [isVaRIndex_iff, Fin.sum_univ_four, Fin.sum_univ_four]; norm_num [γ]
    rw [← eq_finVaR_of_isVaRIndex hγ ⟨by norm_num, by norm_num⟩ hm hw]; rfl
  have horig : sbsoCVaR γ f (1 / 2) 1 () = 63 / 4 := by
    rw [sbsoCVaR_apply, hv_orig, Fin.sum_univ_four, Fin.sum_univ_four]; norm_num [γ, f]
  have haw : ∀ j : Fin 2, aggWeight γ I j = 1 / 2 := fun j ↦ by
    fin_cases j <;> [change ∑ i ∈ ({0, 2} : Finset (Fin 4)), γ i = 1 / 2;
      change ∑ i ∈ ({1, 3} : Finset (Fin 4)), γ i = 1 / 2] <;>
      (rw [Finset.sum_pair (by decide)]; norm_num [γ])
  have hc : (fun j : Fin 2 ↦ aggCost γ (f ()) I j) = ![11 / 2, 6] := by
    ext j; fin_cases j
    · change (aggWeight γ I 0)⁻¹ * ∑ i ∈ ({0, 2} : Finset (Fin 4)), γ i * f () i = 11 / 2
      rw [haw 0, Finset.sum_pair (by decide)]; norm_num [γ, f]
    · change (aggWeight γ I 1)⁻¹ * ∑ i ∈ ({1, 3} : Finset (Fin 4)), γ i * f () i = 6
      rw [haw 1, Finset.sum_pair (by decide)]; norm_num [γ, f]
  have hv_agg : ProbabilityTheory.finVaR (aggWeight γ I) (1 / 2) (fun j ↦ aggCost γ (f ()) I j) =
      11 / 2 := by
    have hm : Monotone (fun j : Fin 2 ↦ aggCost γ (f ()) I j) := by
      rw [hc]; intro a b hab; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | norm_num
    have hw : IsVaRIndex (aggWeight γ I) (1 / 2) 0 := by
      rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, haw 0, haw 1]; norm_num
    rw [← eq_finVaR_of_isVaRIndex (isProbDist_aggWeight hγ hI) ⟨by norm_num, by norm_num⟩ hm hw]
    change (fun j : Fin 2 ↦ aggCost γ (f ()) I j) 0 = ![11 / 2, 6] 0; rw [hc]
  have hagg_eq :
      sbsoCVaR (aggWeight γ I) (fun y j ↦ aggCost γ (f y) I j) (1 / 2) 1 () = 47 / 4 := by
    rw [sbsoCVaR_apply, hv_agg]
    change (∑ j : Fin 2, aggWeight γ I j * (fun j ↦ aggCost γ (f ()) I j) j) + 1 * (11 / 2 +
      (1 - 1 / 2 : ℝ)⁻¹ * ∑ j : Fin 2,
        aggWeight γ I j * max ((fun j ↦ aggCost γ (f ()) I j) j - 11 / 2) 0) = 47 / 4
    rw [hc, Fin.sum_univ_two, Fin.sum_univ_two, haw 0, haw 1]; norm_num
  exact ⟨horig, hagg_eq, by rw [horig, hagg_eq]; norm_num⟩

/-- Lifting a partition `Cbar : Fin K → Finset Γ'` on aggregated clusters `I : Γ' → Finset Ω`
back to original scenario clusters on `Ω`: `remapCluster I Cbar k = (Cbar k).biUnion I`. -/
def remapCluster {Ω Γ' : Type*} [DecidableEq Ω] {K : ℕ}
    (I : Γ' → Finset Ω) (Cbar : Fin K → Finset Γ') (k : Fin K) : Finset Ω :=
  (Cbar k).biUnion I

/-- Lifting a valid partition `Cbar` along a scenario partition `I` produces a valid scenario
partition on `Ω`. -/
theorem isScenarioPartition_remapCluster {Ω Γ' : Type*} [DecidableEq Ω] {K : ℕ}
    {I : Γ' → Finset Ω} {Cbar : Fin K → Finset Γ'}
    (hI : Optimization.IsScenarioPartition I) (hCbar : Optimization.IsScenarioPartition Cbar) :
    Optimization.IsScenarioPartition (remapCluster I Cbar) := by
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hCbar.nonempty_group k; obtain ⟨ω, hω⟩ := hI.nonempty_group j
    exact ⟨ω, Finset.mem_biUnion.mpr ⟨j, hj, hω⟩⟩
  · dsimp only; rw [Finset.disjoint_left]; rintro ω hω₁ hω₂
    obtain ⟨j₁, hj₁, hωj₁⟩ := Finset.mem_biUnion.mp hω₁
    obtain ⟨j₂, hj₂, hωj₂⟩ := Finset.mem_biUnion.mp hω₂
    by_cases hj : j₁ = j₂
    · exact Finset.disjoint_left.mp (hCbar.disjoint hne) hj₁ (hj ▸ hj₂)
    · exact Finset.disjoint_left.mp (hI.disjoint hj) hωj₁ hωj₂
  · obtain ⟨j, hj⟩ := hI.exists_mem i; obtain ⟨k, hk⟩ := hCbar.exists_mem j
    exact ⟨k, Finset.mem_biUnion.mpr ⟨j, hk, hj⟩⟩

/-- The reduced cluster weights of `remapCluster I Cbar` coincide with the reduced cluster
weights of `Cbar` under `aggWeight γ I`. -/
theorem reducedWeight_remapCluster_eq {Ω Γ' : Type*} [DecidableEq Ω] {K : ℕ}
    (γ : Ω → ℝ) {I : Γ' → Finset Ω} (hI : Optimization.IsScenarioPartition I)
    (Cbar : Fin K → Finset Γ') (k : Fin K) :
    reducedWeight γ (remapCluster I Cbar) k = reducedWeight (aggWeight γ I) Cbar k := by
  rw [reducedWeight_apply, reducedWeight_apply, remapCluster,
    Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hI.disjoint hne]; rfl

end ObjectiveAggregation

/-! ### 5. Algorithm 1 (IPDSR) Trajectory Specification and Optimality (Section II.F) -/

section AlgorithmIPDSR

/-- Iterate of the IPDSR algorithm: scenario partition `partition`, representative map `rep` with
`rep k ∈ partition k`, and candidate decision `decision : Z`. -/
@[ext]
structure IPDSRIterate (Ω Z : Type*) (K : ℕ) where
  /-- Cluster partition `C : Fin K → Finset Ω` at the current iteration. -/
  partition : Fin K → Finset Ω
  /-- Representative scenario `rep k ∈ partition k` for each cluster `k`. -/
  rep : Fin K → Ω
  /-- Candidate first-stage decision `z*` evaluated on the reduced scenario set. -/
  decision : Z

/-- Single problem-driven scenario-reduction step of the IPDSR iteration from `cur` to `nxt`. -/
def IPDSRStep {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ) (Zset : Set Z)
    (α lam : ℝ) (cur nxt : IPDSRIterate (Fin N) Z K) : Prop :=
  ∃ (σ : Fin N ≃ Fin N) (N' : ℕ) (I : Fin N' → Finset (Fin N)) (Fbar : Fin N' → ℝ)
    (v : Fin N' → Fin N' → ℝ) (u n h : Fin N' → ℝ) (vZeta : ℝ)
    (Cbar : Fin K → Finset (Fin N')) (repBar : Fin K → Fin N'),
    Monotone ((fun i ↦ f cur.decision i) ∘ σ) ∧ Optimization.IsScenarioPartition I ∧
    (∀ j, Fbar j = aggCost (γ ∘ σ) ((fun i ↦ f cur.decision i) ∘ σ) I j) ∧ Monotone Fbar ∧
    RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v u n h vZeta ∧
    (∀ v' u' n' h' vZeta',
      RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v' u' n' h' vZeta' →
        ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
          (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v vZeta ≤
        ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
          (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v' vZeta') ∧
    Optimization.IsScenarioPartition Cbar ∧ StrictMono repBar ∧ (∀ k, repBar k ∈ Cbar k) ∧
    (∀ j, u j = if j ∈ Set.range repBar then 1 else 0) ∧
    (∀ i j, v i j = if ∃ k, i ∈ Cbar k ∧ repBar k = j then 1 else 0) ∧
    (∀ k, nxt.partition k = (remapCluster I Cbar k).image σ) ∧
    (∀ k, ∃ r ∈ I (repBar k), nxt.rep k = σ r) ∧ Optimization.IsScenarioPartition nxt.partition ∧
    (∀ k, nxt.rep k ∈ nxt.partition k) ∧ nxt.decision ∈ Zset ∧
    IsMinOn (fun z ↦ sbsoCVaRReduced γ nxt.partition nxt.rep f α lam z) Zset nxt.decision

/-- Unfolding formula for `IPDSRStep`. -/
lemma isIPDSRStep_def {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ) (Zset : Set Z)
    (α lam : ℝ) (cur nxt : IPDSRIterate (Fin N) Z K) : IPDSRStep γ f Zset α lam cur nxt =
      (∃ (σ : Fin N ≃ Fin N) (N' : ℕ) (I : Fin N' → Finset (Fin N)) (Fbar : Fin N' → ℝ)
        (v : Fin N' → Fin N' → ℝ) (u n h : Fin N' → ℝ) (vZeta : ℝ)
        (Cbar : Fin K → Finset (Fin N')) (repBar : Fin K → Fin N'),
        Monotone ((fun i ↦ f cur.decision i) ∘ σ) ∧ Optimization.IsScenarioPartition I ∧
        (∀ j, Fbar j = aggCost (γ ∘ σ) ((fun i ↦ f cur.decision i) ∘ σ) I j) ∧ Monotone Fbar ∧
        RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v u n h vZeta ∧
        (∀ v' u' n' h' vZeta',
          RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v' u' n' h' vZeta' →
            ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
              (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v vZeta ≤
            ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
              (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v' vZeta') ∧
        Optimization.IsScenarioPartition Cbar ∧ StrictMono repBar ∧ (∀ k, repBar k ∈ Cbar k) ∧
        (∀ j, u j = if j ∈ Set.range repBar then 1 else 0) ∧
        (∀ i j, v i j = if ∃ k, i ∈ Cbar k ∧ repBar k = j then 1 else 0) ∧
        (∀ k, nxt.partition k = (remapCluster I Cbar k).image σ) ∧
        (∀ k, ∃ r ∈ I (repBar k), nxt.rep k = σ r) ∧
        Optimization.IsScenarioPartition nxt.partition ∧ (∀ k, nxt.rep k ∈ nxt.partition k) ∧
        nxt.decision ∈ Zset ∧
        IsMinOn (fun z ↦ sbsoCVaRReduced γ nxt.partition nxt.rep f α lam z)
          Zset nxt.decision) := rfl

/-- Characterization of `IPDSRStep`. -/
@[grind =]
lemma isIPDSRStep_iff {N K : ℕ} {Z : Type*} {γ : Fin N → ℝ} {f : Z → Fin N → ℝ} {Zset : Set Z}
    {α lam : ℝ} {cur nxt : IPDSRIterate (Fin N) Z K} : IPDSRStep γ f Zset α lam cur nxt ↔
      ∃ (σ : Fin N ≃ Fin N) (N' : ℕ) (I : Fin N' → Finset (Fin N)) (Fbar : Fin N' → ℝ)
        (v : Fin N' → Fin N' → ℝ) (u n h : Fin N' → ℝ) (vZeta : ℝ)
        (Cbar : Fin K → Finset (Fin N')) (repBar : Fin K → Fin N'),
        Monotone ((fun i ↦ f cur.decision i) ∘ σ) ∧ Optimization.IsScenarioPartition I ∧
        (∀ j, Fbar j = aggCost (γ ∘ σ) ((fun i ↦ f cur.decision i) ∘ σ) I j) ∧ Monotone Fbar ∧
        RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v u n h vZeta ∧
        (∀ v' u' n' h' vZeta',
          RepairedIPDSRMIPFeasible (aggWeight (γ ∘ σ) I) Fbar α K v' u' n' h' vZeta' →
            ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
              (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v vZeta ≤
            ipdsrMipObj (aggWeight (γ ∘ σ) I) Fbar α lam
              (ProbabilityTheory.finVaR (aggWeight (γ ∘ σ) I) α Fbar) v' vZeta') ∧
        Optimization.IsScenarioPartition Cbar ∧ StrictMono repBar ∧ (∀ k, repBar k ∈ Cbar k) ∧
        (∀ j, u j = if j ∈ Set.range repBar then 1 else 0) ∧
        (∀ i j, v i j = if ∃ k, i ∈ Cbar k ∧ repBar k = j then 1 else 0) ∧
        (∀ k, nxt.partition k = (remapCluster I Cbar k).image σ) ∧
        (∀ k, ∃ r ∈ I (repBar k), nxt.rep k = σ r) ∧
        Optimization.IsScenarioPartition nxt.partition ∧ (∀ k, nxt.rep k ∈ nxt.partition k) ∧
        nxt.decision ∈ Zset ∧
        IsMinOn (fun z ↦ sbsoCVaRReduced γ nxt.partition nxt.rep f α lam z) Zset nxt.decision :=
  Iff.rfl

/-- Complete specification of an IPDSR trajectory `states : Fin (M + 1) → IPDSRIterate` with
initial partition `states 0`, `M` `IPDSRStep` updates, and final selection `bestIdx` minimizing
`sbsoCVaR` over all visited candidate decisions. -/
def IsIPDSRTrajectory {N K M : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ)
    (Zset : Set Z) (α lam : ℝ) (states : Fin (M + 1) → IPDSRIterate (Fin N) Z K)
    (bestIdx : Fin (M + 1)) : Prop :=
  Optimization.IsScenarioPartition (states 0).partition ∧
  (∀ k : Fin K, (states 0).rep k ∈ (states 0).partition k) ∧ (states 0).decision ∈ Zset ∧
  IsMinOn (fun z ↦ sbsoCVaRReduced γ (states 0).partition (states 0).rep f α lam z) Zset
    (states 0).decision ∧
  (∀ κ : Fin M, IPDSRStep γ f Zset α lam (states κ.castSucc) (states κ.succ)) ∧
  (∀ t : Fin (M + 1),
    sbsoCVaR γ f α lam (states bestIdx).decision ≤ sbsoCVaR γ f α lam (states t).decision)

/-- Unfolding formula for `IsIPDSRTrajectory`. -/
lemma isIPDSRTrajectory_def {N K M : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ)
    (Zset : Set Z) (α lam : ℝ) (states : Fin (M + 1) → IPDSRIterate (Fin N) Z K)
    (bestIdx : Fin (M + 1)) : IsIPDSRTrajectory γ f Zset α lam states bestIdx =
      (Optimization.IsScenarioPartition (states 0).partition ∧
      (∀ k : Fin K, (states 0).rep k ∈ (states 0).partition k) ∧ (states 0).decision ∈ Zset ∧
      IsMinOn (fun z ↦ sbsoCVaRReduced γ (states 0).partition (states 0).rep f α lam z) Zset
        (states 0).decision ∧
      (∀ κ : Fin M, IPDSRStep γ f Zset α lam (states κ.castSucc) (states κ.succ)) ∧
      (∀ t : Fin (M + 1), sbsoCVaR γ f α lam (states bestIdx).decision ≤
        sbsoCVaR γ f α lam (states t).decision)) := rfl

/-- Characterization of `IsIPDSRTrajectory`. -/
@[grind =]
lemma isIPDSRTrajectory_iff {N K M : ℕ} {Z : Type*} {γ : Fin N → ℝ} {f : Z → Fin N → ℝ}
    {Zset : Set Z} {α lam : ℝ} {states : Fin (M + 1) → IPDSRIterate (Fin N) Z K}
    {bestIdx : Fin (M + 1)} : IsIPDSRTrajectory γ f Zset α lam states bestIdx ↔
      Optimization.IsScenarioPartition (states 0).partition ∧
      (∀ k : Fin K, (states 0).rep k ∈ (states 0).partition k) ∧ (states 0).decision ∈ Zset ∧
      IsMinOn (fun z ↦ sbsoCVaRReduced γ (states 0).partition (states 0).rep f α lam z) Zset
        (states 0).decision ∧
      (∀ κ : Fin M, IPDSRStep γ f Zset α lam (states κ.castSucc) (states κ.succ)) ∧
      (∀ t : Fin (M + 1), sbsoCVaR γ f α lam (states bestIdx).decision ≤
        sbsoCVaR γ f α lam (states t).decision) := Iff.rfl

/-- Best-iterate optimality along any IPDSR trajectory: `states bestIdx` achieves the minimum
original-problem `optimalityGap` among all iterates `states t` (`t : Fin (M + 1)`), and lies in
`Zset`. -/
theorem ipdsr_best_minimizes_optimalityGap {N K M : ℕ} {Z : Type*} {γ : Fin N → ℝ}
    {f : Z → Fin N → ℝ} {Zset : Set Z} {α lam : ℝ}
    {states : Fin (M + 1) → IPDSRIterate (Fin N) Z K} {bestIdx : Fin (M + 1)}
    (htraj : IsIPDSRTrajectory γ f Zset α lam states bestIdx) (zStarXi : Z) :
    (states bestIdx).decision ∈ Zset ∧
      ∀ t : Fin (M + 1),
        optimalityGap γ f α lam (states bestIdx).decision zStarXi ≤
          optimalityGap γ f α lam (states t).decision zStarXi := by
  rcases htraj with ⟨_, _, h0mem, _, hstep, hbest⟩
  refine ⟨?_, fun t ↦ sub_le_sub_right (hbest t) _⟩
  rcases Fin.eq_zero_or_eq_succ bestIdx with rfl | ⟨κ, rfl⟩
  · exact h0mem
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hconj⟩ := (isIPDSRStep_iff).mp (hstep κ)
    rcases hconj with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩; exact hmem

/-- Non-vacuous finite `N = 4, K = 2, M = 1` witness inhabiting `IsIPDSRTrajectory` on a
two-decision space `Z = Fin 2` where the IPDSR step strictly changes the scenario partition
(`({0, 2}, {1, 3})` to `({0, 1}, {2, 3})`), the representative pair, and the candidate decision. -/
theorem exists_ipdsr_fin4_witness :
    ∃ (γ : Fin 4 → ℝ) (f : Fin 2 → Fin 4 → ℝ) (Zset : Set (Fin 2)) (α lam : ℝ)
      (states : Fin 2 → IPDSRIterate (Fin 4) (Fin 2) 2) (bestIdx : Fin 2),
      ProbabilityTheory.IsProbDist γ ∧ (∀ i : Fin 4, 0 < γ i) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧ IsIPDSRTrajectory γ f Zset α lam states bestIdx ∧
      (states 0).partition ≠ (states 1).partition ∧ (states 0).decision ≠ (states 1).decision := by
  let γ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  let f : Fin 2 → Fin 4 → ℝ := fun z ↦ if z = 0 then ![1, 1, 5, 5] else ![1, 1, 10, 10]
  let Zset : Set (Fin 2) := Set.univ; let α : ℝ := 1 / 2; let lam : ℝ := 1
  let s0 : IPDSRIterate (Fin 4) (Fin 2) 2 := ⟨fun k ↦ if k = 0 then {0, 2} else {1, 3}, ![0, 1], 1⟩
  let s1 : IPDSRIterate (Fin 4) (Fin 2) 2 := ⟨fun k ↦ if k = 0 then {0, 1} else {2, 3}, ![0, 2], 0⟩
  let states : Fin 2 → IPDSRIterate (Fin 4) (Fin 2) 2 := ![s0, s1]
  have hγ_pos : ∀ i : Fin 4, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ := isProbDist_fin4_of_pos hγ_pos (by norm_num [γ])
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hP0 : Optimization.IsScenarioPartition s0.partition := ⟨fun k ↦ by fin_cases k <;> simp [s0],
    fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [s0] at hne ⊢, fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [s0]⟩; exact ⟨1, by simp [s0]⟩;
      exact ⟨0, by simp [s0]⟩; exact ⟨1, by simp [s0]⟩]⟩
  have hP1 : Optimization.IsScenarioPartition s1.partition := ⟨fun k ↦ by fin_cases k <;> simp [s1],
    fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [s1] at hne ⊢, fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [s1]⟩; exact ⟨0, by simp [s1]⟩;
      exact ⟨1, by simp [s1]⟩; exact ⟨1, by simp [s1]⟩]⟩
  have hmin0 :
      IsMinOn (fun z ↦ sbsoCVaRReduced γ s0.partition s0.rep f α lam z) Zset s0.decision := by
    intro z _; have hval : ∀ y k, f y (s0.rep k) = 1 := fun y k ↦ by
      fin_cases y <;> fin_cases k <;> norm_num [f, s0]
    change sbsoCVaRReduced γ s0.partition s0.rep f α lam s0.decision ≤
      sbsoCVaRReduced γ s0.partition s0.rep f α lam z
    rw [sbsoCVaRReduced_apply, sbsoCVaRReduced_apply]; simp_rw [hval]; exact le_rfl
  have hmin1 :
      IsMinOn (fun z ↦ sbsoCVaRReduced γ s1.partition s1.rep f α lam z) Zset s1.decision := by
    intro z _; fin_cases z
    · exact le_rfl
    · exact sbsoCVaR_mono_f (Z := Unit) (f₁ := fun _ k ↦ f 0 (s1.rep k))
        (f₂ := fun _ k ↦ f 1 (s1.rep k)) (isProbDist_reducedWeight hγ hP1) hα (by norm_num [lam]) ()
        fun k ↦ by fin_cases k <;> norm_num [s1, f]
  have hstep : ∀ κ : Fin 1, IPDSRStep γ f Zset α lam (states κ.castSucc) (states κ.succ) := by
    intro κ; have hκ0 : κ = 0 := Fin.ext (by omega); subst hκ0
    let I : Fin 2 → Finset (Fin 4) := fun j ↦ if j = 0 then {0, 1} else {2, 3}
    let Fbar : Fin 2 → ℝ := ![1, 10]; let Cbar : Fin 2 → Finset (Fin 2) := fun k ↦ {k}
    let repBar : Fin 2 → Fin 2 := id; let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let u : Fin 2 → ℝ := ![1, 1]; let n : Fin 2 → ℝ := ![1, 0]; let h : Fin 2 → ℝ := ![0, 0]
    have haw : ∀ j : Fin 2, aggWeight (γ ∘ Equiv.refl (Fin 4)) I j = 1 / 2 := fun j ↦ by
      fin_cases j <;> [change ∑ i ∈ ({0, 1} : Finset (Fin 4)), γ i = 1 / 2;
        change ∑ i ∈ ({2, 3} : Finset (Fin 4)), γ i = 1 / 2] <;>
        (rw [Finset.sum_pair (by decide)]; norm_num [γ])
    have hm_agg : ProbabilityTheory.IsProbDist (aggWeight (γ ∘ Equiv.refl (Fin 4)) I) :=
      ⟨fun j ↦ by rw [haw j]; norm_num, by rw [Fin.sum_univ_two, haw 0, haw 1]; norm_num⟩
    have hm_Fbar : Monotone Fbar := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [Fbar] at hab ⊢ <;> norm_num [Fbar] at *
    have hvXi : ProbabilityTheory.finVaR (aggWeight (γ ∘ Equiv.refl (Fin 4)) I) α Fbar = 1 :=
      (eq_finVaR_of_isVaRIndex (idx := 0) hm_agg ⟨hα.1, hα.2.le⟩ hm_Fbar (by
        rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, haw 0, haw 1]; norm_num [α])).symm
    have hu_eq : ∀ j, u j = if j ∈ Set.range repBar then 1 else 0 := fun j ↦ by
      fin_cases j <;> simp [u, repBar]
    have hv_eq : ∀ i j, v i j = if ∃ k, i ∈ Cbar k ∧ repBar k = j then 1 else 0 := fun i j ↦ by
      have hex : (∃ k : Fin 2, i ∈ Cbar k ∧ repBar k = j) ↔ i = j :=
        ⟨fun ⟨k, hk, hkj⟩ ↦ (Finset.mem_singleton.mp hk).trans hkj,
          fun hij ↦ ⟨j, hij ▸ Finset.mem_singleton_self j, rfl⟩⟩
      rw [show v i j = if i = j then 1 else 0 from rfl, if_congr hex.symm rfl rfl]
    refine (isIPDSRStep_iff).mpr ⟨Equiv.refl (Fin 4), 2, I, Fbar, v, u, n, h, 1, Cbar, repBar,
      ?_, hP1, ?_, hm_Fbar, ?_, ?_, Optimization.isScenarioPartition_singletonPartition (Fin 2),
      strictMono_id, fun k ↦ Finset.mem_singleton_self k, hu_eq, hv_eq, ?_, ?_, hP1,
      fun k ↦ by fin_cases k <;> simp [states, s1], trivial, hmin1⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | (dsimp [states, s0, f]; norm_num)
    · intro j; fin_cases j <;>
        [change (1 : ℝ) = (aggWeight (γ ∘ Equiv.refl (Fin 4)) I 0)⁻¹ *
          ∑ i ∈ ({0, 1} : Finset (Fin 4)), γ i * f 1 i;
         change (10 : ℝ) = (aggWeight (γ ∘ Equiv.refl (Fin 4)) I 1)⁻¹ *
          ∑ i ∈ ({2, 3} : Finset (Fin 4)), γ i * f 1 i] <;>
        (rw [haw _, Finset.sum_pair (by decide)]; norm_num [γ, f])
    · refine (repairedIPDSRMIPFeasible_iff_partition hm_agg v u n h 1).mpr
        ⟨Cbar, repBar, 0, Optimization.isScenarioPartition_singletonPartition (Fin 2),
          strictMono_id, fun k ↦ Finset.mem_singleton_self k, hu_eq, hv_eq, ?_,
          fun j ↦ by fin_cases j <;> simp [repBar, n], fun j ↦ ?_, by norm_num [repBar, Fbar]⟩
      · rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, reducedWeight_apply,
          reducedWeight_apply, show Cbar 0 = {0} from rfl, show Cbar 1 = {1} from rfl,
          Finset.sum_singleton, Finset.sum_singleton, haw 0, haw 1]; norm_num [α]
      · have hnex : ¬ ∃ k < (0 : Fin 2), repBar k = j := fun ⟨k, hk, _⟩ ↦ Fin.not_lt_zero k hk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnex]; fin_cases j <;> rfl
    · intro v' u' n' h' vZeta' _
      have h0 : ipdsrMipObj (aggWeight (γ ∘ Equiv.refl (Fin 4)) I) Fbar α lam
          (ProbabilityTheory.finVaR (aggWeight (γ ∘ Equiv.refl (Fin 4)) I) α Fbar) v 1 = 0 := by
        rw [ipdsrMipObj_apply, hvXi, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
        norm_num [v, Fbar, lam]
      rw [h0, ipdsrMipObj_apply]; exact abs_nonneg _
    · intro k; fin_cases k <;> simp [states, s1, remapCluster, I, Cbar]
    · intro k; fin_cases k <;> [exact ⟨0, by simp [I, repBar], rfl⟩;
        exact ⟨2, by simp [I, repBar], rfl⟩]
  refine ⟨γ, f, Zset, α, lam, states, 1, hγ, hγ_pos, hα, by norm_num [lam],
    (isIPDSRTrajectory_iff).mpr ⟨hP0, fun k ↦ by fin_cases k <;> simp [states, s0], trivial,
      hmin0, hstep, fun t ↦ by
        fin_cases t
        · exact sbsoCVaR_mono_f hγ hα (by norm_num [lam]) ()
            (f₁ := fun _ ↦ f 0) (f₂ := fun _ ↦ f 1) fun i ↦ by fin_cases i <;> norm_num [f]
        · exact le_rfl⟩,
    fun hpart ↦ by
      have hmem : (2 : Fin 4) ∈ (states 0).partition 0 := by simp [states, s0]
      rw [hpart] at hmem; simp [states, s1] at hmem,
    by decide⟩
end AlgorithmIPDSR
end Papers.arxiv_2510_15251
