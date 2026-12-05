module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Steffen and Mark Cannon, "Deep Learning Model Predictive Control for Deep Brain
Stimulation in Parkinson's Disease", arXiv:2504.00618v2 (2025-09-07),
https://arxiv.org/abs/2504.00618v2. Original paper copyright (c) 2025 Sebastian Steffen and Mark
Cannon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2504.00618/README.md.
-/

public import Papers.arxiv_2504_00618.IcnnCalculus
public import Papers.arxiv_2504_00618.ProblemFormulation
public import Papers.arxiv_2504_00618.StimulationAndBaselines

/-!
# Difference-of-ICNN Tube MPC, Convex Optimization, Algorithm 1, and Errata

Lean 4 formalization of Sections III.B and III.C of Sebastian Steffen and Mark Cannon,
*Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease*
(`arXiv:2504.00618v2`), covering:

1. **DC-ICNN tube linearization bounds** (`\label{eq:upper_bound}`, `\label{eq:lower_bound}`):
   upper and lower tube right-hand sides `tubeUpperRhs`, `tubeLowerRhs`, tube constraint predicate
   `IsTubeBounds`, exact nominal agreement (`tubeUpperRhs_self`, `tubeLowerRhs_self`), guaranteed
   non-empty interval ordering (`tubeLowerRhs_le_tubeUpperRhs`), rigorous disturbance-set tube
   soundness (`mem_tube_of_isTubeBounds`), and convexity of the linearized tube constraints
   (`convexOn_tubeUpperRhs`, `convexOn_neg_tubeLowerRhs`, `convex_isTubeBounds`).
2. **Worst-case MPC objective and indexing erratum** (`\label{eqn:dcnn_cost}`):
   `dcnnWorstStageCost`, exact attainment at the upper tube endpoint `sMax`
   (`isGreatest_stageCost_image`, `dcnnWorstStageCost_eq_at_sMax`), the `N`-step horizon objective
   `dcnnCost` / `dcnnClosedFormCost`, convexity and strict convexity in `u`, and formal analysis
   of the `(N + 1)`-vs-`N` horizon summation indexing mismatch in Eq. `(8)`
   (`dcnnCost_printed_vs_repaired_mismatch`).
3. **Constrained convex Tube MPC program and Algorithm 1** (`\label{eq:optimal_u}`,
   `\label{alg:dcnn_tmpc}`): output-tube containment, admissibility (`IsDcnnTmpcFeasible`),
   convexity and compactness of the feasible set, existence of an optimal solution and uniqueness of
   the optimal control sequence `uStar` for `R > 0` (`exists_dcnnTmpc_optimal`,
   `unique_u_of_isMinOn_dcnnTmpc`), nominal update (`dcnnNomUpdate`), inner-iteration recursive
   feasibility and monotone cost descent (`alg1_update_feasible`, `alg1_update_cost_le`), and a
   formal counterexample and repair for the printed stopping-criterion sign (`alg1PrintedDeltaJ`,
   `alg1RepairedDeltaJ`, `alg1Printed_premature_exit`).
4. **Concrete non-degenerate `Fin 2` intended-domain witness**: `exists_dcnnTmpc_fin2_witness`.

## Main declarations

- `Dynamics.tubeUpperRhs`, `Dynamics.tubeUpperRhs_def`, `Dynamics.tubeLowerRhs`,
  `Dynamics.tubeLowerRhs_def`, `Dynamics.tubeUpperRhs_self`, `Dynamics.tubeLowerRhs_self`,
  `Dynamics.tubeLowerRhs_le_tubeUpperRhs`, `Dynamics.convexOn_tubeUpperRhs`,
  `Dynamics.convexOn_neg_tubeLowerRhs`, `Dynamics.IsTubeBounds`, `Dynamics.isTubeBounds_def`,
  `Dynamics.isTubeBounds_iff`, `Dynamics.tubeBounds_nominal_mem`,
  `Dynamics.mem_tube_of_isTubeBounds`, `Dynamics.convex_isTubeBounds`.
- `Dynamics.dcnnWorstStageCost`, `Dynamics.dcnnWorstStageCost_def`,
  `Dynamics.isGreatest_stageCost_image`, `Dynamics.dcnnWorstStageCost_eq_at_sMax`,
  `Dynamics.dcnnCost`, `Dynamics.dcnnCost_def`, `Dynamics.dcnnClosedFormCost`,
  `Dynamics.dcnnClosedFormCost_def`, `Dynamics.dcnnCost_eq_closedForm`,
  `Dynamics.convexOn_dcnnClosedFormCost`, `Dynamics.strictConvexOn_u_dcnnClosedFormCost`,
  `Dynamics.dcnnCost_printed_vs_repaired_mismatch`.
- `Dynamics.IsDcnnTmpcFeasible`, `Dynamics.isDcnnTmpcFeasible_def`,
  `Dynamics.isDcnnTmpcFeasible_iff`, `Dynamics.convex_dcnnTmpcFeasible`,
  `Dynamics.isClosed_dcnnTmpcFeasible`, `Dynamics.isCompact_dcnnTmpcFeasible`,
  `Dynamics.exists_dcnnTmpc_optimal`, `Dynamics.unique_u_of_isMinOn_dcnnTmpc`,
  `Dynamics.dcnnNomUpdate`, `Dynamics.dcnnNomUpdate_def`, `Dynamics.alg1_update_feasible`,
  `Dynamics.alg1_update_cost_le`, `Dynamics.alg1InitCost`, `Dynamics.alg1PrintedDeltaJ`,
  `Dynamics.alg1PrintedContinue`, `Dynamics.alg1RepairedDeltaJ`, `Dynamics.alg1RepairedContinue`,
  `Dynamics.alg1Printed_premature_exit`, `Dynamics.alg1Repaired_continues_of_descent`.
- `Dynamics.exists_dcnnTmpc_fin2_witness`.

## Source correspondence

- `\label{eq:upper_bound}` and `\label{eq:lower_bound}` (Eqs. (6)–(7), Section III.B):
  `tubeUpperRhs`, `tubeLowerRhs`, `IsTubeBounds`, `mem_tube_of_isTubeBounds`,
  `convex_isTubeBounds`.
- `\label{eqn:dcnn_cost}` (Eq. (8), Section III.C): `dcnnWorstStageCost`,
  `dcnnWorstStageCost_eq_at_sMax`, `dcnnCost`, `dcnnClosedFormCost`,
  `dcnnCost_printed_vs_repaired_mismatch`.
- `\label{eq:optimal_u}` (Eq. (9), Section III.C): `IsDcnnTmpcFeasible`,
  `convex_dcnnTmpcFeasible`, `isCompact_dcnnTmpcFeasible`, `exists_dcnnTmpc_optimal`,
  `unique_u_of_isMinOn_dcnnTmpc`.
- `\label{alg:dcnn_tmpc}` (Algorithm 1, Section III.C): `dcnnNomUpdate`, `alg1_update_feasible`,
  `alg1_update_cost_le`, `alg1PrintedDeltaJ`, `alg1RepairedDeltaJ`, `alg1Printed_premature_exit`.

## Formalization notes

1. `\label{eqn:dcnn_cost}` (Eq. (8), lines 193–196): sums `i = 0..N` (`N + 1` terms) even though
   `\vec{y}^0_k` has `N` entries (`y^0_{k+1}, ..., y^0_{k+N}`) and `\vec{u}^0_k` has `N` entries
   (`u^0_k, ..., u^0_{k+N-1}`), matching the constraint range `i ∈ {0, ..., N - 1}` at line 218
   (and the parallel `-1` output-index shift `y^0_{k+i} + \mathbb{S}_{k+i} \subseteq \mathbb{Y}`
   at line 210; see `dcnnCost_printed_vs_repaired_mismatch` and `IsDcnnTmpcFeasible`).
2. `\label{alg:dcnn_tmpc}` (Algorithm 1, lines 229–235): initializes `J_0 ← 10^6`, `ΔJ ← 10^6` and
   updates `ΔJ ← J_j - J_{j-1}` inside `while ΔJ > ΔJ_{min}`. For any descending first step
   `J_1 < 10^6` and any `ΔJ_{min} ≥ 0`, `ΔJ = J_1 - 10^6 < 0 ≤ ΔJ_{min}` causes termination after
   one iteration (`alg1Printed_premature_exit`). Using `J_{j-1} - J_j` (`alg1RepairedDeltaJ`)
   measures genuine cost decrease (`alg1Repaired_continues_of_descent`).
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2504_00618

namespace Dynamics

private lemma continuous_ficnn_evalScalar_relu {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : _root_.Optimization.Ficnn nIn 1 width) :
    Continuous (net.evalScalar Real.relu) := by
  have hhid : ∀ l : Fin (k + 1),
      Continuous (fun x : Fin nIn → ℝ ↦ net.evalHidden Real.relu x l) := by
    intro l
    induction l using Fin.induction with
    | zero =>
      refine continuous_pi fun i ↦ ?_
      rw [show (fun x ↦ net.evalHidden Real.relu x 0 i) =
          fun x ↦ Real.relu ((net.firstSkip *ᵥ x + net.firstBias) i) from funext fun _ ↦ rfl]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      fun_prop
    | succ l ih =>
      refine continuous_pi fun i ↦ ?_
      have hfn : (fun x ↦ net.evalHidden Real.relu x l.succ i) =
          fun x ↦ Real.relu ((net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc +
            net.interSkip l *ᵥ x + net.interBias l) i) := funext fun x ↦ by
        rw [_root_.Optimization.Ficnn.evalHidden_succ]
      rw [hfn]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      have hih : ∀ r, Continuous (fun x ↦ net.evalHidden Real.relu x l.castSucc r) :=
        fun r ↦ (continuous_apply r).comp ih
      fun_prop
  rw [show net.evalScalar Real.relu =
      fun x ↦ (net.outWeight *ᵥ net.evalHidden Real.relu x (Fin.last k) +
        net.outSkip *ᵥ x + net.outBias) 0 from funext fun _ ↦ rfl]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hlast : ∀ r, Continuous (fun x ↦ net.evalHidden Real.relu x (Fin.last k) r) :=
    fun r ↦ (continuous_apply r).comp (hhid (Fin.last k))
  fun_prop

/-! ### 1. Section III.B: Tube Linearization Bounds, Soundness, and Convexity -/

section TubeBounds

/-- Right-hand side of the DC-ICNN upper tube linearization bound at step `i`:
`f_{i,1}(z, u) - f_{i,2}(z, u0) - f'_{i,2}(z, u0) (u - u0) + wMax - y0`. -/
noncomputable def tubeUpperRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 wMax : ℝ) : ℝ :=
  p.evalPos (predictorInput z u i) - p.evalNeg (predictorInput z u0 i) -
    dotProduct (p.negControlGrad z u0) (horizonSlice (u - u0) i) + wMax - y0

theorem tubeUpperRhs_def {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 wMax : ℝ) :
    tubeUpperRhs p z u0 u y0 wMax =
      p.evalPos (predictorInput z u i) - p.evalNeg (predictorInput z u0 i) -
        dotProduct (p.negControlGrad z u0) (horizonSlice (u - u0) i) + wMax - y0 :=
  rfl

/-- Right-hand side of the DC-ICNN lower tube linearization bound at step `i`:
`-f_{i,2}(z, u) + f_{i,1}(z, u0) + f'_{i,1}(z, u0) (u - u0) + wMin - y0`. -/
noncomputable def tubeLowerRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 wMin : ℝ) : ℝ :=
  -p.evalNeg (predictorInput z u i) + p.evalPos (predictorInput z u0 i) +
    dotProduct (p.posControlGrad z u0) (horizonSlice (u - u0) i) + wMin - y0

theorem tubeLowerRhs_def {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 wMin : ℝ) :
    tubeLowerRhs p z u0 u y0 wMin =
      -p.evalNeg (predictorInput z u i) + p.evalPos (predictorInput z u0 i) +
        dotProduct (p.posControlGrad z u0) (horizonSlice (u - u0) i) + wMin - y0 :=
  rfl

/-- At `u = u0` and nominal prediction `y0 = p.eval (predictorInput z u0 i)`, `tubeUpperRhs` equals
`wMax`. -/
theorem tubeUpperRhs_self {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (wMax : ℝ) :
    tubeUpperRhs p z u0 u0 (p.eval (predictorInput z u0 i)) wMax = wMax := by
  have hzero : horizonSlice (u0 - u0) i = 0 := by ext j; simp
  rw [tubeUpperRhs_def, hzero, dotProduct_zero, IcnnPair.eval_apply]
  ring

/-- At `u = u0` and nominal prediction `y0 = p.eval (predictorInput z u0 i)`, `tubeLowerRhs` equals
`wMin`. -/
theorem tubeLowerRhs_self {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (wMin : ℝ) :
    tubeLowerRhs p z u0 u0 (p.eval (predictorInput z u0 i)) wMin = wMin := by
  have hzero : horizonSlice (u0 - u0) i = 0 := by ext j; simp
  rw [tubeLowerRhs_def, hzero, dotProduct_zero, IcnnPair.eval_apply]
  ring

/-- Tight sandwiching of the true DC prediction error between `tubeLowerRhs` and `tubeUpperRhs`:
whenever `p.IsConvex`, `tubeLowerRhs` lies below `p.eval(u) + wMin - y0` and `p.eval(u) + wMax - y0`
lies below `tubeUpperRhs`. -/
theorem tube_eval_sandwich {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 wMin wMax : ℝ) :
    tubeLowerRhs p z u0 u y0 wMin ≤ p.eval (predictorInput z u i) + wMin - y0 ∧
      p.eval (predictorInput z u i) + wMax - y0 ≤ tubeUpperRhs p z u0 u y0 wMax := by
  have hpos := p.evalPos_control_subgrad_le hp z u0 u
  have hneg := p.evalNeg_control_subgrad_le hp z u0 u
  rw [tubeLowerRhs_def, tubeUpperRhs_def, IcnnPair.eval_apply]
  constructor <;> linarith

/-- Whenever `p.IsConvex` and `wMin ≤ wMax`, `tubeLowerRhs ≤ tubeUpperRhs` holds for all `u`. -/
theorem tubeLowerRhs_le_tubeUpperRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) (y0 : ℝ) {wMin wMax : ℝ}
    (hw : wMin ≤ wMax) :
    tubeLowerRhs p z u0 u y0 wMin ≤ tubeUpperRhs p z u0 u y0 wMax := by
  obtain ⟨hl, hu⟩ := tube_eval_sandwich p hp z u0 u y0 wMin wMax
  linarith

/-- Global convexity of `u ↦ tubeUpperRhs p z u0 u y0 wMax` whenever `p.IsConvex`. -/
theorem convexOn_tubeUpperRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (y0 wMax : ℝ) :
    ConvexOn ℝ Set.univ (fun u ↦ tubeUpperRhs p z u0 u y0 wMax) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hpos_conv :=
    (p.convexOn_evalPos hp).2 (Set.mem_univ (predictorInput z u₁ i))
      (Set.mem_univ (predictorInput z u₂ i)) ha hb hab
  rw [← predictorInput_convexCombo z u₁ u₂ hab i] at hpos_conv
  have hdot :
      dotProduct (p.negControlGrad z u0) (horizonSlice ((a • u₁ + b • u₂) - u0) i) =
        a * dotProduct (p.negControlGrad z u0) (horizonSlice (u₁ - u0) i) +
          b * dotProduct (p.negControlGrad z u0) (horizonSlice (u₂ - u0) i) := by
    have hslice : horizonSlice ((a • u₁ + b • u₂) - u0) i =
        a • horizonSlice (u₁ - u0) i + b • horizonSlice (u₂ - u0) i := by
      ext j
      simp only [horizonSlice_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * u₁ _ + b * u₂ _ - u0 _ = a * u₁ _ + b * u₂ _ - (a + b) * u0 _ := by rw [hab, one_mul]
        _ = a * (u₁ _ - u0 _) + b * (u₂ _ - u0 _) := by ring
    rw [hslice, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcneg : p.evalNeg (predictorInput z u0 i) =
      a * p.evalNeg (predictorInput z u0 i) + b * p.evalNeg (predictorInput z u0 i) := by
    rw [← add_mul, hab, one_mul]
  have hcw : wMax - y0 = a * (wMax - y0) + b * (wMax - y0) := by
    rw [← add_mul, hab, one_mul]
  simp only [tubeUpperRhs_def, smul_eq_mul] at hpos_conv ⊢
  linarith

/-- Global convexity of `u ↦ -tubeLowerRhs p z u0 u y0 wMin` (concavity of `tubeLowerRhs`)
whenever `p.IsConvex`. -/
theorem convexOn_neg_tubeLowerRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (y0 wMin : ℝ) :
    ConvexOn ℝ Set.univ (fun u ↦ -tubeLowerRhs p z u0 u y0 wMin) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hneg_conv :=
    (p.convexOn_evalNeg hp).2 (Set.mem_univ (predictorInput z u₁ i))
      (Set.mem_univ (predictorInput z u₂ i)) ha hb hab
  rw [← predictorInput_convexCombo z u₁ u₂ hab i] at hneg_conv
  have hdot :
      dotProduct (p.posControlGrad z u0) (horizonSlice ((a • u₁ + b • u₂) - u0) i) =
        a * dotProduct (p.posControlGrad z u0) (horizonSlice (u₁ - u0) i) +
          b * dotProduct (p.posControlGrad z u0) (horizonSlice (u₂ - u0) i) := by
    have hslice : horizonSlice ((a • u₁ + b • u₂) - u0) i =
        a • horizonSlice (u₁ - u0) i + b • horizonSlice (u₂ - u0) i := by
      ext j
      simp only [horizonSlice_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * u₁ _ + b * u₂ _ - u0 _ = a * u₁ _ + b * u₂ _ - (a + b) * u0 _ := by rw [hab, one_mul]
        _ = a * (u₁ _ - u0 _) + b * (u₂ _ - u0 _) := by ring
    rw [hslice, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcpos : p.evalPos (predictorInput z u0 i) =
      a * p.evalPos (predictorInput z u0 i) + b * p.evalPos (predictorInput z u0 i) := by
    rw [← add_mul, hab, one_mul]
  have hcw : wMin - y0 = a * (wMin - y0) + b * (wMin - y0) := by
    rw [← add_mul, hab, one_mul]
  simp only [tubeLowerRhs_def, smul_eq_mul] at hneg_conv ⊢
  linarith

/-- Continuity of `u ↦ tubeUpperRhs p z u0 u y0 wMax`. -/
@[fun_prop]
theorem continuous_tubeUpperRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (y0 wMax : ℝ) :
    Continuous (fun u ↦ tubeUpperRhs p z u0 u y0 wMax) := by
  have hcont_in : Continuous (fun u : Fin N → ℝ ↦ predictorInput z u i) :=
    continuous_pi fun k ↦ by
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
      · simpa [predictorInput_left] using continuous_const
      · simp only [predictorInput_right, horizonSlice_apply]; exact continuous_apply _
  have hcont_pos : Continuous (fun u ↦ p.evalPos (predictorInput z u i)) :=
    (continuous_ficnn_evalScalar_relu p.posNet).comp hcont_in
  have hcont_dot : Continuous (fun u ↦
      dotProduct (p.negControlGrad z u0) (horizonSlice (u - u0) i)) := by
    simp only [dotProduct, horizonSlice_apply, Pi.sub_apply]
    fun_prop
  change Continuous fun u ↦ p.evalPos (predictorInput z u i) - p.evalNeg (predictorInput z u0 i) -
    dotProduct (p.negControlGrad z u0) (horizonSlice (u - u0) i) + wMax - y0
  fun_prop

/-- Continuity of `u ↦ tubeLowerRhs p z u0 u y0 wMin`. -/
@[fun_prop]
theorem continuous_tubeLowerRhs {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (y0 wMin : ℝ) :
    Continuous (fun u ↦ tubeLowerRhs p z u0 u y0 wMin) := by
  have hcont_in : Continuous (fun u : Fin N → ℝ ↦ predictorInput z u i) :=
    continuous_pi fun k ↦ by
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
      · simpa [predictorInput_left] using continuous_const
      · simp only [predictorInput_right, horizonSlice_apply]; exact continuous_apply _
  have hcont_neg : Continuous (fun u ↦ p.evalNeg (predictorInput z u i)) :=
    (continuous_ficnn_evalScalar_relu p.negNet).comp hcont_in
  have hcont_dot : Continuous (fun u ↦
      dotProduct (p.posControlGrad z u0) (horizonSlice (u - u0) i)) := by
    simp only [dotProduct, horizonSlice_apply, Pi.sub_apply]
    fun_prop
  change Continuous fun u ↦ -p.evalNeg (predictorInput z u i) +
    p.evalPos (predictorInput z u0 i) +
    dotProduct (p.posControlGrad z u0) (horizonSlice (u - u0) i) + wMin - y0
  fun_prop

/-- Joint tube-bound satisfaction predicate across the `N`-step prediction horizon. -/
def IsTubeBounds {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax u sMin sMax : Fin N → ℝ) : Prop :=
  ∀ i : Fin N,
    tubeUpperRhs (nets i) z u0 u (y0 i) (wMax i) ≤ sMax i ∧
      sMin i ≤ tubeLowerRhs (nets i) z u0 u (y0 i) (wMin i)

theorem isTubeBounds_def {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax u sMin sMax : Fin N → ℝ) :
    IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax =
      (∀ i : Fin N,
        tubeUpperRhs (nets i) z u0 u (y0 i) (wMax i) ≤ sMax i ∧
          sMin i ≤ tubeLowerRhs (nets i) z u0 u (y0 i) (wMin i)) :=
  rfl

@[simp, grind =]
theorem isTubeBounds_iff {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax u sMin sMax : Fin N → ℝ) :
    IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax ↔
      ∀ i : Fin N,
        tubeUpperRhs (nets i) z u0 u (y0 i) (wMax i) ≤ sMax i ∧
          sMin i ≤ tubeLowerRhs (nets i) z u0 u (y0 i) (wMin i) :=
  Iff.rfl

/-- At the nominal control `u0` and nominal zero-disturbance prediction
`y0 i = (nets i).eval (predictorInput z u0 i)`, the disturbance bounds `(wMin, wMax)` satisfy
`IsTubeBounds`. -/
theorem tubeBounds_nominal_mem {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 wMin wMax : Fin N → ℝ) :
    IsTubeBounds nets z u0 (fun i ↦ (nets i).eval (predictorInput z u0 i))
      wMin wMax u0 wMin wMax := fun i ↦
  ⟨(tubeUpperRhs_self (nets i) z u0 (wMax i)).le,
    (tubeLowerRhs_self (nets i) z u0 (wMin i)).ge⟩

/-- **Robust tube soundness**: if each `nets i` is convex and `(u, sMin, sMax)` satisfies
`IsTubeBounds` around `(u0, y0)`, then for every disturbance realization `w i ∈ [wMin i, wMax i]`,
the prediction error `multiStepPredict nets z u w i - y0 i` lies in `[sMin i, sMax i]`. -/
theorem mem_tube_of_isTubeBounds {nZ N : ℕ} {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))}
    (hnets : ∀ i, (nets i).IsConvex) {z : Fin nZ → ℝ} {u0 y0 wMin wMax u sMin sMax w : Fin N → ℝ}
    (htube : IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax)
    (hw : ∀ i, w i ∈ Set.Icc (wMin i) (wMax i)) (i : Fin N) :
    multiStepPredict nets z u w i - y0 i ∈ Set.Icc (sMin i) (sMax i) := by
  obtain ⟨hl, hu⟩ := tube_eval_sandwich (nets i) (hnets i) z u0 u (y0 i) (wMin i) (wMax i)
  obtain ⟨hub, hlb⟩ := htube i
  rw [multiStepPredict_apply]
  exact ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩

/-- Any `IsTubeBounds` tuple with `wMin i ≤ wMax i` has nonempty interval `[sMin i, sMax i]`
(`sMin i ≤ sMax i`). -/
theorem sMin_le_sMax_of_isTubeBounds {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    {z : Fin nZ → ℝ} {u0 y0 wMin wMax u sMin sMax : Fin N → ℝ}
    (htube : IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax) (hw : ∀ i, wMin i ≤ wMax i)
    (i : Fin N) :
    sMin i ≤ sMax i := by
  have hm := mem_tube_of_isTubeBounds hnets htube (fun j ↦ ⟨le_rfl, hw j⟩) i
  exact hm.1.trans hm.2

/-- Convexity of the tube-constraint set in `(u, sMin, sMax)` when `∀ i, (nets i).IsConvex`. -/
theorem convex_isTubeBounds {nZ N : ℕ} {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))}
    (hnets : ∀ i, (nets i).IsConvex) (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) :
    Convex ℝ {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsTubeBounds nets z u0 y0 wMin wMax x.1 x.2.1 x.2.2} := by
  intro ⟨u₁, sMin₁, sMax₁⟩ hx₁ ⟨u₂, sMin₂, sMax₂⟩ hx₂ a b ha hb hab i
  have hup := (convexOn_tubeUpperRhs (nets i) (hnets i) z u0 (y0 i) (wMax i)).2
    (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  have hlo := (convexOn_neg_tubeLowerRhs (nets i) (hnets i) z u0 (y0 i) (wMin i)).2
    (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  have h1 := hx₁ i
  have h2 := hx₂ i
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply] at hup hlo ⊢
  constructor
  · nlinarith [hup, h1.1, h2.1]
  · nlinarith [hlo, h1.2, h2.2]

end TubeBounds

/-! ### 2. Section III.C: Worst-Case Stage Cost, Convexity, and Eq. (8) Indexing Erratum -/

section DcnnCost

/-- Worst-case stage cost over perturbation interval `[sMin, sMax]`:
`sup_{s ∈ [sMin, sMax]} (Q * ([y0 + s - β₀]_{≥ 0})^2 + R * u^2)`. -/
noncomputable def dcnnWorstStageCost (Q R β₀ y0 sMin sMax u : ℝ) : ℝ :=
  sSup ((fun s ↦ Q * (excessActivity (y0 + s) β₀) ^ 2 + R * u ^ 2) '' Set.Icc sMin sMax)

theorem dcnnWorstStageCost_def (Q R β₀ y0 sMin sMax u : ℝ) :
    dcnnWorstStageCost Q R β₀ y0 sMin sMax u =
      sSup ((fun s ↦ Q * (excessActivity (y0 + s) β₀) ^ 2 + R * u ^ 2) '' Set.Icc sMin sMax) :=
  rfl

/-- For `0 ≤ Q` and `sMin ≤ sMax`, the worst-case stage cost over `s ∈ [sMin, sMax]` attains its
maximum at the upper endpoint `s = sMax`. -/
theorem isGreatest_stageCost_image {Q : ℝ} (hQ : 0 ≤ Q) (R β₀ y0 : ℝ) {sMin sMax : ℝ}
    (hs : sMin ≤ sMax) (u : ℝ) :
    IsGreatest ((fun s ↦ Q * (excessActivity (y0 + s) β₀) ^ 2 + R * u ^ 2) '' Set.Icc sMin sMax)
      (Q * (excessActivity (y0 + sMax) β₀) ^ 2 + R * u ^ 2) := by
  refine ⟨⟨sMax, ⟨hs, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨s, hsmem, rfl⟩
  have hex : excessActivity (y0 + s) β₀ ≤ excessActivity (y0 + sMax) β₀ :=
    monotone_excessActivity β₀ (add_le_add_right hsmem.2 y0)
  have hsq : (excessActivity (y0 + s) β₀) ^ 2 ≤ (excessActivity (y0 + sMax) β₀) ^ 2 :=
    pow_le_pow_left₀ (excessActivity_nonneg _ _) hex 2
  linarith [mul_le_mul_of_nonneg_left hsq hQ]

/-- Exact closed form of `dcnnWorstStageCost` when `0 ≤ Q` and `sMin ≤ sMax`:
`dcnnWorstStageCost Q R β₀ y0 sMin sMax u = Q * ([y0 + sMax - β₀]_{≥ 0})^2 + R * u^2`. -/
theorem dcnnWorstStageCost_eq_at_sMax {Q : ℝ} (hQ : 0 ≤ Q) (R β₀ y0 : ℝ) {sMin sMax : ℝ}
    (hs : sMin ≤ sMax) (u : ℝ) :
    dcnnWorstStageCost Q R β₀ y0 sMin sMax u =
      Q * (excessActivity (y0 + sMax) β₀) ^ 2 + R * u ^ 2 := by
  rw [dcnnWorstStageCost_def]
  exact (isGreatest_stageCost_image hQ R β₀ y0 hs u).csSup_eq

/-- Worst-case `N`-step DCNN TMPC cost over `i : Fin N`, pairing nominal output `y0 i`, tube
`[sMin i, sMax i]`, and control `u i`. -/
noncomputable def dcnnCost {N : ℕ} (Q R β₀ : ℝ) (y0 sMin sMax u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, dcnnWorstStageCost Q R β₀ (y0 i) (sMin i) (sMax i) (u i)

theorem dcnnCost_def {N : ℕ} (Q R β₀ : ℝ) (y0 sMin sMax u : Fin N → ℝ) :
    dcnnCost Q R β₀ y0 sMin sMax u =
      ∑ i : Fin N, dcnnWorstStageCost Q R β₀ (y0 i) (sMin i) (sMax i) (u i) :=
  rfl

/-- Closed-form worst-case `N`-step DCNN TMPC cost evaluated at the upper tube endpoint `sMax`. -/
noncomputable def dcnnClosedFormCost {N : ℕ} (Q R β₀ : ℝ) (y0 sMax u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (Q * (excessActivity (y0 i + sMax i) β₀) ^ 2 + R * (u i) ^ 2)

theorem dcnnClosedFormCost_def {N : ℕ} (Q R β₀ : ℝ) (y0 sMax u : Fin N → ℝ) :
    dcnnClosedFormCost Q R β₀ y0 sMax u =
      ∑ i : Fin N, (Q * (excessActivity (y0 i + sMax i) β₀) ^ 2 + R * (u i) ^ 2) :=
  rfl

/-- Equivalence of `dcnnCost` and `dcnnClosedFormCost` whenever `0 ≤ Q` and
`∀ i, sMin i ≤ sMax i`. -/
theorem dcnnCost_eq_closedForm {N : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (R β₀ : ℝ)
    {y0 sMin sMax u : Fin N → ℝ} (hs : ∀ i, sMin i ≤ sMax i) :
    dcnnCost Q R β₀ y0 sMin sMax u = dcnnClosedFormCost Q R β₀ y0 sMax u := by
  rw [dcnnCost_def, dcnnClosedFormCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact dcnnWorstStageCost_eq_at_sMax hQ R β₀ (y0 i) (hs i) (u i)

/-- Continuity of `(u, sMin, sMax) ↦ dcnnClosedFormCost Q R β₀ y0 sMax u`. -/
@[fun_prop]
theorem continuous_dcnnClosedFormCost {N : ℕ} (Q R β₀ : ℝ) (y0 : Fin N → ℝ) :
    Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      dcnnClosedFormCost Q R β₀ y0 x.2.2 x.1) := by
  simp only [dcnnClosedFormCost_def, excessActivity_def]
  fun_prop

private lemma sq_combo_diff_tm {a b x y : ℝ} (hab : a + b = 1) :
    a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
      = a * (1 - a) * x ^ 2 - 2 * a * b * (x * y) + b * (1 - b) * y ^ 2 := by ring
    _ = a * b * x ^ 2 - 2 * a * b * (x * y) + b * a * y ^ 2 := by rw [ha1, hb1]
    _ = a * b * (x - y) ^ 2 := by ring

private lemma excessActivity_sq_combo_le {y0 β₀ s₁ s₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (excessActivity (y0 + (a * s₁ + b * s₂)) β₀) ^ 2 ≤
      a * (excessActivity (y0 + s₁) β₀) ^ 2 + b * (excessActivity (y0 + s₂) β₀) ^ 2 := by
  have hlin : y0 + (a * s₁ + b * s₂) = a * (y0 + s₁) + b * (y0 + s₂) := by
    calc y0 + (a * s₁ + b * s₂) = (a + b) * y0 + (a * s₁ + b * s₂) := by rw [hab, one_mul]
      _ = a * (y0 + s₁) + b * (y0 + s₂) := by ring
  have hconv := (convexOn_excessActivity β₀).2 (Set.mem_univ (y0 + s₁))
    (Set.mem_univ (y0 + s₂)) ha hb hab
  simp only [smul_eq_mul, ← hlin] at hconv
  have hsq1 := pow_le_pow_left₀ (excessActivity_nonneg _ _) hconv 2
  have hdiff := sq_combo_diff_tm (x := excessActivity (y0 + s₁) β₀)
    (y := excessActivity (y0 + s₂) β₀) hab
  linarith [mul_nonneg (mul_nonneg ha hb)
    (sq_nonneg (excessActivity (y0 + s₁) β₀ - excessActivity (y0 + s₂) β₀))]

/-- Joint convexity of `(u, sMin, sMax) ↦ dcnnClosedFormCost Q R β₀ y0 sMax u` for `0 ≤ Q` and
`0 ≤ R`. -/
theorem convexOn_dcnnClosedFormCost {N : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) (β₀ : ℝ)
    (y0 : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      dcnnClosedFormCost Q R β₀ y0 x.2.2 x.1) := by
  refine ⟨convex_univ, fun ⟨u₁, sMin₁, sMax₁⟩ _ ⟨u₂, sMin₂, sMax₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [dcnnClosedFormCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hex := mul_le_mul_of_nonneg_left
    (excessActivity_sq_combo_le (y0 := y0 i) (β₀ := β₀) (s₁ := sMax₁ i) (s₂ := sMax₂ i)
      ha hb hab) hQ
  have hdiff := sq_combo_diff_tm (x := u₁ i) (y := u₂ i) hab
  have hquad : R * (a * u₁ i + b * u₂ i) ^ 2 ≤ a * (R * (u₁ i) ^ 2) + b * (R * (u₂ i) ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hR ha) hb) (sq_nonneg (u₁ i - u₂ i))]
  linarith

/-- Strict convexity in `u` of `dcnnClosedFormCost` when `0 ≤ Q` and `0 < R`: for any two feasible
tuples with `u₁ ≠ u₂`, the midpoint/convex combination strictly improves the cost. -/
theorem strictConvexOn_u_dcnnClosedFormCost {N : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 < R) (β₀ : ℝ)
    (y0 : Fin N → ℝ) {u₁ sMax₁ u₂ sMax₂ : Fin N → ℝ} (hne : u₁ ≠ u₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    dcnnClosedFormCost Q R β₀ y0 (a • sMax₁ + b • sMax₂) (a • u₁ + b • u₂) <
      a * dcnnClosedFormCost Q R β₀ y0 sMax₁ u₁ + b * dcnnClosedFormCost Q R β₀ y0 sMax₂ u₂ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  simp only [dcnnClosedFormCost_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hex := mul_le_mul_of_nonneg_left
      (excessActivity_sq_combo_le (y0 := y0 i) (β₀ := β₀) (s₁ := sMax₁ i) (s₂ := sMax₂ i)
        ha.le hb.le hab) hQ
    have hdiff := sq_combo_diff_tm (x := u₁ i) (y := u₂ i) hab
    have hquad : R * (a * u₁ i + b * u₂ i) ^ 2 ≤
        a * (R * (u₁ i) ^ 2) + b * (R * (u₂ i) ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hR.le ha.le) hb.le) (sq_nonneg (u₁ i - u₂ i))]
    linarith
  · have hex := mul_le_mul_of_nonneg_left
      (excessActivity_sq_combo_le (y0 := y0 i₀) (β₀ := β₀) (s₁ := sMax₁ i₀) (s₂ := sMax₂ i₀)
        ha.le hb.le hab) hQ
    have hdiff := sq_combo_diff_tm (x := u₁ i₀) (y := u₂ i₀) hab
    have hsq_pos : 0 < (u₁ i₀ - u₂ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
    have hquad : R * (a * u₁ i₀ + b * u₂ i₀) ^ 2 <
        a * (R * (u₁ i₀) ^ 2) + b * (R * (u₂ i₀) ^ 2) := by
      nlinarith [mul_pos (mul_pos (mul_pos hR ha) hb) hsq_pos]
    linarith

/-- Horizon-length indexing mismatch: an `(N + 1)`-term sum over `Fin (N + 1)` includes an extra
term beyond the `N`-step horizon vectors `y0, sMin, sMax, u`, and strictly differs from the
`N`-step cost `dcnnCost` whenever the extra stage term is nonzero (e.g., whenever `0 < R` and the
extra control term is nonzero, or `0 < Q` and the extra predicted output exceeds `β₀`). -/
theorem dcnnCost_printed_vs_repaired_mismatch {N : ℕ} (Q R β₀ : ℝ)
    (y0 sMin sMax u : Fin N → ℝ) (yExtra sMinExtra sMaxExtra uExtra : ℝ)
    (hExtra : dcnnWorstStageCost Q R β₀ yExtra sMinExtra sMaxExtra uExtra ≠ 0) :
    (∑ i : Fin (N + 1),
        Fin.cases (dcnnWorstStageCost Q R β₀ yExtra sMinExtra sMaxExtra uExtra)
          (fun j ↦ dcnnWorstStageCost Q R β₀ (y0 j) (sMin j) (sMax j) (u j)) i) ≠
      dcnnCost Q R β₀ y0 sMin sMax u := by
  rw [Fin.sum_univ_succ, dcnnCost_def]
  simp only [Fin.cases_zero, Fin.cases_succ]
  intro hEq
  exact hExtra (by linarith)

end DcnnCost

/-! ### 3. Section III.C: Constrained Convex Tube MPC Program and Algorithm 1 -/

section TubeMpcProgram

/-- Feasibility predicate for the convex Tube MPC optimization problem at nominal trajectory
`(u0, y0)` with disturbance bounds `(wMin, wMax)`, output bounds `[yMin, yMax]`, control bounds
`[uMin, uMax]`, slew-rate bound `[-duMax, duMax]`, and previous control `uPrev`. -/
def IsDcnnTmpcFeasible {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (yMin yMax uMin uMax duMax uPrev : ℝ)
    (u sMin sMax : Fin N → ℝ) : Prop :=
  IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax ∧
    (∀ i : Fin N, yMin ≤ y0 i + sMin i ∧ y0 i + sMax i ≤ yMax) ∧
    IsRateBoxAdmissible uMin uMax duMax uPrev u

theorem isDcnnTmpcFeasible_def {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (yMin yMax uMin uMax duMax uPrev : ℝ)
    (u sMin sMax : Fin N → ℝ) :
    IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev u sMin sMax =
      (IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax ∧
        (∀ i : Fin N, yMin ≤ y0 i + sMin i ∧ y0 i + sMax i ≤ yMax) ∧
        IsRateBoxAdmissible uMin uMax duMax uPrev u) :=
  rfl

@[simp, grind =]
theorem isDcnnTmpcFeasible_iff {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (yMin yMax uMin uMax duMax uPrev : ℝ)
    (u sMin sMax : Fin N → ℝ) :
    IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev u sMin sMax ↔
      IsTubeBounds nets z u0 y0 wMin wMax u sMin sMax ∧
        (∀ i : Fin N, yMin ≤ y0 i + sMin i ∧ y0 i + sMax i ≤ yMax) ∧
        IsRateBoxAdmissible uMin uMax duMax uPrev u :=
  Iff.rfl

/-- Under `IsDcnnTmpcFeasible` (with convex `nets` and `wMin i ≤ wMax i`), the output tube
`y0 i + [sMin i, sMax i]` is nonempty and contained in `[yMin, yMax]`, so every predicted output
`multiStepPredict nets z u w i` for `w i ∈ [wMin i, wMax i]` satisfies `[yMin, yMax]`. -/
theorem output_mem_Icc_of_isDcnnTmpcFeasible {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    {z : Fin nZ → ℝ} {u0 y0 wMin wMax : Fin N → ℝ} {yMin yMax uMin uMax duMax uPrev : ℝ}
    {u sMin sMax w : Fin N → ℝ}
    (hfeas : IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev u sMin sMax)
    (hw : ∀ i, w i ∈ Set.Icc (wMin i) (wMax i)) (i : Fin N) :
    multiStepPredict nets z u w i ∈ Set.Icc yMin yMax := by
  have hm := mem_tube_of_isTubeBounds hnets hfeas.1 hw i
  have hy := hfeas.2.1 i
  exact ⟨by linarith [hm.1, hy.1], by linarith [hm.2, hy.2]⟩

/-- Convexity of the Tube MPC feasible set in `(u, sMin, sMax)` when `∀ i, (nets i).IsConvex`. -/
theorem convex_dcnnTmpcFeasible {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (yMin yMax uMin uMax duMax uPrev : ℝ) :
    Convex ℝ {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨convex_isTubeBounds hnets z u0 y0 wMin wMax hx₁.1 hx₂.1 ha hb hab, fun i ↦ ?_,
    convex_rateBoxAdmissible uMin uMax duMax uPrev N hx₁.2.2 hx₂.2.2 ha hb hab⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hy₁ := hx₁.2.1 i
  have hy₂ := hx₂.2.1 i
  have h1 := hy₁.1
  have h2 := hy₁.2
  have h3 := hy₂.1
  have h4 := hy₂.2
  have hmin : yMin = a * yMin + b * yMin := by rw [← add_mul, hab, one_mul]
  have hmax : yMax = a * yMax + b * yMax := by rw [← add_mul, hab, one_mul]
  have hy0 : y0 i = a * y0 i + b * y0 i := by rw [← add_mul, hab, one_mul]
  constructor <;> nlinarith

/-- Closedness of the Tube MPC feasible set. -/
theorem isClosed_dcnnTmpcFeasible {nZ N : ℕ}
    (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (yMin yMax uMin uMax duMax uPrev : ℝ) :
    IsClosed {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} := by
  let S_up : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    ⋂ i : Fin N, {x | tubeUpperRhs (nets i) z u0 x.1 (y0 i) (wMax i) ≤ x.2.2 i}
  let S_lo : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    ⋂ i : Fin N, {x | x.2.1 i ≤ tubeLowerRhs (nets i) z u0 x.1 (y0 i) (wMin i)}
  let S_ymin : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    ⋂ i : Fin N, {x | yMin ≤ y0 i + x.2.1 i}
  let S_ymax : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    ⋂ i : Fin N, {x | y0 i + x.2.2 i ≤ yMax}
  let S_u : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    {x | IsRateBoxAdmissible uMin uMax duMax uPrev x.1}
  have heq : {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} =
      S_up ∩ S_lo ∩ S_ymin ∩ S_ymax ∩ S_u := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isDcnnTmpcFeasible_iff,
      isTubeBounds_iff, S_up, S_lo, S_ymin, S_ymax, S_u]
    constructor
    · rintro ⟨htube, hy, hu⟩
      exact ⟨⟨⟨⟨fun i ↦ (htube i).1, fun i ↦ (htube i).2⟩, fun i ↦ (hy i).1⟩,
        fun i ↦ (hy i).2⟩, hu⟩
    · rintro ⟨⟨⟨⟨hup, hlo⟩, hymin⟩, hymax⟩, hu⟩
      exact ⟨fun i ↦ ⟨hup i, hlo i⟩, fun i ↦ ⟨hymin i, hymax i⟩, hu⟩
  rw [heq]
  have hSup : IsClosed S_up := isClosed_iInter fun i ↦
    isClosed_le ((continuous_tubeUpperRhs (nets i) z u0 (y0 i) (wMax i)).comp
      continuous_fst) ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hSlo : IsClosed S_lo := isClosed_iInter fun i ↦
    isClosed_le ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      ((continuous_tubeLowerRhs (nets i) z u0 (y0 i) (wMin i)).comp continuous_fst)
  have hSymin : IsClosed S_ymin := isClosed_iInter fun i ↦
    isClosed_le continuous_const
      (continuous_const.add ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have hSymax : IsClosed S_ymax := isClosed_iInter fun i ↦
    isClosed_le
      (continuous_const.add ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have hSu : IsClosed S_u :=
    (isClosed_rateBoxAdmissible uMin uMax duMax uPrev N).preimage continuous_fst
  exact (((hSup.inter hSlo).inter hSymin).inter hSymax).inter hSu

/-- Compactness of the Tube MPC feasible set when `∀ i, (nets i).IsConvex` and
`∀ i, wMin i ≤ wMax i`: output containment together with `sMin i ≤ sMax i` bounds both tube
variables in `[yMin - y0 i, yMax - y0 i]`. -/
theorem isCompact_dcnnTmpcFeasible {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (hw : ∀ i, wMin i ≤ wMax i)
    (yMin yMax uMin uMax duMax uPrev : ℝ) :
    IsCompact {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} := by
  let K_u : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc uMin uMax
  let K_s : Set (Fin N → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (yMin - y0 i) (yMax - y0 i)
  have hK : IsCompact (K_u ×ˢ (K_s ×ˢ K_s)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  refine hK.of_isClosed_subset
    (isClosed_dcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev) ?_
  rintro ⟨u, sMin, sMax⟩ hx
  have hs : ∀ i, sMin i ≤ sMax i := sMin_le_sMax_of_isTubeBounds hnets hx.1 hw
  refine ⟨fun i _ ↦ hx.2.2.1 i, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · have hy := hx.2.1 i
    exact ⟨by linarith [hy.1], by linarith [hs i, hy.2]⟩
  · have hy := hx.2.1 i
    exact ⟨by linarith [hs i, hy.1], by linarith [hy.2]⟩

/-- **Existence of an optimal Tube MPC solution**: whenever the feasible set is nonempty,
`∀ i, (nets i).IsConvex`, `∀ i, wMin i ≤ wMax i`, and `0 ≤ Q`, there exists a feasible minimizer
`(uStar, sMinStar, sMaxStar)` minimizing `dcnnCost`. -/
theorem exists_dcnnTmpc_optimal {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    (z : Fin nZ → ℝ) (u0 y0 wMin wMax : Fin N → ℝ) (hw : ∀ i, wMin i ≤ wMax i)
    (yMin yMax uMin uMax duMax uPrev : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (R β₀ : ℝ)
    (hne : ({x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2}).Nonempty) :
    ∃ xStar : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ),
      IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        xStar.1 xStar.2.1 xStar.2.2 ∧
      IsMinOn (fun x ↦ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1)
        {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
          x.1 x.2.1 x.2.2} xStar := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      x.1 x.2.1 x.2.2}
  have hcomp :=
    isCompact_dcnnTmpcFeasible hnets z u0 y0 wMin wMax hw yMin yMax uMin uMax duMax uPrev
  obtain ⟨xStar, hxStar, hxMin⟩ :=
    hcomp.exists_isMinOn hne (continuous_dcnnClosedFormCost Q R β₀ y0).continuousOn
  refine ⟨xStar, hxStar, fun x hx ↦ ?_⟩
  have hs_x : ∀ i, x.2.1 i ≤ x.2.2 i := sMin_le_sMax_of_isTubeBounds hnets hx.1 hw
  have hs_star : ∀ i, xStar.2.1 i ≤ xStar.2.2 i :=
    sMin_le_sMax_of_isTubeBounds hnets hxStar.1 hw
  change dcnnCost Q R β₀ y0 xStar.2.1 xStar.2.2 xStar.1 ≤ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1
  rw [dcnnCost_eq_closedForm hQ R β₀ hs_star, dcnnCost_eq_closedForm hQ R β₀ hs_x]
  exact hxMin hx

/-- **Uniqueness of the optimal control sequence `uStar`** when `0 ≤ Q` and `0 < R`: any two
feasible minimizers of `dcnnCost` over the Tube MPC feasible set have the exact same control
component `u₁ = u₂`. -/
theorem unique_u_of_isMinOn_dcnnTmpc {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    {z : Fin nZ → ℝ} {u0 y0 wMin wMax : Fin N → ℝ} (hw : ∀ i, wMin i ≤ wMax i)
    {yMin yMax uMin uMax duMax uPrev : ℝ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 < R) (β₀ : ℝ)
    {x₁ x₂ : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)}
    (hx₁ : IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      x₁.1 x₁.2.1 x₁.2.2)
    (hx₂ : IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      x₂.1 x₂.2.1 x₂.2.2)
    (hmin₁ : IsMinOn (fun x ↦ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1)
      {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} x₁)
    (hmin₂ : IsMinOn (fun x ↦ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1)
      {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
        x.1 x.2.1 x.2.2} x₂) :
    x₁.1 = x₂.1 := by
  by_contra hne
  let xm := ((1 / 2 : ℝ) • x₁) + ((1 / 2 : ℝ) • x₂)
  have hxm : IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      xm.1 xm.2.1 xm.2.2 :=
    convex_dcnnTmpcFeasible hnets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hcost_xm := dcnnCost_eq_closedForm hQ R β₀
    (sMin_le_sMax_of_isTubeBounds hnets hxm.1 hw) (y0 := y0) (u := xm.1)
  have hcost_1 := dcnnCost_eq_closedForm hQ R β₀
    (sMin_le_sMax_of_isTubeBounds hnets hx₁.1 hw) (y0 := y0) (u := x₁.1)
  have hcost_2 := dcnnCost_eq_closedForm hQ R β₀
    (sMin_le_sMax_of_isTubeBounds hnets hx₂.1 hw) (y0 := y0) (u := x₂.1)
  have hstrict := strictConvexOn_u_dcnnClosedFormCost hQ hR β₀ y0 hne
    (sMax₁ := x₁.2.2) (sMax₂ := x₂.2.2) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hle1 : dcnnCost Q R β₀ y0 x₁.2.1 x₁.2.2 x₁.1 ≤ dcnnCost Q R β₀ y0 xm.2.1 xm.2.2 xm.1 :=
    hmin₁ hxm
  have hle2 : dcnnCost Q R β₀ y0 x₂.2.1 x₂.2.2 x₂.1 ≤ dcnnCost Q R β₀ y0 xm.2.1 xm.2.2 xm.1 :=
    hmin₂ hxm
  change dcnnClosedFormCost Q R β₀ y0 xm.2.2 xm.1 <
      (1 / 2 : ℝ) * dcnnClosedFormCost Q R β₀ y0 x₁.2.2 x₁.1 +
        (1 / 2 : ℝ) * dcnnClosedFormCost Q R β₀ y0 x₂.2.2 x₂.1 at hstrict
  rw [← hcost_xm, ← hcost_1, ← hcost_2] at hstrict
  linarith

/-- Nominal trajectory update: `y^{0,new}_{k+i} = f_i(z_k, u^*_{k:k+i-1})`
(`multiStepPredict nets z uStar 0`). -/
noncomputable def dcnnNomUpdate {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uStar : Fin N → ℝ) : Fin N → ℝ :=
  multiStepPredict nets z uStar 0

theorem dcnnNomUpdate_def {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uStar : Fin N → ℝ) :
    dcnnNomUpdate nets z uStar = multiStepPredict nets z uStar 0 :=
  rfl

@[simp, grind =]
theorem dcnnNomUpdate_apply {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uStar : Fin N → ℝ) (i : Fin N) :
    dcnnNomUpdate nets z uStar i = (nets i).eval (predictorInput z uStar i) := by
  rw [dcnnNomUpdate_def, multiStepPredict_zero_disturbance]

/-- **Inner-iteration recursive feasibility**: if `(uStar, sMinStar, sMaxStar)` is feasible around
`(u0, y0)` for convex `nets`, then after updating the nominal trajectory to
`(uStar, dcnnNomUpdate nets z uStar)`, the tuple `(uStar, wMin, wMax)` is feasible for the updated
subproblem. -/
theorem alg1_update_feasible {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    {z : Fin nZ → ℝ} {u0 y0 wMin wMax : Fin N → ℝ} (hw : ∀ i, wMin i ≤ wMax i)
    {yMin yMax uMin uMax duMax uPrev : ℝ} {uStar sMinStar sMaxStar : Fin N → ℝ}
    (hfeas : IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
      uStar sMinStar sMaxStar) :
    IsDcnnTmpcFeasible nets z uStar (dcnnNomUpdate nets z uStar) wMin wMax
      yMin yMax uMin uMax duMax uPrev uStar wMin wMax := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hfeas.2.2⟩
  · rw [dcnnNomUpdate_apply]
    exact tubeBounds_nominal_mem nets z uStar wMin wMax i
  · have hm_min := mem_tube_of_isTubeBounds hnets hfeas.1 (w := wMin)
      (fun j ↦ ⟨le_rfl, hw j⟩) i
    have hm_max := mem_tube_of_isTubeBounds hnets hfeas.1 (w := wMax)
      (fun j ↦ ⟨hw j, le_rfl⟩) i
    have hy := hfeas.2.1 i
    rw [dcnnNomUpdate_apply]
    rw [multiStepPredict_apply] at hm_min hm_max
    exact ⟨by linarith [hm_min.1, hy.1], by linarith [hm_max.2, hy.2]⟩

/-- **Inner-iteration cost monotonicity**: at the updated nominal trajectory
`yNew = dcnnNomUpdate nets z uStar`, the feasible tuple `(uStar, wMin, wMax)` achieves a worst-case
cost no greater than the previous iterate's cost `dcnnCost Q R β₀ y0 sMinStar sMaxStar uStar`. -/
theorem alg1_update_cost_le {nZ N : ℕ}
    {nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1))} (hnets : ∀ i, (nets i).IsConvex)
    {z : Fin nZ → ℝ} {u0 y0 wMin wMax : Fin N → ℝ} (hw : ∀ i, wMin i ≤ wMax i)
    {uStar sMinStar sMaxStar : Fin N → ℝ}
    (htube : IsTubeBounds nets z u0 y0 wMin wMax uStar sMinStar sMaxStar)
    {Q : ℝ} (hQ : 0 ≤ Q) (R β₀ : ℝ) :
    dcnnCost Q R β₀ (dcnnNomUpdate nets z uStar) wMin wMax uStar ≤
      dcnnCost Q R β₀ y0 sMinStar sMaxStar uStar := by
  have hs : ∀ i, sMinStar i ≤ sMaxStar i := sMin_le_sMax_of_isTubeBounds hnets htube hw
  rw [dcnnCost_eq_closedForm hQ R β₀ hw, dcnnCost_eq_closedForm hQ R β₀ hs,
    dcnnClosedFormCost_def, dcnnClosedFormCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hm := mem_tube_of_isTubeBounds hnets htube (fun j ↦ ⟨hw j, le_rfl⟩) i
  rw [multiStepPredict_apply] at hm
  have hle : dcnnNomUpdate nets z uStar i + wMax i ≤ y0 i + sMaxStar i := by
    rw [dcnnNomUpdate_apply]
    linarith [hm.2]
  have hex : excessActivity (dcnnNomUpdate nets z uStar i + wMax i) β₀ ≤
      excessActivity (y0 i + sMaxStar i) β₀ :=
    monotone_excessActivity β₀ hle
  have hsq : (excessActivity (dcnnNomUpdate nets z uStar i + wMax i) β₀) ^ 2 ≤
      (excessActivity (y0 i + sMaxStar i) β₀) ^ 2 :=
    pow_le_pow_left₀ (excessActivity_nonneg _ _) hex 2
  linarith [mul_le_mul_of_nonneg_left hsq hQ]

/-- Hardcoded initial sentinel cost `J_0 = 10^6` for the iterative tube-update loop. -/
def alg1InitCost : ℝ := (10 : ℝ) ^ 6

/-- Printed iterative cost-change update `ΔJ = J_j - J_{j-1}`. -/
def alg1PrintedDeltaJ (JCurr JPrev : ℝ) : ℝ := JCurr - JPrev

theorem alg1PrintedDeltaJ_def (JCurr JPrev : ℝ) :
    alg1PrintedDeltaJ JCurr JPrev = JCurr - JPrev :=
  rfl

/-- Printed iterative loop continuation condition `j ≤ maxIters ∧ dJMin < ΔJ`. -/
def alg1PrintedContinue (j maxIters : ℕ) (dJ dJMin : ℝ) : Prop :=
  j ≤ maxIters ∧ dJMin < dJ

theorem alg1PrintedContinue_def (j maxIters : ℕ) (dJ dJMin : ℝ) :
    alg1PrintedContinue j maxIters dJ dJMin = (j ≤ maxIters ∧ dJMin < dJ) :=
  rfl

/-- Repaired iterative cost-reduction update `ΔJ = J_{j-1} - J_j`. -/
def alg1RepairedDeltaJ (JCurr JPrev : ℝ) : ℝ := JPrev - JCurr

theorem alg1RepairedDeltaJ_def (JCurr JPrev : ℝ) :
    alg1RepairedDeltaJ JCurr JPrev = JPrev - JCurr :=
  rfl

/-- Repaired iterative loop continuation condition `j ≤ maxIters ∧ dJMin < J_{j-1} - J_j`. -/
def alg1RepairedContinue (j maxIters : ℕ) (JCurr JPrev dJMin : ℝ) : Prop :=
  j ≤ maxIters ∧ dJMin < alg1RepairedDeltaJ JCurr JPrev

theorem alg1RepairedContinue_def (j maxIters : ℕ) (JCurr JPrev dJMin : ℝ) :
    alg1RepairedContinue j maxIters JCurr JPrev dJMin =
      (j ≤ maxIters ∧ dJMin < alg1RepairedDeltaJ JCurr JPrev) :=
  rfl

/-- **Iterative stopping-criterion counterexample**: for any `maxIters : ℕ`, any threshold
`0 ≤ dJMin`, and any first-iteration cost `J₁ < alg1InitCost` (in particular any positive cost
below `10^6`), the printed update `ΔJ = J₁ - J₀` is strictly negative, so the `while` condition
fails at `j = 2` (causing premature exit whenever `2 ≤ maxIters`, even if `J₂ < J₁` offers
arbitrary further cost reduction). -/
theorem alg1Printed_premature_exit (maxIters : ℕ) {J₁ dJMin : ℝ}
    (hJ₁ : J₁ < alg1InitCost) (hdJMin : 0 ≤ dJMin) :
    ¬ alg1PrintedContinue 2 maxIters (alg1PrintedDeltaJ J₁ alg1InitCost) dJMin := by
  rw [alg1PrintedContinue_def, alg1PrintedDeltaJ_def]
  rintro ⟨_, hgt⟩
  linarith

/-- Whenever `j ≤ maxIters` and the step achieves a genuine cost reduction exceeding `dJMin`,
`alg1RepairedContinue` stays true and continues iterating. -/
theorem alg1Repaired_continues_of_descent {j maxIters : ℕ} (hj : j ≤ maxIters)
    {JCurr JPrev dJMin : ℝ} (hdesc : dJMin < JPrev - JCurr) :
    alg1RepairedContinue j maxIters JCurr JPrev dJMin :=
  ⟨hj, hdesc⟩

end TubeMpcProgram

/-! ### 4. Concrete Non-Degenerate `Fin 2` Intended-Domain Witness -/

section Witnesses

private noncomputable def tmpcPosNet (i : Fin 2) :
    _root_.Optimization.Ficnn (k := 0) (1 + (i.1 + 1)) 1 (fun _ ↦ 1) where
  firstSkip := Matrix.of fun _ j ↦ if j.1 = 0 then 2 else 0
  firstBias := 0
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := Matrix.of fun _ _ ↦ 2
  outSkip := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  outBias := 0

private noncomputable def tmpcNegNet (i : Fin 2) :
    _root_.Optimization.Ficnn (k := 0) (1 + (i.1 + 1)) 1 (fun _ ↦ 1) where
  firstSkip := Matrix.of fun _ j ↦ if j.1 = 0 then 0 else 1
  firstBias := fun _ ↦ 1
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := Matrix.of fun _ _ ↦ 2
  outSkip := 0
  outBias := 0

private noncomputable def tmpcNets (i : Fin 2) : IcnnPair (1 + (i.1 + 1)) where
  depth₁ := 0
  depth₂ := 0
  width₁ := fun _ ↦ 1
  width₂ := fun _ ↦ 1
  posNet := tmpcPosNet i
  negNet := tmpcNegNet i

private lemma tmpcNets_convex (i : Fin 2) : (tmpcNets i).IsConvex := by
  rw [IcnnPair.isConvex_iff]
  refine ⟨⟨fun l ↦ Fin.elim0 l, fun r j ↦ ?_⟩, ⟨fun l ↦ Fin.elim0 l, fun r j ↦ ?_⟩⟩
  · change 0 ≤ (2 : ℝ); norm_num
  · change 0 ≤ (2 : ℝ); norm_num

private lemma tmpcPosNet_eval_formula (i : Fin 2) (z : Fin 1 → ℝ) (u : Fin 2 → ℝ)
    (hz : 0 ≤ z 0) :
    (tmpcNets i).evalPos (predictorInput z u i) = 5 * z 0 := by
  have hsum : ∑ k : Fin (1 + (i.1 + 1)),
      (if k.1 = 0 then (2 : ℝ) else 0) * predictorInput z u i k = 2 * z 0 := by
    rw [Fin.sum_univ_add]
    have hr : ∑ k : Fin (i.1 + 1),
        (if (Fin.natAdd 1 k).1 = 0 then (2 : ℝ) else 0) * predictorInput z u i (Fin.natAdd 1 k) =
        0 := Finset.sum_eq_zero fun k _ ↦ by
      simp [Fin.natAdd]
    rw [hr, add_zero, Fin.sum_univ_one]
    simp [predictorInput_left]
  have hskip : ∑ k : Fin (1 + (i.1 + 1)),
      (if k.1 = 0 then (1 : ℝ) else 0) * predictorInput z u i k = z 0 := by
    rw [Fin.sum_univ_add]
    have hr : ∑ k : Fin (i.1 + 1),
        (if (Fin.natAdd 1 k).1 = 0 then (1 : ℝ) else 0) * predictorInput z u i (Fin.natAdd 1 k) =
        0 := Finset.sum_eq_zero fun k _ ↦ by
      simp [Fin.natAdd]
    rw [hr, add_zero, Fin.sum_univ_one]
    simp [predictorInput_left]
  rw [IcnnPair.evalPos_apply, _root_.Optimization.Ficnn.evalScalar_def,
    _root_.Optimization.Ficnn.eval_apply]
  change ((tmpcPosNet i).outWeight *ᵥ (tmpcPosNet i).evalHidden Real.relu
      (predictorInput z u i) (Fin.last 0) + (tmpcPosNet i).outSkip *ᵥ predictorInput z u i +
      (tmpcPosNet i).outBias) 0 = 5 * z 0
  rw [show Fin.last 0 = (0 : Fin 1) from rfl, _root_.Optimization.Ficnn.evalHidden_zero]
  simp only [tmpcPosNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, add_zero]
  rw [hsum, hskip, Real.relu_of_nonneg (by linarith)]
  ring

private lemma tmpcNegNet_eval_formula (i : Fin 2) (z : Fin 1 → ℝ) (u : Fin 2 → ℝ)
    (hu : ∀ j, 0 ≤ u j) :
    (tmpcNets i).evalNeg (predictorInput z u i) =
      2 * (1 + ∑ j : Fin (i.1 + 1), u ⟨j.1, by omega⟩) := by
  have hsum : ∑ k : Fin (1 + (i.1 + 1)),
      (if k.1 = 0 then (0 : ℝ) else 1) * predictorInput z u i k =
      ∑ j : Fin (i.1 + 1), u ⟨j.1, by omega⟩ := by
    rw [Fin.sum_univ_add]
    have hl : ∑ k : Fin 1,
        (if (Fin.castAdd (i.1 + 1) k).1 = 0 then (0 : ℝ) else 1) *
          predictorInput z u i (Fin.castAdd (i.1 + 1) k) = 0 := by
      simp [Fin.castAdd]
    rw [hl, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : (Fin.natAdd 1 j).1 ≠ 0 := by simp [Fin.natAdd]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), one_mul, predictorInput_right,
      horizonSlice_apply]
  rw [IcnnPair.evalNeg_apply, _root_.Optimization.Ficnn.evalScalar_def,
    _root_.Optimization.Ficnn.eval_apply]
  change ((tmpcNegNet i).outWeight *ᵥ (tmpcNegNet i).evalHidden Real.relu
      (predictorInput z u i) (Fin.last 0) + (tmpcNegNet i).outSkip *ᵥ predictorInput z u i +
      (tmpcNegNet i).outBias) 0 = 2 * (1 + ∑ j : Fin (i.1 + 1), u ⟨j.1, by omega⟩)
  rw [show Fin.last 0 = (0 : Fin 1) from rfl, _root_.Optimization.Ficnn.evalHidden_zero]
  simp only [tmpcNegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, Matrix.zero_apply, add_zero, zero_mul,
    Finset.sum_const_zero]
  rw [hsum]
  have hnn : 0 ≤ ∑ j : Fin (i.1 + 1), u ⟨j.1, by omega⟩ + 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (i.1 + 1)) _ ↦ hu ⟨j.1, by omega⟩]
  rw [Real.relu_of_nonneg hnn]
  ring

private lemma tmpcNets_posControlGrad_zero (i : Fin 2) (z : Fin 1 → ℝ) (u : Fin 2 → ℝ) :
    (tmpcNets i).posControlGrad z u = 0 := by
  ext j
  rw [IcnnPair.posControlGrad_def, IcnnPair.posGrad_def,
    Optimization.Ficnn.reluScalarSubgrad_def, Optimization.Ficnn.reluOutJac_def]
  change (((tmpcPosNet i).outWeight *
      Optimization.Ficnn.reluHiddenJac (tmpcPosNet i) (predictorInput z u i) (Fin.last 0) +
      (tmpcPosNet i).outSkip) 0 (Fin.natAdd 1 j)) = 0
  rw [show Fin.last 0 = (0 : Fin 1) from rfl, Optimization.Ficnn.reluHiddenJac_zero]
  have hne : Fin.natAdd 1 j ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.natAdd] at this
  simp [tmpcPosNet, Matrix.mul_apply, Matrix.diagonal, hne]

private lemma tmpcNets_negControlGrad_eq (i : Fin 2) (z : Fin 1 → ℝ) (u : Fin 2 → ℝ)
    (hu : ∀ r, 0 ≤ u r) :
    (tmpcNets i).negControlGrad z u = fun _ ↦ 2 := by
  ext j
  have hpre : (tmpcNegNet i).preAct Real.relu (predictorInput z u i) 0 0 =
      (∑ k : Fin (i.1 + 1), u ⟨k.1, by omega⟩) + 1 := by
    rw [_root_.Optimization.Ficnn.preAct_zero]
    simp only [tmpcNegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have hl : ∑ k : Fin 1,
        (if (Fin.castAdd (i.1 + 1) k).1 = 0 then (0 : ℝ) else 1) *
          predictorInput z u i (Fin.castAdd (i.1 + 1) k) = 0 := by
      simp [Fin.castAdd]
    rw [hl, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (Fin.natAdd 1 k).1 ≠ 0 := by simp [Fin.natAdd]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), one_mul, predictorInput_right,
      horizonSlice_apply]
  have hpre_pos : 0 < (tmpcNegNet i).preAct Real.relu (predictorInput z u i) 0 0 := by
    rw [hpre]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (k : Fin (i.1 + 1)) _ ↦ hu ⟨k.1, by omega⟩]
  rw [IcnnPair.negControlGrad_def, IcnnPair.negGrad_def,
    Optimization.Ficnn.reluScalarSubgrad_def, Optimization.Ficnn.reluOutJac_def]
  change (((tmpcNegNet i).outWeight *
      Optimization.Ficnn.reluHiddenJac (tmpcNegNet i) (predictorInput z u i) (Fin.last 0) +
      (tmpcNegNet i).outSkip) 0 (Fin.natAdd 1 j)) = 2
  rw [show Fin.last 0 = (0 : Fin 1) from rfl, Optimization.Ficnn.reluHiddenJac_zero]
  have hne : Fin.natAdd 1 j ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.natAdd] at this
  have hne_val : (Fin.natAdd 1 j).1 ≠ 0 := by simp [Fin.natAdd]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply,
    Fin.sum_univ_one, Fin.isValue, ↓reduceIte]
  have hout : (tmpcNegNet i).outWeight 0 0 = 2 := rfl
  have hskip : (tmpcNegNet i).outSkip 0 (Fin.natAdd 1 j) = 0 := rfl
  have hfirst : (tmpcNegNet i).firstSkip 0 (Fin.natAdd 1 j) = 1 := by
    simp [tmpcNegNet, hne]
  rw [hout, hskip, hfirst, Optimization.reluSlope_of_pos hpre_pos]
  norm_num

private noncomputable def tmpcZ : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def tmpcU0 : Fin 2 → ℝ := fun _ ↦ 0
private noncomputable def tmpcUAlt : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def tmpcWMin : Fin 2 → ℝ := fun _ ↦ -1 / 2
private noncomputable def tmpcWMax : Fin 2 → ℝ := fun _ ↦ 1 / 2

private noncomputable def tmpcY0 (i : Fin 2) : ℝ :=
  (tmpcNets i).eval (predictorInput tmpcZ tmpcU0 i)

private lemma tmpcY0_eq (i : Fin 2) : tmpcY0 i = 3 := by
  dsimp only [tmpcY0]
  rw [IcnnPair.eval_apply, tmpcPosNet_eval_formula i tmpcZ tmpcU0 (by norm_num [tmpcZ]),
    tmpcNegNet_eval_formula i tmpcZ tmpcU0 (fun _ ↦ by norm_num [tmpcU0])]
  simp [tmpcZ, tmpcU0]
  norm_num

private lemma tmpc_fin2_feas0 :
    IsDcnnTmpcFeasible tmpcNets tmpcZ tmpcU0 tmpcY0 tmpcWMin tmpcWMax (-10) 100 0 2 1 0
      tmpcU0 tmpcWMin tmpcWMax := by
  refine ⟨tubeBounds_nominal_mem tmpcNets tmpcZ tmpcU0 tmpcWMin tmpcWMax, fun i ↦ ?_,
    ⟨fun _ ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [tmpcY0_eq i]
    norm_num [tmpcWMin, tmpcWMax]
  · norm_num [tmpcU0]
  · by_cases hi : i.1 = 0 <;> simp [controlStepIncrement_def, hi, tmpcU0]

private lemma tmpc_fin2_xStar_ne_zero
    {xStar : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hxStar : IsDcnnTmpcFeasible tmpcNets tmpcZ tmpcU0 tmpcY0 tmpcWMin tmpcWMax (-10) 100 0 2 1 0
      xStar.1 xStar.2.1 xStar.2.2)
    (hmin : IsMinOn (fun x ↦ dcnnCost 1 1 1 tmpcY0 x.2.1 x.2.2 x.1)
      {x | IsDcnnTmpcFeasible tmpcNets tmpcZ tmpcU0 tmpcY0 tmpcWMin tmpcWMax (-10) 100 0 2 1 0
        x.1 x.2.1 x.2.2} xStar) :
    xStar.1 ≠ 0 := by
  let sMinAlt : Fin 2 → ℝ := fun i ↦
    tubeLowerRhs (tmpcNets i) tmpcZ tmpcU0 tmpcUAlt (tmpcY0 i) (tmpcWMin i)
  let sMaxAlt : Fin 2 → ℝ := fun i ↦
    tubeUpperRhs (tmpcNets i) tmpcZ tmpcU0 tmpcUAlt (tmpcY0 i) (tmpcWMax i)
  have hsMaxAlt_val : ∀ i : Fin 2, sMaxAlt i = 1 / 2 - ((i.1 : ℝ) + 1) := fun i ↦ by
    dsimp only [sMaxAlt]
    rw [tubeUpperRhs_def, tmpcPosNet_eval_formula i tmpcZ tmpcUAlt (by norm_num [tmpcZ]),
      tmpcNegNet_eval_formula i tmpcZ tmpcU0 (fun _ ↦ by norm_num [tmpcU0]),
      tmpcNets_negControlGrad_eq i tmpcZ tmpcU0 (fun _ ↦ by norm_num [tmpcU0]), tmpcY0_eq i]
    have hdot : dotProduct (fun _ : Fin (i.1 + 1) ↦ (2 : ℝ))
        (horizonSlice (tmpcUAlt - tmpcU0) i) = (i.1 : ℝ) + 1 := by
      rw [dotProduct]
      simp [horizonSlice_apply, tmpcUAlt, tmpcU0]
    rw [hdot]
    simp only [tmpcZ, tmpcU0, tmpcWMax, Finset.sum_const_zero, add_zero]
    ring
  have hsMinAlt_val : ∀ i : Fin 2, sMinAlt i = -1 / 2 - ((i.1 : ℝ) + 1) := fun i ↦ by
    dsimp only [sMinAlt]
    rw [tubeLowerRhs_def, tmpcNegNet_eval_formula i tmpcZ tmpcUAlt (fun _ ↦ by norm_num [tmpcUAlt]),
      tmpcPosNet_eval_formula i tmpcZ tmpcU0 (by norm_num [tmpcZ]), tmpcNets_posControlGrad_zero,
      zero_dotProduct, tmpcY0_eq i]
    simp only [tmpcZ, tmpcUAlt, tmpcWMin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hfeasAlt : IsDcnnTmpcFeasible tmpcNets tmpcZ tmpcU0 tmpcY0 tmpcWMin tmpcWMax
      (-10) 100 0 2 1 0 tmpcUAlt sMinAlt sMaxAlt := by
    refine ⟨fun i ↦ ⟨le_rfl, le_rfl⟩, fun i ↦ ?_, ⟨fun _ ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [tmpcY0_eq i, hsMinAlt_val i, hsMaxAlt_val i]
      have hi : (i.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.2
      have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      exact ⟨by linarith, by linarith⟩
    · norm_num [tmpcUAlt]
    · by_cases hi : i.1 = 0
      · simp [controlStepIncrement_def, hi, tmpcUAlt]; norm_num
      · simp [controlStepIncrement_def, hi, tmpcUAlt]
  have hcost_u0 : dcnnCost 1 1 1 tmpcY0 xStar.2.1 xStar.2.2 xStar.1 ≤
      dcnnCost 1 1 1 tmpcY0 sMinAlt sMaxAlt tmpcUAlt :=
    @hmin (tmpcUAlt, sMinAlt, sMaxAlt) hfeasAlt
  have hw_le : ∀ i : Fin 2, tmpcWMin i ≤ tmpcWMax i := fun _ ↦ by norm_num [tmpcWMin, tmpcWMax]
  intro hx0
  have hsStar_lb : ∀ i : Fin 2, 1 / 2 ≤ xStar.2.2 i := fun i ↦ by
    have hup := (hxStar.1 i).1
    rw [hx0] at hup
    have hself : tubeUpperRhs (tmpcNets i) tmpcZ tmpcU0 0 (tmpcY0 i) (tmpcWMax i) = 1 / 2 := by
      dsimp only [tmpcY0]
      rw [show (0 : Fin 2 → ℝ) = tmpcU0 from rfl,
        tubeUpperRhs_self (tmpcNets i) tmpcZ tmpcU0 (tmpcWMax i)]
      norm_num [tmpcWMax]
    exact hself.symm.trans_le hup
  have hcost_star_lb : 2 * (5 / 2 : ℝ) ^ 2 ≤ dcnnCost 1 1 1 tmpcY0 xStar.2.1 xStar.2.2 xStar.1 := by
    have hsStar := sMin_le_sMax_of_isTubeBounds tmpcNets_convex hxStar.1 hw_le
    rw [dcnnCost_eq_closedForm (by norm_num) 1 1 hsStar, dcnnClosedFormCost_def, Fin.sum_univ_two]
    have hi_term : ∀ i : Fin 2,
        (5 / 2 : ℝ) ^ 2 ≤
          1 * (excessActivity (tmpcY0 i + xStar.2.2 i) 1) ^ 2 + 1 * (xStar.1 i) ^ 2 := fun i ↦ by
      have hpos : (5 / 2 : ℝ) ≤ excessActivity (tmpcY0 i + xStar.2.2 i) 1 := by
        rw [tmpcY0_eq i, excessActivity_eq_sub_of_ge (by linarith [hsStar_lb i])]
        linarith [hsStar_lb i]
      have hsq : (5 / 2 : ℝ) ^ 2 ≤ (excessActivity (tmpcY0 i + xStar.2.2 i) 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hpos 2
      have hrx : 0 ≤ (1 : ℝ) * (xStar.1 i) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      nlinarith
    linarith [hi_term 0, hi_term 1]
  have hsAlt_le : ∀ i : Fin 2, sMinAlt i ≤ sMaxAlt i := fun i ↦ by
    rw [hsMinAlt_val i, hsMaxAlt_val i]
    linarith
  have hcost_alt_ub : dcnnCost 1 1 1 tmpcY0 sMinAlt sMaxAlt tmpcUAlt ≤ 5 := by
    rw [dcnnCost_eq_closedForm (by norm_num) 1 1 hsAlt_le, dcnnClosedFormCost_def,
      Fin.sum_univ_two]
    have hi_term : ∀ i : Fin 2,
        1 * (excessActivity (tmpcY0 i + sMaxAlt i) 1) ^ 2 + 1 * (tmpcUAlt i) ^ 2 ≤ 5 / 2 :=
      fun i ↦ by
      have hex : excessActivity (tmpcY0 i + sMaxAlt i) 1 ≤ 3 / 2 := by
        rw [tmpcY0_eq i, hsMaxAlt_val i]
        have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
        by_cases hge : (1 : ℝ) ≤ 3 + (1 / 2 - ((i.1 : ℝ) + 1))
        · rw [excessActivity_eq_sub_of_ge hge]
          linarith
        · rw [excessActivity_eq_zero_of_le (le_of_not_ge hge)]
          norm_num
      have hsq : (excessActivity (tmpcY0 i + sMaxAlt i) 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (excessActivity_nonneg _ _) hex 2
      have hu2 : (1 : ℝ) * (tmpcUAlt i) ^ 2 = 1 / 4 := by norm_num [tmpcUAlt]
      nlinarith
    linarith [hi_term 0, hi_term 1]
  have hcontra : (2 : ℝ) * (5 / 2 : ℝ) ^ 2 ≤ 5 :=
    le_trans (le_trans hcost_star_lb hcost_u0) hcost_alt_ub
  norm_num at hcontra

/-- Concrete non-degenerate `2`-step (`N = 2`) intended-domain witness connecting `IcnnPair`,
`IsDcnnTmpcFeasible`, `exists_dcnnTmpc_optimal`, `unique_u_of_isMinOn_dcnnTmpc`,
`output_mem_Icc_of_isDcnnTmpcFeasible`, and `alg1_update_feasible` / `alg1_update_cost_le`, with
strictly nonzero optimal DBS stimulation `xStar.1 ≠ 0` reducing excess pathological beta
activity. -/
theorem exists_dcnnTmpc_fin2_witness :
    ∃ (nets : (i : Fin 2) → IcnnPair (1 + (i.1 + 1))) (z : Fin 1 → ℝ)
      (u0 wMin wMax : Fin 2 → ℝ) (yMin yMax uMin uMax duMax uPrev Q R β₀ : ℝ),
      (∀ i, (nets i).IsConvex) ∧
      (∀ i, wMin i < wMax i) ∧
      0 < Q ∧ 0 < R ∧
      ∃ xStar : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
        let y0 := fun i ↦ (nets i).eval (predictorInput z u0 i)
        xStar.1 ≠ 0 ∧
        IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
          xStar.1 xStar.2.1 xStar.2.2 ∧
        IsMinOn (fun x ↦ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1)
          {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
            x.1 x.2.1 x.2.2} xStar ∧
        (∀ x₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
          IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
            x₂.1 x₂.2.1 x₂.2.2 →
          IsMinOn (fun x ↦ dcnnCost Q R β₀ y0 x.2.1 x.2.2 x.1)
            {x | IsDcnnTmpcFeasible nets z u0 y0 wMin wMax yMin yMax uMin uMax duMax uPrev
              x.1 x.2.1 x.2.2} x₂ →
          x₂.1 = xStar.1) ∧
        (∀ w : Fin 2 → ℝ, (∀ i, w i ∈ Set.Icc (wMin i) (wMax i)) →
          ∀ i, multiStepPredict nets z xStar.1 w i ∈ Set.Icc yMin yMax) ∧
        IsDcnnTmpcFeasible nets z xStar.1 (dcnnNomUpdate nets z xStar.1) wMin wMax
          yMin yMax uMin uMax duMax uPrev xStar.1 wMin wMax ∧
        dcnnCost Q R β₀ (dcnnNomUpdate nets z xStar.1) wMin wMax xStar.1 ≤
          dcnnCost Q R β₀ y0 xStar.2.1 xStar.2.2 xStar.1 := by
  have hw_le : ∀ i : Fin 2, tmpcWMin i ≤ tmpcWMax i := fun _ ↦ by norm_num [tmpcWMin, tmpcWMax]
  obtain ⟨xStar, hxStar, hmin⟩ :=
    exists_dcnnTmpc_optimal tmpcNets_convex tmpcZ tmpcU0 tmpcY0 tmpcWMin tmpcWMax hw_le
      (-10) 100 0 2 1 0 (Q := 1) (by norm_num) 1 1 ⟨(tmpcU0, tmpcWMin, tmpcWMax), tmpc_fin2_feas0⟩
  have hlt_zero : xStar.1 ≠ 0 := tmpc_fin2_xStar_ne_zero hxStar hmin
  refine ⟨tmpcNets, tmpcZ, tmpcU0, tmpcWMin, tmpcWMax, -10, 100, 0, 2, 1, 0, 1, 1, 1,
    tmpcNets_convex, fun _ ↦ by norm_num [tmpcWMin, tmpcWMax], by norm_num, by norm_num,
    xStar, hlt_zero, hxStar, hmin, ?_, ?_, ?_, ?_⟩
  · intro x₂ hx₂ hmin₂
    exact unique_u_of_isMinOn_dcnnTmpc tmpcNets_convex hw_le (by norm_num) (by norm_num) 1
      hx₂ hxStar hmin₂ hmin
  · intro w hw i
    exact output_mem_Icc_of_isDcnnTmpcFeasible tmpcNets_convex hxStar hw i
  · exact alg1_update_feasible tmpcNets_convex hw_le hxStar
  · exact alg1_update_cost_le tmpcNets_convex hw_le hxStar.1 (by norm_num) 1 1

end Witnesses

end Dynamics

end Papers.arxiv_2504_00618
