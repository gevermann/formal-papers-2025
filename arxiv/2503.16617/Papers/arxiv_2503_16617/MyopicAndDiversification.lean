module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malav Patel, Kento Tomita, and Koki Ho,
"Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational
Awareness", arXiv:2503.16617 (v1), https://arxiv.org/abs/2503.16617. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2503_16617.BilevelPhasing

/-!
# Myopic Policy Optimality Gap and Control Diversification via MaxMin

Formalization of the nearest-target myopic tasking policy, infeasibility of the literal scalar
minimum-distance formula in Equation (5), universal suboptimality of myopic tasking, exact
optimality of myopic tasking under distance-antitone information gains, strict suboptimality under
heterogeneous target observability, the Relative Optimality Gap (ROG) and its asymptotic vanishing
under close approaches, and per-target observation budgets demonstrating target starvation under the
cumulative (`Max`) objective versus guaranteed positive target allocation under the minimum-target
(`MaxMin`) objective from Sections 4.4 and 4.5 of Malav Patel, Kento Tomita, and Koki Ho,
*Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness*
(`arXiv:2503.16617v1`).

## Main declarations

- **Myopic nearest-target tasking policy**:
  `myopicTarget`, `myopicTarget_spec`, `myopicSchedule`, `isOneHotVec_myopicSchedule`,
  `isFeasibleTasking_myopicSchedule`, and `exists_literal_eq5_infeasible`.
- **Myopic vs. optimal cumulative information**:
  `cumulInfoObj_myopicSchedule_le_optimal`,
  `cumulInfoObj_myopicSchedule_eq_optimal_of_antitone_dist`,
  `cumulInfoObj_myopicSchedule_eq_optimal_invCube`, and
  `exists_myopicSchedule_strictly_suboptimal`.
- **Relative Optimality Gap (ROG) and close-approach vanishing**:
  `relativeOptimalityGap`, `relativeOptimalityGap_nonneg`, `relativeOptimalityGap_le_one`,
  `relativeOptimalityGap_eq_zero_iff`, and `tendsto_relativeOptimalityGap_close_approach`.
- **Per-target observation budget, Max starvation, and MaxMin diversification**:
  `targetObsCount`, `targetObsBudget`, `targetObsBudget_nonneg`, `sum_targetObsBudget_le_one`,
  `sum_targetObsBudget_eq_one_of_oneHot`, `targetObsBudget_eq_zero_of_strictly_dominated`, and
  `le_targetObsBudget_of_minTargetInfoObj_ge`.

## Source correspondence

Corresponds to `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`):
- **Section 4.4, Case Study 2: Sub-Optimality of the Myopic Policy (`\label{eq:5}`,
  lines 318–366)**:
  `myopicTarget`, `myopicSchedule`, `isFeasibleTasking_myopicSchedule`,
  `exists_literal_eq5_infeasible`, `cumulInfoObj_myopicSchedule_le_optimal`,
  `cumulInfoObj_myopicSchedule_eq_optimal_of_antitone_dist`,
  `exists_myopicSchedule_strictly_suboptimal`, `relativeOptimalityGap`, and
  `tendsto_relativeOptimalityGap_close_approach`.
- **Section 4.5, Case Study 3: Using the MaxMin Objective to Diversify Control (lines 368–395)**:
  `targetObsCount`, `targetObsBudget`, `sum_targetObsBudget_le_one`,
  `targetObsBudget_eq_zero_of_strictly_dominated`, and `le_targetObsBudget_of_minTargetInfoObj_ge`.

## Formalization Notes

One formalization note on Section 4.4 (`AAStemplatev2_0_6.tex`, line 324, `arXiv:2503.16617v1`):
- Equation (5) (line 324) writes $u^{\mathrm{myop}}_{ijk} = \min_j \{ \| \boldsymbol{r}_i(t_k) -
  \boldsymbol{r}_j(t_k) \| \}$, equating the binary decision variable $u_{ijk} \in \{0, 1\}$ with
  the minimum Euclidean distance scalar itself rather than the nearest-target indicator
  $\mathbf{1}_{j = \arg\min_{j'} \| \boldsymbol{r}_i(t_k) - \boldsymbol{r}_{j'}(t_k) \|}$ used
  in lines 327–365. Whenever $\min_{j'} \| \boldsymbol{r}_i(t_k) - \boldsymbol{r}_{j'}(t_k) \| > 1$
  (for instance in `circularLagrangeConstellation`, where every observer-target distance is at
  least $3$), the literal scalar value violates `IsFeasibleTasking`
  (`exists_literal_eq5_infeasible`), whereas the nearest-target indicator `myopicSchedule` is always
  binary-feasible (`isFeasibleTasking_myopicSchedule`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_16617

open Optimization PaperLib

/-! ### Myopic nearest-target tasking policy -/

section MyopicPolicy

/-- Nearest target `j*(i, k)` minimizing Euclidean distance `‖rTar j k - rObs i k‖` for observer
`i` at epoch `k` over `N ≥ 1` targets. -/
noncomputable def myopicTarget {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (i : Fin M) (k : Fin L) : Fin N :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖rTar j k - rObs i k‖)).choose

lemma myopicTarget_def {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (i : Fin M) (k : Fin L) :
    myopicTarget rObs rTar i k =
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ ‖rTar j k - rObs i k‖)).choose := rfl

/-- The target `myopicTarget rObs rTar i k` attains the minimum Euclidean distance
`min_j ‖rTar j k - rObs i k‖`. -/
theorem myopicTarget_spec {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (i : Fin M) (k : Fin L) :
    ‖rTar (myopicTarget rObs rTar i k) k - rObs i k‖ =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖rTar j k - rObs i k‖) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ ‖rTar j k - rObs i k‖)).choose_spec.2.symm

/-- Binary nearest-target myopic schedule assigning each observer `i` at epoch `k` to
`myopicTarget rObs rTar i k`. -/
noncomputable def myopicSchedule {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)) :
    Fin M → Fin N → Fin L → ℝ :=
  fun i j k ↦ (Pi.single (myopicTarget rObs rTar i k) 1 : Fin N → ℝ) j

lemma myopicSchedule_def {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)) :
    myopicSchedule rObs rTar =
      fun i j k ↦ (Pi.single (myopicTarget rObs rTar i k) 1 : Fin N → ℝ) j := rfl

@[simp, grind =]
lemma myopicSchedule_apply {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (i : Fin M) (j : Fin N) (k : Fin L) :
    myopicSchedule rObs rTar i j k =
      (Pi.single (myopicTarget rObs rTar i k) 1 : Fin N → ℝ) j := rfl

/-- Every `(i, k)` slice of `myopicSchedule rObs rTar` is a one-hot vector. -/
theorem isOneHotVec_myopicSchedule {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (i : Fin M) (k : Fin L) :
    IsOneHotVec (fun j ↦ myopicSchedule rObs rTar i j k) :=
  isOneHotVec_iff_exists_single.mpr ⟨myopicTarget rObs rTar i k, rfl⟩

/-- The nearest-target myopic schedule `myopicSchedule rObs rTar` is binary-feasible. -/
theorem isFeasibleTasking_myopicSchedule {M N L : ℕ} [NeZero N]
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)) :
    IsFeasibleTasking (myopicSchedule rObs rTar) := by
  refine ⟨fun i j k ↦ (isOneHotVec_myopicSchedule rObs rTar i k).1 j, fun i k ↦ ?_⟩
  rw [(isOneHotVec_myopicSchedule rObs rTar i k).2]

/-- Infeasibility of the literal scalar minimum-distance formula in Equation (5): for any
constellation phase vector `x` where all observer-target separations exceed `1` (such as
`circularLagrangeConstellation`), setting `u i j k = min_{j'} ‖rTar j' k - rObs i k‖` violates
binary tasking feasibility. -/
theorem exists_literal_eq5_infeasible :
    let C := circularLagrangeConstellation
    let x : Fin 2 → ℝ := 0
    let uLiteral : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i _ k ↦
      Finset.univ.inf' Finset.univ_nonempty
        (fun j' ↦ ‖C.targetGridPos j' k - C.obsGridPos x i k‖)
    ¬ IsFeasibleTasking uLiteral := by
  intro C x uLiteral hfeas
  have h01 := (hfeas.1 0 0 0).le_one
  have hge : (3 : ℝ) ≤ uLiteral 0 0 0 := by
    dsimp only [uLiteral]
    rw [Finset.le_inf'_iff]
    intro j _
    rw [norm_sub_rev]
    have h3 : (3 : ℝ) ≤ ‖C.singleObsPos 0 (x 0) (C.timeGrid 0) - C.targetGridPos j 0‖ := by
      have hobs : ‖C.singleObsPos 0 (x 0) (C.timeGrid 0)‖ = 4 := by
        rw [CR3BPConstellation.singleObsPos_apply, circularLagrangeConstellation_obsOrbit,
          Dynamics.cr3bpPhaseShift_apply, Dynamics.norm_cr3bpCircularOrbit]
        norm_num
      have hp1 : Dynamics.cr3bpPrimary1 0 = 0 := by
        ext a; fin_cases a <;> simp
      have htar : ‖C.targetGridPos j 0‖ = 1 := by
        rw [CR3BPConstellation.targetGridPos_apply]
        fin_cases j
        · have hd := Dynamics.cr3bpDist1_cr3bpLagrangeL4 0
          rw [Dynamics.cr3bpDist1_def, hp1, sub_zero] at hd
          exact hd
        · have hd := Dynamics.cr3bpDist1_cr3bpLagrangeL5 0
          rw [Dynamics.cr3bpDist1_def, hp1, sub_zero] at hd
          exact hd
      have htri := norm_sub_norm_le
        (C.singleObsPos 0 (x 0) (C.timeGrid 0)) (C.targetGridPos j 0)
      linarith
    simpa [CR3BPConstellation.obsGridPos_apply, CR3BPConstellation.obsPos_apply] using h3
  linarith

end MyopicPolicy

/-! ### Myopic vs. optimal cumulative information -/

section MyopicOptimality

/-- For nonnegative information coefficients `A`, myopic control never exceeds the optimal
cumulative information value `closedFormMaxTaskingVal A`. -/
theorem cumulInfoObj_myopicSchedule_le_optimal {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 ≤ A i j k)
    (rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)) :
    cumulInfoObj A (myopicSchedule rObs rTar) ≤ closedFormMaxTaskingVal A :=
  cumulInfoObj_le_closedFormMaxTaskingVal hA
    (isFeasibleTasking_myopicSchedule rObs rTar).isLPFeasibleTasking

/-- Exact optimality of myopic control when observer and target positions are distinct and
information gain is a nonincreasing function of observer-target distance
(`A i j k = f ‖rTar j k - rObs i k‖` with `AntitoneOn f (Set.Ioi 0)`). -/
theorem cumulInfoObj_myopicSchedule_eq_optimal_of_antitone_dist {M N L : ℕ} [NeZero N]
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0))
    {rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3)}
    {rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)}
    (hne : ∀ i j k, rObs i k ≠ rTar j k) :
    let A : Fin M → Fin N → Fin L → ℝ := fun i j k ↦ f ‖rTar j k - rObs i k‖
    cumulInfoObj A (myopicSchedule rObs rTar) = closedFormMaxTaskingVal A := by
  intro A
  simp only [cumulInfoObj_apply, myopicSchedule_apply, closedFormMaxTaskingVal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum :
      ∑ j : Fin N, (Pi.single (myopicTarget rObs rTar i k) (1 : ℝ) : Fin N → ℝ) j * A i j k =
        A i (myopicTarget rObs rTar i k) k := by
    simp [Pi.single_apply]
  rw [hsum]
  refine le_antisymm
    (Finset.le_sup' (fun j ↦ A i j k) (Finset.mem_univ (myopicTarget rObs rTar i k))) ?_
  rw [Finset.sup'_le_iff]
  intro j _
  have hdist : ‖rTar (myopicTarget rObs rTar i k) k - rObs i k‖ ≤ ‖rTar j k - rObs i k‖ := by
    rw [myopicTarget_spec]
    exact Finset.inf'_le (fun j' ↦ ‖rTar j' k - rObs i k‖) (Finset.mem_univ j)
  have hpos₁ : 0 < ‖rTar (myopicTarget rObs rTar i k) k - rObs i k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne i (myopicTarget rObs rTar i k) k).symm)
  have hpos₂ : 0 < ‖rTar j k - rObs i k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne i j k).symm)
  exact hf hpos₁ hpos₂ hdist

/-- In particular, under uniform inverse-cube observation Jacobians `invCubeObsJacobian S` with
identical state transition `Φ` and positive definite noise covariance `R`, myopic control attains
the exact cumulative information maximum on any collision-free configuration
(`rObs i k ≠ rTar j k`). -/
theorem cumulInfoObj_myopicSchedule_eq_optimal_invCube {M N L : ℕ} [NeZero N]
    {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (Φ : Matrix d d ℝ) (S : Matrix m d ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    {rObs : Fin M → Fin L → EuclideanSpace ℝ (Fin 3)}
    {rTar : Fin N → Fin L → EuclideanSpace ℝ (Fin 3)}
    (hne : ∀ i j k, rObs i k ≠ rTar j k) :
    let A : Fin M → Fin N → Fin L → ℝ := fun i j k ↦
      (propagatedInfoMatrix Φ (invCubeObsJacobian S (rObs i k) (rTar j k)) R).trace
    cumulInfoObj A (myopicSchedule rObs rTar) = closedFormMaxTaskingVal A := by
  intro A
  have hc : 0 ≤ (propagatedInfoMatrix Φ S R).trace := trace_propagatedInfoMatrix_nonneg hR
  have hf : AntitoneOn (fun r : ℝ ↦ (propagatedInfoMatrix Φ S R).trace / r ^ 6) (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    exact div_le_div_of_nonneg_left hc (pow_pos (Set.mem_Ioi.mp hr₁) 6)
      (pow_le_pow_left₀ (Set.mem_Ioi.mp hr₁).le hle 6)
  have hrew : A = fun i j k ↦
      (propagatedInfoMatrix Φ S R).trace / ‖rTar j k - rObs i k‖ ^ 6 := by
    ext i j k
    exact trace_propagatedInfoMatrix_invCubeObsJacobian Φ S R (rObs i k) (rTar j k)
  rw [hrew]
  exact cumulInfoObj_myopicSchedule_eq_optimal_of_antitone_dist hf hne

/-- Strict suboptimality of myopic control under heterogeneous target observability: when target `0`
is closer (`‖rTar 0 0 - rObs 0 0‖ = 1 < 2 = ‖rTar 1 0 - rObs 0 0‖`) but target `1` has a larger
information gain (`1 < 10`), `myopicSchedule` is strictly suboptimal. -/
theorem exists_myopicSchedule_strictly_suboptimal :
    ∃ (rObs : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3))
      (rTar : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3))
      (A : Fin 1 → Fin 2 → Fin 1 → ℝ),
      (∀ i j k, 0 < A i j k) ∧
      ‖rTar 0 0 - rObs 0 0‖ < ‖rTar 1 0 - rObs 0 0‖ ∧
      cumulInfoObj A (myopicSchedule rObs rTar) < closedFormMaxTaskingVal A := by
  let rObs : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  let rTar : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3) :=
    ![fun _ ↦ WithLp.toLp 2 ![1, 0, 0], fun _ ↦ WithLp.toLp 2 ![2, 0, 0]]
  let A : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else 10
  have hd0 : ‖rTar 0 0 - rObs 0 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp [rTar, Fin.sum_univ_three]
  have hd1 : ‖rTar 1 0 - rObs 0 0‖ = 2 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp [rTar, Fin.sum_univ_three]
  have hmyop_idx : myopicTarget rObs rTar 0 0 = 0 := by
    have hle := myopicTarget_spec rObs rTar 0 0
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖rTar j 0 - rObs 0 0‖) ≤ 1 := by
      rw [← hd0]
      exact Finset.inf'_le (fun j ↦ ‖rTar j 0 - rObs 0 0‖) (Finset.mem_univ (0 : Fin 2))
    generalize hj : myopicTarget rObs rTar 0 0 = jStar at hle ⊢
    fin_cases jStar
    · rfl
    · simp only [Fin.mk_one] at hle
      rw [hd1] at hle
      linarith
  refine ⟨rObs, rTar, A, fun _ j _ ↦ by fin_cases j <;> norm_num [A], by linarith, ?_⟩
  have hmyop_val : cumulInfoObj A (myopicSchedule rObs rTar) = 1 := by
    simp [cumulInfoObj_apply, myopicSchedule_apply, hmyop_idx, A, Fin.sum_univ_two]
  have hopt_val : closedFormMaxTaskingVal A = 10 := by
    simp only [closedFormMaxTaskingVal_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      fin_cases j <;> norm_num [A]
    · exact le_trans (by norm_num [A] : (10 : ℝ) ≤ A 0 1 0)
        (Finset.le_sup' (fun j ↦ A 0 j 0) (Finset.mem_univ (1 : Fin 2)))
  linarith

end MyopicOptimality

/-! ### Relative Optimality Gap (ROG) and close-approach asymptotic vanishing -/

section RelativeOptimalityGap

/-- Relative Optimality Gap `ROG = (1 / P) * ∑ p, (fOpt p - fMyop p) / fOpt p` averaged across
`P` phase samples (Equation 6). -/
noncomputable def relativeOptimalityGap {P : ℕ}
    (fOpt fMyop : Fin P → ℝ) : ℝ :=
  (1 / (P : ℝ)) * ∑ p : Fin P, (fOpt p - fMyop p) / fOpt p

lemma relativeOptimalityGap_def {P : ℕ} (fOpt fMyop : Fin P → ℝ) :
    relativeOptimalityGap fOpt fMyop =
      (1 / (P : ℝ)) * ∑ p : Fin P, (fOpt p - fMyop p) / fOpt p := rfl

@[simp, grind =]
lemma relativeOptimalityGap_apply {P : ℕ} (fOpt fMyop : Fin P → ℝ) :
    relativeOptimalityGap fOpt fMyop =
      (1 / (P : ℝ)) * ∑ p : Fin P, (fOpt p - fMyop p) / fOpt p := rfl

/-- Nonnegativity of `relativeOptimalityGap fOpt fMyop` whenever `fMyop p ≤ fOpt p` and
`0 < fOpt p` for all `p`. -/
theorem relativeOptimalityGap_nonneg {P : ℕ} {fOpt fMyop : Fin P → ℝ}
    (hpos : ∀ p, 0 < fOpt p) (hle : ∀ p, fMyop p ≤ fOpt p) :
    0 ≤ relativeOptimalityGap fOpt fMyop := by
  rw [relativeOptimalityGap_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact div_nonneg (sub_nonneg.mpr (hle p)) (hpos p).le

/-- Upper bound `relativeOptimalityGap fOpt fMyop ≤ 1` whenever `0 ≤ fMyop p` and `0 < fOpt p` for
all `p`. -/
theorem relativeOptimalityGap_le_one {P : ℕ} [NeZero P] {fOpt fMyop : Fin P → ℝ}
    (hpos : ∀ p, 0 < fOpt p) (hnonneg : ∀ p, 0 ≤ fMyop p) :
    relativeOptimalityGap fOpt fMyop ≤ 1 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rw [relativeOptimalityGap_apply]
  have hterm : ∀ p : Fin P, (fOpt p - fMyop p) / fOpt p ≤ 1 := fun p ↦ by
    rw [div_le_one (hpos p)]
    linarith [hnonneg p]
  calc
    (1 / (P : ℝ)) * ∑ p : Fin P, (fOpt p - fMyop p) / fOpt p ≤
        (1 / (P : ℝ)) * ∑ _ : Fin P, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hterm p) (by positivity)
    _ = 1 := by simp [ne_of_gt hP_pos]

/-- When `fMyop p ≤ fOpt p` and `0 < fOpt p` for all `p`, `relativeOptimalityGap fOpt fMyop = 0`
if and only if `fMyop p = fOpt p` for every sample `p`. -/
theorem relativeOptimalityGap_eq_zero_iff {P : ℕ} [NeZero P] {fOpt fMyop : Fin P → ℝ}
    (hpos : ∀ p, 0 < fOpt p) (hle : ∀ p, fMyop p ≤ fOpt p) :
    relativeOptimalityGap fOpt fMyop = 0 ↔ ∀ p, fMyop p = fOpt p := by
  have hP_ne : (1 / (P : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne P))
  rw [relativeOptimalityGap_apply, mul_eq_zero, or_iff_right hP_ne]
  have hnonneg : ∀ p : Fin P, 0 ≤ (fOpt p - fMyop p) / fOpt p := fun p ↦
    div_nonneg (sub_nonneg.mpr (hle p)) (hpos p).le
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ hnonneg p)]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ by simp [h p]⟩
  have hp := h p (Finset.mem_univ p)
  rw [div_eq_zero_iff, or_iff_left (hpos p).ne'] at hp
  linarith

/-- Close-approach asymptotic optimality of myopic control: if along a family of configurations
indexed by separation `ε > 0`, observer `i₀` at epoch `k₀` has a close approach of distance
`0 < ‖rTar ε j₀ k₀ - rObs ε i₀ k₀‖ ≤ ε` to its nearest target `j₀` with inverse-cube Jacobian
`invCubeObsJacobian S (rObs ε i₀ k₀) (rTar ε j₀ k₀)` (`R.PosDef`, `S * Φ ≠ 0`), while all other
coefficients are nonnegative and bounded above by `B ≥ 0`, then the relative optimality gap
`(f_opt(ε) - f_myop(ε)) / f_opt(ε)` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_relativeOptimalityGap_close_approach {M N L : ℕ} [NeZero N]
    {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (Φ : Matrix d d ℝ) (S : Matrix m d ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) (hSΦ : S * Φ ≠ 0)
    (i₀ : Fin M) (j₀ : Fin N) (k₀ : Fin L) {B : ℝ} (hB : 0 ≤ B)
    (rObs : ℝ → Fin M → Fin L → EuclideanSpace ℝ (Fin 3))
    (rTar : ℝ → Fin N → Fin L → EuclideanSpace ℝ (Fin 3))
    (A : ℝ → Fin M → Fin N → Fin L → ℝ)
    (hA_nonneg : ∀ ε > 0, ∀ i j k, 0 ≤ A ε i j k)
    (hA_close : ∀ ε > 0, A ε i₀ j₀ k₀ =
      (propagatedInfoMatrix Φ (invCubeObsJacobian S (rObs ε i₀ k₀) (rTar ε j₀ k₀)) R).trace)
    (hA_bdd : ∀ ε > 0, ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → A ε i j k ≤ B)
    (hdist_pos : ∀ ε > 0, 0 < ‖rTar ε j₀ k₀ - rObs ε i₀ k₀‖)
    (hdist_le : ∀ ε > 0, ‖rTar ε j₀ k₀ - rObs ε i₀ k₀‖ ≤ ε)
    (hnearest : ∀ ε > 0, ∀ j ≠ j₀,
      ‖rTar ε j₀ k₀ - rObs ε i₀ k₀‖ < ‖rTar ε j k₀ - rObs ε i₀ k₀‖) :
    Filter.Tendsto
      (fun ε ↦
        (closedFormMaxTaskingVal (A ε) - cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε))) /
          closedFormMaxTaskingVal (A ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let c : ℝ := (propagatedInfoMatrix Φ S R).trace
  have hc : 0 < c := trace_propagatedInfoMatrix_pos hR hSΦ
  let K : ℝ := ((M * L : ℕ) : ℝ) * B
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ ε ∈ Set.Ioi (0 : ℝ),
      0 ≤ (closedFormMaxTaskingVal (A ε) -
            cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε))) /
          closedFormMaxTaskingVal (A ε) ∧
      (closedFormMaxTaskingVal (A ε) -
            cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε))) /
          closedFormMaxTaskingVal (A ε) ≤
        (K / c) * ε ^ 6 := by
    intro ε hε_mem
    have hε : 0 < ε := Set.mem_Ioi.mp hε_mem
    have hA_j₀ : c / ε ^ 6 ≤ A ε i₀ j₀ k₀ := by
      rw [hA_close ε hε, trace_propagatedInfoMatrix_invCubeObsJacobian]
      exact div_le_div_of_nonneg_left hc.le (pow_pos (hdist_pos ε hε) 6)
        (pow_le_pow_left₀ (hdist_pos ε hε).le (hdist_le ε hε) 6)
    have hA_j₀_pos : 0 < A ε i₀ j₀ k₀ := lt_of_lt_of_le (div_pos hc (pow_pos hε 6)) hA_j₀
    have hmyop_j₀ : myopicTarget (rObs ε) (rTar ε) i₀ k₀ = j₀ := by
      by_contra hne
      have hlt := hnearest ε hε (myopicTarget (rObs ε) (rTar ε) i₀ k₀) hne
      rw [myopicTarget_spec] at hlt
      have hle :
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖rTar ε j k₀ - rObs ε i₀ k₀‖) ≤
            ‖rTar ε j₀ k₀ - rObs ε i₀ k₀‖ :=
        Finset.inf'_le (fun j ↦ ‖rTar ε j k₀ - rObs ε i₀ k₀‖) (Finset.mem_univ j₀)
      linarith
    have hmyop_ge :
        A ε i₀ j₀ k₀ ≤ cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε)) := by
      rw [cumulInfoObj_apply]
      have hterm :
          myopicSchedule (rObs ε) (rTar ε) i₀ j₀ k₀ * A ε i₀ j₀ k₀ = A ε i₀ j₀ k₀ := by
        simp [myopicSchedule_apply, hmyop_j₀]
      rw [← hterm]
      have hk_le :
          myopicSchedule (rObs ε) (rTar ε) i₀ j₀ k₀ * A ε i₀ j₀ k₀ ≤
            ∑ k, myopicSchedule (rObs ε) (rTar ε) i₀ j₀ k * A ε i₀ j₀ k :=
        Finset.single_le_sum
          (fun k _ ↦ mul_nonneg
            ((isFeasibleTasking_myopicSchedule (rObs ε) (rTar ε)).1 i₀ j₀ k).nonneg
            (hA_nonneg ε hε i₀ j₀ k))
          (Finset.mem_univ k₀)
      have hj_le :
          ∑ k, myopicSchedule (rObs ε) (rTar ε) i₀ j₀ k * A ε i₀ j₀ k ≤
            ∑ j, ∑ k, myopicSchedule (rObs ε) (rTar ε) i₀ j k * A ε i₀ j k :=
        Finset.single_le_sum
          (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
            ((isFeasibleTasking_myopicSchedule (rObs ε) (rTar ε)).1 i₀ j k).nonneg
            (hA_nonneg ε hε i₀ j k))
          (Finset.mem_univ j₀)
      have hi_le :
          ∑ j, ∑ k, myopicSchedule (rObs ε) (rTar ε) i₀ j k * A ε i₀ j k ≤
            ∑ i, ∑ j, ∑ k, myopicSchedule (rObs ε) (rTar ε) i j k * A ε i j k :=
        Finset.single_le_sum
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
            ((isFeasibleTasking_myopicSchedule (rObs ε) (rTar ε)).1 i j k).nonneg
            (hA_nonneg ε hε i j k))
          (Finset.mem_univ i₀)
      linarith
    have hopt_le : closedFormMaxTaskingVal (A ε) ≤ A ε i₀ j₀ k₀ + K := by
      rw [closedFormMaxTaskingVal_apply]
      have hpair :
          ∑ i, ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A ε i j k) =
            ∑ p : Fin M × Fin L,
              Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A ε p.1 j p.2) := by
        rw [Fintype.sum_prod_type]
      rw [hpair]
      have hterm_le : ∀ p : Fin M × Fin L,
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A ε p.1 j p.2) ≤
            (if p = (i₀, k₀) then A ε i₀ j₀ k₀ else 0) + B := by
        intro p
        rw [Finset.sup'_le_iff]
        intro j _
        by_cases hp : p = (i₀, k₀)
        · subst hp
          simp only [↓reduceIte]
          rcases eq_or_ne j j₀ with rfl | hjne
          · linarith
          · have hjb := hA_bdd ε hε i₀ j k₀ (by simp [hjne])
            linarith [hA_j₀_pos]
        · simp only [hp, ↓reduceIte, zero_add]
          exact hA_bdd ε hε p.1 j p.2 fun hijk ↦ hp (Prod.ext (Prod.mk.inj hijk).1
            (Prod.mk.inj (Prod.mk.inj hijk).2).2)
      calc
        ∑ p : Fin M × Fin L, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A ε p.1 j p.2) ≤
            ∑ p : Fin M × Fin L, ((if p = (i₀, k₀) then A ε i₀ j₀ k₀ else 0) + B) :=
          Finset.sum_le_sum fun p _ ↦ hterm_le p
        _ = (∑ p : Fin M × Fin L, if p = (i₀, k₀) then A ε i₀ j₀ k₀ else 0) +
              ∑ _ : Fin M × Fin L, B :=
          Finset.sum_add_distrib
        _ = A ε i₀ j₀ k₀ + K := by
          simp [K, Fintype.card_prod]
    have hopt_ge_myop :
        cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε)) ≤ closedFormMaxTaskingVal (A ε) :=
      cumulInfoObj_myopicSchedule_le_optimal (hA_nonneg ε hε) (rObs ε) (rTar ε)
    have hopt_pos : 0 < closedFormMaxTaskingVal (A ε) :=
      lt_of_lt_of_le hA_j₀_pos (le_trans hmyop_ge hopt_ge_myop)
    refine ⟨div_nonneg (sub_nonneg.mpr hopt_ge_myop) hopt_pos.le, ?_⟩
    have hnum_le :
        closedFormMaxTaskingVal (A ε) -
          cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε)) ≤ K := by linarith
    have hden_ge : c / ε ^ 6 ≤ closedFormMaxTaskingVal (A ε) :=
      le_trans hA_j₀ (le_trans hmyop_ge hopt_ge_myop)
    have hden_pos : 0 < c / ε ^ 6 := div_pos hc (pow_pos hε 6)
    calc
      (closedFormMaxTaskingVal (A ε) -
          cumulInfoObj (A ε) (myopicSchedule (rObs ε) (rTar ε))) /
        closedFormMaxTaskingVal (A ε) ≤ K / closedFormMaxTaskingVal (A ε) :=
          div_le_div_of_nonneg_right hnum_le hopt_pos.le
      _ ≤ K / (c / ε ^ 6) := div_le_div_of_nonneg_left hK hden_pos hden_ge
      _ = (K / c) * ε ^ 6 := by field_simp [hc.ne', hε.ne']
  have hlim_upper : Filter.Tendsto (fun ε : ℝ ↦ (K / c) * ε ^ 6) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ (K / c) * ε ^ 6) :=
      continuous_const.mul (continuous_id.pow 6)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hbound ε hε).1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hbound ε hε).2)

end RelativeOptimalityGap

/-! ### Per-target observation budget, Max starvation, and MaxMin diversification -/

section ObservationBudget

/-- Total number of `(observer, epoch)` observations `∑ i, ∑ k, u i j k` allocated to target
`j` under schedule `u`. -/
def targetObsCount {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) : ℝ :=
  ∑ i, ∑ k, u i j k

lemma targetObsCount_def {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetObsCount u j = ∑ i, ∑ k, u i j k := rfl

@[simp, grind =]
lemma targetObsCount_apply {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetObsCount u j = ∑ i, ∑ k, u i j k := rfl

/-- Fraction `targetObsCount u j / (M * L)` of total constellation observer-timesteps allocated
to target `j` (Section 4.5). -/
noncomputable def targetObsBudget {M N L : ℕ}
    (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) : ℝ :=
  targetObsCount u j / ((M : ℝ) * (L : ℝ))

lemma targetObsBudget_def {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetObsBudget u j = targetObsCount u j / ((M : ℝ) * (L : ℝ)) := rfl

@[simp, grind =]
lemma targetObsBudget_apply {M N L : ℕ} (u : Fin M → Fin N → Fin L → ℝ) (j : Fin N) :
    targetObsBudget u j = targetObsCount u j / ((M : ℝ) * (L : ℝ)) := rfl

/-- Nonnegativity of `targetObsBudget u j` for any LP-feasible (hence any binary-feasible)
schedule `u`. -/
theorem targetObsBudget_nonneg {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ}
    (hu : IsLPFeasibleTasking u) (j : Fin N) :
    0 ≤ targetObsBudget u j := by
  rw [targetObsBudget_apply]
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ (hu.1 i j k).1

/-- Total observation budget across all targets never exceeds `1` for any LP-feasible schedule
when `M ≥ 1` and `L ≥ 1`. -/
theorem sum_targetObsBudget_le_one {M N L : ℕ} [NeZero M] [NeZero L]
    {u : Fin M → Fin N → Fin L → ℝ} (hu : IsLPFeasibleTasking u) :
    ∑ j : Fin N, targetObsBudget u j ≤ 1 := by
  have hML : (0 : ℝ) < (M : ℝ) * (L : ℝ) := by
    have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    positivity
  simp only [targetObsBudget_apply, ← Finset.sum_div]
  rw [div_le_one hML]
  calc
    ∑ j : Fin N, targetObsCount u j = ∑ i : Fin M, ∑ k : Fin L, ∑ j : Fin N, u i j k := by
      simp only [targetObsCount_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ ≤ ∑ _ : Fin M, ∑ _ : Fin L, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hu.2 i k
    _ = (M : ℝ) * (L : ℝ) := by simp

/-- When every `(i, k)` slice of `u` is one-hot (`∑ j, u i j k = 1`), the per-target observation
budgets sum to `1`. -/
theorem sum_targetObsBudget_eq_one_of_oneHot {M N L : ℕ} [NeZero M] [NeZero L]
    {u : Fin M → Fin N → Fin L → ℝ}
    (hone : ∀ i k, IsOneHotVec (fun j ↦ u i j k)) :
    ∑ j : Fin N, targetObsBudget u j = 1 := by
  have hML : ((M : ℝ) * (L : ℝ)) ≠ 0 := by
    have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    exact mul_ne_zero hM hL
  simp only [targetObsBudget_apply, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hML]
  calc
    ∑ j : Fin N, targetObsCount u j = ∑ i : Fin M, ∑ k : Fin L, ∑ j : Fin N, u i j k := by
      simp only [targetObsCount_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ _ : Fin M, ∑ _ : Fin L, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ (hone i k).2
    _ = (M : ℝ) * (L : ℝ) := by simp

/-- Target starvation under the cumulative (`Max`) objective (Section 4.5): whenever target
`jDom` strictly dominates target `jNeg` across all observers and epochs (`A i jNeg k < A i jDom k`),
every binary-feasible maximizer `u` of `cumulInfoObj A` assigns zero observation time and zero
observation budget to `jNeg`. -/
theorem targetObsBudget_eq_zero_of_strictly_dominated {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} {u : Fin M → Fin N → Fin L → ℝ}
    {jNeg jDom : Fin N}
    (hA : ∀ i j k, 0 ≤ A i j k)
    (hu : u ∈ feasibleTaskingSet M N L)
    (hmax : IsMaxOn (cumulInfoObj A) (feasibleTaskingSet M N L) u)
    (hdom : ∀ i k, A i jNeg k < A i jDom k) :
    targetObsBudget u jNeg = 0 := by
  have hzero_entry : ∀ i k, u i jNeg k = 0 := by
    intro i k
    have hpos : ∃ j, 0 < A i j k := ⟨jDom, lt_of_le_of_lt (hA i jNeg k) (hdom i k)⟩
    have hsupp := (isOneHotVec_of_isMaxOn_feasibleTaskingSet hA hu hmax hpos).2 jNeg
    by_contra hne
    have hone : u i jNeg k = 1 := (hu.1 i jNeg k).eq_one_of_ne_zero hne
    have heq_sup := hsupp hone
    have hle_sup : A i jDom k ≤ Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ A i j' k) :=
      Finset.le_sup' (fun j' ↦ A i j' k) (Finset.mem_univ jDom)
    linarith [hdom i k]
  simp [targetObsBudget_apply, targetObsCount_apply, hzero_entry]

/-- Control diversification lower bound under the minimum-target (`MaxMin`) objective
(Section 4.5): whenever every information coefficient satisfies `A i j k ≤ CMax` (`CMax > 0`) and
a nonnegative schedule `u` achieves `m ≤ minTargetInfoObj A u` (`m > 0`), every target `j`
receives at least `m / (CMax * (M * L)) > 0` of the observation budget. -/
theorem le_targetObsBudget_of_minTargetInfoObj_ge {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    {A u : Fin M → Fin N → Fin L → ℝ} {CMax m : ℝ}
    (hu_nonneg : ∀ i j k, 0 ≤ u i j k)
    (hCMax : 0 < CMax)
    (hA_le : ∀ i j k, A i j k ≤ CMax)
    (hm : m ≤ minTargetInfoObj A u) (j : Fin N) :
    m / (CMax * ((M : ℝ) * (L : ℝ))) ≤ targetObsBudget u j := by
  have hML_pos : (0 : ℝ) < (M : ℝ) * (L : ℝ) := by
    have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    positivity
  have hgain : m ≤ targetInfoGain A u j :=
    le_trans hm (minTargetInfoObj_le_targetInfoGain A u j)
  have hgain_le : targetInfoGain A u j ≤ targetObsCount u j * CMax := by
    simp only [targetInfoGain_apply, targetObsCount_apply, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hA_le i j k) (hu_nonneg i j k)
  rw [targetObsBudget_apply, div_le_div_iff₀ (mul_pos hCMax hML_pos) hML_pos]
  nlinarith

end ObservationBudget

end Papers.arxiv_2503_16617
