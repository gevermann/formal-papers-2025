module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Tour-Savadkoohi, Jafar Fathali,
   "Inverse single facility location problem in the plane with variable coordinates",
   arXiv:2503.07016, https://arxiv.org/abs/2503.07016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07016.Defs

/-!
# Stopping Conditions, Global Optimality Repairs, and Counterexample Analysis

This module formalizes Section 3 of Tour-Savadkoohi and Fathali (`arXiv:2503.07016v1`), analyzing
the stopping conditions for the row-generation algorithms `ISFLP1` and `ISFLP2`:

1. **Unconditional inverse feasibility at termination**: For every iteration `t : ℕ` and both
   algorithms, any of the three stopping conditions `f xBar w (PSeq t) = f (xSeq t) w (PSeq t)`,
   `xBar = xSeq t`, or `PSeq (t + 1) = PSeq t` implies feasibility of `PSeq t` for the
   semi-infinite inverse problem `(A_2)`.
2. **Exact global optimality regimes**: Global `(A_2)` optimality holds at `t = 0` (under
   nonnegative unit costs), at `t = 1` for both `ISFLP1` and `ISFLP2` (under `0 ≤ cPlus + cMinus`),
   and across all iterations `t : ℕ` when the subproblems are anchored at the initial client
   configuration `P` (`IsAnchoredISFLP1Run` and `IsAnchoredISFLP2Run`).
3. **Counterexample to incremental optimality at `t = 2`**: An explicit 5-point planar rectilinear
   minisum instance with strictly positive weights `(3, 2, 1, 2, 2)` and strictly positive unit
   costs shows that literal incremental updates `P^{(k+1)} = P^{(k)} + r^{(k)} - s^{(k)}` can
   satisfy all three stopping conditions at `t = 2` with cumulative cost `30`, strictly worse than
   the true global optimum `28`.

## Main declarations

- **Feasibility under stopping conditions**: `IsISFLP1Run.isInverseFeasible_of_obj_eq`,
  `IsISFLP1Run.isInverseFeasible_of_eq`, `IsISFLP1Run.isInverseFeasible_of_PSeq_eq`,
  `IsISFLP2Run.isInverseFeasible_of_obj_eq`, `IsISFLP2Run.isInverseFeasible_of_eq`,
  `IsISFLP2Run.isInverseFeasible_of_PSeq_eq`.
- **Global optimality at `t = 0` and `t = 1`**: `isInverseOptimal_t0`,
  `IsISFLP1Run.isInverseOptimal_t1_of_obj_eq`, `IsISFLP1Run.isInverseOptimal_t1_of_eq`,
  `IsISFLP1Run.isInverseOptimal_t1_of_PSeq_eq`, `IsISFLP2Run.isInverseOptimal_t1_of_obj_eq`,
  `IsISFLP2Run.isInverseOptimal_t1_of_eq`, `IsISFLP2Run.isInverseOptimal_t1_of_PSeq_eq`.
- **Global optimality for anchored master runs**:
  `IsAnchoredISFLP1Run.isInverseOptimal_of_obj_eq`, `IsAnchoredISFLP1Run.isInverseOptimal_of_eq`,
  `IsAnchoredISFLP1Run.isInverseOptimal_of_PSeq_eq`,
  `IsAnchoredISFLP2Run.isInverseOptimal_of_obj_eq`, `IsAnchoredISFLP2Run.isInverseOptimal_of_eq`,
  `IsAnchoredISFLP2Run.isInverseOptimal_of_PSeq_eq`.
- **Explicit 5-point counterexample**: `cePoints`, `ceWeights`, `ceCPlus`, `ceCMinus`, `ceXBar`,
  `ce_isISFLP1Run`, `ce_isISFLP2Run`, `ce_stop_at_two`, `ce_not_optimal_at_two`,
  `ce_isAnchoredISFLP1Run`, `ce_isAnchoredISFLP2Run`, `ce_global_optimal_PStar`.

## Source correspondence

Anchored to `inverse-singl-cont-6-3-25.tex` (`arXiv:2503.07016v1`):

-  (Theorem 3.1): `IsISFLP1Run.isInverseFeasible_of_obj_eq`,
  `IsISFLP2Run.isInverseFeasible_of_obj_eq`, `isInverseOptimal_t0`,
  `IsISFLP1Run.isInverseOptimal_t1_of_obj_eq`, `IsISFLP2Run.isInverseOptimal_t1_of_obj_eq`,
  `IsAnchoredISFLP1Run.isInverseOptimal_of_obj_eq`,
  `IsAnchoredISFLP2Run.isInverseOptimal_of_obj_eq`.
-  (Corollary 3.2): `IsISFLP1Run.isInverseFeasible_of_eq`,
  `IsISFLP2Run.isInverseFeasible_of_eq`, `IsISFLP1Run.isInverseOptimal_t1_of_eq`,
  `IsISFLP2Run.isInverseOptimal_t1_of_eq`, `IsAnchoredISFLP1Run.isInverseOptimal_of_eq`,
  `IsAnchoredISFLP2Run.isInverseOptimal_of_eq`.
-  (Theorem 3.3): `IsISFLP1Run.isInverseFeasible_of_PSeq_eq`,
  `IsISFLP2Run.isInverseFeasible_of_PSeq_eq`, `IsISFLP1Run.isInverseOptimal_t1_of_PSeq_eq`,
  `IsISFLP2Run.isInverseOptimal_t1_of_PSeq_eq`, `IsAnchoredISFLP1Run.isInverseOptimal_of_PSeq_eq`,
  `IsAnchoredISFLP2Run.isInverseOptimal_of_PSeq_eq`.

## Formalization Notes

Theorem 3.1, Corollary 3.2, and Theorem 3.3
assert global `(A_2)` optimality of `P^{(t)}` for arbitrary iterations `t` under the literal
incremental updates `\hat{P} = P^{(t)} + r - s`. As formalized in `ce_not_optimal_at_two`, this
fails at `t = 2` (`30 > 28`), whereas both `(A_2)` feasibility for all `t`, global optimality
for `t ≤ 1`, and global optimality for all `t` under the anchored master formulation hold. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_07016

/-! ### 1. Feasibility under Stopping Conditions (All Iterations `t`) -/

section StoppingFeasibility

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
  {cPlus cMinus : Fin n → Fin 2 → ℝ} {w : Fin n → ℝ}
  {P : Fin n → EuclideanSpace ℝ (Fin 2)} {xBar : EuclideanSpace ℝ (Fin 2)}
  {PSeq rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)}
  {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}

/-- In `ISFLP1`, if `f xBar w (PSeq t) = f (xSeq t) w (PSeq t)` at iteration `t`, then `PSeq t`
together with the cumulative shifts `∑ k ∈ Finset.range t, rSeq k` and
`∑ k ∈ Finset.range t, sSeq k` is feasible for the semi-infinite inverse problem `(A_2)`. -/
theorem IsISFLP1Run.isInverseFeasible_of_obj_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hobj : f xBar w (PSeq t) = f (xSeq t) w (PSeq t)) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) :=
  isInverseFeasible_iff.mpr ⟨(h.forward_opt t).of_obj_eq hobj,
    (h.PSeq_eq_modifiedPoints_sum t).symm,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA3Feasible_iff.mp (h.step_feasible k)).2.2.1,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA3Feasible_iff.mp (h.step_feasible k)).2.2.2⟩

/-- In `ISFLP1`, if `xBar = xSeq t` at iteration `t`, then `PSeq t` with its cumulative shifts is
feasible for `(A_2)`. -/
theorem IsISFLP1Run.isInverseFeasible_of_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hx : xBar = xSeq t) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) :=
  h.isInverseFeasible_of_obj_eq t (hx ▸ rfl)

/-- In `ISFLP1`, if `PSeq (t + 1) = PSeq t` at iteration `t`, then `PSeq t` with its cumulative
shifts is feasible for `(A_2)`. -/
theorem IsISFLP1Run.isInverseFeasible_of_PSeq_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hP : PSeq (t + 1) = PSeq t) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) := by
  have hcut : f xBar w (PSeq t) ≤ f (xSeq t) w (PSeq t) := by
    rw [← hP]
    exact (isSubproblemA3Feasible_iff.mp (h.step_feasible t)).1 t le_rfl
  exact isInverseFeasible_iff.mpr ⟨(h.forward_opt t).of_obj_le hcut,
    (h.PSeq_eq_modifiedPoints_sum t).symm,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA3Feasible_iff.mp (h.step_feasible k)).2.2.1,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA3Feasible_iff.mp (h.step_feasible k)).2.2.2⟩

/-- In `ISFLP2`, if `f xBar w (PSeq t) = f (xSeq t) w (PSeq t)` at iteration `t`, then `PSeq t`
together with its cumulative shifts is feasible for `(A_2)`. -/
theorem IsISFLP2Run.isInverseFeasible_of_obj_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hobj : f xBar w (PSeq t) = f (xSeq t) w (PSeq t)) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) :=
  isInverseFeasible_iff.mpr ⟨(h.forward_opt t).of_obj_eq hobj,
    (h.PSeq_eq_modifiedPoints_sum t).symm,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA4Feasible_iff.mp (h.step_feasible k)).2.2.1,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA4Feasible_iff.mp (h.step_feasible k)).2.2.2⟩

/-- In `ISFLP2`, if `xBar = xSeq t` at iteration `t`, then `PSeq t` with its cumulative shifts is
feasible for `(A_2)`. -/
theorem IsISFLP2Run.isInverseFeasible_of_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hx : xBar = xSeq t) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) :=
  h.isInverseFeasible_of_obj_eq t (hx ▸ rfl)

/-- In `ISFLP2`, if `PSeq (t + 1) = PSeq t` at iteration `t`, then `PSeq t` with its cumulative
shifts is feasible for `(A_2)`. -/
theorem IsISFLP2Run.isInverseFeasible_of_PSeq_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hP : PSeq (t + 1) = PSeq t) :
    IsInverseFeasible f w P xBar (PSeq t)
      (∑ k ∈ Finset.range t, rSeq k) (∑ k ∈ Finset.range t, sSeq k) := by
  have hcut : f xBar w (PSeq t) ≤ f (xSeq t) w (PSeq t) := by
    rw [← hP]
    exact (isSubproblemA4Feasible_iff.mp (h.step_feasible t)).1
  exact isInverseFeasible_iff.mpr ⟨(h.forward_opt t).of_obj_le hcut,
    (h.PSeq_eq_modifiedPoints_sum t).symm,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA4Feasible_iff.mp (h.step_feasible k)).2.2.1,
    isNonnegShift_sum fun k _ ↦ (isSubproblemA4Feasible_iff.mp (h.step_feasible k)).2.2.2⟩

end StoppingFeasibility

/-! ### 2. Global Optimality at `t = 0` and `t = 1` -/

section LowIterationOptimality

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
  {cPlus cMinus : Fin n → Fin 2 → ℝ} {w : Fin n → ℝ}
  {P : Fin n → EuclideanSpace ℝ (Fin 2)} {xBar : EuclideanSpace ℝ (Fin 2)}
  {PSeq rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)}
  {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}

/-- Initialization optimality: if `f xBar w P = f x₀ w P` where `x₀` is forward-optimal for `P`
and unit modification costs are nonnegative, then `(P, 0, 0)` is globally optimal for `(A_2)`. -/
theorem isInverseOptimal_t0 (hcPlus : ∀ i j, 0 ≤ cPlus i j) (hcMinus : ∀ i j, 0 ≤ cMinus i j)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : IsForwardOptimal f w P x₀)
    (hobj : f xBar w P = f x₀ w P) :
    IsInverseOptimal f cPlus cMinus w P xBar P 0 0 :=
  IsInverseOptimal.zero_zero hcPlus hcMinus (hx₀.of_obj_eq hobj)

/-- At iteration `t = 1`, `PSeq 0 = P`, so `(A_3^{(0)})` is anchored at `P` and stopping at
`t = 1` via `f xBar w (PSeq 1) = f (xSeq 1) w (PSeq 1)` yields global `(A_2)` optimality for
`ISFLP1`. -/
theorem IsISFLP1Run.isInverseOptimal_t1_of_obj_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hobj : f xBar w (PSeq 1) = f (xSeq 1) w (PSeq 1)) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
  have hfeas : IsInverseFeasible f w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
    simpa [Finset.sum_range_one] using h.isInverseFeasible_of_obj_eq 1 hobj
  refine isInverseOptimal_iff.mpr ⟨hfeas, fun P' r' s' hf' ↦ ?_⟩
  have hsub : IsSubproblemA3Feasible f w xBar xSeq 0 P P' r' s' :=
    hf'.isSubproblemA3Feasible xSeq 0
  rw [← h.init_eq] at hsub
  exact (isSubproblemA3Optimal_iff.mp (h.step_opt 0)).2 P' r' s' hsub

/-- At iteration `t = 1`, stopping via `xBar = xSeq 1` yields global `(A_2)` optimality for
`ISFLP1`. -/
theorem IsISFLP1Run.isInverseOptimal_t1_of_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hx : xBar = xSeq 1) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) :=
  h.isInverseOptimal_t1_of_obj_eq (hx ▸ rfl)

/-- At iteration `t = 1`, stopping via `PSeq 2 = PSeq 1` yields global `(A_2)` optimality for
`ISFLP1`. -/
theorem IsISFLP1Run.isInverseOptimal_t1_of_PSeq_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hP : PSeq 2 = PSeq 1) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
  have hfeas : IsInverseFeasible f w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
    simpa [Finset.sum_range_one] using h.isInverseFeasible_of_PSeq_eq 1 hP
  refine isInverseOptimal_iff.mpr ⟨hfeas, fun P' r' s' hf' ↦ ?_⟩
  have hsub : IsSubproblemA3Feasible f w xBar xSeq 0 P P' r' s' :=
    hf'.isSubproblemA3Feasible xSeq 0
  rw [← h.init_eq] at hsub
  exact (isSubproblemA3Optimal_iff.mp (h.step_opt 0)).2 P' r' s' hsub

/-- At iteration `t = 1`, stopping via `f xBar w (PSeq 1) = f (xSeq 1) w (PSeq 1)` yields global
`(A_2)` optimality for `ISFLP2`. -/
theorem IsISFLP2Run.isInverseOptimal_t1_of_obj_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hobj : f xBar w (PSeq 1) = f (xSeq 1) w (PSeq 1)) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
  have hfeas : IsInverseFeasible f w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
    simpa [Finset.sum_range_one] using h.isInverseFeasible_of_obj_eq 1 hobj
  refine isInverseOptimal_iff.mpr ⟨hfeas, fun P' r' s' hf' ↦ ?_⟩
  have hsub : IsSubproblemA4Feasible f w xBar (xSeq 0) P P' r' s' :=
    hf'.isSubproblemA4Feasible (xSeq 0)
  rw [← h.init_eq] at hsub
  exact (isSubproblemA4Optimal_iff.mp (h.step_opt 0)).2 P' r' s' hsub

/-- At iteration `t = 1`, stopping via `xBar = xSeq 1` yields global `(A_2)` optimality for
`ISFLP2`. -/
theorem IsISFLP2Run.isInverseOptimal_t1_of_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hx : xBar = xSeq 1) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) :=
  h.isInverseOptimal_t1_of_obj_eq (hx ▸ rfl)

/-- At iteration `t = 1`, stopping via `PSeq 2 = PSeq 1` yields global `(A_2)` optimality for
`ISFLP2`. -/
theorem IsISFLP2Run.isInverseOptimal_t1_of_PSeq_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq)
    (hP : PSeq 2 = PSeq 1) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
  have hfeas : IsInverseFeasible f w P xBar (PSeq 1) (rSeq 0) (sSeq 0) := by
    simpa [Finset.sum_range_one] using h.isInverseFeasible_of_PSeq_eq 1 hP
  refine isInverseOptimal_iff.mpr ⟨hfeas, fun P' r' s' hf' ↦ ?_⟩
  have hsub : IsSubproblemA4Feasible f w xBar (xSeq 0) P P' r' s' :=
    hf'.isSubproblemA4Feasible (xSeq 0)
  rw [← h.init_eq] at hsub
  exact (isSubproblemA4Optimal_iff.mp (h.step_opt 0)).2 P' r' s' hsub

end LowIterationOptimality

/-! ### 3. Unconditional Global Optimality for Anchored Master Runs (`All t : ℕ`) -/

section AnchoredOptimality

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
  {cPlus cMinus : Fin n → Fin 2 → ℝ} {w : Fin n → ℝ}
  {P : Fin n → EuclideanSpace ℝ (Fin 2)} {xBar : EuclideanSpace ℝ (Fin 2)}
  {PSeq rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)}
  {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}

/-- Under the initial-configuration-anchored master formulation `IsAnchoredISFLP1Run`, if
`f xBar w (PSeq (t + 1)) = f (xSeq (t + 1)) w (PSeq (t + 1))` at any iteration `t : ℕ`, then
`(PSeq (t + 1), rSeq t, sSeq t)` is globally optimal for `(A_2)`. -/
theorem IsAnchoredISFLP1Run.isInverseOptimal_of_obj_eq
    (h : IsAnchoredISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hobj : f xBar w (PSeq (t + 1)) = f (xSeq (t + 1)) w (PSeq (t + 1))) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq (t + 1)) (rSeq t) (sSeq t) := by
  have hstep := isSubproblemA3Feasible_iff.mp (h.step_feasible t)
  refine isInverseOptimal_iff.mpr ⟨isInverseFeasible_iff.mpr
    ⟨(h.forward_opt (t + 1)).of_obj_eq hobj, hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩, ?_⟩
  intro P' r' s' hf'
  exact (isSubproblemA3Optimal_iff.mp (h.step_opt t)).2 P' r' s'
    (hf'.isSubproblemA3Feasible xSeq t)

/-- Under `IsAnchoredISFLP1Run`, if `xBar = xSeq (t + 1)` at any iteration `t : ℕ`, then
`(PSeq (t + 1), rSeq t, sSeq t)` is globally optimal for `(A_2)`. -/
theorem IsAnchoredISFLP1Run.isInverseOptimal_of_eq
    (h : IsAnchoredISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hx : xBar = xSeq (t + 1)) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq (t + 1)) (rSeq t) (sSeq t) :=
  h.isInverseOptimal_of_obj_eq t (hx ▸ rfl)

/-- Under `IsAnchoredISFLP1Run`, if `PSeq (t + 1) = PSeq t` at any iteration `t : ℕ`, then
`PSeq t` is globally optimal for `(A_2)` (witnessed by `(rSeq t, sSeq t)`). -/
theorem IsAnchoredISFLP1Run.isInverseOptimal_of_PSeq_eq
    (h : IsAnchoredISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hP : PSeq (t + 1) = PSeq t) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq t) (rSeq t) (sSeq t) := by
  have hstep := isSubproblemA3Feasible_iff.mp (h.step_feasible t)
  have hcut : f xBar w (PSeq t) ≤ f (xSeq t) w (PSeq t) := by
    rw [← hP]
    exact hstep.1 t le_rfl
  have hmod : modifiedPoints P (rSeq t) (sSeq t) = PSeq t := by
    rw [hstep.2.1, hP]
  refine isInverseOptimal_iff.mpr ⟨isInverseFeasible_iff.mpr
    ⟨(h.forward_opt t).of_obj_le hcut, hmod, hstep.2.2.1, hstep.2.2.2⟩, ?_⟩
  intro P' r' s' hf'
  exact (isSubproblemA3Optimal_iff.mp (h.step_opt t)).2 P' r' s'
    (hf'.isSubproblemA3Feasible xSeq t)

/-- Under the initial-configuration-anchored formulation `IsAnchoredISFLP2Run`, if
`f xBar w (PSeq (t + 1)) = f (xSeq (t + 1)) w (PSeq (t + 1))` at any iteration `t : ℕ`, then
`(PSeq (t + 1), rSeq t, sSeq t)` is globally optimal for `(A_2)`. -/
theorem IsAnchoredISFLP2Run.isInverseOptimal_of_obj_eq
    (h : IsAnchoredISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hobj : f xBar w (PSeq (t + 1)) = f (xSeq (t + 1)) w (PSeq (t + 1))) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq (t + 1)) (rSeq t) (sSeq t) := by
  have hstep := isSubproblemA4Feasible_iff.mp (h.step_feasible t)
  refine isInverseOptimal_iff.mpr ⟨isInverseFeasible_iff.mpr
    ⟨(h.forward_opt (t + 1)).of_obj_eq hobj, hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩, ?_⟩
  intro P' r' s' hf'
  exact (isSubproblemA4Optimal_iff.mp (h.step_opt t)).2 P' r' s'
    (hf'.isSubproblemA4Feasible (xSeq t))

/-- Under `IsAnchoredISFLP2Run`, if `xBar = xSeq (t + 1)` at any iteration `t : ℕ`, then
`(PSeq (t + 1), rSeq t, sSeq t)` is globally optimal for `(A_2)`. -/
theorem IsAnchoredISFLP2Run.isInverseOptimal_of_eq
    (h : IsAnchoredISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hx : xBar = xSeq (t + 1)) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq (t + 1)) (rSeq t) (sSeq t) :=
  h.isInverseOptimal_of_obj_eq t (hx ▸ rfl)

/-- Under `IsAnchoredISFLP2Run`, if `PSeq (t + 1) = PSeq t` at any iteration `t : ℕ`, then
`PSeq t` is globally optimal for `(A_2)` (witnessed by `(rSeq t, sSeq t)`). -/
theorem IsAnchoredISFLP2Run.isInverseOptimal_of_PSeq_eq
    (h : IsAnchoredISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ)
    (hP : PSeq (t + 1) = PSeq t) :
    IsInverseOptimal f cPlus cMinus w P xBar (PSeq t) (rSeq t) (sSeq t) := by
  have hstep := isSubproblemA4Feasible_iff.mp (h.step_feasible t)
  have hcut : f xBar w (PSeq t) ≤ f (xSeq t) w (PSeq t) := by
    rw [← hP]
    exact hstep.1
  have hmod : modifiedPoints P (rSeq t) (sSeq t) = PSeq t := by
    rw [hstep.2.1, hP]
  refine isInverseOptimal_iff.mpr ⟨isInverseFeasible_iff.mpr
    ⟨(h.forward_opt t).of_obj_le hcut, hmod, hstep.2.2.1, hstep.2.2.2⟩, ?_⟩
  intro P' r' s' hf'
  exact (isSubproblemA4Optimal_iff.mp (h.step_opt t)).2 P' r' s'
    (hf'.isSubproblemA4Feasible (xSeq t))

end AnchoredOptimality

/-! ### 4. Explicit 5-Point Counterexample to Incremental Optimality at `t = 2` -/

section Counterexample

/-- Initial 5-point planar configuration for the rectilinear inverse minisum counterexample:
`P₀ = (0, 0)`, `P₁ = (0, 0)`, `P₂ = (0, 0)`, `P₃ = (1, 0)`, `P₄ = (3, 0)`. -/
noncomputable def cePoints : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 0 0
  | 1 => planePt 0 0
  | 2 => planePt 0 0
  | 3 => planePt 1 0
  | 4 => planePt 3 0

/-- Client weights `(3, 2, 1, 2, 2)` (all strictly positive, total weight `10`). -/
def ceWeights : Fin 5 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2

/-- Unit positive shift costs (`cPlus 0 0 = 14`, `cPlus 1 0 = 7`, `cPlus 2 0 = 8`,
and `200` elsewhere). -/
def ceCPlus : Fin 5 → Fin 2 → ℝ
  | 0, 0 => 14
  | 1, 0 => 7
  | 2, 0 => 8
  | _, _ => 200

/-- Unit negative shift costs (`200` on all coordinates). -/
def ceCMinus : Fin 5 → Fin 2 → ℝ := fun _ _ ↦ 200

/-- Desired facility location `xBar = (2, 0)`. -/
noncomputable def ceXBar : EuclideanSpace ℝ (Fin 2) := planePt 2 0

/-- All weights in `ceWeights` are strictly positive. -/
theorem ceWeights_pos (i : Fin 5) : 0 < ceWeights i := by
  fin_cases i <;> norm_num [ceWeights]

/-- All positive unit costs in `ceCPlus` are strictly positive. -/
theorem ceCPlus_pos (i : Fin 5) (j : Fin 2) : 0 < ceCPlus i j := by
  fin_cases i <;> fin_cases j <;> norm_num [ceCPlus]

/-- All negative unit costs in `ceCMinus` are strictly positive. -/
theorem ceCMinus_pos (i : Fin 5) (j : Fin 2) : 0 < ceCMinus i j := by
  norm_num [ceCMinus]

/-- Configuration after iteration `0`: `P₁` moves from `(0, 0)` to `(2, 0)`. -/
noncomputable def ceP1 : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 0 0
  | 1 => planePt 2 0
  | 2 => planePt 0 0
  | 3 => planePt 1 0
  | 4 => planePt 3 0

/-- Configuration after iteration `1` (and at `t ≥ 2`): `P₂` also moves from `(0, 0)` to `(2, 0)`.
-/
noncomputable def ceP2 : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 0 0
  | 1 => planePt 2 0
  | 2 => planePt 2 0
  | 3 => planePt 1 0
  | 4 => planePt 3 0

/-- True global optimum configuration: `P₀` moves from `(0, 0)` to `(2, 0)` at cost `28`. -/
noncomputable def cePStar : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 2 0
  | 1 => planePt 0 0
  | 2 => planePt 0 0
  | 3 => planePt 1 0
  | 4 => planePt 3 0

/-- Iterative configuration sequence `PSeq` for the literal incremental runs. -/
noncomputable def cePSeq : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => cePoints
  | 1 => ceP1
  | _ + 2 => ceP2

/-- Forward minimizer sequence `xSeq`: `(0, 0)` at `k = 0`, `(1, 0)` at `k = 1`, and `(2, 0)` for
`k ≥ 2`. -/
noncomputable def ceXSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 0 0
  | 1 => planePt 1 0
  | _ + 2 => planePt 2 0

/-- Positive shift sequence `rSeq`: moves `P₁` by `(2, 0)` at `k = 0`, `P₂` by `(2, 0)` at `k = 1`,
and `0` thereafter. -/
noncomputable def ceRSeq : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => fun i ↦ if i = 1 then planePt 2 0 else 0
  | 1 => fun i ↦ if i = 2 then planePt 2 0 else 0
  | _ + 2 => 0

/-- Negative shift sequence `sSeq`: identically zero. -/
def ceSSeq : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0

private lemma ce_gap0_shift_from_zero {r s a : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : a = r - s) :
    2 - (|2 - a| - |0 - a|) ≤ 2 * r := by
  simp only [zero_sub, abs_neg]
  rcases le_total a 0 with h0 | h0
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos h0]
    linarith
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]
      linarith

private lemma ce_gap0_shift_from_one {r s a : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : a = 1 + r - s) :
    0 - (|2 - a| - |0 - a|) ≤ 2 * r := by
  simp only [zero_sub, abs_neg]
  rcases le_total a 0 with h0 | h0
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos h0]
    linarith
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]
      linarith

private lemma ce_gap0_lower_neg_two (a : ℝ) : -2 ≤ |2 - a| - |0 - a| := by
  simp only [zero_sub, abs_neg]
  rcases le_total a 0 with h0 | h0
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos h0]
    linarith
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]
      linarith

private lemma ce_gap1_shift_from_zero_bounds {r s a : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : a = r - s) :
    (a ≤ 1 → 1 - (|2 - a| - |1 - a|) = 0) ∧
    (1 ≤ a → 0 ≤ 1 - (|2 - a| - |1 - a|) ∧ 1 - (|2 - a| - |1 - a|) ≤ 2 ∧
      2 + (1 - (|2 - a| - |1 - a|)) ≤ 2 * r) ∧
    1 - (|2 - a| - |1 - a|) ≤ r := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      refine ⟨by linarith, by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      refine ⟨by linarith, by linarith, by linarith⟩
  · rcases le_total a 1 with h1 | h1
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rcases le_total a 2 with h2 | h2
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith

private lemma ce_gap1_shift_from_one {r s a : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : a = 1 + r - s) :
    1 - (|2 - a| - |1 - a|) ≤ 2 * r := by
  rcases le_total a 1 with h1 | h1
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private lemma ce_gap1_lower_neg_one (a : ℝ) : -1 ≤ |2 - a| - |1 - a| := by
  rcases le_total a 1 with h1 | h1
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total a 2 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private lemma ce_piecewise_abs_bound {c0 c1 c2 c3 M x : ℝ}
    (hle0 : ∀ x, x ≤ 0 → M ≤ -(c0 + c1 + c2 + c3) * x + (c1 + 2 * c2 + 3 * c3))
    (h01 : ∀ x, 0 ≤ x → x ≤ 1 → M ≤ (c0 - c1 - c2 - c3) * x + (c1 + 2 * c2 + 3 * c3))
    (h12 : ∀ x, 1 ≤ x → x ≤ 2 → M ≤ (c0 + c1 - c2 - c3) * x + (-c1 + 2 * c2 + 3 * c3))
    (h23 : ∀ x, 2 ≤ x → x ≤ 3 → M ≤ (c0 + c1 + c2 - c3) * x + (-c1 - 2 * c2 + 3 * c3))
    (hge3 : ∀ x, 3 ≤ x → M ≤ (c0 + c1 + c2 + c3) * x + (-c1 - 2 * c2 - 3 * c3)) :
    M ≤ c0 * |x| + c1 * |x - 1| + c2 * |x - 2| + c3 * |x - 3| := by
  rcases le_total x 0 with h0 | h0
  · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith [hle0 x h0]
  · rw [abs_of_nonneg h0]
    rcases le_total x 1 with h1 | h1
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith [h01 x h0 h1]
    · rw [abs_of_nonneg (by linarith)]
      rcases le_total x 2 with h2 | h2
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith [h12 x h1 h2]
      · rw [abs_of_nonneg (by linarith)]
        rcases le_total x 3 with h3 | h3
        · rw [abs_of_nonpos (by linarith)]
          linarith [h23 x h2 h3]
        · rw [abs_of_nonneg (by linarith)]
          linarith [hge3 x h3]

private lemma ce_isForwardOptimal_P0 :
    IsForwardOptimal minisumRectilinear ceWeights cePoints (planePt 0 0) := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
  simp only [Fin.sum_univ_five, ceWeights, cePoints, planePt_zero, planePt_one, sub_zero]
  norm_num
  have hy : 0 ≤ 10 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hx := ce_piecewise_abs_bound (c0 := 6) (c1 := 2) (c2 := 0) (c3 := 2) (M := 8) (x := x 0)
    (fun _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith)
    (fun _ _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  linarith

private lemma ce_isForwardOptimal_P1 :
    IsForwardOptimal minisumRectilinear ceWeights ceP1 (planePt 1 0) := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
  simp only [Fin.sum_univ_five, ceWeights, ceP1, planePt_zero, planePt_one, sub_zero]
  norm_num
  have hy : 0 ≤ 10 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hx := ce_piecewise_abs_bound (c0 := 4) (c1 := 2) (c2 := 2) (c3 := 2) (M := 10) (x := x 0)
    (fun _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith)
    (fun _ _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  linarith

private lemma ce_isForwardOptimal_P2 :
    IsForwardOptimal minisumRectilinear ceWeights ceP2 (planePt 2 0) := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
  simp only [Fin.sum_univ_five, ceWeights, ceP2, planePt_zero, planePt_one, sub_zero]
  norm_num
  have hy : 0 ≤ 10 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hx := ce_piecewise_abs_bound (c0 := 3) (c1 := 2) (c2 := 3) (c3 := 2) (M := 10) (x := x 0)
    (fun _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith)
    (fun _ _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  linarith

private lemma ce_isForwardOptimal_PStar :
    IsForwardOptimal minisumRectilinear ceWeights cePStar ceXBar := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
  simp only [Fin.sum_univ_five, ceWeights, cePStar, ceXBar, planePt_zero, planePt_one, sub_zero]
  norm_num
  have hy : 0 ≤ 10 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hx := ce_piecewise_abs_bound (c0 := 3) (c1 := 2) (c2 := 3) (c3 := 2) (M := 10) (x := x 0)
    (fun _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith) (fun _ _ _ ↦ by linarith)
    (fun _ _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  linarith

private lemma ce_coord_of_modifiedPoints {Pbase P' r' s' : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hmod : modifiedPoints Pbase r' s' = P') (i : Fin 5) :
    P' i 0 = Pbase i 0 + r' i 0 - s' i 0 := by
  have h := congrArg (fun v : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ v i 0) hmod
  simpa [modifiedPoints_apply] using h.symm

private lemma ce_modCost_ge_of_xshift {r s : Fin 5 → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hr : IsNonnegShift r) (hs : IsNonnegShift s)
    (hbound : M ≤ 14 * r 0 0 + 7 * r 1 0 + 8 * r 2 0 + 200 * r 3 0) :
    M ≤ modCost ceCPlus ceCMinus r s := by
  rw [isNonnegShift_iff] at hr hs
  rw [modCost_def, Fin.sum_univ_five]
  simp only [ceCPlus, ceCMinus]
  linarith [hr 0 0, hr 0 1, hr 1 0, hr 1 1, hr 2 0, hr 2 1, hr 3 0, hr 3 1,
    hr 4 0, hr 4 1, hs 0 0, hs 0 1, hs 1 0, hs 1 1, hs 2 0, hs 2 1, hs 3 0, hs 3 1,
    hs 4 0, hs 4 1]

private lemma ce_step0_optimal :
    IsSubproblemA4Optimal minisumRectilinear ceCPlus ceCMinus ceWeights ceXBar
      (planePt 0 0) cePoints ceP1 (ceRSeq 0) (ceSSeq 0) := by
  rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
    simp only [Fin.sum_univ_five, ceWeights, ceP1, ceXBar, planePt_zero, planePt_one]
    norm_num
  · refine funext fun i ↦ ?_
    fin_cases i <;> simp [modifiedPoints_apply, cePoints, ceP1, ceRSeq, ceSSeq]
  · rw [isNonnegShift_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceRSeq]
  · exact isNonnegShift_zero
  · intro P' r' s' hf'
    obtain ⟨hcut, hmod, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
    have hcoord := fun i ↦ ce_coord_of_modifiedPoints hmod i
    have ha0 : P' 0 0 = r' 0 0 - s' 0 0 := by simpa [cePoints] using hcoord 0
    have ha1 : P' 1 0 = r' 1 0 - s' 1 0 := by simpa [cePoints] using hcoord 1
    have ha2 : P' 2 0 = r' 2 0 - s' 2 0 := by simpa [cePoints] using hcoord 2
    have ha3 : P' 3 0 = 1 + r' 3 0 - s' 3 0 := by simpa [cePoints] using hcoord 3
    have hrn := isNonnegShift_iff.mp hr'
    have hsn := isNonnegShift_iff.mp hs'
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords] at hcut
    simp only [Fin.sum_univ_five, ceWeights, ceXBar, planePt_zero, planePt_one] at hcut
    have hc0 := ce_gap0_shift_from_zero (hrn 0 0) (hsn 0 0) ha0
    have hc1 := ce_gap0_shift_from_zero (hrn 1 0) (hsn 1 0) ha1
    have hc2 := ce_gap0_shift_from_zero (hrn 2 0) (hsn 2 0) ha2
    have hc3 := ce_gap0_shift_from_one (hrn 3 0) (hsn 3 0) ha3
    have hc4 : -2 - (|2 - P' 4 0| - |0 - P' 4 0|) ≤ 0 := by
      linarith [ce_gap0_lower_neg_two (P' 4 0)]
    have hsum : 8 ≤ 6 * r' 0 0 + 4 * r' 1 0 + 2 * r' 2 0 + 4 * r' 3 0 := by linarith
    have hlhs : modCost ceCPlus ceCMinus (ceRSeq 0) (ceSSeq 0) = 14 := by
      rw [modCost_def, Fin.sum_univ_five]
      simp [ceCPlus, ceCMinus, ceRSeq, ceSSeq]
      norm_num
    rw [hlhs]
    exact ce_modCost_ge_of_xshift hr' hs'
      (by linarith [hrn 0 0, hrn 1 0, hrn 2 0, hrn 3 0])

private lemma ce_step1_optimal :
    IsSubproblemA4Optimal minisumRectilinear ceCPlus ceCMinus ceWeights ceXBar
      (planePt 1 0) ceP1 ceP2 (ceRSeq 1) (ceSSeq 1) := by
  rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
    simp only [Fin.sum_univ_five, ceWeights, ceP2, ceXBar, planePt_zero, planePt_one]
    norm_num
  · refine funext fun i ↦ ?_
    fin_cases i <;> simp [modifiedPoints_apply, ceP1, ceP2, ceRSeq, ceSSeq]
  · rw [isNonnegShift_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceRSeq]
  · exact isNonnegShift_zero
  · intro P' r' s' hf'
    obtain ⟨hcut, hmod, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
    have hcoord := fun i ↦ ce_coord_of_modifiedPoints hmod i
    have ha0 : P' 0 0 = r' 0 0 - s' 0 0 := by simpa [ceP1] using hcoord 0
    have ha2 : P' 2 0 = r' 2 0 - s' 2 0 := by simpa [ceP1] using hcoord 2
    have ha3 : P' 3 0 = 1 + r' 3 0 - s' 3 0 := by simpa [ceP1] using hcoord 3
    have hrn := isNonnegShift_iff.mp hr'
    have hsn := isNonnegShift_iff.mp hs'
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords] at hcut
    simp only [Fin.sum_univ_five, ceWeights, ceXBar, planePt_zero, planePt_one] at hcut
    have hc1 : -1 - (|2 - P' 1 0| - |1 - P' 1 0|) ≤ 0 := by
      linarith [ce_gap1_lower_neg_one (P' 1 0)]
    have hc4 : -1 - (|2 - P' 4 0| - |1 - P' 4 0|) ≤ 0 := by
      linarith [ce_gap1_lower_neg_one (P' 4 0)]
    have hc3 := ce_gap1_shift_from_one (hrn 3 0) (hsn 3 0) ha3
    obtain ⟨hle0, hge0, _⟩ := ce_gap1_shift_from_zero_bounds (hrn 0 0) (hsn 0 0) ha0
    obtain ⟨hle2, hge2, hlin2⟩ := ce_gap1_shift_from_zero_bounds (hrn 2 0) (hsn 2 0) ha2
    set g0 := 1 - (|2 - P' 0 0| - |1 - P' 0 0|)
    set g2 := 1 - (|2 - P' 2 0| - |1 - P' 2 0|)
    have hsum : 2 ≤ 3 * g0 + g2 + 4 * r' 3 0 := by
      dsimp [g0, g2]
      linarith
    have hbound : 16 ≤ 14 * r' 0 0 + 8 * r' 2 0 + 200 * r' 3 0 := by
      rcases le_or_gt (P' 0 0) 1 with hp0 | hp0
      · have hg0 : g0 = 0 := hle0 hp0
        rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
        · have hg2 : g2 = 0 := hle2 hp2
          linarith [hrn 0 0, hrn 2 0, hrn 3 0]
        · obtain ⟨hg2_lo, _, hr2⟩ := hge2 hp2.le
          linarith [hrn 0 0, hrn 3 0]
      · obtain ⟨hg0_lo, _, hr0⟩ := hge0 hp0.le
        rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
        · have hg2 : g2 = 0 := hle2 hp2
          linarith [hrn 2 0, hrn 3 0]
        · obtain ⟨hg2_lo, _, _⟩ := hge2 hp2.le
          linarith [hlin2, hrn 3 0]
    have hlhs : modCost ceCPlus ceCMinus (ceRSeq 1) (ceSSeq 1) = 16 := by
      rw [modCost_def, Fin.sum_univ_five]
      simp [ceCPlus, ceCMinus, ceRSeq, ceSSeq]
      norm_num
    rw [hlhs]
    exact ce_modCost_ge_of_xshift hr' hs' (by linarith [hrn 1 0])

private lemma ce_step_ge2_optimal (k : ℕ) :
    IsSubproblemA4Optimal minisumRectilinear ceCPlus ceCMinus ceWeights ceXBar
      (planePt 2 0) ceP2 ceP2 (ceRSeq (k + 2)) (ceSSeq (k + 2)) := by
  rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
  refine ⟨⟨le_rfl, ?_, isNonnegShift_zero, isNonnegShift_zero⟩, ?_⟩
  · change modifiedPoints ceP2 0 0 = ceP2
    simp
  · intro P' r' s' hf'
    obtain ⟨_, _, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
    have hlhs : modCost ceCPlus ceCMinus (ceRSeq (k + 2)) (ceSSeq (k + 2)) = 0 := by
      change modCost ceCPlus ceCMinus 0 0 = 0
      simp
    rw [hlhs]
    exact modCost_nonneg (fun i j ↦ (ceCPlus_pos i j).le) (fun i j ↦ (ceCMinus_pos i j).le) hr' hs'

/-- The trajectory `(cePSeq, ceXSeq, ceRSeq, ceSSeq)` is a valid run of literal incremental
`ISFLP2`. -/
theorem ce_isISFLP2Run :
    IsISFLP2Run minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
      cePSeq ceXSeq ceRSeq ceSSeq where
  init_eq := rfl
  forward_opt k := by
    match k with
    | 0 => exact ce_isForwardOptimal_P0
    | 1 => exact ce_isForwardOptimal_P1
    | k + 2 => exact ce_isForwardOptimal_P2
  step_opt k := by
    match k with
    | 0 => exact ce_step0_optimal
    | 1 => exact ce_step1_optimal
    | k + 2 => exact ce_step_ge2_optimal k

/-- The trajectory `(cePSeq, ceXSeq, ceRSeq, ceSSeq)` is also a valid run of literal incremental
`ISFLP1`. -/
theorem ce_isISFLP1Run :
    IsISFLP1Run minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
      cePSeq ceXSeq ceRSeq ceSSeq where
  init_eq := rfl
  forward_opt := ce_isISFLP2Run.forward_opt
  step_opt k := by
    match k with
    | 0 =>
      rw [isSubproblemA3Optimal_zero_iff]
      exact ce_step0_optimal
    | 1 =>
      have h0 := isSubproblemA4Optimal_iff.mp ce_step1_optimal
      have hf0 := isSubproblemA4Feasible_iff.mp h0.1
      rw [isSubproblemA3Optimal_iff, isSubproblemA3Feasible_iff]
      refine ⟨⟨fun j hj ↦ ?_, hf0.2⟩, fun P' r' s' hf' ↦
        h0.2 P' r' s' hf'.isSubproblemA4Feasible⟩
      rcases j with _ | j
      · change minisumRectilinear ceXBar ceWeights ceP2 ≤
          minisumRectilinear (planePt 0 0) ceWeights ceP2
        rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
        simp only [Fin.sum_univ_five, ceWeights, ceP2, ceXBar, planePt_zero, planePt_one]
        norm_num
      · have hj1 : j = 0 := by omega
        subst hj1
        exact hf0.1
    | k + 2 =>
      have h0 := isSubproblemA4Optimal_iff.mp (ce_step_ge2_optimal k)
      have hf0 := isSubproblemA4Feasible_iff.mp h0.1
      rw [isSubproblemA3Optimal_iff, isSubproblemA3Feasible_iff]
      refine ⟨⟨fun j _ ↦ ?_, hf0.2⟩, fun P' r' s' hf' ↦
        h0.2 P' r' s' hf'.isSubproblemA4Feasible⟩
      rcases j with _ | _ | j
      · change minisumRectilinear ceXBar ceWeights ceP2 ≤
          minisumRectilinear (planePt 0 0) ceWeights ceP2
        rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
        simp only [Fin.sum_univ_five, ceWeights, ceP2, ceXBar, planePt_zero, planePt_one]
        norm_num
      · change minisumRectilinear ceXBar ceWeights ceP2 ≤
          minisumRectilinear (planePt 1 0) ceWeights ceP2
        rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
        simp only [Fin.sum_univ_five, ceWeights, ceP2, ceXBar, planePt_zero, planePt_one]
        norm_num
      · exact le_rfl

/-- All three stopping conditions (equal forward objective values, `ceXBar = ceXSeq 2`, and
`cePSeq 3 = cePSeq 2`) hold simultaneously at iteration `t = 2` on the counterexample
trajectory. -/
theorem ce_stop_at_two :
    minisumRectilinear ceXBar ceWeights (cePSeq 2) =
      minisumRectilinear (ceXSeq 2) ceWeights (cePSeq 2) ∧
    ceXBar = ceXSeq 2 ∧
    cePSeq 3 = cePSeq 2 :=
  ⟨rfl, rfl, rfl⟩

/-- At iteration `t = 2`, the cumulative shift cost of `(cePSeq 2, ∑ k ∈ range 2, ceRSeq k,
∑ k ∈ range 2, ceSSeq k)` equals `30`, strictly greater than `28` achieved by `(cePStar,
rStar, 0)`. Consequently, `cePSeq 2` is NOT globally optimal for `(A_2)`. -/
theorem ce_not_optimal_at_two :
    modCost ceCPlus ceCMinus (∑ k ∈ Finset.range 2, ceRSeq k) (∑ k ∈ Finset.range 2, ceSSeq k) =
      30 ∧
    ¬ IsInverseOptimal minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
        (cePSeq 2) (∑ k ∈ Finset.range 2, ceRSeq k) (∑ k ∈ Finset.range 2, ceSSeq k) ∧
    ¬ IsConfigInverseOptimal minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
        (cePSeq 2) := by
  have hcost2 :
      modCost ceCPlus ceCMinus (∑ k ∈ Finset.range 2, ceRSeq k)
        (∑ k ∈ Finset.range 2, ceSSeq k) = 30 := by
    rw [modCost_sum, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : modCost ceCPlus ceCMinus (ceRSeq 0) (ceSSeq 0) = 14 := by
      rw [modCost_def, Fin.sum_univ_five]
      simp [ceCPlus, ceCMinus, ceRSeq, ceSSeq]
      norm_num
    have hc1 : modCost ceCPlus ceCMinus (ceRSeq 1) (ceSSeq 1) = 16 := by
      rw [modCost_def, Fin.sum_univ_five]
      simp [ceCPlus, ceCMinus, ceRSeq, ceSSeq]
      norm_num
    linarith
  let rStar : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then planePt 2 0 else 0
  have hfeasStar : IsInverseFeasible minisumRectilinear ceWeights cePoints ceXBar
      cePStar rStar 0 := by
    rw [isInverseFeasible_iff]
    refine ⟨ce_isForwardOptimal_PStar, ?_, ?_, isNonnegShift_zero⟩
    · refine funext fun i ↦ ?_
      fin_cases i <;> simp [modifiedPoints_apply, cePoints, cePStar, rStar]
    · rw [isNonnegShift_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [rStar]
  have hcostStar : modCost ceCPlus ceCMinus rStar 0 = 28 := by
    rw [modCost_def, Fin.sum_univ_five]
    simp only [ceCPlus, ceCMinus, rStar, Pi.zero_apply, PiLp.zero_apply, mul_zero, add_zero]
    norm_num
  refine ⟨hcost2, fun hopt ↦ ?_, fun hcfg ↦ ?_⟩
  · have hle := (isInverseOptimal_iff.mp hopt).2 cePStar rStar 0 hfeasStar
    linarith
  · obtain ⟨r, s, hopt⟩ := isConfigInverseOptimal_iff.mp hcfg
    obtain ⟨hf, hmin⟩ := isInverseOptimal_iff.mp hopt
    obtain ⟨_, hmod, hr, hs⟩ := isInverseFeasible_iff.mp hf
    have hle1 : minConfigCost ceCPlus ceCMinus cePoints (cePSeq 2) ≤ modCost ceCPlus ceCMinus r s :=
      minConfigCost_le_modCost_of_nonneg (fun i j ↦ (ceCPlus_pos i j).le)
        (fun i j ↦ (ceCMinus_pos i j).le) hmod hr hs
    have hle2 := hmin cePStar rStar 0 hfeasStar
    have hmc : minConfigCost ceCPlus ceCMinus cePoints (cePSeq 2) = 30 := by
      rw [minConfigCost_eq_sum, Fin.sum_univ_five]
      simp only [ceCPlus, ceCMinus, cePoints, cePSeq, ceP2, planePt_zero, planePt_one]
      norm_num
    linarith

private lemma ce_weight_ge_two_of_forwardOpt {P' : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hopt : IsForwardOptimal minisumRectilinear ceWeights P' ceXBar) :
    5 ≤ ∑ i : Fin 5, if 2 ≤ P' i 0 then ceWeights i else 0 := by
  classical
  let S : Finset (Fin 5) := Finset.univ.filter fun i ↦ P' i 0 < 2
  by_cases hS : S.Nonempty
  · let delta := (S.inf' hS fun i ↦ 2 - P' i 0) / 2
    have hdelta_pos : 0 < delta := by
      refine half_pos ((Finset.lt_inf'_iff hS).mpr fun i hi ↦ ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      linarith
    have hdelta_le : ∀ i ∈ S, 2 * delta ≤ 2 - P' i 0 := fun i hi ↦ by
      have hinf := Finset.inf'_le (fun j ↦ 2 - P' j 0) hi
      dsimp only [delta]
      linarith
    have hcut := (isForwardOptimal_iff.mp hopt) (planePt (2 - delta) 0)
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords] at hcut
    have hdiff : ∑ i : Fin 5, ceWeights i * (|2 - P' i 0| - |(2 - delta) - P' i 0|) ≤ 0 := by
      have hid : ∑ i : Fin 5, ceWeights i * (|2 - P' i 0| - |(2 - delta) - P' i 0|) =
          (∑ i : Fin 5, ceWeights i * (|2 - P' i 0| + |0 - P' i 1|)) -
            (∑ i : Fin 5, ceWeights i * (|(2 - delta) - P' i 0| + |0 - P' i 1|)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hid]
      simpa [ceXBar, planePt_zero, planePt_one] using sub_nonpos.mpr hcut
    have hterm : ∀ i : Fin 5, ceWeights i * (|2 - P' i 0| - |(2 - delta) - P' i 0|) =
        delta * (if P' i 0 < 2 then ceWeights i else -ceWeights i) := by
      intro i
      split_ifs with hi
      · have hiS : i ∈ S := by simp [S, hi]
        have hle := hdelta_le i hiS
        rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    simp only [hterm, ← Finset.mul_sum] at hdiff
    have hsum_nonpos : ∑ i : Fin 5, (if P' i 0 < 2 then ceWeights i else -ceWeights i) ≤ 0 :=
      nonpos_of_mul_nonpos_right hdiff hdelta_pos
    have hsplit : ∑ i : Fin 5, (if P' i 0 < 2 then ceWeights i else -ceWeights i) =
        10 - 2 * ∑ i : Fin 5, (if 2 ≤ P' i 0 then ceWeights i else 0) := by
      have htot : ∑ i : Fin 5, ceWeights i = 10 := by
        rw [Fin.sum_univ_five]
        norm_num [ceWeights]
      have hid : ∑ i : Fin 5, ((if P' i 0 < 2 then ceWeights i else -ceWeights i) +
          2 * (if 2 ≤ P' i 0 then ceWeights i else 0)) = ∑ i : Fin 5, ceWeights i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h1 h2 h2
        · exfalso; exact absurd h2 (not_le.mpr h1)
        · ring
        · ring
        · exfalso; exact h1 (lt_of_not_ge h2)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htot] at hid
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hge : ∀ i : Fin 5, 2 ≤ P' i 0 := fun i ↦ by
      by_contra hlt
      push Not at hlt
      have : i ∈ S := by simp [S, hlt]
      rw [hS] at this
      exact Finset.notMem_empty i this
    have htot : (∑ i : Fin 5, if 2 ≤ P' i 0 then ceWeights i else 0) = 10 := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
          (if 2 ≤ P' i 0 then ceWeights i else 0) = ceWeights i := fun i _ ↦ by
        split_ifs with hle
        · rfl
        · exact absurd (hge i) hle
      rw [Finset.sum_congr rfl hcongr, Fin.sum_univ_five]
      norm_num [ceWeights]
    linarith

/-- Iterative configuration sequence `PSeq` for the initial-configuration-anchored runs on
`cePoints`: `P^{(0)} = cePoints`, `P^{(1)} = ceP1`, and `P^{(k)} = cePStar` for `k ≥ 2`. -/
noncomputable def ceAnchoredPSeq : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => cePoints
  | 1 => ceP1
  | _ + 2 => cePStar

/-- Positive shift sequence `rSeq` relative to `cePoints` for the anchored runs: moves `P₁` by
`(2, 0)` at `k = 0`, and moves `P₀` by `(2, 0)` at `k ≥ 1`. -/
noncomputable def ceAnchoredRSeq : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => ceRSeq 0
  | _ + 1 => fun i ↦ if i = 0 then planePt 2 0 else 0

private lemma ce_anchored_step1_A4_optimal :
    IsSubproblemA4Optimal minisumRectilinear ceCPlus ceCMinus ceWeights ceXBar
      (planePt 1 0) cePoints cePStar (ceAnchoredRSeq 1) (ceSSeq 1) := by
  rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
  refine ⟨⟨?_, ?_, ?_, isNonnegShift_zero⟩, ?_⟩
  · rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
    simp only [Fin.sum_univ_five, ceWeights, cePStar, ceXBar, planePt_zero, planePt_one]
    norm_num
  · refine funext fun i ↦ ?_
    fin_cases i <;> simp [modifiedPoints_apply, cePoints, cePStar, ceAnchoredRSeq, ceSSeq]
  · rw [isNonnegShift_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceAnchoredRSeq]
  · intro P' r' s' hf'
    obtain ⟨hcut, hmod, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
    have hcoord := fun i ↦ ce_coord_of_modifiedPoints hmod i
    have ha0 : P' 0 0 = r' 0 0 - s' 0 0 := by simpa [cePoints] using hcoord 0
    have ha1 : P' 1 0 = r' 1 0 - s' 1 0 := by simpa [cePoints] using hcoord 1
    have ha2 : P' 2 0 = r' 2 0 - s' 2 0 := by simpa [cePoints] using hcoord 2
    have ha3 : P' 3 0 = 1 + r' 3 0 - s' 3 0 := by simpa [cePoints] using hcoord 3
    have hrn := isNonnegShift_iff.mp hr'
    have hsn := isNonnegShift_iff.mp hs'
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords] at hcut
    simp only [Fin.sum_univ_five, ceWeights, ceXBar, planePt_zero, planePt_one] at hcut
    have hc4 : -1 - (|2 - P' 4 0| - |1 - P' 4 0|) ≤ 0 := by
      linarith [ce_gap1_lower_neg_one (P' 4 0)]
    have hc3 := ce_gap1_shift_from_one (hrn 3 0) (hsn 3 0) ha3
    obtain ⟨hle0, hge0, _⟩ := ce_gap1_shift_from_zero_bounds (hrn 0 0) (hsn 0 0) ha0
    obtain ⟨hle1, hge1, _⟩ := ce_gap1_shift_from_zero_bounds (hrn 1 0) (hsn 1 0) ha1
    obtain ⟨hle2, hge2, _⟩ := ce_gap1_shift_from_zero_bounds (hrn 2 0) (hsn 2 0) ha2
    set g0 := 1 - (|2 - P' 0 0| - |1 - P' 0 0|)
    set g1 := 1 - (|2 - P' 1 0| - |1 - P' 1 0|)
    set g2 := 1 - (|2 - P' 2 0| - |1 - P' 2 0|)
    have hsum : 6 ≤ 3 * g0 + 2 * g1 + g2 + 4 * r' 3 0 := by
      dsimp [g0, g1, g2]
      linarith
    have hbound : 28 ≤ 14 * r' 0 0 + 7 * r' 1 0 + 8 * r' 2 0 + 200 * r' 3 0 := by
      rcases le_or_gt (P' 0 0) 1 with hp0 | hp0
      · have hg0 : g0 = 0 := hle0 hp0
        rcases le_or_gt (P' 1 0) 1 with hp1 | hp1
        · have hg1 : g1 = 0 := hle1 hp1
          rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
          · have hg2 : g2 = 0 := hle2 hp2
            linarith [hrn 0 0, hrn 1 0, hrn 2 0, hrn 3 0]
          · obtain ⟨_, hg2_hi, _⟩ := hge2 hp2.le
            linarith [hrn 0 0, hrn 1 0, hrn 2 0, hrn 3 0]
        · obtain ⟨hg1_lo, hg1_hi, hr1⟩ := hge1 hp1.le
          rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
          · have hg2 : g2 = 0 := hle2 hp2
            linarith [hrn 0 0, hrn 2 0, hrn 3 0]
          · obtain ⟨hg2_lo, _, hr2⟩ := hge2 hp2.le
            linarith [hrn 0 0, hrn 3 0]
      · obtain ⟨hg0_lo, _, hr0⟩ := hge0 hp0.le
        rcases le_or_gt (P' 1 0) 1 with hp1 | hp1
        · have hg1 : g1 = 0 := hle1 hp1
          rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
          · have hg2 : g2 = 0 := hle2 hp2
            linarith [hrn 1 0, hrn 2 0, hrn 3 0]
          · obtain ⟨hg2_lo, _, hr2⟩ := hge2 hp2.le
            linarith [hrn 1 0, hrn 3 0]
        · obtain ⟨hg1_lo, _, hr1⟩ := hge1 hp1.le
          rcases le_or_gt (P' 2 0) 1 with hp2 | hp2
          · have hg2 : g2 = 0 := hle2 hp2
            linarith [hrn 2 0, hrn 3 0]
          · obtain ⟨hg2_lo, _, hr2⟩ := hge2 hp2.le
            linarith [hrn 3 0]
    have hlhs : modCost ceCPlus ceCMinus (ceAnchoredRSeq 1) (ceSSeq 1) = 28 := by
      rw [modCost_def, Fin.sum_univ_five]
      simp [ceCPlus, ceCMinus, ceAnchoredRSeq, ceSSeq]
      norm_num
    rw [hlhs]
    exact ce_modCost_ge_of_xshift hr' hs' hbound

/-- Non-degenerate 3-point rectilinear instance (`P₀ = (0,0)`, `P₁ = (0,1)`, `P₂ = (0,-1)`,
weights `(2, 1, 1)`, unit shift costs `1`, target `xBar = (2, 0)`) inhabiting
`IsAnchoredISFLP2Run` (moving `P₀` from `(0, 0)` to `(2, 0)` at cost `2` on even steps and `0` on
odd steps) and achieving global `(A_2)` optimality at `PSeq 1 = P*`. -/
theorem ce_isAnchoredISFLP2Run :
    let P3 : Fin 3 → EuclideanSpace ℝ (Fin 2)
      | 0 => planePt 0 0
      | 1 => planePt 0 1
      | 2 => planePt 0 (-1)
    let w3 : Fin 3 → ℝ
      | 0 => 2
      | 1 => 1
      | 2 => 1
    let cP3 : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
    let cM3 : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
    let xBar3 : EuclideanSpace ℝ (Fin 2) := planePt 2 0
    let P3Opt : Fin 3 → EuclideanSpace ℝ (Fin 2)
      | 0 => planePt 2 0
      | 1 => planePt 0 1
      | 2 => planePt 0 (-1)
    let PSeq3 : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if Even k then P3 else P3Opt
    let xSeq3 : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if Even k then planePt 0 0 else xBar3
    let rSeq3 : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k i ↦
      if Even k then (if i = 0 then planePt 2 0 else 0) else 0
    let sSeq3 : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) := 0
    IsAnchoredISFLP2Run minisumRectilinear cP3 cM3 w3 P3 xBar3 PSeq3 xSeq3 rSeq3 sSeq3 ∧
      IsInverseOptimal minisumRectilinear cP3 cM3 w3 P3 xBar3 (PSeq3 1) (rSeq3 0) (sSeq3 0) := by
  intro P3 w3 cP3 cM3 xBar3 P3Opt PSeq3 xSeq3 rSeq3 sSeq3
  have hP3_opt : IsForwardOptimal minisumRectilinear w3 P3 (planePt 0 0) := by
    rw [isForwardOptimal_iff]
    intro x
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
    simp only [Fin.sum_univ_three, w3, P3, planePt_zero, planePt_one, sub_zero]
    norm_num
    have h0 : 0 ≤ 4 * |x 0| := mul_nonneg (by norm_num) (abs_nonneg _)
    have h1 : 0 ≤ 2 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
    have h2 : 2 ≤ |x 1 - 1| + |x 1 + 1| := by
      have ha : -(x 1 - 1) ≤ |x 1 - 1| := neg_le_abs _
      have hb : x 1 + 1 ≤ |x 1 + 1| := le_abs_self _
      linarith
    linarith
  have hP3Opt_opt : IsForwardOptimal minisumRectilinear w3 P3Opt xBar3 := by
    rw [isForwardOptimal_iff]
    intro x
    rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
    simp only [Fin.sum_univ_three, w3, P3Opt, xBar3, planePt_zero, planePt_one, sub_zero]
    norm_num
    have hx : 4 ≤ 2 * |x 0 - 2| + 2 * |x 0| := by
      have ha : -(x 0 - 2) ≤ |x 0 - 2| := neg_le_abs _
      have hb : x 0 ≤ |x 0| := le_abs_self _
      linarith
    have hy1 : 0 ≤ 2 * |x 1| := mul_nonneg (by norm_num) (abs_nonneg _)
    have hy2 : 2 ≤ |x 1 - 1| + |x 1 + 1| := by
      have ha : -(x 1 - 1) ≤ |x 1 - 1| := neg_le_abs _
      have hb : x 1 + 1 ≤ |x 1 + 1| := le_abs_self _
      linarith
    linarith
  have heven_step :
      IsSubproblemA4Optimal minisumRectilinear cP3 cM3 w3 xBar3
        (planePt 0 0) P3 P3Opt (fun i ↦ if i = 0 then planePt 2 0 else 0) 0 := by
    rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
    refine ⟨⟨?_, ?_, ?_, isNonnegShift_zero⟩, ?_⟩
    · rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
      simp only [Fin.sum_univ_three, w3, P3Opt, xBar3, planePt_zero, planePt_one]
      norm_num
    · refine funext fun i ↦ ?_
      fin_cases i <;> simp [modifiedPoints_apply, P3, P3Opt]
    · rw [isNonnegShift_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro P' r' s' hf'
      obtain ⟨hcut, hmod, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
      rw [isNonnegShift_iff] at hr' hs'
      have hx0 : P' 0 0 = r' 0 0 - s' 0 0 := by
        have h := congrArg (fun v : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ v 0 0) hmod
        simpa [modifiedPoints_apply, P3] using h.symm
      have hx1 : P' 1 0 = r' 1 0 - s' 1 0 := by
        have h := congrArg (fun v : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ v 1 0) hmod
        simpa [modifiedPoints_apply, P3] using h.symm
      have hx2 : P' 2 0 = r' 2 0 - s' 2 0 := by
        have h := congrArg (fun v : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ v 2 0) hmod
        simpa [modifiedPoints_apply, P3] using h.symm
      rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords] at hcut
      simp only [Fin.sum_univ_three, w3, xBar3, planePt_zero, planePt_one] at hcut
      have hg0 := ce_gap0_shift_from_zero (hr' 0 0) (hs' 0 0) hx0
      have hg1 := ce_gap0_shift_from_zero (hr' 1 0) (hs' 1 0) hx1
      have hg2 := ce_gap0_shift_from_zero (hr' 2 0) (hs' 2 0) hx2
      have hlhs : modCost cP3 cM3 (fun i ↦ if i = 0 then planePt 2 0 else 0) 0 = 2 := by
        rw [modCost_def, Fin.sum_univ_three]
        simp [cP3, cM3]
      rw [hlhs, modCost_def, Fin.sum_univ_three]
      simp only [cP3, cM3]
      linarith [hr' 0 0, hr' 0 1, hr' 1 0, hr' 1 1, hr' 2 0, hr' 2 1,
        hs' 0 0, hs' 0 1, hs' 1 0, hs' 1 1, hs' 2 0, hs' 2 1]
  have hodd_step :
      IsSubproblemA4Optimal minisumRectilinear cP3 cM3 w3 xBar3 xBar3 P3 P3 0 0 := by
    rw [isSubproblemA4Optimal_iff, isSubproblemA4Feasible_iff]
    refine ⟨⟨le_rfl, modifiedPoints_zero_zero P3, isNonnegShift_zero, isNonnegShift_zero⟩, ?_⟩
    intro P' r' s' hf'
    obtain ⟨_, _, hr', hs'⟩ := isSubproblemA4Feasible_iff.mp hf'
    rw [modCost_zero_zero]
    exact modCost_nonneg (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hr' hs'
  have hrun :
      IsAnchoredISFLP2Run minisumRectilinear cP3 cM3 w3 P3 xBar3 PSeq3 xSeq3 rSeq3 sSeq3 :=
    { init_eq := by simp [PSeq3]
      forward_opt := fun k ↦ by
        by_cases hk : Even k
        · simpa [PSeq3, xSeq3, hk] using hP3_opt
        · simpa [PSeq3, xSeq3, hk] using hP3Opt_opt
      step_opt := fun k ↦ by
        by_cases hk : Even k
        · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simpa [PSeq3, xSeq3, rSeq3, sSeq3, hk, hk1] using heven_step
        · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          change IsSubproblemA4Optimal minisumRectilinear cP3 cM3 w3 xBar3 (xSeq3 k) P3
            (PSeq3 (k + 1)) (rSeq3 k) (sSeq3 k)
          have hrk : rSeq3 k = 0 := by
            ext i j
            simp [rSeq3, hk]
          have hsk : sSeq3 k = 0 := rfl
          have hxsk : xSeq3 k = xBar3 := by simp [xSeq3, hk]
          have hpsk : PSeq3 (k + 1) = P3 := by simp [PSeq3, hk1]
          simpa [hrk, hsk, hxsk, hpsk] using hodd_step }
  exact ⟨hrun, hrun.isInverseOptimal_of_eq 0 (by simp [xSeq3])⟩

/-- The anchored trajectory `(ceAnchoredPSeq, ceXSeq, ceAnchoredRSeq, ceSSeq)` is a concrete
non-degenerate run of `IsAnchoredISFLP1Run`. -/
theorem ce_isAnchoredISFLP1Run :
    IsAnchoredISFLP1Run minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
      ceAnchoredPSeq ceXSeq ceAnchoredRSeq ceSSeq where
  init_eq := rfl
  forward_opt k := by
    match k with
    | 0 => exact ce_isForwardOptimal_P0
    | 1 => exact ce_isForwardOptimal_P1
    | _ + 2 => exact ce_isForwardOptimal_PStar
  step_opt k := by
    match k with
    | 0 =>
      rw [isSubproblemA3Optimal_zero_iff]
      exact ce_step0_optimal
    | 1 =>
      have h0 := isSubproblemA4Optimal_iff.mp ce_anchored_step1_A4_optimal
      have hf0 := isSubproblemA4Feasible_iff.mp h0.1
      rw [isSubproblemA3Optimal_iff, isSubproblemA3Feasible_iff]
      refine ⟨⟨fun j hj ↦ ?_, hf0.2⟩, fun P' r' s' hf' ↦
        h0.2 P' r' s' hf'.isSubproblemA4Feasible⟩
      rcases j with _ | j
      · change minisumRectilinear ceXBar ceWeights cePStar ≤
          minisumRectilinear (planePt 0 0) ceWeights cePStar
        rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
        simp only [Fin.sum_univ_five, ceWeights, cePStar, ceXBar, planePt_zero, planePt_one]
        norm_num
      · have hj1 : j = 0 := by omega
        subst hj1
        exact hf0.1
    | k + 2 =>
      have h0 := isSubproblemA4Optimal_iff.mp ce_anchored_step1_A4_optimal
      have hf0 := isSubproblemA4Feasible_iff.mp h0.1
      rw [isSubproblemA3Optimal_iff, isSubproblemA3Feasible_iff]
      refine ⟨⟨fun j hj ↦ ?_, hf0.2⟩, fun P' r' s' hf' ↦
        h0.2 P' r' s' (hf'.of_le (by omega : 1 ≤ k + 2)).isSubproblemA4Feasible⟩
      rcases j with _ | _ | j
      · change minisumRectilinear ceXBar ceWeights cePStar ≤
          minisumRectilinear (planePt 0 0) ceWeights cePStar
        rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
        simp only [Fin.sum_univ_five, ceWeights, cePStar, ceXBar, planePt_zero, planePt_one]
        norm_num
      · exact hf0.1
      · exact le_rfl

/-- `(cePStar, ceAnchoredRSeq 1, 0)` is globally optimal for `(A_2)` at cost `28`, and occurs as
iterate `P^{(2)}` (produced at subproblem step `k = 1`) along the anchored cumulative-cut
trajectory `ce_isAnchoredISFLP1Run`. -/
theorem ce_global_optimal_PStar :
    IsInverseOptimal minisumRectilinear ceCPlus ceCMinus ceWeights cePoints ceXBar
      cePStar (ceAnchoredRSeq 1) 0 :=
  ce_isAnchoredISFLP1Run.isInverseOptimal_of_eq 1 rfl

end Counterexample

end Papers.arxiv_2503_07016
