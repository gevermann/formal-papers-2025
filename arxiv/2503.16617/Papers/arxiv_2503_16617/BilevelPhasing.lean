module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malav Patel, Kento Tomita, and Koki Ho,
"Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational
Awareness", arXiv:2503.16617 (v1), https://arxiv.org/abs/2503.16617. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2503_16617.Constellation

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Concurrent Phasing and Tasking Bilevel Programs and Greedy Equivalence

Formalization of the bilevel concurrent observer-phasing and sensor-tasking optimization programs
for the cumulative (`Max`) and minimum-target (`MaxMin`) objectives, existence of global bilevel
optima on compact orbit-disjoint CR3BP constellations, observer-wise coordinate separability,
slice argmax invariance, exact optimality of the greedy search algorithm for the cumulative
objective, factor-of-`M` reduction in lower-level binary variables, and strict suboptimality of
independent greedy phasing for the minimum-target objective from Sections 3.2–3.3 and 4.1–4.3 of
Malav Patel, Kento Tomita, and Koki Ho, *Concurrent Optimization of Satellite Phasing and Tasking
for Cislunar Space Situational Awareness* (`arXiv:2503.16617v1`).

## Main declarations

- **Bilevel Max and MaxMin value functions and global optimality**:
  `bilevelMaxVal`, `IsBilevelMaxOptimal`, `isBilevelMaxOptimal_iff_isMaxOn`,
  `bilevelMaxMinVal`, `IsBilevelMaxMinOptimal`, `bilevelMaxMinVal_mul_card_le_bilevelMaxVal`.
- **Existence of global concurrent phasing and tasking optima on CR3BP constellations**:
  `continuousOn_bilevelMaxVal_infoTensor`, `exists_isBilevelMaxOptimal_infoTensor`,
  `continuousOn_bilevelMaxMinVal_infoTensor`, `exists_isBilevelMaxMinOptimal_infoTensor`.
- **Single-observer decomposition, slice invariance, and Greedy–Exhaustive equivalence**:
  `IsSingleObsFeasibleTasking`, `singleObsCumulInfo`, `singleObsMaxVal`,
  `bilevelMaxVal_eq_sum_singleObsMaxVal`, `isMaxOn_update_bilevelMaxVal_iff`,
  `isBilevelMaxOptimal_of_coordwise_max`, `coordwise_max_of_isBilevelMaxOptimal`,
  `sSup_bilevelMaxVal_eq_sum_sSup_singleObsMaxVal`, `singleObs_card_mul_eq_joint_card`,
  `exists_distinct_max_schedules_of_tie`, and `exists_maxMin_greedy_strictly_suboptimal`.

## Source correspondence

Corresponds to `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`):
- **Section 3.2, Concurrent Tasking and Phasing Problem (Eq. (3), lines 122–139)**:
  `bilevelMaxVal`, `IsBilevelMaxOptimal`, `bilevelMaxMinVal`, `IsBilevelMaxMinOptimal`,
  `exists_isBilevelMaxOptimal_infoTensor`, and `exists_isBilevelMaxMinOptimal_infoTensor`.
- **Section 3.3, Greedy Solution Approach (Eq. (4), Algorithms 1 & 2, lines 140–188)**:
  `singleObsMaxVal`, `bilevelMaxVal_eq_sum_singleObsMaxVal`,
  `isBilevelMaxOptimal_of_coordwise_max`, `coordwise_max_of_isBilevelMaxOptimal`,
  `sSup_bilevelMaxVal_eq_sum_sSup_singleObsMaxVal`, `singleObs_card_mul_eq_joint_card`, and
  `exists_maxMin_greedy_strictly_suboptimal`.
- **Sections 4.1–4.3, Smoothness, Slice Invariance, and Case Study 1 (lines 201–317)**:
  `continuousOn_bilevelMaxVal_infoTensor`, `continuousOn_bilevelMaxMinVal_infoTensor`,
  `isMaxOn_update_bilevelMaxVal_iff`, `exists_distinct_max_schedules_of_tie`, and
  `exists_maxMin_greedy_strictly_suboptimal`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_16617

open Optimization

/-! ### Bilevel Max and MaxMin value functions and global optimality -/

section BilevelPrograms

/-- Upper-level induced value `max_{u feasible} cumulInfoObj (A x) u` of the cumulative
information tasking program at observer phase vector `x : Fin M → ℝ`. -/
def bilevelMaxVal {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) : ℝ :=
  closedFormMaxTaskingVal (A x)

lemma bilevelMaxVal_def {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) :
    bilevelMaxVal A x = closedFormMaxTaskingVal (A x) := rfl

@[simp, grind =]
lemma bilevelMaxVal_apply {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) :
    bilevelMaxVal A x = closedFormMaxTaskingVal (A x) := rfl

/-- Joint bilevel optimality of `(xStar, uStar)` for the concurrent phasing and cumulative
information tasking program: `xStar ∈ [0, 1]^M`, `uStar` solves the lower-level tasking program at
`xStar`, and `(xStar, uStar)` achieves at least the objective of any lower-level optimal pair
`(x, u)` with `x ∈ [0, 1]^M`. -/
def IsBilevelMaxOptimal {M N L : ℕ}
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ)
    (xStar : Fin M → ℝ) (uStar : Fin M → Fin N → Fin L → ℝ) : Prop :=
  xStar ∈ unitPhaseCube M ∧
    uStar ∈ feasibleTaskingSet M N L ∧
    IsMaxOn (cumulInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar ∧
    ∀ x ∈ unitPhaseCube M, ∀ u ∈ feasibleTaskingSet M N L,
      IsMaxOn (cumulInfoObj (A x)) (feasibleTaskingSet M N L) u →
        cumulInfoObj (A x) u ≤ cumulInfoObj (A xStar) uStar

lemma isBilevelMaxOptimal_def {M N L : ℕ}
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ)
    (xStar : Fin M → ℝ) (uStar : Fin M → Fin N → Fin L → ℝ) :
    IsBilevelMaxOptimal A xStar uStar =
      (xStar ∈ unitPhaseCube M ∧
        uStar ∈ feasibleTaskingSet M N L ∧
        IsMaxOn (cumulInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar ∧
        ∀ x ∈ unitPhaseCube M, ∀ u ∈ feasibleTaskingSet M N L,
          IsMaxOn (cumulInfoObj (A x)) (feasibleTaskingSet M N L) u →
            cumulInfoObj (A x) u ≤ cumulInfoObj (A xStar) uStar) := rfl

@[simp, grind =]
lemma isBilevelMaxOptimal_iff {M N L : ℕ}
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {xStar : Fin M → ℝ} {uStar : Fin M → Fin N → Fin L → ℝ} :
    IsBilevelMaxOptimal A xStar uStar ↔
      xStar ∈ unitPhaseCube M ∧
        uStar ∈ feasibleTaskingSet M N L ∧
        IsMaxOn (cumulInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar ∧
        ∀ x ∈ unitPhaseCube M, ∀ u ∈ feasibleTaskingSet M N L,
          IsMaxOn (cumulInfoObj (A x)) (feasibleTaskingSet M N L) u →
            cumulInfoObj (A x) u ≤ cumulInfoObj (A xStar) uStar := Iff.rfl

private lemma cumulInfoObj_eq_bilevelMaxVal_of_isMaxOn {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ} {x : Fin M → ℝ}
    {u : Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ i j k, 0 ≤ A x i j k)
    (hu : u ∈ feasibleTaskingSet M N L)
    (hmax : IsMaxOn (cumulInfoObj (A x)) (feasibleTaskingSet M N L) u) :
    cumulInfoObj (A x) u = bilevelMaxVal A x := by
  refine le_antisymm (cumulInfoObj_le_closedFormMaxTaskingVal hA hu.isLPFeasibleTasking) ?_
  rw [bilevelMaxVal_apply, ← cumulInfoObj_greedyOneHotSchedule (A x)]
  exact hmax (isFeasibleTasking_greedyOneHotSchedule (A x))

/-- Characterization of `IsBilevelMaxOptimal` in terms of `bilevelMaxVal` when `A x ≥ 0` on
`unitPhaseCube M`. -/
theorem isBilevelMaxOptimal_iff_isMaxOn {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    (hA : ∀ x ∈ unitPhaseCube M, ∀ i j k, 0 ≤ A x i j k)
    {xStar : Fin M → ℝ} {uStar : Fin M → Fin N → Fin L → ℝ} :
    IsBilevelMaxOptimal A xStar uStar ↔
      xStar ∈ unitPhaseCube M ∧
        uStar ∈ feasibleTaskingSet M N L ∧
        cumulInfoObj (A xStar) uStar = bilevelMaxVal A xStar ∧
        IsMaxOn (bilevelMaxVal A) (unitPhaseCube M) xStar := by
  constructor
  · rintro ⟨hxStar, huStar, hmaxStar, hbilevel⟩
    have hvalStar : cumulInfoObj (A xStar) uStar = bilevelMaxVal A xStar :=
      cumulInfoObj_eq_bilevelMaxVal_of_isMaxOn (hA xStar hxStar) huStar hmaxStar
    refine ⟨hxStar, huStar, hvalStar, fun x hx ↦ ?_⟩
    have h1 := hbilevel x hx (greedyOneHotSchedule (A x))
      (isFeasibleTasking_greedyOneHotSchedule (A x))
      (isMaxOn_feasibleTaskingSet_greedyOneHotSchedule (hA x hx))
    rwa [cumulInfoObj_greedyOneHotSchedule, hvalStar] at h1
  · rintro ⟨hxStar, huStar, hvalStar, hmaxCube⟩
    have hmaxStar : IsMaxOn (cumulInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar := by
      intro u hu
      rw [hvalStar, bilevelMaxVal_apply]
      exact cumulInfoObj_le_closedFormMaxTaskingVal (hA xStar hxStar) hu.isLPFeasibleTasking
    refine ⟨hxStar, huStar, hmaxStar, fun x hx u hu hmaxu ↦ ?_⟩
    rw [cumulInfoObj_eq_bilevelMaxVal_of_isMaxOn (hA x hx) hu hmaxu, hvalStar]
    exact hmaxCube hx

private noncomputable def feasibleTaskingFinset (M N L : ℕ) :
    Finset (Fin M → Fin N → Fin L → ℝ) :=
  (finite_feasibleTaskingSet M N L).toFinset

private lemma mem_feasibleTaskingFinset_iff {M N L : ℕ} {u : Fin M → Fin N → Fin L → ℝ} :
    u ∈ feasibleTaskingFinset M N L ↔ u ∈ feasibleTaskingSet M N L :=
  (finite_feasibleTaskingSet M N L).mem_toFinset

private lemma feasibleTaskingFinset_nonempty (M N L : ℕ) :
    (feasibleTaskingFinset M N L).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := nonempty_feasibleTaskingSet M N L
  exact ⟨u₀, mem_feasibleTaskingFinset_iff.mpr hu₀⟩

/-- Upper-level induced value `max_{u feasible} minTargetInfoObj (A x) u` of the minimum-target
information tasking program at observer phase vector `x : Fin M → ℝ`. -/
noncomputable def bilevelMaxMinVal {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) : ℝ :=
  sSup (minTargetInfoObj (A x) '' feasibleTaskingSet M N L)

lemma bilevelMaxMinVal_def {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) :
    bilevelMaxMinVal A x = sSup (minTargetInfoObj (A x) '' feasibleTaskingSet M N L) := rfl

private lemma bilevelMaxMinVal_eq_sup' {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ) (x : Fin M → ℝ) :
    bilevelMaxMinVal A x =
      (feasibleTaskingFinset M N L).sup' (feasibleTaskingFinset_nonempty M N L)
        (fun u ↦ minTargetInfoObj (A x) u) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (feasibleTaskingFinset_nonempty M N L)
        (fun u ↦ minTargetInfoObj (A x) u)
    exact ⟨u₀, mem_feasibleTaskingFinset_iff.mp hu₀_mem, hu₀_eq.symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact Finset.le_sup' (fun u' ↦ minTargetInfoObj (A x) u')
      (mem_feasibleTaskingFinset_iff.mpr hu)

/-- Joint bilevel optimality of `(xStar, uStar)` for the concurrent phasing and minimum-target
information tasking program. -/
def IsBilevelMaxMinOptimal {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ)
    (xStar : Fin M → ℝ) (uStar : Fin M → Fin N → Fin L → ℝ) : Prop :=
  xStar ∈ unitPhaseCube M ∧
    uStar ∈ feasibleTaskingSet M N L ∧
    IsMaxOn (minTargetInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar ∧
    ∀ x ∈ unitPhaseCube M, ∀ u ∈ feasibleTaskingSet M N L,
      IsMaxOn (minTargetInfoObj (A x)) (feasibleTaskingSet M N L) u →
        minTargetInfoObj (A x) u ≤ minTargetInfoObj (A xStar) uStar

lemma isBilevelMaxMinOptimal_def {M N L : ℕ} [NeZero N]
    (A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ)
    (xStar : Fin M → ℝ) (uStar : Fin M → Fin N → Fin L → ℝ) :
    IsBilevelMaxMinOptimal A xStar uStar =
      (xStar ∈ unitPhaseCube M ∧
        uStar ∈ feasibleTaskingSet M N L ∧
        IsMaxOn (minTargetInfoObj (A xStar)) (feasibleTaskingSet M N L) uStar ∧
        ∀ x ∈ unitPhaseCube M, ∀ u ∈ feasibleTaskingSet M N L,
          IsMaxOn (minTargetInfoObj (A x)) (feasibleTaskingSet M N L) u →
            minTargetInfoObj (A x) u ≤ minTargetInfoObj (A xStar) uStar) := rfl

private lemma minTargetInfoObj_eq_bilevelMaxMinVal_of_isMaxOn {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ} {x : Fin M → ℝ}
    {u : Fin M → Fin N → Fin L → ℝ}
    (hu : u ∈ feasibleTaskingSet M N L)
    (hmax : IsMaxOn (minTargetInfoObj (A x)) (feasibleTaskingSet M N L) u) :
    minTargetInfoObj (A x) u = bilevelMaxMinVal A x := by
  symm
  refine IsGreatest.csSup_eq (s := minTargetInfoObj (A x) '' feasibleTaskingSet M N L)
    ⟨⟨u, hu, rfl⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨v, hv, rfl⟩
  exact hmax hv

/-- Comparison between the minimum-target and cumulative bilevel value functions:
`N * bilevelMaxMinVal A x ≤ bilevelMaxVal A x` whenever `A x ≥ 0`. -/
theorem bilevelMaxMinVal_mul_card_le_bilevelMaxVal {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ} {x : Fin M → ℝ}
    (hA : ∀ i j k, 0 ≤ A x i j k) :
    (N : ℝ) * bilevelMaxMinVal A x ≤ bilevelMaxVal A x := by
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_minTargetInfoObj_feasibleTaskingSet (A x)
  rw [← minTargetInfoObj_eq_bilevelMaxMinVal_of_isMaxOn hu hmax, bilevelMaxVal_apply]
  exact le_trans (minTargetInfoObj_mul_card_le_cumulInfoObj (A x) u)
    (cumulInfoObj_le_closedFormMaxTaskingVal hA hu.isLPFeasibleTasking)

end BilevelPrograms

/-! ### Existence of global concurrent phasing and tasking optima on CR3BP constellations -/

section CR3BPBilevelExistence

private lemma continuousOn_infoTensor_entry {M N L : ℕ} {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2})
    (i : Fin M) (j : Fin N) (k : Fin L) :
    ContinuousOn (fun x : Fin M → ℝ ↦ C.infoTensor x i j k) (unitPhaseCube M) := by
  have hsingle := hC.continuousOn_singleInfoCoeff hdisj hH i j k
  have hmaps : Set.MapsTo (fun x : Fin M → ℝ ↦ x i) (unitPhaseCube M) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ mem_unitPhaseCube_iff.mp hx i
  have hcomp := hsingle.comp (continuous_apply i).continuousOn hmaps
  refine hcomp.congr fun x _ ↦ ?_
  exact C.infoTensor_eq_singleInfoCoeff x i j k

private lemma continuousOn_finset_sum {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the cumulative-information upper-level value `bilevelMaxVal C.infoTensor` on the
unit phase hypercube `unitPhaseCube M` for any dynamically valid, orbit-disjoint CR3BP
constellation with continuous observation Jacobians. -/
theorem continuousOn_bilevelMaxVal_infoTensor {M N L : ℕ} [NeZero N] {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2}) :
    ContinuousOn (bilevelMaxVal C.infoTensor) (unitPhaseCube M) := by
  have hsup : ∀ (i : Fin M) (k : Fin L),
      ContinuousOn (fun x : Fin M → ℝ ↦
        (Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty (fun j ↦ C.infoTensor x i j k))
        (unitPhaseCube M) := fun i k ↦
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      continuousOn_infoTensor_entry hC hdisj hH i j k
  refine continuousOn_finset_sum (Finset.univ : Finset (Fin M)) fun i _ ↦ ?_
  refine continuousOn_finset_sum (Finset.univ : Finset (Fin L)) fun k _ ↦ ?_
  exact hsup i k

/-- Existence of a globally optimal concurrent phasing and tasking solution `(xStar, uStar)` for
the cumulative-information bilevel program on any dynamically valid, orbit-disjoint CR3BP
constellation with continuous observation Jacobians. -/
theorem exists_isBilevelMaxOptimal_infoTensor {M N L : ℕ} [NeZero N] {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2}) :
    ∃ xStar uStar, IsBilevelMaxOptimal C.infoTensor xStar uStar := by
  obtain ⟨xStar, hxStar, hmaxCube⟩ :=
    (isCompact_unitPhaseCube M).exists_isMaxOn (nonempty_unitPhaseCube M)
      (continuousOn_bilevelMaxVal_infoTensor hC hdisj hH)
  refine ⟨xStar, greedyOneHotSchedule (C.infoTensor xStar), ?_⟩
  refine (isBilevelMaxOptimal_iff_isMaxOn (fun x _ i j k ↦ hC.infoTensor_nonneg x i j k)).mpr ?_
  exact ⟨hxStar, isFeasibleTasking_greedyOneHotSchedule (C.infoTensor xStar),
    cumulInfoObj_greedyOneHotSchedule (C.infoTensor xStar), hmaxCube⟩

/-- Continuity of the minimum-target upper-level value `bilevelMaxMinVal C.infoTensor` on the unit
phase hypercube `unitPhaseCube M` for any dynamically valid, orbit-disjoint CR3BP constellation
with continuous observation Jacobians. -/
theorem continuousOn_bilevelMaxMinVal_infoTensor {M N L : ℕ} [NeZero N] {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2}) :
    ContinuousOn (bilevelMaxMinVal C.infoTensor) (unitPhaseCube M) := by
  have hrew : bilevelMaxMinVal C.infoTensor =
      fun x ↦ (feasibleTaskingFinset M N L).sup' (feasibleTaskingFinset_nonempty M N L)
        (fun u ↦ minTargetInfoObj (C.infoTensor x) u) :=
    funext (bilevelMaxMinVal_eq_sup' C.infoTensor)
  rw [hrew]
  refine ContinuousOn.finset_sup'_apply (feasibleTaskingFinset_nonempty M N L) fun u _ ↦ ?_
  refine ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ ?_
  refine continuousOn_finset_sum Finset.univ fun i _ ↦ ?_
  refine continuousOn_finset_sum Finset.univ fun k _ ↦ ?_
  exact continuousOn_const.mul (continuousOn_infoTensor_entry hC hdisj hH i j k)

/-- Existence of a globally optimal concurrent phasing and tasking solution `(xStar, uStar)` for
the minimum-target bilevel program on any dynamically valid, orbit-disjoint CR3BP constellation
with continuous observation Jacobians. -/
theorem exists_isBilevelMaxMinOptimal_infoTensor {M N L : ℕ} [NeZero N] {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2}) :
    ∃ xStar uStar, IsBilevelMaxMinOptimal C.infoTensor xStar uStar := by
  obtain ⟨xStar, hxStar, hmaxCube⟩ :=
    (isCompact_unitPhaseCube M).exists_isMaxOn (nonempty_unitPhaseCube M)
      (continuousOn_bilevelMaxMinVal_infoTensor hC hdisj hH)
  obtain ⟨uStar, huStar, hmaxStar⟩ :=
    exists_isMaxOn_minTargetInfoObj_feasibleTaskingSet (C.infoTensor xStar)
  refine ⟨xStar, uStar, hxStar, huStar, hmaxStar, fun x hx u hu hmaxu ↦ ?_⟩
  rw [minTargetInfoObj_eq_bilevelMaxMinVal_of_isMaxOn hu hmaxu,
    minTargetInfoObj_eq_bilevelMaxMinVal_of_isMaxOn huStar hmaxStar]
  exact hmaxCube hx

end CR3BPBilevelExistence

/-! ### Single-observer decomposition, slice invariance, and Greedy–Exhaustive equivalence -/

section GreedyDecomposition

/-- Feasibility of a single-observer target-epoch tasking slice `v : Fin N → Fin L → ℝ`: binary
entries with at most one target observed per epoch (`∑ j, v j k ≤ 1`). -/
def IsSingleObsFeasibleTasking {N L : ℕ} (v : Fin N → Fin L → ℝ) : Prop :=
  (∀ j k, IsBinary (v j k)) ∧ ∀ k, ∑ j, v j k ≤ 1

lemma isSingleObsFeasibleTasking_def {N L : ℕ} (v : Fin N → Fin L → ℝ) :
    IsSingleObsFeasibleTasking v = ((∀ j k, IsBinary (v j k)) ∧ ∀ k, ∑ j, v j k ≤ 1) := rfl

@[simp, grind =]
lemma isSingleObsFeasibleTasking_iff {N L : ℕ} {v : Fin N → Fin L → ℝ} :
    IsSingleObsFeasibleTasking v ↔ (∀ j k, IsBinary (v j k)) ∧ ∀ k, ∑ j, v j k ≤ 1 := Iff.rfl

/-- Single-observer cumulative information objective `∑ j, ∑ k, v j k * B j k`. -/
def singleObsCumulInfo {N L : ℕ} (B : Fin N → Fin L → ℝ) (v : Fin N → Fin L → ℝ) : ℝ :=
  ∑ j, ∑ k, v j k * B j k

lemma singleObsCumulInfo_def {N L : ℕ} (B v : Fin N → Fin L → ℝ) :
    singleObsCumulInfo B v = ∑ j, ∑ k, v j k * B j k := rfl

@[simp, grind =]
lemma singleObsCumulInfo_apply {N L : ℕ} (B v : Fin N → Fin L → ℝ) :
    singleObsCumulInfo B v = ∑ j, ∑ k, v j k * B j k := rfl

/-- Closed-form single-observer optimal tasking value `∑ k, max_j B j k` over `N ≥ 1` targets. -/
def singleObsMaxVal {N L : ℕ} [NeZero N] (B : Fin N → Fin L → ℝ) : ℝ :=
  ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B j k)

lemma singleObsMaxVal_def {N L : ℕ} [NeZero N] (B : Fin N → Fin L → ℝ) :
    singleObsMaxVal B = ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B j k) := rfl

@[simp, grind =]
lemma singleObsMaxVal_apply {N L : ℕ} [NeZero N] (B : Fin N → Fin L → ℝ) :
    singleObsMaxVal B = ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B j k) := rfl

/-- Observer-wise separability of `bilevelMaxVal`: whenever `A x i j k = B i (x i) j k`, the
joint upper-level Max value decomposes into the sum of the `M` single-observer marginal values. -/
theorem bilevelMaxVal_eq_sum_singleObsMaxVal {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {B : Fin M → ℝ → Fin N → Fin L → ℝ}
    (hsep : ∀ x i j k, A x i j k = B i (x i) j k) (x : Fin M → ℝ) :
    bilevelMaxVal A x = ∑ i, singleObsMaxVal (B i (x i)) := by
  simp only [bilevelMaxVal_apply, closedFormMaxTaskingVal_apply, singleObsMaxVal_apply, hsep]

/-- Coordinate slice argmax invariance: in any observer-decoupled constellation, the set of
maximizing phases for observer `i₀` along a coordinate slice `Function.update x i₀ α` is
independent of the other observers' phases `x i` (`i ≠ i₀`). -/
theorem isMaxOn_update_bilevelMaxVal_iff {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {B : Fin M → ℝ → Fin N → Fin L → ℝ}
    (hsep : ∀ x i j k, A x i j k = B i (x i) j k)
    (x : Fin M → ℝ) (i₀ : Fin M) {α₀ : ℝ} :
    IsMaxOn (fun α ↦ bilevelMaxVal A (Function.update x i₀ α)) (Set.Icc 0 1) α₀ ↔
      IsMaxOn (fun α ↦ singleObsMaxVal (B i₀ α)) (Set.Icc 0 1) α₀ := by
  constructor
  · intro hmax α hα
    have h1 : bilevelMaxVal A (Function.update x i₀ α) ≤
        bilevelMaxVal A (Function.update x i₀ α₀) := hmax hα
    rw [bilevelMaxVal_eq_sum_singleObsMaxVal hsep, bilevelMaxVal_eq_sum_singleObsMaxVal hsep] at h1
    have hsplit_α :
        singleObsMaxVal (B i₀ α) +
          ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α i)) =
          ∑ i, singleObsMaxVal (B i (Function.update x i₀ α i)) := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun i ↦ singleObsMaxVal (B i (Function.update x i₀ α i))) (Finset.mem_univ i₀)
      simp only [Function.update_self] at hs
      exact hs
    have hsplit_α₀ :
        singleObsMaxVal (B i₀ α₀) +
          ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α₀ i)) =
          ∑ i, singleObsMaxVal (B i (Function.update x i₀ α₀ i)) := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun i ↦ singleObsMaxVal (B i (Function.update x i₀ α₀ i))) (Finset.mem_univ i₀)
      simp only [Function.update_self] at hs
      exact hs
    have herase :
        ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α i)) =
          ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α₀ i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hne]
    calc
      singleObsMaxVal (B i₀ α)
        = (singleObsMaxVal (B i₀ α) +
            ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α i))) -
            ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α i)) := by ring
      _ ≤ (singleObsMaxVal (B i₀ α₀) +
            ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α₀ i))) -
            ∑ i ∈ Finset.univ.erase i₀, singleObsMaxVal (B i (Function.update x i₀ α₀ i)) := by
          rw [hsplit_α, hsplit_α₀, herase]
          exact sub_le_sub_right h1 _
      _ = singleObsMaxVal (B i₀ α₀) := by ring
  · intro hmax α hα
    change bilevelMaxVal A (Function.update x i₀ α) ≤
      bilevelMaxVal A (Function.update x i₀ α₀)
    rw [bilevelMaxVal_eq_sum_singleObsMaxVal hsep, bilevelMaxVal_eq_sum_singleObsMaxVal hsep]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hne
    · simp only [Function.update_self]
      exact hmax hα
    · simp [Function.update_of_ne hne]

/-- Exact global optimality of the coordinatewise greedy algorithm for the cumulative objective:
if each observer `i` independently chooses `xStar i ∈ [0, 1]` maximizing `singleObsMaxVal (B i α)`,
then `(xStar, greedyOneHotSchedule (A xStar))` is globally `IsBilevelMaxOptimal` for the joint
`M`-observer concurrent phasing and tasking program. -/
theorem isBilevelMaxOptimal_of_coordwise_max {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {B : Fin M → ℝ → Fin N → Fin L → ℝ}
    (hsep : ∀ x i j k, A x i j k = B i (x i) j k)
    (hB : ∀ i, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ B i α j k)
    {xStar : Fin M → ℝ}
    (hxStar : xStar ∈ unitPhaseCube M)
    (hcoord : ∀ i, IsMaxOn (fun α ↦ singleObsMaxVal (B i α)) (Set.Icc 0 1) (xStar i)) :
    IsBilevelMaxOptimal A xStar (greedyOneHotSchedule (A xStar)) := by
  have hA : ∀ x ∈ unitPhaseCube M, ∀ i j k, 0 ≤ A x i j k := fun x hx i j k ↦ by
    rw [hsep]
    exact hB i (x i) (mem_unitPhaseCube_iff.mp hx i) j k
  rw [isBilevelMaxOptimal_iff_isMaxOn hA]
  refine ⟨hxStar, isFeasibleTasking_greedyOneHotSchedule (A xStar),
    cumulInfoObj_greedyOneHotSchedule (A xStar), fun x hx ↦ ?_⟩
  change bilevelMaxVal A x ≤ bilevelMaxVal A xStar
  rw [bilevelMaxVal_eq_sum_singleObsMaxVal hsep, bilevelMaxVal_eq_sum_singleObsMaxVal hsep]
  exact Finset.sum_le_sum fun i _ ↦ hcoord i (mem_unitPhaseCube_iff.mp hx i)

/-- Necessity of coordinatewise optimality: if `(xStar, uStar)` is globally `IsBilevelMaxOptimal`
for an observer-decoupled nonnegative objective, then every observer coordinate `xStar i`
maximizes `α ↦ singleObsMaxVal (B i α)` on `[0, 1]`. -/
theorem coordwise_max_of_isBilevelMaxOptimal {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {B : Fin M → ℝ → Fin N → Fin L → ℝ}
    (hsep : ∀ x i j k, A x i j k = B i (x i) j k)
    (hB : ∀ i, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ B i α j k)
    {xStar : Fin M → ℝ} {uStar : Fin M → Fin N → Fin L → ℝ}
    (hopt : IsBilevelMaxOptimal A xStar uStar) (i₀ : Fin M) :
    IsMaxOn (fun α ↦ singleObsMaxVal (B i₀ α)) (Set.Icc 0 1) (xStar i₀) := by
  have hA : ∀ x ∈ unitPhaseCube M, ∀ i j k, 0 ≤ A x i j k := fun x hx i j k ↦ by
    rw [hsep]
    exact hB i (x i) (mem_unitPhaseCube_iff.mp hx i) j k
  obtain ⟨hxStar, _, _, hmaxCube⟩ := (isBilevelMaxOptimal_iff_isMaxOn hA).mp hopt
  rw [← isMaxOn_update_bilevelMaxVal_iff hsep xStar i₀]
  intro α hα
  have hupd : Function.update xStar i₀ α ∈ unitPhaseCube M := by
    rw [mem_unitPhaseCube_iff]
    intro i
    rcases eq_or_ne i i₀ with rfl | hne
    · simpa using hα
    · simpa [Function.update_of_ne hne] using mem_unitPhaseCube_iff.mp hxStar i
  have hle := hmaxCube hupd
  simpa using hle

/-- Equality of exhaustive joint supremum and sum of independent single-observer suprema whenever
each single-observer problem attains its maximum on `[0, 1]`. -/
theorem sSup_bilevelMaxVal_eq_sum_sSup_singleObsMaxVal {M N L : ℕ} [NeZero N]
    {A : (Fin M → ℝ) → Fin M → Fin N → Fin L → ℝ}
    {B : Fin M → ℝ → Fin N → Fin L → ℝ}
    (hsep : ∀ x i j k, A x i j k = B i (x i) j k)
    (hB : ∀ i, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ B i α j k)
    (hatt : ∀ i, ∃ α ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun α' ↦ singleObsMaxVal (B i α')) (Set.Icc 0 1) α) :
    sSup (bilevelMaxVal A '' unitPhaseCube M) =
      ∑ i, sSup ((fun α ↦ singleObsMaxVal (B i α)) '' Set.Icc 0 1) := by
  choose xStar hxStar_mem hxStar_max using hatt
  have hxStarCube : xStar ∈ unitPhaseCube M := mem_unitPhaseCube_iff.mpr hxStar_mem
  have hopt := isBilevelMaxOptimal_of_coordwise_max hsep hB hxStarCube hxStar_max
  have hA : ∀ x ∈ unitPhaseCube M, ∀ i j k, 0 ≤ A x i j k := fun x hx i j k ↦ by
    rw [hsep]
    exact hB i (x i) (mem_unitPhaseCube_iff.mp hx i) j k
  have hmaxCube : IsMaxOn (bilevelMaxVal A) (unitPhaseCube M) xStar :=
    ((isBilevelMaxOptimal_iff_isMaxOn hA).mp hopt).2.2.2
  have hSupJoint : sSup (bilevelMaxVal A '' unitPhaseCube M) = bilevelMaxVal A xStar := by
    refine IsGreatest.csSup_eq ⟨⟨xStar, hxStarCube, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact hmaxCube hx
  have hSupCoord : ∀ i,
      sSup ((fun α ↦ singleObsMaxVal (B i α)) '' Set.Icc 0 1) = singleObsMaxVal (B i (xStar i)) :=
    fun i ↦ IsGreatest.csSup_eq ⟨⟨xStar i, hxStar_mem i, rfl⟩, fun y hy ↦ by
      rcases hy with ⟨α, hα, rfl⟩
      exact hxStar_max i hα⟩
  rw [hSupJoint, bilevelMaxVal_eq_sum_singleObsMaxVal hsep]
  exact Finset.sum_congr rfl fun i _ ↦ (hSupCoord i).symm

/-- Exact factor-of-`M` reduction in lower-level binary decision variables between the joint
`M`-observer tasking program (`M * N * L` variables) and each single-observer subproblem (`N * L`
variables). -/
theorem singleObs_card_mul_eq_joint_card (M N L : ℕ) :
    M * Fintype.card (Fin N × Fin L) = Fintype.card (Fin M × Fin N × Fin L) := by
  simp [Fintype.card_prod]

/-- Non-uniqueness of optimal tasking schedules under tied target gains: whenever two distinct
targets `j₁ ≠ j₂` both attain `max_j A i₀ j k₀` at some `(i₀, k₀)`, at least two distinct
binary-feasible schedules attain `closedFormMaxTaskingVal A`. -/
theorem exists_distinct_max_schedules_of_tie {M N L : ℕ} [NeZero N]
    {A : Fin M → Fin N → Fin L → ℝ} {i₀ : Fin M} {k₀ : Fin L} {j₁ j₂ : Fin N}
    (hjne : j₁ ≠ j₂)
    (hj₁ : A i₀ j₁ k₀ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i₀ j k₀))
    (hj₂ : A i₀ j₂ k₀ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i₀ j k₀)) :
    ∃ u₁ u₂ : Fin M → Fin N → Fin L → ℝ,
      u₁ ≠ u₂ ∧
      u₁ ∈ feasibleTaskingSet M N L ∧
      u₂ ∈ feasibleTaskingSet M N L ∧
      cumulInfoObj A u₁ = closedFormMaxTaskingVal A ∧
      cumulInfoObj A u₂ = closedFormMaxTaskingVal A := by
  classical
  let u₁ : Fin M → Fin N → Fin L → ℝ := fun i j k ↦
    if i = i₀ ∧ k = k₀ then (Pi.single j₁ 1 : Fin N → ℝ) j
    else greedyOneHotSchedule A i j k
  let u₂ : Fin M → Fin N → Fin L → ℝ := fun i j k ↦
    if i = i₀ ∧ k = k₀ then (Pi.single j₂ 1 : Fin N → ℝ) j
    else greedyOneHotSchedule A i j k
  have hval : ∀ jStar : Fin N,
      A i₀ jStar k₀ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i₀ j k₀) →
      let u : Fin M → Fin N → Fin L → ℝ := fun i j k ↦
        if i = i₀ ∧ k = k₀ then (Pi.single jStar 1 : Fin N → ℝ) j
        else greedyOneHotSchedule A i j k
      u ∈ feasibleTaskingSet M N L ∧ cumulInfoObj A u = closedFormMaxTaskingVal A := by
    intro jStar hjStar u
    refine ⟨⟨fun i j k ↦ ?_, fun i k ↦ ?_⟩, ?_⟩
    · dsimp only [u]
      split_ifs
      · exact (isOneHotVec_iff_exists_single.mpr ⟨jStar, rfl⟩).1 j
      · exact (isFeasibleTasking_greedyOneHotSchedule A).1 i j k
    · dsimp only [u]
      by_cases hik : i = i₀ ∧ k = k₀
      · simp [hik]
      · simp only [hik, ↓reduceIte]
        exact (isFeasibleTasking_greedyOneHotSchedule A).2 i k
    · simp only [cumulInfoObj_apply, closedFormMaxTaskingVal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u]
      by_cases hik : i = i₀ ∧ k = k₀
      · obtain ⟨rfl, rfl⟩ := hik
        simp [Pi.single_apply, hjStar]
      · simp [hik, greedyOneHotSchedule_apply, Pi.single_apply, greedyTarget_spec]
  refine ⟨u₁, u₂, ?_, (hval j₁ hj₁).1, (hval j₂ hj₂).1, (hval j₁ hj₁).2, (hval j₂ hj₂).2⟩
  intro heq
  have h0 := congr_fun (congr_fun (congr_fun heq i₀) j₁) k₀
  simp [u₁, u₂, Pi.single_eq_of_ne hjne] at h0

/-- Strict suboptimality of independent greedy phasing for the minimum-target (`MaxMin`)
objective: there exists a `2`-observer, `2`-target, `1`-epoch observer-decoupled nonnegative
objective where every coordinatewise greedy phase vector yields `bilevelMaxMinVal A xGreedy = 0`,
whereas joint optimization achieves `bilevelMaxMinVal A xOpt = 1 > 0`. -/
theorem exists_maxMin_greedy_strictly_suboptimal :
    ∃ (B : Fin 2 → ℝ → Fin 2 → Fin 1 → ℝ),
      (∀ i, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ B i α j k) ∧
      (∀ xGreedy ∈ unitPhaseCube 2,
        (∀ i, IsMaxOn (fun α ↦ singleObsMaxVal (B i α)) (Set.Icc 0 1) (xGreedy i)) →
          bilevelMaxMinVal (fun x i j k ↦ B i (x i) j k) xGreedy = 0) ∧
      ∃ xOpt ∈ unitPhaseCube 2,
        bilevelMaxMinVal (fun x i j k ↦ B i (x i) j k) xOpt = 1 := by
  let B : Fin 2 → ℝ → Fin 2 → Fin 1 → ℝ := fun _ α j _ ↦ if j = 0 then 2 - α else α
  let A : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 1 → ℝ := fun x i j k ↦ B i (x i) j k
  have hB : ∀ i, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ B i α j k := by
    intro _ α hα j _
    fin_cases j <;> dsimp only [B] <;> simp <;> linarith [hα.1, hα.2]
  have hsingle : ∀ (i : Fin 2) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      singleObsMaxVal (B i α) = 2 - α := by
    intro i α hα
    simp only [singleObsMaxVal_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      fin_cases j <;> dsimp only [B] <;> simp ; linarith [hα.2]
    · exact le_trans (by dsimp only [B]; simp)
        (Finset.le_sup' (fun j ↦ B i α j 0) (Finset.mem_univ (0 : Fin 2)))
  refine ⟨B, hB, ?_, ![0, 1], ?_, ?_⟩
  · intro xGreedy hxGreedy hcoord
    have hx0 : ∀ i : Fin 2, xGreedy i = 0 := by
      intro i
      have hi_mem := mem_unitPhaseCube_iff.mp hxGreedy i
      have hge : singleObsMaxVal (B i 0) ≤ singleObsMaxVal (B i (xGreedy i)) :=
        hcoord i (Set.left_mem_Icc.mpr zero_le_one)
      rw [hsingle i hi_mem, hsingle i (Set.left_mem_Icc.mpr zero_le_one)] at hge
      linarith [hi_mem.1]
    refine IsGreatest.csSup_eq ⟨⟨0, isFeasibleTasking_zero, ?_⟩, fun y hy ↦ ?_⟩
    · refine le_antisymm ?_ ?_
      · calc
          minTargetInfoObj (A xGreedy) 0 ≤ targetInfoGain (A xGreedy) 0 0 :=
            minTargetInfoObj_le_targetInfoGain _ 0 0
          _ = 0 := by simp [targetInfoGain_apply]
      · rw [le_minTargetInfoObj_iff]
        intro j
        simp [targetInfoGain_apply]
    · rcases hy with ⟨u, hu, rfl⟩
      calc
        minTargetInfoObj (A xGreedy) u ≤ targetInfoGain (A xGreedy) u 1 :=
          minTargetInfoObj_le_targetInfoGain _ u 1
        _ = 0 := by
          simp [targetInfoGain_apply, A, B, hx0]
  · rw [mem_unitPhaseCube_iff]
    intro i
    fin_cases i <;> norm_num
  · let xOpt : Fin 2 → ℝ := ![0, 1]
    let uOpt : Fin 2 → Fin 2 → Fin 1 → ℝ := fun i j _ ↦ if i = j then 1 else 0
    have huOpt : uOpt ∈ feasibleTaskingSet 2 2 1 := by
      refine ⟨fun i j _ ↦ ?_, fun i _ ↦ ?_⟩
      · dsimp only [uOpt]
        split_ifs
        · exact isBinary_one
        · exact isBinary_zero
      · fin_cases i <;> simp [uOpt]
    have hvalOpt : minTargetInfoObj (A xOpt) uOpt = 1 := by
      refine le_antisymm ?_ ?_
      · calc
          minTargetInfoObj (A xOpt) uOpt ≤ targetInfoGain (A xOpt) uOpt 1 :=
            minTargetInfoObj_le_targetInfoGain _ uOpt 1
          _ = 1 := by
            simp [targetInfoGain_apply, A, B, xOpt, uOpt]
      · rw [le_minTargetInfoObj_iff]
        intro j
        fin_cases j <;>
          norm_num [targetInfoGain_apply, A, B, xOpt, uOpt, Fin.sum_univ_two]
    refine IsGreatest.csSup_eq ⟨⟨uOpt, huOpt, hvalOpt⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨u, hu, rfl⟩
    have h11 : u 1 1 0 ≤ 1 := (hu.1 1 1 0).le_one
    have hg1 : targetInfoGain (A xOpt) u 1 = u 1 1 0 := by
      simp only [targetInfoGain_apply, A, B, xOpt, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_ne_zero, ↓reduceIte]
      ring
    calc
      minTargetInfoObj (A xOpt) u ≤ targetInfoGain (A xOpt) u 1 :=
        minTargetInfoObj_le_targetInfoGain (A xOpt) u 1
      _ = u 1 1 0 := hg1
      _ ≤ 1 := h11

end GreedyDecomposition

end Papers.arxiv_2503_16617
