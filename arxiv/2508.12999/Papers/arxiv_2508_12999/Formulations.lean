module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_12999.Dynamics

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Optimization Formulations, MILP Equivalences, and Attainment

This module formalizes the arbitrage profit objective, the non-linear complementarity scheduling
problem, its binary mixed-integer linear programming (MILP) reformulation, the linear relaxation,
the refined MILP relaxation restricting binary indicators to strictly negative-price periods,
exactness and inexactness of the linear relaxation, projection equivalences, and Weierstrass
attainment of optimal solutions via compactness from `arXiv:2508.12999v1`.

## Main declarations

- **Objective and feasibility predicates**:
  `Papers.arxiv_2508_12999.EnergyStorage.profit`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsCCFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsMILPFeasible`, and
  `Papers.arxiv_2508_12999.EnergyStorage.IsRefinedMILPFeasible`.
- **Optimality and exact relaxation**:
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsCCOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsMILPOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsRefinedMILPOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsExactRelaxation`, and
  `Papers.arxiv_2508_12999.EnergyStorage.not_isExactRelaxation_iff_forall_hasSimultaneousCD`.
- **Equivalence and attainment**:
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isMILPFeasible_iff_isCCFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isMILPOptimal_iff_isCCOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isRefinedMILPFeasible_iff`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsExactRelaxation.exists_isCCOptimal_and_isLPOptimal`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isLPOptimal_of_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isLPOptimal_of_isLeakageRecoverable`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isCCOptimal_of_isCCFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isMILPOptimal_of_isCCFeasible`, and
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isRefinedMILPOptimal_of_isRefinedMILPFeasible`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Subsection 2.2 (`\eqref{eq:obj}`, `\eqref{pb:opt_nl}`, `\eqref{pb:opt_milp}`, `\eqref{pb:opt}`,
Definition 3) and Subsection 3.2 (`\eqref{pb:opt_milp_2}`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

section Formulations

variable {T : ℕ} (S : EnergyStorage T)

/-- Total arbitrage profit `Z = ∑_{t : Fin T} Δt * C_t * (p_t^D - p_t^C)` over the horizon. -/
def profit (C : Fin T → ℝ) (x : StorageSchedule T) : ℝ :=
  ∑ t : Fin T, S.dt * C t * (x.discharge t - x.charge t)

lemma profit_def (C : Fin T → ℝ) (x : StorageSchedule T) :
    profit S C x = ∑ t : Fin T, S.dt * C t * (x.discharge t - x.charge t) := by rfl

@[simp, grind =] lemma profit_apply (C : Fin T → ℝ) (x : StorageSchedule T) :
    profit S C x = ∑ t : Fin T, S.dt * C t * (x.discharge t - x.charge t) := by rfl

/-- Feasibility of a schedule `x` in the complementarity-constrained storage model: LP feasibility
together with `p_t^C * p_t^D = 0` at every period `t`. -/
def IsCCFeasible (x : StorageSchedule T) : Prop :=
  IsLPFeasible S x ∧ ∀ t : Fin T, x.charge t * x.discharge t = 0

lemma isCCFeasible_def (x : StorageSchedule T) :
    IsCCFeasible S x ↔ IsLPFeasible S x ∧ ∀ t : Fin T, x.charge t * x.discharge t = 0 := by rfl

@[simp, grind =] lemma isCCFeasible_iff (x : StorageSchedule T) :
    IsCCFeasible S x ↔ IsLPFeasible S x ∧ ∀ t : Fin T, x.charge t * x.discharge t = 0 := by rfl

/-- Under LP bounds, complementarity `p_t^C * p_t^D = 0` is equivalent to the absence of
simultaneous strictly positive charging and discharging. -/
theorem isCCFeasible_iff_not_hasSimultaneousCD (x : StorageSchedule T) :
    IsCCFeasible S x ↔ IsLPFeasible S x ∧ ¬ HasSimultaneousCD x := by
  rw [isCCFeasible_def, hasSimultaneousCD_def]
  refine and_congr_right fun hLP ↦ ?_
  push Not
  refine forall_congr' fun t ↦ ?_
  have hc := hLP.charge_nonneg t
  have hd := hLP.discharge_nonneg t
  constructor
  · intro hmul hcp
    have h0 : x.discharge t = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcp)
    linarith
  · intro hnot
    by_cases hcp : 0 < x.charge t
    · have hd0 : x.discharge t = 0 := le_antisymm (hnot hcp) hd
      simp [hd0]
    · have hc0 : x.charge t = 0 := le_antisymm (not_lt.mp hcp) hc
      simp [hc0]

/-- Feasibility of a schedule `x` and binary mode indicators `uC, uD : Fin T → ℕ` in the full MILP
formulation. -/
def IsMILPFeasible (x : StorageSchedule T) (uC uD : Fin T → ℕ) : Prop :=
  HasStorageDynamics S x ∧
  (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
  (∀ t : Fin T,
    (uC t = 0 ∨ uC t = 1) ∧
    (uD t = 0 ∨ uD t = 1) ∧
    uC t + uD t ≤ 1 ∧
    0 ≤ x.charge t ∧ x.charge t ≤ (uC t : ℝ) * S.pCMax ∧
    0 ≤ x.discharge t ∧ x.discharge t ≤ (uD t : ℝ) * S.pDMax)

lemma isMILPFeasible_def (x : StorageSchedule T) (uC uD : Fin T → ℕ) :
    IsMILPFeasible S x uC uD ↔
      HasStorageDynamics S x ∧
      (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
      (∀ t : Fin T,
        (uC t = 0 ∨ uC t = 1) ∧ (uD t = 0 ∨ uD t = 1) ∧ uC t + uD t ≤ 1 ∧
        0 ≤ x.charge t ∧ x.charge t ≤ (uC t : ℝ) * S.pCMax ∧
        0 ≤ x.discharge t ∧ x.discharge t ≤ (uD t : ℝ) * S.pDMax) := by rfl

/-- Every MILP-feasible schedule is LP-feasible. -/
theorem IsMILPFeasible.isLPFeasible {x : StorageSchedule T} {uC uD : Fin T → ℕ}
    (hm : IsMILPFeasible S x uC uD) : IsLPFeasible S x := by
  rw [isLPFeasible_def, hasStorageBounds_def]
  refine ⟨hm.1, hm.2.1, fun t ↦ ?_, fun t ↦ ?_⟩
  · have ht := hm.2.2 t
    have hu : (uC t : ℝ) ≤ 1 := by
      rcases ht.1 with hC | hC <;> simp [hC]
    exact ⟨ht.2.2.2.1, ht.2.2.2.2.1.trans (mul_le_of_le_one_left S.pCMax_pos.le hu)⟩
  · have ht := hm.2.2 t
    have hu : (uD t : ℝ) ≤ 1 := by
      rcases ht.2.1 with hD | hD <;> simp [hD]
    exact ⟨ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.trans (mul_le_of_le_one_left S.pDMax_pos.le hu)⟩

/-- Every MILP-feasible schedule satisfies complementarity (`IsCCFeasible`). -/
theorem IsMILPFeasible.isCCFeasible {x : StorageSchedule T} {uC uD : Fin T → ℕ}
    (hm : IsMILPFeasible S x uC uD) : IsCCFeasible S x := by
  rw [isCCFeasible_def]
  refine ⟨hm.isLPFeasible, fun t ↦ ?_⟩
  rw [isMILPFeasible_def] at hm
  have ht := hm.2.2 t
  have hsum := ht.2.2.1
  rcases ht.1 with hC0 | hC1
  · have hc : x.charge t = 0 :=
      le_antisymm (by simpa [hC0] using ht.2.2.2.2.1) ht.2.2.2.1
    simp [hc]
  · have hD0 : uD t = 0 := by omega
    have hd : x.discharge t = 0 :=
      le_antisymm (by simpa [hD0] using ht.2.2.2.2.2.2) ht.2.2.2.2.2.1
    simp [hd]

/-- A schedule `x` admits feasible MILP binary indicators iff `x` is complementarity-feasible. -/
theorem exists_isMILPFeasible_iff_isCCFeasible (x : StorageSchedule T) :
    (∃ uC uD : Fin T → ℕ, IsMILPFeasible S x uC uD) ↔ IsCCFeasible S x := by
  classical
  constructor
  · rintro ⟨uC, uD, hm⟩
    exact hm.isCCFeasible
  · intro hCC
    rw [isCCFeasible_def] at hCC
    let uC : Fin T → ℕ := fun t ↦ if x.charge t = 0 then 0 else 1
    let uD : Fin T → ℕ := fun t ↦
      if x.charge t = 0 then (if x.discharge t = 0 then 0 else 1) else 0
    have hLP := hCC.1
    rw [isLPFeasible_def, hasStorageBounds_def] at hLP
    refine ⟨uC, uD, ?_⟩
    rw [isMILPFeasible_def]
    refine ⟨hLP.1, hLP.2.1, fun t ↦ ?_⟩
    have hmul := hCC.2 t
    have hc0 := hCC.1.charge_nonneg t
    have hc1 := hCC.1.charge_le t
    have hd0 := hCC.1.discharge_nonneg t
    have hd1 := hCC.1.discharge_le t
    by_cases hcz : x.charge t = 0
    · by_cases hdz : x.discharge t = 0
      · simp [uC, uD, hcz, hdz]
      · simp [uC, uD, hcz, hdz, hd0, hd1]
    · have hdz : x.discharge t = 0 := (mul_eq_zero.mp hmul).resolve_left hcz
      simp [uC, uD, hcz, hdz, hc0, hc1]

/-- Feasibility of `(x, uC, uD)` in the refined MILP relaxation imposing binary exclusivity only on
strictly negative-price periods `{t | C_t < 0}`. -/
def IsRefinedMILPFeasible (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) : Prop :=
  IsLPFeasible S x ∧
  ∀ t : Fin T, C t < 0 →
    (uC t = 0 ∨ uC t = 1) ∧
    (uD t = 0 ∨ uD t = 1) ∧
    uC t + uD t ≤ 1 ∧
    x.charge t ≤ (uC t : ℝ) * S.pCMax ∧
    x.discharge t ≤ (uD t : ℝ) * S.pDMax

lemma isRefinedMILPFeasible_def (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) :
    IsRefinedMILPFeasible S C x uC uD ↔
      IsLPFeasible S x ∧
      ∀ t : Fin T, C t < 0 →
        (uC t = 0 ∨ uC t = 1) ∧ (uD t = 0 ∨ uD t = 1) ∧ uC t + uD t ≤ 1 ∧
        x.charge t ≤ (uC t : ℝ) * S.pCMax ∧ x.discharge t ≤ (uD t : ℝ) * S.pDMax := by rfl

/-- Every refined-MILP-feasible schedule is LP-feasible. -/
theorem IsRefinedMILPFeasible.isLPFeasible {C : Fin T → ℝ} {x : StorageSchedule T}
    {uC uD : Fin T → ℕ} (hr : IsRefinedMILPFeasible S C x uC uD) : IsLPFeasible S x :=
  hr.1

/-- Every full-MILP-feasible tuple `(x, uC, uD)` is feasible for the refined MILP relaxation. -/
theorem IsMILPFeasible.isRefinedMILPFeasible (C : Fin T → ℝ) {x : StorageSchedule T}
    {uC uD : Fin T → ℕ} (hm : IsMILPFeasible S x uC uD) :
    IsRefinedMILPFeasible S C x uC uD :=
  ⟨hm.isLPFeasible, fun t _ ↦
    ⟨(hm.2.2 t).1, (hm.2.2 t).2.1, (hm.2.2 t).2.2.1,
      (hm.2.2 t).2.2.2.2.1, (hm.2.2 t).2.2.2.2.2.2⟩⟩

/-- Projection of refined-MILP feasibility onto `x`: LP feasibility together with complementarity
on strictly negative-price periods. -/
theorem exists_isRefinedMILPFeasible_iff (C : Fin T → ℝ) (x : StorageSchedule T) :
    (∃ uC uD : Fin T → ℕ, IsRefinedMILPFeasible S C x uC uD) ↔
      IsLPFeasible S x ∧ ∀ t : Fin T, C t < 0 → x.charge t * x.discharge t = 0 := by
  classical
  constructor
  · rintro ⟨uC, uD, hLP, hbin⟩
    refine ⟨hLP, fun t ht ↦ ?_⟩
    obtain ⟨huC, huD, hsum, hcB, hdB⟩ := hbin t ht
    rcases huC with hC0 | hC1
    · have hc : x.charge t = 0 := le_antisymm (by simpa [hC0] using hcB) (hLP.charge_nonneg t)
      simp [hc]
    · have hD0 : uD t = 0 := by omega
      have hd : x.discharge t = 0 :=
        le_antisymm (by simpa [hD0] using hdB) (hLP.discharge_nonneg t)
      simp [hd]
  · rintro ⟨hLP, hcomp⟩
    let uC : Fin T → ℕ := fun t ↦ if x.charge t = 0 then 0 else 1
    let uD : Fin T → ℕ := fun t ↦
      if x.charge t = 0 then (if x.discharge t = 0 then 0 else 1) else 0
    refine ⟨uC, uD, hLP, fun t ht ↦ ?_⟩
    have hmul := hcomp t ht
    have hc1 := hLP.charge_le t
    have hd1 := hLP.discharge_le t
    by_cases hcz : x.charge t = 0
    · by_cases hdz : x.discharge t = 0
      · simp [uC, uD, hcz, hdz]
      · simp [uC, uD, hcz, hdz, hd1]
    · have hdz : x.discharge t = 0 := (mul_eq_zero.mp hmul).resolve_left hcz
      simp [uC, uD, hcz, hdz, hc1]

/-- Optimality of `x` in the linear relaxation problem. -/
def IsLPOptimal (C : Fin T → ℝ) (x : StorageSchedule T) : Prop :=
  IsLPFeasible S x ∧ ∀ y : StorageSchedule T, IsLPFeasible S y → profit S C y ≤ profit S C x

lemma isLPOptimal_def (C : Fin T → ℝ) (x : StorageSchedule T) :
    IsLPOptimal S C x ↔
      IsLPFeasible S x ∧ ∀ y : StorageSchedule T, IsLPFeasible S y → profit S C y ≤ profit S C x :=
  by rfl

/-- Optimality of `x` in the complementarity-constrained scheduling problem. -/
def IsCCOptimal (C : Fin T → ℝ) (x : StorageSchedule T) : Prop :=
  IsCCFeasible S x ∧ ∀ y : StorageSchedule T, IsCCFeasible S y → profit S C y ≤ profit S C x

lemma isCCOptimal_def (C : Fin T → ℝ) (x : StorageSchedule T) :
    IsCCOptimal S C x ↔
      IsCCFeasible S x ∧ ∀ y : StorageSchedule T, IsCCFeasible S y → profit S C y ≤ profit S C x :=
  by rfl

/-- Optimality of `(x, uC, uD)` in the full MILP formulation. -/
def IsMILPOptimal (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) : Prop :=
  IsMILPFeasible S x uC uD ∧
    ∀ (y : StorageSchedule T) (vC vD : Fin T → ℕ),
      IsMILPFeasible S y vC vD → profit S C y ≤ profit S C x

lemma isMILPOptimal_def (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) :
    IsMILPOptimal S C x uC uD ↔
      IsMILPFeasible S x uC uD ∧
        ∀ (y : StorageSchedule T) (vC vD : Fin T → ℕ),
          IsMILPFeasible S y vC vD → profit S C y ≤ profit S C x :=
  by rfl

/-- Optimality of `(x, uC, uD)` in the refined MILP relaxation. -/
def IsRefinedMILPOptimal (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) : Prop :=
  IsRefinedMILPFeasible S C x uC uD ∧
    ∀ (y : StorageSchedule T) (vC vD : Fin T → ℕ),
      IsRefinedMILPFeasible S C y vC vD → profit S C y ≤ profit S C x

lemma isRefinedMILPOptimal_def (C : Fin T → ℝ) (x : StorageSchedule T) (uC uD : Fin T → ℕ) :
    IsRefinedMILPOptimal S C x uC uD ↔
      IsRefinedMILPFeasible S C x uC uD ∧
        ∀ (y : StorageSchedule T) (vC vD : Fin T → ℕ),
          IsRefinedMILPFeasible S C y vC vD → profit S C y ≤ profit S C x :=
  by rfl

/-- Equivalence between optimal schedules of the full MILP and optimal schedules of the
complementarity-constrained formulation. -/
theorem exists_isMILPOptimal_iff_isCCOptimal (C : Fin T → ℝ) (x : StorageSchedule T) :
    (∃ uC uD : Fin T → ℕ, IsMILPOptimal S C x uC uD) ↔ IsCCOptimal S C x := by
  constructor
  · rintro ⟨uC, uD, hm, hmax⟩
    refine ⟨hm.isCCFeasible, fun y hyCC ↦ ?_⟩
    obtain ⟨vC, vD, hym⟩ := (exists_isMILPFeasible_iff_isCCFeasible S y).mpr hyCC
    exact hmax y vC vD hym
  · intro ⟨hxCC, hmax⟩
    obtain ⟨uC, uD, hxm⟩ := (exists_isMILPFeasible_iff_isCCFeasible S x).mpr hxCC
    exact ⟨uC, uD, hxm, fun y _ _ hym ↦ hmax y hym.isCCFeasible⟩

/-- Exactness of the linear relaxation: existence of an LP-optimal schedule that is also
complementarity-feasible. -/
def IsExactRelaxation (C : Fin T → ℝ) : Prop :=
  ∃ x : StorageSchedule T, IsLPOptimal S C x ∧ IsCCFeasible S x

lemma isExactRelaxation_def (C : Fin T → ℝ) :
    IsExactRelaxation S C ↔ ∃ x : StorageSchedule T, IsLPOptimal S C x ∧ IsCCFeasible S x :=
  by rfl

/-- Every exact linear relaxation yields a schedule simultaneously optimal for the complementarity
model and the linear relaxation. -/
theorem IsExactRelaxation.exists_isCCOptimal_and_isLPOptimal {S : EnergyStorage T} {C : Fin T → ℝ}
    (hex : IsExactRelaxation S C) :
    ∃ x : StorageSchedule T, IsCCOptimal S C x ∧ IsLPOptimal S C x := by
  obtain ⟨x, hxLP, hxCC⟩ := hex
  exact ⟨x, ⟨hxCC, fun y hyCC ↦ hxLP.2 y hyCC.1⟩, hxLP⟩

/-- Characterization of inexactness: the linear relaxation is inexact iff every LP-optimal schedule
exhibits simultaneous charge and discharge. -/
theorem not_isExactRelaxation_iff_forall_hasSimultaneousCD (C : Fin T → ℝ) :
    ¬ IsExactRelaxation S C ↔
      ∀ x : StorageSchedule T, IsLPOptimal S C x → HasSimultaneousCD x := by
  rw [isExactRelaxation_def]
  push Not
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h hxLP
    have hnotCC := h hxLP
    rw [isCCFeasible_iff_not_hasSimultaneousCD] at hnotCC
    by_contra hnsim
    exact hnotCC ⟨hxLP.1, hnsim⟩
  · intro h hxLP hCC
    rw [isCCFeasible_iff_not_hasSimultaneousCD] at hCC
    exact hCC.2 (h hxLP)

/-! ### Compactness and optimal-solution attainment -/

private def toTriple (x : StorageSchedule T) :
    (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) :=
  (x.state, x.charge, x.discharge)

private def ofTriple (v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) : StorageSchedule T :=
  { state := v.1, charge := v.2.1, discharge := v.2.2 }

private lemma ofTriple_toTriple (x : StorageSchedule T) : ofTriple (toTriple x) = x := by
  ext <;> rfl

private lemma toTriple_ofTriple (v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :
    toTriple (ofTriple v) = v := rfl

private def lpFeasibleSet : Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
  {v | IsLPFeasible S (ofTriple v)}

private lemma isCompact_lpFeasibleSet : IsCompact (lpFeasibleSet S) := by
  let box : Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
    Set.Icc (fun _ ↦ S.sMin) (fun _ ↦ S.sMax) ×ˢ
      (Set.Icc (0 : Fin T → ℝ) (fun _ ↦ S.pCMax) ×ˢ
        Set.Icc (0 : Fin T → ℝ) (fun _ ↦ S.pDMax))
  have hbox : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hs : Continuous (fun (v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) ↦ v.1) :=
    continuous_fst
  have hc : Continuous (fun (v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) ↦ v.2.1) :=
    continuous_fst.comp continuous_snd
  have hd : Continuous (fun (v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) ↦ v.2.2) :=
    continuous_snd.comp continuous_snd
  have hprev : ∀ t : Fin T,
      Continuous (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦
        prevState S (ofTriple v) t) := by
    intro t
    by_cases h0 : t.1 = 0
    · have hfn : (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦
          prevState S (ofTriple v) t) = fun _ ↦ S.sInit := by
        ext v; simp [prevState_def, h0]
      rw [hfn]
      exact continuous_const
    · have hfn : (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦
          prevState S (ofTriple v) t) = fun v ↦ v.1 ⟨t.1 - 1, by omega⟩ := by
        ext v; simp [prevState_def, h0, ofTriple]
      rw [hfn]
      exact (continuous_apply _).comp hs
  have hdyn : IsClosed
      {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) | HasStorageDynamics S (ofTriple v)} := by
    rw [show {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) | HasStorageDynamics S (ofTriple v)} =
        ⋂ t : Fin T,
          {v | v.1 t = S.rho * prevState S (ofTriple v) t +
            S.dt * (S.etaC * v.2.1 t - (1 / S.etaD) * v.2.2 t)} by
      ext v
      simp [ofTriple]]
    refine isClosed_iInter fun t ↦ isClosed_eq ((continuous_apply t).comp hs) ?_
    exact (continuous_const.mul (hprev t)).add
      (continuous_const.mul ((continuous_const.mul ((continuous_apply t).comp hc)).sub
        (continuous_const.mul ((continuous_apply t).comp hd))))
  have heq : lpFeasibleSet S =
      {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) | HasStorageDynamics S (ofTriple v)} ∩ box := by
    ext v
    simp only [lpFeasibleSet, Set.mem_ofPred_eq, Set.mem_inter_iff, isLPFeasible_def,
      hasStorageBounds_def, ofTriple, box, Set.mem_prod, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    constructor
    · rintro ⟨hdyn, hsB, hcB, hdB⟩
      exact ⟨hdyn, ⟨fun t ↦ (hsB t).1, fun t ↦ (hsB t).2⟩,
        ⟨fun t ↦ (hcB t).1, fun t ↦ (hcB t).2⟩,
        ⟨fun t ↦ (hdB t).1, fun t ↦ (hdB t).2⟩⟩
    · rintro ⟨hdyn, ⟨hs1, hs2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩
      exact ⟨hdyn, fun t ↦ ⟨hs1 t, hs2 t⟩, fun t ↦ ⟨hc1 t, hc2 t⟩, fun t ↦ ⟨hd1 t, hd2 t⟩⟩
  rw [heq]
  exact hbox.inter_left hdyn

private lemma continuous_profitTriple (C : Fin T → ℝ) :
    Continuous (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦ profit S C (ofTriple v)) := by
  have hfn : (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦ profit S C (ofTriple v)) =
      fun v ↦ ∑ t : Fin T, S.dt * C t * (v.2.2 t - v.2.1 t) := by
    ext v
    simp [ofTriple]
  rw [hfn]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  have hc : Continuous (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦ v.2.1 t) :=
    (continuous_apply t).comp (continuous_fst.comp continuous_snd)
  have hd : Continuous (fun v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) ↦ v.2.2 t) :=
    (continuous_apply t).comp (continuous_snd.comp continuous_snd)
  exact continuous_const.mul (hd.sub hc)

/-- Attainment of an LP-optimal schedule whenever the LP feasible set is nonempty. -/
theorem exists_isLPOptimal_of_isLPFeasible (C : Fin T → ℝ)
    (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x) :
    ∃ x : StorageSchedule T, IsLPOptimal S C x := by
  obtain ⟨x0, hx0⟩ := hfeas
  have hne : (lpFeasibleSet S).Nonempty := ⟨toTriple x0, by
    change IsLPFeasible S (ofTriple (toTriple x0))
    rw [ofTriple_toTriple]
    exact hx0⟩
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_lpFeasibleSet S).exists_isMaxOn hne (continuous_profitTriple S C).continuousOn
  refine ⟨ofTriple v, hv, fun y hy ↦ ?_⟩
  have hy' : toTriple y ∈ lpFeasibleSet S := by
    change IsLPFeasible S (ofTriple (toTriple y))
    rw [ofTriple_toTriple]
    exact hy
  exact hmax hy'

/-- Under `IsLeakageRecoverable`, an LP-optimal schedule always exists. -/
theorem exists_isLPOptimal_of_isLeakageRecoverable (C : Fin T → ℝ)
    (hrec : S.IsLeakageRecoverable) :
    ∃ x : StorageSchedule T, IsLPOptimal S C x :=
  exists_isLPOptimal_of_isLPFeasible S C (exists_isLPFeasible_of_isLeakageRecoverable S hrec)

/-- Attainment of an optimal schedule for the complementarity problem whenever a
complementarity-feasible schedule exists. -/
theorem exists_isCCOptimal_of_isCCFeasible (C : Fin T → ℝ)
    (hfeas : ∃ x : StorageSchedule T, IsCCFeasible S x) :
    ∃ x : StorageSchedule T, IsCCOptimal S C x := by
  let ccSet : Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
    {v | IsCCFeasible S (ofTriple v)}
  have hcompClosed : IsClosed
      {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
        ∀ t : Fin T, (ofTriple v).charge t * (ofTriple v).discharge t = 0} := by
    rw [show {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
          ∀ t : Fin T, (ofTriple v).charge t * (ofTriple v).discharge t = 0} =
        ⋂ t : Fin T, {v | v.2.1 t * v.2.2 t = 0} by
      ext v; simp [ofTriple]]
    refine isClosed_iInter fun t ↦ isClosed_eq ?_ continuous_const
    exact ((continuous_apply t).comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_apply t).comp (continuous_snd.comp continuous_snd))
  have hccCompact : IsCompact ccSet := by
    have heq : ccSet = lpFeasibleSet S ∩
        {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
          ∀ t : Fin T, (ofTriple v).charge t * (ofTriple v).discharge t = 0} := by
      ext v; simp [ccSet, lpFeasibleSet, isCCFeasible_def]
    rw [heq]
    exact (isCompact_lpFeasibleSet S).inter_right hcompClosed
  obtain ⟨x0, hx0⟩ := hfeas
  have hne : ccSet.Nonempty := ⟨toTriple x0, by
    change IsCCFeasible S (ofTriple (toTriple x0))
    rw [ofTriple_toTriple]
    exact hx0⟩
  obtain ⟨v, hv, hmax⟩ := hccCompact.exists_isMaxOn hne (continuous_profitTriple S C).continuousOn
  refine ⟨ofTriple v, hv, fun y hy ↦ ?_⟩
  have hy' : toTriple y ∈ ccSet := by
    change IsCCFeasible S (ofTriple (toTriple y))
    rw [ofTriple_toTriple]
    exact hy
  exact hmax hy'

/-- Attainment of an optimal tuple for the full MILP whenever a complementarity-feasible schedule
exists. -/
theorem exists_isMILPOptimal_of_isCCFeasible (C : Fin T → ℝ)
    (hfeas : ∃ x : StorageSchedule T, IsCCFeasible S x) :
    ∃ (x : StorageSchedule T) (uC uD : Fin T → ℕ), IsMILPOptimal S C x uC uD := by
  obtain ⟨x, hxCC⟩ := exists_isCCOptimal_of_isCCFeasible S C hfeas
  obtain ⟨uC, uD, hxMILP⟩ := (exists_isMILPOptimal_iff_isCCOptimal S C x).mpr hxCC
  exact ⟨x, uC, uD, hxMILP⟩

/-- Attainment of an optimal tuple for the refined MILP whenever a refined-MILP-feasible tuple
exists. -/
theorem exists_isRefinedMILPOptimal_of_isRefinedMILPFeasible (C : Fin T → ℝ)
    (hfeas : ∃ (x : StorageSchedule T) (uC uD : Fin T → ℕ), IsRefinedMILPFeasible S C x uC uD) :
    ∃ (x : StorageSchedule T) (uC uD : Fin T → ℕ), IsRefinedMILPOptimal S C x uC uD := by
  let refSet : Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
    {v | IsLPFeasible S (ofTriple v) ∧
      ∀ t : Fin T, C t < 0 → (ofTriple v).charge t * (ofTriple v).discharge t = 0}
  have hrefClosed : IsClosed
      {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
        ∀ t : Fin T, C t < 0 → (ofTriple v).charge t * (ofTriple v).discharge t = 0} := by
    rw [show {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
          ∀ t : Fin T, C t < 0 → (ofTriple v).charge t * (ofTriple v).discharge t = 0} =
        ⋂ (t : Fin T) (_ : C t < 0), {v | v.2.1 t * v.2.2 t = 0} by
      ext v; simp [ofTriple]]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
    exact ((continuous_apply t).comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_apply t).comp (continuous_snd.comp continuous_snd))
  have hrefCompact : IsCompact refSet := by
    have heq : refSet = lpFeasibleSet S ∩
        {v : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) |
          ∀ t : Fin T, C t < 0 → (ofTriple v).charge t * (ofTriple v).discharge t = 0} := by
      ext v; simp [refSet, lpFeasibleSet]
    rw [heq]
    exact (isCompact_lpFeasibleSet S).inter_right hrefClosed
  obtain ⟨x0, uC0, uD0, hr0⟩ := hfeas
  have hx0' : toTriple x0 ∈ refSet := by
    change IsLPFeasible S (ofTriple (toTriple x0)) ∧
      ∀ t : Fin T, C t < 0 → (ofTriple (toTriple x0)).charge t *
        (ofTriple (toTriple x0)).discharge t = 0
    rw [ofTriple_toTriple]
    exact (exists_isRefinedMILPFeasible_iff S C x0).mp ⟨uC0, uD0, hr0⟩
  obtain ⟨v, hv, hmax⟩ :=
    hrefCompact.exists_isMaxOn ⟨toTriple x0, hx0'⟩ (continuous_profitTriple S C).continuousOn
  obtain ⟨uC, uD, hvR⟩ := (exists_isRefinedMILPFeasible_iff S C (ofTriple v)).mpr hv
  refine ⟨ofTriple v, uC, uD, hvR, fun y vC vD hy ↦ ?_⟩
  have hy' : toTriple y ∈ refSet := by
    change IsLPFeasible S (ofTriple (toTriple y)) ∧
      ∀ t : Fin T, C t < 0 → (ofTriple (toTriple y)).charge t *
        (ofTriple (toTriple y)).discharge t = 0
    rw [ofTriple_toTriple]
    exact (exists_isRefinedMILPFeasible_iff S C y).mp ⟨vC, vD, hy⟩
  exact hmax hy'

end Formulations

end Papers.arxiv_2508_12999.EnergyStorage
