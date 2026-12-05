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

public import Papers.arxiv_2510_09357.Algorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Stakeholder-Specific Metric Optimization Programs and No-Regret Bounds

Formalizes the stakeholder-specific metric optimization programs, relaxation and fixed-binary
bounds, iterative no-regret interval narrowing, and LP/QP outer and fixed-binary inner bounds
under standard Lean axioms:

1. **Metric feasible regions & concrete metrics**: `milpMetricFeasibleSet`,
   `miqpMetricFeasibleSet`, `milpMetricLPRelaxSet`, `miqpMetricLPRelaxSet`,
   `milpMetricFixedBinarySet`, `miqpMetricFixedBinarySet`, and concrete stakeholder metrics
   (`genCapMetric`, `stoCapMetric`, `invCostMetric`, `opCostMetric`) with automatic boundedness.
2. **Tightening, no-regret brackets & relaxations**: warm-start nonemptiness, nested-region
   monotonicity of `sInf`/`sSup`, general no-regret investment brackets, LP/QP relaxation outer
   bounds, and fixed-binary inner bounds.

## Main declarations

- **Feasible sets & metrics**: `milpMetricFeasibleSet`, `miqpMetricFeasibleSet`,
  `milpMetricLPRelaxSet`, `miqpMetricLPRelaxSet`, `milpMetricFixedBinarySet`,
  `miqpMetricFixedBinarySet`, `genCapMetric`, `stoCapMetric`, `invCostMetric`, `opCostMetric`.
- **Bounds & monotonicity**: `milpMetricFeasibleSet_nonempty_of_feasible`,
  `miqpMetricFeasibleSet_nonempty_of_feasible`, `sInf_milpMetric_mono`, `sSup_milpMetric_antitone`,
  `monotone_sInf_milpMetric_seq`, `antitone_sSup_milpMetric_seq`, `noRegret_genCap_milp`,
  `noRegret_stoCap_milp`, `noRegret_genCap_miqp`, `noRegret_stoCap_miqp`,
  `sInf_lpRelax_le_metric_opt_milp`, `metric_opt_le_sSup_lpRelax_milp`,
  `sSup_fixedBinary_le_sSup_milp`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Sections 2.7 and 3.3: `\label{subsec:what_are_we_clustering_for}`, and
`\label{metric_min_MIQP_bounds}`.

## Formalization Notes

`\label{subsec:what_are_we_clustering_for}` claims that fixing variables in
`\label{metric_max_MILP}` / `\label{metric_max_MIQP}` (e.g., from `\label{alg:TSA_algorithm}`)
gives an upper bound on maximization. Restricting variables yields an inner lower bound on
maximization (`sSup_fixedBinary_le_sSup_milp`, `sSup_fixedBinary_le_sSup_miqp`), while LP/QP
relaxation (`milpMetricLPRelaxSet`, `miqpMetricLPRelaxSet`) provides valid upper bounds (see
`StakeholderGuarantees.lean` for strict counterexamples and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Stakeholder-specific metric optimization programs and relaxations -/

section StakeholderMetricPrograms
variable {G N T R : ℕ}

private theorem isFullContinuousFeasible_x_nonneg {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullContinuousFeasible P z) (i : Fin (G + N)) : 0 ≤ z.x i := by
  refine Fin.addCases (fun g ↦ ?_) (fun n ↦ ?_) i
  · rw [FullDecision.x_castAdd]; exact hz.xP_nonneg g
  · rw [FullDecision.x_natAdd]; exact hz.xS_nonneg n

private theorem isFullLPRelaxFeasible_x_le_max_xUpper {P : GEPProgram G N T}
    {z : FullDecision G N T} (hz : IsFullLPRelaxFeasible P z) (i : Fin (G + N)) :
    z.x i ≤ max (P.xUpper i) 0 := by
  rw [isFullLPRelaxFeasible_iff, Optimization.isUnitIntervalVec_iff] at hz
  have hNonneg : 0 ≤ z.x i := isFullContinuousFeasible_x_nonneg hz.1 i
  have hUpper : z.x i ≤ z.b i * P.xUpper i := hz.1.inv_limits.2 i
  rcases eq_or_lt_of_le (hz.2 i).1 with hEq | hPos
  · exact (by simpa [← hEq] using hUpper : z.x i ≤ 0).trans (le_max_right _ _)
  · have hXU : 0 ≤ P.xUpper i := nonneg_of_mul_nonneg_right (hNonneg.trans hUpper) hPos
    exact (hUpper.trans (by simpa using mul_le_mul_of_nonneg_right (hz.2 i).2 hXU)).trans
      (le_max_left _ _)

private theorem isFullLPRelaxFeasible_abs_fullInvCost_le {P : GEPProgram G N T}
    {z : FullDecision G N T} (hz : IsFullLPRelaxFeasible P z) :
    |fullInvCost P z| ≤ ∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0 := by
  rw [fullInvCost_apply, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (isFullContinuousFeasible_x_nonneg hz.1 i)]
  exact mul_le_mul_of_nonneg_left (isFullLPRelaxFeasible_x_le_max_xUpper hz i) (abs_nonneg _)

/-- Feasible set of the MILP stakeholder-specific metric optimization programs. -/
def milpMetricFeasibleSet (P : GEPProgram G N T) (jLB jUB : ℝ) : Set (FullDecision G N T) :=
  {z | IsFullFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB}
lemma milpMetricFeasibleSet_def (P : GEPProgram G N T) (jLB jUB : ℝ) :
    milpMetricFeasibleSet P jLB jUB =
      {z | IsFullFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB} := rfl
@[simp, grind =] lemma mem_milpMetricFeasibleSet_iff {P : GEPProgram G N T} {jLB jUB : ℝ}
    {z : FullDecision G N T} : z ∈ milpMetricFeasibleSet P jLB jUB ↔
      IsFullFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB := Iff.rfl

/-- Feasible set of the MIQP stakeholder-specific metric optimization programs. -/
def miqpMetricFeasibleSet (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) : Set (FullDecision G N T) :=
  {z | IsFullFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧ fullMIQPObj P A zRef z ≤ jBarUB}
lemma miqpMetricFeasibleSet_def (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricFeasibleSet P A zRef jBarLB jBarUB =
      {z | IsFullFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB} := rfl
@[simp, grind =] lemma mem_miqpMetricFeasibleSet_iff {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {jBarLB jBarUB : ℝ} {z : FullDecision G N T} :
    z ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB ↔
      IsFullFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB := Iff.rfl

/-- Unit-interval LP relaxation feasible set for the MILP stakeholder metric programs. -/
def milpMetricLPRelaxSet (P : GEPProgram G N T) (jLB jUB : ℝ) : Set (FullDecision G N T) :=
  {z | IsFullLPRelaxFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB}
lemma milpMetricLPRelaxSet_def (P : GEPProgram G N T) (jLB jUB : ℝ) :
    milpMetricLPRelaxSet P jLB jUB =
      {z | IsFullLPRelaxFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB} := rfl
@[simp, grind =] lemma mem_milpMetricLPRelaxSet_iff {P : GEPProgram G N T} {jLB jUB : ℝ}
    {z : FullDecision G N T} : z ∈ milpMetricLPRelaxSet P jLB jUB ↔
      IsFullLPRelaxFeasible P z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB := Iff.rfl

/-- Unit-interval QP relaxation feasible set for the MIQP stakeholder metric programs. -/
def miqpMetricLPRelaxSet (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) : Set (FullDecision G N T) :=
  {z | IsFullLPRelaxFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
    fullMIQPObj P A zRef z ≤ jBarUB}
lemma miqpMetricLPRelaxSet_def (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricLPRelaxSet P A zRef jBarLB jBarUB =
      {z | IsFullLPRelaxFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB} := rfl
@[simp, grind =] lemma mem_miqpMetricLPRelaxSet_iff {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {jBarLB jBarUB : ℝ} {z : FullDecision G N T} :
    z ∈ miqpMetricLPRelaxSet P A zRef jBarLB jBarUB ↔
      IsFullLPRelaxFeasible P z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB := Iff.rfl

/-- Fixed-binary restriction of the MILP stakeholder metric feasible set (`b = bStar`). -/
def milpMetricFixedBinarySet (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) (jLB jUB : ℝ) :
    Set (FullDecision G N T) :=
  {z | IsFullFixedBinaryFeasible P bStar z ∧ jLB ≤ fullMILPObj P z ∧ fullMILPObj P z ≤ jUB}
lemma milpMetricFixedBinarySet_def (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ)
    (jLB jUB : ℝ) : milpMetricFixedBinarySet P bStar jLB jUB =
      {z | IsFullFixedBinaryFeasible P bStar z ∧ jLB ≤ fullMILPObj P z ∧
        fullMILPObj P z ≤ jUB} := rfl
@[simp, grind =] lemma mem_milpMetricFixedBinarySet_iff {P : GEPProgram G N T}
    {bStar : Fin (G + N) → ℝ} {jLB jUB : ℝ} {z : FullDecision G N T} :
    z ∈ milpMetricFixedBinarySet P bStar jLB jUB ↔
      IsFullFixedBinaryFeasible P bStar z ∧ jLB ≤ fullMILPObj P z ∧
        fullMILPObj P z ≤ jUB := Iff.rfl

/-- Fixed-binary restriction of the MIQP stakeholder metric feasible set (`b = bStar`). -/
def miqpMetricFixedBinarySet (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (bStar : Fin (G + N) → ℝ) (jBarLB jBarUB : ℝ) :
    Set (FullDecision G N T) :=
  {z | IsFullFixedBinaryFeasible P bStar z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
    fullMIQPObj P A zRef z ≤ jBarUB}
lemma miqpMetricFixedBinarySet_def (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (bStar : Fin (G + N) → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricFixedBinarySet P A zRef bStar jBarLB jBarUB =
      {z | IsFullFixedBinaryFeasible P bStar z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB} := rfl
@[simp, grind =] lemma mem_miqpMetricFixedBinarySet_iff {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {bStar : Fin (G + N) → ℝ} {jBarLB jBarUB : ℝ} {z : FullDecision G N T} :
    z ∈ miqpMetricFixedBinarySet P A zRef bStar jBarLB jBarUB ↔
      IsFullFixedBinaryFeasible P bStar z ∧ jBarLB ≤ fullMIQPObj P A zRef z ∧
        fullMIQPObj P A zRef z ≤ jBarUB := Iff.rfl

/-- Stakeholder metric measuring the installed capacity $x^{\mathrm{p}}_g$ of generator `g`. -/
def genCapMetric (g : Fin G) (z : FullDecision G N T) : ℝ := z.xP g
lemma genCapMetric_def (g : Fin G) (z : FullDecision G N T) : genCapMetric g z = z.xP g := rfl
@[simp, grind =] lemma genCapMetric_apply (g : Fin G) (z : FullDecision G N T) :
    genCapMetric g z = z.xP g := rfl

/-- Stakeholder metric measuring the installed capacity $x^{\mathrm{s}}_n$ of storage unit `n`. -/
def stoCapMetric (n : Fin N) (z : FullDecision G N T) : ℝ := z.xS n
lemma stoCapMetric_def (n : Fin N) (z : FullDecision G N T) : stoCapMetric n z = z.xS n := rfl
@[simp, grind =] lemma stoCapMetric_apply (n : Fin N) (z : FullDecision G N T) :
    stoCapMetric n z = z.xS n := rfl

/-- Stakeholder metric measuring total capital investment cost `fullInvCost P z`. -/
def invCostMetric (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ := fullInvCost P z
lemma invCostMetric_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    invCostMetric P z = fullInvCost P z := rfl
@[simp, grind =] lemma invCostMetric_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    invCostMetric P z = fullInvCost P z := rfl

/-- Stakeholder metric measuring total operational cost `fullOpCost P z`. -/
def opCostMetric (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ := fullOpCost P z
lemma opCostMetric_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    opCostMetric P z = fullOpCost P z := rfl
@[simp, grind =] lemma opCostMetric_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    opCostMetric P z = fullOpCost P z := rfl

section ConcreteMetricBounds
/-- Automatic interval bounds on `genCapMetric g z` for every LP-relaxation feasible `z`. -/
theorem IsFullLPRelaxFeasible.genCapMetric_mem_Icc {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullLPRelaxFeasible P z) (g : Fin G) :
    0 ≤ genCapMetric g z ∧ genCapMetric g z ≤ max (P.xUpper (Fin.castAdd N g)) 0 :=
  ⟨hz.1.xP_nonneg g, by
    simpa [FullDecision.x_castAdd] using isFullLPRelaxFeasible_x_le_max_xUpper hz (Fin.castAdd N g)⟩

/-- Automatic interval bounds on `stoCapMetric n z` for every LP-relaxation feasible `z`. -/
theorem IsFullLPRelaxFeasible.stoCapMetric_mem_Icc {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullLPRelaxFeasible P z) (n : Fin N) :
    0 ≤ stoCapMetric n z ∧ stoCapMetric n z ≤ max (P.xUpper (Fin.natAdd G n)) 0 :=
  ⟨hz.1.xS_nonneg n, by
    simpa [FullDecision.x_natAdd] using isFullLPRelaxFeasible_x_le_max_xUpper hz (Fin.natAdd G n)⟩

theorem bddBelow_image_genCapMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) (g : Fin G) :
    BddBelow (genCapMetric g '' S) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact ((hS hz).genCapMetric_mem_Icc g).1⟩

theorem bddAbove_image_genCapMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) (g : Fin G) :
    BddAbove (genCapMetric g '' S) :=
  ⟨max (P.xUpper (Fin.castAdd N g)) 0,
    by rintro _ ⟨z, hz, rfl⟩; exact ((hS hz).genCapMetric_mem_Icc g).2⟩

theorem bddBelow_image_stoCapMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) (n : Fin N) :
    BddBelow (stoCapMetric n '' S) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact ((hS hz).stoCapMetric_mem_Icc n).1⟩

theorem bddAbove_image_stoCapMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) (n : Fin N) :
    BddAbove (stoCapMetric n '' S) :=
  ⟨max (P.xUpper (Fin.natAdd G n)) 0,
    by rintro _ ⟨z, hz, rfl⟩; exact ((hS hz).stoCapMetric_mem_Icc n).2⟩

theorem bddBelow_image_invCostMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) :
    BddBelow (invCostMetric P '' S) :=
  ⟨-(∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0), by
    rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (isFullLPRelaxFeasible_abs_fullInvCost_le (hS hz))).1⟩

theorem bddAbove_image_invCostMetric_of_subset_lpRelax {P : GEPProgram G N T}
    {S : Set (FullDecision G N T)} (hS : S ⊆ fullLPRelaxFeasibleSet P) :
    BddAbove (invCostMetric P '' S) :=
  ⟨∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0, by
    rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (isFullLPRelaxFeasible_abs_fullInvCost_le (hS hz))).2⟩

theorem bddBelow_image_opCostMetric_milpMetricFeasibleSet (P : GEPProgram G N T) (jLB jUB : ℝ) :
    BddBelow (opCostMetric P '' milpMetricFeasibleSet P jLB jUB) := by
  refine ⟨jLB - ∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; rw [opCostMetric_apply]
  have hInv := (abs_le.mp (isFullLPRelaxFeasible_abs_fullInvCost_le hz.1.isFullLPRelaxFeasible)).2
  have hMILP : jLB ≤ fullInvCost P z + fullOpCost P z :=
    fullMILPObj_eq_invCost_add_opCost P z ▸ hz.2.1
  linarith

theorem bddAbove_image_opCostMetric_milpMetricFeasibleSet (P : GEPProgram G N T) (jLB jUB : ℝ) :
    BddAbove (opCostMetric P '' milpMetricFeasibleSet P jLB jUB) := by
  refine ⟨jUB + ∑ i : Fin (G + N), |P.cInv i| * max (P.xUpper i) 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; rw [opCostMetric_apply]
  have hInv := (abs_le.mp (isFullLPRelaxFeasible_abs_fullInvCost_le hz.1.isFullLPRelaxFeasible)).1
  have hMILP : fullInvCost P z + fullOpCost P z ≤ jUB :=
    fullMILPObj_eq_invCost_add_opCost P z ▸ hz.2.2
  linarith
end ConcreteMetricBounds

section WarmStartAndInclusions
/-- Nonemptiness of `milpMetricFeasibleSet` from a feasible `zFeas` with `jLB ≤ J(zFeas) ≤ jUB`. -/
theorem milpMetricFeasibleSet_nonempty_of_feasible {P : GEPProgram G N T}
    {zFeas : FullDecision G N T} {jLB jUB : ℝ} (hz : zFeas ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jLB ≤ fullMILPObj P z)
    (hUB : fullMILPObj P zFeas ≤ jUB) : (milpMetricFeasibleSet P jLB jUB).Nonempty :=
  ⟨zFeas, hz, hLB zFeas hz, hUB⟩

/-- Nonemptiness of `miqpMetricFeasibleSet` from a feasible `zFeas` and valid MIQP bounds. -/
theorem miqpMetricFeasibleSet_nonempty_of_feasible {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {zFeas : FullDecision G N T} {jBarLB jBarUB : ℝ} (hz : zFeas ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jBarLB ≤ fullMIQPObj P A zRef z)
    (hUB : fullMIQPObj P A zRef zFeas ≤ jBarUB) :
    (miqpMetricFeasibleSet P A zRef jBarLB jBarUB).Nonempty := ⟨zFeas, hz, hLB zFeas hz, hUB⟩

theorem milpMetricFeasibleSet_subset_fullFeasibleSet (P : GEPProgram G N T) (jLB jUB : ℝ) :
    milpMetricFeasibleSet P jLB jUB ⊆ fullFeasibleSet P := fun _ hz ↦ hz.1
theorem miqpMetricFeasibleSet_subset_fullFeasibleSet (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricFeasibleSet P A zRef jBarLB jBarUB ⊆ fullFeasibleSet P := fun _ hz ↦ hz.1
theorem milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet (P : GEPProgram G N T) (jLB jUB : ℝ) :
    milpMetricLPRelaxSet P jLB jUB ⊆ fullLPRelaxFeasibleSet P := fun _ hz ↦ hz.1
theorem miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricLPRelaxSet P A zRef jBarLB jBarUB ⊆ fullLPRelaxFeasibleSet P := fun _ hz ↦ hz.1
theorem milpMetricFeasibleSet_subset_milpMetricLPRelaxSet (P : GEPProgram G N T) (jLB jUB : ℝ) :
    milpMetricFeasibleSet P jLB jUB ⊆ milpMetricLPRelaxSet P jLB jUB :=
  fun _ hz ↦ ⟨hz.1.isFullLPRelaxFeasible, hz.2⟩
theorem miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) (jBarLB jBarUB : ℝ) :
    miqpMetricFeasibleSet P A zRef jBarLB jBarUB ⊆ miqpMetricLPRelaxSet P A zRef jBarLB jBarUB :=
  fun _ hz ↦ ⟨hz.1.isFullLPRelaxFeasible, hz.2⟩
theorem milpMetricFixedBinarySet_subset_milpMetricFeasibleSet (P : GEPProgram G N T)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) (jLB jUB : ℝ) :
    milpMetricFixedBinarySet P bStar jLB jUB ⊆ milpMetricFeasibleSet P jLB jUB :=
  fun _ hz ↦ ⟨hz.1.isFullFeasible hb, hz.2⟩
theorem miqpMetricFixedBinarySet_subset_miqpMetricFeasibleSet (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) (jBarLB jBarUB : ℝ) :
    miqpMetricFixedBinarySet P A zRef bStar jBarLB jBarUB ⊆
      miqpMetricFeasibleSet P A zRef jBarLB jBarUB := fun _ hz ↦ ⟨hz.1.isFullFeasible hb, hz.2⟩
end WarmStartAndInclusions

section RegionTighteningAndMonotonicity
/-- Nested objective-bound intervals yield nested MILP stakeholder-metric feasible regions. -/
theorem milpMetricFeasibleSet_mono (P : GEPProgram G N T) {jLB₁ jLB₂ jUB₁ jUB₂ : ℝ}
    (hLB : jLB₁ ≤ jLB₂) (hUB : jUB₂ ≤ jUB₁) :
    milpMetricFeasibleSet P jLB₂ jUB₂ ⊆ milpMetricFeasibleSet P jLB₁ jUB₁ :=
  fun _ hz ↦ ⟨hz.1, hLB.trans hz.2.1, hz.2.2.trans hUB⟩

/-- Nested objective-bound intervals yield nested MIQP stakeholder-metric feasible regions. -/
theorem miqpMetricFeasibleSet_mono (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    {jBarLB₁ jBarLB₂ jBarUB₁ jBarUB₂ : ℝ} (hLB : jBarLB₁ ≤ jBarLB₂) (hUB : jBarUB₂ ≤ jBarUB₁) :
    miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂ ⊆
      miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁ :=
  fun _ hz ↦ ⟨hz.1, hLB.trans hz.2.1, hz.2.2.trans hUB⟩

/-- Tightening MILP objective bounds monotonically increases attained metric minima. -/
theorem milpMetric_min_mono_of_isMinOn {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB₁ jLB₂ jUB₁ jUB₂ : ℝ} (hLB : jLB₁ ≤ jLB₂) (hUB : jUB₂ ≤ jUB₁)
    {z₁ z₂ : FullDecision G N T} (hz₁ : IsMinOn M (milpMetricFeasibleSet P jLB₁ jUB₁) z₁)
    (hz₂ : z₂ ∈ milpMetricFeasibleSet P jLB₂ jUB₂) : M z₁ ≤ M z₂ :=
  isMinOn_iff.mp hz₁ z₂ (milpMetricFeasibleSet_mono P hLB hUB hz₂)

/-- Tightening MILP objective bounds monotonically decreases attained metric maxima. -/
theorem milpMetric_max_antitone_of_isMaxOn {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB₁ jLB₂ jUB₁ jUB₂ : ℝ} (hLB : jLB₁ ≤ jLB₂) (hUB : jUB₂ ≤ jUB₁)
    {z₁ z₂ : FullDecision G N T} (hz₁ : IsMaxOn M (milpMetricFeasibleSet P jLB₁ jUB₁) z₁)
    (hz₂ : z₂ ∈ milpMetricFeasibleSet P jLB₂ jUB₂) : M z₂ ≤ M z₁ :=
  isMaxOn_iff.mp hz₁ z₂ (milpMetricFeasibleSet_mono P hLB hUB hz₂)

/-- Tightening MIQP objective bounds monotonically increases attained metric minima. -/
theorem miqpMetric_min_mono_of_isMinOn {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB₁ jBarLB₂ jBarUB₁ jBarUB₂ : ℝ} (hLB : jBarLB₁ ≤ jBarLB₂)
    (hUB : jBarUB₂ ≤ jBarUB₁) {z₁ z₂ : FullDecision G N T}
    (hz₁ : IsMinOn M (miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁) z₁)
    (hz₂ : z₂ ∈ miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂) : M z₁ ≤ M z₂ :=
  isMinOn_iff.mp hz₁ z₂ (miqpMetricFeasibleSet_mono P A zRef hLB hUB hz₂)

/-- Tightening MIQP objective bounds monotonically decreases attained metric maxima. -/
theorem miqpMetric_max_antitone_of_isMaxOn {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB₁ jBarLB₂ jBarUB₁ jBarUB₂ : ℝ} (hLB : jBarLB₁ ≤ jBarLB₂)
    (hUB : jBarUB₂ ≤ jBarUB₁) {z₁ z₂ : FullDecision G N T}
    (hz₁ : IsMaxOn M (miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁) z₁)
    (hz₂ : z₂ ∈ miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂) : M z₂ ≤ M z₁ :=
  isMaxOn_iff.mp hz₁ z₂ (miqpMetricFeasibleSet_mono P A zRef hLB hUB hz₂)

/-- Monotonicity of `sInf` of `M` under MILP objective-interval tightening. -/
theorem sInf_milpMetric_mono {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB₁ jLB₂ jUB₁ jUB₂ : ℝ} (hLB : jLB₁ ≤ jLB₂) (hUB : jUB₂ ≤ jUB₁)
    (hNe : (milpMetricFeasibleSet P jLB₂ jUB₂).Nonempty)
    (hBdd : BddBelow (M '' milpMetricFeasibleSet P jLB₁ jUB₁)) :
    sInf (M '' milpMetricFeasibleSet P jLB₁ jUB₁) ≤ sInf (M '' milpMetricFeasibleSet P jLB₂ jUB₂) :=
  csInf_le_csInf hBdd (hNe.image M) (Set.image_mono (milpMetricFeasibleSet_mono P hLB hUB))

/-- Antitonicity of `sSup` of `M` under MILP objective-interval tightening. -/
theorem sSup_milpMetric_antitone {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB₁ jLB₂ jUB₁ jUB₂ : ℝ} (hLB : jLB₁ ≤ jLB₂) (hUB : jUB₂ ≤ jUB₁)
    (hNe : (milpMetricFeasibleSet P jLB₂ jUB₂).Nonempty)
    (hBdd : BddAbove (M '' milpMetricFeasibleSet P jLB₁ jUB₁)) :
    sSup (M '' milpMetricFeasibleSet P jLB₂ jUB₂) ≤ sSup (M '' milpMetricFeasibleSet P jLB₁ jUB₁) :=
  csSup_le_csSup hBdd (hNe.image M) (Set.image_mono (milpMetricFeasibleSet_mono P hLB hUB))

/-- Monotonicity of `sInf` of `M` under MIQP objective-interval tightening. -/
theorem sInf_miqpMetric_mono {P : GEPProgram G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (M : FullDecision G N T → ℝ) {jBarLB₁ jBarLB₂ jBarUB₁ jBarUB₂ : ℝ}
    (hLB : jBarLB₁ ≤ jBarLB₂) (hUB : jBarUB₂ ≤ jBarUB₁)
    (hNe : (miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂).Nonempty)
    (hBdd : BddBelow (M '' miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁)) :
    sInf (M '' miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁) ≤
      sInf (M '' miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂) :=
  csInf_le_csInf hBdd (hNe.image M) (Set.image_mono (miqpMetricFeasibleSet_mono P A zRef hLB hUB))

/-- Antitonicity of `sSup` of `M` under MIQP objective-interval tightening. -/
theorem sSup_miqpMetric_antitone {P : GEPProgram G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (M : FullDecision G N T → ℝ) {jBarLB₁ jBarLB₂ jBarUB₁ jBarUB₂ : ℝ}
    (hLB : jBarLB₁ ≤ jBarLB₂) (hUB : jBarUB₂ ≤ jBarUB₁)
    (hNe : (miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂).Nonempty)
    (hBdd : BddAbove (M '' miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁)) :
    sSup (M '' miqpMetricFeasibleSet P A zRef jBarLB₂ jBarUB₂) ≤
      sSup (M '' miqpMetricFeasibleSet P A zRef jBarLB₁ jBarUB₁) :=
  csSup_le_csSup hBdd (hNe.image M) (Set.image_mono (miqpMetricFeasibleSet_mono P A zRef hLB hUB))

/-- Across iterative bound tightening, the metric lower bound $M^{\mathrm{LB}}$ is monotone. -/
theorem monotone_sInf_milpMetric_seq {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℕ → ℝ} (hLB : Monotone jLB) (hUB : Antitone jUB)
    (hNe : ∀ i : ℕ, (milpMetricFeasibleSet P (jLB i) (jUB i)).Nonempty)
    (hBdd : ∀ i : ℕ, BddBelow (M '' milpMetricFeasibleSet P (jLB i) (jUB i))) :
    Monotone (fun i : ℕ ↦ sInf (M '' milpMetricFeasibleSet P (jLB i) (jUB i))) :=
  fun _ _ hij ↦ sInf_milpMetric_mono M (hLB hij) (hUB hij) (hNe _) (hBdd _)

/-- Across iterative bound tightening, the metric upper bound $M^{\mathrm{UB}}$ is antitone. -/
theorem antitone_sSup_milpMetric_seq {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℕ → ℝ} (hLB : Monotone jLB) (hUB : Antitone jUB)
    (hNe : ∀ i : ℕ, (milpMetricFeasibleSet P (jLB i) (jUB i)).Nonempty)
    (hBdd : ∀ i : ℕ, BddAbove (M '' milpMetricFeasibleSet P (jLB i) (jUB i))) :
    Antitone (fun i : ℕ ↦ sSup (M '' milpMetricFeasibleSet P (jLB i) (jUB i))) :=
  fun _ _ hij ↦ sSup_milpMetric_antitone M (hLB hij) (hUB hij) (hNe _) (hBdd _)

/-- Automatic iterative monotonicity of the storage capacity lower bound `stoCapMetric n`. -/
theorem monotone_sInf_stoCap_milp_seq {P : GEPProgram G N T} (n : Fin N) {jLB jUB : ℕ → ℝ}
    (hLB : Monotone jLB) (hUB : Antitone jUB)
    (hNe : ∀ i : ℕ, (milpMetricFeasibleSet P (jLB i) (jUB i)).Nonempty) :
    Monotone (fun i : ℕ ↦ sInf (stoCapMetric n '' milpMetricFeasibleSet P (jLB i) (jUB i))) :=
  monotone_sInf_milpMetric_seq (stoCapMetric n) hLB hUB hNe fun i ↦
    bddBelow_image_stoCapMetric_of_subset_lpRelax
      ((milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P (jLB i) (jUB i)).trans
        (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P (jLB i) (jUB i))) n

/-- Automatic iterative antitonicity of the storage capacity upper bound `stoCapMetric n`. -/
theorem antitone_sSup_stoCap_milp_seq {P : GEPProgram G N T} (n : Fin N) {jLB jUB : ℕ → ℝ}
    (hLB : Monotone jLB) (hUB : Antitone jUB)
    (hNe : ∀ i : ℕ, (milpMetricFeasibleSet P (jLB i) (jUB i)).Nonempty) :
    Antitone (fun i : ℕ ↦ sSup (stoCapMetric n '' milpMetricFeasibleSet P (jLB i) (jUB i))) :=
  antitone_sSup_milpMetric_seq (stoCapMetric n) hLB hUB hNe fun i ↦
    bddAbove_image_stoCapMetric_of_subset_lpRelax
      ((milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P (jLB i) (jUB i)).trans
        (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P (jLB i) (jUB i))) n
end RegionTighteningAndMonotonicity

section TrueOptimumInclusionAndNoRegret
/-- Every global minimizer `zStar` of `fullMILPObj P` belongs to `milpMetricFeasibleSet`. -/
theorem mem_milpMetricFeasibleSet_of_isMinOn {P : GEPProgram G N T}
    {zStar zFeas : FullDecision G N T} {jLB jUB : ℝ}
    (hMin : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar) (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jLB ≤ fullMILPObj P z) (hzFeas : zFeas ∈ fullFeasibleSet P)
    (hUB : fullMILPObj P zFeas ≤ jUB) : zStar ∈ milpMetricFeasibleSet P jLB jUB :=
  ⟨hzStar, hLB zStar hzStar, (isMinOn_iff.mp hMin zFeas hzFeas).trans hUB⟩

/-- Every global minimizer `zStar` of `fullMIQPObj P A zRef` belongs to `miqpMetricFeasibleSet`. -/
theorem mem_miqpMetricFeasibleSet_of_isMinOn {P : GEPProgram G N T}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {zStar zFeas : FullDecision G N T} {jBarLB jBarUB : ℝ}
    (hMin : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jBarLB ≤ fullMIQPObj P A zRef z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMIQPObj P A zRef zFeas ≤ jBarUB) :
    zStar ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB :=
  ⟨hzStar, hLB zStar hzStar, (isMinOn_iff.mp hMin zFeas hzFeas).trans hUB⟩

/-- Attained stakeholder metric bounds bracket `M zStar` on `milpMetricFeasibleSet`. -/
theorem metric_bounds_isMinOn_isMaxOn_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℝ} {zMin zMax zStar : FullDecision G N T}
    (hMin : IsMinOn M (milpMetricFeasibleSet P jLB jUB) zMin)
    (hMax : IsMaxOn M (milpMetricFeasibleSet P jLB jUB) zMax)
    (hzStar : zStar ∈ milpMetricFeasibleSet P jLB jUB) : M zMin ≤ M zStar ∧ M zStar ≤ M zMax :=
  ⟨isMinOn_iff.mp hMin zStar hzStar, isMaxOn_iff.mp hMax zStar hzStar⟩

/-- Attained stakeholder metric bounds bracket `M zStar` on `miqpMetricFeasibleSet`. -/
theorem metric_bounds_isMinOn_isMaxOn_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zMin zMax zStar : FullDecision G N T}
    (hMin : IsMinOn M (miqpMetricFeasibleSet P A zRef jBarLB jBarUB) zMin)
    (hMax : IsMaxOn M (miqpMetricFeasibleSet P A zRef jBarLB jBarUB) zMax)
    (hzStar : zStar ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB) :
    M zMin ≤ M zStar ∧ M zStar ≤ M zMax :=
  ⟨isMinOn_iff.mp hMin zStar hzStar, isMaxOn_iff.mp hMax zStar hzStar⟩

/-- `sInf`/`sSup` bracket `M zStar` for any bounded metric on `milpMetricFeasibleSet`. -/
theorem sInf_le_metric_le_sSup_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℝ} {zStar : FullDecision G N T} (hzStar : zStar ∈ milpMetricFeasibleSet P jLB jUB)
    (hBddL : BddBelow (M '' milpMetricFeasibleSet P jLB jUB))
    (hBddU : BddAbove (M '' milpMetricFeasibleSet P jLB jUB)) :
    sInf (M '' milpMetricFeasibleSet P jLB jUB) ≤ M zStar ∧
      M zStar ≤ sSup (M '' milpMetricFeasibleSet P jLB jUB) :=
  ⟨csInf_le hBddL ⟨zStar, hzStar, rfl⟩, le_csSup hBddU ⟨zStar, hzStar, rfl⟩⟩

/-- `sInf`/`sSup` bracket `M zStar` for any global MILP optimum `zStar`. -/
theorem sInf_le_metric_le_sSup_of_isMinOn_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℝ} {zStar zFeas : FullDecision G N T}
    (hMin : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar) (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jLB ≤ fullMILPObj P z) (hzFeas : zFeas ∈ fullFeasibleSet P)
    (hUB : fullMILPObj P zFeas ≤ jUB) (hBddL : BddBelow (M '' milpMetricFeasibleSet P jLB jUB))
    (hBddU : BddAbove (M '' milpMetricFeasibleSet P jLB jUB)) :
    sInf (M '' milpMetricFeasibleSet P jLB jUB) ≤ M zStar ∧
      M zStar ≤ sSup (M '' milpMetricFeasibleSet P jLB jUB) :=
  sInf_le_metric_le_sSup_milp M
    (mem_milpMetricFeasibleSet_of_isMinOn hMin hzStar hLB hzFeas hUB) hBddL hBddU

/-- `sInf`/`sSup` bracket `M zStar` for any bounded metric on `miqpMetricFeasibleSet`. -/
theorem sInf_le_metric_le_sSup_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zStar : FullDecision G N T}
    (hzStar : zStar ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB)
    (hBddL : BddBelow (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB))
    (hBddU : BddAbove (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB)) :
    sInf (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) ≤ M zStar ∧
      M zStar ≤ sSup (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) :=
  ⟨csInf_le hBddL ⟨zStar, hzStar, rfl⟩, le_csSup hBddU ⟨zStar, hzStar, rfl⟩⟩

/-- `sInf`/`sSup` bracket `M zStar` for any global MIQP optimum `zStar`. -/
theorem sInf_le_metric_le_sSup_of_isMinOn_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zStar zFeas : FullDecision G N T}
    (hMin : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jBarLB ≤ fullMIQPObj P A zRef z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMIQPObj P A zRef zFeas ≤ jBarUB)
    (hBddL : BddBelow (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB))
    (hBddU : BddAbove (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB)) :
    sInf (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) ≤ M zStar ∧
      M zStar ≤ sSup (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) :=
  sInf_le_metric_le_sSup_miqp A zRef M
    (mem_miqpMetricFeasibleSet_of_isMinOn hMin hzStar hLB hzFeas hUB) hBddL hBddU

/-- Automatic no-regret investment bracket for `zStar.xP g` at any global MILP optimum. -/
theorem noRegret_genCap_milp {P : GEPProgram G N T} (g : Fin G) {jLB jUB : ℝ}
    {zStar zFeas : FullDecision G N T} (hMin : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P) (hLB : ∀ z ∈ fullFeasibleSet P, jLB ≤ fullMILPObj P z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMILPObj P zFeas ≤ jUB) :
    sInf (genCapMetric g '' milpMetricFeasibleSet P jLB jUB) ≤ zStar.xP g ∧
      zStar.xP g ≤ sSup (genCapMetric g '' milpMetricFeasibleSet P jLB jUB) := by
  have hSub := (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB).trans
    (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P jLB jUB)
  exact sInf_le_metric_le_sSup_of_isMinOn_milp (genCapMetric g) hMin hzStar hLB hzFeas hUB
    (bddBelow_image_genCapMetric_of_subset_lpRelax hSub g)
    (bddAbove_image_genCapMetric_of_subset_lpRelax hSub g)

/-- Automatic no-regret investment bracket for `zStar.xS n` at any global MILP optimum. -/
theorem noRegret_stoCap_milp {P : GEPProgram G N T} (n : Fin N) {jLB jUB : ℝ}
    {zStar zFeas : FullDecision G N T} (hMin : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P) (hLB : ∀ z ∈ fullFeasibleSet P, jLB ≤ fullMILPObj P z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMILPObj P zFeas ≤ jUB) :
    sInf (stoCapMetric n '' milpMetricFeasibleSet P jLB jUB) ≤ zStar.xS n ∧
      zStar.xS n ≤ sSup (stoCapMetric n '' milpMetricFeasibleSet P jLB jUB) := by
  have hSub := (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB).trans
    (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P jLB jUB)
  exact sInf_le_metric_le_sSup_of_isMinOn_milp (stoCapMetric n) hMin hzStar hLB hzFeas hUB
    (bddBelow_image_stoCapMetric_of_subset_lpRelax hSub n)
    (bddAbove_image_stoCapMetric_of_subset_lpRelax hSub n)

/-- Automatic no-regret investment bracket for `zStar.xP g` at any global MIQP optimum. -/
theorem noRegret_genCap_miqp {P : GEPProgram G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (g : Fin G) {jBarLB jBarUB : ℝ} {zStar zFeas : FullDecision G N T}
    (hMin : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jBarLB ≤ fullMIQPObj P A zRef z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMIQPObj P A zRef zFeas ≤ jBarUB) :
    sInf (genCapMetric g '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) ≤ zStar.xP g ∧
      zStar.xP g ≤ sSup (genCapMetric g '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) := by
  have hSub := (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef jBarLB jBarUB).trans
    (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef jBarLB jBarUB)
  exact sInf_le_metric_le_sSup_of_isMinOn_miqp A zRef (genCapMetric g) hMin hzStar hLB hzFeas hUB
    (bddBelow_image_genCapMetric_of_subset_lpRelax hSub g)
    (bddAbove_image_genCapMetric_of_subset_lpRelax hSub g)

/-- Automatic no-regret investment bracket for `zStar.xS n` at any global MIQP optimum. -/
theorem noRegret_stoCap_miqp {P : GEPProgram G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (n : Fin N) {jBarLB jBarUB : ℝ} {zStar zFeas : FullDecision G N T}
    (hMin : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zStar)
    (hzStar : zStar ∈ fullFeasibleSet P)
    (hLB : ∀ z ∈ fullFeasibleSet P, jBarLB ≤ fullMIQPObj P A zRef z)
    (hzFeas : zFeas ∈ fullFeasibleSet P) (hUB : fullMIQPObj P A zRef zFeas ≤ jBarUB) :
    sInf (stoCapMetric n '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) ≤ zStar.xS n ∧
      zStar.xS n ≤ sSup (stoCapMetric n '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) := by
  have hSub := (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef jBarLB jBarUB).trans
    (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef jBarLB jBarUB)
  exact sInf_le_metric_le_sSup_of_isMinOn_miqp A zRef (stoCapMetric n) hMin hzStar hLB hzFeas hUB
    (bddBelow_image_stoCapMetric_of_subset_lpRelax hSub n)
    (bddAbove_image_stoCapMetric_of_subset_lpRelax hSub n)
end TrueOptimumInclusionAndNoRegret

section RelaxationsAndFixedBinaryBounds
/-- Minimizing `M` over `milpMetricLPRelaxSet` gives a lower bound on MILP minimization. -/
theorem lpRelax_metric_min_le_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ) {jLB jUB : ℝ}
    {zLP zMIP : FullDecision G N T} (hLP : IsMinOn M (milpMetricLPRelaxSet P jLB jUB) zLP)
    (hMIP : zMIP ∈ milpMetricFeasibleSet P jLB jUB) : M zLP ≤ M zMIP :=
  isMinOn_iff.mp hLP zMIP (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB hMIP)

/-- `sInf` over `milpMetricLPRelaxSet` bounds `sInf` over `milpMetricFeasibleSet` from below. -/
theorem sInf_lpRelax_le_sInf_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ) {jLB jUB : ℝ}
    (hNe : (milpMetricFeasibleSet P jLB jUB).Nonempty)
    (hBdd : BddBelow (M '' milpMetricLPRelaxSet P jLB jUB)) :
    sInf (M '' milpMetricLPRelaxSet P jLB jUB) ≤ sInf (M '' milpMetricFeasibleSet P jLB jUB) :=
  csInf_le_csInf hBdd (hNe.image M)
    (Set.image_mono (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB))

/-- `sInf` over `milpMetricLPRelaxSet` is a valid lower bound on `M zStar`. -/
theorem sInf_lpRelax_le_metric_opt_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℝ} {zStar : FullDecision G N T} (hzStar : zStar ∈ milpMetricFeasibleSet P jLB jUB)
    (hBdd : BddBelow (M '' milpMetricLPRelaxSet P jLB jUB)) :
    sInf (M '' milpMetricLPRelaxSet P jLB jUB) ≤ M zStar :=
  csInf_le hBdd ⟨zStar, milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB hzStar, rfl⟩

/-- Minimizing `M` over `miqpMetricLPRelaxSet` gives a lower bound on MIQP minimization. -/
theorem lpRelax_metric_min_le_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zQP zMIQP : FullDecision G N T}
    (hQP : IsMinOn M (miqpMetricLPRelaxSet P A zRef jBarLB jBarUB) zQP)
    (hMIQP : zMIQP ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB) : M zQP ≤ M zMIQP :=
  isMinOn_iff.mp hQP zMIQP
    (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef jBarLB jBarUB hMIQP)

/-- `sInf` over `miqpMetricLPRelaxSet` is a valid lower bound on `M zStar`. -/
theorem sInf_lpRelax_le_metric_opt_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zStar : FullDecision G N T}
    (hzStar : zStar ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB)
    (hBdd : BddBelow (M '' miqpMetricLPRelaxSet P A zRef jBarLB jBarUB)) :
    sInf (M '' miqpMetricLPRelaxSet P A zRef jBarLB jBarUB) ≤ M zStar :=
  csInf_le hBdd
    ⟨zStar, miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef jBarLB jBarUB hzStar, rfl⟩

/-- Maximizing `M` over `milpMetricLPRelaxSet` gives an upper bound on MILP maximization. -/
theorem milp_le_lpRelax_metric_max {P : GEPProgram G N T} (M : FullDecision G N T → ℝ) {jLB jUB : ℝ}
    {zLP zMIP : FullDecision G N T} (hLP : IsMaxOn M (milpMetricLPRelaxSet P jLB jUB) zLP)
    (hMIP : zMIP ∈ milpMetricFeasibleSet P jLB jUB) : M zMIP ≤ M zLP :=
  isMaxOn_iff.mp hLP zMIP (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB hMIP)

/-- `sSup` over `milpMetricLPRelaxSet` bounds `sSup` over `milpMetricFeasibleSet` from above. -/
theorem sSup_milp_le_sSup_lpRelax {P : GEPProgram G N T} (M : FullDecision G N T → ℝ) {jLB jUB : ℝ}
    (hNe : (milpMetricFeasibleSet P jLB jUB).Nonempty)
    (hBdd : BddAbove (M '' milpMetricLPRelaxSet P jLB jUB)) :
    sSup (M '' milpMetricFeasibleSet P jLB jUB) ≤ sSup (M '' milpMetricLPRelaxSet P jLB jUB) :=
  csSup_le_csSup hBdd (hNe.image M)
    (Set.image_mono (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB))

/-- `sSup` over `milpMetricLPRelaxSet` is a valid upper bound on `M zStar`. -/
theorem metric_opt_le_sSup_lpRelax_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {jLB jUB : ℝ} {zStar : FullDecision G N T} (hzStar : zStar ∈ milpMetricFeasibleSet P jLB jUB)
    (hBdd : BddAbove (M '' milpMetricLPRelaxSet P jLB jUB)) :
    M zStar ≤ sSup (M '' milpMetricLPRelaxSet P jLB jUB) :=
  le_csSup hBdd ⟨zStar, milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P jLB jUB hzStar, rfl⟩

/-- `sSup` over `miqpMetricLPRelaxSet` is a valid upper bound on `M zStar`. -/
theorem metric_opt_le_sSup_lpRelax_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {jBarLB jBarUB : ℝ} {zStar : FullDecision G N T}
    (hzStar : zStar ∈ miqpMetricFeasibleSet P A zRef jBarLB jBarUB)
    (hBdd : BddAbove (M '' miqpMetricLPRelaxSet P A zRef jBarLB jBarUB)) :
    M zStar ≤ sSup (M '' miqpMetricLPRelaxSet P A zRef jBarLB jBarUB) :=
  le_csSup hBdd
    ⟨zStar, miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef jBarLB jBarUB hzStar, rfl⟩

/-- Fixing binary variables in MILP metric maximization yields an inner lower bound (not an upper
bound). -/
theorem fixedBinary_metric_max_le_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) {jLB jUB : ℝ}
    {zFix zMax : FullDecision G N T} (hFix : zFix ∈ milpMetricFixedBinarySet P bStar jLB jUB)
    (hMax : IsMaxOn M (milpMetricFeasibleSet P jLB jUB) zMax) : M zFix ≤ M zMax :=
  isMaxOn_iff.mp hMax zFix (milpMetricFixedBinarySet_subset_milpMetricFeasibleSet P hb jLB jUB hFix)

/-- `sSup` over `milpMetricFixedBinarySet` is at most `sSup` over `milpMetricFeasibleSet`. -/
theorem sSup_fixedBinary_le_sSup_milp {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) {jLB jUB : ℝ}
    (hNe : (milpMetricFixedBinarySet P bStar jLB jUB).Nonempty)
    (hBdd : BddAbove (M '' milpMetricFeasibleSet P jLB jUB)) :
    sSup (M '' milpMetricFixedBinarySet P bStar jLB jUB) ≤
      sSup (M '' milpMetricFeasibleSet P jLB jUB) :=
  csSup_le_csSup hBdd (hNe.image M)
    (Set.image_mono (milpMetricFixedBinarySet_subset_milpMetricFeasibleSet P hb jLB jUB))

/-- `sInf` over `milpMetricFixedBinarySet` bounds `sInf` over `milpMetricFeasibleSet` from above. -/
theorem sInf_milp_le_sInf_fixedBinary {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) {jLB jUB : ℝ}
    (hNe : (milpMetricFixedBinarySet P bStar jLB jUB).Nonempty)
    (hBdd : BddBelow (M '' milpMetricFeasibleSet P jLB jUB)) :
    sInf (M '' milpMetricFeasibleSet P jLB jUB) ≤
      sInf (M '' milpMetricFixedBinarySet P bStar jLB jUB) :=
  csInf_le_csInf hBdd (hNe.image M)
    (Set.image_mono (milpMetricFixedBinarySet_subset_milpMetricFeasibleSet P hb jLB jUB))

/-- `sSup` over `miqpMetricFixedBinarySet` is at most `sSup` over `miqpMetricFeasibleSet`. -/
theorem sSup_fixedBinary_le_sSup_miqp {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (M : FullDecision G N T → ℝ) {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar)
    {jBarLB jBarUB : ℝ} (hNe : (miqpMetricFixedBinarySet P A zRef bStar jBarLB jBarUB).Nonempty)
    (hBdd : BddAbove (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB)) :
    sSup (M '' miqpMetricFixedBinarySet P A zRef bStar jBarLB jBarUB) ≤
      sSup (M '' miqpMetricFeasibleSet P A zRef jBarLB jBarUB) :=
  csSup_le_csSup hBdd (hNe.image M)
    (Set.image_mono (miqpMetricFixedBinarySet_subset_miqpMetricFeasibleSet P A zRef hb jBarLB
      jBarUB))
end RelaxationsAndFixedBinaryBounds

end StakeholderMetricPrograms

end Papers.arxiv_2510_09357
