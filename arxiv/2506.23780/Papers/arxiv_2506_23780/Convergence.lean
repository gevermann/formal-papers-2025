module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Hewitt, Giovanni Pantuso, "Production
   Planning Under Demand and Endogenous Supply Uncertainty", arXiv:2506.23780 (v1),
   https://arxiv.org/abs/2506.23780v1, DOI: https://doi.org/10.1287/ijoc.2023.0067. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2506_23780.OptimalityCuts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.OrderClosed

/-!
# Benders-Based Algorithm and Finite Convergence for PP-DESUP

Formalizes the Benders-based method (BBM) and its finite convergence and optimality guarantees for
PP-DESUP: the Relaxed Master Problem `RMP^k` augmented with an accumulated finite set of
scenario-partition optimality cuts, exact revenue recovery when all cuts are present, saved-cut
separation and strict cut-set growth at non-terminating iterations, unconditional finite
termination in at most `∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}` iterations (even under zero tolerance
and unlimited runtime), exact global optimality on zero-cut termination, and `ε`-optimality bounds
on relative-gap termination under standard Lean axioms.

## Main declarations

- **RMP with accumulated cuts**: `PPDesup.IsRMPWithCutsFeasible`,
  `PPDesup.rmpWithCutsFeasibleObjSet`, `PPDesup.rmpWithCutsOptVal`,
  `PPDesup.IsRMPWithCutsOptimal`, `PPDesup.isRMPWithCutsFeasible_empty_iff`,
  `PPDesup.isRMPWithCutsFeasible_expectedRev`, `PPDesup.optVal_le_rmpWithCutsOptVal`,
  `PPDesup.rmpWithCutsOptVal_anti`, `PPDesup.exists_isRMPWithCutsOptimal`.
- **All-cuts exactness**: `PPDesup.mu_le_expectedRev_of_all_cuts`,
  `PPDesup.rmpWithCutsOptVal_univ_eq_optVal`, `PPDesup.mu_eq_expectedRev_of_all_cuts_and_opt`.
- **BBM execution trace & convergence**: `PPDesup.cutIndexOf`, `PPDesup.savedCuts`,
  `PPDesup.savedCuts_eq_empty_iff`, `PPDesup.disjoint_savedCuts`,
  `PPDesup.card_lt_card_union_savedCuts`, `PPDesup.IsBBMTrace`, `PPDesup.exists_isBBMTrace`,
  `PPDesup.bbm_terminates_in_bounded_iters`, `PPDesup.bbm_savedCuts_eq_empty_in_bounded_iters`,
  `PPDesup.bbm_exact_optVal_of_nonpos_tol`, `PPDesup.mpObj_eq_optVal_of_savedCuts_eq_empty`,
  `PPDesup.eps_optimal_of_gap_stop`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`), Section 4.4, Algorithm 1, and Proposition 7.

## Formalization Notes

None for Section 4.4.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

private theorem continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hg i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private theorem isClosed_and {α : Type*} [TopologicalSpace α] {A B : α → Prop}
    (hA : IsClosed {a | A a}) (hB : IsClosed {a | B a}) : IsClosed {a | A a ∧ B a} := hA.inter hB
private theorem isClosed_forall {α ι : Type*} [TopologicalSpace α] {A : ι → α → Prop}
    (hA : ∀ i, IsClosed {a | A i a}) : IsClosed {a | ∀ i, A i a} :=
  (show {a | ∀ i, A i a} = ⋂ i, {a | A i a} by ext; simp) ▸ isClosed_iInter hA
private theorem isClosed_imp {α : Type*} [TopologicalSpace α] (P : Prop) {B : α → Prop}
    (hB : IsClosed {a | B a}) : IsClosed {a | P → B a} := by
  by_cases hP : P <;> simp [hP, hB, isClosed_univ]

section ConvergenceTheory

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)
variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
  [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]

/-- Feasibility of `(x, y, μ)` in `RMP^k` augmented with a finite set `C` of scenario-partition
optimality cuts: bounded-RMP feasibility (`0 ≤ μ_p ≤ M_p`) together with every cut `c ∈ C`. -/
def IsRMPWithCutsFeasible (C : Finset (CutIndex P D S))
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsBoundedRMPFeasible x y μ ∧ ∀ c ∈ C, μ c.1 ≤ I.subsetCutRHS c.1 c.2.1 c.2.2 x y
lemma isRMPWithCutsFeasible_def (C : Finset (CutIndex P D S))
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsRMPWithCutsFeasible C x y μ = (I.IsBoundedRMPFeasible x y μ ∧
      ∀ c ∈ C, μ c.1 ≤ I.subsetCutRHS c.1 c.2.1 c.2.2 x y) := by rfl
@[simp, grind =] lemma isRMPWithCutsFeasible_iff {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPWithCutsFeasible C x y μ ↔ I.IsBoundedRMPFeasible x y μ ∧
      ∀ c ∈ C, μ c.1 ≤ I.subsetCutRHS c.1 c.2.1 c.2.2 x y := by rfl

/-- Bounded-RMP feasibility component of an `RMP^k`-feasible solution. -/
theorem IsRMPWithCutsFeasible.isBoundedRMPFeasible {I : PPDesup P F L D S}
    {C : Finset (CutIndex P D S)} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (h : I.IsRMPWithCutsFeasible C x y μ) : I.IsBoundedRMPFeasible x y μ :=
  (I.isRMPWithCutsFeasible_iff.mp h).1
/-- Base RMP feasibility component of an `RMP^k`-feasible solution. -/
theorem IsRMPWithCutsFeasible.isRMPFeasible {I : PPDesup P F L D S}
    {C : Finset (CutIndex P D S)} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (h : I.IsRMPWithCutsFeasible C x y μ) : I.IsRMPFeasible x y μ :=
  (I.isBoundedRMPFeasible_iff.mp h.isBoundedRMPFeasible).1
/-- First-stage MP feasibility component of an `RMP^k`-feasible solution. -/
theorem IsRMPWithCutsFeasible.isFirstStageFeasible {I : PPDesup P F L D S}
    {C : Finset (CutIndex P D S)} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (h : I.IsRMPWithCutsFeasible C x y μ) : I.IsFirstStageFeasible x y :=
  h.isRMPFeasible.isFirstStageFeasible
/-- Cut-inequality accessor for `c ∈ C` on an `RMP^k`-feasible solution. -/
theorem IsRMPWithCutsFeasible.cut_le {I : PPDesup P F L D S}
    {C : Finset (CutIndex P D S)} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (h : I.IsRMPWithCutsFeasible C x y μ) {c : CutIndex P D S} (hc : c ∈ C) :
    μ c.1 ≤ I.subsetCutRHS c.1 c.2.1 c.2.2 x y :=
  (I.isRMPWithCutsFeasible_iff.mp h).2 c hc

/-- Initial relaxation `RMP^0` (`C = ∅`) coincides with the bounded RMP (`0 ≤ μ_p ≤ M_p`). -/
theorem isRMPWithCutsFeasible_empty_iff
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPWithCutsFeasible ∅ x y μ ↔ I.IsBoundedRMPFeasible x y μ := by
  simp [isRMPWithCutsFeasible_iff]
/-- Antitonicity of `IsRMPWithCutsFeasible` in the cut set `C`. -/
theorem isRMPWithCutsFeasible_anti {C₁ C₂ : Finset (CutIndex P D S)} (hSub : C₁ ⊆ C₂)
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hFeas : I.IsRMPWithCutsFeasible C₂ x y μ) : I.IsRMPWithCutsFeasible C₁ x y μ :=
  ⟨hFeas.isBoundedRMPFeasible, fun _ hc ↦ hFeas.cut_le (hSub hc)⟩
/-- Under `Regular`, `(x, y, fun p ↦ Q_p(x, y))` satisfies `IsRMPWithCutsFeasible C` for every
first-stage feasible `(x, y)` and every finite cut set `C`. -/
theorem isRMPWithCutsFeasible_expectedRev {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) (C : Finset (CutIndex P D S)) :
    I.IsRMPWithCutsFeasible C x y (fun p ↦ I.expectedRev x y p) :=
  ⟨I.isBoundedRMPFeasible_expectedRev hReg hFeas,
    fun c _ ↦ I.expectedRev_le_subsetCutRHS hReg hFeas c.1 c.2.1 c.2.2⟩

/-- Set of achievable objective values of `RMP^k` with cut set `C`. -/
def rmpWithCutsFeasibleObjSet (C : Finset (CutIndex P D S)) : Set ℝ :=
  {v : ℝ | ∃ x y μ, I.IsRMPWithCutsFeasible C x y μ ∧ v = I.rmpObj x μ}
lemma rmpWithCutsFeasibleObjSet_def (C : Finset (CutIndex P D S)) :
    I.rmpWithCutsFeasibleObjSet C =
      {v : ℝ | ∃ x y μ, I.IsRMPWithCutsFeasible C x y μ ∧ v = I.rmpObj x μ} := by rfl
@[simp, grind =] lemma mem_rmpWithCutsFeasibleObjSet_iff {C : Finset (CutIndex P D S)} {v : ℝ} :
    v ∈ I.rmpWithCutsFeasibleObjSet C ↔
      ∃ x y μ, I.IsRMPWithCutsFeasible C x y μ ∧ v = I.rmpObj x μ := by rfl

/-- Optimal objective value `v^*_{RMP}(C) = \sup I.rmpWithCutsFeasibleObjSet C` of `RMP^k`. -/
noncomputable def rmpWithCutsOptVal (C : Finset (CutIndex P D S)) : ℝ :=
  sSup (I.rmpWithCutsFeasibleObjSet C)
lemma rmpWithCutsOptVal_def (C : Finset (CutIndex P D S)) :
    I.rmpWithCutsOptVal C = sSup (I.rmpWithCutsFeasibleObjSet C) := by rfl

/-- At `C = ∅`, `rmpWithCutsOptVal ∅` equals `boundedRMPOptVal`. -/
@[simp] theorem rmpWithCutsOptVal_empty : I.rmpWithCutsOptVal ∅ = I.boundedRMPOptVal := by
  have hSet : I.rmpWithCutsFeasibleObjSet ∅ = I.boundedRMPFeasibleObjSet := by
    ext v; simp [mem_rmpWithCutsFeasibleObjSet_iff, mem_boundedRMPFeasibleObjSet_iff]
  rw [rmpWithCutsOptVal_def, boundedRMPOptVal_def, hSet]
/-- Every `RMP^k` objective set is contained in `boundedRMPFeasibleObjSet`. -/
theorem rmpWithCutsFeasibleObjSet_subset_boundedRMPFeasibleObjSet
    (C : Finset (CutIndex P D S)) :
    I.rmpWithCutsFeasibleObjSet C ⊆ I.boundedRMPFeasibleObjSet := by
  intro v hv; obtain ⟨x, y, μ, hFeas, rfl⟩ := I.mem_rmpWithCutsFeasibleObjSet_iff.mp hv
  exact I.mem_boundedRMPFeasibleObjSet_iff.mpr ⟨x, y, μ, hFeas.isBoundedRMPFeasible, rfl⟩
/-- Antitonicity of `rmpWithCutsFeasibleObjSet` with respect to `C`. -/
theorem rmpWithCutsFeasibleObjSet_anti {C₁ C₂ : Finset (CutIndex P D S)} (hSub : C₁ ⊆ C₂) :
    I.rmpWithCutsFeasibleObjSet C₂ ⊆ I.rmpWithCutsFeasibleObjSet C₁ := by
  intro v hv; obtain ⟨x, y, μ, hFeas, rfl⟩ := I.mem_rmpWithCutsFeasibleObjSet_iff.mp hv
  exact I.mem_rmpWithCutsFeasibleObjSet_iff.mpr
    ⟨x, y, μ, I.isRMPWithCutsFeasible_anti hSub hFeas, rfl⟩
/-- Under `Regular`, `mpFeasibleObjSet ⊆ rmpWithCutsFeasibleObjSet C` for every cut set `C`. -/
theorem mpFeasibleObjSet_subset_rmpWithCutsFeasibleObjSet (hReg : I.Regular)
    (C : Finset (CutIndex P D S)) :
    I.mpFeasibleObjSet ⊆ I.rmpWithCutsFeasibleObjSet C := by
  intro v hv; obtain ⟨x, y, hFeas, rfl⟩ := I.mem_mpFeasibleObjSet_iff.mp hv
  exact I.mem_rmpWithCutsFeasibleObjSet_iff.mpr ⟨x, y, fun p ↦ I.expectedRev x y p,
    I.isRMPWithCutsFeasible_expectedRev hReg hFeas C, (I.rmpObj_expectedRev_eq_mpObj x y).symm⟩

/-- Boundedness above of `rmpWithCutsFeasibleObjSet C` holds for every cut set `C`. -/
theorem bddAbove_rmpWithCutsFeasibleObjSet (C : Finset (CutIndex P D S)) :
    BddAbove (I.rmpWithCutsFeasibleObjSet C) :=
  I.bddAbove_boundedRMPFeasibleObjSet.mono
    (I.rmpWithCutsFeasibleObjSet_subset_boundedRMPFeasibleObjSet C)
/-- Under `Regular`, `rmpWithCutsFeasibleObjSet C` is nonempty for every cut set `C`. -/
theorem nonempty_rmpWithCutsFeasibleObjSet (hReg : I.Regular) (C : Finset (CutIndex P D S)) :
    (I.rmpWithCutsFeasibleObjSet C).Nonempty :=
  (I.nonempty_mpFeasibleObjSet hReg).mono
    (I.mpFeasibleObjSet_subset_rmpWithCutsFeasibleObjSet hReg C)
/-- Any `RMP^k`-feasible solution has objective at most `rmpWithCutsOptVal C`. -/
theorem rmpObj_le_rmpWithCutsOptVal {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hFeas : I.IsRMPWithCutsFeasible C x y μ) : I.rmpObj x μ ≤ I.rmpWithCutsOptVal C := by
  rw [rmpWithCutsOptVal_def]
  exact le_csSup (I.bddAbove_rmpWithCutsFeasibleObjSet C)
    (I.mem_rmpWithCutsFeasibleObjSet_iff.mpr ⟨x, y, μ, hFeas, rfl⟩)
/-- Relaxation bound `v^*_{PP-DESUP} ≤ v^*_{RMP}(C)` for every cut set `C` under `Regular`. -/
theorem optVal_le_rmpWithCutsOptVal (hReg : I.Regular) (C : Finset (CutIndex P D S)) :
    I.optVal ≤ I.rmpWithCutsOptVal C := by
  rw [← I.mpOptVal_eq_optVal hReg, mpOptVal_def, rmpWithCutsOptVal_def]
  exact csSup_le_csSup (I.bddAbove_rmpWithCutsFeasibleObjSet C) (I.nonempty_mpFeasibleObjSet hReg)
    (I.mpFeasibleObjSet_subset_rmpWithCutsFeasibleObjSet hReg C)
/-- Adding cuts tightens the relaxation: `C₁ ⊆ C₂` implies `rmpWithCutsOptVal C₂ ≤ C₁`. -/
theorem rmpWithCutsOptVal_anti {C₁ C₂ : Finset (CutIndex P D S)} (hReg : I.Regular)
    (hSub : C₁ ⊆ C₂) : I.rmpWithCutsOptVal C₂ ≤ I.rmpWithCutsOptVal C₁ := by
  rw [rmpWithCutsOptVal_def, rmpWithCutsOptVal_def]
  exact csSup_le_csSup (I.bddAbove_rmpWithCutsFeasibleObjSet C₁)
    (I.nonempty_rmpWithCutsFeasibleObjSet hReg C₂) (I.rmpWithCutsFeasibleObjSet_anti hSub)

/-- Optimality of `(x, y, μ)` for `RMP^k` with cut set `C`. -/
def IsRMPWithCutsOptimal (C : Finset (CutIndex P D S))
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsRMPWithCutsFeasible C x y μ ∧
    ∀ x' y' μ', I.IsRMPWithCutsFeasible C x' y' μ' → I.rmpObj x' μ' ≤ I.rmpObj x μ
lemma isRMPWithCutsOptimal_def (C : Finset (CutIndex P D S))
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsRMPWithCutsOptimal C x y μ = (I.IsRMPWithCutsFeasible C x y μ ∧
      ∀ x' y' μ', I.IsRMPWithCutsFeasible C x' y' μ' → I.rmpObj x' μ' ≤ I.rmpObj x μ) := by rfl
@[simp, grind =] lemma isRMPWithCutsOptimal_iff {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPWithCutsOptimal C x y μ ↔ I.IsRMPWithCutsFeasible C x y μ ∧
      ∀ x' y' μ', I.IsRMPWithCutsFeasible C x' y' μ' → I.rmpObj x' μ' ≤ I.rmpObj x μ := by rfl

/-- Equivalence between universal dominance in `RMP^k` and attaining `rmpWithCutsOptVal C`. -/
theorem isRMPWithCutsOptimal_iff_eq_optVal {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPWithCutsOptimal C x y μ ↔
      I.IsRMPWithCutsFeasible C x y μ ∧ I.rmpObj x μ = I.rmpWithCutsOptVal C := by
  refine ⟨fun ⟨hFeas, hMax⟩ ↦ ⟨hFeas, le_antisymm (I.rmpObj_le_rmpWithCutsOptVal hFeas) ?_⟩,
    fun ⟨hFeas, hEq⟩ ↦ ⟨hFeas, fun _ _ _ hFeas' ↦ hEq ▸ I.rmpObj_le_rmpWithCutsOptVal hFeas'⟩⟩
  rw [rmpWithCutsOptVal_def]
  refine csSup_le ⟨I.rmpObj x μ, I.mem_rmpWithCutsFeasibleObjSet_iff.mpr ⟨x, y, μ, hFeas, rfl⟩⟩ ?_
  intro v hv; obtain ⟨x', y', μ', hFeas', rfl⟩ := I.mem_rmpWithCutsFeasibleObjSet_iff.mp hv
  exact hMax x' y' μ' hFeas'

omit [Fintype P] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] in
private theorem continuous_subsetCutLinear (p : P) (d : D p) (S_up : Finset (S p d)) :
    Continuous (fun q : (P → F → ℝ) × (P → ℝ) ↦ I.subsetCutLinear p d S_up q.1) := by
  have hInv (s : S p d) : Continuous (fun q : (P → F → ℝ) × (P → ℝ) ↦ I.inventory q.1 p d s) := by
    simp only [inventory_apply]; exact continuous_sum _ fun f _ ↦
      continuous_const.mul ((continuous_apply f).comp ((continuous_apply p).comp continuous_fst))
  simp only [subsetCutLinear_apply]
  exact (continuous_sum _ fun s _ ↦ continuous_const.mul (continuous_const.mul (hInv s))).add
    (continuous_sum _ fun s _ ↦ continuous_const.mul
      ((continuous_const.mul (hInv s)).add continuous_const))

/-- Under `Regular`, `RMP^k` attains an optimal solution `(x, y, μ)` for every cut set `C`. -/
theorem exists_isRMPWithCutsOptimal (hReg : I.Regular) (C : Finset (CutIndex P D S)) :
    ∃ x y μ, I.IsRMPWithCutsOptimal C x y μ := by
  classical
  have hNeL (p : P) (f : F) : Nonempty (L p f) := ⟨(hReg.zero_level p f).choose⟩
  let ySel (b : ∀ (p : P) (f : F), L p f) : ∀ p f, L p f → ℝ :=
    fun p f l ↦ if l = b p f then 1 else 0
  let Box : Set ((P → F → ℝ) × (P → ℝ)) :=
    (Set.pi Set.univ fun _ : P ↦ Set.pi Set.univ fun f : F ↦ Set.Icc 0 (I.cap f)) ×ˢ
      (Set.pi Set.univ fun p : P ↦ Set.Icc 0 (I.revBound p))
  have hBoxComp : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let fiber (b : ∀ (p : P) (f : F), L p f) : Set ((P → F → ℝ) × (P → ℝ)) :=
    {q | I.IsRMPWithCutsFeasible C q.1 (ySel b) q.2}
  have hFiberSub (b : ∀ p f, L p f) : fiber b ⊆ Box := fun q hq ↦
    ⟨fun p _ f _ ↦ ⟨hq.isFirstStageFeasible.x_nonneg p f, hq.isFirstStageFeasible.x_le_cap p f⟩,
      fun p _ ↦ ⟨(I.isRMPFeasible_iff.mp hq.isRMPFeasible).2 p,
        (I.isBoundedRMPFeasible_iff.mp hq.isBoundedRMPFeasible).2 p⟩⟩
  have hContObj : Continuous (fun q : (P → F → ℝ) × (P → ℝ) ↦ I.rmpObj q.1 q.2) := by
    simp only [rmpObj_apply]
    exact (continuous_sum _ fun p _ ↦ continuous_sum _ fun f _ ↦ continuous_const.mul
      ((continuous_apply f).comp ((continuous_apply p).comp continuous_fst))).neg.add
      (continuous_sum _ fun p _ ↦ (continuous_apply p).comp continuous_snd)
  have hFiberComp (b : ∀ p f, L p f) : IsCompact (fiber b) := by
    refine hBoxComp.of_isClosed_subset ?_ (hFiberSub b)
    have hX (p : P) (f : F) : Continuous (fun q : (P → F → ℝ) × (P → ℝ) ↦ q.1 p f) :=
      (continuous_apply f).comp ((continuous_apply p).comp continuous_fst)
    have hMu (p : P) : Continuous (fun q : (P → F → ℝ) × (P → ℝ) ↦ q.2 p) :=
      (continuous_apply p).comp continuous_snd
    have hEq : fiber b = {q |
        ((((∀ f : F, ∑ p : P, q.1 p f ≤ I.cap f) ∧
          (∀ (p : P) (f : F), ∑ l : L p f, ySel b p f l = 1) ∧
          (∀ (p : P) (f : F), ∑ l : L p f, I.lower p f l * ySel b p f l ≤ q.1 p f ∧
            q.1 p f ≤ ∑ l : L p f, I.upper p f l * ySel b p f l) ∧
          (∀ (p : P) (f : F), 0 ≤ q.1 p f) ∧
          (∀ (p : P) (f : F) (l : L p f), IsBinary (ySel b p f l))) ∧
          ∀ p : P, 0 ≤ q.2 p) ∧ ∀ p : P, q.2 p ≤ I.revBound p) ∧
        ∀ c ∈ C, q.2 c.1 ≤ I.subsetCutRHS c.1 c.2.1 c.2.2 q.1 (ySel b)} :=
      Set.ext fun q ↦ by
        simp only [fiber, Set.mem_ofPred_eq, isRMPWithCutsFeasible_iff, isBoundedRMPFeasible_iff,
          isRMPFeasible_iff, isFirstStageFeasible_iff]
    rw [hEq]
    refine isClosed_and (isClosed_and (isClosed_and ?_
      (isClosed_forall fun p ↦ isClosed_le continuous_const (hMu p)))
      (isClosed_forall fun p ↦ isClosed_le (hMu p) continuous_const))
      (isClosed_forall fun c ↦ isClosed_imp (c ∈ C) (isClosed_le (hMu c.1) ?_))
    · exact isClosed_and (isClosed_forall fun f ↦
        isClosed_le (continuous_sum _ fun p _ ↦ hX p f) continuous_const)
        (isClosed_and isClosed_const (isClosed_and (isClosed_forall fun p ↦
          isClosed_forall fun f ↦ isClosed_and (isClosed_le continuous_const (hX p f))
            (isClosed_le (hX p f) continuous_const))
          (isClosed_and (isClosed_forall fun p ↦ isClosed_forall fun f ↦
            isClosed_le continuous_const (hX p f)) isClosed_const)))
    · simp only [subsetCutRHS_apply]
      exact (I.continuous_subsetCutLinear c.1 c.2.1 c.2.2).add continuous_const
  have hOfFeas {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
      (hF : I.IsRMPWithCutsFeasible C x y μ) :
      ∃ b : ∀ p f, L p f, y = ySel b ∧ (x, μ) ∈ fiber b := by
    let b : ∀ p f, L p f := fun p f ↦ @activeLevel P F L y p f (hNeL p f)
    have hyEq : y = ySel b := by
      ext p f l; dsimp [ySel, b]
      have hOne := @activeLevel_spec P F L p f _ (hNeL p f) y
        (hF.isFirstStageFeasible.level_sum_eq_one p f) (hF.isFirstStageFeasible.y_binary p f)
      split_ifs with hl
      · exact hl ▸ hOne
      · exact eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary
          (hF.isFirstStageFeasible.level_sum_eq_one p f)
          (hF.isFirstStageFeasible.y_binary p f) hOne hl
    exact ⟨b, hyEq, show I.IsRMPWithCutsFeasible C x (ySel b) μ by rwa [← hyEq]⟩
  let B := @Finset.filter (∀ p f, L p f) (fun b ↦ (fiber b).Nonempty)
    (Classical.decPred _) Finset.univ
  obtain ⟨v₀, hv₀⟩ := I.nonempty_rmpWithCutsFeasibleObjSet hReg C
  obtain ⟨x₀, y₀, μ₀, hF₀, _⟩ := I.mem_rmpWithCutsFeasibleObjSet_iff.mp hv₀
  obtain ⟨b₀, _, hb₀⟩ := hOfFeas hF₀
  have hBNe : B.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, ⟨(x₀, μ₀), hb₀⟩⟩⟩
  have hAttain (b : ∀ p f, L p f) (hb : b ∈ B) :
      ∃ q ∈ fiber b, IsMaxOn (fun q ↦ I.rmpObj q.1 q.2) (fiber b) q :=
    (hFiberComp b).exists_isMaxOn (Finset.mem_filter.mp hb).2 hContObj.continuousOn
  let qOpt (b : ∀ p f, L p f) : (P → F → ℝ) × (P → ℝ) :=
    if hb : b ∈ B then (hAttain b hb).choose else (x₀, μ₀)
  obtain ⟨bStar, hbStar, hMaxB⟩ :=
    B.exists_max_image (fun b ↦ I.rmpObj (qOpt b).1 (qOpt b).2) hBNe
  have hSpec := (hAttain bStar hbStar).choose_spec
  have hqStar : qOpt bStar = (hAttain bStar hbStar).choose := by simp [qOpt, hbStar]
  refine ⟨(qOpt bStar).1, ySel bStar, (qOpt bStar).2, hqStar ▸ hSpec.1, fun x' y' μ' hF' ↦ ?_⟩
  obtain ⟨b', rfl, hb'Mem⟩ := hOfFeas hF'
  have hb'B : b' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ b', ⟨(x', μ'), hb'Mem⟩⟩
  have hq' : qOpt b' = (hAttain b' hb'B).choose := by simp [qOpt, hb'B]
  exact le_trans (hq' ▸ (hAttain b' hb'B).choose_spec.2 hb'Mem) (hMaxB b' hb'B)

/-- Cut index `(p, d(y), S^↑_{pd(y)}(x, y))` of the scenario-partition optimality cut generated
for product `p` at first-stage point `(x, y)`. -/
noncomputable def cutIndexOf (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) : CutIndex P D S :=
  ⟨p, I.activeDist y p, I.excessScenarios x p (I.activeDist y p)⟩
omit [Fintype P] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
lemma cutIndexOf_def (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) :
    I.cutIndexOf x y p = ⟨p, I.activeDist y p, I.excessScenarios x p (I.activeDist y p)⟩ := by rfl
omit [Fintype P] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
@[simp, grind =] lemma cutIndexOf_apply (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) :
    I.cutIndexOf x y p = ⟨p, I.activeDist y p, I.excessScenarios x p (I.activeDist y p)⟩ := by rfl
omit [Fintype P] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
/-- `cutIndexOf x y` is injective because its first component is the product `p`. -/
theorem cutIndexOf_injective (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    Function.Injective (I.cutIndexOf x y) := fun _ _ h ↦ congrArg Sigma.fst h
omit [Fintype P] [∀ p f, Fintype (L p f)] in
/-- Evaluating `subsetCutRHS` at `cutIndexOf xBar yBar p` yields `optCutRHS xBar yBar p`. -/
theorem subsetCutRHS_cutIndexOf (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ) (p : P)
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.subsetCutRHS (I.cutIndexOf xBar yBar p).1 (I.cutIndexOf xBar yBar p).2.1
      (I.cutIndexOf xBar yBar p).2.2 x y = I.optCutRHS xBar yBar p x y := by
  rw [optCutRHS_eq_subsetCutRHS]; rfl

/-- Feasible upper-bound exactness under all cuts: when all `∑_{p, d} 2^{|S_{pd}|}` cuts
`Finset.univ` have been added to `RMP^k`, every feasible solution `(x, y, μ)` satisfies
`μ p ≤ Q_p(x, y)` for all `p ∈ P`. -/
theorem mu_le_expectedRev_of_all_cuts {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hBij : ∀ p : P, Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hFeas : I.IsRMPWithCutsFeasible Finset.univ x y μ) (p : P) :
    μ p ≤ I.expectedRev x y p := by
  by_contra hNotLe
  have hCut := hFeas.cut_le (Finset.mem_univ (I.cutIndexOf x y p))
  rw [I.subsetCutRHS_cutIndexOf] at hCut
  exact I.not_satisfiesOptCut_self (hBij p) hFeas.isRMPFeasible (lt_of_not_ge hNotLe)
    (I.satisfiesOptCut_iff.mpr hCut)

/-- When all cuts `Finset.univ` are added under `Regular`, `rmpWithCutsOptVal Finset.univ` equals
`I.optVal`. -/
theorem rmpWithCutsOptVal_univ_eq_optVal (hReg : I.Regular) :
    I.rmpWithCutsOptVal Finset.univ = I.optVal := by
  refine le_antisymm ?_ (I.optVal_le_rmpWithCutsOptVal hReg Finset.univ)
  rw [rmpWithCutsOptVal_def, ← I.mpOptVal_eq_optVal hReg, mpOptVal_def]
  refine csSup_le (I.nonempty_rmpWithCutsFeasibleObjSet hReg Finset.univ) ?_
  intro v hv; obtain ⟨x, y, μ, hFeas, rfl⟩ := I.mem_rmpWithCutsFeasibleObjSet_iff.mp hv
  have hLeObj : I.rmpObj x μ ≤ I.mpObj x y := by
    rw [rmpObj_apply, mpObj_apply]
    exact add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦
      I.mu_le_expectedRev_of_all_cuts hReg.level_bijective hFeas p)
  exact le_trans hLeObj (le_csSup I.bddAbove_mpFeasibleObjSet
    (I.mem_mpFeasibleObjSet_iff.mpr ⟨x, y, hFeas.isFirstStageFeasible, rfl⟩))

/-- Exactness criterion at any cut set `C`: if `(x, y, μ)` is optimal for `RMP^k` under `Regular`
and `∀ p, μ p ≤ Q_p(x, y)`, then `μ = Q(x, y)`, `rmpObj x μ = mpObj x y`, and
`mpObj x y = optVal`. -/
theorem mu_eq_expectedRev_of_le_and_opt {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hOpt : I.IsRMPWithCutsOptimal C x y μ)
    (hLe : ∀ p : P, μ p ≤ I.expectedRev x y p) :
    (∀ p : P, μ p = I.expectedRev x y p) ∧
      I.rmpObj x μ = I.mpObj x y ∧ I.mpObj x y = I.optVal := by
  obtain ⟨hFeas, hMax⟩ := I.isRMPWithCutsOptimal_iff.mp hOpt
  have hDom := hMax x y (fun p ↦ I.expectedRev x y p)
    (I.isRMPWithCutsFeasible_expectedRev hReg hFeas.isFirstStageFeasible C)
  rw [rmpObj_apply, rmpObj_apply] at hDom
  have hSub0 : ∑ p : P, (I.expectedRev x y p - μ p) = 0 :=
    le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
      (Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hLe p))
  have hμEq : ∀ p : P, μ p = I.expectedRev x y p := fun p ↦
    (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun p' _ ↦ sub_nonneg.mpr (hLe p')).mp hSub0 p (Finset.mem_univ p))).symm
  have hObjEq : I.rmpObj x μ = I.mpObj x y := by
    rw [rmpObj_apply, mpObj_apply]; exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ hμEq p)
  have hMpLe : I.mpObj x y ≤ I.optVal := by
    rw [← I.mpOptVal_eq_optVal hReg, mpOptVal_def]
    exact le_csSup I.bddAbove_mpFeasibleObjSet
      (I.mem_mpFeasibleObjSet_iff.mpr ⟨x, y, hFeas.isFirstStageFeasible, rfl⟩)
  have hOptValEq := (I.isRMPWithCutsOptimal_iff_eq_optVal.mp hOpt).2
  exact ⟨hμEq, hObjEq,
    le_antisymm hMpLe (hObjEq ▸ hOptValEq ▸ I.optVal_le_rmpWithCutsOptVal hReg C)⟩

/-- All-cuts convergence theorem: when all `∑_{p, d} 2^{|S_{pd}|}` optimality cuts have been added
to `RMP^k`, any optimal solution `(x^k, y^k, μ^k)` of `RMP^k` under `Regular` satisfies
`μ^k p = Q_p(x^k, y^k)` for all `p ∈ P`, `rmpObj x^k μ^k = mpObj x^k y^k`, and
`mpObj x^k y^k = optVal`. -/
theorem mu_eq_expectedRev_of_all_cuts_and_opt {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hOpt : I.IsRMPWithCutsOptimal Finset.univ x y μ) :
    (∀ p : P, μ p = I.expectedRev x y p) ∧
      I.rmpObj x μ = I.mpObj x y ∧ I.mpObj x y = I.optVal :=
  I.mu_eq_expectedRev_of_le_and_opt hReg hOpt
    (I.mu_le_expectedRev_of_all_cuts hReg.level_bijective (I.isRMPWithCutsOptimal_iff.mp hOpt).1)

/-- Set of optimality cuts saved during the product loop at iterate `(x, y, μ)`: one cut
`cutIndexOf x y p` for each product `p ∈ P` with `Q_p(x, y) < μ_p`. -/
noncomputable def savedCuts (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    Finset (CutIndex P D S) :=
  (@Finset.filter P (fun p ↦ I.expectedRev x y p < μ p)
    (Classical.decPred _) Finset.univ).map ⟨I.cutIndexOf x y, I.cutIndexOf_injective x y⟩
omit [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
lemma savedCuts_def (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.savedCuts x y μ = (@Finset.filter P (fun p ↦ I.expectedRev x y p < μ p)
      (Classical.decPred _) Finset.univ).map ⟨I.cutIndexOf x y, I.cutIndexOf_injective x y⟩ := by
  rfl
omit [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
@[simp, grind =] lemma mem_savedCuts_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    {c : CutIndex P D S} :
    c ∈ I.savedCuts x y μ ↔
      ∃ p : P, I.expectedRev x y p < μ p ∧ I.cutIndexOf x y p = c := by simp [savedCuts]
omit [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
/-- `cutIndexOf x y p` belongs to `savedCuts x y μ` iff `Q_p(x, y) < μ_p`. -/
theorem cutIndexOf_mem_savedCuts_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    {p : P} : I.cutIndexOf x y p ∈ I.savedCuts x y μ ↔ I.expectedRev x y p < μ p := by simp

omit [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
/-- No cuts are saved at `(x, y, μ)` iff `μ_p ≤ Q_p(x, y)` for every product `p ∈ P`. -/
theorem savedCuts_eq_empty_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.savedCuts x y μ = ∅ ↔ ∀ p : P, μ p ≤ I.expectedRev x y p := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h p ↦ le_of_not_gt fun hLt ↦ h (I.cutIndexOf x y p)
    (I.cutIndexOf_mem_savedCuts_iff.mpr hLt), fun h c hc ↦ ?_⟩
  obtain ⟨p, hLt, _⟩ := I.mem_savedCuts_iff.mp hc; exact not_lt_of_ge (h p) hLt
omit [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] in
/-- At least one cut is saved at `(x, y, μ)` iff some product `p` satisfies `Q_p(x, y) < μ_p`. -/
theorem savedCuts_nonempty_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    (I.savedCuts x y μ).Nonempty ↔ ∃ p : P, I.expectedRev x y p < μ p := by
  rw [Finset.nonempty_iff_ne_empty, Ne, I.savedCuts_eq_empty_iff]; push Not; rfl

/-- Every cut saved at an `RMP^k`-feasible iterate `(x, y, μ)` under `Regular` is strictly new
(`c ∉ C`) and therefore disjoint from the existing cut pool `C`. -/
theorem disjoint_savedCuts {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hFeas : I.IsRMPWithCutsFeasible C x y μ) :
    Disjoint C (I.savedCuts x y μ) := by
  refine Finset.disjoint_right.mpr fun c hcSaved hcC ↦ ?_
  obtain ⟨p, hOver, rfl⟩ := I.mem_savedCuts_iff.mp hcSaved
  have hCut := hFeas.cut_le hcC; rw [I.subsetCutRHS_cutIndexOf] at hCut
  exact I.not_satisfiesOptCut_self (hReg.level_bijective p) hFeas.isRMPFeasible hOver
    (I.satisfiesOptCut_iff.mpr hCut)

/-- Strict cut-pool growth: whenever `savedCuts x y μ` is nonempty at an `RMP^k`-feasible iterate
under `Regular`, adding the saved cuts strictly increases `C.card`. -/
theorem card_lt_card_union_savedCuts [DecidableEq (CutIndex P D S)]
    {C : Finset (CutIndex P D S)} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hFeas : I.IsRMPWithCutsFeasible C x y μ)
    (hNe : (I.savedCuts x y μ).Nonempty) :
    C.card < (C ∪ I.savedCuts x y μ).card := by
  rw [Finset.card_union_of_disjoint (I.disjoint_savedCuts hReg hFeas)]
  exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hNe)

/-- Exact global optimality on zero-cut stop: if `savedCuts x y μ = ∅` at an `RMP^k`-optimal
solution `(x, y, μ)` under `Regular`, then `μ = Q(x, y)`, `mpObj x y = optVal`, and `(x, y)` lifts
via `isFeasible_liftOfFirstStage` to a globally optimal solution of PP-DESUP. -/
theorem mpObj_eq_optVal_of_savedCuts_eq_empty {C : Finset (CutIndex P D S)}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hOpt : I.IsRMPWithCutsOptimal C x y μ) (hEmpty : I.savedCuts x y μ = ∅) :
    (∀ p : P, μ p = I.expectedRev x y p) ∧ I.mpObj x y = I.optVal ∧
      I.IsFeasible x y (I.deltaOfY y) (I.inventory x)
        (fun p d s ↦ I.optW p d s (I.inventory x p d s))
        (fun p d s ↦ I.optO p d s (I.inventory x p d s)) ∧
      I.obj x (I.deltaOfY y)
        (fun p d s ↦ I.optW p d s (I.inventory x p d s))
        (fun p d s ↦ I.optO p d s (I.inventory x p d s)) = I.optVal := by
  obtain ⟨hμEq, _, hMpOpt⟩ :=
    I.mu_eq_expectedRev_of_le_and_opt hReg hOpt (I.savedCuts_eq_empty_iff.mp hEmpty)
  have hFeas1 := (I.isRMPWithCutsOptimal_iff.mp hOpt).1.isFirstStageFeasible
  exact ⟨hμEq, hMpOpt, I.isFeasible_liftOfFirstStage hReg hFeas1,
    (I.obj_liftOfFirstStage_eq_mpObj x y).trans hMpOpt⟩

/-- Valid execution trace of the Benders-based method (BBM) parameterized by optimality tolerance
`ε`, time limit `τ`, and elapsed-time observations `elapsedTime`. -/
def IsBBMTrace [DecidableEq (CutIndex P D S)]
    (x : ℕ → P → F → ℝ) (y : ℕ → ∀ p f, L p f → ℝ) (μ : ℕ → P → ℝ)
    (C : ℕ → Finset (CutIndex P D S)) (vBest elapsedTime : ℕ → ℝ) (ε τ : ℝ)
    (stopped : ℕ → Prop) : Prop :=
  C 0 = ∅ ∧ vBest 0 = 0 ∧
  (∀ k : ℕ, I.IsRMPWithCutsOptimal (C k) (x k) (y k) (μ k)) ∧
  (∀ k : ℕ, vBest (k + 1) = if I.savedCuts (x k) (y k) (μ k) = ∅ then I.mpObj (x k) (y k)
    else max (vBest k) (I.mpObj (x k) (y k))) ∧
  (∀ k : ℕ, stopped k ↔ I.savedCuts (x k) (y k) (μ k) = ∅ ∨
    relativeOptimalityGap (I.rmpObj (x k) (μ k)) (max (vBest k) (I.mpObj (x k) (y k))) ≤ ε ∨
    τ < elapsedTime k) ∧
  (∀ k : ℕ, ¬ stopped k → C (k + 1) = C k ∪ I.savedCuts (x k) (y k) (μ k))
lemma isBBMTrace_def [DecidableEq (CutIndex P D S)]
    (x : ℕ → P → F → ℝ) (y : ℕ → ∀ p f, L p f → ℝ) (μ : ℕ → P → ℝ)
    (C : ℕ → Finset (CutIndex P D S)) (vBest elapsedTime : ℕ → ℝ) (ε τ : ℝ)
    (stopped : ℕ → Prop) :
    I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped =
      (C 0 = ∅ ∧ vBest 0 = 0 ∧
       (∀ k : ℕ, I.IsRMPWithCutsOptimal (C k) (x k) (y k) (μ k)) ∧
       (∀ k : ℕ, vBest (k + 1) = if I.savedCuts (x k) (y k) (μ k) = ∅ then I.mpObj (x k) (y k)
         else max (vBest k) (I.mpObj (x k) (y k))) ∧
       (∀ k : ℕ, stopped k ↔ I.savedCuts (x k) (y k) (μ k) = ∅ ∨
         relativeOptimalityGap (I.rmpObj (x k) (μ k))
           (max (vBest k) (I.mpObj (x k) (y k))) ≤ ε ∨ τ < elapsedTime k) ∧
       (∀ k : ℕ, ¬ stopped k → C (k + 1) = C k ∪ I.savedCuts (x k) (y k) (μ k))) := by rfl
@[simp, grind =] lemma isBBMTrace_iff [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} :
    I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped ↔
      C 0 = ∅ ∧ vBest 0 = 0 ∧
      (∀ k : ℕ, I.IsRMPWithCutsOptimal (C k) (x k) (y k) (μ k)) ∧
      (∀ k : ℕ, vBest (k + 1) = if I.savedCuts (x k) (y k) (μ k) = ∅ then I.mpObj (x k) (y k)
        else max (vBest k) (I.mpObj (x k) (y k))) ∧
      (∀ k : ℕ, stopped k ↔ I.savedCuts (x k) (y k) (μ k) = ∅ ∨
        relativeOptimalityGap (I.rmpObj (x k) (μ k))
          (max (vBest k) (I.mpObj (x k) (y k))) ≤ ε ∨ τ < elapsedTime k) ∧
      (∀ k : ℕ, ¬ stopped k → C (k + 1) = C k ∪ I.savedCuts (x k) (y k) (μ k)) := by rfl

/-- Under `Regular`, a valid `IsBBMTrace` exists for every choice of tolerance `ε`, time limit `τ`,
and elapsed-time sequence `elapsedTime`. -/
theorem exists_isBBMTrace [DecidableEq (CutIndex P D S)] (hReg : I.Regular)
    (elapsedTime : ℕ → ℝ) (ε τ : ℝ) :
    ∃ x y μ C vBest stopped, I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped := by
  classical
  let sol (C₀ : Finset (CutIndex P D S)) := I.exists_isRMPWithCutsOptimal hReg C₀
  let xOf (C₀) := (sol C₀).choose; let yOf (C₀) := (sol C₀).choose_spec.choose
  let μOf (C₀) := (sol C₀).choose_spec.choose_spec.choose
  let step (k : ℕ) (st : Finset (CutIndex P D S) × ℝ) : Finset (CutIndex P D S) × ℝ :=
    let xk := xOf st.1; let yk := yOf st.1; let μk := μOf st.1
    let sv := I.savedCuts xk yk μk
    let vNext := if sv = ∅ then I.mpObj xk yk else max st.2 (I.mpObj xk yk)
    let stopK := sv = ∅ ∨
      relativeOptimalityGap (I.rmpObj xk μk) (max st.2 (I.mpObj xk yk)) ≤ ε ∨ τ < elapsedTime k
    (if stopK then st.1 else st.1 ∪ sv, vNext)
  let stSeq : ℕ → Finset (CutIndex P D S) × ℝ := fun k ↦ Nat.rec (∅, 0) step k
  let C (k : ℕ) := (stSeq k).1; let vBest (k : ℕ) := (stSeq k).2
  let x (k : ℕ) := xOf (C k); let y (k : ℕ) := yOf (C k); let μ (k : ℕ) := μOf (C k)
  refine ⟨x, y, μ, C, vBest, fun k ↦ I.savedCuts (x k) (y k) (μ k) = ∅ ∨
    relativeOptimalityGap (I.rmpObj (x k) (μ k)) (max (vBest k) (I.mpObj (x k) (y k))) ≤ ε ∨
    τ < elapsedTime k, rfl, rfl, fun k ↦ (sol (C k)).choose_spec.choose_spec.choose_spec,
    fun _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ hNot ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hNot h)⟩

/-- Along any `IsBBMTrace` under `Regular`, `0 ≤ vBest k ≤ I.optVal` and
`vBest (k + 1) = max (vBest k) (I.mpObj (x k) (y k))` for all `k`. -/
theorem vBest_bounds_and_succ_eq_max [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) :
    (∀ k : ℕ, 0 ≤ vBest k ∧ vBest k ≤ I.optVal) ∧
      (∀ k : ℕ, vBest (k + 1) = max (vBest k) (I.mpObj (x k) (y k))) := by
  obtain ⟨_, hv0, hOpt, hvSucc, _, _⟩ := I.isBBMTrace_iff.mp hTrace
  have hMpLe (k : ℕ) : I.mpObj (x k) (y k) ≤ I.optVal := by
    rw [← I.mpOptVal_eq_optVal hReg, mpOptVal_def]
    exact le_csSup I.bddAbove_mpFeasibleObjSet (I.mem_mpFeasibleObjSet_iff.mpr
      ⟨x k, y k, (I.isRMPWithCutsOptimal_iff.mp (hOpt k)).1.isFirstStageFeasible, rfl⟩)
  have hBnd : ∀ k : ℕ, 0 ≤ vBest k ∧ vBest k ≤ I.optVal := fun k ↦ by
    induction k with
    | zero => exact ⟨hv0 ▸ le_rfl, hv0 ▸ zero_le_optVal hReg⟩
    | succ k ih =>
      rw [hvSucc k]; split_ifs with hEmpty
      · have hEq := (I.mpObj_eq_optVal_of_savedCuts_eq_empty hReg (hOpt k) hEmpty).2.1
        exact ⟨hEq ▸ zero_le_optVal hReg, hEq ▸ le_rfl⟩
      · exact ⟨le_trans ih.1 (le_max_left _ _), max_le ih.2 (hMpLe k)⟩
  refine ⟨hBnd, fun k ↦ ?_⟩
  rw [hvSucc k]; split_ifs with hEmpty
  · have hEq := (I.mpObj_eq_optVal_of_savedCuts_eq_empty hReg (hOpt k) hEmpty).2.1
    exact (max_eq_right (hEq ▸ (hBnd k).2)).symm
  · rfl

/-- Monotonicity of incumbent objective values `vBest` along any `IsBBMTrace` under `Regular`. -/
theorem vBest_mono [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) : Monotone vBest :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [(I.vBest_bounds_and_succ_eq_max hReg hTrace).2 k]; exact le_max_left _ _
/-- Zero-cut termination along an `IsBBMTrace` achieves `vBest (k + 1) = I.optVal` and
`I.mpObj (x k) (y k) = I.optVal`. -/
theorem vBest_eq_optVal_of_savedCuts_eq_empty [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) {k : ℕ}
    (hEmpty : I.savedCuts (x k) (y k) (μ k) = ∅) :
    vBest (k + 1) = I.optVal ∧ I.mpObj (x k) (y k) = I.optVal := by
  obtain ⟨_, _, hOpt, hvSucc, _, _⟩ := I.isBBMTrace_iff.mp hTrace
  have hMp := (I.mpObj_eq_optVal_of_savedCuts_eq_empty hReg (hOpt k) hEmpty).2.1
  rw [hvSucc k, ite_eq_left_iff.mpr fun h ↦ False.elim (h hEmpty)]; exact ⟨hMp, hMp⟩

/-- Unconditional finite termination of the Benders-based method: for EVERY tolerance `ε : ℝ`,
time limit `τ : ℝ`, and elapsed-time sequence `elapsedTime : ℕ → ℝ` (including `ε = 0` and
unbounded time limit), any `IsBBMTrace` under `Regular` stops at some iteration
`k ≤ ∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`. -/
theorem bbm_terminates_in_bounded_iters [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) :
    ∃ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d), stopped k := by
  obtain ⟨_, _, hOpt, _, hStop, hCSucc⟩ := I.isBBMTrace_iff.mp hTrace
  let N := ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d)
  by_contra hNever; push Not at hNever
  have hCardGe : ∀ k ≤ N + 1, k ≤ (C k).card := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hNotStop : ¬ stopped k := hNever k (Nat.le_of_succ_le_succ hk)
      have hNotEmpty : I.savedCuts (x k) (y k) (μ k) ≠ ∅ :=
        fun hE ↦ hNotStop ((hStop k).mpr (Or.inl hE))
      have hGrow := I.card_lt_card_union_savedCuts hReg
        (I.isRMPWithCutsOptimal_iff.mp (hOpt k)).1 (Finset.nonempty_iff_ne_empty.mpr hNotEmpty)
      rw [← hCSucc k hNotStop] at hGrow
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) hGrow)
  have hLeUniv : (C (N + 1)).card ≤ N :=
    (Finset.card_le_univ (C (N + 1))).trans_eq (card_cutIndex (P := P) (D := D) (S := S))
  exact Nat.not_succ_le_self N (le_trans (hCardGe (N + 1) le_rfl) hLeUniv)

/-- If neither the relative-gap criterion nor the time limit triggers on `0, …, N`, then BBM
achieves `savedCuts (x k) (y k) (μ k) = ∅` and `vBest (k + 1) = I.optVal` at some iteration
`k ≤ ∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`. -/
theorem bbm_savedCuts_eq_empty_in_bounded_iters [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped)
    (hNoGap : ∀ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d),
      ¬ relativeOptimalityGap (I.rmpObj (x k) (μ k)) (max (vBest k) (I.mpObj (x k) (y k))) ≤ ε)
    (hNoTimeout : ∀ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d), elapsedTime k ≤ τ) :
    ∃ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d),
      stopped k ∧ I.savedCuts (x k) (y k) (μ k) = ∅ ∧ vBest (k + 1) = I.optVal := by
  obtain ⟨k, hk, hStopK⟩ := I.bbm_terminates_in_bounded_iters hReg hTrace
  rcases ((I.isBBMTrace_iff.mp hTrace).2.2.2.2.1 k).mp hStopK with hEmpty | hGap | hTime
  · exact ⟨k, hk, hStopK, hEmpty, (I.vBest_eq_optVal_of_savedCuts_eq_empty hReg hTrace hEmpty).1⟩
  · exact False.elim (hNoGap k hk hGap)
  · exact False.elim (not_lt_of_ge (hNoTimeout k hk) hTime)

/-- Relative-gap `ε`-optimality guarantee along any `IsBBMTrace` under `Regular`: at every iterate
`k`, `0 ≤ vBest (k + 1) ≤ I.optVal`, and whenever `0 < rmpObj (x k) (μ k)` and
`relativeOptimalityGap (rmpObj (x k) (μ k)) (vBest (k + 1)) ≤ ε`, both
`(1 - ε) * optVal ≤ vBest (k + 1)` and `optVal - vBest (k + 1) ≤ ε * rmpObj (x k) (μ k)` hold. -/
theorem eps_optimal_of_gap_stop [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) (k : ℕ) :
    (0 ≤ vBest (k + 1) ∧ vBest (k + 1) ≤ I.optVal) ∧
      (0 < I.rmpObj (x k) (μ k) →
        relativeOptimalityGap (I.rmpObj (x k) (μ k)) (vBest (k + 1)) ≤ ε →
        (1 - ε) * I.optVal ≤ vBest (k + 1) ∧
          I.optVal - vBest (k + 1) ≤ ε * I.rmpObj (x k) (μ k)) := by
  have hBnd := (I.vBest_bounds_and_succ_eq_max hReg hTrace).1 (k + 1)
  refine ⟨hBnd, fun hPos hGap ↦ ?_⟩
  have hRmpEq := (I.isRMPWithCutsOptimal_iff_eq_optVal.mp ((I.isBBMTrace_iff.mp hTrace).2.2.1 k)).2
  have hOptLeRmp : I.optVal ≤ I.rmpObj (x k) (μ k) :=
    hRmpEq ▸ I.optVal_le_rmpWithCutsOptVal hReg (C k)
  have hOneSub : (1 - ε) * I.rmpObj (x k) (μ k) ≤ vBest (k + 1) :=
    (relativeOptimalityGap_le_iff hPos).mp hGap
  refine ⟨?_, by linarith⟩
  rcases le_or_gt ε 1 with hε | hε
  · exact le_trans (mul_le_mul_of_nonneg_left hOptLeRmp (sub_nonneg.mpr hε)) hOneSub
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hε))
      (zero_le_optVal hReg)) hBnd.1

/-- Zero-tolerance exactness in bounded iterations: whenever `ε ≤ 0` and the time limit `τ` is not
exceeded on `0, …, ∑_{p, d} 2^{|S_{pd}|}`, BBM terminates at some `k ≤ ∑_{p, d} 2^{|S_{pd}|}` with
exact global optimal value `vBest (k + 1) = I.optVal`. -/
theorem bbm_exact_optVal_of_nonpos_tol [DecidableEq (CutIndex P D S)]
    {x : ℕ → P → F → ℝ} {y : ℕ → ∀ p f, L p f → ℝ} {μ : ℕ → P → ℝ}
    {C : ℕ → Finset (CutIndex P D S)} {vBest elapsedTime : ℕ → ℝ} {ε τ : ℝ}
    {stopped : ℕ → Prop} (hReg : I.Regular)
    (hTrace : I.IsBBMTrace x y μ C vBest elapsedTime ε τ stopped) (hε : ε ≤ 0)
    (hNoTimeout : ∀ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d), elapsedTime k ≤ τ) :
    ∃ k ≤ ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d),
      stopped k ∧ vBest (k + 1) = I.optVal := by
  obtain ⟨k, hk, hStopK⟩ := I.bbm_terminates_in_bounded_iters hReg hTrace
  refine ⟨k, hk, hStopK, ?_⟩
  rcases ((I.isBBMTrace_iff.mp hTrace).2.2.2.2.1 k).mp hStopK with hEmpty | hGap | hTime
  · exact (I.vBest_eq_optVal_of_savedCuts_eq_empty hReg hTrace hEmpty).1
  · obtain ⟨hBnd, hEpsOpt⟩ := I.eps_optimal_of_gap_stop hReg hTrace k
    have hRmpEq :=
      (I.isRMPWithCutsOptimal_iff_eq_optVal.mp ((I.isBBMTrace_iff.mp hTrace).2.2.1 k)).2
    have hOptLeRmp : I.optVal ≤ I.rmpObj (x k) (μ k) :=
      hRmpEq ▸ I.optVal_le_rmpWithCutsOptVal hReg (C k)
    rcases eq_or_lt_of_le (le_trans (zero_le_optVal hReg) hOptLeRmp) with hZero | hPos
    · linarith [hBnd.1, hBnd.2, hOptLeRmp, hZero]
    · rw [← (I.vBest_bounds_and_succ_eq_max hReg hTrace).2 k] at hGap
      linarith [hBnd.2, (hEpsOpt hPos hGap).2,
        mul_nonpos_of_nonpos_of_nonneg hε (le_of_lt hPos)]
  · exact False.elim (not_lt_of_ge (hNoTimeout k hk) hTime)

end ConvergenceTheory

end PPDesup

section Fig1ConvergenceCheck

/-- Concrete non-vacuity check on `fig1Example` verifying `RMP^0` feasibility, nonempty
`savedCuts`, strict cut-pool growth, all-cuts optimal-value exactness, and zero-tolerance BBM
termination in at most `16` iterations at exact `fig1Example.optVal`. -/
theorem fig1Example_bbm_convergence :
    let xBar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 15
    let μBar : Fin 1 → ℝ := fun _ ↦ 3000
    fig1Example.IsRMPWithCutsFeasible ∅ xBar fig1HighY μBar ∧
    (fig1Example.savedCuts xBar fig1HighY μBar).Nonempty ∧
    (∅ : Finset (PPDesup.CutIndex (Fin 1) (fun _ ↦ Fin 2 × Fin 2) (fun _ _ ↦ Fin 2))).card <
      (∅ ∪ fig1Example.savedCuts xBar fig1HighY μBar).card ∧
    fig1Example.rmpWithCutsOptVal Finset.univ = fig1Example.optVal ∧
    ∃ x y μ C vBest stopped,
      fig1Example.IsBBMTrace x y μ C vBest (fun _ ↦ 0) 0 1 stopped ∧
      ∃ k ≤ 16, stopped k ∧ vBest (k + 1) = fig1Example.optVal := by
  intro xBar μBar
  have hFeas1 := isFirstStageFeasible_fig1HighY (c := 15) (by norm_num) (by norm_num)
  have hRevBnd : (3000 : ℝ) ≤ fig1Example.revBound 0 := by
    have hDist : (3000 : ℝ) ≤ fig1Example.distRevBound 0 (1, 1) := by
      rw [fig1Example.distRevBound_apply, Fin.sum_univ_two]
      simp only [PPDesup.maxInventory_apply, Fin.sum_univ_two, fig1Example_prob, fig1Example_price,
        fig1Example_discountPrice, fig1Example_demand, fig1Example_yield, fig1Example_cap,
        fig1Example_upper, fig1Example_levelOf]
      norm_num
    exact le_trans hDist (fig1Example.distRevBound_le_revBound 0 (1, 1))
  have hRmp0 : fig1Example.IsRMPWithCutsFeasible ∅ xBar fig1HighY μBar := by
    rw [fig1Example.isRMPWithCutsFeasible_empty_iff, fig1Example.isBoundedRMPFeasible_iff,
      fig1Example.isRMPFeasible_iff]
    exact ⟨⟨hFeas1, fun _ ↦ by norm_num [μBar]⟩, fun p ↦ by fin_cases p; simpa [μBar] using hRevBnd⟩
  have hOver : fig1Example.expectedRev xBar fig1HighY 0 < μBar 0 := by
    rw [fig1Example.expectedRev_apply, activeDist_fig1HighY, fig1Example.distExpectedRev_apply,
      Fin.sum_univ_two]
    simp only [PPDesup.scenarioRev_apply, PPDesup.inventory_apply, Fin.sum_univ_two,
      fig1Example_prob, fig1Example_demand, fig1Example_yield, fig1Example_price,
      fig1Example_discountPrice, xBar, μBar]
    norm_num
  have hSavedNe : (fig1Example.savedCuts xBar fig1HighY μBar).Nonempty :=
    fig1Example.savedCuts_nonempty_iff.mpr ⟨0, hOver⟩
  obtain ⟨x, y, μ, C, vBest, stopped, hTrace⟩ :=
    fig1Example.exists_isBBMTrace regular_fig1Example (fun _ ↦ 0) 0 1
  obtain ⟨k, hk, hStop, hvEq⟩ :=
    fig1Example.bbm_exact_optVal_of_nonpos_tol regular_fig1Example hTrace le_rfl
      (fun _ _ ↦ by norm_num)
  have hk16 : k ≤ 16 := by simpa using hk
  exact ⟨hRmp0, hSavedNe,
    fig1Example.card_lt_card_union_savedCuts regular_fig1Example hRmp0 hSavedNe,
    fig1Example.rmpWithCutsOptVal_univ_eq_optVal regular_fig1Example,
    x, y, μ, C, vBest, stopped, hTrace, k, hk16, hStop, hvEq⟩

end Fig1ConvergenceCheck

end Papers.arxiv_2506_23780
