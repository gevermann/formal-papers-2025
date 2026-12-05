module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Troppens, Mathieu Besançon, St.
   Elmo Wilken, Sebastian Pokutta, "Mixed-Integer Optimization for Loopless Flux Distributions
   in Metabolic Networks", arXiv:2502.00807, https://arxiv.org/abs/2502.00807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.IntegerLShaped
public import Papers.arxiv_2502_00807.LooplessFBA
public import Papers.arxiv_2502_00807.MISDuality
public import Papers.arxiv_2502_00807.Reformulations

import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact

/-!
# Combinatorial Benders' Master Formulations, Decomposition, and Valid Cuts

This module formalizes under standard Lean axioms the master problem formulations, exact
`(MP) + (SP)` decomposition, no-good and minimal-infeasible-subsystem (MIS) cuts, and cut-augmented
master problem from Troppens, Besançon, Wilken, and Pokutta, *Mixed-Integer Optimization for
Loopless Flux Distributions in Metabolic Networks* (`arXiv:2502.00807`); multi-cut selection,
total well-founded solver termination, enzyme-constrained `ll-FBA`, and benchmark traces live in
`Papers.arxiv_2502_00807.CombinatorialBendersSolver`:

1. **Master Problem Formulations**: indicator (`IsMasterIndicatorFeasible`), Big-$M$
   (`IsMasterBigMFeasible`), and combined (`IsMasterCombinedFeasible`) master problems,
   unconditional Big-$M$-to-indicator soundness, equivalence of all three formulations whenever
   `fluxBoundBigM l u ≤ bigM`, and equality of the uncut master projection with `fbaFeasibleSet`.
2. **Exact `(MP) + (SP)` Decomposition of `ll-FBA`**: equivalence with `IsIndicatorFeasible`,
   equality of the decomposed flux projection with `looplessFluxSet` (including for Big-$M$ and
   combined master problems at `bigM = fluxBoundBigM l u`), and `bypassExampleS` verification.
3. **No-Good Cuts and Combinatorial Benders' Cuts**: `cbCutLHS` and `noGoodCutLHS`, agreement with
   `Optimization.binaryHammingDist`, binary exclusion characterization, soundness under
   `IsInfeasibleSubsystem`, subset dominance on `[0, 1]^k`, and exact hypercube exclusion count
   `2 ^ (Fintype.card k - C.card)` with a proper-subset MIS witness.
4. **Cut-Augmented Master Problem**: `IsCutMasterFeasible`, `IsCutMasterBigMFeasible`, compactness
   of `cutMasterFluxSet`, optimal existence on nonempty cut pools, soundness relaxation,
   infeasibility certificates, and termination optimality.

## Main declarations

- `Papers.arxiv_2502_00807.IsMasterIndicatorFeasible`,
  `Papers.arxiv_2502_00807.IsMasterBigMFeasible`,
  `Papers.arxiv_2502_00807.IsMasterCombinedFeasible`,
  `Papers.arxiv_2502_00807.isMasterBigMFeasible_iff_isMasterIndicatorFeasible`,
  `Papers.arxiv_2502_00807.masterIndicatorFluxSet_eq_fbaFeasibleSet`.
- `Papers.arxiv_2502_00807.decomposedMasterIndicatorFluxSet_eq_looplessFluxSet`,
  `Papers.arxiv_2502_00807.decomposedMasterBigMFluxSet_eq_looplessFluxSet`,
  `Papers.arxiv_2502_00807.bypassExampleFlux_mem_decomposedMasterBigMFluxSet_fluxBoundBigM`.
- `Papers.arxiv_2502_00807.cbCutLHS`, `Papers.arxiv_2502_00807.noGoodCutLHS`,
  `Papers.arxiv_2502_00807.one_le_cbCutLHS_of_isSubproblemFeasible`,
  `Papers.arxiv_2502_00807.cbCutLHS_mono_subset`,
  `Papers.arxiv_2502_00807.ncard_excluded_binary_cbCut`.
- `Papers.arxiv_2502_00807.IsCutMasterFeasible`, `Papers.arxiv_2502_00807.cutMasterFluxSet`,
  `Papers.arxiv_2502_00807.exists_isCutMasterOptimal_of_nonempty`,
  `Papers.arxiv_2502_00807.looplessFluxSet_subset_cutMasterFluxSet`,
  `Papers.arxiv_2502_00807.isLooplessOptimal_of_isCutMasterOptimal_of_isSubproblemFeasible`.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, Section 3.2 lines 345–437 and Section 4.2 lines 498–550):

- `\label{(MP)}` and Section 4.2 master formulations (lines 347–354, 500–505, 606):
  `IsMasterIndicatorFeasible`, `IsMasterBigMFeasible`, `IsMasterCombinedFeasible`,
  `isMasterBigMFeasible_iff_isMasterIndicatorFeasible`, `masterIndicatorFluxSet_eq_fbaFeasibleSet`.
- `\label{(MP)}` + `\label{(SP)}` decomposition (lines 346–363):
  `isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible`,
  `decomposedMasterIndicatorFluxSet_eq_looplessFluxSet`,
  `decomposedMasterBigMFluxSet_eq_looplessFluxSet`,
  `bypassExampleFlux_mem_decomposedMasterBigMFluxSet_fluxBoundBigM`.
- `\label{noGoodCut}` and Combinatorial Benders' cuts (lines 366–382, 511–514): `cbCutLHS`,
  `noGoodCutLHS`, `cbCutHalfspace`, `one_le_cbCutLHS_iff_exists_ne`,
  `one_le_cbCutLHS_of_isSubproblemFeasible`, `cbCutLHS_mono_subset`, `ncard_excluded_binary_cbCut`.
- `\label{alg:CB}` master relaxation and termination conditions (lines 383–415):
  `IsCutMasterFeasible`, `cutMasterFluxSet`, `exists_isCutMasterOptimal_of_nonempty`,
  `looplessFluxSet_subset_cutMasterFluxSet`,
  `isLooplessOptimal_of_isCutMasterOptimal_of_isSubproblemFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Master Problem Formulations -/

section MasterProblemFormulations

variable {m n k : Type*} [Fintype n]

/-- Feasibility of `(v, a)` in the indicator master problem: `v` is FBA-feasible, `a : k → ℝ` is
binary, `a i = 1 → 0 ≤ v (ι i)`, and `a i = 0 → v (ι i) ≤ 0`. -/
def IsMasterIndicatorFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u v : n → ℝ) (a : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
    (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0)
lemma isMasterIndicatorFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u v : n → ℝ) (a : k → ℝ) :
    IsMasterIndicatorFeasible S ι l u v a =
      (IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0)) := rfl
@[simp, grind =] lemma isMasterIndicatorFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u v : n → ℝ} {a : k → ℝ} :
    IsMasterIndicatorFeasible S ι l u v a ↔
      IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0) := Iff.rfl

/-- Joint feasible set `{(v, a) | IsMasterIndicatorFeasible S ι l u v a}`. -/
def masterIndicatorSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) : Set ((n → ℝ) × (k → ℝ)) :=
  {va | IsMasterIndicatorFeasible S ι l u va.1 va.2}
lemma masterIndicatorSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    masterIndicatorSet S ι l u = {va | IsMasterIndicatorFeasible S ι l u va.1 va.2} := rfl
@[simp, grind =] lemma mem_masterIndicatorSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {va : (n → ℝ) × (k → ℝ)} :
    va ∈ masterIndicatorSet S ι l u ↔ IsMasterIndicatorFeasible S ι l u va.1 va.2 := Iff.rfl
/-- Flux-space projection `{v | ∃ a, IsMasterIndicatorFeasible S ι l u v a}`. -/
def masterIndicatorFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) : Set (n → ℝ) :=
  {v | ∃ a : k → ℝ, IsMasterIndicatorFeasible S ι l u v a}
lemma masterIndicatorFluxSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    masterIndicatorFluxSet S ι l u = {v | ∃ a : k → ℝ, IsMasterIndicatorFeasible S ι l u v a} := rfl
@[simp, grind =] lemma mem_masterIndicatorFluxSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u v : n → ℝ} :
    v ∈ masterIndicatorFluxSet S ι l u ↔ ∃ a : k → ℝ, IsMasterIndicatorFeasible S ι l u v a :=
  Iff.rfl
/-- Optimality of `(v, a)` for the indicator master problem maximizing `c ⬝ᵥ va.1`. -/
def IsMasterIndicatorOptimal (S : Matrix m n ℝ) (ι : k ↪ n) (l u c v : n → ℝ) (a : k → ℝ) : Prop :=
  IsMasterIndicatorFeasible S ι l u v a ∧
    IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (masterIndicatorSet S ι l u) (v, a)
lemma isMasterIndicatorOptimal_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u c v : n → ℝ) (a : k → ℝ) :
    IsMasterIndicatorOptimal S ι l u c v a =
      (IsMasterIndicatorFeasible S ι l u v a ∧
        IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (masterIndicatorSet S ι l u) (v, a)) := rfl
@[simp, grind =] lemma isMasterIndicatorOptimal_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c v : n → ℝ} {a : k → ℝ} :
    IsMasterIndicatorOptimal S ι l u c v a ↔
      IsMasterIndicatorFeasible S ι l u v a ∧
        ∀ w a', IsMasterIndicatorFeasible S ι l u w a' → c ⬝ᵥ w ≤ c ⬝ᵥ v := by
  rw [isMasterIndicatorOptimal_def, isMaxOn_iff]; exact and_congr_right fun _ ↦ Prod.forall

/-- Feasibility of `(v, a)` in the Big-$M$ master problem with `-bigM * (1 - a i) ≤ v (ι i)` and
`v (ι i) ≤ bigM * a i`. -/
def IsMasterBigMFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
    ∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i
lemma isMasterBigMFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) :
    IsMasterBigMFeasible S ι l u bigM v a =
      (IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        ∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i) := rfl
@[simp, grind =] lemma isMasterBigMFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterBigMFeasible S ι l u bigM v a ↔
      IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        ∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i := Iff.rfl
/-- Joint feasible set `{(v, a) | IsMasterBigMFeasible S ι l u bigM v a}`. -/
def masterBigMSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    Set ((n → ℝ) × (k → ℝ)) := {va | IsMasterBigMFeasible S ι l u bigM va.1 va.2}
lemma masterBigMSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    masterBigMSet S ι l u bigM = {va | IsMasterBigMFeasible S ι l u bigM va.1 va.2} := rfl
@[simp, grind =] lemma mem_masterBigMSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {va : (n → ℝ) × (k → ℝ)} :
    va ∈ masterBigMSet S ι l u bigM ↔ IsMasterBigMFeasible S ι l u bigM va.1 va.2 := Iff.rfl
/-- Flux-space projection `{v | ∃ a, IsMasterBigMFeasible S ι l u bigM v a}`. -/
def masterBigMFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) : Set (n → ℝ) :=
  {v | ∃ a : k → ℝ, IsMasterBigMFeasible S ι l u bigM v a}
lemma masterBigMFluxSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    masterBigMFluxSet S ι l u bigM = {v | ∃ a : k → ℝ, IsMasterBigMFeasible S ι l u bigM v a} := rfl
@[simp, grind =] lemma mem_masterBigMFluxSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} :
    v ∈ masterBigMFluxSet S ι l u bigM ↔ ∃ a : k → ℝ, IsMasterBigMFeasible S ι l u bigM v a :=
  Iff.rfl
/-- Optimality of `(v, a)` for the Big-$M$ master problem maximizing `c ⬝ᵥ va.1`. -/
def IsMasterBigMOptimal (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsMasterBigMFeasible S ι l u bigM v a ∧
    IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (masterBigMSet S ι l u bigM) (v, a)
lemma isMasterBigMOptimal_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) :
    IsMasterBigMOptimal S ι l u c bigM v a =
      (IsMasterBigMFeasible S ι l u bigM v a ∧
        IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (masterBigMSet S ι l u bigM) (v, a)) := rfl
@[simp, grind =] lemma isMasterBigMOptimal_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterBigMOptimal S ι l u c bigM v a ↔
      IsMasterBigMFeasible S ι l u bigM v a ∧
        ∀ w a', IsMasterBigMFeasible S ι l u bigM w a' → c ⬝ᵥ w ≤ c ⬝ᵥ v := by
  rw [isMasterBigMOptimal_def, isMaxOn_iff]; exact and_congr_right fun _ ↦ Prod.forall

/-- Feasibility of `(v, a)` in the combined indicator + Big-$M$ master problem. -/
def IsMasterCombinedFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
    (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
    (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i)
lemma isMasterCombinedFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) :
    IsMasterCombinedFeasible S ι l u bigM v a =
      (IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
        (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i)) := rfl
@[simp, grind =] lemma isMasterCombinedFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedFeasible S ι l u bigM v a ↔
      IsFBAFeasible S l u v ∧ Optimization.IsBinaryVec a ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
        (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i) := Iff.rfl
/-- Joint feasible set `{(v, a) | IsMasterCombinedFeasible S ι l u bigM v a}`. -/
def masterCombinedSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    Set ((n → ℝ) × (k → ℝ)) := {va | IsMasterCombinedFeasible S ι l u bigM va.1 va.2}
lemma masterCombinedSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    masterCombinedSet S ι l u bigM = {va | IsMasterCombinedFeasible S ι l u bigM va.1 va.2} := rfl
@[simp, grind =] lemma mem_masterCombinedSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {va : (n → ℝ) × (k → ℝ)} :
    va ∈ masterCombinedSet S ι l u bigM ↔ IsMasterCombinedFeasible S ι l u bigM va.1 va.2 :=
  Iff.rfl
/-- Flux-space projection `{v | ∃ a, IsMasterCombinedFeasible S ι l u bigM v a}`. -/
def masterCombinedFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) : Set (n → ℝ) :=
  {v | ∃ a : k → ℝ, IsMasterCombinedFeasible S ι l u bigM v a}
lemma masterCombinedFluxSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ) :
    masterCombinedFluxSet S ι l u bigM =
      {v | ∃ a : k → ℝ, IsMasterCombinedFeasible S ι l u bigM v a} := rfl
@[simp, grind =] lemma mem_masterCombinedFluxSet_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} :
    v ∈ masterCombinedFluxSet S ι l u bigM ↔
      ∃ a : k → ℝ, IsMasterCombinedFeasible S ι l u bigM v a := Iff.rfl
/-- Optimality of `(v, a)` for the combined master problem maximizing `c ⬝ᵥ va.1`. -/
def IsMasterCombinedOptimal (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsMasterCombinedFeasible S ι l u bigM v a ∧
    IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (masterCombinedSet S ι l u bigM) (v, a)
lemma isMasterCombinedOptimal_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ) (bigM : ℝ)
    (v : n → ℝ) (a : k → ℝ) :
    IsMasterCombinedOptimal S ι l u c bigM v a =
      (IsMasterCombinedFeasible S ι l u bigM v a ∧
        IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1)
          (masterCombinedSet S ι l u bigM) (v, a)) := rfl
@[simp, grind =] lemma isMasterCombinedOptimal_iff {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedOptimal S ι l u c bigM v a ↔
      IsMasterCombinedFeasible S ι l u bigM v a ∧
        ∀ w a', IsMasterCombinedFeasible S ι l u bigM w a' → c ⬝ᵥ w ≤ c ⬝ᵥ v := by
  rw [isMasterCombinedOptimal_def, isMaxOn_iff]; exact and_congr_right fun _ ↦ Prod.forall

/-- Unconditional soundness: Big-$M$ master feasibility implies indicator master feasibility. -/
theorem IsMasterBigMFeasible.isMasterIndicatorFeasible {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} (h : IsMasterBigMFeasible S ι l u bigM v a) :
    IsMasterIndicatorFeasible S ι l u v a := by
  rcases isMasterBigMFeasible_iff.mp h with ⟨hfba, hbin, hv⟩
  refine isMasterIndicatorFeasible_iff.mpr ⟨hfba, hbin, fun i ha1 ↦ ?_, fun i ha0 ↦ ?_⟩
  · have hvi := (hv i).1; rw [ha1] at hvi; linarith
  · have hvi := (hv i).2; rw [ha0] at hvi; linarith

/-- Unconditional equivalence of combined and Big-$M$ master feasibility for all `bigM : ℝ`. -/
theorem isMasterCombinedFeasible_iff_isMasterBigMFeasible {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedFeasible S ι l u bigM v a ↔ IsMasterBigMFeasible S ι l u bigM v a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isMasterCombinedFeasible_iff.mp h with ⟨hfba, hbin, _, _, hv⟩
    exact isMasterBigMFeasible_iff.mpr ⟨hfba, hbin, hv⟩
  · rcases isMasterIndicatorFeasible_iff.mp h.isMasterIndicatorFeasible with ⟨hfba, hbin, hv1, hv0⟩
    exact isMasterCombinedFeasible_iff.mpr
      ⟨hfba, hbin, hv1, hv0, (isMasterBigMFeasible_iff.mp h).2.2⟩
/-- Unconditional equality of `masterCombinedSet` and `masterBigMSet` for all `bigM : ℝ`. -/
theorem masterCombinedSet_eq_masterBigMSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (bigM : ℝ) : masterCombinedSet S ι l u bigM = masterBigMSet S ι l u bigM := by
  ext va; exact isMasterCombinedFeasible_iff_isMasterBigMFeasible
/-- Unconditional equality of `masterCombinedFluxSet` and `masterBigMFluxSet` for all `bigM : ℝ`. -/
theorem masterCombinedFluxSet_eq_masterBigMFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (bigM : ℝ) : masterCombinedFluxSet S ι l u bigM = masterBigMFluxSet S ι l u bigM := by
  ext v; exact exists_congr fun _ ↦ isMasterCombinedFeasible_iff_isMasterBigMFeasible
/-- Unconditional equivalence of `IsMasterCombinedOptimal` and `IsMasterBigMOptimal`. -/
theorem isMasterCombinedOptimal_iff_isMasterBigMOptimal {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c : n → ℝ} {bigM : ℝ} {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedOptimal S ι l u c bigM v a ↔ IsMasterBigMOptimal S ι l u c bigM v a := by
  rw [isMasterCombinedOptimal_def, isMasterBigMOptimal_def, masterCombinedSet_eq_masterBigMSet,
    isMasterCombinedFeasible_iff_isMasterBigMFeasible]

/-- **Exact equivalence of Big-$M$ and indicator master problems** when
`fluxBoundBigM l u ≤ bigM`. -/
theorem isMasterBigMFeasible_iff_isMasterIndicatorFeasible {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) {v : n → ℝ} {a : k → ℝ} :
    IsMasterBigMFeasible S ι l u bigM v a ↔ IsMasterIndicatorFeasible S ι l u v a := by
  refine ⟨IsMasterBigMFeasible.isMasterIndicatorFeasible, fun h ↦ ?_⟩
  rcases isMasterIndicatorFeasible_iff.mp h with ⟨hfba, hbin, hv1, hv0⟩
  refine isMasterBigMFeasible_iff.mpr ⟨hfba, hbin, fun i ↦ ?_⟩
  rcases abs_le.mp ((abs_le_fluxBoundBigM_of_isFBAFeasible hfba (ι i)).trans hM) with ⟨hlo, hhi⟩
  rcases (Optimization.isBinary_iff (a i)).mp (Optimization.isBinaryVec_iff.mp hbin i) with
    ha0 | ha1
  · rw [ha0]; exact ⟨by linarith, by linarith [hv0 i ha0]⟩
  · rw [ha1]; exact ⟨by linarith [hv1 i ha1], by linarith⟩
/-- Equivalence of combined and indicator master feasibility when `fluxBoundBigM l u ≤ bigM`. -/
theorem isMasterCombinedFeasible_iff_isMasterIndicatorFeasible {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedFeasible S ι l u bigM v a ↔ IsMasterIndicatorFeasible S ι l u v a :=
  isMasterCombinedFeasible_iff_isMasterBigMFeasible.trans
    (isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM)
/-- Whenever `fluxBoundBigM l u ≤ bigM`, `masterBigMSet` equals `masterIndicatorSet`. -/
theorem masterBigMSet_eq_masterIndicatorSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) :
    masterBigMSet S ι l u bigM = masterIndicatorSet S ι l u := by
  ext va; exact isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM
/-- Whenever `fluxBoundBigM l u ≤ bigM`, `masterCombinedSet` equals `masterIndicatorSet`. -/
theorem masterCombinedSet_eq_masterIndicatorSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) :
    masterCombinedSet S ι l u bigM = masterIndicatorSet S ι l u :=
  (masterCombinedSet_eq_masterBigMSet S ι l u bigM).trans
    (masterBigMSet_eq_masterIndicatorSet S ι l u hM)
/-- Whenever `fluxBoundBigM l u ≤ bigM`, `masterBigMFluxSet` equals `masterIndicatorFluxSet`. -/
theorem masterBigMFluxSet_eq_masterIndicatorFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) :
    masterBigMFluxSet S ι l u bigM = masterIndicatorFluxSet S ι l u := by
  ext v; exact exists_congr fun _ ↦ isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM
/-- Whenever `fluxBoundBigM l u ≤ bigM`, `masterCombinedFluxSet` equals `masterIndicatorFluxSet`. -/
theorem masterCombinedFluxSet_eq_masterIndicatorFluxSet (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) :
    masterCombinedFluxSet S ι l u bigM = masterIndicatorFluxSet S ι l u :=
  (masterCombinedFluxSet_eq_masterBigMFluxSet S ι l u bigM).trans
    (masterBigMFluxSet_eq_masterIndicatorFluxSet S ι l u hM)
/-- Equivalence of Big-$M$ and indicator master optimality when `fluxBoundBigM l u ≤ bigM`. -/
theorem isMasterBigMOptimal_iff_isMasterIndicatorOptimal {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c : n → ℝ} {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) {v : n → ℝ} {a : k → ℝ} :
    IsMasterBigMOptimal S ι l u c bigM v a ↔ IsMasterIndicatorOptimal S ι l u c v a := by
  rw [isMasterBigMOptimal_def, isMasterIndicatorOptimal_def,
    masterBigMSet_eq_masterIndicatorSet S ι l u hM,
    isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM]
/-- Equivalence of combined and indicator master optimality when `fluxBoundBigM l u ≤ bigM`. -/
theorem isMasterCombinedOptimal_iff_isMasterIndicatorOptimal {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c : n → ℝ} {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM) {v : n → ℝ} {a : k → ℝ} :
    IsMasterCombinedOptimal S ι l u c bigM v a ↔ IsMasterIndicatorOptimal S ι l u c v a :=
  isMasterCombinedOptimal_iff_isMasterBigMOptimal.trans
    (isMasterBigMOptimal_iff_isMasterIndicatorOptimal hM)

/-- Every FBA-feasible flux vector `v` admits a compatible binary indicator vector `a : k → ℝ`. -/
theorem exists_isMasterIndicatorFeasible_of_isFBAFeasible {S : Matrix m n ℝ} (ι : k ↪ n)
    {l u v : n → ℝ} (hv : IsFBAFeasible S l u v) :
    ∃ a : k → ℝ, IsMasterIndicatorFeasible S ι l u v a := by
  classical
  let a : k → ℝ := fun i ↦ if 0 ≤ v (ι i) then 1 else 0
  refine ⟨a, isMasterIndicatorFeasible_iff.mpr
    ⟨hv, Optimization.isBinaryVec_iff.mpr fun i ↦ Optimization.isBinary_ite _,
      fun i ha1 ↦ ?_, fun i ha0 ↦ ?_⟩⟩
  · dsimp only [a] at ha1; split_ifs at ha1 with hi <;> [exact hi; norm_num at ha1]
  · dsimp only [a] at ha0; split_ifs at ha0 with hi <;> [norm_num at ha0; exact le_of_not_ge hi]
/-- **Uncut master flux projection equals the FBA polytope.** -/
theorem masterIndicatorFluxSet_eq_fbaFeasibleSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    masterIndicatorFluxSet S ι l u = fbaFeasibleSet S l u := by
  ext v; simp only [mem_masterIndicatorFluxSet_iff, mem_fbaFeasibleSet_iff]
  exact ⟨fun ⟨_, h⟩ ↦ (isMasterIndicatorFeasible_iff.mp h).1,
    exists_isMasterIndicatorFeasible_of_isFBAFeasible ι⟩
/-- **Uncut master optimality matches FBA optimality.** -/
theorem isMasterIndicatorOptimal_iff_isFBAOptimal {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u c v : n → ℝ} {a : k → ℝ} :
    IsMasterIndicatorOptimal S ι l u c v a ↔
      IsMasterIndicatorFeasible S ι l u v a ∧ IsFBAOptimal S l u c v := by
  rw [isMasterIndicatorOptimal_iff, isFBAOptimal_iff]; refine and_congr_right fun hva ↦ ?_
  have hvfba : v ∈ fbaFeasibleSet S l u :=
    mem_fbaFeasibleSet_iff.mpr (isMasterIndicatorFeasible_iff.mp hva).1
  refine ⟨fun hmax ↦ ⟨hvfba, fun w hw ↦ ?_⟩, fun ⟨_, hmax⟩ w a' hwa' ↦
    hmax w (mem_fbaFeasibleSet_iff.mpr (isMasterIndicatorFeasible_iff.mp hwa').1)⟩
  obtain ⟨a', ha'⟩ :=
    exists_isMasterIndicatorFeasible_of_isFBAFeasible ι (mem_fbaFeasibleSet_iff.mp hw)
  exact hmax w a' ha'

end MasterProblemFormulations

/-! ### 2. Exact `(MP) + (SP)` Decomposition of `ll-FBA` -/

/-- **Exact `(MP) + (SP)` decomposition of `ll-FBA`.** -/
theorem isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible
    {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    (IsMasterIndicatorFeasible S ι l u v a ∧ IsSubproblemFeasible S ι ε a Δμ μ) ↔
      IsIndicatorFeasible S ι l u ε v a Δμ μ := by
  rw [isMasterIndicatorFeasible_iff, isSubproblemFeasible_iff, isIndicatorFeasible_iff]; tauto

/-- **Exactness of the decomposed indicator flux projection.** -/
theorem decomposedMasterIndicatorFluxSet_eq_looplessFluxSet {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    {v : n → ℝ | ∃ a : k → ℝ, IsMasterIndicatorFeasible S ι l u v a ∧
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε a Δμ μ} =
      looplessFluxSet S ι l u ε := by
  rw [← indicatorFluxSet_eq_looplessFluxSet]; ext v
  simp only [Set.mem_ofPred_eq, mem_indicatorFluxSet_iff]
  refine ⟨fun ⟨a, hmp, Δμ, μ, hsp⟩ ↦ ⟨a, Δμ, μ,
    isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible.mp ⟨hmp, hsp⟩⟩,
    fun ⟨a, Δμ, μ, hind⟩ ↦ ?_⟩
  have h := isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible.mpr hind
  exact ⟨a, h.1, Δμ, μ, h.2⟩

/-- **Exactness of the decomposed Big-$M$ flux projection at `fluxBoundBigM l u ≤ bigM`.** -/
theorem decomposedMasterBigMFluxSet_eq_looplessFluxSet {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) {bigM : ℝ}
    (hM : fluxBoundBigM l u ≤ bigM) :
    {v : n → ℝ | ∃ a : k → ℝ, IsMasterBigMFeasible S ι l u bigM v a ∧
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε a Δμ μ} =
      looplessFluxSet S ι l u ε := by
  simp_rw [isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM]
  exact decomposedMasterIndicatorFluxSet_eq_looplessFluxSet S ι l u ε
/-- **Exactness of the decomposed combined flux projection at `fluxBoundBigM l u ≤ bigM`.** -/
theorem decomposedMasterCombinedFluxSet_eq_looplessFluxSet {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) {bigM : ℝ}
    (hM : fluxBoundBigM l u ≤ bigM) :
    {v : n → ℝ | ∃ a : k → ℝ, IsMasterCombinedFeasible S ι l u bigM v a ∧
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε a Δμ μ} =
      looplessFluxSet S ι l u ε := by
  simp_rw [isMasterCombinedFeasible_iff_isMasterIndicatorFeasible hM]
  exact decomposedMasterIndicatorFluxSet_eq_looplessFluxSet S ι l u ε

/-- Concrete verification on `bypassExampleS` at `bigM = fluxBoundBigM = 2` and `ε = 1`. -/
theorem bypassExampleFlux_mem_decomposedMasterBigMFluxSet_fluxBoundBigM :
    bypassExampleFlux ∈
      {v : Fin 6 → ℝ | ∃ a : Fin 4 → ℝ,
        IsMasterBigMFeasible bypassExampleS bypassExampleInternal bypassExampleLower
          bypassExampleUpper (fluxBoundBigM bypassExampleLower bypassExampleUpper) v a ∧
        ∃ (Δμ : Fin 4 → ℝ) (μ : Fin 4 → ℝ),
          IsSubproblemFeasible bypassExampleS bypassExampleInternal 1 a Δμ μ} ∧
      bypassExampleFlux ∉
        bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper 1
          (fluxBoundBigM bypassExampleLower bypassExampleUpper) ∧
      bypassExampleObj ⬝ᵥ bypassExampleFlux = 6 := by
  refine ⟨?_, bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM, bypassExampleObj_dotProduct_flux⟩
  rw [decomposedMasterBigMFluxSet_eq_looplessFluxSet _ _ _ _ 1 le_rfl]
  exact bypassExampleFlux_mem_looplessFluxSet

/-! ### 3. No-Good Cuts and Combinatorial Benders' Cuts -/

/-- Left-hand side `(∑_{i ∈ C : aMP i = 0} a i) + (∑_{i ∈ C : aMP i = 1} (1 - a i))` of the
Combinatorial Benders' cut generated by reference assignment `aMP : k → ℝ` on subsystem
`C : Finset k`. -/
noncomputable def cbCutLHS {k : Type*} (aMP : k → ℝ) (C : Finset k) (a : k → ℝ) : ℝ :=
  (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 0) (Classical.decPred _) C, a i) +
    (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 1) (Classical.decPred _) C, (1 - a i))
lemma cbCutLHS_def {k : Type*} (aMP : k → ℝ) (C : Finset k) (a : k → ℝ) :
    cbCutLHS aMP C a =
      (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 0) (Classical.decPred _) C, a i) +
        (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 1) (Classical.decPred _) C, (1 - a i)) := rfl
@[simp, grind =] lemma cbCutLHS_apply {k : Type*} (aMP : k → ℝ) (C : Finset k) (a : k → ℝ) :
    cbCutLHS aMP C a =
      (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 0) (Classical.decPred _) C, a i) +
        (∑ i ∈ @Finset.filter k (fun i ↦ aMP i = 1) (Classical.decPred _) C, (1 - a i)) := rfl

/-- Left-hand side of the binary no-good cut excluding `aMP : k → ℝ` across all internal reactions
`Finset.univ`. -/
noncomputable def noGoodCutLHS {k : Type*} [Fintype k] (aMP a : k → ℝ) : ℝ :=
  cbCutLHS aMP Finset.univ a
lemma noGoodCutLHS_def {k : Type*} [Fintype k] (aMP a : k → ℝ) :
    noGoodCutLHS aMP a = cbCutLHS aMP Finset.univ a := rfl

/-- Closed half-space `{a : k → ℝ | 1 ≤ cbCutLHS aMP C a}` imposed by a Combinatorial Benders' cut
on `(aMP, C)`. -/
def cbCutHalfspace {k : Type*} (aMP : k → ℝ) (C : Finset k) : Set (k → ℝ) :=
  {a | 1 ≤ cbCutLHS aMP C a}
lemma cbCutHalfspace_def {k : Type*} (aMP : k → ℝ) (C : Finset k) :
    cbCutHalfspace aMP C = {a | 1 ≤ cbCutLHS aMP C a} := rfl
@[simp, grind =] lemma mem_cbCutHalfspace_iff {k : Type*} {aMP : k → ℝ} {C : Finset k}
    {a : k → ℝ} :
    a ∈ cbCutHalfspace aMP C ↔ 1 ≤ cbCutLHS aMP C a := Iff.rfl

/-- Closed half-space `{a : k → ℝ | 1 ≤ noGoodCutLHS aMP a}` imposed by the no-good cut at `aMP`. -/
def noGoodCutHalfspace {k : Type*} [Fintype k] (aMP : k → ℝ) : Set (k → ℝ) :=
  {a | 1 ≤ noGoodCutLHS aMP a}
lemma noGoodCutHalfspace_def {k : Type*} [Fintype k] (aMP : k → ℝ) :
    noGoodCutHalfspace aMP = {a | 1 ≤ noGoodCutLHS aMP a} := rfl
@[simp, grind =] lemma mem_noGoodCutHalfspace_iff {k : Type*} [Fintype k] {aMP a : k → ℝ} :
    a ∈ noGoodCutHalfspace aMP ↔ 1 ≤ noGoodCutLHS aMP a := Iff.rfl

/-- When `C = Finset.univ`, the Combinatorial Benders' cut coincides with the no-good cut. -/
theorem cbCutLHS_univ_eq_noGoodCutLHS {k : Type*} [Fintype k] (aMP a : k → ℝ) :
    cbCutLHS aMP Finset.univ a = noGoodCutLHS aMP a := rfl

/-- Single-sum representation of `cbCutLHS aMP C a` for binary `aMP`. -/
theorem cbCutLHS_eq_sum_ite {k : Type*} {aMP : k → ℝ} (haMP : Optimization.IsBinaryVec aMP)
    (C : Finset k) (a : k → ℝ) :
    cbCutLHS aMP C a =
      ∑ i ∈ C, @ite ℝ (aMP i = 1) (Classical.propDecidable _) (1 - a i) (a i) := by
  rw [cbCutLHS_apply, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (Optimization.isBinary_iff (aMP i)).mp (Optimization.isBinaryVec_iff.mp haMP i) with
    h0 | h1 <;> [simp [h0]; simp [h1]]

/-- For binary `aMP`, `noGoodCutLHS aMP a` equals `Optimization.binaryHammingDist aMP a`. -/
theorem noGoodCutLHS_eq_binaryHammingDist {k : Type*} [Fintype k] {aMP : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) (a : k → ℝ) :
    noGoodCutLHS aMP a = Optimization.binaryHammingDist aMP a := by
  rw [noGoodCutLHS_def, cbCutLHS_eq_sum_ite haMP, Optimization.binaryHammingDist_apply]

/-- At `a = aMP`, `cbCutLHS aMP C aMP` vanishes for any `C : Finset k`. -/
theorem cbCutLHS_self_eq_zero {k : Type*} (aMP : k → ℝ) (C : Finset k) :
    cbCutLHS aMP C aMP = 0 := by
  rw [cbCutLHS_apply, Finset.sum_filter, Finset.sum_filter]
  have h0 : (∑ i ∈ C, @ite ℝ (aMP i = 0) (Classical.decPred _ _) (aMP i) 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by split_ifs with h <;> [exact h; rfl]
  have h1 : (∑ i ∈ C, @ite ℝ (aMP i = 1) (Classical.decPred _ _) (1 - aMP i) 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by split_ifs with h <;> [exact sub_eq_zero.mpr h.symm; rfl]
  rw [h0, h1, add_zero]

/-- On the unit hypercube `[0, 1]^k`, `cbCutLHS aMP C a` is nonnegative. -/
theorem cbCutLHS_nonneg {k : Type*} (aMP : k → ℝ) (C : Finset k) {a : k → ℝ}
    (ha : Optimization.IsUnitIntervalVec a) : 0 ≤ cbCutLHS aMP C a := by
  rw [cbCutLHS_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ (Optimization.isUnitIntervalVec_iff.mp ha i).1)
    (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Optimization.isUnitIntervalVec_iff.mp ha i).2)

/-- **Binary exclusion characterization of CB cuts.** For binary vectors `aMP` and `a`,
`1 ≤ cbCutLHS aMP C a` holds if and only if `a` differs from `aMP` on at least one index `i ∈ C`. -/
theorem one_le_cbCutLHS_iff_exists_ne {k : Type*} {aMP a : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) (ha : Optimization.IsBinaryVec a) (C : Finset k) :
    1 ≤ cbCutLHS aMP C a ↔ ∃ i ∈ C, a i ≠ aMP i := by
  rw [cbCutLHS_eq_sum_ite haMP]
  refine ⟨fun hge ↦ ?_, fun ⟨i₀, hi₀C, hne⟩ ↦ ?_⟩
  · by_contra hall; push Not at hall
    have hzero : (∑ i ∈ C, @ite ℝ (aMP i = 1) (Classical.propDecidable _) (1 - a i) (a i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hall i hi]; split_ifs with h1
        · rw [h1, sub_self]
        · exact (Optimization.isBinaryVec_iff.mp haMP i).eq_zero_of_ne_one h1
    linarith
  · refine le_trans ?_ (Finset.single_le_sum (f := fun i : k ↦
        @ite ℝ (aMP i = 1) (Classical.propDecidable _) (1 - a i) (a i))
      (fun i _ ↦ by
        split_ifs <;> [exact sub_nonneg.mpr (Optimization.isBinaryVec_iff.mp ha i).le_one;
          exact (Optimization.isBinaryVec_iff.mp ha i).nonneg]) hi₀C)
    split_ifs with h1
    · rw [(Optimization.isBinaryVec_iff.mp ha i₀).eq_zero_of_ne_one (h1 ▸ hne), sub_zero]
    · have haMP0 := (Optimization.isBinaryVec_iff.mp haMP i₀).eq_zero_of_ne_one h1
      rw [(Optimization.isBinaryVec_iff.mp ha i₀).eq_one_of_ne_zero (haMP0 ▸ hne)]

/-- **Binary exclusion characterization of no-good cuts.** For binary vectors `aMP` and `a`,
`1 ≤ noGoodCutLHS aMP a` holds if and only if `a ≠ aMP`. -/
theorem one_le_noGoodCutLHS_iff_ne {k : Type*} [Fintype k] {aMP a : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) (ha : Optimization.IsBinaryVec a) :
    1 ≤ noGoodCutLHS aMP a ↔ a ≠ aMP := by
  rw [noGoodCutLHS_eq_binaryHammingDist haMP]
  exact Optimization.one_le_binaryHammingDist_iff haMP ha

/-- **Soundness (validity) of Combinatorial Benders' cuts.** If `aMP` is binary and `C` is an
infeasible subsystem of the thermodynamic subproblem at `aMP`, then every binary assignment `a`
admitting a feasible subproblem solution `(Δμ, μ)` satisfies `1 ≤ cbCutLHS aMP C a`. -/
theorem one_le_cbCutLHS_of_isSubproblemFeasible {m n k : Type*} [Fintype m]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP a Δμ : k → ℝ} {μ : m → ℝ} {C : Finset k}
    (haMP : Optimization.IsBinaryVec aMP) (hinf : IsInfeasibleSubsystem S ι ε aMP C)
    (ha : Optimization.IsBinaryVec a) (hsp : IsSubproblemFeasible S ι ε a Δμ μ) :
    1 ≤ cbCutLHS aMP C a := by
  rw [one_le_cbCutLHS_iff_exists_ne haMP ha]
  by_contra hall; push Not at hall
  rcases isSubproblemFeasible_iff.mp hsp with ⟨h1, h0, rfl⟩
  refine isInfeasibleSubsystem_iff.mp hinf (isSubsystemFeasible_iff.mpr ⟨μ, fun i hiC ↦ ?_⟩)
  exact ⟨fun hi1 ↦ h1 i ((hall i hiC).trans hi1), fun hi0 ↦ h0 i ((hall i hiC).trans hi0)⟩

/-- No `ll-FBA` indicator-feasible solution `(v, a, Δμ, μ)` is ever cut off by a Combinatorial
Benders' cut generated from an infeasible subsystem `(aMP, C)` at binary `aMP`. -/
theorem mem_cbCutHalfspace_of_isIndicatorFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ}
    {aMP a Δμ : k → ℝ} {μ : m → ℝ} {C : Finset k}
    (haMP : Optimization.IsBinaryVec aMP) (hinf : IsInfeasibleSubsystem S ι ε aMP C)
    (hind : IsIndicatorFeasible S ι l u ε v a Δμ μ) : a ∈ cbCutHalfspace aMP C := by
  have h := isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible.mpr hind
  exact mem_cbCutHalfspace_iff.mpr (one_le_cbCutLHS_of_isSubproblemFeasible haMP hinf
    (isMasterIndicatorFeasible_iff.mp h.1).2.1 h.2)

/-- **Cut dominance on `[0, 1]^k`.** Whenever `C₁ ⊆ C₂` and `a ∈ [0, 1]^k`,
`cbCutLHS aMP C₁ a ≤ cbCutLHS aMP C₂ a`, so smaller infeasible subsystems produce tighter cuts. -/
theorem cbCutLHS_mono_subset {k : Type*} (aMP : k → ℝ) {C₁ C₂ : Finset k} (hsub : C₁ ⊆ C₂)
    {a : k → ℝ} (ha : Optimization.IsUnitIntervalVec a) :
    cbCutLHS aMP C₁ a ≤ cbCutLHS aMP C₂ a := by
  rw [cbCutLHS_apply, cbCutLHS_apply]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      fun i _ _ ↦ (Optimization.isUnitIntervalVec_iff.mp ha i).1)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      fun i _ _ ↦ sub_nonneg.mpr (Optimization.isUnitIntervalVec_iff.mp ha i).2)

/-- On `[0, 1]^k`, `C₁ ⊆ C₂` implies `cbCutHalfspace aMP C₁ ⊆ cbCutHalfspace aMP C₂`. -/
theorem cbCutHalfspace_subset_of_subset {k : Type*} (aMP : k → ℝ) {C₁ C₂ : Finset k}
    (hsub : C₁ ⊆ C₂) :
    cbCutHalfspace aMP C₁ ∩ {a | Optimization.IsUnitIntervalVec a} ⊆
      cbCutHalfspace aMP C₂ ∩ {a | Optimization.IsUnitIntervalVec a} :=
  fun _ ⟨hcut, ha⟩ ↦ ⟨(mem_cbCutHalfspace_iff.mp hcut).trans (cbCutLHS_mono_subset aMP hsub ha), ha⟩

/-- Every Combinatorial Benders' cut implies the full no-good cut on `[0, 1]^k`. -/
theorem cbCutHalfspace_subset_noGoodCutHalfspace {k : Type*} [Fintype k] (aMP : k → ℝ)
    (C : Finset k) :
    cbCutHalfspace aMP C ∩ {a | Optimization.IsUnitIntervalVec a} ⊆
      noGoodCutHalfspace aMP ∩ {a | Optimization.IsUnitIntervalVec a} := by
  rw [noGoodCutHalfspace_def]; exact cbCutHalfspace_subset_of_subset aMP (Finset.subset_univ C)

/-- **Exact binary hypercube exclusion count.** For binary `aMP : k → ℝ` and `C : Finset k`,
`1 ≤ cbCutLHS aMP C a` excludes exactly `2 ^ (Fintype.card k - C.card)` binary vectors. -/
theorem ncard_excluded_binary_cbCut {k : Type*} [Fintype k] {aMP : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) (C : Finset k) :
    {a : k → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ cbCutLHS aMP C a)}.ncard =
      2 ^ (Fintype.card k - C.card) := by
  classical
  let D : Finset k := Finset.univ \ C
  let E : Set (k → ℝ) := {a : k → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ cbCutLHS aMP C a)}
  have hE_iff (a : k → ℝ) : a ∈ E ↔ Optimization.IsBinaryVec a ∧ ∀ i ∈ C, a i = aMP i := by
    refine ⟨fun ⟨ha, hnot⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hall⟩ ↦ ⟨ha, ?_⟩⟩
    · rw [one_le_cbCutLHS_iff_exists_ne haMP ha] at hnot; push Not at hnot; exact hnot
    · rw [one_le_cbCutLHS_iff_exists_ne haMP ha]; rintro ⟨i, hiC, hne⟩; exact hne (hall i hiC)
  have hE_fin : E.Finite := (Optimization.finite_isBinaryVec k).subset fun _ h ↦ h.1
  let φ : (k → ℝ) → (D → Bool) := fun a j ↦ decide (a j.1 = 1)
  have hφ_inj : Set.InjOn φ E := fun a₁ ha₁ a₂ ha₂ hφ ↦ by
    rcases (hE_iff a₁).mp ha₁ with ⟨hb₁, hc₁⟩; rcases (hE_iff a₂).mp ha₂ with ⟨hb₂, hc₂⟩
    ext i
    by_cases hiC : i ∈ C
    · rw [hc₁ i hiC, hc₂ i hiC]
    · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩
      have hd : decide (a₁ i = 1) = decide (a₂ i = 1) := congrFun hφ ⟨i, hiD⟩
      by_cases h1 : a₁ i = 1
      · have h2 : a₂ i = 1 := by simpa [h1] using hd
        rw [h1, h2]
      · have h2 : a₂ i ≠ 1 := by simpa [h1] using hd
        rw [(Optimization.isBinaryVec_iff.mp hb₁ i).eq_zero_of_ne_one h1,
          (Optimization.isBinaryVec_iff.mp hb₂ i).eq_zero_of_ne_one h2]
  let ψ : (D → Bool) → (k → ℝ) := fun b i ↦
    if hiC : i ∈ C then aMP i
    else if b ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩⟩ then 1 else 0
  have hψ_mem (b : D → Bool) : ψ b ∈ E := by
    rw [hE_iff]
    refine ⟨Optimization.isBinaryVec_iff.mpr fun i ↦ ?_, fun i hiC ↦ by simp [ψ, hiC]⟩
    dsimp only [ψ]; split_ifs with hiC
    · exact Optimization.isBinaryVec_iff.mp haMP i
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  have hψ_inj : Set.InjOn ψ Set.univ := fun b₁ _ b₂ _ hψ ↦ by
    ext ⟨i, hiD⟩
    have hi := congrFun hψ i
    simp only [ψ, (Finset.mem_sdiff.mp hiD).2, ↓reduceDIte] at hi
    cases hb₁ : b₁ ⟨i, hiD⟩ <;> cases hb₂ : b₂ ⟨i, hiD⟩ <;>
      simp only [hb₁, hb₂] at hi ⊢ <;> norm_num at hi
  have hCardUniv : (Set.univ : Set (D → Bool)).ncard = 2 ^ (Fintype.card k - C.card) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  rw [← hCardUniv]
  exact le_antisymm
    (Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hφ_inj (Set.toFinite _))
    (Set.ncard_le_ncard_of_injOn ψ (fun b _ ↦ hψ_mem b) hψ_inj hE_fin)

/-- At `C = Finset.univ`, the no-good cut excludes exactly `1` binary vector (`aMP`). -/
theorem ncard_excluded_binary_noGoodCut {k : Type*} [Fintype k] {aMP : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) :
    {a : k → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ noGoodCutLHS aMP a)}.ncard = 1 := by
  simp_rw [noGoodCutLHS_def]
  rw [ncard_excluded_binary_cbCut haMP Finset.univ, Finset.card_univ, Nat.sub_self, pow_zero]

/-- Whenever `C ⊂ Finset.univ`, its CB cut excludes at least `2` binary vectors in `{0, 1}^k`. -/
theorem two_le_ncard_excluded_binary_of_ssubset_univ {k : Type*} [Fintype k] {aMP : k → ℝ}
    (haMP : Optimization.IsBinaryVec aMP) {C : Finset k} (hC : C ⊂ Finset.univ) :
    2 ≤ {a : k → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ cbCutLHS aMP C a)}.ncard := by
  rw [ncard_excluded_binary_cbCut haMP C]
  have hlt : C.card < Fintype.card k := by
    simpa only [Finset.card_univ] using Finset.card_lt_card hC
  exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Concrete metabolic network witness where a proper-subset MIS cut (`C = {0, 1} ⊂ Finset.univ`
blocking a two-reaction reversible cycle inside three internal reactions) excludes strictly more
binary vectors (`2`) than the no-good cut (`1`). -/
theorem exists_metabolic_proper_mis_excludes_more_than_noGood :
    ∃ (S : Matrix (Fin 3) (Fin 5) ℝ) (ι : Fin 3 ↪ Fin 5) (aMP : Fin 3 → ℝ) (C : Finset (Fin 3)),
      Optimization.IsBinaryVec aMP ∧ C ⊂ Finset.univ ∧
      IsMinimalInfeasibleSubsystem S ι 1 aMP C ∧
      {a : Fin 3 → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ noGoodCutLHS aMP a)}.ncard <
        {a : Fin 3 → ℝ | Optimization.IsBinaryVec a ∧ ¬ (1 ≤ cbCutLHS aMP C a)}.ncard := by
  let S : Matrix (Fin 3) (Fin 5) ℝ :=
    Matrix.of ![![-1, 1, 0, 1, 0], ![1, -1, -1, 0, 0], ![0, 0, 1, 0, -1]]
  let ι : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
  let aMP : Fin 3 → ℝ := ![1, 1, 1]
  let C : Finset (Fin 3) := {0, 1}
  have haMP : Optimization.IsBinaryVec aMP :=
    Optimization.isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one
  have hssub : C ⊂ Finset.univ := by decide
  have hinf : IsInfeasibleSubsystem S ι 1 aMP C := by
    rw [isInfeasibleSubsystem_iff, isSubsystemFeasible_iff]; rintro ⟨μ, hμ⟩
    have h0 : -μ 0 + μ 1 ≤ -1 := by
      simpa [S, ι, aMP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        (hμ 0 (by decide)).1 rfl
    have h1 : μ 0 + -μ 1 ≤ -1 := by
      simpa [S, ι, aMP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        (hμ 1 (by decide)).1 rfl
    linarith
  have hmin : IsMinimalInfeasibleSubsystem S ι 1 aMP C := by
    refine isMinimalInfeasibleSubsystem_iff.mpr ⟨hinf, fun C' hC' ↦ ?_⟩
    by_cases h0mem : (0 : Fin 3) ∈ C'
    · have h1not : (1 : Fin 3) ∉ C' := fun h1mem ↦ hC'.not_subset fun i hi ↦
        (Finset.mem_insert.mp hi).elim (· ▸ h0mem) fun h1 ↦ Finset.mem_singleton.mp h1 ▸ h1mem
      refine isSubsystemFeasible_iff.mpr ⟨![1, 0, 0], fun i hi ↦ ?_⟩
      have hiC := hC'.subset hi; fin_cases i
      · exact ⟨fun _ ↦ by norm_num [S, ι, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
          fun h0 ↦ by norm_num [aMP] at h0⟩
      · exact False.elim (h1not hi)
      · exact False.elim ((by decide : (2 : Fin 3) ∉ C) hiC)
    · refine isSubsystemFeasible_iff.mpr ⟨![0, 1, 0], fun i hi ↦ ?_⟩
      have hiC := hC'.subset hi; fin_cases i
      · exact False.elim (h0mem hi)
      · exact ⟨fun _ ↦ by norm_num [S, ι, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
          fun h0 ↦ by norm_num [aMP] at h0⟩
      · exact False.elim ((by decide : (2 : Fin 3) ∉ C) hiC)
  refine ⟨S, ι, aMP, C, haMP, hssub, hmin, ?_⟩
  rw [ncard_excluded_binary_noGoodCut haMP]
  exact Nat.lt_of_lt_of_le (by omega : 1 < 2)
    (two_le_ncard_excluded_binary_of_ssubset_univ haMP hssub)

/-! ### 4. Cut-Augmented Master Problem, Multi-Cut `computeMIS`, and Cut Selection -/

section CutMasterFormulations

variable {m n k : Type*} [Fintype n]

/-- Feasibility of `(v, a)` in the cut-augmented indicator master problem enforcing `cuts`. -/
def IsCutMasterFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsMasterIndicatorFeasible S ι l u v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a
lemma isCutMasterFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) :
    IsCutMasterFeasible S ι l u cuts v a =
      (IsMasterIndicatorFeasible S ι l u v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a) := rfl
@[simp, grind =] lemma isCutMasterFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} {a : k → ℝ} :
    IsCutMasterFeasible S ι l u cuts v a ↔
      IsMasterIndicatorFeasible S ι l u v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a := Iff.rfl

/-- Cut-augmented Big-$M$ master problem feasibility. -/
def IsCutMasterBigMFeasible (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsMasterBigMFeasible S ι l u bigM v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a
lemma isCutMasterBigMFeasible_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (bigM : ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) :
    IsCutMasterBigMFeasible S ι l u bigM cuts v a =
      (IsMasterBigMFeasible S ι l u bigM v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a) := rfl
@[simp, grind =] lemma isCutMasterBigMFeasible_iff {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {bigM : ℝ} {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} {a : k → ℝ} :
    IsCutMasterBigMFeasible S ι l u bigM cuts v a ↔
      IsMasterBigMFeasible S ι l u bigM v a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a := Iff.rfl

/-- Equivalence of cut-augmented Big-$M$ and indicator master feasibility when
`fluxBoundBigM l u ≤ bigM`. -/
theorem isCutMasterBigMFeasible_iff_isCutMasterFeasible {S : Matrix m n ℝ} {ι : k ↪ n}
    {l u : n → ℝ} {bigM : ℝ} (hM : fluxBoundBigM l u ≤ bigM)
    {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} {a : k → ℝ} :
    IsCutMasterBigMFeasible S ι l u bigM cuts v a ↔ IsCutMasterFeasible S ι l u cuts v a :=
  and_congr_left' (isMasterBigMFeasible_iff_isMasterIndicatorFeasible hM)

/-- Joint feasible set `{(v, a) | IsCutMasterFeasible S ι l u cuts v a}`. -/
def cutMasterSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) : Set ((n → ℝ) × (k → ℝ)) :=
  {va | IsCutMasterFeasible S ι l u cuts va.1 va.2}
lemma cutMasterSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) :
    cutMasterSet S ι l u cuts = {va | IsCutMasterFeasible S ι l u cuts va.1 va.2} := rfl
@[simp, grind =] lemma mem_cutMasterSet_iff {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)} {va : (n → ℝ) × (k → ℝ)} :
    va ∈ cutMasterSet S ι l u cuts ↔ IsCutMasterFeasible S ι l u cuts va.1 va.2 := Iff.rfl

/-- Flux-space projection `{v | ∃ a, IsCutMasterFeasible S ι l u cuts v a}`. -/
def cutMasterFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) : Set (n → ℝ) :=
  {v | ∃ a : k → ℝ, IsCutMasterFeasible S ι l u cuts v a}
lemma cutMasterFluxSet_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) :
    cutMasterFluxSet S ι l u cuts = {v | ∃ a : k → ℝ, IsCutMasterFeasible S ι l u cuts v a} := rfl
@[simp, grind =] lemma mem_cutMasterFluxSet_iff {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} :
    v ∈ cutMasterFluxSet S ι l u cuts ↔ ∃ a : k → ℝ, IsCutMasterFeasible S ι l u cuts v a := Iff.rfl

/-- Optimality of `(v, a)` for the cut-augmented master problem maximizing `c ⬝ᵥ va.1`. -/
def IsCutMasterOptimal (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) : Prop :=
  IsCutMasterFeasible S ι l u cuts v a ∧
    IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (cutMasterSet S ι l u cuts) (v, a)
lemma isCutMasterOptimal_def (S : Matrix m n ℝ) (ι : k ↪ n) (l u c : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) (v : n → ℝ) (a : k → ℝ) :
    IsCutMasterOptimal S ι l u c cuts v a =
      (IsCutMasterFeasible S ι l u cuts v a ∧
        IsMaxOn (fun va : (n → ℝ) × (k → ℝ) ↦ c ⬝ᵥ va.1) (cutMasterSet S ι l u cuts) (v, a)) := rfl
@[simp, grind =] lemma isCutMasterOptimal_iff {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} {a : k → ℝ} :
    IsCutMasterOptimal S ι l u c cuts v a ↔
      IsCutMasterFeasible S ι l u cuts v a ∧
        ∀ w a', IsCutMasterFeasible S ι l u cuts w a' → c ⬝ᵥ w ≤ c ⬝ᵥ v := by
  rw [isCutMasterOptimal_def, isMaxOn_iff]; exact and_congr_right fun _ ↦ Prod.forall

/-- With zero cuts (`cuts = ∅`), `cutMasterFluxSet` equals `fbaFeasibleSet S l u`. -/
theorem cutMasterFluxSet_empty_eq_fbaFeasibleSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    cutMasterFluxSet S ι l u ∅ = fbaFeasibleSet S l u := by
  rw [← masterIndicatorFluxSet_eq_fbaFeasibleSet S ι l u]
  ext v; simp [mem_cutMasterFluxSet_iff, mem_masterIndicatorFluxSet_iff]

/-- Every cut-augmented master flux vector lies in `fbaFeasibleSet S l u`. -/
lemma cutMasterFluxSet_subset_fbaFeasibleSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) :
    cutMasterFluxSet S ι l u cuts ⊆ fbaFeasibleSet S l u :=
  fun _ ⟨_, h⟩ ↦ mem_fbaFeasibleSet_iff.mpr (isMasterIndicatorFeasible_iff.mp h.1).1

/-- Compactness of `cutMasterFluxSet S ι l u cuts` in `n → ℝ` as a finite union of closed
polyhedral orthant slices inside the compact FBA polytope. -/
theorem isCompact_cutMasterFluxSet (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ)
    (cuts : Finset ((k → ℝ) × Finset k)) : IsCompact (cutMasterFluxSet S ι l u cuts) := by
  classical
  have : Finite k := Finite.of_injective ι ι.injective
  let B : Set (k → ℝ) :=
    {a | Optimization.IsBinaryVec a ∧ ∀ cut ∈ cuts, 1 ≤ cbCutLHS cut.1 cut.2 a}
  have hBFin : B.Finite := (Optimization.finite_isBinaryVec k).subset fun _ h ↦ h.1
  have hUnion : cutMasterFluxSet S ι l u cuts =
      ⋃ a ∈ B, (fbaFeasibleSet S l u ∩
        (⋂ i : k, if a i = 1 then {v : n → ℝ | 0 ≤ v (ι i)} else Set.univ) ∩
        (⋂ i : k, if a i = 0 then {v : n → ℝ | v (ι i) ≤ 0} else Set.univ)) := by
    ext v
    simp only [mem_cutMasterFluxSet_iff, isCutMasterFeasible_iff, isMasterIndicatorFeasible_iff,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, mem_fbaFeasibleSet_iff]
    refine ⟨fun ⟨a, ⟨hfba, hbin, hv1, hv0⟩, hcuts⟩ ↦ ⟨a, ⟨hbin, hcuts⟩, ⟨hfba, fun i ↦ ?_⟩,
      fun i ↦ ?_⟩, fun ⟨a, ⟨hbin, hcuts⟩, ⟨hfba, hv1⟩, hv0⟩ ↦
      ⟨a, ⟨hfba, hbin, fun i ha1 ↦ ?_, fun i ha0 ↦ ?_⟩, hcuts⟩⟩
    · split_ifs with ha1 <;> [exact hv1 i ha1; trivial]
    · split_ifs with ha0 <;> [exact hv0 i ha0; trivial]
    · have hi := hv1 i; simp only [ha1, ↓reduceIte, Set.mem_ofPred_eq] at hi; exact hi
    · have hi := hv0 i; simp only [ha0, ↓reduceIte, Set.mem_ofPred_eq] at hi; exact hi
  refine IsCompact.of_isClosed_subset (isCompact_fbaFeasibleSet S l u) ?_
    (cutMasterFluxSet_subset_fbaFeasibleSet S ι l u cuts)
  rw [hUnion]
  refine hBFin.isClosed_biUnion fun a _ ↦
    ((isClosed_fbaFeasibleSet S l u).inter (isClosed_iInter fun i ↦ ?_)).inter
      (isClosed_iInter fun i ↦ ?_)
  · split_ifs <;> [exact isClosed_le continuous_const (continuous_apply (ι i)); exact isClosed_univ]
  · split_ifs <;> [exact isClosed_le (continuous_apply (ι i)) continuous_const; exact isClosed_univ]

/-- Every nonempty cut-augmented master problem admits an optimal solution `(v, a)`. -/
theorem exists_isCutMasterOptimal_of_nonempty {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    (c : n → ℝ) {cuts : Finset ((k → ℝ) × Finset k)}
    (hne : (cutMasterFluxSet S ι l u cuts).Nonempty) :
    ∃ (v : n → ℝ) (a : k → ℝ), IsCutMasterOptimal S ι l u c cuts v a := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, c j • ContinuousLinearMap.proj j
  have hℓ : (fun w : n → ℝ ↦ c ⬝ᵥ w) = ℓ := by ext w; simp [ℓ, dotProduct]
  obtain ⟨v, hv, hmax⟩ := (isCompact_cutMasterFluxSet S ι l u cuts).exists_isMaxOn hne
    (hℓ ▸ ℓ.continuous.continuousOn)
  obtain ⟨a, hva⟩ := mem_cutMasterFluxSet_iff.mp hv
  exact ⟨v, a, isCutMasterOptimal_iff.mpr ⟨hva, fun w a' hwa' ↦
    isMaxOn_iff.mp hmax w (mem_cutMasterFluxSet_iff.mpr ⟨a', hwa'⟩)⟩⟩

end CutMasterFormulations

/-- **Soundness of cut-augmented master relaxation.** Whenever every `(aMP, C) ∈ cuts` comes from a
binary reference vector `aMP` and an infeasible subsystem `C`, `looplessFluxSet` is contained in
`cutMasterFluxSet`. -/
theorem looplessFluxSet_subset_cutMasterFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)}
    (hcuts : ∀ cut ∈ cuts, Optimization.IsBinaryVec cut.1 ∧
      IsInfeasibleSubsystem S ι ε cut.1 cut.2) :
    looplessFluxSet S ι l u ε ⊆ cutMasterFluxSet S ι l u cuts := by
  rw [← indicatorFluxSet_eq_looplessFluxSet]
  rintro v ⟨a, Δμ, μ, hind⟩
  have h := isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible.mpr hind
  exact mem_cutMasterFluxSet_iff.mpr ⟨a, isCutMasterFeasible_iff.mpr ⟨h.1, fun cut hmem ↦
    one_le_cbCutLHS_of_isSubproblemFeasible (hcuts cut hmem).1 (hcuts cut hmem).2
      (isMasterIndicatorFeasible_iff.mp h.1).2.1 h.2⟩⟩

/-- **Infeasibility certificate.** If all cuts in `cuts` are valid infeasible-subsystem cuts and
the cut-augmented master problem is empty, then `looplessFluxSet S ι l u ε = ∅`. -/
theorem looplessFluxSet_eq_empty_of_cutMasterFluxSet_eq_empty {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)}
    (hcuts : ∀ cut ∈ cuts, Optimization.IsBinaryVec cut.1 ∧
      IsInfeasibleSubsystem S ι ε cut.1 cut.2)
    (hemp : cutMasterFluxSet S ι l u cuts = ∅) :
    looplessFluxSet S ι l u ε = ∅ :=
  Set.eq_empty_of_subset (looplessFluxSet_subset_cutMasterFluxSet hcuts) hemp

/-- **Termination optimality theorem.** If `(v, a)` is optimal for the cut-augmented master problem
with valid infeasible-subsystem cuts and the thermodynamic subproblem is feasible at `a` via
`(Δμ, μ)`, then `(v, a, Δμ, μ)` is indicator-feasible and `v` is globally optimal for `ll-FBA`. -/
theorem isLooplessOptimal_of_isCutMasterOptimal_of_isSubproblemFeasible {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ} {ε : ℝ}
    {cuts : Finset ((k → ℝ) × Finset k)} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ}
    (hcuts : ∀ cut ∈ cuts, Optimization.IsBinaryVec cut.1 ∧
      IsInfeasibleSubsystem S ι ε cut.1 cut.2)
    (hopt : IsCutMasterOptimal S ι l u c cuts v a)
    (hsp : IsSubproblemFeasible S ι ε a Δμ μ) :
    IsIndicatorFeasible S ι l u ε v a Δμ μ ∧ IsLooplessOptimal S ι l u c ε v := by
  rcases isCutMasterOptimal_iff.mp hopt with ⟨hfeas, hmax⟩
  have hind : IsIndicatorFeasible S ι l u ε v a Δμ μ :=
    isMasterIndicatorFeasible_and_isSubproblemFeasible_iff_isIndicatorFeasible.mp
      ⟨(isCutMasterFeasible_iff.mp hfeas).1, hsp⟩
  refine ⟨hind, isLooplessOptimal_iff.mpr ⟨mem_looplessFluxSet_iff.mpr
    ⟨Δμ, μ, hind.isLooplessFeasible⟩, fun w hw ↦ ?_⟩⟩
  obtain ⟨a', ha'⟩ :=
    mem_cutMasterFluxSet_iff.mp (looplessFluxSet_subset_cutMasterFluxSet hcuts hw)
  exact hmax w a' ha'

end Papers.arxiv_2502_00807
