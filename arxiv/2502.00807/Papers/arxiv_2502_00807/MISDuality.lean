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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2502_00807.LooplessFBA

import PaperLib.Optimization.Benders.IntegerLShaped
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Thermodynamic Subproblem, Minimal Infeasible Subsystems, and Gleeson–Ryan MIS Duality

This module formalizes under standard Lean axioms the parameterized thermodynamic subproblem,
minimal infeasible subsystems (MIS), standard primal inequality reformulation, and dual MIS linear
program from Troppens, Besançon, Wilken, and Pokutta, *Mixed-Integer Optimization for Loopless Flux
Distributions in Metabolic Networks* (`arXiv:2502.00807`).

Specifically, for finite index types of internal metabolites `m`, reactions `n`, and internal
reactions `k` embedded via `ι : k ↪ n`:

1. **Thermodynamic Subproblem (`SP`) and Minimal Infeasible Subsystems**: parameterized feasibility
   `IsSubproblemFeasible` for a master-problem indicator vector `aMP : k → ℝ`, rescaling invariance
   across positive thresholds `ε > 0`, compatibility with `IsLooplessFeasible`, subsystem
   feasibility `IsSubsystemFeasible`, infeasible subsystems `IsInfeasibleSubsystem`, minimal
   infeasible subsystems `IsMinimalInfeasibleSubsystem`, monotonicity, nonemptiness, antichain
   minimality, and existence of a minimal infeasible subsystem inside any infeasible subsystem.
2. **Standard Primal Inequality Form**: the sign-adjusted internal stoichiometric matrix
   `subproblemMatrix S ι aMP` and right-hand side `subproblemRHS k ε`, together with equivalence
   between subproblem or subsystem feasibility and primal linear inequalities on binary `aMP`.
3. **Printed vs. Repaired Dual MIS Linear Program**: formalization of both the printed dual system
   `IsPrintedMISDualFeasible` (`subproblemRHS k ε ⬝ᵥ lam = 1`)—proved empty for every `ε > 0`—and
   the normalized Gleeson–Ryan / Codato–Fischetti dual polytope `misDualPolyhedron` defined by
   `IsMISDualFeasible` (`subproblemRHS k ε ⬝ᵥ lam = -1`), dual support `dualSupport`, and greedy
   search weights `misSearchWeight`.
4. **Farkas Alternative, Polyhedrality, Compactness, and Vertex Attainment**: equivalence between
   subsystem/subproblem infeasibility and dual feasibility via Fourier–Motzkin / Farkas duality,
   infeasibility of `dualSupport lam` for every dual feasible point, half-space polyhedron
   realization, convexity, closedness, compactness, finiteness of extreme points, and attainment of
   every linear objective at an extreme point of `misDualPolyhedron`.
5. **Gleeson–Ryan Vertex–MIS Bijection**: proof that the support of every extreme point of
   `misDualPolyhedron` is a minimal infeasible subsystem, and conversely every minimal infeasible
   subsystem supports a unique vector in `misDualPolyhedron`, which has exact support `C` and is an
   extreme point, establishing a bijection via `dualSupport`.
6. **Worked Five-Reaction Network Benchmark (`loopExampleS`)**: verification on the paper's cyclic
   FBA optimum indicator `loopExampleBadIndicator = ![1, 1, 0]` at `ε = 1` that `(SP)` is
   infeasible, the printed dual LP is empty, `misDualPolyhedron` equals the singleton
   `{![1 / 3, 1 / 3, 1 / 3]}`, and `Finset.univ` is the unique minimal infeasible subsystem, paired
   with feasibility on the loopless indicator `![1, 1, 1]`.

## Main declarations

- `Papers.arxiv_2502_00807.IsSubproblemFeasible`, `Papers.arxiv_2502_00807.IsSubsystemFeasible`,
  `Papers.arxiv_2502_00807.IsInfeasibleSubsystem`,
  `Papers.arxiv_2502_00807.IsMinimalInfeasibleSubsystem`,
  `Papers.arxiv_2502_00807.exists_isMinimalInfeasibleSubsystem_of_infeasible`: thermodynamic
  subproblem and minimal infeasible subsystems.
- `Papers.arxiv_2502_00807.subproblemMatrix`, `Papers.arxiv_2502_00807.subproblemRHS`,
  `Papers.arxiv_2502_00807.isSubproblemFeasible_iff_subproblemMatrix_mulVec_le`,
  `Papers.arxiv_2502_00807.isSubsystemFeasible_iff_subproblemMatrix_le_on`: standard primal
  inequality reformulation.
- `Papers.arxiv_2502_00807.IsPrintedMISDualFeasible`,
  `Papers.arxiv_2502_00807.not_exists_isPrintedMISDualFeasible_of_pos`: emptiness of the printed
  `+1`-normalized dual system for `ε > 0`.
- `Papers.arxiv_2502_00807.IsMISDualFeasible`, `Papers.arxiv_2502_00807.misDualPolyhedron`,
  `Papers.arxiv_2502_00807.dualSupport`, `Papers.arxiv_2502_00807.misSearchWeight`,
  `Papers.arxiv_2502_00807.infeasible_subproblem_iff_misDualPolyhedron_nonempty`,
  `Papers.arxiv_2502_00807.isInfeasibleSubsystem_dualSupport`,
  `Papers.arxiv_2502_00807.isCompact_misDualPolyhedron`,
  `Papers.arxiv_2502_00807.exists_mem_extremePoints_isMaxOn_misDualPolyhedron`: Gleeson–Ryan dual
  polytope, Farkas alternative, compactness, and vertex attainment.
- `Papers.arxiv_2502_00807.isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints`,
  `Papers.arxiv_2502_00807.existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem`,
  `Papers.arxiv_2502_00807.bijOn_dualSupport_extremePoints_isMinimalInfeasibleSubsystem`:
  Gleeson–Ryan bijection between extreme points of `misDualPolyhedron` and minimal infeasible
  subsystems.
- `Papers.arxiv_2502_00807.loopExampleBadIndicator`,
  `Papers.arxiv_2502_00807.loopExampleMISVertex`,
  `Papers.arxiv_2502_00807.misDualPolyhedron_loopExample_eq_singleton`,
  `Papers.arxiv_2502_00807.isMinimalInfeasibleSubsystem_loopExample_univ`: benchmark evaluation.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, lines 355–362 and 375–436):

- `\label{(SP)}` (lines 355–362): `IsSubproblemFeasible`, `exists_isSubproblemFeasible_iff`,
  `isSubproblemFeasible_rescale`, `isLooplessFeasible_of_isSubproblemFeasible`,
  `exists_binary_isSubproblemFeasible_of_isLooplessFeasible`.
- Minimal infeasible subsystems (lines 375–380): `IsSubsystemFeasible`, `IsInfeasibleSubsystem`,
  `IsMinimalInfeasibleSubsystem`, `isSubsystemFeasible_empty`, `IsSubsystemFeasible.mono`,
  `IsInfeasibleSubsystem.mono`, `isSubsystemFeasible_univ_iff`,
  `exists_isMinimalInfeasibleSubsystem_of_infeasible`.
- `\label{problem:MISPrimalStandard}` (lines 406–421): `subproblemMatrix`, `subproblemRHS`,
  `isSubproblemFeasible_iff_subproblemMatrix_mulVec_le`,
  `isSubsystemFeasible_iff_subproblemMatrix_le_on`.
- `\label{eq:mis_lp}` and MIS dual search (lines 423–436): `IsPrintedMISDualFeasible`,
  `not_exists_isPrintedMISDualFeasible_of_pos`, `IsMISDualFeasible`, `misDualPolyhedron`,
  `dualSupport`, `misSearchWeight`, `isInfeasibleSubsystem_dualSupport`,
  `isInfeasibleSubsystem_iff_exists_mem_misDualPolyhedron`,
  `infeasible_subproblem_iff_misDualPolyhedron_nonempty`,
  `misDualPolyhedron_eq_halfspacePolyhedron`, `isCompact_misDualPolyhedron`,
  `finite_extremePoints_misDualPolyhedron`, `exists_mem_extremePoints_isMaxOn_misDualPolyhedron`,
  `isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints`,
  `existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem`,
  `bijOn_dualSupport_extremePoints_isMinimalInfeasibleSubsystem`,
  `misDualPolyhedron_loopExample_eq_singleton`, `isMinimalInfeasibleSubsystem_loopExample_univ`.

## Formalization Notes

In `arXiv:2502.00807`, the normalization constraint of `\eqref{eq:mis_lp}` (line 428) is
written `\tilde{b}^\intercal \boldsymbol{\lambda} = \mathbf{1}` where every entry of
`\tilde{b}` equals `-\epsilon`. For any `\epsilon > 0` (in particular `\epsilon = 1` as fixed
on line 343) and `\boldsymbol{\lambda} \ge 0`, the inner product
`\tilde{b}^\intercal \boldsymbol{\lambda} = -\epsilon \sum_i \lambda_i` is at most `0 < 1`, so
the printed constraint set is empty (`not_exists_isPrintedMISDualFeasible_of_pos`, instantiated
on the paper's five-reaction network `loopExampleS` in
`not_exists_isPrintedMISDualFeasible_loopExample` where the subproblem is infeasible).
Following the cited formulation of Codato and Fischetti (2006) and Gleeson and Ryan (1990),
`IsMISDualFeasible` uses `\tilde{b}^\intercal \boldsymbol{\lambda} = -1` (equivalently
`\epsilon \sum_i \lambda_i = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Thermodynamic Subproblem (`SP`) and Minimal Infeasible Subsystems -/

/-- Feasibility of `(Δμ, μ)` in the parameterized thermodynamic subproblem associated with
stoichiometric matrix `S : Matrix m n ℝ`, internal reactions `ι : k ↪ n`, threshold `ε : ℝ`, and
master-problem indicator assignment `aMP : k → ℝ`. -/
def IsSubproblemFeasible {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  (∀ i : k, aMP i = 1 → Δμ i ≤ -ε) ∧ (∀ i : k, aMP i = 0 → ε ≤ Δμ i) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ

/-- Definitional equality for `IsSubproblemFeasible`. -/
lemma isSubproblemFeasible_def {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP Δμ : k → ℝ) (μ : m → ℝ) :
    IsSubproblemFeasible S ι ε aMP Δμ μ =
      ((∀ i : k, aMP i = 1 → Δμ i ≤ -ε) ∧ (∀ i : k, aMP i = 0 → ε ≤ Δμ i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) := rfl

/-- Unfolding characterization of `IsSubproblemFeasible`. -/
@[simp, grind =]
lemma isSubproblemFeasible_iff {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP Δμ : k → ℝ} {μ : m → ℝ} :
    IsSubproblemFeasible S ι ε aMP Δμ μ ↔
      (∀ i : k, aMP i = 1 → Δμ i ≤ -ε) ∧ (∀ i : k, aMP i = 0 → ε ≤ Δμ i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ := Iff.rfl

/-- Elimination of `Δμ` from `IsSubproblemFeasible` at fixed metabolite potentials `μ : m → ℝ`. -/
theorem exists_isSubproblemFeasible_iff {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) (μ : m → ℝ) :
    (∃ Δμ : k → ℝ, IsSubproblemFeasible S ι ε aMP Δμ μ) ↔
      (∀ i : k, aMP i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
        (∀ i : k, aMP i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i) :=
  ⟨fun ⟨_, h1, h0, rfl⟩ ↦ ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨(internalMatrix S ι)ᵀ *ᵥ μ, h1, h0, rfl⟩⟩

/-- Positive rescaling of `(Δμ, μ)` maps `IsSubproblemFeasible` at threshold `ε₁ > 0` to threshold
`ε₂ > 0` for the same indicator assignment `aMP`. -/
theorem isSubproblemFeasible_rescale {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε₁ ε₂ : ℝ} {aMP Δμ : k → ℝ} {μ : m → ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h : IsSubproblemFeasible S ι ε₁ aMP Δμ μ) :
    IsSubproblemFeasible S ι ε₂ aMP ((ε₂ / ε₁) • Δμ) ((ε₂ / ε₁) • μ) := by
  have ht : 0 < ε₂ / ε₁ := div_pos hε₂ hε₁
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, by rw [h.2.2, Matrix.mulVec_smul]⟩
  · change (ε₂ / ε₁) * Δμ i ≤ -ε₂
    calc
      (ε₂ / ε₁) * Δμ i ≤ (ε₂ / ε₁) * (-ε₁) := mul_le_mul_of_nonneg_left (h.1 i hi) ht.le
      _ = -ε₂ := by rw [mul_neg, div_mul_cancel₀ _ hε₁.ne']
  · change ε₂ ≤ (ε₂ / ε₁) * Δμ i
    calc
      ε₂ = (ε₂ / ε₁) * ε₁ := (div_mul_cancel₀ _ hε₁.ne').symm
      _ ≤ (ε₂ / ε₁) * Δμ i := mul_le_mul_of_nonneg_left (h.2.1 i hi) ht.le

/-- Any FBA-feasible flux `v` compatible with a binary indicator vector `aMP` that admits a
feasible thermodynamic subproblem solution `(Δμ, μ)` is feasible for disjunctive `ll-FBA`. -/
theorem isLooplessFeasible_of_isSubproblemFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {aMP Δμ : k → ℝ} {μ : m → ℝ}
    (hfba : IsFBAFeasible S l u v) (ha : Optimization.IsBinaryVec aMP)
    (hv1 : ∀ i : k, aMP i = 1 → 0 ≤ v (ι i)) (hv0 : ∀ i : k, aMP i = 0 → v (ι i) ≤ 0)
    (hsp : IsSubproblemFeasible S ι ε aMP Δμ μ) :
    IsLooplessFeasible S ι l u ε v Δμ μ := by
  rw [isLooplessFeasible_iff]
  refine ⟨hfba, fun i ↦ ?_, hsp.2.2⟩
  rcases (Optimization.isBinary_iff (aMP i)).mp (Optimization.isBinaryVec_iff.mp ha i) with h0 | h1
  · exact Or.inr ⟨hv0 i h0, hsp.2.1 i h0⟩
  · exact Or.inl ⟨hv1 i h1, hsp.1 i h1⟩

/-- Conversely, every disjunctive `ll-FBA` feasible triple `(v, Δμ, μ)` induces a binary indicator
assignment `aMP : k → ℝ` compatible with `v` for which `(Δμ, μ)` solves the subproblem. -/
theorem exists_binary_isSubproblemFeasible_of_isLooplessFeasible {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ}
    {Δμ : k → ℝ} {μ : m → ℝ} (h : IsLooplessFeasible S ι l u ε v Δμ μ) :
    ∃ aMP : k → ℝ, Optimization.IsBinaryVec aMP ∧
      (∀ i : k, aMP i = 1 → 0 ≤ v (ι i)) ∧ (∀ i : k, aMP i = 0 → v (ι i) ≤ 0) ∧
      IsSubproblemFeasible S ι ε aMP Δμ μ := by
  classical
  rcases isLooplessFeasible_iff.mp h with ⟨_, hdisj, hμ⟩
  let aMP : k → ℝ := fun i ↦ if 0 ≤ v (ι i) ∧ Δμ i ≤ -ε then 1 else 0
  have h1 (i : k) (hi : aMP i = 1) : 0 ≤ v (ι i) ∧ Δμ i ≤ -ε := by
    simp only [aMP] at hi; split_ifs at hi with hc; exacts [hc, by norm_num at hi]
  have h0 (i : k) (hi : aMP i = 0) : v (ι i) ≤ 0 ∧ ε ≤ Δμ i := by
    simp only [aMP] at hi; split_ifs at hi with hc
    exacts [by norm_num at hi, (hdisj i).resolve_left hc]
  refine ⟨aMP, Optimization.isBinaryVec_iff.mpr fun i ↦ ?_, fun i hi ↦ (h1 i hi).1,
    fun i hi ↦ (h0 i hi).1, fun i hi ↦ (h1 i hi).2, fun i hi ↦ (h0 i hi).2, hμ⟩
  simp only [aMP]; split_ifs
  exacts [Optimization.isBinary_one, Optimization.isBinary_zero]

/-- Feasibility of the thermodynamic subproblem restricted to a finite subset `C : Finset k` of
internal reaction constraints. -/
def IsSubsystemFeasible {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP : k → ℝ) (C : Finset k) : Prop :=
  ∃ μ : m → ℝ, ∀ i ∈ C,
    (aMP i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
      (aMP i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i)

/-- Definitional equality for `IsSubsystemFeasible`. -/
lemma isSubsystemFeasible_def {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP : k → ℝ) (C : Finset k) :
    IsSubsystemFeasible S ι ε aMP C =
      (∃ μ : m → ℝ, ∀ i ∈ C,
        (aMP i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
          (aMP i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i)) := rfl

/-- Unfolding characterization of `IsSubsystemFeasible`. -/
@[simp, grind =]
lemma isSubsystemFeasible_iff {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C : Finset k} :
    IsSubsystemFeasible S ι ε aMP C ↔
      ∃ μ : m → ℝ, ∀ i ∈ C,
        (aMP i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
          (aMP i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i) := Iff.rfl

/-- An index subset `C : Finset k` is an infeasible subsystem of the thermodynamic subproblem when
no metabolite potential vector `μ : m → ℝ` satisfies the directional bounds on `C`. -/
def IsInfeasibleSubsystem {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP : k → ℝ) (C : Finset k) : Prop :=
  ¬ IsSubsystemFeasible S ι ε aMP C

/-- Definitional equality for `IsInfeasibleSubsystem`. -/
lemma isInfeasibleSubsystem_def {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ)
    (aMP : k → ℝ) (C : Finset k) :
    IsInfeasibleSubsystem S ι ε aMP C = ¬ IsSubsystemFeasible S ι ε aMP C := rfl

/-- Unfolding characterization of `IsInfeasibleSubsystem`. -/
@[simp, grind =]
lemma isInfeasibleSubsystem_iff {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C : Finset k} :
    IsInfeasibleSubsystem S ι ε aMP C ↔ ¬ IsSubsystemFeasible S ι ε aMP C := Iff.rfl

/-- A finite subset `C : Finset k` is a minimal infeasible subsystem (MIS) of the thermodynamic
subproblem if `C` is infeasible and every strict subset `C' ⊂ C` is feasible. -/
def IsMinimalInfeasibleSubsystem {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) (C : Finset k) : Prop :=
  IsInfeasibleSubsystem S ι ε aMP C ∧ ∀ C' : Finset k, C' ⊂ C → IsSubsystemFeasible S ι ε aMP C'

/-- Definitional equality for `IsMinimalInfeasibleSubsystem`. -/
lemma isMinimalInfeasibleSubsystem_def {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) (C : Finset k) :
    IsMinimalInfeasibleSubsystem S ι ε aMP C =
      (IsInfeasibleSubsystem S ι ε aMP C ∧
        ∀ C' : Finset k, C' ⊂ C → IsSubsystemFeasible S ι ε aMP C') := rfl

/-- Unfolding characterization of `IsMinimalInfeasibleSubsystem`. -/
@[simp, grind =]
lemma isMinimalInfeasibleSubsystem_iff {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C : Finset k} :
    IsMinimalInfeasibleSubsystem S ι ε aMP C ↔
      IsInfeasibleSubsystem S ι ε aMP C ∧
        ∀ C' : Finset k, C' ⊂ C → IsSubsystemFeasible S ι ε aMP C' := Iff.rfl

/-- The empty constraint subsystem `∅` is always feasible (witnessed by `μ = 0`). -/
theorem isSubsystemFeasible_empty {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) :
    IsSubsystemFeasible S ι ε aMP ∅ :=
  ⟨0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩

/-- The empty constraint subsystem `∅` is never infeasible. -/
theorem not_isInfeasibleSubsystem_empty {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) :
    ¬ IsInfeasibleSubsystem S ι ε aMP ∅ :=
  fun h ↦ h (isSubsystemFeasible_empty S ι ε aMP)

/-- Every infeasible subsystem `C` is nonempty. -/
theorem IsInfeasibleSubsystem.nonempty {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C : Finset k} (h : IsInfeasibleSubsystem S ι ε aMP C) :
    C.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact not_isInfeasibleSubsystem_empty S ι ε aMP h

/-- Every minimal infeasible subsystem is an infeasible subsystem. -/
theorem IsMinimalInfeasibleSubsystem.isInfeasibleSubsystem {m n k : Type*} [Fintype m]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ} {C : Finset k}
    (h : IsMinimalInfeasibleSubsystem S ι ε aMP C) :
    IsInfeasibleSubsystem S ι ε aMP C := h.1

/-- Every minimal infeasible subsystem `C` is nonempty. -/
theorem IsMinimalInfeasibleSubsystem.nonempty {m n k : Type*} [Fintype m] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ} {C : Finset k}
    (h : IsMinimalInfeasibleSubsystem S ι ε aMP C) :
    C.Nonempty := h.1.nonempty

/-- Subsystem feasibility is downward closed: if `C₂` is feasible and `C₁ ⊆ C₂`, then `C₁` is
feasible. -/
theorem IsSubsystemFeasible.mono {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C₁ C₂ : Finset k} (hsub : C₁ ⊆ C₂)
    (h : IsSubsystemFeasible S ι ε aMP C₂) :
    IsSubsystemFeasible S ι ε aMP C₁ :=
  let ⟨μ, hμ⟩ := h; ⟨μ, fun i hi ↦ hμ i (hsub hi)⟩

/-- Subsystem infeasibility is upward closed: if `C₁` is infeasible and `C₁ ⊆ C₂`, then `C₂` is
infeasible. -/
theorem IsInfeasibleSubsystem.mono {m n k : Type*} [Fintype m] {S : Matrix m n ℝ} {ι : k ↪ n}
    {ε : ℝ} {aMP : k → ℝ} {C₁ C₂ : Finset k} (hsub : C₁ ⊆ C₂)
    (h : IsInfeasibleSubsystem S ι ε aMP C₁) :
    IsInfeasibleSubsystem S ι ε aMP C₂ :=
  fun hfeas ↦ h (hfeas.mono hsub)

/-- Minimal infeasible subsystems form an antichain under inclusion: if `C₁` and `C₂` are minimal
infeasible subsystems with `C₁ ⊆ C₂`, then `C₁ = C₂`. -/
theorem IsMinimalInfeasibleSubsystem.eq_of_subset {m n k : Type*} [Fintype m] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ} {C₁ C₂ : Finset k}
    (h₁ : IsMinimalInfeasibleSubsystem S ι ε aMP C₁)
    (h₂ : IsMinimalInfeasibleSubsystem S ι ε aMP C₂) (hsub : C₁ ⊆ C₂) :
    C₁ = C₂ := by
  by_contra hne
  exact h₁.1 (h₂.2 C₁ (ssubset_of_subset_of_ne hsub hne))

/-- Subsystem feasibility on `Finset.univ` is equivalent to feasibility of the full thermodynamic
subproblem. -/
theorem isSubsystemFeasible_univ_iff {m n k : Type*} [Fintype m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    IsSubsystemFeasible S ι ε aMP Finset.univ ↔
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε aMP Δμ μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨(internalMatrix S ι)ᵀ *ᵥ μ, μ, fun i ↦ (hμ i (Finset.mem_univ i)).1,
      fun i ↦ (hμ i (Finset.mem_univ i)).2, rfl⟩
  · rintro ⟨_, μ, h1, h0, rfl⟩
    exact ⟨μ, fun i _ ↦ ⟨h1 i, h0 i⟩⟩

/-- Infeasibility of `Finset.univ` is equivalent to infeasibility of the full thermodynamic
subproblem. -/
theorem isInfeasibleSubsystem_univ_iff {m n k : Type*} [Fintype m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    IsInfeasibleSubsystem S ι ε aMP Finset.univ ↔
      ¬ ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε aMP Δμ μ := by
  rw [isInfeasibleSubsystem_iff, isSubsystemFeasible_univ_iff]

/-- Every finite infeasible subsystem `C : Finset k` contains a minimal infeasible subsystem
`C₀ ⊆ C`, proved by strong induction on `C.card`. -/
theorem exists_isMinimalInfeasibleSubsystem_of_infeasible {m n k : Type*} [Fintype m]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ} {C : Finset k}
    (h : IsInfeasibleSubsystem S ι ε aMP C) :
    ∃ C₀ ⊆ C, IsMinimalInfeasibleSubsystem S ι ε aMP C₀ := by
  classical
  suffices ∀ (c : ℕ) (D : Finset k), D.card = c → IsInfeasibleSubsystem S ι ε aMP D →
      ∃ C₀ ⊆ D, IsMinimalInfeasibleSubsystem S ι ε aMP C₀ from this C.card C rfl h
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro D hcard hD
    by_cases hmin : ∀ C' : Finset k, C' ⊂ D → IsSubsystemFeasible S ι ε aMP C'
    · exact ⟨D, Finset.Subset.refl _, hD, hmin⟩
    · push Not at hmin
      obtain ⟨C', hC'D, hC'inf⟩ := hmin
      obtain ⟨C₀, hC₀C', hC₀min⟩ := ih C'.card (hcard ▸ Finset.card_lt_card hC'D) C' rfl hC'inf
      exact ⟨C₀, hC₀C'.trans hC'D.subset, hC₀min⟩

/-- Whenever the full thermodynamic subproblem is infeasible over a finite internal reaction index
type `k`, there exists at least one minimal infeasible subsystem. -/
theorem exists_isMinimalInfeasibleSubsystem_of_subproblem_infeasible {m n k : Type*}
    [Fintype m] [Finite k] {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ}
    (h : ¬ ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε aMP Δμ μ) :
    ∃ C : Finset k, IsMinimalInfeasibleSubsystem S ι ε aMP C := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨C₀, _, hmin⟩ := exists_isMinimalInfeasibleSubsystem_of_infeasible
    ((isInfeasibleSubsystem_univ_iff S ι ε aMP).mpr h)
  exact ⟨C₀, hmin⟩

/-! ### 2. Standard Primal Inequality Form -/

/-- Sign-adjusted primal constraint matrix `subproblemMatrix S ι aMP : Matrix k m ℝ` whose `i`-th
row equals column `ι i` of `S` when `aMP i = 1` and its negation `-S · (ι i)` otherwise. -/
noncomputable def subproblemMatrix {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n)
    (aMP : k → ℝ) : Matrix k m ℝ :=
  Matrix.of fun i r ↦
    @ite ℝ (aMP i = 1) (Classical.propDecidable _) (S r (ι i)) (-S r (ι i))

/-- Definitional equality for `subproblemMatrix`. -/
lemma subproblemMatrix_def {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n) (aMP : k → ℝ) :
    subproblemMatrix S ι aMP =
      Matrix.of fun i r ↦
        @ite ℝ (aMP i = 1) (Classical.propDecidable _) (S r (ι i)) (-S r (ι i)) := rfl

/-- Entrywise evaluation of `subproblemMatrix S ι aMP`. -/
@[simp, grind =]
lemma subproblemMatrix_apply {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n) (aMP : k → ℝ)
    (i : k) (r : m) :
    subproblemMatrix S ι aMP i r =
      @ite ℝ (aMP i = 1) (Classical.propDecidable _) (S r (ι i)) (-S r (ι i)) := rfl

/-- Coordinatewise action of `subproblemMatrix S ι aMP` on metabolite potentials `μ : m → ℝ`
expressed via `(internalMatrix S ι)ᵀ *ᵥ μ`. -/
theorem subproblemMatrix_mulVec_apply {m n k : Type*} [Fintype m] (S : Matrix m n ℝ) (ι : k ↪ n)
    (aMP : k → ℝ) (μ : m → ℝ) (i : k) :
    (subproblemMatrix S ι aMP *ᵥ μ) i =
      @ite ℝ (aMP i = 1) (Classical.propDecidable _)
        (((internalMatrix S ι)ᵀ *ᵥ μ) i) (-((internalMatrix S ι)ᵀ *ᵥ μ) i) := by
  split_ifs with hi
  · simp [Matrix.mulVec, dotProduct, hi]
  · simp [Matrix.mulVec, dotProduct, hi, Finset.sum_neg_distrib]

/-- Constant right-hand side vector `fun _ ↦ -ε` of the primal subproblem inequality system. -/
def subproblemRHS (k : Type*) (ε : ℝ) : k → ℝ := fun _ ↦ -ε

/-- Definitional equality for `subproblemRHS`. -/
lemma subproblemRHS_def (k : Type*) (ε : ℝ) : subproblemRHS k ε = fun _ ↦ -ε := rfl

/-- Coordinatewise evaluation of `subproblemRHS k ε`. -/
@[simp, grind =]
lemma subproblemRHS_apply (k : Type*) (ε : ℝ) (i : k) : subproblemRHS k ε i = -ε := rfl

/-- Dot product of `subproblemRHS k ε` with any multiplier vector `lam : k → ℝ` equals
`-ε * ∑ i, lam i`. -/
private lemma subproblemRHS_dotProduct {k : Type*} [Fintype k] (ε : ℝ) (lam : k → ℝ) :
    subproblemRHS k ε ⬝ᵥ lam = -ε * ∑ i : k, lam i := by
  simp [dotProduct, Finset.mul_sum]

/-- For a binary master indicator vector `aMP : k → ℝ`, metabolite potentials `μ : m → ℝ` solve the
thermodynamic subproblem if and only if `subproblemMatrix S ι aMP *ᵥ μ ≤ subproblemRHS k ε`. -/
theorem isSubproblemFeasible_iff_subproblemMatrix_mulVec_le {m n k : Type*} [Fintype m]
    (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ) {aMP : k → ℝ} (ha : Optimization.IsBinaryVec aMP)
    (μ : m → ℝ) :
    (∃ Δμ : k → ℝ, IsSubproblemFeasible S ι ε aMP Δμ μ) ↔
      subproblemMatrix S ι aMP *ᵥ μ ≤ subproblemRHS k ε := by
  rw [exists_isSubproblemFeasible_iff, Pi.le_def]
  constructor
  · rintro ⟨h1, h0⟩ i
    rw [subproblemMatrix_mulVec_apply, subproblemRHS_apply]
    rcases (Optimization.isBinary_iff (aMP i)).mp (Optimization.isBinaryVec_iff.mp ha i) with
      hi0 | hi1
    · have hne : aMP i ≠ 1 := by linarith
      simp only [hne, ↓reduceIte, neg_le_neg_iff]
      exact h0 i hi0
    · simp only [hi1, ↓reduceIte]
      exact h1 i hi1
  · intro hle
    refine ⟨fun i hi1 ↦ ?_, fun i hi0 ↦ ?_⟩
    · have hi := hle i
      rw [subproblemMatrix_mulVec_apply, subproblemRHS_apply] at hi
      simpa [hi1] using hi
    · have hi := hle i
      have hne : aMP i ≠ 1 := by linarith
      rw [subproblemMatrix_mulVec_apply, subproblemRHS_apply] at hi
      simp only [hne, ↓reduceIte, neg_le_neg_iff] at hi
      exact hi

/-- For a binary master indicator vector `aMP : k → ℝ`, subsystem feasibility on `C : Finset k` is
equivalent to solvability of `(subproblemMatrix S ι aMP *ᵥ μ) i ≤ -ε` for all `i ∈ C`. -/
theorem isSubsystemFeasible_iff_subproblemMatrix_le_on {m n k : Type*} [Fintype m]
    (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ) {aMP : k → ℝ} (ha : Optimization.IsBinaryVec aMP)
    (C : Finset k) :
    IsSubsystemFeasible S ι ε aMP C ↔
      ∃ μ : m → ℝ, ∀ i ∈ C, (subproblemMatrix S ι aMP *ᵥ μ) i ≤ -ε := by
  rw [isSubsystemFeasible_iff]
  refine exists_congr fun μ ↦ forall₂_congr fun i _ ↦ ?_
  rw [subproblemMatrix_mulVec_apply]
  rcases (Optimization.isBinary_iff (aMP i)).mp (Optimization.isBinaryVec_iff.mp ha i) with
    hi0 | hi1
  · simp only [hi0, zero_ne_one, false_implies, true_and, true_implies, ↓reduceIte,
      neg_le_neg_iff]
  · simp only [hi1, one_ne_zero, false_implies, and_true, true_implies, ↓reduceIte]

/-! ### 3. Printed vs. Repaired Dual MIS Linear Program -/

/-- Feasibility in the `+1`-normalized dual system `(subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0`,
`0 ≤ lam`, and `subproblemRHS k ε ⬝ᵥ lam = 1` as literally printed in the source text. -/
def IsPrintedMISDualFeasible {m n k : Type*} [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP lam : k → ℝ) : Prop :=
  (subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = 1

/-- Definitional equality for `IsPrintedMISDualFeasible`. -/
lemma isPrintedMISDualFeasible_def {m n k : Type*} [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP lam : k → ℝ) :
    IsPrintedMISDualFeasible S ι ε aMP lam =
      ((subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = 1) := rfl

/-- Unfolding characterization of `IsPrintedMISDualFeasible`. -/
@[simp, grind =]
lemma isPrintedMISDualFeasible_iff {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} :
    IsPrintedMISDualFeasible S ι ε aMP lam ↔
      (subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = 1 := Iff.rfl

/-- For every positive threshold `0 < ε`, the `+1`-normalized dual system
`IsPrintedMISDualFeasible S ι ε aMP` has no feasible solution `lam : k → ℝ`, because `0 ≤ lam`
forces `subproblemRHS k ε ⬝ᵥ lam = -ε * ∑ i, lam i ≤ 0 < 1`. -/
theorem not_exists_isPrintedMISDualFeasible_of_pos {m n k : Type*} [Fintype k]
    (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) (aMP : k → ℝ) :
    ¬ ∃ lam : k → ℝ, IsPrintedMISDualFeasible S ι ε aMP lam := by
  rintro ⟨lam, _, hlam, hdot⟩
  have hsum : 0 ≤ ∑ i : k, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  have hnonpos : subproblemRHS k ε ⬝ᵥ lam ≤ 0 := by
    rw [subproblemRHS_dotProduct]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hsum
  linarith

/-- Feasibility in the Gleeson–Ryan / Codato–Fischetti MIS dual linear program:
`(subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0`, `0 ≤ lam`, and `subproblemRHS k ε ⬝ᵥ lam = -1`. -/
def IsMISDualFeasible {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP lam : k → ℝ) : Prop :=
  (subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = -1

/-- Definitional equality for `IsMISDualFeasible`. -/
lemma isMISDualFeasible_def {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP lam : k → ℝ) :
    IsMISDualFeasible S ι ε aMP lam =
      ((subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = -1) := rfl

/-- Unfolding characterization of `IsMISDualFeasible`. -/
@[simp, grind =]
lemma isMISDualFeasible_iff {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} :
    IsMISDualFeasible S ι ε aMP lam ↔
      (subproblemMatrix S ι aMP)ᵀ *ᵥ lam = 0 ∧ 0 ≤ lam ∧ subproblemRHS k ε ⬝ᵥ lam = -1 := Iff.rfl

/-- The Gleeson–Ryan MIS dual polyhedron `{lam : k → ℝ | IsMISDualFeasible S ι ε aMP lam}`. -/
def misDualPolyhedron {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n)
    (ε : ℝ) (aMP : k → ℝ) : Set (k → ℝ) :=
  {lam | IsMISDualFeasible S ι ε aMP lam}

/-- Definitional equality for `misDualPolyhedron`. -/
lemma misDualPolyhedron_def {m n k : Type*} [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    misDualPolyhedron S ι ε aMP = {lam | IsMISDualFeasible S ι ε aMP lam} := rfl

/-- Membership characterization of `misDualPolyhedron`. -/
@[simp, grind =]
lemma mem_misDualPolyhedron_iff {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} :
    lam ∈ misDualPolyhedron S ι ε aMP ↔ IsMISDualFeasible S ι ε aMP lam := Iff.rfl

/-- Any dual feasible vector `lam` forces `0 < ε`. -/
lemma IsMISDualFeasible.pos_eps {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (h : IsMISDualFeasible S ι ε aMP lam) :
    0 < ε := by
  by_contra hle
  push Not at hle
  have hsum : 0 ≤ ∑ i : k, lam i := Finset.sum_nonneg fun i _ ↦ h.2.1 i
  have hnonneg : 0 ≤ subproblemRHS k ε ⬝ᵥ lam := by
    rw [subproblemRHS_dotProduct]
    exact mul_nonneg (neg_nonneg.mpr hle) hsum
  linarith [h.2.2]

/-- Every dual feasible vector `lam` has coordinate sum `∑ i, lam i = ε⁻¹`. -/
theorem IsMISDualFeasible.sum_eq_inv {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (h : IsMISDualFeasible S ι ε aMP lam) :
    ∑ i : k, lam i = ε⁻¹ := by
  have hdot := h.2.2
  rw [subproblemRHS_dotProduct] at hdot
  have hmul : ε * ∑ i : k, lam i = 1 := by linarith
  exact eq_inv_of_mul_eq_one_right hmul

/-- Every dual feasible vector `lam` is nonzero. -/
lemma IsMISDualFeasible.ne_zero {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (h : IsMISDualFeasible S ι ε aMP lam) :
    lam ≠ 0 := by
  rintro rfl
  have hdot := h.2.2
  simp only [dotProduct_zero] at hdot
  norm_num at hdot

/-- Every coordinate of a dual feasible vector `lam` satisfies `lam i ≤ ε⁻¹`. -/
theorem IsMISDualFeasible.le_inv {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (h : IsMISDualFeasible S ι ε aMP lam) (i : k) :
    lam i ≤ ε⁻¹ := by
  rw [← h.sum_eq_inv]
  exact Finset.single_le_sum (fun j _ ↦ h.2.1 j) (Finset.mem_univ i)

/-- Finite support `{i : k | lam i ≠ 0}` of a dual multiplier vector `lam : k → ℝ`. -/
noncomputable def dualSupport {k : Type*} [Fintype k] (lam : k → ℝ) : Finset k :=
  @Finset.filter k (fun i ↦ lam i ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional equality for `dualSupport`. -/
lemma dualSupport_def {k : Type*} [Fintype k] (lam : k → ℝ) :
    dualSupport lam = @Finset.filter k (fun i ↦ lam i ≠ 0) (Classical.decPred _) Finset.univ := rfl

/-- An index `i : k` belongs to `dualSupport lam` if and only if `lam i ≠ 0`. -/
@[simp, grind =]
lemma mem_dualSupport_iff {k : Type*} [Fintype k] {lam : k → ℝ} {i : k} :
    i ∈ dualSupport lam ↔ lam i ≠ 0 := by
  simp [dualSupport]

/-- An index `i : k` is outside `dualSupport lam` if and only if `lam i = 0`. -/
private lemma notMem_dualSupport_iff {k : Type*} [Fintype k] {lam : k → ℝ} {i : k} :
    i ∉ dualSupport lam ↔ lam i = 0 := by
  simp

/-- For a nonnegative vector `lam`, every coordinate in `dualSupport lam` is strictly positive. -/
private lemma pos_of_mem_dualSupport {k : Type*} [Fintype k] {lam : k → ℝ} (h0 : 0 ≤ lam) {i : k}
    (hi : i ∈ dualSupport lam) :
    0 < lam i :=
  lt_of_le_of_ne (h0 i) (mem_dualSupport_iff.mp hi).symm

/-- `dualSupport lam` is empty if and only if `lam = 0`. -/
theorem dualSupport_eq_empty_iff {k : Type*} [Fintype k] {lam : k → ℝ} :
    dualSupport lam = ∅ ↔ lam = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff]
  exact forall_congr' fun i ↦ notMem_dualSupport_iff

/-- Summing `lam` over any `C : Finset k` containing `dualSupport lam` equals the full sum over
`k`. -/
private lemma sum_eq_sum_of_dualSupport_subset {k : Type*} [Fintype k] {lam : k → ℝ}
    {C : Finset k} (hsub : dualSupport lam ⊆ C) :
    ∑ i ∈ C, lam i = ∑ i : k, lam i :=
  Finset.sum_subset (Finset.subset_univ C) fun _ _ hiC ↦
    notMem_dualSupport_iff.mp fun hisupp ↦ hiC (hsub hisupp)

/-- Every dual feasible vector `lam ∈ misDualPolyhedron S ι ε aMP` has nonempty `dualSupport`. -/
theorem IsMISDualFeasible.dualSupport_nonempty {m n k : Type*} [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ}
    (h : IsMISDualFeasible S ι ε aMP lam) :
    (dualSupport lam).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  exact fun hemp ↦ h.ne_zero (dualSupport_eq_empty_iff.mp hemp)

/-- Greedy MIS diversification weight vector setting coordinate `r` to `0` and all other
coordinates to `1`. -/
noncomputable def misSearchWeight {k : Type*} (r : k) : k → ℝ :=
  fun i ↦ @ite ℝ (i = r) (Classical.propDecidable _) 0 1

/-- Definitional equality for `misSearchWeight`. -/
lemma misSearchWeight_def {k : Type*} (r : k) :
    misSearchWeight r = fun i ↦ @ite ℝ (i = r) (Classical.propDecidable _) 0 1 := rfl

/-- Coordinatewise evaluation of `misSearchWeight r`. -/
@[simp, grind =]
lemma misSearchWeight_apply {k : Type*} (r i : k) :
    misSearchWeight r i = @ite ℝ (i = r) (Classical.propDecidable _) 0 1 := rfl

/-- `misSearchWeight r` vanishes at `r`. -/
lemma misSearchWeight_self {k : Type*} (r : k) : misSearchWeight r r = 0 := by
  simp

/-- `misSearchWeight r` equals `1` away from `r`. -/
lemma misSearchWeight_of_ne {k : Type*} {r i : k} (h : i ≠ r) : misSearchWeight r i = 1 := by
  simp [h]

/-- On `misDualPolyhedron S ι ε aMP`, the linear objective `misSearchWeight r ⬝ᵥ lam` equals
`ε⁻¹ - lam r`, so maximizing `misSearchWeight r ⬝ᵥ lam` minimizes `lam r`. -/
theorem misSearchWeight_dotProduct_eq_inv_sub {m n k : Type*} [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ}
    (hlam : lam ∈ misDualPolyhedron S ι ε aMP) (r : k) :
    misSearchWeight r ⬝ᵥ lam = ε⁻¹ - lam r := by
  classical
  have hsum : misSearchWeight r ⬝ᵥ lam + lam r = ∑ i : k, lam i := by
    have hadd : (∑ i : k, misSearchWeight r i * lam i) +
        (∑ i : k, (if i = r then (1 : ℝ) else 0) * lam i) = ∑ i : k, lam i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [misSearchWeight_apply]
      split_ifs <;> ring
    have hsingle : (∑ i : k, (if i = r then (1 : ℝ) else 0) * lam i) = lam r := by
      simp
    simpa [dotProduct, hsingle] using hadd
  rw [← hlam.sum_eq_inv, ← hsum]
  ring

/-! ### 4. Farkas Infeasibility Duality, Polyhedrality, Compactness, and Vertex Attainment -/

/-- For a binary master indicator vector `aMP`, the support `dualSupport lam` of every dual
feasible vector `lam ∈ misDualPolyhedron S ι ε aMP` is an infeasible subsystem. -/
theorem isInfeasibleSubsystem_dualSupport {m n k : Type*} [Fintype m] [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (ha : Optimization.IsBinaryVec aMP)
    (hlam : lam ∈ misDualPolyhedron S ι ε aMP) :
    IsInfeasibleSubsystem S ι ε aMP (dualSupport lam) := by
  rw [isInfeasibleSubsystem_iff, isSubsystemFeasible_iff_subproblemMatrix_le_on S ι ε ha]
  rintro ⟨μ, hμ⟩
  have hterm : ∀ i : k, lam i * (subproblemMatrix S ι aMP *ᵥ μ) i ≤ lam i * (-ε) := fun i ↦ by
    by_cases hi : i ∈ dualSupport lam
    · exact mul_le_mul_of_nonneg_left (hμ i hi) (hlam.2.1 i)
    · rw [notMem_dualSupport_iff.mp hi, zero_mul, zero_mul]
  have hle : lam ⬝ᵥ (subproblemMatrix S ι aMP *ᵥ μ) ≤ subproblemRHS k ε ⬝ᵥ lam := by
    calc
      lam ⬝ᵥ (subproblemMatrix S ι aMP *ᵥ μ)
          = ∑ i : k, lam i * (subproblemMatrix S ι aMP *ᵥ μ) i := rfl
      _ ≤ ∑ i : k, lam i * (-ε) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = subproblemRHS k ε ⬝ᵥ lam := by
        simp [dotProduct, mul_comm]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hlam.1, zero_dotProduct, hlam.2.2] at hle
  norm_num at hle

/-- **Farkas subsystem infeasibility theorem.** For `0 < ε` and binary `aMP : k → ℝ`, a finite
subsystem `C : Finset k` is infeasible if and only if there exists a dual feasible vector
`lam ∈ misDualPolyhedron S ι ε aMP` with `dualSupport lam ⊆ C`. -/
theorem isInfeasibleSubsystem_iff_exists_mem_misDualPolyhedron {m n k : Type*}
    [Fintype m] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) (C : Finset k) :
    IsInfeasibleSubsystem S ι ε aMP C ↔
      ∃ lam ∈ misDualPolyhedron S ι ε aMP, dualSupport lam ⊆ C := by
  classical
  constructor
  · intro hinf
    rw [isInfeasibleSubsystem_iff, isSubsystemFeasible_iff_subproblemMatrix_le_on S ι ε ha] at hinf
    let D : Matrix C m ℝ := (subproblemMatrix S ι aMP).submatrix Subtype.val id
    let d : C → ℝ := fun _ ↦ -ε
    have hno : ¬ ∃ μ : m → ℝ, D *ᵥ μ ≤ d := by
      rintro ⟨μ, hDμ⟩
      exact hinf ⟨μ, fun i hi ↦ hDμ ⟨i, hi⟩⟩
    rw [D.exists_mulVec_le_iff_not_exists_dual d, Classical.not_not] at hno
    obtain ⟨w, hw0, hDw, hwd⟩ := hno
    have hwd_eq : w ⬝ᵥ d = -ε * ∑ j : C, w j := by
      simp only [d, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hSw_pos : 0 < ∑ j : C, w j := by
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ -ε * ∑ j : C, w j :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) hle
      linarith [hwd, hwd_eq]
    let c : ℝ := (ε * ∑ j : C, w j)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos hε hSw_pos)
    let lam : k → ℝ := fun i ↦ if hi : i ∈ C then c * w ⟨i, hi⟩ else 0
    have hsum_lam : ∑ i : k, lam i = c * ∑ j : C, w j := by
      calc
        ∑ i : k, lam i = ∑ i ∈ C, lam i := by
          refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi ↦ ?_).symm
          simp [lam, hi]
        _ = ∑ j : C, c * w j := by
          rw [← Finset.sum_attach C]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [lam, j.2]
        _ = c * ∑ j : C, w j := (Finset.mul_sum _ _ _).symm
    refine ⟨lam, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext r
      have hr : (Dᵀ *ᵥ w) r = 0 := congrFun hDw r
      have hsum_r : ((subproblemMatrix S ι aMP)ᵀ *ᵥ lam) r = c * (Dᵀ *ᵥ w) r := by
        calc
          ((subproblemMatrix S ι aMP)ᵀ *ᵥ lam) r
              = ∑ i : k, subproblemMatrix S ι aMP i r * lam i := by
                simp [Matrix.mulVec, dotProduct]
          _ = ∑ i ∈ C, subproblemMatrix S ι aMP i r * lam i := by
                refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi ↦ ?_).symm
                simp [lam, hi]
          _ = ∑ j : C, subproblemMatrix S ι aMP j.1 r * (c * w j) := by
                rw [← Finset.sum_attach C]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp [lam, j.2]
          _ = c * (Dᵀ *ᵥ w) r := by
                simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  Matrix.submatrix_apply, id_eq, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Pi.zero_apply, hsum_r, hr, mul_zero]
    · intro i
      simp only [lam]
      split_ifs with hi
      · exact mul_nonneg hc_pos.le (hw0 ⟨i, hi⟩)
      · exact le_rfl
    · rw [subproblemRHS_dotProduct, hsum_lam]
      have hmul : ε * (c * ∑ j : C, w j) = 1 := by
        dsimp [c]
        have hne : ε * ∑ j : C, w j ≠ 0 := (mul_pos hε hSw_pos).ne'
        calc
          ε * ((ε * ∑ j : C, w j)⁻¹ * ∑ j : C, w j)
              = (ε * ∑ j : C, w j) * (ε * ∑ j : C, w j)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hne
      linarith
    · intro i hi
      by_contra hnotC
      exact (mem_dualSupport_iff.mp hi) (by simp [lam, hnotC])
  · rintro ⟨lam, hlam, hsupp⟩
    exact (isInfeasibleSubsystem_dualSupport ha hlam).mono hsupp

/-- **Farkas subproblem infeasibility equivalence.** For `0 < ε` and binary `aMP : k → ℝ`, the
thermodynamic subproblem is infeasible if and only if `misDualPolyhedron S ι ε aMP` is nonempty. -/
theorem infeasible_subproblem_iff_misDualPolyhedron_nonempty {m n k : Type*}
    [Fintype m] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) :
    (¬ ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsSubproblemFeasible S ι ε aMP Δμ μ) ↔
      (misDualPolyhedron S ι ε aMP).Nonempty := by
  rw [← isInfeasibleSubsystem_univ_iff,
    isInfeasibleSubsystem_iff_exists_mem_misDualPolyhedron S ι hε ha Finset.univ]
  exact ⟨fun ⟨lam, hlam, _⟩ ↦ ⟨lam, hlam⟩, fun ⟨lam, hlam⟩ ↦ ⟨lam, hlam, Finset.subset_univ _⟩⟩

/-- Finite half-space polyhedron realization of `misDualPolyhedron S ι ε aMP`. -/
theorem misDualPolyhedron_eq_halfspacePolyhedron {m n k : Type*} [Finite m] [Fintype k]
    (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    ∃ (M_idx : Type) (_ : Fintype M_idx) (A : Matrix M_idx k ℝ) (b : M_idx → ℝ),
      misDualPolyhedron S ι ε aMP = A.halfspacePolyhedron b := by
  classical
  let _ := Fintype.ofFinite m
  let idx := (m ⊕ m) ⊕ (k ⊕ (Unit ⊕ Unit))
  let A₀ : Matrix idx k ℝ := Matrix.of fun row i ↦
    match row with
    | Sum.inl (Sum.inl r) => subproblemMatrix S ι aMP i r
    | Sum.inl (Sum.inr r) => -subproblemMatrix S ι aMP i r
    | Sum.inr (Sum.inl j) => if j = i then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl ())) => subproblemRHS k ε i
    | Sum.inr (Sum.inr (Sum.inr ())) => -subproblemRHS k ε i
  let b₀ : idx → ℝ := fun row ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl ())) => -1
    | Sum.inr (Sum.inr (Sum.inr ())) => 1
  have hA₀_pos (lam : k → ℝ) (r : m) :
      (A₀ *ᵥ lam) (Sum.inl (Sum.inl r)) = ((subproblemMatrix S ι aMP)ᵀ *ᵥ lam) r := by
    simp [A₀, Matrix.mulVec, dotProduct]
  have hA₀_neg (lam : k → ℝ) (r : m) :
      (A₀ *ᵥ lam) (Sum.inl (Sum.inr r)) = -((subproblemMatrix S ι aMP)ᵀ *ᵥ lam) r := by
    simp [A₀, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hA₀_rhs_pos (lam : k → ℝ) :
      (A₀ *ᵥ lam) (Sum.inr (Sum.inr (Sum.inl ()))) = subproblemRHS k ε ⬝ᵥ lam := by
    simp [A₀, Matrix.mulVec, dotProduct]
  have hA₀_rhs_neg (lam : k → ℝ) :
      (A₀ *ᵥ lam) (Sum.inr (Sum.inr (Sum.inr ()))) = -(subproblemRHS k ε ⬝ᵥ lam) := by
    simp [A₀, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  let e := Fintype.equivFin idx
  refine ⟨Fin (Fintype.card idx), inferInstance, A₀.submatrix e.symm id, b₀ ∘ e.symm, ?_⟩
  have hA₀ : misDualPolyhedron S ι ε aMP = A₀.halfspacePolyhedron b₀ := by
    ext lam
    rw [mem_misDualPolyhedron_iff, isMISDualFeasible_iff, Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨hker, hnonneg, hnorm⟩ row
      rcases row with (r | r) | (j | (⟨⟩ | ⟨⟩))
      · rw [hA₀_pos, congrFun hker r]; simp [b₀]
      · rw [hA₀_neg, congrFun hker r]; simp [b₀]
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using neg_nonpos.mpr (hnonneg j)
      · rw [hA₀_rhs_pos, hnorm]
      · rw [hA₀_rhs_neg, hnorm]; simp [b₀]
    · intro h
      refine ⟨funext fun r ↦ le_antisymm ?_ ?_, fun j ↦ ?_, le_antisymm ?_ ?_⟩
      · simpa [hA₀_pos, b₀] using h (Sum.inl (Sum.inl r))
      · exact neg_nonpos.mp (by simpa [hA₀_neg, b₀] using h (Sum.inl (Sum.inr r)))
      · exact neg_nonpos.mp
          (by simpa [A₀, b₀, Matrix.mulVec, dotProduct] using h (Sum.inr (Sum.inl j)))
      · simpa [hA₀_rhs_pos, b₀] using h (Sum.inr (Sum.inr (Sum.inl ())))
      · have h1 : -(subproblemRHS k ε ⬝ᵥ lam) ≤ 1 := by
          simpa [hA₀_rhs_neg, b₀] using h (Sum.inr (Sum.inr (Sum.inr ())))
        linarith
  rw [hA₀]
  ext lam
  simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact ⟨fun h r ↦ h (e.symm r), fun h r ↦ by simpa using h (e r)⟩

/-- `misDualPolyhedron S ι ε aMP` is convex over `ℝ`. -/
theorem convex_misDualPolyhedron {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    Convex ℝ (misDualPolyhedron S ι ε aMP) := by
  obtain ⟨_, _, A, b, hP⟩ := misDualPolyhedron_eq_halfspacePolyhedron S ι ε aMP
  exact hP ▸ A.convex_halfspacePolyhedron b

/-- `misDualPolyhedron S ι ε aMP` is closed in `k → ℝ`. -/
theorem isClosed_misDualPolyhedron {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    IsClosed (misDualPolyhedron S ι ε aMP) := by
  obtain ⟨_, _, A, b, hP⟩ := misDualPolyhedron_eq_halfspacePolyhedron S ι ε aMP
  exact hP ▸ A.isClosed_halfspacePolyhedron b

/-- `misDualPolyhedron S ι ε aMP` is contained in the coordinate box `Set.Icc 0 (fun _ ↦ ε⁻¹)`. -/
theorem misDualPolyhedron_subset_Icc {m n k : Type*} [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    misDualPolyhedron S ι ε aMP ⊆ Set.Icc 0 (fun _ ↦ ε⁻¹) :=
  fun _ hlam ↦ ⟨hlam.2.1, fun i ↦ hlam.le_inv i⟩

/-- `misDualPolyhedron S ι ε aMP` is compact in `k → ℝ`. -/
theorem isCompact_misDualPolyhedron {m n k : Type*} [Finite m] [Fintype k] (S : Matrix m n ℝ)
    (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    IsCompact (misDualPolyhedron S ι ε aMP) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_misDualPolyhedron S ι ε aMP)
    (misDualPolyhedron_subset_Icc S ι ε aMP)

/-- `misDualPolyhedron S ι ε aMP` has finitely many extreme points. -/
theorem finite_extremePoints_misDualPolyhedron {m n k : Type*} [Finite m] [Fintype k]
    (S : Matrix m n ℝ) (ι : k ↪ n) (ε : ℝ) (aMP : k → ℝ) :
    (Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP)).Finite := by
  obtain ⟨_, _, A, b, hP⟩ := misDualPolyhedron_eq_halfspacePolyhedron S ι ε aMP
  exact hP ▸ Optimization.finite_extremePoints_halfspacePolyhedron A b

/-- **Vertex attainment for the MIS dual linear program.** Whenever
`misDualPolyhedron S ι ε aMP` is nonempty, every linear objective `x ↦ w ⬝ᵥ x` attains its maximum
over `misDualPolyhedron S ι ε aMP` at an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_misDualPolyhedron {m n k : Type*}
    [Finite m] [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ}
    (hne : (misDualPolyhedron S ι ε aMP).Nonempty) (w : k → ℝ) :
    ∃ lam ∈ Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP),
      IsMaxOn (fun x ↦ w ⬝ᵥ x) (misDualPolyhedron S ι ε aMP) lam := by
  let P := misDualPolyhedron S ι ε aMP
  have hComp : IsCompact P := isCompact_misDualPolyhedron S ι ε aMP
  let l : (k → ℝ) →L[ℝ] ℝ := ∑ i : k, w i • ContinuousLinearMap.proj i
  have hl_eq : ∀ x : k → ℝ, l x = w ⬝ᵥ x := fun x ↦ by simp [l, dotProduct]
  have hExp : IsExposed ℝ P {y ∈ P | ∀ z ∈ P, l z ≤ l y} := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨z, hzP, hzMax⟩ := hComp.exists_isMaxOn hne l.continuous.continuousOn
  obtain ⟨lam, hlamF⟩ :=
    (hExp.isCompact hComp).extremePoints_nonempty ⟨z, hzP, isMaxOn_iff.mp hzMax⟩
  refine ⟨lam, hExp.isExtreme.extremePoints_subset_extremePoints hlamF, isMaxOn_iff.mpr ?_⟩
  intro x hxP
  simpa only [hl_eq] using hlamF.1.2 x hxP

/-- **Vertex attainment for greedy MIS search weights.** For any reaction `r : k`, whenever
`misDualPolyhedron S ι ε aMP` is nonempty, `x ↦ misSearchWeight r ⬝ᵥ x` attains its maximum on
`misDualPolyhedron S ι ε aMP` at an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_misSearchWeight {m n k : Type*}
    [Finite m] [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP : k → ℝ}
    (hne : (misDualPolyhedron S ι ε aMP).Nonempty) (r : k) :
    ∃ lam ∈ Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP),
      IsMaxOn (fun x ↦ misSearchWeight r ⬝ᵥ x) (misDualPolyhedron S ι ε aMP) lam :=
  exists_mem_extremePoints_isMaxOn_misDualPolyhedron hne (misSearchWeight r)

/-! ### 5. Gleeson–Ryan Vertex–MIS Bijection Theorem -/

/-- **Gleeson–Ryan theorem (forward direction).** For `0 < ε` and binary `aMP : k → ℝ`, the support
`dualSupport lam` of every extreme point `lam` of `misDualPolyhedron S ι ε aMP` is a minimal
infeasible subsystem. -/
theorem isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints {m n k : Type*}
    [Fintype m] [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} (hε : 0 < ε)
    {aMP lam : k → ℝ} (ha : Optimization.IsBinaryVec aMP)
    (hext : lam ∈ Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP)) :
    IsMinimalInfeasibleSubsystem S ι ε aMP (dualSupport lam) := by
  have hlam : lam ∈ misDualPolyhedron S ι ε aMP := hext.1
  refine ⟨isInfeasibleSubsystem_dualSupport ha hlam, fun C' hC' ↦ ?_⟩
  by_contra hnotfeas
  have hinf : IsInfeasibleSubsystem S ι ε aMP C' := hnotfeas
  obtain ⟨η, hη, hη_supp⟩ :=
    (isInfeasibleSubsystem_iff_exists_mem_misDualPolyhedron S ι hε ha C').mp hinf
  obtain ⟨i₀, hi₀_lam, hi₀_notC'⟩ := Finset.exists_of_ssubset hC'
  have hη_i₀ : η i₀ = 0 := notMem_dualSupport_iff.mp fun hmem ↦ hi₀_notC' (hη_supp hmem)
  have hlam_i₀ : lam i₀ ≠ 0 := mem_dualSupport_iff.mp hi₀_lam
  let d : k → ℝ := η - lam
  have hd_ne : d ≠ 0 := fun h0 ↦ hlam_i₀ <| by
    have hi₀ : η i₀ - lam i₀ = 0 := congrFun h0 i₀
    linarith
  have hd_zero_off : ∀ i : k, i ∉ dualSupport lam → d i = 0 := fun i hi ↦ by
    have hli : lam i = 0 := notMem_dualSupport_iff.mp hi
    have hηi : η i = 0 := notMem_dualSupport_iff.mp fun hmem ↦ hi (hC'.subset (hη_supp hmem))
    simp [d, hli, hηi]
  have hd_ker : (subproblemMatrix S ι aMP)ᵀ *ᵥ d = 0 := by
    rw [Matrix.mulVec_sub, hη.1, hlam.1, sub_self]
  have hd_rhs : subproblemRHS k ε ⬝ᵥ d = 0 := by
    rw [dotProduct_sub, hη.2.2, hlam.2.2, sub_self]
  let S_ratio : ℝ := ∑ i : k, |d i| / lam i
  have hterm_nonneg : ∀ i : k, 0 ≤ |d i| / lam i := fun i ↦
    div_nonneg (abs_nonneg _) (hlam.2.1 i)
  have hS_nonneg : 0 ≤ S_ratio := Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  let t : ℝ := (1 + S_ratio)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have hpert_mem : ∀ s : ℝ, |s| ≤ t → lam + s • d ∈ misDualPolyhedron S ι ε aMP := fun s hs ↦ by
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hlam.1, hd_ker, smul_zero, add_zero]
    · change 0 ≤ lam i + s * d i
      by_cases hi : i ∈ dualSupport lam
      · have hpos : 0 < lam i := pos_of_mem_dualSupport hlam.2.1 hi
        have hle_S : |d i| / lam i ≤ S_ratio :=
          Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
        have hdiv : |d i| ≤ S_ratio * lam i := (div_le_iff₀ hpos).mp hle_S
        have ht_bound : t * |d i| ≤ lam i := by
          rw [inv_mul_le_iff₀ (by linarith : 0 < 1 + S_ratio)]
          linarith [abs_nonneg (d i)]
        have hs_bound : |s * d i| ≤ lam i := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ht_bound
        linarith [neg_abs_le (s * d i)]
      · rw [notMem_dualSupport_iff.mp hi, hd_zero_off i hi, mul_zero, add_zero]
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hlam.2.2, hd_rhs, mul_zero, add_zero]
  have hx₁ : lam + t • d ∈ misDualPolyhedron S ι ε aMP := hpert_mem t (abs_of_pos ht_pos).le
  have hx₂ : lam + (-t) • d ∈ misDualPolyhedron S ι ε aMP :=
    hpert_mem (-t) (by rw [abs_neg, abs_of_pos ht_pos])
  have hseg : lam ∈ openSegment ℝ (lam + t • d) (lam + (-t) • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq := hext.2 hx₁ hx₂ hseg
  exact hd_ne ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left ht_pos.ne')

/-- Any dual feasible vector `lam ∈ misDualPolyhedron S ι ε aMP` whose support is contained in a
minimal infeasible subsystem `C` has exact support `dualSupport lam = C`. -/
theorem dualSupport_eq_of_isMinimalInfeasibleSubsystem {m n k : Type*} [Fintype m] [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} {aMP lam : k → ℝ} (ha : Optimization.IsBinaryVec aMP)
    {C : Finset k} (hC : IsMinimalInfeasibleSubsystem S ι ε aMP C)
    (hlam : lam ∈ misDualPolyhedron S ι ε aMP) (hsupp : dualSupport lam ⊆ C) :
    dualSupport lam = C := by
  by_contra hne
  exact isInfeasibleSubsystem_dualSupport ha hlam (hC.2 (dualSupport lam)
    (ssubset_of_subset_of_ne hsupp hne))

/-- **Gleeson–Ryan theorem (converse and uniqueness).** For `0 < ε` and binary `aMP : k → ℝ`, every
minimal infeasible subsystem `C : Finset k` supports a unique vector
`lam ∈ misDualPolyhedron S ι ε aMP` with `dualSupport lam ⊆ C`. -/
theorem existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem {m n k : Type*}
    [Fintype m] [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} (hε : 0 < ε)
    {aMP : k → ℝ} (ha : Optimization.IsBinaryVec aMP) {C : Finset k}
    (hC : IsMinimalInfeasibleSubsystem S ι ε aMP C) :
    ∃! lam : k → ℝ, lam ∈ misDualPolyhedron S ι ε aMP ∧ dualSupport lam ⊆ C := by
  obtain ⟨lam₀, hlam₀, hsupp₀⟩ :=
    (isInfeasibleSubsystem_iff_exists_mem_misDualPolyhedron S ι hε ha C).mp hC.1
  refine ⟨lam₀, ⟨hlam₀, hsupp₀⟩, fun lam₁ ⟨hlam₁, hsupp₁⟩ ↦ ?_⟩
  by_contra hne
  have heq₀ : dualSupport lam₀ = C :=
    dualSupport_eq_of_isMinimalInfeasibleSubsystem ha hC hlam₀ hsupp₀
  have heq₁ : dualSupport lam₁ = C :=
    dualSupport_eq_of_isMinimalInfeasibleSubsystem ha hC hlam₁ hsupp₁
  have hsum₀ : ∑ i ∈ C, lam₀ i = ε⁻¹ :=
    (sum_eq_sum_of_dualSupport_subset hsupp₀).trans hlam₀.sum_eq_inv
  have hsum₁ : ∑ i ∈ C, lam₁ i = ε⁻¹ :=
    (sum_eq_sum_of_dualSupport_subset hsupp₁).trans hlam₁.sum_eq_inv
  have hex_lt : ∃ i₀ ∈ C, lam₁ i₀ < lam₀ i₀ := by
    by_contra hge
    push Not at hge
    obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hne
    have hj₀C : j₀ ∈ C := by
      by_contra hj₀_notC
      have h10 : lam₁ j₀ = 0 := notMem_dualSupport_iff.mp (heq₁.symm ▸ hj₀_notC)
      have h00 : lam₀ j₀ = 0 := notMem_dualSupport_iff.mp (heq₀.symm ▸ hj₀_notC)
      exact hj₀_ne (h10.trans h00.symm)
    have hlt_j₀ : lam₀ j₀ < lam₁ j₀ := lt_of_le_of_ne (hge j₀ hj₀C) hj₀_ne.symm
    have hsum_lt : ∑ i ∈ C, lam₀ i < ∑ i ∈ C, lam₁ i :=
      Finset.sum_lt_sum (fun i hi ↦ hge i hi) ⟨j₀, hj₀C, hlt_j₀⟩
    linarith
  obtain ⟨i₀, hi₀C, hi₀_lt⟩ := hex_lt
  have hCne : C.Nonempty := ⟨i₀, hi₀C⟩
  let α : ℝ := C.inf' hCne (fun i ↦ lam₁ i / lam₀ i)
  obtain ⟨i_min, hi_minC, hα_eq⟩ := Finset.exists_mem_eq_inf' hCne (fun i ↦ lam₁ i / lam₀ i)
  change α = lam₁ i_min / lam₀ i_min at hα_eq
  have hpos₀ : ∀ i ∈ C, 0 < lam₀ i := fun i hi ↦
    pos_of_mem_dualSupport hlam₀.2.1 (heq₀.symm ▸ hi)
  have hα_lt_one : α < 1 :=
    (Finset.inf'_le (fun i ↦ lam₁ i / lam₀ i) hi₀C).trans_lt
      ((div_lt_one (hpos₀ i₀ hi₀C)).mpr hi₀_lt)
  have hone_sub_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  let η : k → ℝ := (1 - α)⁻¹ • (lam₁ - α • lam₀)
  have hη_mem : η ∈ misDualPolyhedron S ι ε aMP := by
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hlam₁.1, hlam₀.1,
        smul_zero, sub_self, smul_zero]
    · change 0 ≤ (1 - α)⁻¹ * (lam₁ i - α * lam₀ i)
      refine mul_nonneg (inv_nonneg.mpr hone_sub_pos.le) ?_
      by_cases hiC : i ∈ C
      · have hle_div : α ≤ lam₁ i / lam₀ i := Finset.inf'_le _ hiC
        have hmul_le : α * lam₀ i ≤ lam₁ i := (le_div_iff₀ (hpos₀ i hiC)).mp hle_div
        linarith
      · have h10 : lam₁ i = 0 := notMem_dualSupport_iff.mp (heq₁.symm ▸ hiC)
        have h00 : lam₀ i = 0 := notMem_dualSupport_iff.mp (heq₀.symm ▸ hiC)
        simp [h10, h00]
    · rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hlam₁.2.2, hlam₀.2.2]
      have hcalc : -1 - α * (-1) = -(1 - α) := by ring
      rw [hcalc, mul_neg, inv_mul_cancel₀ hone_sub_pos.ne']
  have hη_supp_sub : dualSupport η ⊆ C := fun i hi ↦ by
    by_contra hiC
    have h10 : lam₁ i = 0 := notMem_dualSupport_iff.mp (heq₁.symm ▸ hiC)
    have h00 : lam₀ i = 0 := notMem_dualSupport_iff.mp (heq₀.symm ▸ hiC)
    exact (mem_dualSupport_iff.mp hi) (by simp [η, h10, h00])
  have hη_imin : i_min ∉ dualSupport η := by
    rw [notMem_dualSupport_iff]
    change (1 - α)⁻¹ * (lam₁ i_min - α * lam₀ i_min) = 0
    rw [hα_eq, div_mul_cancel₀ _ (hpos₀ i_min hi_minC).ne', sub_self, mul_zero]
  have hη_ssub : dualSupport η ⊂ C :=
    ssubset_of_subset_not_subset hη_supp_sub fun hCsub ↦ hη_imin (hCsub hi_minC)
  exact isInfeasibleSubsystem_dualSupport ha hη_mem (hC.2 (dualSupport η) hη_ssub)

/-- For `0 < ε` and binary `aMP`, the unique dual feasible vector `lam` supported inside a minimal
infeasible subsystem `C` satisfies `dualSupport lam = C` and is an extreme point of
`misDualPolyhedron S ι ε aMP`. -/
theorem mem_extremePoints_of_isMinimalInfeasibleSubsystem {m n k : Type*} [Fintype m] [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} (hε : 0 < ε) {aMP lam : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) {C : Finset k}
    (hC : IsMinimalInfeasibleSubsystem S ι ε aMP C)
    (hlam : lam ∈ misDualPolyhedron S ι ε aMP) (hsupp : dualSupport lam ⊆ C) :
    dualSupport lam = C ∧ lam ∈ Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP) := by
  have heq : dualSupport lam = C :=
    dualSupport_eq_of_isMinimalInfeasibleSubsystem ha hC hlam hsupp
  refine ⟨heq, mem_extremePoints_iff_left.mpr ⟨hlam, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩⟩
  obtain ⟨a, b, ha_pos, hb_pos, _, hab_eq⟩ := hseg
  have hx₁_supp : dualSupport x₁ ⊆ C := fun i hi ↦ by
    have hx₁_pos : 0 < x₁ i := pos_of_mem_dualSupport hx₁.2.1 hi
    have hcomb_pos : 0 < a * x₁ i + b * x₂ i :=
      add_pos_of_pos_of_nonneg (mul_pos ha_pos hx₁_pos) (mul_nonneg hb_pos.le (hx₂.2.1 i))
    have hlam_i : lam i = a * x₁ i + b * x₂ i := (congrFun hab_eq i).symm
    exact heq ▸ mem_dualSupport_iff.mpr (hlam_i ▸ hcomb_pos.ne')
  have huniq := existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem hε ha hC
  exact huniq.unique ⟨hx₁, hx₁_supp⟩ ⟨hlam, hsupp⟩

/-- **Gleeson–Ryan characterization of minimal infeasible subsystems.** For `0 < ε` and binary
`aMP : k → ℝ`, `C : Finset k` is a minimal infeasible subsystem if and only if `C = dualSupport lam`
for some extreme point `lam` of `misDualPolyhedron S ι ε aMP`. -/
theorem isMinimalInfeasibleSubsystem_iff_exists_extremePoint {m n k : Type*}
    [Fintype m] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) (C : Finset k) :
    IsMinimalInfeasibleSubsystem S ι ε aMP C ↔
      ∃ lam ∈ Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP), dualSupport lam = C := by
  constructor
  · intro hC
    obtain ⟨lam, ⟨hlam, hsupp⟩, _⟩ :=
      existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem hε ha hC
    obtain ⟨heq, hext⟩ := mem_extremePoints_of_isMinimalInfeasibleSubsystem hε ha hC hlam hsupp
    exact ⟨lam, hext, heq⟩
  · rintro ⟨lam, hext, rfl⟩
    exact isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints hε ha hext

/-- On extreme points of `misDualPolyhedron S ι ε aMP`, `dualSupport` is injective whenever `0 < ε`
and `aMP` is binary. -/
theorem injOn_dualSupport_extremePoints_misDualPolyhedron {m n k : Type*} [Finite m] [Fintype k]
    {S : Matrix m n ℝ} {ι : k ↪ n} {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) :
    Set.InjOn dualSupport (Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP)) := by
  let _ := Fintype.ofFinite m
  intro lam₁ h₁ lam₂ h₂ heq
  have hMIS := isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints hε ha h₁
  have huniq := existsUnique_mem_misDualPolyhedron_of_isMinimalInfeasibleSubsystem hε ha hMIS
  exact huniq.unique ⟨h₁.1, Finset.Subset.refl _⟩ ⟨h₂.1, heq.symm.subset⟩

/-- **Gleeson–Ryan bijection theorem.** For `0 < ε` and binary `aMP : k → ℝ`, `dualSupport`
establishes a bijection between `Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP)` and the set of
minimal infeasible subsystems `{C : Finset k | IsMinimalInfeasibleSubsystem S ι ε aMP C}`. -/
theorem bijOn_dualSupport_extremePoints_isMinimalInfeasibleSubsystem {m n k : Type*}
    [Fintype m] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) {ε : ℝ} (hε : 0 < ε) {aMP : k → ℝ}
    (ha : Optimization.IsBinaryVec aMP) :
    Set.BijOn dualSupport (Set.extremePoints ℝ (misDualPolyhedron S ι ε aMP))
      {C : Finset k | IsMinimalInfeasibleSubsystem S ι ε aMP C} := by
  refine ⟨fun lam hext ↦ isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints hε ha hext,
    injOn_dualSupport_extremePoints_misDualPolyhedron hε ha, fun C hC ↦ ?_⟩
  obtain ⟨lam, hext, heq⟩ :=
    (isMinimalInfeasibleSubsystem_iff_exists_extremePoint S ι hε ha C).mp hC
  exact ⟨lam, hext, heq⟩

/-! ### 6. Five-Reaction Metabolic Network Benchmark (`loopExampleS`) -/

/-- Master-problem binary indicator assignment `![1, 1, 0]` of the cyclic FBA optimum
`loopExampleFBAOpt = ![10, 30, 30, -20, 10]` on the five-reaction benchmark network. -/
def loopExampleBadIndicator : Fin 3 → ℝ := ![1, 1, 0]

/-- Definitional equality for `loopExampleBadIndicator`. -/
lemma loopExampleBadIndicator_def : loopExampleBadIndicator = ![1, 1, 0] := rfl

/-- Coordinatewise evaluation of `loopExampleBadIndicator`. -/
@[simp, grind =]
lemma loopExampleBadIndicator_apply (i : Fin 3) :
    loopExampleBadIndicator i = (![1, 1, 0] : Fin 3 → ℝ) i := rfl

/-- `loopExampleBadIndicator` is a binary vector in `{0, 1}^3`. -/
theorem isBinaryVec_loopExampleBadIndicator :
    Optimization.IsBinaryVec loopExampleBadIndicator := by
  rw [Optimization.isBinaryVec_iff]
  intro i
  rw [Optimization.isBinary_iff]
  fin_cases i <;> simp

/-- `(loopExampleFBAOpt, loopExampleBadIndicator)` is FBA-feasible and satisfies all directional
indicator constraints of the master problem on the five-reaction benchmark network. -/
theorem loopExampleFBAOpt_indicator_compatible :
    IsFBAFeasible loopExampleS loopExampleLower loopExampleUpper loopExampleFBAOpt ∧
      ∀ i : Fin 3,
        (loopExampleBadIndicator i = 1 → 0 ≤ loopExampleFBAOpt (loopExampleInternal i)) ∧
          (loopExampleBadIndicator i = 0 → loopExampleFBAOpt (loopExampleInternal i) ≤ 0) := by
  refine ⟨isFBAOptimal_loopExampleFBAOpt.1, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- At threshold `ε = 1` and indicator `loopExampleBadIndicator`, the full internal reaction set
`Finset.univ` is an infeasible subsystem of `loopExampleS`. -/
theorem isInfeasibleSubsystem_loopExample_univ :
    IsInfeasibleSubsystem loopExampleS loopExampleInternal 1 loopExampleBadIndicator
      Finset.univ := by
  rw [isInfeasibleSubsystem_iff, isSubsystemFeasible_iff]
  rintro ⟨μ, hμ⟩
  have h0 : -μ 0 + μ 1 ≤ -1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hμ 0 (Finset.mem_univ 0)).1 rfl
  have h1 : -μ 1 + μ 2 ≤ -1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hμ 1 (Finset.mem_univ 1)).1 rfl
  have h2 : 1 ≤ -μ 0 + μ 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hμ 2 (Finset.mem_univ 2)).2 rfl
  linarith

/-- At threshold `ε = 1` and indicator `loopExampleBadIndicator`, the thermodynamic subproblem on
`loopExampleS` has no feasible solution `(Δμ, μ)`. -/
theorem not_exists_isSubproblemFeasible_loopExample :
    ¬ ∃ (Δμ : Fin 3 → ℝ) (μ : Fin 3 → ℝ),
      IsSubproblemFeasible loopExampleS loopExampleInternal 1 loopExampleBadIndicator Δμ μ :=
  (isInfeasibleSubsystem_univ_iff loopExampleS loopExampleInternal 1 loopExampleBadIndicator).mp
    isInfeasibleSubsystem_loopExample_univ

/-- Concrete benchmark disproof of the `+1`-normalized printed dual system: on `loopExampleS` with
`ε = 1` and `loopExampleBadIndicator`, even though the subproblem is infeasible, no `lam` satisfies
`IsPrintedMISDualFeasible`. -/
theorem not_exists_isPrintedMISDualFeasible_loopExample :
    ¬ ∃ lam : Fin 3 → ℝ,
      IsPrintedMISDualFeasible loopExampleS loopExampleInternal 1 loopExampleBadIndicator lam :=
  not_exists_isPrintedMISDualFeasible_of_pos loopExampleS loopExampleInternal zero_lt_one
    loopExampleBadIndicator

/-- Unique extreme point `![1 / 3, 1 / 3, 1 / 3]` of the Gleeson–Ryan MIS dual polytope on
`loopExampleS` at `ε = 1` and `loopExampleBadIndicator`. -/
noncomputable def loopExampleMISVertex : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- Definitional equality for `loopExampleMISVertex`. -/
lemma loopExampleMISVertex_def : loopExampleMISVertex = ![1 / 3, 1 / 3, 1 / 3] := rfl

/-- Coordinatewise evaluation of `loopExampleMISVertex`. -/
@[simp, grind =]
lemma loopExampleMISVertex_apply (i : Fin 3) :
    loopExampleMISVertex i = (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i := rfl

/-- The support of `loopExampleMISVertex` is all three internal reactions `Finset.univ`. -/
theorem dualSupport_loopExampleMISVertex :
    dualSupport loopExampleMISVertex = Finset.univ := by
  ext i
  simp only [mem_dualSupport_iff, Finset.mem_univ, iff_true]
  fin_cases i <;> norm_num

/-- On `loopExampleS` at `ε = 1` and `loopExampleBadIndicator`, `misDualPolyhedron` equals the
singleton `{loopExampleMISVertex}`. -/
theorem misDualPolyhedron_loopExample_eq_singleton :
    misDualPolyhedron loopExampleS loopExampleInternal 1 loopExampleBadIndicator =
      {loopExampleMISVertex} := by
  ext lam
  rw [mem_misDualPolyhedron_iff, Set.mem_singleton_iff, isMISDualFeasible_iff]
  constructor
  · rintro ⟨hker, _, hnorm⟩
    have hr0 : -lam 0 + lam 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hker 0
    have hr1 : lam 0 + -lam 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hker 1
    have hsum : -lam 2 + (-lam 1 + -lam 0) = -1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hnorm
    have h0 : lam 0 = 1 / 3 := by linarith
    have h1 : lam 1 = 1 / 3 := by linarith
    have h2 : lam 2 = 1 / 3 := by linarith
    ext i
    fin_cases i <;> [exact h0; exact h1; exact h2]
  · rintro rfl
    refine ⟨funext fun r ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> norm_num
    · norm_num [dotProduct, Fin.sum_univ_three]

/-- `loopExampleMISVertex` is an extreme point of `misDualPolyhedron` on `loopExampleS` at `ε = 1`
and `loopExampleBadIndicator`. -/
theorem loopExampleMISVertex_mem_extremePoints :
    loopExampleMISVertex ∈
      Set.extremePoints ℝ
        (misDualPolyhedron loopExampleS loopExampleInternal 1 loopExampleBadIndicator) := by
  rw [misDualPolyhedron_loopExample_eq_singleton, extremePoints_singleton]
  exact Set.mem_singleton loopExampleMISVertex

/-- All three internal reactions `Finset.univ` form a minimal infeasible subsystem of
`loopExampleS` at `ε = 1` and `loopExampleBadIndicator`. -/
theorem isMinimalInfeasibleSubsystem_loopExample_univ :
    IsMinimalInfeasibleSubsystem loopExampleS loopExampleInternal 1 loopExampleBadIndicator
      Finset.univ := by
  rw [← dualSupport_loopExampleMISVertex]
  exact isMinimalInfeasibleSubsystem_dualSupport_of_mem_extremePoints zero_lt_one
    isBinaryVec_loopExampleBadIndicator loopExampleMISVertex_mem_extremePoints

/-- For the loopless indicator `![1, 1, 1]` at `ε = 1`, the thermodynamic subproblem on
`loopExampleS` is feasible, witnessed by `Δμ = ![-1, -1, -2]` and `μ = ![2, 1, 0]`. -/
theorem exists_isSubproblemFeasible_loopExample_loopless :
    ∃ (Δμ : Fin 3 → ℝ) (μ : Fin 3 → ℝ),
      IsSubproblemFeasible loopExampleS loopExampleInternal 1 (![1, 1, 1]) Δμ μ := by
  refine ⟨![-1, -1, -2], ![2, 1, 0], fun i _ ↦ ?_, fun i hi ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num at hi
  · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- By Farkas duality, `misDualPolyhedron` on `loopExampleS` is empty at `ε = 1` for the loopless
indicator `![1, 1, 1]`. -/
theorem misDualPolyhedron_loopExample_loopless_eq_empty :
    misDualPolyhedron loopExampleS loopExampleInternal 1 (![1, 1, 1]) = ∅ := by
  have hbin : Optimization.IsBinaryVec (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [Optimization.isBinaryVec_iff]
    intro i
    rw [Optimization.isBinary_iff]
    fin_cases i <;> simp
  rw [Set.eq_empty_iff_forall_notMem]
  intro lam hlam
  exact ((infeasible_subproblem_iff_misDualPolyhedron_nonempty loopExampleS loopExampleInternal
    zero_lt_one hbin).mpr ⟨lam, hlam⟩)
    exists_isSubproblemFeasible_loopExample_loopless

end Papers.arxiv_2502_00807
