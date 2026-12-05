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

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2506_23780.MasterAndRMP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Optimality Cuts for the Relaxed Master Problem

Formalizes the scenario-partition optimality cuts for the Relaxed Master Problem (RMP) of PP-DESUP:
excess/shortage scenario partitions, partitioned expected revenue, cut separation of overestimating
RMP solutions and partition-invariant allocation neighborhoods, finite cut family cardinality
`∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`, the three-case validity proof via the four-way scenario
refinement, and global validity of all subset-indexed cuts under standard Lean axioms.

## Main declarations

- **Scenario partition & partitioned revenue**: `PPDesup.excessScenarios`,
  `PPDesup.shortageScenarios`, `PPDesup.subsetCutLinear`, `PPDesup.subsetCutRHS`,
  `PPDesup.optCutLinear`, `PPDesup.optCutRHS`, `PPDesup.expectedRev_eq_partitioned`.
- **Cut separation & finite cut family**: `PPDesup.SatisfiesOptCut`, `PPDesup.optCutRHS_self`,
  `PPDesup.not_satisfiesOptCut_self`, `PPDesup.optCutRHS_eq_expectedRev_of_same_excessScenarios`,
  `PPDesup.not_satisfiesOptCut_of_same_excessScenarios`, `PPDesup.CutIndex`,
  `PPDesup.card_cutIndex`.
- **Four-way scenario refinement & cut validity**: `PPDesup.scenA`, `PPDesup.scenB`,
  `PPDesup.scenC`, `PPDesup.scenD`, `PPDesup.third_case_iff_simplified`, `PPDesup.sum_scenB_le`,
  `PPDesup.sum_scenD_le`, `PPDesup.expectedRev_le_optCutLinear_same_dist`,
  `PPDesup.satisfiesOptCut_case1`, `PPDesup.satisfiesOptCut_case2`, `PPDesup.satisfiesOptCut_case3`,
  `PPDesup.satisfiesOptCut_of_eq_expectedRev`, `PPDesup.satisfiesOptCut_of_le_expectedRev`,
  `PPDesup.expectedRev_le_subsetCutRHS`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`) and
`fig_scenario_partition.pdf`: Section 4.3,
Equations `\eqref{eq:eval}`, `\eqref{eq:single_cut:v1}`, `\eqref{eq:third_case}`, and
`\eqref{eq:third_case_simplified}`, Proposition 1, Corollary 2, Lemmas 3–5
(`\label{lem:valid_cut_case_1}`–`\label{lem:valid_cut_case_3}`), Figure 2, and Proposition 6.

## Formalization Notes

None for Section 4.3.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

section ScenarioPartition

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S) [Fintype F] [∀ p d, Fintype (S p d)]

/-- Excess-inventory scenarios `{s ∈ S_{pd} | D_{pds} < z_{pds}}`. -/
noncomputable def excessScenarios (x : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d) (fun s ↦ I.demand p d s < I.inventory x p d s)
    (Classical.decPred _) Finset.univ
lemma excessScenarios_def (x : P → F → ℝ) (p : P) (d : D p) :
    I.excessScenarios x p d = @Finset.filter (S p d)
      (fun s ↦ I.demand p d s < I.inventory x p d s) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_excessScenarios_iff {x : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.excessScenarios x p d ↔ I.demand p d s < I.inventory x p d s := by simp [excessScenarios]

/-- Full-price (non-excess) scenarios `{s ∈ S_{pd} | z_{pds} ≤ D_{pds}}`. -/
noncomputable def shortageScenarios (x : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d) (fun s ↦ I.inventory x p d s ≤ I.demand p d s)
    (Classical.decPred _) Finset.univ
lemma shortageScenarios_def (x : P → F → ℝ) (p : P) (d : D p) :
    I.shortageScenarios x p d = @Finset.filter (S p d)
      (fun s ↦ I.inventory x p d s ≤ I.demand p d s) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_shortageScenarios_iff {x : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.shortageScenarios x p d ↔ I.inventory x p d s ≤ I.demand p d s := by
  simp [shortageScenarios]

/-- A scenario is outside `excessScenarios` iff it belongs to `shortageScenarios`. -/
theorem notMem_excessScenarios_iff_mem_shortageScenarios {x : P → F → ℝ} {p : P} {d : D p}
    {s : S p d} : s ∉ I.excessScenarios x p d ↔ s ∈ I.shortageScenarios x p d := by
  rw [mem_excessScenarios_iff, mem_shortageScenarios_iff, not_lt]
/-- A scenario is outside `shortageScenarios` iff it belongs to `excessScenarios`. -/
theorem notMem_shortageScenarios_iff_mem_excessScenarios {x : P → F → ℝ} {p : P} {d : D p}
    {s : S p d} : s ∉ I.shortageScenarios x p d ↔ s ∈ I.excessScenarios x p d := by
  rw [mem_shortageScenarios_iff, mem_excessScenarios_iff, not_le]

/-- `excessScenarios` and `shortageScenarios` are disjoint subsets of `S p d`. -/
theorem disjoint_excessScenarios_shortageScenarios (x : P → F → ℝ) (p : P) (d : D p) :
    Disjoint (I.excessScenarios x p d) (I.shortageScenarios x p d) :=
  Finset.disjoint_left.mpr fun _ hsEx hsSh ↦
    not_lt_of_ge (I.mem_shortageScenarios_iff.mp hsSh) (I.mem_excessScenarios_iff.mp hsEx)
/-- `excessScenarios` and `shortageScenarios` cover `Finset.univ`. -/
theorem excessScenarios_union_shortageScenarios_eq_univ (x : P → F → ℝ) (p : P) (d : D p)
    [DecidableEq (S p d)] : I.excessScenarios x p d ∪ I.shortageScenarios x p d = Finset.univ := by
  ext s; simp only [Finset.mem_union, mem_excessScenarios_iff, mem_shortageScenarios_iff,
    Finset.mem_univ, iff_true]; exact lt_or_ge _ _
/-- `shortageScenarios` equals the filter of scenarios not in `excessScenarios`. -/
theorem shortageScenarios_eq_filter_notMem_excessScenarios (x : P → F → ℝ) (p : P) (d : D p) :
    I.shortageScenarios x p d = @Finset.filter (S p d)
      (fun s ↦ s ∉ I.excessScenarios x p d) (Classical.decPred _) Finset.univ := by ext s; simp

/-- Equality of `excessScenarios` uniquely determines equality of `shortageScenarios`. -/
theorem shortageScenarios_congr_of_excessScenarios_eq {x₁ x₂ : P → F → ℝ} {p : P} {d : D p}
    (hEq : I.excessScenarios x₁ p d = I.excessScenarios x₂ p d) :
    I.shortageScenarios x₁ p d = I.shortageScenarios x₂ p d := by
  ext s; rw [← I.notMem_excessScenarios_iff_mem_shortageScenarios, hEq,
    I.notMem_excessScenarios_iff_mem_shortageScenarios]
/-- `excessScenarios x p d` depends on `x` only through `x p`. -/
theorem excessScenarios_congr {x₁ x₂ : P → F → ℝ} {p : P} {d : D p}
    (hx : ∀ f : F, x₁ p f = x₂ p f) :
    I.excessScenarios x₁ p d = I.excessScenarios x₂ p d := by ext s; simp [inventory_apply, hx]
/-- `shortageScenarios x p d` depends on `x` only through `x p`. -/
theorem shortageScenarios_congr {x₁ x₂ : P → F → ℝ} {p : P} {d : D p}
    (hx : ∀ f : F, x₁ p f = x₂ p f) : I.shortageScenarios x₁ p d = I.shortageScenarios x₂ p d :=
  I.shortageScenarios_congr_of_excessScenarios_eq (I.excessScenarios_congr hx)

/-- Any sum over all scenarios splits into `shortageScenarios` plus `excessScenarios`. -/
theorem sum_shortageScenarios_add_sum_excessScenarios (x : P → F → ℝ) (p : P) (d : D p)
    (g : S p d → ℝ) : (∑ s ∈ I.shortageScenarios x p d, g s) +
      (∑ s ∈ I.excessScenarios x p d, g s) = ∑ s : S p d, g s := by
  classical
  rw [add_comm, ← Finset.sum_union (I.disjoint_excessScenarios_shortageScenarios x p d),
    I.excessScenarios_union_shortageScenarios_eq_univ x p d]

/-- For `s ∈ shortageScenarios`, optimal scenario revenue equals `P_p z_{pds}`. -/
theorem scenarioRev_of_mem_shortageScenarios {x : P → F → ℝ} {p : P} {d : D p} {s : S p d}
    (hs : s ∈ I.shortageScenarios x p d) :
    I.scenarioRev p d s (I.inventory x p d s) = I.price p * I.inventory x p d s := by
  rw [mem_shortageScenarios_iff] at hs; rw [scenarioRev_apply]; split_ifs with hGe
  · rw [le_antisymm hGe hs]; ring
  · rfl
/-- For `s ∈ excessScenarios`, scenario revenue equals `O_p z_{pds} + (P_p - O_p) D_{pds}`. -/
theorem scenarioRev_of_mem_excessScenarios {x : P → F → ℝ} {p : P} {d : D p} {s : S p d}
    (hs : s ∈ I.excessScenarios x p d) :
    I.scenarioRev p d s (I.inventory x p d s) = I.discountPrice p * I.inventory x p d s +
      (I.price p - I.discountPrice p) * I.demand p d s := by
  rw [mem_excessScenarios_iff] at hs
  rw [scenarioRev_apply, ite_eq_left_iff.mpr fun hNot ↦ False.elim (hNot (le_of_lt hs))]; ring

/-- Subset-indexed affine revenue estimator over a candidate excess-scenario subset `S_up`. -/
noncomputable def subsetCutLinear (p : P) (d : D p) (S_up : Finset (S p d)) (x : P → F → ℝ) : ℝ :=
  (∑ s ∈ @Finset.filter (S p d) (fun s ↦ s ∉ S_up) (Classical.decPred _) Finset.univ,
    I.prob p d s * (I.price p * I.inventory x p d s)) +
  (∑ s ∈ S_up, I.prob p d s *
    (I.discountPrice p * I.inventory x p d s + (I.price p - I.discountPrice p) * I.demand p d s))
lemma subsetCutLinear_def (p : P) (d : D p) (S_up : Finset (S p d)) (x : P → F → ℝ) :
    I.subsetCutLinear p d S_up x =
      (∑ s ∈ @Finset.filter (S p d) (fun s ↦ s ∉ S_up) (Classical.decPred _) Finset.univ,
        I.prob p d s * (I.price p * I.inventory x p d s)) +
      (∑ s ∈ S_up, I.prob p d s * (I.discountPrice p * I.inventory x p d s +
        (I.price p - I.discountPrice p) * I.demand p d s)) := by rfl
@[simp, grind =] lemma subsetCutLinear_apply (p : P) (d : D p) (S_up : Finset (S p d))
    (x : P → F → ℝ) : I.subsetCutLinear p d S_up x =
      (∑ s ∈ @Finset.filter (S p d) (fun s ↦ s ∉ S_up) (Classical.decPred _) Finset.univ,
        I.prob p d s * (I.price p * I.inventory x p d s)) +
      (∑ s ∈ S_up, I.prob p d s * (I.discountPrice p * I.inventory x p d s +
        (I.price p - I.discountPrice p) * I.demand p d s)) := by rfl

/-- Full subset-indexed optimality-cut right-hand side associated with `(p, d, S_up)`. -/
noncomputable def subsetCutRHS (p : P) [Fintype (D p)] [Nonempty (D p)] (d : D p)
    (S_up : Finset (S p d)) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) : ℝ :=
  I.subsetCutLinear p d S_up x +
    I.revBound p * ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d))
lemma subsetCutRHS_def (p : P) [Fintype (D p)] [Nonempty (D p)] (d : D p)
    (S_up : Finset (S p d)) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.subsetCutRHS p d S_up x y = I.subsetCutLinear p d S_up x +
      I.revBound p * ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d)) := by rfl
@[simp, grind =] lemma subsetCutRHS_apply (p : P) [Fintype (D p)] [Nonempty (D p)] (d : D p)
    (S_up : Finset (S p d)) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.subsetCutRHS p d S_up x y = I.subsetCutLinear p d S_up x +
      I.revBound p * ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d)) := by rfl

/-- Linear revenue-approximation part of the optimality cut generated from `(xBar, yBar)`. -/
noncomputable def optCutLinear (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] (x : P → F → ℝ) : ℝ :=
  (∑ s ∈ I.shortageScenarios xBar p (I.activeDist yBar p),
    I.prob p (I.activeDist yBar p) s * (I.price p * I.inventory x p (I.activeDist yBar p) s)) +
  (∑ s ∈ I.excessScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
    (I.discountPrice p * I.inventory x p (I.activeDist yBar p) s +
      (I.price p - I.discountPrice p) * I.demand p (I.activeDist yBar p) s))
lemma optCutLinear_def (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] (x : P → F → ℝ) : I.optCutLinear xBar yBar p x =
      (∑ s ∈ I.shortageScenarios xBar p (I.activeDist yBar p),
        I.prob p (I.activeDist yBar p) s * (I.price p * I.inventory x p (I.activeDist yBar p) s)) +
      (∑ s ∈ I.excessScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
        (I.discountPrice p * I.inventory x p (I.activeDist yBar p) s +
          (I.price p - I.discountPrice p) * I.demand p (I.activeDist yBar p) s)) := by rfl
@[simp, grind =] lemma optCutLinear_apply (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] (x : P → F → ℝ) : I.optCutLinear xBar yBar p x =
      (∑ s ∈ I.shortageScenarios xBar p (I.activeDist yBar p),
        I.prob p (I.activeDist yBar p) s * (I.price p * I.inventory x p (I.activeDist yBar p) s)) +
      (∑ s ∈ I.excessScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
        (I.discountPrice p * I.inventory x p (I.activeDist yBar p) s +
          (I.price p - I.discountPrice p) * I.demand p (I.activeDist yBar p) s)) := by rfl

/-- Right-hand side of the optimality cut generated from `(xBar, yBar)` for product `p`. -/
noncomputable def optCutRHS (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) : ℝ :=
  I.optCutLinear xBar yBar p x +
    I.revBound p * ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f (I.activeDist yBar p)))
lemma optCutRHS_def (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.optCutRHS xBar yBar p x y = I.optCutLinear xBar yBar p x + I.revBound p *
      ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f (I.activeDist yBar p))) := by rfl
@[simp, grind =] lemma optCutRHS_apply (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.optCutRHS xBar yBar p x y = I.optCutLinear xBar yBar p x + I.revBound p *
      ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f (I.activeDist yBar p))) := by rfl

/-- Expanded three-sum representation of `optCutRHS`. -/
theorem optCutRHS_eq_sum (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.optCutRHS xBar yBar p x y =
      (∑ s ∈ I.shortageScenarios xBar p (I.activeDist yBar p),
        I.prob p (I.activeDist yBar p) s * (I.price p * I.inventory x p (I.activeDist yBar p) s)) +
      (∑ s ∈ I.excessScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
        (I.discountPrice p * I.inventory x p (I.activeDist yBar p) s +
          (I.price p - I.discountPrice p) * I.demand p (I.activeDist yBar p) s)) +
      I.revBound p *
        ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f (I.activeDist yBar p))) := by
  rw [optCutRHS_apply, optCutLinear_apply]

/-- `optCutLinear` agrees with `subsetCutLinear` at `(I.activeDist yBar p, excessScenarios)`. -/
theorem optCutLinear_eq_subsetCutLinear (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] (x : P → F → ℝ) :
    I.optCutLinear xBar yBar p x = I.subsetCutLinear p (I.activeDist yBar p)
      (I.excessScenarios xBar p (I.activeDist yBar p)) x := by
  rw [optCutLinear_apply, subsetCutLinear_apply,
    ← I.shortageScenarios_eq_filter_notMem_excessScenarios xBar p (I.activeDist yBar p)]
/-- Every point-generated cut `optCutRHS` is an instance of the finite `subsetCutRHS` family. -/
theorem optCutRHS_eq_subsetCutRHS (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.optCutRHS xBar yBar p x y = I.subsetCutRHS p (I.activeDist yBar p)
      (I.excessScenarios xBar p (I.activeDist yBar p)) x y := by
  rw [optCutRHS_apply, subsetCutRHS_apply, optCutLinear_eq_subsetCutLinear]

/-- Partitioned representation of `distExpectedRev x p d`. -/
theorem distExpectedRev_eq_partitioned (x : P → F → ℝ) (p : P) (d : D p) :
    I.distExpectedRev x p d =
      (∑ s ∈ I.shortageScenarios x p d, I.prob p d s * (I.price p * I.inventory x p d s)) +
      (∑ s ∈ I.excessScenarios x p d, I.prob p d s * (I.discountPrice p * I.inventory x p d s +
        (I.price p - I.discountPrice p) * I.demand p d s)) := by
  rw [distExpectedRev_apply, ← I.sum_shortageScenarios_add_sum_excessScenarios x p d]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun s hs ↦ by rw [I.scenarioRev_of_mem_shortageScenarios hs])
    (Finset.sum_congr rfl fun s hs ↦ by rw [I.scenarioRev_of_mem_excessScenarios hs])
/-- Partitioned expected revenue identity for `Q_p(xBar, yBar)` at `d(yBar)`. -/
theorem expectedRev_eq_partitioned (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] : I.expectedRev xBar yBar p =
      (∑ s ∈ I.shortageScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
        (I.price p * I.inventory xBar p (I.activeDist yBar p) s)) +
      (∑ s ∈ I.excessScenarios xBar p (I.activeDist yBar p), I.prob p (I.activeDist yBar p) s *
        (I.discountPrice p * I.inventory xBar p (I.activeDist yBar p) s +
          (I.price p - I.discountPrice p) * I.demand p (I.activeDist yBar p) s)) := by
  rw [expectedRev_apply, distExpectedRev_eq_partitioned]
/-- Evaluating `optCutLinear xBar yBar p` at `xBar` recovers `expectedRev xBar yBar p`. -/
theorem expectedRev_eq_optCutLinear (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ)
    (p : P) [Nonempty (D p)] : I.expectedRev xBar yBar p = I.optCutLinear xBar yBar p xBar := by
  rw [expectedRev_eq_partitioned, optCutLinear_apply]

/-- Nonnegativity of `subsetCutLinear p d S_up x` under `Regular` and nonnegative allocations. -/
theorem subsetCutLinear_nonneg {p : P} {d : D p} {S_up : Finset (S p d)} {x : P → F → ℝ}
    (hReg : I.Regular) (hx : ∀ f : F, 0 ≤ x p f) : 0 ≤ I.subsetCutLinear p d S_up x := by
  rw [subsetCutLinear_apply]; exact add_nonneg
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hReg.prob_nonneg p d s) (mul_nonneg
      (le_of_lt (hReg.price_pos p)) (I.inventory_nonneg (fun f ↦ hReg.yield_nonneg p f d s) hx)))
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hReg.prob_nonneg p d s) (add_nonneg
      (mul_nonneg (hReg.discountPrice_nonneg p)
        (I.inventory_nonneg (fun f ↦ hReg.yield_nonneg p f d s) hx))
      (mul_nonneg (sub_nonneg.mpr (le_of_lt (hReg.discountPrice_lt_price p)))
        (hReg.demand_nonneg p d s))))
/-- Nonnegativity of `optCutLinear xBar yBar p x` under `Regular` and nonnegative allocations. -/
theorem optCutLinear_nonneg {xBar : P → F → ℝ} {yBar : ∀ p f, L p f → ℝ}
    {p : P} [Nonempty (D p)] {x : P → F → ℝ} (hReg : I.Regular) (hx : ∀ f : F, 0 ≤ x p f) :
    0 ≤ I.optCutLinear xBar yBar p x := by
  rw [optCutLinear_eq_subsetCutLinear]; exact I.subsetCutLinear_nonneg hReg hx

omit [Fintype F] [∀ p d, Fintype (S p d)] in
/-- First-stage feasibility component of an RMP-feasible solution. -/
theorem IsRMPFeasible.isFirstStageFeasible [Fintype P] [∀ p f, Fintype (L p f)]
    {I : PPDesup P F L D S} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hRMP : I.IsRMPFeasible x y μ) : I.IsFirstStageFeasible x y := (I.isRMPFeasible_iff.mp hRMP).1

/-- Satisfaction of the optimality cut `μ_p ≤ optCutRHS xBar yBar p x y`. -/
def SatisfiesOptCut (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ) (p : P)
    [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  μ p ≤ I.optCutRHS xBar yBar p x y
lemma satisfiesOptCut_def (xBar : P → F → ℝ) (yBar : ∀ p f, L p f → ℝ) (p : P)
    [Fintype (D p)] [Nonempty (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.SatisfiesOptCut xBar yBar p x y μ = (μ p ≤ I.optCutRHS xBar yBar p x y) := by rfl
@[simp, grind =] lemma satisfiesOptCut_iff {xBar : P → F → ℝ} {yBar : ∀ p f, L p f → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.SatisfiesOptCut xBar yBar p x y μ ↔ μ p ≤ I.optCutRHS xBar yBar p x y := by rfl

/-- At `(xBar, yBar)` itself, `optCutRHS` equals `Q_p(xBar, yBar)` for binary simplex `yBar`. -/
theorem optCutRHS_self (xBar : P → F → ℝ) {yBar : ∀ p f, L p f → ℝ} {p : P} [∀ f, Fintype (L p f)]
    [Fintype (D p)] [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, yBar p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (yBar p f l)) :
    I.optCutRHS xBar yBar p xBar yBar = I.expectedRev xBar yBar p := by
  rw [optCutRHS_apply, I.sum_levelOf_activeDist_eq_card hBij hSum hBin,
    sub_self, mul_zero, add_zero, ← expectedRev_eq_optCutLinear]
/-- At `(xBar, yBar)` itself, `subsetCutRHS` at `(activeDist, excessScenarios)` equals `Q_p`. -/
theorem subsetCutRHS_excessScenarios_self (xBar : P → F → ℝ) {yBar : ∀ p f, L p f → ℝ} {p : P}
    [∀ f, Fintype (L p f)] [Fintype (D p)] [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, yBar p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (yBar p f l)) :
    I.subsetCutRHS p (I.activeDist yBar p)
      (I.excessScenarios xBar p (I.activeDist yBar p)) xBar yBar = I.expectedRev xBar yBar p := by
  rw [← optCutRHS_eq_subsetCutRHS, I.optCutRHS_self xBar hBij hSum hBin]

/-- If `yHat` agrees with `yBar` on `p` and `xHat` induces the same `excessScenarios` as `xBar`
under `d(yBar)`, then `optCutRHS xBar yBar p xHat yHat = Q_p(xHat, yHat)`. -/
theorem optCutRHS_eq_expectedRev_of_same_excessScenarios {xBar xHat : P → F → ℝ}
    {yBar yHat : ∀ p f, L p f → ℝ} {p : P} [∀ f, Fintype (L p f)] [Fintype (D p)] [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSumHat : ∀ f : F, ∑ l : L p f, yHat p f l = 1)
    (hBinHat : ∀ (f : F) (l : L p f), IsBinary (yHat p f l))
    (hy : ∀ (f : F) (l : L p f), yHat p f l = yBar p f l)
    (hSame : I.excessScenarios xHat p (I.activeDist yBar p) =
      I.excessScenarios xBar p (I.activeDist yBar p)) :
    I.optCutRHS xBar yBar p xHat yHat = I.expectedRev xHat yHat p := by
  have hAct : I.activeDist yBar p = I.activeDist yHat p := (I.activeDist_congr hy).symm
  have hShort := I.shortageScenarios_congr_of_excessScenarios_eq hSame.symm
  rw [optCutRHS_apply, optCutLinear_apply, ← hSame, hShort, hAct,
    I.sum_levelOf_activeDist_eq_card hBij hSumHat hBinHat, sub_self, mul_zero, add_zero,
    ← expectedRev_eq_partitioned]

section RMPSeparation

variable [Fintype P] [∀ p f, Fintype (L p f)]

/-- Cut separation: any RMP solution `(xBar, yBar, μBar)` with `Q_p(xBar, yBar) < μBar_p`
violates its own optimality cut. -/
theorem not_satisfiesOptCut_self {xBar : P → F → ℝ} {yBar : ∀ p f, L p f → ℝ} {μBar : P → ℝ}
    {p : P} [Fintype (D p)] [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hRMP : I.IsRMPFeasible xBar yBar μBar) (hOver : I.expectedRev xBar yBar p < μBar p) :
    ¬ I.SatisfiesOptCut xBar yBar p xBar yBar μBar := by
  have hFeas := hRMP.isFirstStageFeasible
  rw [satisfiesOptCut_iff,
    I.optCutRHS_self xBar hBij (hFeas.level_sum_eq_one p) (hFeas.y_binary p)]
  exact not_le_of_gt hOver

/-- Neighborhood separation: an RMP solution `(xHat, yBar, μHat)` overestimating `Q_{p'}` with
the same excess-scenario set as `xBar` violates the cut generated at `(xBar, yBar)`. -/
theorem not_satisfiesOptCut_of_same_excessScenarios {xBar xHat : P → F → ℝ}
    {yBar : ∀ p f, L p f → ℝ} {μHat : P → ℝ} {p' : P} [Fintype (D p')] [Nonempty (D p')]
    (hBij : Function.Bijective (fun (d : D p') (f : F) ↦ I.levelOf p' f d))
    (hRMP : I.IsRMPFeasible xHat yBar μHat)
    (hSame : I.excessScenarios xHat p' (I.activeDist yBar p') =
      I.excessScenarios xBar p' (I.activeDist yBar p'))
    (hOver : I.expectedRev xHat yBar p' < μHat p') :
    ¬ I.SatisfiesOptCut xBar yBar p' xHat yBar μHat := by
  have hFeas := hRMP.isFirstStageFeasible
  rw [satisfiesOptCut_iff, I.optCutRHS_eq_expectedRev_of_same_excessScenarios hBij
    (hFeas.level_sum_eq_one p') (hFeas.y_binary p') (fun _ _ ↦ rfl) hSame]
  exact not_le_of_gt hOver

/-- Simultaneous separation of both `(xBar, yBar, μBar)` and `(xHat, yBar, μHat)` when both
overestimate `Q_{p'}` and share the same excess-scenario set. -/
theorem not_satisfiesOptCut_pair_of_same_excessScenarios {xBar xHat : P → F → ℝ}
    {yBar : ∀ p f, L p f → ℝ} {μBar μHat : P → ℝ} {p' : P} [Fintype (D p')] [Nonempty (D p')]
    (hBij : Function.Bijective (fun (d : D p') (f : F) ↦ I.levelOf p' f d))
    (hRMPBar : I.IsRMPFeasible xBar yBar μBar) (hRMPHat : I.IsRMPFeasible xHat yBar μHat)
    (hOverBar : I.expectedRev xBar yBar p' < μBar p')
    (hOverHat : I.expectedRev xHat yBar p' < μHat p')
    (hSame : I.excessScenarios xHat p' (I.activeDist yBar p') =
      I.excessScenarios xBar p' (I.activeDist yBar p')) :
    ¬ I.SatisfiesOptCut xBar yBar p' xBar yBar μBar ∧
      ¬ I.SatisfiesOptCut xBar yBar p' xHat yBar μHat :=
  ⟨I.not_satisfiesOptCut_self hBij hRMPBar hOverBar,
    I.not_satisfiesOptCut_of_same_excessScenarios hBij hRMPHat hSame hOverHat⟩

end RMPSeparation

/-- Index type `(p, d, S_up)` of all scenario-partition optimality cuts. -/
abbrev CutIndex (P : Type*) (D : P → Type*) (S : ∀ p : P, D p → Type*) :=
  Σ (p : P) (d : D p), Finset (S p d)
/-- Total number of optimality cuts in `CutIndex P D S` is `∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`. -/
theorem card_cutIndex {P : Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
    [Fintype P] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    Fintype.card (CutIndex P D S) = ∑ p : P, ∑ d : D p, 2 ^ Fintype.card (S p d) := by
  simp [CutIndex, Fintype.card_sigma, Fintype.card_finset]

/-- Quadrant `scenA`: scenarios in `shortageScenarios` under both `xStar` and `xBar`. -/
noncomputable def scenA (xStar xBar : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d)
    (fun s ↦ s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d)
    (Classical.decPred _) Finset.univ
lemma scenA_def (xStar xBar : P → F → ℝ) (p : P) (d : D p) :
    I.scenA xStar xBar p d = @Finset.filter (S p d)
      (fun s ↦ s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_scenA_iff {xStar xBar : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.scenA xStar xBar p d ↔
      s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d := by simp [scenA]

/-- Quadrant `scenB`: scenarios in `shortageScenarios xStar` and `excessScenarios xBar`. -/
noncomputable def scenB (xStar xBar : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d)
    (fun s ↦ s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d)
    (Classical.decPred _) Finset.univ
lemma scenB_def (xStar xBar : P → F → ℝ) (p : P) (d : D p) :
    I.scenB xStar xBar p d = @Finset.filter (S p d)
      (fun s ↦ s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_scenB_iff {xStar xBar : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.scenB xStar xBar p d ↔
      s ∈ I.shortageScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d := by simp [scenB]

/-- Quadrant `scenC`: scenarios in `excessScenarios` under both `xStar` and `xBar`. -/
noncomputable def scenC (xStar xBar : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d)
    (fun s ↦ s ∈ I.excessScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d)
    (Classical.decPred _) Finset.univ
lemma scenC_def (xStar xBar : P → F → ℝ) (p : P) (d : D p) :
    I.scenC xStar xBar p d = @Finset.filter (S p d)
      (fun s ↦ s ∈ I.excessScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_scenC_iff {xStar xBar : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.scenC xStar xBar p d ↔
      s ∈ I.excessScenarios xStar p d ∧ s ∈ I.excessScenarios xBar p d := by simp [scenC]

/-- Quadrant `scenD`: scenarios in `excessScenarios xStar` and `shortageScenarios xBar`. -/
noncomputable def scenD (xStar xBar : P → F → ℝ) (p : P) (d : D p) : Finset (S p d) :=
  @Finset.filter (S p d)
    (fun s ↦ s ∈ I.excessScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d)
    (Classical.decPred _) Finset.univ
lemma scenD_def (xStar xBar : P → F → ℝ) (p : P) (d : D p) :
    I.scenD xStar xBar p d = @Finset.filter (S p d)
      (fun s ↦ s ∈ I.excessScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_scenD_iff {xStar xBar : P → F → ℝ} {p : P} {d : D p} {s : S p d} :
    s ∈ I.scenD xStar xBar p d ↔
      s ∈ I.excessScenarios xStar p d ∧ s ∈ I.shortageScenarios xBar p d := by simp [scenD]

private theorem mem_shortage_or_excess (x : P → F → ℝ) (p : P) (d : D p) (s : S p d) :
    s ∈ I.shortageScenarios x p d ∨ s ∈ I.excessScenarios x p d := by
  rw [mem_shortageScenarios_iff, mem_excessScenarios_iff]; exact le_or_gt _ _

omit [Fintype F] [∀ p d, Fintype (S p d)] in
private theorem sum_eq_add_of_disjoint_cover {α : Type*} {A B C : Finset α}
    (hDisj : ∀ a, a ∈ A → a ∈ B → False) (hCov : ∀ a, (a ∈ A ∨ a ∈ B) ↔ a ∈ C) (g : α → ℝ) :
    ∑ a ∈ C, g a = (∑ a ∈ A, g a) + (∑ a ∈ B, g a) := by
  classical
  have hUnion : A ∪ B = C := by ext a; simp [hCov a]
  rw [← hUnion, Finset.sum_union (Finset.disjoint_left.mpr hDisj)]

/-- Row-1 sum decomposition: `shortageScenarios xStar` splits into `scenA` and `scenB`. -/
theorem sum_shortageScenarios_left_eq_scenA_add_scenB
    (xStar xBar : P → F → ℝ) (p : P) (d : D p) (g : S p d → ℝ) :
    ∑ s ∈ I.shortageScenarios xStar p d, g s =
      (∑ s ∈ I.scenA xStar xBar p d, g s) + (∑ s ∈ I.scenB xStar xBar p d, g s) :=
  sum_eq_add_of_disjoint_cover (fun s hsA hsB ↦ Finset.disjoint_left.mp
    (I.disjoint_excessScenarios_shortageScenarios xBar p d) (I.mem_scenB_iff.mp hsB).2
    (I.mem_scenA_iff.mp hsA).2) (fun s ↦ by
      simp only [mem_scenA_iff, mem_scenB_iff, ← and_or_left]
      exact and_iff_left (I.mem_shortage_or_excess xBar p d s)) g
/-- Row-2 sum decomposition: `excessScenarios xStar` splits into `scenC` and `scenD`. -/
theorem sum_excessScenarios_left_eq_scenC_add_scenD
    (xStar xBar : P → F → ℝ) (p : P) (d : D p) (g : S p d → ℝ) :
    ∑ s ∈ I.excessScenarios xStar p d, g s =
      (∑ s ∈ I.scenC xStar xBar p d, g s) + (∑ s ∈ I.scenD xStar xBar p d, g s) :=
  sum_eq_add_of_disjoint_cover (fun s hsC hsD ↦ Finset.disjoint_left.mp
    (I.disjoint_excessScenarios_shortageScenarios xBar p d) (I.mem_scenC_iff.mp hsC).2
    (I.mem_scenD_iff.mp hsD).2) (fun s ↦ by
      simp only [mem_scenC_iff, mem_scenD_iff, ← and_or_left]
      exact and_iff_left (I.mem_shortage_or_excess xBar p d s).symm) g
/-- Column-1 sum decomposition: `shortageScenarios xBar` splits into `scenA` and `scenD`. -/
theorem sum_shortageScenarios_right_eq_scenA_add_scenD
    (xStar xBar : P → F → ℝ) (p : P) (d : D p) (g : S p d → ℝ) :
    ∑ s ∈ I.shortageScenarios xBar p d, g s =
      (∑ s ∈ I.scenA xStar xBar p d, g s) + (∑ s ∈ I.scenD xStar xBar p d, g s) :=
  sum_eq_add_of_disjoint_cover (fun s hsA hsD ↦ Finset.disjoint_left.mp
    (I.disjoint_excessScenarios_shortageScenarios xStar p d) (I.mem_scenD_iff.mp hsD).1
    (I.mem_scenA_iff.mp hsA).1) (fun s ↦ by
      simp only [mem_scenA_iff, mem_scenD_iff, ← or_and_right]
      exact and_iff_right (I.mem_shortage_or_excess xStar p d s)) g
/-- Column-2 sum decomposition: `excessScenarios xBar` splits into `scenB` and `scenC`. -/
theorem sum_excessScenarios_right_eq_scenB_add_scenC
    (xStar xBar : P → F → ℝ) (p : P) (d : D p) (g : S p d → ℝ) :
    ∑ s ∈ I.excessScenarios xBar p d, g s =
      (∑ s ∈ I.scenB xStar xBar p d, g s) + (∑ s ∈ I.scenC xStar xBar p d, g s) :=
  sum_eq_add_of_disjoint_cover (fun s hsB hsC ↦ Finset.disjoint_left.mp
    (I.disjoint_excessScenarios_shortageScenarios xStar p d) (I.mem_scenC_iff.mp hsC).1
    (I.mem_scenB_iff.mp hsB).1) (fun s ↦ by
      simp only [mem_scenB_iff, mem_scenC_iff, ← or_and_right]
      exact and_iff_right (I.mem_shortage_or_excess xStar p d s)) g

/-- Cancelling the identical `scenA` and `scenC` quadrants reduces comparison of the `xStar` and
`xBar` scenario partitions to the off-diagonal quadrants `scenB` and `scenD`. -/
theorem third_case_iff_simplified (xStar xBar : P → F → ℝ) (p : P) (d : D p) :
    ((∑ s ∈ I.shortageScenarios xStar p d, I.prob p d s * (I.price p * I.inventory xStar p d s)) +
      (∑ s ∈ I.excessScenarios xStar p d, I.prob p d s *
        (I.discountPrice p * I.inventory xStar p d s +
          (I.price p - I.discountPrice p) * I.demand p d s)) ≤
      (∑ s ∈ I.shortageScenarios xBar p d, I.prob p d s * (I.price p * I.inventory xStar p d s)) +
      (∑ s ∈ I.excessScenarios xBar p d, I.prob p d s *
        (I.discountPrice p * I.inventory xStar p d s +
          (I.price p - I.discountPrice p) * I.demand p d s))) ↔
    ((∑ s ∈ I.scenB xStar xBar p d, I.prob p d s * (I.price p * I.inventory xStar p d s)) +
      (∑ s ∈ I.scenD xStar xBar p d, I.prob p d s *
        (I.discountPrice p * I.inventory xStar p d s +
          (I.price p - I.discountPrice p) * I.demand p d s)) ≤
      (∑ s ∈ I.scenB xStar xBar p d, I.prob p d s *
        (I.discountPrice p * I.inventory xStar p d s +
          (I.price p - I.discountPrice p) * I.demand p d s)) +
      (∑ s ∈ I.scenD xStar xBar p d, I.prob p d s * (I.price p * I.inventory xStar p d s))) := by
  rw [I.sum_shortageScenarios_left_eq_scenA_add_scenB xStar xBar p d,
    I.sum_excessScenarios_left_eq_scenC_add_scenD xStar xBar p d,
    I.sum_shortageScenarios_right_eq_scenA_add_scenD xStar xBar p d,
    I.sum_excessScenarios_right_eq_scenB_add_scenC xStar xBar p d]
  constructor <;> intro h <;> linarith

/-- Quadrant `scenB` dominance (`z^*_{pds} ≤ D_{pds}` and `O_p ≤ P_p`). -/
theorem sum_scenB_le {xStar xBar : P → F → ℝ} {p : P} {d : D p}
    (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) (hPrice : I.discountPrice p ≤ I.price p) :
    ∑ s ∈ I.scenB xStar xBar p d, I.prob p d s * (I.price p * I.inventory xStar p d s) ≤
      ∑ s ∈ I.scenB xStar xBar p d, I.prob p d s * (I.discountPrice p * I.inventory xStar p d s +
        (I.price p - I.discountPrice p) * I.demand p d s) := by
  refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (hProb s)
  linarith [mul_nonneg (sub_nonneg.mpr hPrice)
    (sub_nonneg.mpr (I.mem_shortageScenarios_iff.mp (I.mem_scenB_iff.mp hs).1))]
/-- Quadrant `scenD` dominance (`D_{pds} < z^*_{pds}` and `O_p ≤ P_p`). -/
theorem sum_scenD_le {xStar xBar : P → F → ℝ} {p : P} {d : D p}
    (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) (hPrice : I.discountPrice p ≤ I.price p) :
    ∑ s ∈ I.scenD xStar xBar p d, I.prob p d s * (I.discountPrice p * I.inventory xStar p d s +
        (I.price p - I.discountPrice p) * I.demand p d s) ≤
      ∑ s ∈ I.scenD xStar xBar p d, I.prob p d s * (I.price p * I.inventory xStar p d s) := by
  refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (hProb s)
  have hLt := I.mem_excessScenarios_iff.mp (I.mem_scenD_iff.mp hs).1
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hPrice) (sub_nonpos.mpr (le_of_lt hLt))]

/-- When `d(yStar) = d(yBar)`, `optCutLinear xBar yBar p xStar` upper-bounds `Q_p(xStar, yStar)`. -/
theorem expectedRev_le_optCutLinear_same_dist
    {xStar xBar : P → F → ℝ} {yStar yBar : ∀ p f, L p f → ℝ} {p : P} [Nonempty (D p)]
    (hProb : ∀ s : S p (I.activeDist yBar p), 0 ≤ I.prob p (I.activeDist yBar p) s)
    (hPrice : I.discountPrice p ≤ I.price p) (hd : I.activeDist yStar p = I.activeDist yBar p) :
    I.expectedRev xStar yStar p ≤ I.optCutLinear xBar yBar p xStar := by
  rw [expectedRev_apply, hd, distExpectedRev_eq_partitioned, optCutLinear_apply,
    third_case_iff_simplified]
  exact add_le_add (I.sum_scenB_le hProb hPrice) (I.sum_scenD_le hProb hPrice)

section CutValidityCases

variable [Fintype P] [∀ p f, Fintype (L p f)]

/-- Validity Case 1: exact MP evaluation agreeing with `(xBar, yBar)` in both `y` and `x`. -/
theorem satisfiesOptCut_case1 {xBar xStar : P → F → ℝ} {yBar yStar : ∀ p f, L p f → ℝ}
    {μStar : P → ℝ} {p : P} [Fintype (D p)] [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hRMPStar : I.IsRMPFeasible xStar yStar μStar) (hμ : μStar p = I.expectedRev xStar yStar p)
    (hy : ∀ (f : F) (l : L p f), yStar p f l = yBar p f l) (hx : ∀ f : F, xStar p f = xBar p f) :
    I.SatisfiesOptCut xBar yBar p xStar yStar μStar := by
  have hFeasStar := hRMPStar.isFirstStageFeasible
  rw [satisfiesOptCut_iff, I.optCutRHS_eq_expectedRev_of_same_excessScenarios hBij
    (hFeasStar.level_sum_eq_one p) (hFeasStar.y_binary p) hy (I.excessScenarios_congr hx), hμ]

/-- Validity Case 2: exact MP evaluation differing from `yBar` on at least one `(f, l)`. -/
theorem satisfiesOptCut_case2 {xBar xStar : P → F → ℝ} {yBar yStar : ∀ p f, L p f → ℝ}
    {μBar μStar : P → ℝ} {p : P} [Fintype (D p)] [Nonempty (D p)]
    (hReg : I.Regular) (hRMPBar : I.IsRMPFeasible xBar yBar μBar)
    (hRMPStar : I.IsRMPFeasible xStar yStar μStar) (hμ : μStar p = I.expectedRev xStar yStar p)
    (hyNe : ∃ (f : F) (l : L p f), yStar p f l ≠ yBar p f l) :
    I.SatisfiesOptCut xBar yBar p xStar yStar μStar := by
  have hFeasBar := hRMPBar.isFirstStageFeasible
  have hFeasStar := hRMPStar.isFirstStageFeasible
  rw [satisfiesOptCut_iff, hμ, optCutRHS_apply]
  have hPen := I.one_le_card_sub_sum_levelOf_activeDist_of_ne (hReg.level_bijective p)
    (hFeasBar.level_sum_eq_one p) (hFeasBar.y_binary p)
    (hFeasStar.level_sum_eq_one p) (hFeasStar.y_binary p) hyNe
  have hM : I.revBound p ≤ I.revBound p *
      ((Fintype.card F : ℝ) - ∑ f : F, yStar p f (I.levelOf p f (I.activeDist yBar p))) := by
    simpa using mul_le_mul_of_nonneg_left hPen (I.revBound_nonneg p hReg)
  linarith [I.optCutLinear_nonneg (xBar := xBar) (yBar := yBar) hReg (hFeasStar.x_nonneg p),
    I.expectedRev_le_revBound (p := p) hReg hFeasStar]

/-- Validity Case 3: exact MP evaluation agreeing with `yBar` on `y` with arbitrary `xStar`. -/
theorem satisfiesOptCut_case3 {xBar xStar : P → F → ℝ} {yBar yStar : ∀ p f, L p f → ℝ}
    {μStar : P → ℝ} {p : P} [Fintype (D p)] [Nonempty (D p)]
    (hReg : I.Regular) (hRMPStar : I.IsRMPFeasible xStar yStar μStar)
    (hμ : μStar p = I.expectedRev xStar yStar p)
    (hy : ∀ (f : F) (l : L p f), yStar p f l = yBar p f l) :
    I.SatisfiesOptCut xBar yBar p xStar yStar μStar := by
  have hFeasStar := hRMPStar.isFirstStageFeasible
  have hAct : I.activeDist yStar p = I.activeDist yBar p := I.activeDist_congr hy
  rw [satisfiesOptCut_iff, hμ, optCutRHS_apply, ← hAct,
    I.sum_levelOf_activeDist_eq_card (hReg.level_bijective p) (hFeasStar.level_sum_eq_one p)
      (hFeasStar.y_binary p), sub_self, mul_zero, add_zero]
  exact I.expectedRev_le_optCutLinear_same_dist (hReg.prob_nonneg p _)
    (le_of_lt (hReg.discountPrice_lt_price p)) hAct

/-- Optimality-cut validity: under `Regular`, any RMP solution `(xStar, yStar, μStar)` with
`μStar_p = Q_p(xStar, yStar)` satisfies the cut generated from any RMP solution `(xBar, yBar)`. -/
theorem satisfiesOptCut_of_eq_expectedRev {xBar xStar : P → F → ℝ}
    {yBar yStar : ∀ p f, L p f → ℝ} {μBar μStar : P → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] (hReg : I.Regular)
    (hRMPBar : I.IsRMPFeasible xBar yBar μBar) (hRMPStar : I.IsRMPFeasible xStar yStar μStar)
    (hμ : μStar p = I.expectedRev xStar yStar p) :
    I.SatisfiesOptCut xBar yBar p xStar yStar μStar := by
  by_cases hy : ∀ (f : F) (l : L p f), yStar p f l = yBar p f l
  · by_cases hx : ∀ f : F, xStar p f = xBar p f
    · exact I.satisfiesOptCut_case1 (hReg.level_bijective p) hRMPStar hμ hy hx
    · exact I.satisfiesOptCut_case3 hReg hRMPStar hμ hy
  · push Not at hy; exact I.satisfiesOptCut_case2 hReg hRMPBar hRMPStar hμ hy

/-- Any RMP-feasible `(xStar, yStar, μStar)` with `μStar_p ≤ Q_p(xStar, yStar)` satisfies the
optimality cut generated at any RMP-feasible `(xBar, yBar, μBar)`. -/
theorem satisfiesOptCut_of_le_expectedRev {xBar xStar : P → F → ℝ}
    {yBar yStar : ∀ p f, L p f → ℝ} {μBar μStar : P → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] (hReg : I.Regular)
    (hRMPBar : I.IsRMPFeasible xBar yBar μBar) (hRMPStar : I.IsRMPFeasible xStar yStar μStar)
    (hμ : μStar p ≤ I.expectedRev xStar yStar p) :
    I.SatisfiesOptCut xBar yBar p xStar yStar μStar := by
  classical
  have hFeasStar := hRMPStar.isFirstStageFeasible
  let μExact : P → ℝ := fun p' ↦ if p' = p then I.expectedRev xStar yStar p else 0
  have hRMPExact : I.IsRMPFeasible xStar yStar μExact := by
    rw [isRMPFeasible_iff]; refine ⟨hFeasStar, fun p' ↦ ?_⟩; dsimp [μExact]; split_ifs
    · exact I.expectedRev_nonneg hReg (hFeasStar.x_nonneg p)
    · exact le_rfl
  have hμExact : μExact p = I.expectedRev xStar yStar p := by simp [μExact]
  have hValid := I.satisfiesOptCut_of_eq_expectedRev hReg hRMPBar hRMPExact hμExact
  rw [satisfiesOptCut_iff] at hValid ⊢; exact le_trans hμ (hμExact ▸ hValid)

end CutValidityCases

omit [Fintype F] [∀ p d, Fintype (S p d)] in
/-- Pointwise scenario upper bound by both `P_p z` and `O_p z + (P_p - O_p) D_{pds}`. -/
theorem scenarioRev_le_both_pieces {p : P} {d : D p} {s : S p d} {z : ℝ}
    (hPrice : I.discountPrice p ≤ I.price p) :
    I.scenarioRev p d s z ≤ I.price p * z ∧
      I.scenarioRev p d s z ≤
        I.discountPrice p * z + (I.price p - I.discountPrice p) * I.demand p d s := by
  rw [scenarioRev_apply]; split_ifs with hGe
  · exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hPrice) (sub_nonneg.mpr hGe)], by linarith⟩
  · exact ⟨le_rfl,
      by linarith [mul_nonneg (sub_nonneg.mpr hPrice) (sub_nonneg.mpr (le_of_not_ge hGe))]⟩

/-- For every `S_up : Finset (S p d)`, `distExpectedRev x p d ≤ subsetCutLinear p d S_up x`. -/
theorem distExpectedRev_le_subsetCutLinear (x : P → F → ℝ) (p : P) (d : D p)
    (S_up : Finset (S p d)) (hProb : ∀ s : S p d, 0 ≤ I.prob p d s)
    (hPrice : I.discountPrice p ≤ I.price p) :
    I.distExpectedRev x p d ≤ I.subsetCutLinear p d S_up x := by
  classical
  let S_dn := @Finset.filter (S p d) (fun s ↦ s ∉ S_up) (Classical.decPred _) Finset.univ
  have hDisj : Disjoint S_dn S_up := Finset.disjoint_left.mpr fun s hsDn hsUp ↦
    (by simpa [S_dn] using hsDn : s ∉ S_up) hsUp
  have hUnion : S_dn ∪ S_up = Finset.univ := by ext s; simp [S_dn, (em (s ∈ S_up)).symm]
  rw [distExpectedRev_apply, ← hUnion, Finset.sum_union hDisj, subsetCutLinear_apply]
  exact add_le_add
    (Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (I.scenarioRev_le_both_pieces hPrice).1 (hProb s))
    (Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (I.scenarioRev_le_both_pieces hPrice).2 (hProb s))

/-- Global validity of the entire `CutIndex` family: under `Regular`, every first-stage feasible
`(x, y)` satisfies `Q_p(x, y) ≤ subsetCutRHS p d S_up x y` for all `(p, d, S_up)`. -/
theorem expectedRev_le_subsetCutRHS [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y)
    (p : P) [Fintype (D p)] [Nonempty (D p)] (d : D p) (S_up : Finset (S p d)) :
    I.expectedRev x y p ≤ I.subsetCutRHS p d S_up x y := by
  by_cases hd : d = I.activeDist y p
  · subst hd; rw [expectedRev_apply, subsetCutRHS_apply]
    have hLin := I.distExpectedRev_le_subsetCutLinear x p _ S_up (hReg.prob_nonneg p _)
      (le_of_lt (hReg.discountPrice_lt_price p))
    have hPen0 := mul_nonneg (I.revBound_nonneg p hReg)
      (I.card_sub_sum_levelOf_nonneg y p (I.activeDist y p)
        fun f l ↦ (hFeas.y_binary p f l).le_one)
    linarith
  · have hNotAll : ¬ ∀ f : F, y p f (I.levelOf p f d) = 1 := fun hAll ↦
      hd ((I.activeDist_eq_iff (hReg.level_bijective p) (hFeas.level_sum_eq_one p)
        (hFeas.y_binary p)).mpr hAll).symm
    push Not at hNotAll; rcases hNotAll with ⟨f₀, hf₀⟩
    have hZero : y p f₀ (I.levelOf p f₀ d) = 0 := (hFeas.y_binary p f₀ _).eq_zero_of_ne_one hf₀
    have hOneLe : 1 ≤ (Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d) := by
      classical
      have hSplit := (Finset.add_sum_erase Finset.univ
        (fun f : F ↦ y p f (I.levelOf p f d)) (Finset.mem_univ f₀)).symm
      have hRest := Finset.sum_le_sum (s := Finset.univ.erase f₀) fun f _ ↦
        (hFeas.y_binary p f (I.levelOf p f d)).le_one
      have hCard : (∑ _ ∈ Finset.univ.erase f₀, (1 : ℝ)) = (Fintype.card F : ℝ) - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ f₀),
          Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨f₀⟩))]
      linarith
    have hM : I.revBound p ≤
        I.revBound p * ((Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d)) := by
      simpa using mul_le_mul_of_nonneg_left hOneLe (I.revBound_nonneg p hReg)
    rw [subsetCutRHS_apply]
    linarith [I.subsetCutLinear_nonneg (p := p) (d := d) (S_up := S_up) hReg (hFeas.x_nonneg p),
      I.expectedRev_le_revBound (p := p) hReg hFeas]

end ScenarioPartition

end PPDesup

section Fig1OptimalityCutsCheck

/-- High-level binary selection choosing level `1` (`[10, 20]`) at both facilities on
`fig1Example`. -/
def fig1HighY : ∀ (_ : Fin 1) (_ : Fin 2), Fin 2 → ℝ := fun _ _ l ↦ if l = 1 then 1 else 0
@[simp] lemma fig1HighY_apply (p : Fin 1) (f l : Fin 2) :
    fig1HighY p f l = if l = 1 then 1 else 0 := by rfl

/-- First-stage feasibility of uniform allocation `x = c` (`10 ≤ c ≤ 20`) under `fig1HighY`. -/
theorem isFirstStageFeasible_fig1HighY {c : ℝ} (hcLo : 10 ≤ c) (hcHi : c ≤ 20) :
    fig1Example.IsFirstStageFeasible (fun _ _ ↦ c) fig1HighY := by
  rw [fig1Example.isFirstStageFeasible_iff]
  refine ⟨fun f ↦ ?_, fun p f ↦ ?_, fun p f ↦ ?_, fun _ _ ↦ by linarith, fun p f l ↦ ?_⟩
  · simp [fig1Example_cap]; linarith
  · rw [Fin.sum_univ_two]; norm_num [fig1HighY_apply]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [fig1Example_lower, fig1Example_upper, fig1HighY_apply]
    constructor <;> norm_num <;> linarith
  · rw [fig1HighY_apply]; exact Optimization.isBinary_ite _

/-- On `fig1Example`, `fig1HighY` enforces active distribution `(1, 1)`. -/
theorem activeDist_fig1HighY : fig1Example.activeDist fig1HighY 0 = (1, 1) := by
  have hFeas := isFirstStageFeasible_fig1HighY (c := 15) (by norm_num) (by norm_num)
  rw [fig1Example.activeDist_eq_iff (regular_fig1Example.level_bijective 0)
    (hFeas.level_sum_eq_one 0) (hFeas.y_binary 0)]
  intro f; fin_cases f <;> simp [fig1Example_levelOf, fig1HighY_apply]

/-- Concrete non-vacuity check on `fig1Example` exhibiting nontrivial excess/shortage scenarios,
strict cut violation at an overestimating RMP point, cut satisfaction at a shifted MP-exact point
with nonempty `scenD`, and the exact `CutIndex` cardinality `16`. -/
theorem fig1Example_cut_separation_and_validity :
    let xBar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 15
    let xStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 20
    let μBar : Fin 1 → ℝ := fun _ ↦ 3000
    let μStar : Fin 1 → ℝ := fun p ↦ fig1Example.expectedRev xStar fig1HighY p
    (0 : Fin 2) ∈ fig1Example.excessScenarios xBar 0 (1, 1) ∧
    (1 : Fin 2) ∈ fig1Example.shortageScenarios xBar 0 (1, 1) ∧
    (1 : Fin 2) ∈ fig1Example.scenD xStar xBar 0 (1, 1) ∧
    fig1Example.IsRMPFeasible xBar fig1HighY μBar ∧
    ¬ fig1Example.SatisfiesOptCut xBar fig1HighY 0 xBar fig1HighY μBar ∧
    fig1Example.SatisfiesOptCut xBar fig1HighY 0 xStar fig1HighY μStar ∧
    Fintype.card (PPDesup.CutIndex (Fin 1) (fun _ ↦ Fin 2 × Fin 2) (fun _ _ ↦ Fin 2)) = 16 := by
  intro xBar xStar μBar μStar
  have hFeasBar := isFirstStageFeasible_fig1HighY (c := 15) (by norm_num) (by norm_num)
  have hFeasStar := isFirstStageFeasible_fig1HighY (c := 20) (by norm_num) (by norm_num)
  have hRMPBar : fig1Example.IsRMPFeasible xBar fig1HighY μBar :=
    fig1Example.isRMPFeasible_iff.mpr ⟨hFeasBar, fun _ ↦ by norm_num [μBar]⟩
  have hRMPStar := fig1Example.isRMPFeasible_expectedRev regular_fig1Example hFeasStar
  have hEx0 : (0 : Fin 2) ∈ fig1Example.excessScenarios xBar 0 (1, 1) := by
    rw [fig1Example.mem_excessScenarios_iff, fig1Example.inventory_apply, Fin.sum_univ_two]
    norm_num [xBar, fig1Example_demand, fig1Example_yield]
  have hSh1 : (1 : Fin 2) ∈ fig1Example.shortageScenarios xBar 0 (1, 1) := by
    rw [fig1Example.mem_shortageScenarios_iff, fig1Example.inventory_apply, Fin.sum_univ_two]
    norm_num [xBar, fig1Example_demand, fig1Example_yield]
  have hExStar1 : (1 : Fin 2) ∈ fig1Example.excessScenarios xStar 0 (1, 1) := by
    rw [fig1Example.mem_excessScenarios_iff, fig1Example.inventory_apply, Fin.sum_univ_two]
    norm_num [xStar, fig1Example_demand, fig1Example_yield]
  have hOver : fig1Example.expectedRev xBar fig1HighY 0 < μBar 0 := by
    rw [fig1Example.expectedRev_apply, activeDist_fig1HighY, fig1Example.distExpectedRev_apply,
      Fin.sum_univ_two]
    simp only [PPDesup.scenarioRev_apply, PPDesup.inventory_apply, Fin.sum_univ_two,
      fig1Example_prob, fig1Example_demand, fig1Example_yield, fig1Example_price,
      fig1Example_discountPrice, xBar, μBar]
    norm_num
  refine ⟨hEx0, hSh1, fig1Example.mem_scenD_iff.mpr ⟨hExStar1, hSh1⟩, hRMPBar,
    fig1Example.not_satisfiesOptCut_self (regular_fig1Example.level_bijective 0) hRMPBar hOver,
    fig1Example.satisfiesOptCut_of_eq_expectedRev regular_fig1Example hRMPBar hRMPStar rfl, ?_⟩
  rw [PPDesup.card_cutIndex]; simp

end Fig1OptimalityCutsCheck

end Papers.arxiv_2506_23780
